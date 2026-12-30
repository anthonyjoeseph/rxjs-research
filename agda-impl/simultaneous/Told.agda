{-# OPTIONS --safe --guardedness #-}

-- WHAT THE BATCHER IS TOLD, row for row over the run it batches, `X`:
-- each emit under its own row, `done` past the run's end, and `over` once
-- the subscribe burst's own steps are through.  Few rows of it lie where
-- few of `X` do, and all in `X`'s instants or the frame.
module simultaneous.Told where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ; _∷_ to _∷ᴬ_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (s≤s; z≤n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

open import Tree using (Obs; mergeᶠ; of; map; connect; connected)
open import denotation.Position using (Pos; Path; frame; root; instant; ix; last; sub; _∙_; _⊕_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (EmissionSet; Den; DenEnv; Ev; out; skip; end; pin; hot; Bare; Proper; Few; Truncate; Rejoin; shown; heard; ended; late;
  MapT; map-out; map-skip; map-pin; map-end; at-out; on-out; at-end; enter; ⟦_⟧; _≺_; _≼_; module Op; module Joining; module Bounded; module Merge; module Connect)
open import denotation.Read using (Visible)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≺→≼; ≼-refl; ≼-trans; ≼-split; ≺-≼-≺; ≼-≺-≺; ≺-irrefl; ≺-absurd; ≼-or-≻)
open import denotation.Laws.Worlds using (InvAt; Hots; ⊕-assoc; ⊕-identityʳ; ⊕-injˡ)
open import denotation.Laws.Worlds.Leaves using (of-reach; of-end)
open import denotation.Laws.Cut using (ix-asc)
open import simultaneous.ConcatTwo using (module Two)
open import simultaneous.DenRows using (merge-out; bounded-out; map-out′; conn-out; module Cat)
open import simultaneous.InstEmit using (value; begin)
open import simultaneous.Layers using (at; pinby-vis)
open import simultaneous.Led using (few-of; past-sub; under-≺)
open import simultaneous.Readings using (core)
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.Spread using (By; by-refl; by-ext; by-trans; Spread; few-spread; few-down; Sp; sp-of; reached)

open Elaborate {C = Timeline} ending using (IE; Read; emit; over; done; told; concatˢ)

both : List Bool
both = true ∷ false ∷ []

module Tell {A : Set} (e₀ : Obs Timeline [] (IE A)) (I : InvAt (Hots []ᴬ) core (enter (⟦ e₀ ⟧ []ᴬ) core)) where
  d : Den (IE A)
  d = ⟦ e₀ ⟧ []ᴬ

  X : EmissionSet (IE A)
  X = enter d core

  ----------------------------------------------------------------------
  -- The run batched

  past : ∀ {q e} → X q e → core ≺ q
  past = past-sub I

  vis-end : ∀ {q e c} → X q e → Visible e → X c end → q ≼ c
  vis-end x vi y cq = pinby-vis vi (InvAt.quiet I y x cq)

  one-end : ∀ {c c′} → X c end → X c′ end → c ≡ c′
  one-end {c} {c′} x y with ≼-split {c} {c′} (vis-end x tt y)
  ... | inj₂ eq = eq
  ... | inj₁ lt = ⊥-elim (vis-end y tt x lt)

  -- Few rows at one shown, few at all under it.
  few-under : ∀ {q e} zs → X q e → Few X q → Few X (q ⊕ zs)
  few-under {q} {e} zs x (ks , h) = q ∷ ks , go
    where
      go : ∀ {k e′} → X k e′ → k ≺ (q ⊕ zs) → k ∈ q ∷ ks
      go {k} y lt with ≼-or-≻ q k
      ... | inj₂ kq = there (h y kq)
      ... | inj₁ le with ≼-split {q} {k} le
      ...   | inj₂ refl = here refl
      ...   | inj₁ qk   = ⊥-elim (≺-absurd {q ⊕ zs} {k} (under-≺ {X = X} (InvAt.flat I) {q} {k} zs x y qk) lt)

  few-vis : ∀ {q e} zs → X q e → Visible e → Few X (q ⊕ zs)
  few-vis zs x v = few-under zs x (few-of d core x v)

  ----------------------------------------------------------------------
  -- The run, handed on

  p₁ b g q₁ : Pos
  p₁ = frame ∙ (ix 0 ∷ ix 1 ∷ [])
  b  = frame ∙ (ix 0 ∷ ix 1 ∷ ix 0 ∷ [])
  g  = frame ∙ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ ix 1 ∷ [])
  q₁ = b ⊕ [ ix 1 ]

  -- Where a row of the run is told; where `done` is, and where the body
  -- has ended by.
  tq dp de : Pos → Pos
  tq q = q ⊕ [ sub g ]
  dp c = (tq c ⊕ [ ix 1 ]) ⊕ [ ix 0 ]
  de c = (tq c ⊕ [ ix 1 ]) ⊕ [ last ]

  past-g : ∀ {q e} → X q e → g ≺ q
  past-g {q} x = ≺-trans {g} {core} {q} tt (past x)

  past-b : ∀ {q e} → X q e → q₁ ≺ tq q
  past-b {q} x = ≺-trans {q₁} {q} {tq q} (≺-trans {q₁} {core} {q} tt (past x)) (≺-ext q [])

  h₀ : Den (IE A)
  h₀ = hot (Proper X)

  ρ : DenEnv (IE A ∷ [])
  ρ = h₀ ∷ᴬ []ᴬ

  -- The run as its reader is shown it.
  data HotR : Pos → Ev (IE A) → Set where
    hs : ∀ {q e} → X q e → Bare e → HotR (tq q) e
    hh : ∀ {q r} → X q (pin r) → HotR (tq q) skip
    he : ∀ {c} → X c end → HotR (tq c) end

  hot-row : ∀ {k e} → Rejoin g (Proper X) k e → HotR k e
  hot-row (shown (x , _) br _) = hs x br
  hot-row (heard (x , _) _)    = hh x
  hot-row (ended (x , _) _)    = he x
  hot-row (late {c} (x , _) le) = ⊥-elim (le (past-g x))

  hot-at : Pos → List Pos
  hot-at q = tq q ∷ []

  hotr-at : ∀ {k e} → HotR k e → Σ Pos λ q → Σ (Ev (IE A)) λ e′ → X q e′ × k ≡ tq q
  hotr-at (hs x _) = _ , _ , x , refl
  hotr-at (hh x)   = _ , _ , x , refl
  hotr-at (he x)   = _ , _ , x , refl

  hot-few : ∀ {w} → Few X w → Few (Rejoin g (Proper X)) w
  hot-few = few-spread sp
    where
      sp : Spread X (Rejoin g (Proper X)) [] hot-at
      sp x with hotr-at (hot-row x)
      ... | q , _ , y , refl = inj₂ (q , _ , y , here refl , by-ext q [ sub g ])

  hot-in : ∀ {q e} → X q e → (∀ {c} → X c end → q ≼ c) → Few X (tq q) → ∀ {e′} → Rejoin g (Proper X) (tq q) e′ → enter h₀ g (tq q) e′
  hot-in x pr F y = reached y (hot-few F)

  ----------------------------------------------------------------------
  -- The connect's body: the run's emits, then `done`

  body : Obs Timeline (IE A ∷ []) (Read A)
  body = concatˢ (map emit (connected (here refl))) (of (done ∷ []))

  fC : Bool → Den (Read A)
  fC c = ⟦ if c then map emit (connected (here refl)) else of (done ∷ []) ⟧ ρ

  OC : EmissionSet Bool
  OC = enter (Op.of both) b

  module BC = Bounded 1 fC OC

  private module Tw = Two fC OC b true false (λ x → x) (λ x → x)

  C : EmissionSet (Read A)
  C = Truncate BC.JoinT

  data MapR : Pos → Ev (Read A) → Set where
    mo : ∀ {q v} → X q (out v) → MapR (tq q) (out (emit v))
    ms : ∀ {q e} → X q e → MapR (tq q) skip
    me : ∀ {c} → X c end → MapR (tq c) end

  map-row : ∀ {k e} → enter (fC true) g k e → MapR k e
  map-row (map-out (x , _) , _) with hot-row x
  ... | hs y _ = mo y
  map-row (map-skip (x , _) , _) with hot-row x
  ... | hs y _ = ms y
  ... | hh y   = ms y
  map-row (map-pin (x , _) , _) with hot-row x
  ... | hs _ ()
  map-row (map-end (x , _) , _) with hot-row x
  ... | hs _ ()
  ... | he y   = me y

  mapr-at : ∀ {k e} → MapR k e → Σ Pos λ q → Σ (Ev (IE A)) λ e′ → X q e′ × k ≡ tq q
  mapr-at (mo x) = _ , _ , x , refl
  mapr-at (ms x) = _ , _ , x , refl
  mapr-at (me x) = _ , _ , x , refl

  map-end-of : ∀ {k} → MapR k end → Σ Pos λ c → X c end × k ≡ tq c
  map-end-of (me x) = _ , x , refl

  -- The first lane is the run; the second starts at the run's end.
  first-at : ∀ {i q s} → OC q (out true) → BC.Sub i q s true → s ≡ g
  first-at = Cat.first-sub fC b

  second-at : ∀ {i q s} → BC.Sub i q s false → Σ Pos λ c → X c end × s ≡ tq c ⊕ [ ix 1 ]
  second-at sb = go (Tw.second (λ ()) refl sb)
    where
      go : ∀ {s} → BC.Starts 1 Tw.q₁ (BC.Sched 1) s → Σ Pos λ c → X c end × s ≡ tq c ⊕ [ ix 1 ]
      go (BC.room (s≤s ()))
      go (BC.freed _ (inj₁ (c′ , ec , lt))) with map-end-of (map-row (proj₁ (Tw.end-of ec)))
      ... | c , x , refl = ⊥-elim (≺-absurd {tq c} {q₁} lt (past-b x))
      go (BC.freed _ (inj₂ ()))
      go (BC.queued _ _ (inj₁ (c′ , ec , refl)) _ _) with map-end-of (map-row (proj₁ (Tw.end-of ec)))
      ... | c , x , refl = c , x , refl
      go (BC.queued _ _ (inj₂ ()) _ _)

  -- Its shown rows.
  data CRow : Pos → Read A → Set where
    c-emit : ∀ {q v} → X q (out v) → CRow (tq q) (emit v)
    c-done : ∀ {c} → X c end → CRow (dp c) done

  c-out : ∀ {k r} → C k (out r) → CRow k r
  c-out {k} x with bounded-out 1 fC (Op.of both) b x
  ... | q , true , i , s , oq , sb , (l , _) with first-at oq sb
  ...   | refl with map-row l
  ...     | mo y = c-emit y
  c-out x | q , false , i , s , oq , sb , (l , _) with second-at sb
  ...   | c , y , refl with l
  ...     | at-out , _ = c-done y
  ...     | on-out () , _

  -- It ends past `done`.
  c-end : ∀ {y} → BC.JoinT y end → Σ Pos λ c → X c end × de c ≼ y
  c-end {y} = λ { (Joining.oend _ dn) → go dn ; (Joining.lane _ _ _ _ ()) ; (Joining.lend _ _ _ _ _ dn) → go dn ; (Joining.run () _) ; (Joining.rend () _ _) }
    where
      go : BC.Done y → Σ Pos λ c → X c end × de c ≼ y
      go ((z , oz , le) , lanes) with of-end b 0 both (proj₁ oz)
      ... | refl with lanes Tw.ob₁ (1 , false , Tw.nth₁) (≺-≼-≺ {q₁} {b ⊕ [ last ]} {y} tt le) (λ ())
      ...   | e , (i , s , sb , (l , _)) , ey with second-at sb
      ...     | c , x , refl with of-end (tq c ⊕ [ ix 1 ]) 0 (done ∷ []) (proj₁ l)
      ...       | refl = c , x , ey

  c-base : List Pos
  c-base = ((b ⊕ [ ix 0 ]) ⊕ [ ix 0 ]) ∷ (q₁ ⊕ [ ix 0 ]) ∷ (b ⊕ [ last ]) ∷ []

  c-at : Pos → List Pos
  c-at q = tq q ∷ (tq q ⊕ [ ix 0 ]) ∷ dp q ∷ de q ∷ (de q ⊕ [ ix 0 ]) ∷ []

  private
    Place : Pos → Set
    Place k = k ∈ c-base ⊎ Σ Pos λ q → Σ (Ev (IE A)) λ e′ → X q e′ × k ∈ c-at q × By q k

    by-tq : ∀ q → By q (tq q)
    by-tq q = by-ext q [ sub g ]

    by-low : ∀ q zs → By q (tq q ⊕ zs)
    by-low q zs = by-trans {q} {tq q} {tq q ⊕ zs} (by-tq q) (by-ext (tq q) zs)

    by-lane : ∀ q l → By q ((tq q ⊕ [ ix 1 ]) ⊕ [ l ])
    by-lane q l = by-trans {q} {tq q ⊕ [ ix 1 ]} {(tq q ⊕ [ ix 1 ]) ⊕ [ l ]} (by-low q [ ix 1 ]) (by-ext (tq q ⊕ [ ix 1 ]) [ l ])

    lane-place : ∀ {q v k e} → OC q (out v) → BC.Lane q v k e → Place k
    lane-place {v = true} oq (i , s , sb , (l , _)) with first-at oq sb
    ... | refl with mapr-at (map-row l)
    ...   | q , _ , x , refl = inj₂ (q , _ , x , here refl , by-tq q)
    lane-place {v = false} oq (i , s , sb , (l , _)) with second-at sb
    ... | c , x , refl with l
    ...   | at-out , _        = inj₂ (c , _ , x , there (there (here refl)) , by-lane c (ix 0))
    ...   | on-out at-end , _ = inj₂ (c , _ , x , there (there (there (here refl))) , by-lane c last)

    hand-place : ∀ {q v c} → OC q (out v) → BC.Lane q v c end → Place (c ⊕ [ ix 0 ])
    hand-place {v = true} oq (i , s , sb , (l , _)) with first-at oq sb
    ... | refl with map-end-of (map-row l)
    ...   | c , x , refl = inj₂ (c , _ , x , there (here refl) , by-low c [ ix 0 ])
    hand-place {v = false} oq (i , s , sb , (l , _)) with second-at sb
    ... | c , x , refl with of-end (tq c ⊕ [ ix 1 ]) 0 (done ∷ []) (proj₁ l)
    ...   | refl = inj₂ (c , _ , x , there (there (there (there (here refl)))) , by-trans {c} {de c} {de c ⊕ [ ix 0 ]} (by-lane c last) (by-ext (de c) [ ix 0 ]))

    outer-place : ∀ {q e} → OC q e → (∀ {v} → e ≡ out v → ⊥) → Place q
    outer-place (at-out , _) n                = ⊥-elim (n refl)
    outer-place (on-out at-out , _) n         = ⊥-elim (n refl)
    outer-place (on-out (on-out at-end) , _) _ = inj₁ (there (there (here refl)))

  c-spread : Spread X BC.JoinT c-base c-at
  c-spread (Joining.val (at-out , _))        = inj₁ (here refl)
  c-spread (Joining.val (on-out at-out , _)) = inj₁ (there (here refl))
  c-spread (Joining.val (on-out (on-out ()) , _))
  c-spread (Joining.step x)            = outer-place x λ ()
  c-spread (Joining.opin x)            = outer-place x λ ()
  c-spread (Joining.oend x _)          = outer-place x λ ()
  c-spread (Joining.opass x _)         = outer-place x λ ()
  c-spread (Joining.lane x _ l _ _)    = lane-place x l
  c-spread (Joining.lend x _ l _ _ _)  = lane-place x l
  c-spread (Joining.lpass x _ l _ _ _) = lane-place x l
  c-spread (Joining.hand x _ l _ _)    = hand-place x l
  c-spread (Joining.left x _ l _ _)    = lane-place x l
  c-spread (Joining.run () _)
  c-spread (Joining.rend () _ _)
  c-spread (Joining.rpass () _ _)
  c-spread (Joining.rhand () _)

  ----------------------------------------------------------------------
  -- The connect, and the merge over it

  module Cn = Connect d (λ h → ⟦ body ⟧ (h ∷ᴬ []ᴬ)) p₁

  L : EmissionSet (Read A)
  L = Truncate Cn.ConnT

  fO : Bool → Den (Read A)
  fO c = ⟦ if c then connect e₀ body else of (over ∷ []) ⟧ []ᴬ

  OO : EmissionSet Bool
  OO = enter (Op.of both) root

  module MO = Merge fO OO

  O : EmissionSet (Read A)
  O = Truncate MO.JoinT

  -- Where the frame's end is told.
  qf : Pos
  qf = frame ∙ (ix 1 ∷ ix 1 ∷ ix 0 ∷ [])

  data ORow : Pos → Read A → Set where
    o-emit : ∀ {q v} → X q (out v) → ORow (tq q) (emit v)
    o-done : ∀ {c} → X c end → ORow (dp c) done
    o-over : ORow qf over

  o-out : ∀ {k r} → O k (out r) → ORow k r
  o-out x with merge-out fO (Op.of both) root x
  ... | q , true , (at-out , _) , l , _ with c-out (conn-out d (λ h → ⟦ body ⟧ (h ∷ᴬ []ᴬ)) p₁ l)
  ...   | c-emit y = o-emit y
  ...   | c-done y = o-done y
  o-out x | q , true , (on-out (on-out ()) , _) , _
  o-out x | q , false , (on-out at-out , _) , (at-out , _) , _ = o-over
  o-out x | q , false , (on-out at-out , _) , (on-out () , _) , _
  o-out x | q , false , (on-out (on-out ()) , _) , _

  o-end : ∀ {y} → MO.JoinT y end → Σ Pos λ c → X c end × de c ≼ y
  o-end {y} = λ { (Joining.oend _ dn) → go dn ; (Joining.lane _ _ _ _ ()) ; (Joining.lend _ _ _ _ _ dn) → go dn ; (Joining.run () _) ; (Joining.rend () _ _) }
    where
      go : MO.Done y → Σ Pos λ c → X c end × de c ≼ y
      go ((z , oz , le) , lanes) with of-end root 0 both (proj₁ oz)
      ... | refl with lanes (at-out , of-reach root 0 both {root ⊕ [ ix 0 ]} {out true}) tt (≺-≼-≺ {root ⊕ [ ix 0 ]} {root ⊕ [ last ]} {y} tt le) (λ ())
      ...   | e , ((Cn.body w , _) , _) , ey with c-end (proj₁ w)
      ...     | c , x , le′ = c , x , ≼-trans {de c} {e} {y} le′ ey

  o-base : List Pos
  o-base = (root ⊕ (ix 0 ∷ ix 0 ∷ [])) ∷ (root ⊕ (ix 1 ∷ ix 0 ∷ [])) ∷ (root ⊕ [ last ]) ∷ qf ∷ (root ⊕ (ix 1 ∷ ix 1 ∷ last ∷ [])) ∷ c-base

  o-at : Pos → List Pos
  o-at q = (q ⊕ [ ix 0 ]) ∷ c-at q

  private
    PlaceO : Pos → Set
    PlaceO k = k ∈ o-base ⊎ Σ Pos λ q → Σ (Ev (IE A)) λ e′ → X q e′ × k ∈ o-at q × By q k

    conn-place : ∀ {k e} → L k e → PlaceO k
    conn-place (Cn.body x , _) with c-spread (proj₁ x)
    ... | inj₁ m                       = inj₁ (there (there (there (there (there m)))))
    ... | inj₂ (q , _ , y , m , by)    = inj₂ (q , _ , y , there m , by)
    conn-place (Cn.burst {k} x _ , _)    = inj₂ (k , _ , x , here refl , by-ext k [ ix 0 ])
    conn-place (Cn.echo {k} x _ _ _ , _) = inj₂ (k , _ , x , here refl , by-ext k [ ix 0 ])
    conn-place (Cn.kept {k} x _ _ _ , _) = inj₂ (k , _ , x , here refl , by-ext k [ ix 0 ])

    laneO-place : ∀ {q v k e} → OO q (out v) → enter (fO v) (q ⊕ [ ix 1 ]) k e → PlaceO k
    laneO-place {v = true}  (at-out , _) l        = conn-place l
    laneO-place {v = true}  (on-out (on-out ()) , _) _
    laneO-place {v = false} (on-out at-out , _) (at-out , _)        = inj₁ (there (there (there (here refl))))
    laneO-place {v = false} (on-out at-out , _) (on-out at-end , _) = inj₁ (there (there (there (there (here refl)))))
    laneO-place {v = false} (on-out (on-out ()) , _) _

    outerO-place : ∀ {q e} → OO q e → (∀ {v} → e ≡ out v → ⊥) → PlaceO q
    outerO-place (at-out , _) n                = ⊥-elim (n refl)
    outerO-place (on-out at-out , _) n         = ⊥-elim (n refl)
    outerO-place (on-out (on-out at-end) , _) _ = inj₁ (there (there (here refl)))

  o-spread : Spread X MO.JoinT o-base o-at
  o-spread (Joining.val (at-out , _))        = inj₁ (here refl)
  o-spread (Joining.val (on-out at-out , _)) = inj₁ (there (here refl))
  o-spread (Joining.val (on-out (on-out ()) , _))
  o-spread (Joining.step x)                  = outerO-place x λ ()
  o-spread (Joining.opin x)                  = outerO-place x λ ()
  o-spread (Joining.oend x _)                = outerO-place x λ ()
  o-spread (Joining.opass x _)               = outerO-place x λ ()
  o-spread (Joining.lane x _ (l , _) _ _)    = laneO-place x l
  o-spread (Joining.lend x _ (l , _) _ _ _)  = laneO-place x l
  o-spread (Joining.lpass x _ (l , _) _ _ _) = laneO-place x l
  o-spread (Joining.hand _ _ _ _ ())
  o-spread (Joining.left x _ (l , _) _ _)    = laneO-place x l
  o-spread (Joining.run () _)
  o-spread (Joining.rend () _ _)
  o-spread (Joining.rpass () _ _)
  o-spread (Joining.rhand () _)

  o-sp : Sp X MO.JoinT
  o-sp = sp-of o-spread fr
    where
      fr : ∀ {k} → k ∈ o-base → instant k ≡ frame
      fr (here refl)                                                         = refl
      fr (there (here refl))                                                 = refl
      fr (there (there (here refl)))                                         = refl
      fr (there (there (there (here refl))))                                 = refl
      fr (there (there (there (there (here refl)))))                         = refl
      fr (there (there (there (there (there (here refl))))))                 = refl
      fr (there (there (there (there (there (there (here refl)))))))         = refl
      fr (there (there (there (there (there (there (there (here refl)))))))) = refl

  ----------------------------------------------------------------------
  -- The run's rows, told

  private
    map-few : ∀ {w} → Few X w → Few (MapT emit (enter h₀ g)) w
    map-few F = let (ks , h) = hot-few F in ks , λ { (map-out x) → h (proj₁ x) ; (map-skip x) → h (proj₁ x) ; (map-pin x) → h (proj₁ x) ; (map-end x) → h (proj₁ x) }

    conn-few : ∀ {w} → Few X w → Few Cn.ConnT w
    conn-few = few-spread {base = o-base} {o-at} sp
      where
        sp : Spread X Cn.ConnT o-base o-at
        sp (Cn.body x) with c-spread (proj₁ x)
        ... | inj₁ m                    = inj₁ (there (there (there (there (there m)))))
        ... | inj₂ (q , _ , y , m , by) = inj₂ (q , _ , y , there m , by)
        sp (Cn.burst {k} x _)    = inj₂ (k , _ , x , here refl , by-ext k [ ix 0 ])
        sp (Cn.echo {k} x _ _ _) = inj₂ (k , _ , x , here refl , by-ext k [ ix 0 ])
        sp (Cn.kept {k} x _ _ _) = inj₂ (k , _ , x , here refl , by-ext k [ ix 0 ])

    past-p₁ : ∀ {q e} zs → X q e → p₁ ≺ (q ⊕ zs)
    past-p₁ {q} zs x = ≺-≼-≺ {p₁} {q} {q ⊕ zs} (≺-trans {p₁} {core} {q} tt (past x)) (proj₁ (by-ext q zs))

    -- A working row of the body is one of the whole.
    up : ∀ {k e} → C k e → Few X k → p₁ ≺ k → denotation.EmissionSet.Work e → O k e
    up x F lt w = reached (Joining.lane (at-out , of-reach root 0 both {root ⊕ [ ix 0 ]} {out true}) tt (reached (Cn.body x) (conn-few F) , lt) (λ ()) w) (Sp.few o-sp F)

    -- A row of the run, read by the body's first lane.
    lane₀ : ∀ {q e e′} → X q e → Few X (tq q) → MapT emit (enter h₀ g) (tq q) e′ → denotation.EmissionSet.Work e′ → O (tq q) e′
    lane₀ {q} x F y w = up (reached (Joining.lane Tw.ob₀ (0 , true , Tw.nth₀) (0 , g , Tw.sub₀ , (reached y (map-few F) , ≺-trans {g} {q} {tq q} (past-g x) (≺-ext q []))) (λ ()) w)
                                    (few-spread c-spread F)) F (past-p₁ [ sub g ] x) w

    lone : ∀ {q e e′} → X q e → (∀ {c} → X c end → q ≼ c) → Few X (tq q) → (Proper X q e → Rejoin g (Proper X) (tq q) e′) → enter h₀ g (tq q) e′
    lone x pr F f = reached (f (x , pr)) (hot-few F)

  emit-in : ∀ {q v} → X q (out v) → O (tq q) (out (emit v))
  emit-in {q} x = lane₀ x F (map-out (lone x (vis-end x tt) F λ y → shown y tt (past-g x))) tt
    where F = few-vis [ sub g ] x tt

  -- A row no reader is shown, few before it and none ended.
  skip-in : ∀ {q} → X q skip ⊎ Σ Pos (λ r → X q (pin r)) → Few X q → (∀ {c} → X c end → q ≼ c) → O (tq q) skip
  skip-in {q} (inj₁ x) F pr       = lane₀ x F′ (map-skip (lone x pr F′ λ y → shown y tt (past-g x))) tt
    where F′ = few-under [ sub g ] x F
  skip-in {q} (inj₂ (r , x)) F pr = lane₀ x F′ (map-skip (lone x pr F′ λ y → heard y (past-g x))) tt
    where F′ = few-under [ sub g ] x F

  private
    -- The run's end, as the body's first lane ends.
    ends₀ : ∀ {c} → X c end → BC.Ends 0 [] (tq c)
    ends₀ {c} x = Tw.q₀ , true , g , Tw.nth₀ , BC.room (s≤s z≤n) ,
      reached (map-end (lone x (vis-end x tt) F λ y → ended y (past-g x))) (map-few F) , ≺-trans {g} {c} {tq c} (past-g x) (≺-ext c [])
      where F = few-vis [ sub g ] x tt

    starts₁ : ∀ {c} → X c end → BC.Starts 1 q₁ (BC.Sched 1) (tq c ⊕ [ ix 1 ])
    starts₁ {c} x = BC.queued (s≤s z≤n) (past-b x) (inj₁ (tq c , ends₀ x , refl)) (inj₁ (tq c , ends₀ x , ≼-refl {tq c})) none
      where
        none : BC.Kth (_≺ tq c) (BC.Sched 1) 0 → ⊥
        none (inj₂ ())
        none (inj₁ (c′ , ec , lt)) with map-end-of (map-row (proj₁ (Tw.end-of ec)))
        ... | c₂ , y , refl with one-end x y
        ...   | refl = ≺-irrefl {tq c} lt

    dp-under : ∀ c → dp c ≡ c ⊕ (sub g ∷ ix 1 ∷ ix 0 ∷ [])
    dp-under c = trans (⊕-assoc (tq c) [ ix 1 ] [ ix 0 ]) (⊕-assoc c [ sub g ] (ix 1 ∷ ix 0 ∷ []))

  done-in : ∀ {c} → X c end → O (dp c) (out done)
  done-in {c} x = up (reached (Joining.lane Tw.ob₁ (1 , false , Tw.nth₁) (1 , tq c ⊕ [ ix 1 ] , (Tw.nth₁ , starts₁ x) ,
                                ((at-out , of-reach (tq c ⊕ [ ix 1 ]) 0 (done ∷ []) {dp c} {out done}) , ≺-ext (tq c ⊕ [ ix 1 ]) [])) (λ ()) tt)
                              (few-spread c-spread F)) F
                     (subst (p₁ ≺_) (sym (dp-under c)) (past-p₁ (sub g ∷ ix 1 ∷ ix 0 ∷ []) x)) tt
    where
      F : Few X (dp c)
      F = subst (Few X) (sym (dp-under c)) (few-vis (sub g ∷ ix 1 ∷ ix 0 ∷ []) x tt)

  over-in : Few X qf → O qf (out over)
  over-in F = reached (Joining.lane (on-out at-out , of-reach root 0 both {root ⊕ [ ix 1 ]} {out false}) tt
                        ((at-out , of-reach (root ⊕ (ix 1 ∷ ix 1 ∷ [])) 0 (over ∷ []) {qf} {out over}) , tt) (λ ()) tt) (Sp.few o-sp F)
