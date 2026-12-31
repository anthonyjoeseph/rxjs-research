{-# OPTIONS --safe --guardedness #-}

-- WHAT THE BATCHER IS TOLD, row for row over the run it batches, `X`:
-- each emit under its own row, and `done` past the run's end.  Few rows of
-- it lie where few of `X` do, and all in `X`'s instants or the one the
-- batcher subscribes in.
module sobs.proof.batchSimultaneous.Told where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ; _∷_ to _∷ᴬ_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (s≤s; z≤n)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.Bool.Properties using (T-≡)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

open import Tree using (Obs; of; map; connected)
open import denotation.Position using (Pos; instant; ix; last; sub; _⊕_)
open import denotation.Events using (Timeline; ending; <ᵖ-part)
open import denotation.EmissionSet using (EmissionSet; Den; DenEnv; Ev; out; skip; end; pin; hot; Bare; Proper; Few; Truncate; Rejoin; shown; heard; ended; late;
  MapT; map-out; map-skip; map-pin; map-end; at-out; on-out; at-end; enter; ⟦_⟧; _≺_; _≼_; module Op; module Joining; module Bounded; module Connect)
open import denotation.Read using (Visible)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≼-refl; ≼-split; ≺-≼-≺; ≺-irrefl; ≺-absurd)
open import denotation.Laws.Worlds using (InvAt; ⊕-assoc)
open import denotation.Laws.Worlds.Leaves using (of-reach; of-end)
open import library.ConcatTwo using (module Two)
open import library.DenRows using (bounded-out; conn-out; module Cat)
open import sobs.proof.common.Layers using (pinby-vis)
open import sobs.proof.batchSimultaneous.Place using (module Place)
open import sobs.implementation.Operators using (module Operators)
open import sobs.implementation.InstEmit using (IE)
open import library.Readings using (inst-⊕)
open import library.Spread using (before-source; By; by-ext; by-trans; past-sub; few-of; few-beneath; Spread; few-spread; Sp; sp-of; reached)

open Operators {C = Timeline} ending using (Read; emit; done; concatˢ)

both : List Bool
both = true ∷ false ∷ []

-- What the batcher's connect reads: the run's emits, then `done`.
body : ∀ {A : Set} → Obs Timeline (IE A ∷ []) (Read A)
body = concatˢ (map emit (connected (here refl))) (of (done ∷ []))

module Tell {A : Set} (d : Den (IE A)) (p : Pos) {H : Pos → Set} (I : InvAt H (p ⊕ [ ix 1 ]) (enter d (p ⊕ [ ix 1 ]))) where
  open Place p public

  X : EmissionSet (IE A)
  X = enter d src

  ----------------------------------------------------------------------
  -- The run batched

  past : ∀ {q e} → X q e → src ≺ q
  past = past-sub I

  vis-end : ∀ {q e c} → X q e → Visible e → X c end → q ≼ c
  vis-end x vi y cq = pinby-vis vi (InvAt.quiet I y x cq)

  one-end : ∀ {c c′} → X c end → X c′ end → c ≡ c′
  one-end {c} {c′} x y with ≼-split {c} {c′} (vis-end x tt y)
  ... | inj₂ eq = eq
  ... | inj₁ lt = ⊥-elim (vis-end y tt x lt)

  -- A value comes before the end.
  val-end : ∀ {q v c} → X q (out v) → X c end → q ≺ c
  val-end {q} {c = c} x y with ≼-split {q} {c} (vis-end x tt y)
  ... | inj₁ h    = h
  ... | inj₂ refl with InvAt.func I x y
  ...   | ()

  -- Few rows at one shown, few at all under it.
  few-under : ∀ {q e} zs → X q e → Few X q → Few X (q ⊕ zs)
  few-under {q} zs = few-beneath {X = X} (InvAt.flat I) {q} zs

  few-vis : ∀ {q e} zs → X q e → Visible e → Few X (q ⊕ zs)
  few-vis zs x v = few-under zs x (few-of d src x v)

  ----------------------------------------------------------------------
  -- The run, handed on

  past-g : ∀ {q e} → X q e → g ≺ q
  past-g {q} x = ≺-trans {g} {src} {q} (subst (_≺ src) (sym (trans (⊕-assoc b [ ix 0 ] [ ix 1 ]) (⊕-assoc p [ ix 0 ] (ix 0 ∷ ix 1 ∷ [])))) (before-source p (ix 0 ∷ ix 1 ∷ []))) (past x)

  past-b : ∀ {q e} → X q e → q₁ ≺ tq q
  past-b {q} x = ≺-trans {q₁} {q} {tq q} (≺-trans {q₁} {src} {q} (subst (_≺ src) (sym (⊕-assoc p [ ix 0 ] [ ix 1 ])) (before-source p [ ix 1 ])) (past x)) (≺-ext q [])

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

  sC : Bool → Obs Timeline (IE A ∷ []) (Read A)
  sC c = if c then map emit (connected (here refl)) else of (done ∷ [])

  fC : Bool → Den (Read A)
  fC c = ⟦ sC c ⟧ ρ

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
      ... | refl with lanes Tw.ob₁ (1 , false , Tw.nth₁) (≺-≼-≺ {q₁} {b ⊕ [ last ]} {y} (Equivalence.from T-≡ (<ᵖ-part b {ix 1} {last} [] [] refl)) le) (λ ())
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
  -- The connect

  module Cn = Connect d (λ h → ⟦ body ⟧ (h ∷ᴬ []ᴬ)) p

  O : EmissionSet (Read A)
  O = Truncate Cn.ConnT

  o-out : ∀ {k r} → O k (out r) → CRow k r
  o-out x = c-out (conn-out d (λ h → ⟦ body ⟧ (h ∷ᴬ []ᴬ)) p x)

  o-end : ∀ {y} → O y end → Σ Pos λ c → X c end × de c ≼ y
  o-end (Cn.body w , _) = c-end (proj₁ w)

  o-at : Pos → List Pos
  o-at q = (q ⊕ [ ix 0 ]) ∷ c-at q

  o-spread : Spread X Cn.ConnT c-base o-at
  o-spread (Cn.body x) with c-spread (proj₁ x)
  ... | inj₁ m                       = inj₁ m
  ... | inj₂ (q , _ , y , m , by)    = inj₂ (q , _ , y , there m , by)
  o-spread (Cn.burst {k} x _)    = inj₂ (k , _ , x , here refl , by-ext k [ ix 0 ])
  o-spread (Cn.echo {k} x _ _ _) = inj₂ (k , _ , x , here refl , by-ext k [ ix 0 ])
  o-spread (Cn.kept {k} x _ _ _) = inj₂ (k , _ , x , here refl , by-ext k [ ix 0 ])

  o-sp : Sp (instant p) X Cn.ConnT
  o-sp = sp-of o-spread fr
    where
      fr : ∀ {k} → k ∈ c-base → instant k ≡ instant p
      fr (here refl)                 = trans (inst-⊕ (b ⊕ [ ix 0 ]) [ ix 0 ]) (trans (inst-⊕ b [ ix 0 ]) (inst-⊕ p [ ix 0 ]))
      fr (there (here refl))         = trans (inst-⊕ q₁ [ ix 0 ]) (trans (inst-⊕ b [ ix 1 ]) (inst-⊕ p [ ix 0 ]))
      fr (there (there (here refl))) = trans (inst-⊕ b [ last ]) (inst-⊕ p [ ix 0 ])

  ----------------------------------------------------------------------
  -- The run's rows, told

  private
    map-few : ∀ {w} → Few X w → Few (MapT emit (enter h₀ g)) w
    map-few F = let (ks , h) = hot-few F in ks , λ { (map-out x) → h (proj₁ x) ; (map-skip x) → h (proj₁ x) ; (map-pin x) → h (proj₁ x) ; (map-end x) → h (proj₁ x) }

    -- A row of the body is one of the whole.
    up : ∀ {k e} → C k e → Few X k → O k e
    up x F = reached (Cn.body x) (Sp.few o-sp F)

    -- A row of the run, read by the body's first lane.
    lane₀ : ∀ {q e e′} → X q e → Few X (tq q) → MapT emit (enter h₀ g) (tq q) e′ → denotation.EmissionSet.Work e′ → O (tq q) e′
    lane₀ {q} x F y w = up (reached (Joining.lane Tw.ob₀ (0 , true , Tw.nth₀) (0 , g , Tw.sub₀ , (reached y (map-few F) , ≺-trans {g} {q} {tq q} (past-g x) (≺-ext q []))) (λ ()) w)
                                    (few-spread c-spread F)) F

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
    where
      F : Few X (dp c)
      F = subst (Few X) (sym (dp-under c)) (few-vis (sub g ∷ ix 1 ∷ ix 0 ∷ []) x tt)
