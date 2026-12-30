{-# OPTIONS --safe --guardedness #-}

-- WHAT THE BATCHER READS, row for row over the run it batches: a value
-- under its own row; `over` as the instant of a `begin` ends, and past the
-- subscribe burst; `done` past the run's end, which ends the reading.
module simultaneous.Heeded where

open import Data.Bool using (Bool; true; false; T; not; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Data.Bool.Properties using (T-≡)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; cold; of)
open import denotation.Position using (Pos; Path; frame; root; instant; ix; last; sub; shutAt; _∙_; _⊕_)
open import denotation.Events using (Timeline; ending; tape; start; <ᵖ-part)
open import denotation.EmissionSet using (EmissionSet; Den; Ev; out; skip; end; pin; Few; Truncate; Reach; InE; at-out; on-out; on-skip; at-skip; at-end;
  enter; ⟦_⟧; _≺_; _≼_; module Op; module Joining; module Merge; module TakeWhile)
open import denotation.Read using (Visible)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≺→≼; ≼-refl; ≼-trans; ≺-≼-≺; ≼-≺-≺; ≺-irrefl; ≼-split)
open import denotation.Laws.Worlds using (InvAt; Hots; ⊕-assoc; ⊕-identityʳ; shut-after)
open import denotation.Laws.Worlds.Leaves using (of-reach; of-end)
open import denotation.Laws.Cut using (ix-asc)
open import simultaneous.InstEmit using (value; begin)
open import simultaneous.Layers using (at)
open import simultaneous.Led using (under-≺)
open import simultaneous.DenRows using (merge-out)
open import simultaneous.Readings using (core)
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.Spread using (By; by-refl; by-ext; by-trans; Spread; few-spread; few-down; Sp; sp-of; sp-cut; sp-trans; reached; merge-spread; take-spread)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.Told using (both; module Tell)

open Elaborate {C = Timeline} ending using (IE; Read; emit; over; done; heed; going; reads; told)

-- The end of the instant `e` is in, told to a leaf subscribed there.
by-shut : ∀ e zs → By e (shutAt e ⊕ zs)
by-shut (i ∙ p) zs = by-trans {i ∙ p} {shutAt (i ∙ p)} {shutAt (i ∙ p) ⊕ zs} (≺→≼ {i ∙ p} {shutAt (i ∙ p)} (shut-after (i ∙ p)) , refl) (by-ext (shutAt (i ∙ p)) zs)

shut-past : ∀ p → p ≺ (shutAt p ⊕ [ ix 0 ])
shut-past p = ≺-trans {p} {shutAt p} {shutAt p ⊕ [ ix 0 ]} (shut-after p) (≺-ext (shutAt p) {ix 0} [])

-- Where a lane subscribed at `s` has rows, whatever it reads.
up-lane low-lane : Pos → Pos
up-lane s  = (s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]
low-lane s = (s ⊕ [ ix 1 ]) ⊕ [ ix 1 ]

shape : Pos → List Pos
shape s = (s ⊕ [ ix 0 ]) ∷ (s ⊕ [ ix 1 ]) ∷ (s ⊕ [ last ]) ∷ ((s ⊕ [ ix 0 ]) ⊕ [ ix 0 ]) ∷ ((s ⊕ [ ix 1 ]) ⊕ [ ix 0 ])
        ∷ (shutAt (up-lane s) ⊕ [ ix 0 ]) ∷ (shutAt (up-lane s) ⊕ [ ix 1 ]) ∷ (shutAt (up-lane s) ⊕ [ last ])
        ∷ (low-lane s ⊕ [ ix 0 ]) ∷ (low-lane s ⊕ [ last ]) ∷ []

module _ {A : Set} where
  -- Each row told, heeded.
  fH : Read A → Den (Read A)
  fH r = ⟦ heed r ⟧ []ᴬ

  -- A begin's two lanes.
  fB : Bool → Den (Read A)
  fB c = ⟦ if c then cold (ending over) else of (emit begin ∷ []) ⟧ []ᴬ

  private
    two : ∀ s l l′ → By s ((s ⊕ [ l ]) ⊕ [ l′ ])
    two s l l′ = by-trans {s} {s ⊕ [ l ]} {(s ⊕ [ l ]) ⊕ [ l′ ]} (by-ext s [ l ]) (by-ext (s ⊕ [ l ]) [ l′ ])

    shut-by : ∀ s l → By s (shutAt (up-lane s) ⊕ [ l ])
    shut-by s l = by-trans {s} {up-lane s} {shutAt (up-lane s) ⊕ [ l ]} (two s (ix 0) (ix 1)) (by-shut (up-lane s) [ l ])

    low-by : ∀ s l → By s (low-lane s ⊕ [ l ])
    low-by s l = by-trans {s} {low-lane s} {low-lane s ⊕ [ l ]} (two s (ix 1) (ix 1)) (by-ext (low-lane s) [ l ])

    one-in : ∀ {r : Read A} s {k e} → enter (Op.of (r ∷ [])) s k e → k ∈ shape s × By s k
    one-in s (at-out , _)        = here refl , by-ext s [ ix 0 ]
    one-in s (on-out at-end , _) = there (there (here refl)) , by-ext s [ last ]

    outer-in : ∀ s {k e} → enter (Op.of both) s k e → k ∈ shape s × By s k
    outer-in s (at-out , _)                 = here refl , by-ext s [ ix 0 ]
    outer-in s (on-out at-out , _)          = there (here refl) , by-ext s [ ix 1 ]
    outer-in s (on-out (on-out at-end) , _) = there (there (here refl)) , by-ext s [ last ]

    lane-in : ∀ s {q v k e} → enter (Op.of both) s q (out v) → enter (fB v) (q ⊕ [ ix 1 ]) k e → k ∈ shape s × By s k
    lane-in s (at-out , _) (at-out , _)                   = there (there (there (there (there (here refl))))) , shut-by s (ix 0)
    lane-in s (at-out , _) (on-out at-skip , _)           = there (there (there (there (there (there (here refl)))))) , shut-by s (ix 1)
    lane-in s (at-out , _) (on-out (on-skip at-end) , _)  = there (there (there (there (there (there (there (here refl))))))) , shut-by s last
    lane-in s (on-out at-out , _) (at-out , _)            = there (there (there (there (there (there (there (there (here refl)))))))) , low-by s (ix 0)
    lane-in s (on-out at-out , _) (on-out at-end , _)     = there (there (there (there (there (there (there (there (there (here refl))))))))) , low-by s last
    lane-in s (on-out (on-out ()) , _) _

  begin-in : ∀ s {k e} → Merge.JoinT fB (enter (Op.of both) s) k e → k ∈ shape s × By s k
  begin-in s (Joining.val (at-out , _))        = there (there (there (here refl))) , two s (ix 0) (ix 0)
  begin-in s (Joining.val (on-out at-out , _)) = there (there (there (there (here refl)))) , two s (ix 1) (ix 0)
  begin-in s (Joining.val (on-out (on-out ()) , _))
  begin-in s (Joining.step x)                  = outer-in s x
  begin-in s (Joining.opin x)                  = outer-in s x
  begin-in s (Joining.oend x _)                = outer-in s x
  begin-in s (Joining.opass x _)               = outer-in s x
  begin-in s (Joining.lane x _ (l , _) _ _)    = lane-in s x l
  begin-in s (Joining.lend x _ (l , _) _ _ _)  = lane-in s x l
  begin-in s (Joining.lpass x _ (l , _) _ _ _) = lane-in s x l
  begin-in s (Joining.hand _ _ _ _ ())
  begin-in s (Joining.left x _ (l , _) _ _)    = lane-in s x l
  begin-in s (Joining.run () _)
  begin-in s (Joining.rend () _ _)
  begin-in s (Joining.rpass () _ _)
  begin-in s (Joining.rhand () _)

  in-shape : ∀ (r : Read A) s {k e} → enter (fH r) s k e → k ∈ shape s × By s k
  in-shape (emit (value a)) s x       = one-in s x
  in-shape over             s x       = one-in s x
  in-shape done             s x       = one-in s x
  in-shape (emit begin)     s (x , _) = begin-in s x

  -- What a lane shows.
  data LaneR (s : Pos) : Read A → Pos → Read A → Set where
    l-self : ∀ {r} → LaneR s r (s ⊕ [ ix 0 ]) r
    l-over : LaneR s (emit begin) (shutAt (up-lane s) ⊕ [ ix 0 ]) over
    l-beg  : LaneR s (emit begin) (low-lane s ⊕ [ ix 0 ]) (emit begin)

  -- It shows it in its instant.
  lane-by : ∀ s {r k r′} → LaneR s r k r′ → By s k
  lane-by s l-self = by-ext s [ ix 0 ]
  lane-by s l-over = shut-by s (ix 0)
  lane-by s l-beg  = low-by s (ix 0)

  lane-out : ∀ r s {k r′} → enter (fH r) s k (out r′) → LaneR s r k r′
  lane-out (emit (value a)) s (at-out , _) = l-self
  lane-out (emit (value a)) s (on-out () , _)
  lane-out over             s (at-out , _) = l-self
  lane-out over             s (on-out () , _)
  lane-out done             s (at-out , _) = l-self
  lane-out done             s (on-out () , _)
  lane-out (emit begin)     s x with merge-out fB (Op.of both) s x
  ... | _ , true  , (at-out , _) , (at-out , _) , _        = l-over
  ... | _ , true  , (at-out , _) , (on-out (on-skip ()) , _) , _
  ... | _ , true  , (on-out (on-out ()) , _) , _
  ... | _ , false , (on-out at-out , _) , (at-out , _) , _ = l-beg
  ... | _ , false , (on-out at-out , _) , (on-out () , _) , _
  ... | _ , false , (on-out (on-out ()) , _) , _

  private
    -- The leaf told of the instant's end, whole.
    leaf : Pos → EmissionSet (Read A)
    leaf p = InE (start (shutAt p) (tape (ending over)))

    leaf-reach : ∀ p {k e} → Reach (leaf p) k e
    leaf-reach p = (shutAt p ⊕ [ ix 0 ]) ∷ (shutAt p ⊕ [ ix 1 ]) ∷ (shutAt p ⊕ [ last ]) ∷ [] ,
      λ { at-out _ _ → here refl ; (on-out at-skip) _ _ → there (here refl) ; (on-out (on-skip at-end)) _ _ → there (there (here refl)) }

  -- A begin's lane tells its instant's end.
  lane-over : ∀ s → enter (fH (emit begin)) s (shutAt (up-lane s) ⊕ [ ix 0 ]) (out over)
  lane-over s = Joining.lane (at-out , of-reach s 0 both {s ⊕ [ ix 0 ]} {out true}) tt
                  ((at-out , leaf-reach (up-lane s) {shutAt (up-lane s) ⊕ [ ix 0 ]} {out over}) , shut-past (up-lane s)) (λ ()) tt
                , shape s , λ x _ _ → proj₁ (begin-in s x)

------------------------------------------------------------------------
-- The reading

module Reading {A : Set} (e₀ : Obs Timeline [] (IE A)) (I : InvAt (Hots []ᴬ) core (enter (⟦ e₀ ⟧ []ᴬ) core)) where
  open Tell e₀ I

  told₀ : Den (Read A)
  told₀ = ⟦ told e₀ ⟧ []ᴬ

  module MH = Merge fH O

  H : EmissionSet (Read A)
  H = Truncate MH.JoinT

  module TR = TakeWhile true going H

  R : EmissionSet (Read A)
  R = at (reads e₀)

  -- A row told, as its lane shows it; and the frame's end, and the run's.
  hp : Pos → Pos
  hp k = (k ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

  rq oq dq : Pos → Pos
  rq q = hp (tq q)
  oq q = shutAt (up-lane (tq q ⊕ [ ix 1 ])) ⊕ [ ix 0 ]
  dq c = hp (dp c)

  qh : Pos
  qh = hp qf

  h-sp : Sp X MH.JoinT
  h-sp = sp-trans (sp-cut o-sp) (sp-of (merge-spread fH O shape in-shape) λ ())

  r-sp : Sp X TR.TakeT
  r-sp = sp-trans (sp-cut h-sp) (sp-of take-spread λ ())

  -- What is heeded.
  data HRow : Pos → Read A → Set where
    h-val  : ∀ {q a} → X q (out (value a)) → HRow (rq q) (emit (value a))
    h-beg  : ∀ {q k} → X q (out begin) → By q k → HRow k (emit begin)
    h-over : ∀ {q} → X q (out begin) → HRow (oq q) over
    h-frm  : HRow qh over
    h-done : ∀ {c} → X c end → HRow (dq c) done

  -- The lane of a row told runs in that row's instant.
  in-lane : ∀ q {r k r′} → LaneR {A} (tq q ⊕ [ ix 1 ]) r k r′ → By q k
  in-lane q {k = k} l = by-trans {q} {tq q ⊕ [ ix 1 ]} {k} (by-trans {q} {tq q} {tq q ⊕ [ ix 1 ]} (by-ext q [ sub g ]) (by-ext (tq q) [ ix 1 ])) (lane-by (tq q ⊕ [ ix 1 ]) l)

  h-out : ∀ {k r} → H k (out r) → HRow k r
  h-out x with merge-out fH told₀ root x
  ... | _ , r , ox , l , _ with o-out ox
  ...   | o-over with lane-out r _ l
  ...     | l-self = h-frm
  h-out x | _ , r , ox , l , _ | o-done y with lane-out r _ l
  ...     | l-self = h-done y
  h-out x | _ , r , ox , l , _ | o-emit {v = value a} y with lane-out r _ l
  ...     | l-self = h-val y
  h-out x | _ , r , ox , l , _ | o-emit {q} {v = begin} y with lane-out r _ l
  ...     | l@l-self = h-beg y (in-lane q l)
  ...     | l-over   = h-over y
  ...     | l@l-beg  = h-beg y (in-lane q l)

  -- Below an earlier step comes before the burst's end.
  before-last : ∀ m zs → ((m ⊕ [ ix 0 ]) ⊕ zs) ≺ (m ⊕ [ last ])
  before-last m zs = subst (_≺ (m ⊕ [ last ])) (sym (⊕-assoc m [ ix 0 ] zs)) (Equivalence.from T-≡ (<ᵖ-part m {ix 0} {last} zs [] refl))

  hp-under : ∀ k → hp k ≡ k ⊕ (ix 1 ∷ ix 0 ∷ [])
  hp-under k = ⊕-assoc k [ ix 1 ] [ ix 0 ]

  -- `done` is heeded before the merge ends.
  h-end : ∀ {y} → MH.JoinT y end → Σ Pos λ c → X c end × dq c ≺ y
  h-end {y} = λ { (Joining.oend _ dn) → go dn ; (Joining.lane _ _ _ _ ()) ; (Joining.lend _ _ _ _ _ dn) → go dn ; (Joining.run () _) ; (Joining.rend () _ _) }
    where
      go : MH.Done y → Σ Pos λ c → X c end × dq c ≺ y
      go ((z , oz , le) , _) with o-end (proj₁ oz)
      ... | c , x , le′ = c , x ,
        ≺-≼-≺ {dq c} {z} {y} (≺-≼-≺ {dq c} {de c} {z} (subst (_≺ de c) (sym (hp-under (dp c))) (before-last (tq c ⊕ [ ix 1 ]) (ix 1 ∷ ix 0 ∷ []))) le′) le

  -- The reading fails only past the run's end.
  failed : ∀ {k} → TR.Failed k → Σ Pos λ c → X c end × dq c ≺ k
  failed (_ , r , x , no , lt) = go no (h-out x) lt
    where
      go : ∀ {q k r} → T (not (going r)) → HRow q r → q ≺ k → Σ Pos λ c → X c end × dq c ≺ k
      go no (h-done x) lt = _ , x , lt

  -- Below a row of the run, one step at a time.
  rq-under : ∀ q → rq q ≡ q ⊕ (sub g ∷ ix 1 ∷ ix 0 ∷ [])
  rq-under q = trans (hp-under (tq q)) (⊕-assoc q [ sub g ] _)

  dq-under : ∀ c → dq c ≡ c ⊕ (sub g ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 0 ∷ [])
  dq-under c = trans (hp-under (dp c)) (trans (⊕-assoc (tq c ⊕ [ ix 1 ]) [ ix 0 ] _) (trans (⊕-assoc (tq c) [ ix 1 ] _) (⊕-assoc c [ sub g ] _)))

  -- A row told is heeded in its lane.
  heed-in : ∀ {k r k′ r′} → O k (out r) → enter (fH r) (k ⊕ [ ix 1 ]) k′ (out r′) → (k ⊕ [ ix 1 ]) ≺ k′ → Few X k′ → H k′ (out r′)
  heed-in x l lt F = reached (Joining.lane x tt (l , lt) (λ ()) tt) (Sp.few h-sp F)

  private
    single : ∀ {r : Read A} s → enter (Op.of (r ∷ [])) s (s ⊕ [ ix 0 ]) (out r)
    single {r} s = at-out , of-reach s 0 (r ∷ []) {s ⊕ [ ix 0 ]} {out r}

    lane-past : ∀ s → s ≺ (s ⊕ [ ix 0 ])
    lane-past s = ≺-ext s []

  val-heard : ∀ {q a} → X q (out (value a)) → H (rq q) (out (emit (value a)))
  val-heard {q} x = heed-in (emit-in x) (single (tq q ⊕ [ ix 1 ])) (lane-past (tq q ⊕ [ ix 1 ])) (subst (Few X) (sym (rq-under q)) (few-vis _ x tt))

  over-heard : ∀ {q} → X q (out begin) → Few X (oq q) → H (oq q) (out over)
  over-heard {q} x F = heed-in (emit-in x) (lane-over s) past-lane F
    where
      s = tq q ⊕ [ ix 1 ]
      past-lane : s ≺ oq q
      past-lane = ≺-trans {s} {up-lane s} {oq q} (≺-trans {s} {s ⊕ [ ix 0 ]} {up-lane s} (≺-ext s {ix 0} []) (≺-ext (s ⊕ [ ix 0 ]) {ix 1} [])) (shut-past (up-lane s))

  frame-heard : Few X qh → H qh (out over)
  frame-heard F = heed-in (over-in (few-down {v = qf} {qh} (λ ()) F)) (single (qf ⊕ [ ix 1 ])) tt F

  done-heard : ∀ {c} → X c end → H (dq c) (out done)
  done-heard {c} x = heed-in (done-in x) (single (dp c ⊕ [ ix 1 ])) (lane-past (dp c ⊕ [ ix 1 ])) (subst (Few X) (sym (dq-under c)) (few-vis _ x tt))

  -- WHAT IS READ.
  data RRow : Pos → Ev (Read A) → Set where
    r-val  : ∀ {q a} → X q (out (value a)) → RRow (rq q) (out (emit (value a)))
    r-beg  : ∀ {q k} → X q (out begin) → By q k → RRow k (out (emit begin))
    r-over : ∀ {q} → X q (out begin) → RRow (oq q) (out over)
    r-frm  : RRow qh (out over)
    r-done : ∀ {c} → X c end → RRow (dq c ⊕ [ ix 0 ]) (out done)
    r-end  : ∀ {c} → X c end → RRow (dq c ⊕ [ last ]) end

  r-row : ∀ {k e} → R k e → Visible e → RRow k e
  r-row (TakeWhile.pass x keep _ , _) _ = go keep (h-out x)
    where
      go : ∀ {k r} → T (going r) → HRow k r → RRow k (out r)
      go _ (h-val y)  = r-val y
      go _ (h-beg y by) = r-beg y by
      go _ (h-over y) = r-over y
      go _ h-frm      = r-frm
      go () (h-done _)
  r-row (TakeWhile.fail x no _ _ , _) _ = go no (h-out x)
    where
      go : ∀ {k r} → T (not (going r)) → HRow k r → RRow (k ⊕ [ ix 0 ]) (out r)
      go _ (h-done y) = r-done y
  r-row (TakeWhile.stop x no _ , _) _ = go no (h-out x)
    where
      go : ∀ {k r} → T (not (going r)) → HRow k r → RRow (k ⊕ [ last ]) end
      go _ (h-done y) = r-end y
  r-row (TakeWhile.step _ _ , _) ()
  r-row (TakeWhile.left _ _ _ , _) ()
  r-row (TakeWhile.tend x nf , _) _ with h-end (proj₁ x)
  ... | c , y , lt = ⊥-elim (nf (dq c , done , done-heard y , tt , lt))

  ----------------------------------------------------------------------
  -- Back up

  -- No end of the run is told before `k`.
  Running : Pos → Set
  Running k = ∀ {c} → X c end → ¬ (dq c ≺ k)

  running : ∀ {k} → Running k → ¬ TR.Failed k
  running n f with failed f
  ... | _ , x , lt = n x lt

  c-dq : ∀ c → c ≺ dq c
  c-dq c = subst (c ≺_) (sym (dq-under c)) (≺-ext c _)

  -- Nothing at or before a row shown is past the end.
  live : ∀ {q e k} → X q e → Visible e → k ≼ q → Running k
  live {q} {k = k} x v le {c} y lt = vis-end x v y (≺-trans {c} {dq c} {q} (c-dq c) (≺-≼-≺ {dq c} {k} {q} lt le))

  -- Under a value there is no end, so before all told past one.
  live-under : ∀ {q v} zs → X q (out v) → Running (q ⊕ zs)
  live-under {q} zs x {c} y lt with ≼-split {q} {c} (vis-end x tt y)
  ... | inj₁ qc = ≺-irrefl {c} (≺-trans {c} {dq c} {c} (c-dq c) (≺-trans {dq c} {q ⊕ zs} {c} lt (under-≺ {X = X} (InvAt.flat I) {q} {c} zs x y qc)))
  ... | inj₂ refl with InvAt.func I x y
  ...   | ()

  read-in : ∀ {k r} → H k (out r) → T (going r) → Running k → Few X k → R k (out r)
  read-in x go n F = reached (TakeWhile.pass x go (running n)) (Sp.few r-sp F)

  val-in : ∀ {q a} → X q (out (value a)) → R (rq q) (out (emit (value a)))
  val-in {q} x = read-in (val-heard x) tt (subst Running (sym (rq-under q)) (live-under _ x)) (subst (Few X) (sym (rq-under q)) (few-vis _ x tt))

  over-read : ∀ {q} → X q (out begin) → Few X (oq q) → Running (oq q) → R (oq q) (out over)
  over-read x F n = read-in (over-heard x F) tt n F

  frame-read : Few X qh → Running qh → R qh (out over)
  frame-read F n = read-in (frame-heard F) tt n F

  private
    alone : ∀ {c} → X c end → Running (dq c)
    alone {c} x y lt with one-end x y
    ... | refl = ≺-irrefl {dq c} lt

    end-few : ∀ {c} l → X c end → Few X (dq c ⊕ [ l ])
    end-few {c} l x = subst (Few X) (sym (trans (cong (_⊕ [ l ]) (dq-under c)) (⊕-assoc c _ [ l ]))) (few-vis _ x tt)

  done-read : ∀ {c} → X c end → R (dq c ⊕ [ ix 0 ]) (out done)
  done-read x = reached (TakeWhile.fail (done-heard x) tt (running (alone x)) tt) (Sp.few r-sp (end-few (ix 0) x))

  end-read : ∀ {c} → X c end → R (dq c ⊕ [ last ]) end
  end-read x = reached (TakeWhile.stop (done-heard x) tt (running (alone x))) (Sp.few r-sp (end-few last x))

  -- Every row of the run before one shown has one read in its instant.
  own-read : ∀ {k e q e′} → X k e → X q e′ → Visible e′ → k ≺ q → Σ Pos λ y → Σ (Ev (Read A)) λ e″ → R y e″ × instant y ≡ instant k
  own-read {k} {e} {q} x xq v lt = go e x
    where
      F : Few X q
      F = subst (Few X) (⊕-identityʳ q) (few-vis [] xq v)

      Fk : Few X k
      Fk = few-down {v = k} {q} (≺→≼ {k} {q} lt) F

      -- What lies under `k` lies before `q`.
      low : ∀ zs → (k ⊕ zs) ≺ q
      low zs = under-≺ {X = X} (InvAt.flat I) {k} {q} zs x xq lt

      pr : ∀ {c} → X c end → k ≼ c
      pr {c} y ck = vis-end xq v y (≺-trans {c} {k} {q} ck lt)

      skipped : O (tq k) skip → Σ Pos λ y → Σ (Ev (Read A)) λ e″ → R y e″ × instant y ≡ instant k
      skipped o = tq k , skip , reached (TakeWhile.step (reached (Joining.step o) (Sp.few h-sp Fₜ)) (running (live xq v (≺→≼ {tq k} {q} (low _))))) (Sp.few r-sp Fₜ)
                , inst-⊕ k [ sub g ]
        where Fₜ = few-under [ sub g ] x Fk

      go : ∀ e → X k e → Σ Pos λ y → Σ (Ev (Read A)) λ e″ → R y e″ × instant y ≡ instant k
      go (out w) x = y , skip , reached (TakeWhile.step (reached (Joining.val (emit-in x)) (Sp.few h-sp Fᵧ)) (running (live xq v (≺→≼ {y} {q} low′)))) (Sp.few r-sp Fᵧ)
                   , trans (inst-⊕ (tq k) [ ix 0 ]) (inst-⊕ k [ sub g ])
        where
          y = tq k ⊕ [ ix 0 ]
          low′ : y ≺ q
          low′ = subst (_≺ q) (sym (⊕-assoc k [ sub g ] [ ix 0 ])) (low _)
          Fᵧ : Few X y
          Fᵧ = few-down {v = y} {q} (≺→≼ {y} {q} low′) F
      go skip    x = skipped (skip-in (inj₁ x) Fk pr)
      go (pin r) x = skipped (skip-in (inj₂ (r , x)) Fk pr)
      go end     x = ⊥-elim (vis-end xq v x lt)
