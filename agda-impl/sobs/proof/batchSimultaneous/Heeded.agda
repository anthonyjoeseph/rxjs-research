{-# OPTIONS --safe --guardedness #-}

-- WHAT THE BATCHER READS, row for row over the run it batches: each emit
-- under its own row; `over` as the instant of an emit ends, where no emit
-- was told since; `done` past the run's end, which ends the reading.
module sobs.proof.batchSimultaneous.Heeded where

open import Data.Bool using (Bool; true; false; T; not; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence)
open import Data.Bool.Properties using (T-≡)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; cold; of)
open import denotation.Position using (Pos; instant; ix; last; sub; shutAt; _∙_; _⊕_)
open import denotation.Events using (Timeline; ending; tape; start; <ᵖ-part)
open import denotation.EmissionSet using (EmissionSet; Den; Ev; out; skip; end; pin; Few; Truncate; Reach; InE; at-out; on-out; on-skip; at-skip; at-end;
  enter; ⟦_⟧; _≺_; _≼_; module Op; module Joining; module Merge; module Switch; module TakeWhile; Superseded)
open import denotation.Read using (Visible)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≺→≼; ≺-≼-≺; ≺-irrefl; ≺-absurd; ≼-or-≻; ≼-split)
open import denotation.Laws.Worlds using (InvAt; ⊕-assoc; ⊕-identityʳ; shut-after)
open import denotation.Laws.Worlds.Leaves using (of-reach)
open import library.DenRows using (merge-out; joiner-out)
open import sobs.implementation.Operators using (module Operators)
open import sobs.implementation.InstEmit using (IE)
open import library.Spread using (By; by-ext; by-trans; under-≺; few-down; Sp; sp-of; sp-cut; sp-trans; reached; join-spread;
  take-spread)
open import library.Readings using (inst-⊕)
open import sobs.proof.batchSimultaneous.Place using (up-lane; low-lane)
open import sobs.proof.batchSimultaneous.Told using (both; module Tell)

open Operators {C = Timeline} ending using (Read; emit; over; done; heed; going)

-- The end of the instant `e` is in, told to a leaf subscribed there.
by-shut : ∀ e zs → By e (shutAt e ⊕ zs)
by-shut (i ∙ p) zs = by-trans {i ∙ p} {shutAt (i ∙ p)} {shutAt (i ∙ p) ⊕ zs} (≺→≼ {i ∙ p} {shutAt (i ∙ p)} (shut-after (i ∙ p)) , refl) (by-ext (shutAt (i ∙ p)) zs)

shut-past : ∀ p → p ≺ (shutAt p ⊕ [ ix 0 ])
shut-past p = ≺-trans {p} {shutAt p} {shutAt p ⊕ [ ix 0 ]} (shut-after p) (≺-ext (shutAt p) {ix 0} [])

-- Where a lane subscribed at `s` has rows, whatever it reads.
shape : Pos → List Pos
shape s = (s ⊕ [ ix 0 ]) ∷ (s ⊕ [ ix 1 ]) ∷ (s ⊕ [ last ]) ∷ ((s ⊕ [ ix 0 ]) ⊕ [ ix 0 ]) ∷ ((s ⊕ [ ix 1 ]) ⊕ [ ix 0 ])
        ∷ (shutAt (up-lane s) ⊕ [ ix 0 ]) ∷ (shutAt (up-lane s) ⊕ [ ix 1 ]) ∷ (shutAt (up-lane s) ⊕ [ last ])
        ∷ (low-lane s ⊕ [ ix 0 ]) ∷ (low-lane s ⊕ [ last ]) ∷ []

module _ {A : Set} where
  -- Each row told, heeded.
  fH : Read A → Den (Read A)
  fH r = ⟦ heed r ⟧ []ᴬ

  -- An emit's two lanes.
  sB : IE A → Bool → Obs Timeline [] (Read A)
  sB e c = if c then cold (ending over) else of (emit e ∷ [])

  fB : IE A → Bool → Den (Read A)
  fB e c = ⟦ sB e c ⟧ []ᴬ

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

    lane-in : ∀ i s {q v k e} → enter (Op.of both) s q (out v) → enter (fB i v) (q ⊕ [ ix 1 ]) k e → k ∈ shape s × By s k
    lane-in i s (at-out , _) (at-out , _)                   = there (there (there (there (there (here refl))))) , shut-by s (ix 0)
    lane-in i s (at-out , _) (on-out at-skip , _)           = there (there (there (there (there (there (here refl)))))) , shut-by s (ix 1)
    lane-in i s (at-out , _) (on-out (on-skip at-end) , _)  = there (there (there (there (there (there (there (here refl))))))) , shut-by s last
    lane-in i s (on-out at-out , _) (at-out , _)            = there (there (there (there (there (there (there (there (here refl)))))))) , low-by s (ix 0)
    lane-in i s (on-out at-out , _) (on-out at-end , _)     = there (there (there (there (there (there (there (there (there (here refl))))))))) , low-by s last
    lane-in i s (on-out (on-out ()) , _) _

  emit-shape : ∀ i s {k e} → Merge.JoinT (fB i) (enter (Op.of both) s) k e → k ∈ shape s × By s k
  emit-shape i s (Joining.val (at-out , _))        = there (there (there (here refl))) , two s (ix 0) (ix 0)
  emit-shape i s (Joining.val (on-out at-out , _)) = there (there (there (there (here refl)))) , two s (ix 1) (ix 0)
  emit-shape i s (Joining.val (on-out (on-out ()) , _))
  emit-shape i s (Joining.step x)                  = outer-in s x
  emit-shape i s (Joining.opin x)                  = outer-in s x
  emit-shape i s (Joining.oend x _)                = outer-in s x
  emit-shape i s (Joining.opass x _)               = outer-in s x
  emit-shape i s (Joining.lane x _ (l , _) _ _)    = lane-in i s x l
  emit-shape i s (Joining.lend x _ (l , _) _ _ _)  = lane-in i s x l
  emit-shape i s (Joining.lpass x _ (l , _) _ _ _) = lane-in i s x l
  emit-shape i s (Joining.hand _ _ _ _ ())
  emit-shape i s (Joining.left x _ (l , _) _ _)    = lane-in i s x l
  emit-shape i s (Joining.run () _)
  emit-shape i s (Joining.rend () _ _)
  emit-shape i s (Joining.rpass () _ _)
  emit-shape i s (Joining.rhand () _)

  in-shape : ∀ (r : Read A) s {k e} → enter (fH r) s k e → k ∈ shape s × By s k
  in-shape over     s x       = one-in s x
  in-shape done     s x       = one-in s x
  in-shape (emit i) s (x , _) = emit-shape i s x

  -- What a lane shows.
  data LaneR (s : Pos) : Read A → Pos → Read A → Set where
    l-over : LaneR s over (s ⊕ [ ix 0 ]) over
    l-done : LaneR s done (s ⊕ [ ix 0 ]) done
    l-shut : ∀ {i} → LaneR s (emit i) (shutAt (up-lane s) ⊕ [ ix 0 ]) over
    l-emit : ∀ {i} → LaneR s (emit i) (low-lane s ⊕ [ ix 0 ]) (emit i)

  lane-out : ∀ r s {k r′} → enter (fH r) s k (out r′) → LaneR s r k r′
  lane-out over     s (at-out , _) = l-over
  lane-out over     s (on-out () , _)
  lane-out done     s (at-out , _) = l-done
  lane-out done     s (on-out () , _)
  lane-out (emit i) s x with merge-out (fB i) (Op.of both) s x
  ... | _ , true  , (at-out , _) , (at-out , _) , _        = l-shut
  ... | _ , true  , (at-out , _) , (on-out (on-skip ()) , _) , _
  ... | _ , true  , (on-out (on-out ()) , _) , _
  ... | _ , false , (on-out at-out , _) , (at-out , _) , _ = l-emit
  ... | _ , false , (on-out at-out , _) , (on-out () , _) , _
  ... | _ , false , (on-out (on-out ()) , _) , _

  private
    -- The leaf told of the instant's end, whole.
    leaf : Pos → EmissionSet (Read A)
    leaf p = InE (start (shutAt p) (tape (ending over)))

    leaf-reach : ∀ p {k e} → Reach (leaf p) k e
    leaf-reach p = (shutAt p ⊕ [ ix 0 ]) ∷ (shutAt p ⊕ [ ix 1 ]) ∷ (shutAt p ⊕ [ last ]) ∷ [] ,
      λ { at-out _ _ → here refl ; (on-out at-skip) _ _ → there (here refl) ; (on-out (on-skip at-end)) _ _ → there (there (here refl)) }

  -- An emit's lanes: its instant's end, and itself.
  lane-shut : ∀ i s → enter (fH (emit i)) s (shutAt (up-lane s) ⊕ [ ix 0 ]) (out over)
  lane-shut i s = Joining.lane (at-out , of-reach s 0 both {s ⊕ [ ix 0 ]} {out true}) tt
                  ((at-out , leaf-reach (up-lane s) {shutAt (up-lane s) ⊕ [ ix 0 ]} {out over}) , shut-past (up-lane s)) (λ ()) tt
                , shape s , λ x _ _ → proj₁ (emit-shape i s x)

  lane-emit : ∀ i s → enter (fH (emit i)) s (low-lane s ⊕ [ ix 0 ]) (out (emit i))
  lane-emit i s = Joining.lane (on-out at-out , of-reach s 0 both {s ⊕ [ ix 1 ]} {out false}) tt
                  ((at-out , of-reach (low-lane s) 0 (emit i ∷ []) {low-lane s ⊕ [ ix 0 ]} {out (emit i)}) , ≺-ext (low-lane s) []) (λ ()) tt
                , shape s , λ x _ _ → proj₁ (emit-shape i s x)

------------------------------------------------------------------------
-- The reading

module Reading {A : Set} (d : Den (IE A)) (p : Pos) {H₀ : Pos → Set} (I : InvAt H₀ (p ⊕ [ ix 1 ]) (enter d (p ⊕ [ ix 1 ]))) where
  open Tell d p I

  module MH = Switch fH O

  H : EmissionSet (Read A)
  H = Truncate MH.JoinT

  module TR = TakeWhile true going H

  R : EmissionSet (Read A)
  R = Truncate TR.TakeT

  h-sp : Sp (instant p) X MH.JoinT
  h-sp = sp-trans (sp-cut o-sp) (sp-of (join-spread fH O (λ _ → ⊤) (Superseded O) shape (λ {_} {r} _ → in-shape r)) λ ())

  r-sp : Sp (instant p) X TR.TakeT
  r-sp = sp-trans (sp-cut h-sp) (sp-of take-spread λ ())

  -- What is heeded.
  data HRow : Pos → Read A → Set where
    h-emit : ∀ {q i} → X q (out i) → HRow (rq q) (emit i)
    h-over : ∀ {q i} → X q (out i) → ¬ Superseded O (tq q) (oq q) → HRow (oq q) over
    h-done : ∀ {c} → X c end → HRow (dq c) done

  h-out : ∀ {k r} → H k (out r) → HRow k r
  h-out x with joiner-out fH O (λ _ → ⊤) (Superseded O) (proj₁ x)
  ... | _ , r , ox , _ , (l , _) , nc with o-out ox
  ...   | c-done y with lane-out r _ l
  ...     | l-done = h-done y
  h-out x | _ , r , ox , _ , (l , _) , nc | c-emit y with lane-out r _ l
  ...     | l-emit = h-emit y
  ...     | l-shut = h-over y nc

  -- Below an earlier step comes before the burst's end.
  before-last : ∀ m zs → ((m ⊕ [ ix 0 ]) ⊕ zs) ≺ (m ⊕ [ last ])
  before-last m zs = subst (_≺ (m ⊕ [ last ])) (sym (⊕-assoc m [ ix 0 ] zs)) (Equivalence.from T-≡ (<ᵖ-part m {ix 0} {last} zs [] refl))

  -- `done` is heeded before the switch ends.
  h-end : ∀ {y} → MH.JoinT y end → Σ Pos λ c → X c end × dq c ≺ y
  h-end {y} = λ { (Joining.oend _ dn) → go dn ; (Joining.lane _ _ _ _ ()) ; (Joining.lend _ _ _ _ _ dn) → go dn ; (Joining.run () _) ; (Joining.rend () _ _) }
    where
      go : MH.Done y → Σ Pos λ c → X c end × dq c ≺ y
      go ((z , oz , le) , _) with o-end oz
      ... | c , x , le′ = c , x ,
        ≺-≼-≺ {dq c} {z} {y} (≺-≼-≺ {dq c} {de c} {z} (subst (_≺ de c) (sym (⊕-assoc (dp c) [ ix 1 ] [ ix 0 ])) (before-last (tq c ⊕ [ ix 1 ]) (ix 1 ∷ ix 0 ∷ []))) le′) le

  -- The reading fails only past the run's end.
  failed : ∀ {k} → TR.Failed k → Σ Pos λ c → X c end × dq c ≺ k
  failed (_ , r , x , no , lt) = go no (h-out x) lt
    where
      go : ∀ {q k r} → T (not (going r)) → HRow q r → q ≺ k → Σ Pos λ c → X c end × dq c ≺ k
      go no (h-done x) lt = _ , x , lt

  -- Below a row of the run, one step at a time.
  rq-under : ∀ q → rq q ≡ q ⊕ (sub g ∷ ix 1 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ [])
  rq-under q = trans (⊕-assoc ((tq q ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) [ ix 1 ] _) (trans (⊕-assoc (tq q ⊕ [ ix 1 ]) [ ix 1 ] _) (trans (⊕-assoc (tq q) [ ix 1 ] _) (⊕-assoc q [ sub g ] _)))

  dq-under : ∀ c → dq c ≡ c ⊕ (sub g ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 0 ∷ [])
  dq-under c = trans (⊕-assoc (dp c) [ ix 1 ] _) (trans (⊕-assoc (tq c ⊕ [ ix 1 ]) [ ix 0 ] _) (trans (⊕-assoc (tq c) [ ix 1 ] _) (⊕-assoc c [ sub g ] _)))

  -- Emits are told in the run's order.
  told-back : ∀ {q e s e′} → X q e → X s e′ → tq q ≺ tq s → q ≺ s
  told-back {q} {s = s} x y lt with ≼-or-≻ s q
  ... | inj₂ h  = h
  ... | inj₁ le with ≼-split {s} {q} le
  ...   | inj₂ refl = ⊥-elim (≺-irrefl {tq q} lt)
  ...   | inj₁ sq   = ⊥-elim (≺-absurd {tq q} {tq s} lt (≺-trans {tq s} {q} {tq q} (under-≺ {X = X} (InvAt.flat I) {s} {q} _ y x sq) (≺-ext q [])))

  -- A row told is heeded in its lane, where nothing was told since.
  heed-in : ∀ {k r k′ r′} → O k (out r) → enter (fH r) (k ⊕ [ ix 1 ]) k′ (out r′) → (k ⊕ [ ix 1 ]) ≺ k′ → ¬ Superseded O k k′ → Few X k′ → H k′ (out r′)
  heed-in x l lt nc F = reached (Joining.lane x tt (l , lt) nc tt) (Sp.few h-sp F)

  emit-heard : ∀ {q i} → X q (out i) → H (rq q) (out (emit i))
  emit-heard {q} {i} x = heed-in (emit-in x) (lane-emit i s) on nc (subst (Few X) (sym (rq-under q)) (few-vis _ x tt))
    where
      s = tq q ⊕ [ ix 1 ]

      on : s ≺ rq q
      on = subst (s ≺_) (sym (trans (⊕-assoc (s ⊕ [ ix 1 ]) [ ix 1 ] _) (⊕-assoc s [ ix 1 ] _))) (≺-ext s (ix 1 ∷ ix 0 ∷ []))

      -- A later row's telling is past all under this one.
      apart : ∀ {q′ e} → X q′ e → q ≺ q′ → ∀ zs → ¬ (q′ ⊕ zs) ≺ rq q
      apart {q′} y lt zs h = ≺-absurd {rq q} {q′ ⊕ zs}
        (≺-≼-≺ {rq q} {q′} {q′ ⊕ zs} (subst (_≺ q′) (sym (rq-under q)) (under-≺ {X = X} (InvAt.flat I) {q} {q′} _ x y lt)) (proj₁ (by-ext q′ zs))) h

      nc : ¬ Superseded O (tq q) (rq q)
      nc (_ , _ , o , lt , h) with o-out o
      ... | c-emit y = apart y (told-back x y lt) [ sub g ] h
      ... | c-done {c} y with ≼-split {q} {c} (vis-end x tt y)
      ...   | inj₁ qc = apart y qc _ (subst (_≺ rq q) (dp-under c) h)
      ...   | inj₂ refl with InvAt.func I x y
      ...     | ()

  over-heard : ∀ {q i} → X q (out i) → ¬ Superseded O (tq q) (oq q) → Few X (oq q) → H (oq q) (out over)
  over-heard {q} {i} x nc F = heed-in (emit-in x) (lane-shut i s) on nc F
    where
      s = tq q ⊕ [ ix 1 ]

      on : s ≺ oq q
      on = ≺-trans {s} {up-lane s} {oq q} (≺-trans {s} {s ⊕ [ ix 0 ]} {up-lane s} (≺-ext s {ix 0} []) (≺-ext (s ⊕ [ ix 0 ]) {ix 1} [])) (shut-past (up-lane s))

  done-heard : ∀ {c} → X c end → H (dq c) (out done)
  done-heard {c} x = heed-in (done-in x) (at-out , of-reach s 0 (done ∷ []) {dq c} {out done}) (≺-ext s []) nc (subst (Few X) (sym (dq-under c)) (few-vis _ x tt))
    where
      s = dp c ⊕ [ ix 1 ]

      nc : ¬ Superseded O (dp c) (dq c)
      nc (_ , _ , o , lt , h) with o-out o
      ... | c-done y with one-end x y
      ...   | refl = ≺-irrefl {dp c} lt
      nc (_ , _ , o , lt , h) | c-emit {q} y with ≼-split {q} {c} (vis-end y tt x)
      ...   | inj₁ qc = ≺-absurd {tq q} {dp c} (≺-≼-≺ {tq q} {c} {dp c} (under-≺ {X = X} (InvAt.flat I) {q} {c} _ y x qc) (subst (c ≼_) (sym (dp-under c)) (proj₁ (by-ext c _)))) lt
      ...   | inj₂ refl with InvAt.func I y x
      ...     | ()

  -- WHAT IS READ.
  data RRow : Pos → Ev (Read A) → Set where
    r-emit : ∀ {q i} → X q (out i) → RRow (rq q) (out (emit i))
    r-over : ∀ {q i} → X q (out i) → ¬ Superseded O (tq q) (oq q) → RRow (oq q) (out over)
    r-done : ∀ {c} → X c end → RRow (dq c ⊕ [ ix 0 ]) (out done)
    r-end  : ∀ {c} → X c end → RRow (dq c ⊕ [ last ]) end

  r-row : ∀ {k e} → R k e → Visible e → RRow k e
  r-row (TakeWhile.pass x keep _ , _) _ = go keep (h-out x)
    where
      go : ∀ {k r} → T (going r) → HRow k r → RRow k (out r)
      go _ (h-emit y)    = r-emit y
      go _ (h-over y nc) = r-over y nc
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

  -- Under a row before the run's end no end is told.
  live-past : ∀ {q e} zs → X q e → (∀ {c} → X c end → q ≺ c) → Running (q ⊕ zs)
  live-past {q} zs x pr {c} y lt = ≺-irrefl {c} (≺-trans {c} {dq c} {c} (c-dq c) (≺-trans {dq c} {q ⊕ zs} {c} lt (under-≺ {X = X} (InvAt.flat I) {q} {c} zs x y (pr y))))

  live-under : ∀ {q v} zs → X q (out v) → Running (q ⊕ zs)
  live-under zs x = live-past zs x (val-end x)

  read-in : ∀ {k r} → H k (out r) → T (going r) → Running k → Few X k → R k (out r)
  read-in x go n F = reached (TakeWhile.pass x go (running n)) (Sp.few r-sp F)

  emit-read : ∀ {q i} → X q (out i) → R (rq q) (out (emit i))
  emit-read {q} x = read-in (emit-heard x) tt (subst Running (sym (rq-under q)) (live-under _ x)) (subst (Few X) (sym (rq-under q)) (few-vis _ x tt))

  over-read : ∀ {q i} → X q (out i) → ¬ Superseded O (tq q) (oq q) → Few X (oq q) → Running (oq q) → R (oq q) (out over)
  over-read x nc F n = read-in (over-heard x nc F) tt n F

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

  -- Where a row of the run has one read: where it is told, or, a value,
  -- at its first effect.
  data ReadAt (k : Pos) : Pos → Set where
    as-told : ReadAt k (tq k)
    as-val  : ReadAt k (tq k ⊕ [ ix 0 ])

  readat-inst : ∀ {k y} → ReadAt k y → instant y ≡ instant k
  readat-inst {k} as-told = inst-⊕ k [ sub g ]
  readat-inst {k} as-val  = trans (inst-⊕ (tq k) [ ix 0 ]) (inst-⊕ k [ sub g ])

  -- Every row of the run reached, before its end, has one read.
  own-row : ∀ {k e} → X k e → Few X k → (∀ {c} → X c end → k ≺ c) → Σ Pos λ y → Σ (Ev (Read A)) λ e″ → R y e″ × ReadAt k y
  own-row {k} {e} x Fk pr = go e x
    where
      skipped : O (tq k) skip → Σ Pos λ y → Σ (Ev (Read A)) λ e″ → R y e″ × ReadAt k y
      skipped o = tq k , skip , reached (TakeWhile.step (reached (Joining.step o) (Sp.few h-sp Fₜ)) (running (live-past [ sub g ] x pr))) (Sp.few r-sp Fₜ) , as-told
        where Fₜ = few-under [ sub g ] x Fk

      go : ∀ e → X k e → Σ Pos λ y → Σ (Ev (Read A)) λ e″ → R y e″ × ReadAt k y
      go (out w) y = tq k ⊕ [ ix 0 ] , skip , reached (TakeWhile.step (reached (Joining.val (emit-in y)) (Sp.few h-sp Fᵧ)) (running live′)) (Sp.few r-sp Fᵧ) , as-val
        where
          under : (tq k ⊕ [ ix 0 ]) ≡ k ⊕ (sub g ∷ ix 0 ∷ [])
          under = ⊕-assoc k [ sub g ] [ ix 0 ]
          live′ : Running (tq k ⊕ [ ix 0 ])
          live′ = subst Running (sym under) (live-past _ x pr)
          Fᵧ : Few X (tq k ⊕ [ ix 0 ])
          Fᵧ = subst (Few X) (sym under) (few-under _ x Fk)
      go skip    y = skipped (skip-in (inj₁ y) Fk λ z → ≺→≼ {k} (pr z))
      go (pin r) y = skipped (skip-in (inj₂ (r , y)) Fk λ z → ≺→≼ {k} (pr z))
      go end     y = ⊥-elim (≺-irrefl {k} (pr y))

  -- Every row of the run before one shown has one read in its instant.
  own-read : ∀ {k e q e′} → X k e → X q e′ → Visible e′ → k ≺ q → Σ Pos λ y → Σ (Ev (Read A)) λ e″ → R y e″ × instant y ≡ instant k
  own-read {k} {e} {q} x xq v lt = let (y , e″ , r , a) = own-row x (few-down {v = k} {q} (≺→≼ {k} {q} lt) F) pr in y , e″ , r , readat-inst a
    where
      F : Few X q
      F = subst (Few X) (⊕-identityʳ q) (few-vis [] xq v)

      pr : ∀ {c} → X c end → k ≺ c
      pr {c} y = ≺-≼-≺ {k} {q} {c} lt (vis-end xq v y)
