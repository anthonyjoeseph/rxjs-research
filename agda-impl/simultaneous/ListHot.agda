{-# OPTIONS --safe --guardedness #-}

-- THE HOT A CONNECT LISTS, one table per cut (`listHot`): its source's
-- rows, in its source's world, exactly the source's meaning at that cut.
-- And its body is admissible wherever the connect is (`admits-body`).
module simultaneous.ListHot where

open import Data.Bool using (Bool; T; true; false)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; mergeᶠ; switchᶠ; exhaustᶠ; Later; cold; empty; of; map; scan; takeWhile; flatMap;
  connect; connected; defer)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; inside; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Ev; module TakeWhile; Rejoin; _≺_; _≼_; enter; Proper; module Op; module Connecting; at-end; end; At; Superseded; module ExhaustOn)
import denotation.EmissionSet as ES
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≼-refl; ≺-≼-≺; ≼-or-≻; ≼-split; AgreeTo-sym)
open import denotation.Laws.JoinInv using (switch-cut-up; switch-cut-to)
open import denotation.Laws.Worlds using (_⊑_; InvAt; Lawful; Real; _∪ʰ_; ok-step; W; W⁼; Hots; join; here; real-snoc; real-sub;
  plain-ix; plain-last; ok-in; world-after; world-after⁼; inW; step; ⊑-refl; inside-⊑;
  ⊑-inside; ⊑-snoc; lead; l-root; l-in; l-hot; w-up; not-up; ⊕-injʳ; narrow; narrow⁼; shrink; shrink⁼; Plain; nest⁼;
  anc-lead; anc-view; world-anc⁼; world-anc; anc-trans; Anc; self; up; apart; Lead; parent-fun; step-parent; ⊕-injˡ; ext≢)
open import denotation.Laws.Worlds.Leaves using (empty-inv)
open import denotation.Laws.Cut using (capprox; capprox-is; inv-capprox)
open import denotation.Laws.Reads using (row-is)
import denotation.Laws.Connect as Cn
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf; rejoin)
open import quickcheck.Tabled.Exact using (truncate-exact; rejoin-exact; proper-exact)
open import quickcheck.Tabled.Exact.Base using (Exact; Exactly; sound; complete)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.ElabUndone using (EnvU; AUndone; ann-u; elab-undone)
open import simultaneous.DenRows using (hot-out)
open import simultaneous.Listing using (listC; listC-ok; listC-exact; UncutEnv; Uncut; connected-is; spin-is; empty-is; of-is; map-is; scan-is; take-is)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.TablePos using (_⊕ˡ_; Ren; pin-ok; after-ok; pin-after-ok)
open import simultaneous.TableDen using (admits-ix; HotD; hotD; hev; hin; hlist; DenOf; den; den-ex; tab-at; den-ok; HotsAll; transfer; each; each-at; inside-by; inside-at; dnest; dH; dlo; Admits; admits-at; admits-step; admits-row; den-cons; tab-func; tab-flat; tab-inv)
open import denotation.Laws.Ticks using (w-mono; w-mono⁼; ok-mono)

open import simultaneous.TableRows using (part-≺)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (elab; annotate)

-- A connect's source's proper rows, cut by cut: what its hot lists.
listEv : ∀ {Γ X} → ℕ → Obs Timeline Γ X → {ρ : ℕ → All Tb.Listed Γ} → DenOf ρ → Pos → ℕ → EmissionSet X
listEv n o D c N = Proper (enter (capprox (3 + N) n o (den D N)) (c ⊕ [ ix 1 ]))

-- A CONNECT'S HOT: its source listed under the connect's second label.
listHot : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} (u : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) c → Admits D c
        → HotD D (λ N → hotOf (proj₁ (listC-ok (3 + N) n o (u N) (c ⊕ [ ix 1 ]))))

listHot {X = X} n o {ρ} u D c a =
  hotD hv hx hl c a src-in
    (λ N x → let ok = listC-ok (3 + N) n o (u N) (c ⊕ [ ix 1 ]) in
             sound (proper-exact (listC-exact (3 + N) n o (den-ex D N) (c ⊕ [ ix 1 ]) (proj₁ (proj₂ ok))) (proj₂ (proj₂ ok))) x)
    (λ N x → let ok = listC-ok (3 + N) n o (u N) (c ⊕ [ ix 1 ]) in
             complete (proper-exact (listC-exact (3 + N) n o (den-ex D N) (c ⊕ [ ix 1 ]) (proj₁ (proj₂ ok))) (proj₂ (proj₂ ok))) x)
  where
    hv : ℕ → EmissionSet _
    hv = listEv n o D c

    -- The source's rows at every cut, each in the source's world.
    src-in : ∀ N {h e} → hv N h e → W (HotsAll D) (c ⊕ [ ix 1 ]) h
    src-in N x = w-mono (λ hh → N , hh)
      (InvAt.world (inv-capprox (3 + N) n o (den D N) (den-ok D N) (c ⊕ [ ix 1 ]) (ok-step c (admits-at D a N))) (proj₁ x))

    hx : ∀ N p → Exactly (rejoin p (hotOf (proj₁ (listC-ok (3 + N) n o (u N) (c ⊕ [ ix 1 ]))))) (enter (ES.hot (hv N)) p)
    hx N p = truncate-exact (rejoin-exact (proper-exact (listC-exact (3 + N) n o (den-ex D N) (c ⊕ [ ix 1 ]) (proj₁ (proj₂ (listC-ok (3 + N) n o (u N) (c ⊕ [ ix 1 ])))))) p)

    hl : ∀ N → Lawful (hv N)
    hl N = Cn.lawful {s = capprox (3 + N) n o (den D N)} {F = λ _ → Op.empty {X}} (inv-capprox (3 + N) n o (den D N) (den-ok D N)) (λ _ → empty-inv) c (admits-at D a N)

-- Its body admissible where the connect is.
admits-body : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} (u : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) c (a : Admits D c)
            → Admits (den-cons (listHot n o u D c a)) (c ⊕ [ ix 0 ])

admits-body {X = X} n o u D c a =
  ok-mono into (Cn.Apart.ok₀ σ∞ c (proj₁ a) σw) , here , each (λ i → inW (step (each-at (proj₂ a) i) plain-ix))
  where
    hD = listHot n o u D c a

    σ∞ : EmissionSet X
    σ∞ h e = Σ ℕ λ N → hev hD N h e

    σw : ∀ {h e} → σ∞ h e → W (HotsAll D) (c ⊕ [ ix 1 ]) h
    σw (N , x) = hin hD N x

    into : ∀ {h} → HotsAll (den-cons hD) h → (HotsAll D ∪ʰ σ∞) h
    into (N , inj₁ (e , x)) = inj₁ (e , N , x)
    into (N , inj₂ hh)      = inj₂ (N , hh)

-- A SHARED CHILD'S LANE: a connect at `c` whose source is `empty`, its
-- end read by a blocker lane of a flatMap subscribed one label under
-- the body, the child queued behind that blocker.  The child's lane,
-- past the trigger's end, is admissible.
opaque
  admits-trig : ∀ {Γ} n {ρ : ℕ → All Tb.Listed Γ} (u : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) c (a : Admits D c)
              → Admits (den-cons (listHot n (empty {A = ⊤}) u D c a))
                       (c ⊕ˡ (ix 1 ∷ last ∷ sub (c ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []))
  admits-trig n u D c a =
    ok-step (h ⊕ [ sub r ]) (ok-in (proj₁ ar) (join (inj₁ hh) here lt) (real-sub h rh (proj₁ (proj₁ ar)) (≺-trans {r} {h} {h ⊕ [ sub r ]} lt (≺-ext h [])))) ,
    inside-by (den-cons hD) (λ i → inW (step (inW (join (dnest (den-cons hD) i hh) (inside-at (den-cons hD) (proj₂ ar) i) lt)) plain-ix))
    where
      hD : HotD D (λ N → hotOf (proj₁ (listC-ok (3 + N) n (empty {A = ⊤}) (u N) (c ⊕ [ ix 1 ]))))
      hD = listHot n (empty {A = ⊤}) u D c a
      r h : Pos
      r = c ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])
      h = c ⊕ˡ (ix 1 ∷ last ∷ [])

      ar : Admits (den-cons hD) r
      ar = admits-ix (den-cons hD) 1 (admits-ix (den-cons hD) 0 (admits-step (den-cons hD) (admits-body n (empty {A = ⊤}) u D c a)))

      rh : Real h
      rh = real-snoc (c ⊕ [ ix 1 ]) plain-last (real-snoc c plain-ix (proj₁ (proj₁ a)))

      lt : r ≺ h
      lt = part-≺ c (ix 1 ∷ ix 0 ∷ ix 1 ∷ []) (last ∷ []) refl

      -- The trigger's end.
      row : hev hD 0 h end
      row = row-is (sym e-is) (at-end , (h ∷ []) , λ { at-end _ _ → here refl }) , λ x → only (row-is e-is x)
        where
          e-is : capprox 3 n (empty {A = ⊤}) (den D 0) ≡ Op.empty
          e-is = capprox-is 3 n empty (den D 0)

          only : ∀ {k} → enter (Op.empty {A = ⊤}) (c ⊕ [ ix 1 ]) k end → h ≼ k
          only (at-end , _) = ≼-refl {h}

      hh : HotsAll (den-cons hD) h
      hh = 0 , inj₁ (end , row)

-- An elaborated connect's hot ends no lane, wherever its scope's hots end none.
listHot-u : ∀ {Γ Δ X} n {ρι : Ren Γ Δ} (s : Obs Timeline Γ X) {ρ* : ℕ → All Tb.Listed Δ} (u : ∀ N → UncutEnv (ρ* N)) (D : DenOf ρ*) c a
          → (∀ N → EnvU ρι (den D N)) → ∀ N → AUndone (ES.hot (hev (listHot n (annotate (elab ρι s)) u D c a) N))
listHot-u n {ρι} s u D c a eu N p r with hot-out r
... | _ , (x , _) , _ = ann-u (3 + N) n (elab ρι s) (den D N) (elab-undone (3 + N) n ρι s (den D N) (eu N)) (c ⊕ [ ix 1 ]) x
