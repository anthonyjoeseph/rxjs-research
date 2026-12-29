{-# OPTIONS --safe --guardedness #-}

-- THE HOT A CONNECT LISTS, one table per cut (`listHot`): its source's
-- rows, in its source's world, exactly the source's meaning at that cut.
-- And its body is admissible wherever the connect is (`admits-body`).
module simultaneous.ListHot where

open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Nat using (_+_)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; [_,_]′)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open import Tree using (Obs; empty)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; _≺_; _≼_; enter; Proper; module Op; at-end; end)
import denotation.EmissionSet as ES
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≼-refl)
open import denotation.Laws.Worlds using (Hots; InvAt; Lawful; Real; ok-step; W; join; here; real-snoc; real-sub; plain-ix; plain-last;
  ok-in; inW; step)
open import denotation.Laws.Worlds.Leaves using (empty-inv)
open import denotation.Laws.Cut using (capprox; capprox-is; inv-capprox)
open import denotation.Laws.Reads using (row-is)
import denotation.Laws.Connect as Cn
open import quickcheck.Tabled using (Table; proper; rejoin)
open import quickcheck.Tabled.Exact using (truncate-exact; rejoin-exact; proper-exact)
open import quickcheck.Tabled.Exact.Base using (Exact; sound; complete)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.ElabUndone using (EnvU; AUndone; ann-u; elab-undone)
open import simultaneous.DenRows using (hot-out)
open import simultaneous.Listing using (listC-exact)
open import simultaneous.TablePos using (_⊕ˡ_; Ren)
open import simultaneous.TableDen using (admits-ix; HotD; hotD; hev; hin; DenOf; den; den-ex; den-ok; each; each-at;
  inside-by; inside-at; dnest; Admits; admits-step; den-cons)

open import simultaneous.TableRows using (part-≺)
open import simultaneous.Budget using (Budget; Tab; defers; leaves)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (elab; annotate)

-- A connect's source's proper rows, cut by cut: what its hot lists.
listEv : ∀ {Γ X} → Budget → Obs Timeline Γ X → {ρ : All Table Γ} → DenOf ρ → Pos → EmissionSet X
listEv n o D c = Proper (enter (capprox (3 + leaves n) (defers n) o (den D)) (c ⊕ [ ix 1 ]))

-- A CONNECT'S HOT: its source listed under the connect's second label.
listHot : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : All Table Γ} (D : DenOf ρ) c → Admits D c
        → HotD D (proper (Tab n o ρ (c ⊕ [ ix 1 ])))
listHot {X = X} n o {ρ} D c a =
  hotD hv hx hl c a src-in
    (sound hp) (complete hp)
  where
    hv : EmissionSet _
    hv = listEv n o D c

    -- The source's rows, each in the source's world.
    src-in : ∀ {h e} → hv h e → W (Hots (den D)) (c ⊕ [ ix 1 ]) h
    src-in x = InvAt.world (inv-capprox (3 + leaves n) (defers n) o (den D) (den-ok D) (c ⊕ [ ix 1 ]) (ok-step c (proj₁ a))) (proj₁ x)

    hp : Exact (proper (Tab n o ρ (c ⊕ [ ix 1 ]))) hv
    hp = proper-exact (listC-exact (3 + leaves n) (defers n) o (den-ex D) (c ⊕ [ ix 1 ]))

    hx : ∀ p → Exact (rejoin p (proper (Tab n o ρ (c ⊕ [ ix 1 ])))) (enter (ES.hot hv) p)
    hx p = truncate-exact (rejoin-exact hp p)

    hl : Lawful hv
    hl = Cn.lawful {s = capprox (3 + leaves n) (defers n) o (den D)} {F = λ _ → Op.empty {X}} (inv-capprox (3 + leaves n) (defers n) o (den D) (den-ok D)) (λ _ → empty-inv) c (proj₁ a)

-- Its body admissible where the connect is.
admits-body : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : All Table Γ} (D : DenOf ρ) c (a : Admits D c)
            → Admits (den-cons (listHot n o D c a)) (c ⊕ [ ix 0 ])
admits-body {X = X} n o D c a =
  Cn.Apart.ok₀ (hev hD) c (proj₁ a) (hin hD) , here , each (λ i → inW (step (each-at (proj₂ a) i) plain-ix))
  where
    hD = listHot n o D c a

-- A SHARED CHILD'S LANE: a connect at `c` whose source is `empty`, its
-- end read by a blocker lane of a flatMap subscribed one label under
-- the body, the child queued behind that blocker.  The child's lane,
-- past the trigger's end, is admissible.
opaque
  admits-trig : ∀ {Γ} n {ρ : All Table Γ} (D : DenOf ρ) c (a : Admits D c)
              → Admits (den-cons (listHot n (empty {A = ⊤}) D c a))
                       (c ⊕ˡ (ix 1 ∷ last ∷ sub (c ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []))
  admits-trig n {ρ} D c a =
    ok-step (h ⊕ [ sub r ]) (ok-in (proj₁ ar) (join (inj₁ hh) here lt) (real-sub h rh (proj₁ (proj₁ ar)) (≺-trans {r} {h} {h ⊕ [ sub r ]} lt (≺-ext h [])))) ,
    inside-by (den-cons hD) (λ i → inW (step (inW (join (dnest (den-cons hD) i hh) (inside-at (den-cons hD) (proj₂ ar) i) lt)) plain-ix))
    where
      hD : HotD D (proper (Tab n (empty {A = ⊤}) ρ (c ⊕ [ ix 1 ])))
      hD = listHot n (empty {A = ⊤}) D c a
      r h : Pos
      r = c ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])
      h = c ⊕ˡ (ix 1 ∷ last ∷ [])

      ar : Admits (den-cons hD) r
      ar = admits-ix (den-cons hD) 1 (admits-ix (den-cons hD) 0 (admits-step (den-cons hD) (admits-body n (empty {A = ⊤}) D c a)))

      rh : Real h
      rh = real-snoc (c ⊕ [ ix 1 ]) plain-last (real-snoc c plain-ix (proj₁ (proj₁ a)))

      lt : r ≺ h
      lt = part-≺ c (ix 1 ∷ ix 0 ∷ ix 1 ∷ []) (last ∷ []) refl

      -- The trigger's end.
      row : hev hD h end
      row = row-is (sym e-is) (at-end , (h ∷ []) , λ { at-end _ _ → here refl }) , λ x → only (row-is e-is x)
        where
          e-is : capprox (3 + leaves n) (defers n) (empty {A = ⊤}) (den D) ≡ Op.empty
          e-is = capprox-is (3 + leaves n) (defers n) empty (den D)

          only : ∀ {k} → enter (Op.empty {A = ⊤}) (c ⊕ [ ix 1 ]) k end → h ≼ k
          only (at-end , _) = ≼-refl {h}

      hh : Hots (den (den-cons hD)) h
      hh = inj₁ (end , row)

-- An elaborated connect's hot ends no lane, wherever its scope's hots end none.
listHot-u : ∀ {Γ Δ X} n {ρι : Ren Γ Δ} (s : Obs Timeline Γ X) {ρ* : All Table Δ} (D : DenOf ρ*) c a
          → (EnvU ρι (den D)) → AUndone (ES.hot (hev (listHot n (annotate (elab ρι s)) D c a)))
listHot-u n {ρι} s D c a eu p r with hot-out r
... | _ , (x , _) , _ = ann-u (3 + leaves n) (defers n) (elab ρι s) (den D) (elab-undone (3 + leaves n) (defers n) ρι s (den D) eu) (c ⊕ [ ix 1 ]) x
