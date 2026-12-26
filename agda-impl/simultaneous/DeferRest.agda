{-# OPTIONS --safe --guardedness #-}

-- A DEFER KEEPS ITS BODY'S ORDER FACTS (`defer-order`).  Its marker is
-- the body's sibling: another part's from the body, and from whatever
-- the body is another part of.  So the marker is ordered against a pair
-- as the defer's subscription is, and against the body's rows,
-- placements and boundaries as anything another part's is
-- (`defer-guard`).
module simultaneous.DeferRest where

open import Data.Bool using (T)
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; subst₂)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_; cascade)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; skip; pin; Unpinned; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≺-absurd; ≼-≺-≺; ticks)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼; ⊕-identityʳ; here; inW; step; plain-ix; nest⁼)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut)
open import simultaneous.Horizon using (Tag)
open import simultaneous.TableCorr using (Side; Rel; module Rel; OkAt)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableDen using (Maps; AlignedAt)
open import simultaneous.TableDefer using (Deferred; Guard; CutAlike; defer-tab; tr-g→; tr-g←; module DeferTab)
open import simultaneous.TablePos using (Linked; linked-l; linked-r; Lvl; Order; alike; cut; cut-put; ord-down; shownᵇ; asRow; asRoot;
  _⊕ˡ_)
open import simultaneous.PosDown using (down; before-lane; Aside; bh-btw)
open import simultaneous.SibFair using (sib-fair)
open import simultaneous.TableFair using (Fair; fair-ord; fair-to; fair-dn; fair-ext; Good; good; there′; back; beyond; abroad; Seated;
  seat-dn; watch; seat-of; Parts; BdFair; bdFair; EnvCut; Hung; LinkedOn)
open import simultaneous.TableEnv using (Rest; module RestAt; PutPast; World)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

module Siblings {Γ A} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} (p p* : Pos) {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {Sp}
  (R : Rel Sp P Q H H* (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])) (Rs : Rest Ψ ρ R) (lk : LinkedOn Ψ ρ Sp p p*) where

  module R  = Rel R
  module RA = RestAt Rs

  g g* o o* : Pos
  g  = p ⊕ [ ix 0 ]
  g* = p* ⊕ [ ix 0 ]
  o  = p ⊕ [ ix 1 ]
  o* = p* ⊕ [ ix 1 ]

  module _ (N : ℕ) ⦃ _ : OkAt Sp N ⦄ where

    lk₀ : Linked p p*
    lk₀ = proj₁ (lk N)

    st : Seated Ψ ρ N p p*
    st = seat-of lk N

    -- The marker and the body, each seen from the other.
    g-seen : Fair Ψ ρ N o o* asRow g g*
    g-seen = sib-fair lk₀ st {1} {0} (λ ()) [] []

    o-seen : Fair Ψ ρ N g g* asRow o o*
    o-seen = sib-fair lk₀ st {0} {1} (λ ()) [] []

    g-good : ∀ zs zs* → Good Ψ ρ N o o* (g ⊕ˡ zs) (g* ⊕ˡ zs*)
    g-good zs zs* = good (fair-ext zs zs* g-seen) (fair-dn zs zs* o-seen) (abroad (seat-dn (ix 0 ∷ zs) (ix 0 ∷ zs*) st))

    -- Each hot's hangs cut the markers alike.
    g-hung : Hung Ψ N asRow g g*
    g-hung i h = let B = ord-down {asRoot} [ ix 0 ] [ ix 0 ] (fair-ord (watch st i h))
                     (f , b) = bh-btw B
                 in mk⇔ f b , proj₁ (proj₂ (proj₂ B)) , proj₂ (proj₂ (proj₂ B))

    cut-alike : ∀ {z z*} → EnvCut Ψ ρ N z z* × BdFair Ψ ρ N o o* (TR (P N)) (R.φ N) (R.Late N) z z* → CutAlike g g* z z*
    cut-alike (_ , bf) = let e = proj₁ (BdFair.ords bf g-seen g-hung) in Equivalence.to e , Equivalence.from e

defer-guard : ∀ {Γ A} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} p p* {P Q H H* Sp} (R : Rel {A} Sp P Q H H* (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])) → Rest Ψ ρ R → LinkedOn Ψ ρ Sp p p* → Guard p p* R
defer-guard p p* {P} R Rs lk = record
  { alike = λ N → Inter.weakenX (Own (TR (P N)) (Rel.Late R N)) (Rel.φ R N) (OwnPut (TR (P N)) (Rel.Put R N)) (Rel.Bd R N) (Rel.Bd* R N)
                    (Siblings.cut-alike p p* R Rs lk N) (RestAt.bcorr-env Rs N) }

module DeferRests {Γ A} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} (p p* : Pos) {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {Sp}
  (R : Rel Sp P Q H H* (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])) (G : Guard p p* R) (S : Side (Deferred p P) H p) (S* : Side (Deferred p* Q) H* p*) (Rs : Rest Ψ ρ R) (lk : LinkedOn Ψ ρ Sp p p*) where

  open Siblings p p* R Rs lk
  module D = DeferTab p p* R G
  open D using (P′; Q′; φ′; Put′; Late′; φ-g; φ-c; ab; nl-c)
  R′ = defer-tab p p* R G S S*

  -- A row is the marker, or the body's.
  data At (N : ℕ) (k : Pos) (e : Ev A) : Set where
    mk  : k ≡ g → e ≡ skip → φ′ N k ≡ g* → At N k e
    bod : TR (P N) k e → φ′ N k ≡ R.φ N k → At N k e

  at : ∀ N {k e} → TR (P′ N) k e → At N k e
  at N {k} x with tr-g→ g (P N) x
  ... | inj₁ (refl , eq) = mk refl eq (φ-g {N})
  ... | inj₂ x₀          = bod x₀ (φ-c {N} {k} (ab N x₀))

  -- A placed row is the body's; so is a pinned, a shown, and an elaborated
  -- pin's.
  placed : ∀ N {k e l} → TR (P′ N) k e → Put′ N k l → TR (P N) k e
  placed N x (ok , _) with tr-g→ g (P N) x
  ... | inj₁ (refl , _) = ⊥-elim (ok (ticks p 0))
  ... | inj₂ x₀         = x₀

  shown : ∀ N {k e} → TR (P′ N) k e → T (shownᵇ e) → TR (P N) k e
  shown N x sh with tr-g→ g (P N) x
  ... | inj₁ (_ , refl) = ⊥-elim sh
  ... | inj₂ x₀         = x₀

  pinned* : ∀ N {l r} → TR (Q′ N) l (pin r) → TR (Q N) l (pin r)
  pinned* N y with tr-g→ g* (Q N) y
  ... | inj₁ (_ , ())
  ... | inj₂ y₀ = y₀

  -- A placement on a listed row is on the body's.
  put-on : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l e*} → TR (P N) k e → R.Put N k l → TR (Q′ N) l e* → Σ (Ev (IE A)) λ e₁ → TR (Q N) l e₁
  put-on N {l = l} x pl y with tr-g→ g* (Q N) y
  ... | inj₂ y₀          = _ , y₀
  ... | inj₁ (refl , _)  = ⊥-elim (proj₁ (proj₂ (proj₂ (proj₂ (RA.put-ahead N (g-seen N) x pl)))) (⊕0 g*))
    where
      ⊕0 : ∀ q → q ⊑ q
      ⊕0 q = [] , sym (⊕-identityʳ q)

  -- What lies past the body's subscription is apart from the marker.
  past-g : ∀ q {m} → (q ⊕ [ ix 1 ]) ≼ m → ¬ m ⊑ (q ⊕ [ ix 0 ])
  past-g q {m} om le = om (≼-≺ (⊑-≼ le))
    where
      ≼-≺ : m ≼ (q ⊕ [ ix 0 ]) → m ≺ (q ⊕ [ ix 1 ])
      ≼-≺ h = ≼-≺-≺ {m} {q ⊕ [ ix 0 ]} {q ⊕ [ ix 1 ]} h (ticks q 0)

  g*-off : ∀ {m} → o* ≼ m → ¬ g* ⊑ m
  g*-off om ([] , refl)      = om (subst (_≺ o*) (sym (⊕-identityʳ g*)) (ticks p* 0))
  g*-off om (l ∷ ys , refl)  = om (D.under* l ys)

  -- A pair the body's subscription sees is seen from under any live row.
  from-row : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (P N) y e → Unpinned e → ¬ R.Late N y → ∀ zs zs* {b u u*}
           → Fair Ψ ρ N o o* b u u* → Fair Ψ ρ N (y ⊕ˡ zs) (R.φ N y ⊕ˡ zs*) b u u*
  from-row N x un nl zs zs* {b} {u} {u*} F =
    fair-to (λ {m} {v} {v*} H → ord-down {m} {v} {v*} zs zs* (RA.twin N H x un nl)) (ord-down {b} {u} {u*} zs zs* (RA.twin N F x un nl)) F

  -- The body's part of what the defer owes another.
  to-body : ∀ {N b u u*} → Fair Ψ ρ N p p* b u u* → Fair Ψ ρ N o o* b u u*
  to-body = fair-dn [ ix 1 ] [ ix 1 ]

  good-body : ∀ {N w w*} → Good Ψ ρ N p p* w w* → Good Ψ ρ N o o* w w*
  good-body H = good (to-body (there′ H)) (fair-ext [ ix 1 ] [ ix 1 ] (back H)) (beyond H)

  -- The body's rows and placements, seen; and the marker.
  parts : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} {K K′ : Pos → Set} → (∀ {k e} → TR (P N) k e → K′ k → K k)
        → (K′ g → ∀ zs zs* → Fair Ψ ρ N w w* asRow (g ⊕ˡ zs) (g* ⊕ˡ zs*)) → Parts Ψ ρ R N w w* K → Parts Ψ ρ R′ N w w* K′
  parts N {w} {w*} {K′ = K′} kk gd (f₁ , f₂) = g₁ , (λ zs zs* x pu k′ → let x₀ = placed N x pu in f₂ zs zs* x₀ (proj₂ pu) (kk x₀ k′))
    where
      g₁ : ∀ {k e} zs zs* → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → K′ k → Fair Ψ ρ N w w* asRow (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*)
      g₁ {k} zs zs* x un nl k′ with at N x
      ... | mk refl _ eq = subst (λ v → Fair Ψ ρ N w w* asRow (g ⊕ˡ zs) (v ⊕ˡ zs*)) (sym eq) (gd k′ zs zs*)
      ... | bod x₀ eq    = subst (λ v → Fair Ψ ρ N w w* asRow (k ⊕ˡ zs) (v ⊕ˡ zs*)) (sym eq) (f₁ zs zs* x₀ un (nl-c x₀ nl) (kk x₀ k′))

  bd-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → BdFair Ψ ρ N o o* (TR (P N)) (R.φ N) (R.Late N) z z* → BdFair Ψ ρ N p p* (TR (P′ N)) (φ′ N) (Late′ N) z z*
  bd-fair N {z} {z*} bf = bdFair below (λ F h → BdFair.ords bf (to-body F) h) (λ H → BdFair.apart bf (good-body H))
    where
      below : ∀ {y} → Own (TR (P′ N)) (Late′ N) y → ∀ l ls l* ls* → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) asRoot z z*
      below {y} (_ , x , un , nl) l ls l* ls* with at N x
      ... | mk refl _ eq = subst (λ v → Fair Ψ ρ N (g ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) asRoot z z*) (sym eq) (fair-dn (l ∷ ls) (l* ∷ ls*) (BdFair.apart bf (g-good N [] [])))
      ... | bod x₀ eq    = subst (λ v → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) asRoot z z*) (sym eq) (BdFair.below bf (_ , x₀ , un , nl-c x₀ nl) l ls l* ls*)

  bcorr-env′ : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (P′ N)) (Late′ N)) (φ′ N) (OwnPut (TR (P′ N)) (Put′ N)) (R.Bd N) (R.Bd* N)
                                 (λ z z* → EnvCut Ψ ρ N z z* × BdFair Ψ ρ N p p* (TR (P′ N)) (φ′ N) (Late′ N) z z*)
  bcorr-env′ N = D.Pair.I′.weakenX N (λ (ec , bf) → ec , bd-fair N bf) (D.Pair.lift N (cut-alike N) (RA.bcorr-env N))

  linked′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → Linked k (φ′ N k)
  linked′ N {k} x un nl with at N x
  ... | mk refl _ eq = subst (Linked g) (sym eq) (linked-r (linked-l (lk₀ N) (ix 0)) (ix 0))
  ... | bod x₀ eq    = subst (Linked k) (sym eq) (RA.linked N x₀ un (nl-c x₀ nl))

  -- The marker is ordered as the defer's subscription is.
  twin′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u*} → Fair Ψ ρ N p p* b u u* → ∀ {k e} → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → Order b u u* k (φ′ N k)
  twin′ N {b} {u} {u*} F {k} x un nl with at N x
  ... | mk refl _ eq = subst (Order b u u* g) (sym eq) (ord-down {b} {u} {u*} [ ix 0 ] [ ix 0 ] (fair-ord F))
  ... | bod x₀ eq    = subst (Order b u u* k) (sym eq) (RA.twin N (to-body F) x₀ un (nl-c x₀ nl))

  apart′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (P′ N) k e → TR (P′ N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → ¬ k ≡ k′
         → ¬ φ′ N k ⊑ φ′ N k′
  apart′ N {k} {k′} x x′ un un′ nl nl′ ne with at N x | at N x′
  ... | mk refl _ _ | mk refl _ _  = ⊥-elim (ne refl)
  ... | mk refl _ eq | bod x₁ eq′  = subst₂ (λ u v → ¬ u ⊑ v) (sym eq) (sym eq′) (g*-off (R.after-φ x₁ un′ (nl-c x₁ nl′)))
  ... | bod x₀ eq | mk refl _ eq′  = subst₂ (λ u v → ¬ u ⊑ v) (sym eq) (sym eq′) (past-g p* (R.after-φ x₀ un (nl-c x₀ nl)))
  ... | bod x₀ eq | bod x₁ eq′     = subst₂ (λ u v → ¬ u ⊑ v) (sym eq) (sym eq′) (RA.apart N x₀ x₁ un un′ (nl-c x₀ nl) (nl-c x₁ nl′) ne)

  -- A row past a body's row is the body's.
  later : ∀ N {k e k′ e′} → TR (P N) k e → TR (P′ N) k′ e′ → k ≺ k′ → TR (P N) k′ e′ × φ′ N k′ ≡ R.φ N k′
  later N {k} x x′ lt with at N x′
  ... | mk refl _ _ = ⊥-elim (≺-absurd {g} {k} (ab N x) lt)
  ... | bod x₁ eq   = x₁ , eq

  put-apart′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (P′ N) k e → Put′ N k l → TR (P′ N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
             → ¬ l ⊑ φ′ N k′ ⊎ l ≡ φ′ N k′
  put-apart′ N {l = l} x pu x′ un nl lt =
    let x₀ = placed N x pu ; (x₁ , eq) = later N x₀ x′ lt in subst (λ v → ¬ l ⊑ v ⊎ l ≡ v) (sym eq) (RA.put-apart N x₀ (proj₂ pu) x₁ un (nl-c x₁ nl) lt)

  put-past′ : ∀ N ⦃ _ : OkAt Sp N ⦄ → PutPast R′ N
  put-past′ N {k} {l = l} x sh nl x′ (pu , _ , y) lt =
    let x₀ = shown N x sh ; x₁ = placed N x′ pu in
    subst (_≺ l) (sym (φ-c {N} {k} (ab N x₀))) (RA.put-past N x₀ sh (nl-c x₀ nl) x₁ (proj₂ pu , put-on N x₁ (proj₂ pu) y) lt)

  put-twin′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (P′ N) k e → ¬ Own (TR (P′ N)) (Late′ N) k → Put′ N k l → TR (P′ N) k′ e′ → Unpinned e′ → ¬ Late′ N k′
            → Aside k l k′ (φ′ N k′)
  put-twin′ N {k} {l = l} {k′} x nw pu x′ un nl with placed N x pu | at N x′
  ... | x₀ | mk refl _ eq = subst (Aside k l g) (sym eq) (RA.put-ahead N (g-seen N) x₀ (proj₂ pu))
  ... | x₀ | bod x₁ eq    = subst (Aside k l k′) (sym eq)
    (RA.put-twin N x₀ (λ (_ , x₂ , un₂ , nl₂) → nw (_ , tr-g← g (P N) x₂ , un₂ , (λ (_ , lt) → nl₂ lt))) (proj₂ pu) x₁ un (nl-c x₁ nl))

  pin-own′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (P′ N) y e → Unpinned e → ¬ Late′ N y → ∀ {k r l p′} → TR (P′ N) k (pin r) → Put′ N k l → TR (Q′ N) l (pin p′)
           → φ′ N y ≺ p′ → y ≺ r
  pin-own′ N x un nl {p′ = p′} xk pu yl lt with at N x
  ... | mk refl _ eq = RA.pin-fair N (g-seen N) (placed N xk pu) (proj₂ pu) (pinned* N yl) (subst (_≺ p′) eq lt)
  ... | bod x₀ eq    = RA.pin-own N x₀ un (nl-c x₀ nl) (placed N xk pu) (proj₂ pu) (pinned* N yl) (subst (_≺ p′) eq lt)

  fair-below′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (P′ N) y e → Unpinned e → ¬ Late′ N y → ∀ l ls l* ls*
              → Parts Ψ ρ R′ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
  fair-below′ N {y} x un nl l ls l* ls* with at N x
  ... | mk refl _ eq = subst (λ v → Parts Ψ ρ R′ N (g ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ g)) (sym eq)
      (parts N (λ _ _ → tt) (λ ne → ⊥-elim (ne refl)) (RA.fair-apart N (g-good N (l ∷ ls) (l* ∷ ls*))))
  ... | bod x₀ eq = subst (λ v → Parts Ψ ρ R′ N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)) (sym eq)
      (parts N (λ _ ne → ne) (λ _ zs zs* → fair-ext zs zs* (from-row N x₀ un (nl-c x₀ nl) (l ∷ ls) (l* ∷ ls*) (g-seen N)))
        (RA.fair-below N x₀ un (nl-c x₀ nl) l ls l* ls*))

  own-seat′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (P′ N) y e → Unpinned e → ¬ Late′ N y → ∀ l ls l* ls* → Seated Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*))
  own-seat′ N {y} x un nl l ls l* ls* with at N x
  ... | mk refl _ eq = subst (λ v → Seated Ψ ρ N (g ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*))) (sym eq) (seat-dn (ix 0 ∷ l ∷ ls) (ix 0 ∷ l* ∷ ls*) (st N))
  ... | bod x₀ eq    = subst (λ v → Seated Ψ ρ N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*))) (sym eq) (RA.own-seat N x₀ un (nl-c x₀ nl) l ls l* ls*)

  put-roots′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e e′ m} → TR (P′ N) y e → Unpinned e → ¬ Late′ N y → TR (P′ N) y e′ → Put′ N y m → ∀ l ls l* ls*
             → ∀ {t c r r*} → instantOf y ≡ cascade t r c → instantOf m ≡ cascade t r* c → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) asRoot r r*
  put-roots′ N {y} x un nl x′ pu l ls l* ls* iy im =
    let x₀ = placed N x pu in subst (λ v → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) asRoot _ _) (sym (φ-c {N} {y} (ab N x₀)))
      (RA.put-roots N x₀ un (nl-c x₀ nl) (placed N x′ pu) (proj₂ pu) l ls l* ls* iy im)

  -- What the body's subscription reaches, the defer's does.
  wide : ∀ {N z} → World ρ N o z → World ρ N p z
  wide = nest⁼ (inW (step here plain-ix))

  rest : Rest Ψ ρ R′
  rest = record
    { linked = linked′
    ; cuts = λ N {k} x sh → let x₀ = shown N x sh in subst (AlignedAt Ψ ρ N k) (sym (φ-c {N} {k} (ab N x₀))) (RA.cuts N x₀ sh)
    ; seen = λ N {z} {z*} al ct zp → let S = RA.seen N al (down ct zp (proj₁ ct zp) [ ix 1 ] [ ix 1 ]) (≺-trans {z} {p} {o} zp (≺-ext p [])) in alike
        (λ {k} x un nl → lvl N ct zp (λ x₀ → cut S x₀ un (nl-c x₀ nl)) (at N x))
        (λ x (pu , _ , y) → let x₀ = placed N x pu in cut-put S x₀ (proj₂ pu , put-on N x₀ (proj₂ pu) y))
        (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p} {k = k} {v = v} {ys = ys} zp (Rel.after R′ {N} x) eq))
    ; bcorr-env = bcorr-env′
    ; apart = apart′ ; put-apart = put-apart′ ; put-past = put-past′ ; twin = twin′
    ; put-ahead = λ N F x pu → RA.put-ahead N (to-body F) (placed N x pu) (proj₂ pu)
    ; put-twin = put-twin′
    ; put-to = λ N ec F x pu lt → RA.put-to N ec (to-body F) (placed N x pu) (proj₂ pu) lt
    ; put-from = λ N wd ec F x pu lt → RA.put-from N (λ w → wd (wide w)) ec (to-body F) (placed N x pu) (proj₂ pu) lt
    ; pin-fair = λ N F x pu y lt → RA.pin-fair N (to-body F) (placed N x pu) (proj₂ pu) (pinned* N y) lt
    ; pin-own = pin-own′
    ; fair-below = fair-below′
    ; fair-apart = λ N H → parts N (λ _ _ → tt) (λ _ zs zs* → fair-ext (ix 0 ∷ zs) (ix 0 ∷ zs*) (back H)) (RA.fair-apart N (good-body H))
    ; own-seat = own-seat′
    ; put-roots = put-roots′ }
    where
      lvl : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z* k e} → Lvl z z* p p* → z ≺ p → (TR (P N) k e → Lvl z z* k (R.φ N k)) → At N k e → Lvl z z* k (φ′ N k)
      lvl N {z} {z*} ct zp f (mk refl _ eq) = subst (Lvl z z* g) (sym eq) (down ct zp (proj₁ ct zp) [ ix 0 ] [ ix 0 ])
      lvl N {z} {z*} {k} ct zp f (bod x₀ eq) = subst (Lvl z z* k) (sym eq) (f x₀)

defer-order : ∀ {Γ A} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} p p* {P Q H H* Sp} (R : Rel {A} Sp P Q H H* (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])) (G : Guard p p* R) (S : Side (Deferred p P) H p) (S* : Side (Deferred p* Q) H* p*)
            → Rest Ψ ρ R → LinkedOn Ψ ρ Sp p p* → Rest Ψ ρ (defer-tab p p* R G S S*)
defer-order p p* R G S S* Rs lk = DeferRests.rest p p* R G S S* Rs lk
