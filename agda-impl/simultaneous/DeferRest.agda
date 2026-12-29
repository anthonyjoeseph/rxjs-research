{-# OPTIONS --safe --guardedness #-}

-- A DEFER KEEPS ITS BODY'S ORDER FACTS (`defer-order`).  Its marker is
-- the body's sibling: another part's from the body, and from whatever
-- the body is another part of.  So the marker is ordered against a pair
-- as the defer's subscription is, and against the body's rows and
-- placements as anything another part's is.
module simultaneous.DeferRest where

open import Data.Bool using (T)
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; subst₂)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_; cascade)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; skip; pin; Unpinned; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≺-absurd; ≼-≺-≺; ticks)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼; ⊕-identityʳ)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.OwnRows using (Own)
open import simultaneous.TableCorr using (Side; Rel; module Rel)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableDen using (Maps; Aligned)
open import simultaneous.TableDefer using (Deferred; defer-tab; tr-g→; tr-g←; module DeferTab)
open import simultaneous.TablePos using (Linked; linked-l; linked-r; Lvl; Order; alike; cut; cut-put; ord-down; shownᵇ; asRow; asRoot; _⊕ˡ_)
open import simultaneous.PosDown using (down; before-lane; Aside)
open import simultaneous.SibFair using (sib-fair)
open import simultaneous.TableFair using (Fair; fair-ord; fair-to; fair-dn; fair-ext; Good; good; there′; back; beyond; abroad; Seated;
  seat-dn; seat-of; Parts; LinkedOn)
open import simultaneous.TableEnv using (Rest; module RestAt; PutPast)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

module Siblings {Γ A} {Ψ : Maps Γ} {ρ : All Table Γ} (p p* : Pos) {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set}
  (R : Rel P Q H H* (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])) (Rs : Rest Ψ ρ R) (lk : LinkedOn Ψ ρ p p*) where

  module R  = Rel R
  module RA = RestAt Rs

  g g* o o* : Pos
  g  = p ⊕ [ ix 0 ]
  g* = p* ⊕ [ ix 0 ]
  o  = p ⊕ [ ix 1 ]
  o* = p* ⊕ [ ix 1 ]

  lk₀ : Linked p p*
  lk₀ = proj₁ lk

  st : Seated Ψ ρ p p*
  st = seat-of lk

  -- The marker and the body, each seen from the other.
  g-seen : Fair Ψ ρ o o* asRow g g*
  g-seen = sib-fair lk₀ st {1} {0} (λ ()) [] []

  o-seen : Fair Ψ ρ g g* asRow o o*
  o-seen = sib-fair lk₀ st {0} {1} (λ ()) [] []

  g-good : ∀ zs zs* → Good Ψ ρ o o* (g ⊕ˡ zs) (g* ⊕ˡ zs*)
  g-good zs zs* = good (fair-ext zs zs* g-seen) (fair-dn zs zs* o-seen) (abroad (seat-dn (ix 0 ∷ zs) (ix 0 ∷ zs*) st))

module DeferRests {Γ A} {Ψ : Maps Γ} {ρ : All Table Γ} (p p* : Pos) {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set}
  (R : Rel P Q H H* (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])) (S : Side (Deferred p P) p) (S* : Side (Deferred p* Q) p*) (Rs : Rest Ψ ρ R) (lk : LinkedOn Ψ ρ p p*) where

  open Siblings p p* R Rs lk
  module D = DeferTab p p* R
  open D using (P′; Q′; φ′; Put′; Late′; φ-g; φ-c; ab; nl-c)
  R′ = defer-tab p p* R S S*

  -- A row is the marker, or the body's.
  data At (k : Pos) (e : Ev A) : Set where
    mk  : k ≡ g → e ≡ skip → φ′ k ≡ g* → At k e
    bod : TR P k e → φ′ k ≡ R.φ k → At k e

  at : ∀ {k e} → TR P′ k e → At k e
  at {k} x with tr-g→ g P x
  ... | inj₁ (refl , eq) = mk refl eq φ-g
  ... | inj₂ x₀          = bod x₀ (φ-c {k} (ab x₀))

  -- A placed row is the body's; so is a pinned, a shown, and an elaborated
  -- pin's.
  placed : ∀ {k e l} → TR P′ k e → Put′ k l → TR P k e
  placed x (ok , _) with tr-g→ g P x
  ... | inj₁ (refl , _) = ⊥-elim (ok (ticks p 0))
  ... | inj₂ x₀         = x₀

  shown : ∀ {k e} → TR P′ k e → T (shownᵇ e) → TR P k e
  shown x sh with tr-g→ g P x
  ... | inj₁ (_ , refl) = ⊥-elim sh
  ... | inj₂ x₀         = x₀

  pinned* : ∀ {l r} → TR Q′ l (pin r) → TR Q l (pin r)
  pinned* y with tr-g→ g* Q y
  ... | inj₁ (_ , ())
  ... | inj₂ y₀ = y₀

  -- A placement on a listed row is on the body's.
  put-on : ∀ {k e l e*} → TR P k e → R.Put k l → TR Q′ l e* → Σ (Ev (IE A)) λ e₁ → TR Q l e₁
  put-on {l = l} x pl y with tr-g→ g* Q y
  ... | inj₂ y₀          = _ , y₀
  ... | inj₁ (refl , _)  = ⊥-elim (proj₁ (proj₂ (proj₂ (proj₂ (RA.put-ahead g-seen x pl)))) (⊕0 g*))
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
  from-row : ∀ {y e} → TR P y e → Unpinned e → ¬ R.Late y → ∀ zs zs* {b u u*}
           → Fair Ψ ρ o o* b u u* → Fair Ψ ρ (y ⊕ˡ zs) (R.φ y ⊕ˡ zs*) b u u*
  from-row x un nl zs zs* {b} {u} {u*} F =
    fair-to (λ {m} {v} {v*} H → ord-down {m} {v} {v*} zs zs* (RA.twin H x un nl)) (ord-down {b} {u} {u*} zs zs* (RA.twin F x un nl)) F

  -- The body's part of what the defer owes another.
  to-body : ∀ {b u u*} → Fair Ψ ρ p p* b u u* → Fair Ψ ρ o o* b u u*
  to-body = fair-dn [ ix 1 ] [ ix 1 ]

  good-body : ∀ {w w*} → Good Ψ ρ p p* w w* → Good Ψ ρ o o* w w*
  good-body H = good (to-body (there′ H)) (fair-ext [ ix 1 ] [ ix 1 ] (back H)) (beyond H)

  -- The body's rows and placements, seen; and the marker.
  parts : ∀ {w w*} {K K′ : Pos → Set} → (∀ {k e} → TR P k e → K′ k → K k)
        → (K′ g → ∀ zs zs* → Fair Ψ ρ w w* asRow (g ⊕ˡ zs) (g* ⊕ˡ zs*)) → Parts Ψ ρ R w w* K → Parts Ψ ρ R′ w w* K′
  parts {w} {w*} {K′ = K′} kk gd (f₁ , f₂) = g₁ , (λ zs zs* x pu k′ → let x₀ = placed x pu in f₂ zs zs* x₀ (proj₂ pu) (kk x₀ k′))
    where
      g₁ : ∀ {k e} zs zs* → TR P′ k e → Unpinned e → ¬ Late′ k → K′ k → Fair Ψ ρ w w* asRow (k ⊕ˡ zs) (φ′ k ⊕ˡ zs*)
      g₁ {k} zs zs* x un nl k′ with at x
      ... | mk refl _ eq = subst (λ v → Fair Ψ ρ w w* asRow (g ⊕ˡ zs) (v ⊕ˡ zs*)) (sym eq) (gd k′ zs zs*)
      ... | bod x₀ eq    = subst (λ v → Fair Ψ ρ w w* asRow (k ⊕ˡ zs) (v ⊕ˡ zs*)) (sym eq) (f₁ zs zs* x₀ un (nl-c x₀ nl) (kk x₀ k′))

  linked′ : ∀ {k e} → TR P′ k e → Unpinned e → ¬ Late′ k → Linked k (φ′ k)
  linked′ {k} x un nl with at x
  ... | mk refl _ eq = subst (Linked g) (sym eq) (linked-r (linked-l lk₀ (ix 0)) (ix 0))
  ... | bod x₀ eq    = subst (Linked k) (sym eq) (RA.linked x₀ un (nl-c x₀ nl))

  -- The marker is ordered as the defer's subscription is.
  twin′ : ∀ {b u u*} → Fair Ψ ρ p p* b u u* → ∀ {k e} → TR P′ k e → Unpinned e → ¬ Late′ k → Order b u u* k (φ′ k)
  twin′ {b} {u} {u*} F {k} x un nl with at x
  ... | mk refl _ eq = subst (Order b u u* g) (sym eq) (ord-down {b} {u} {u*} [ ix 0 ] [ ix 0 ] (fair-ord F))
  ... | bod x₀ eq    = subst (Order b u u* k) (sym eq) (RA.twin (to-body F) x₀ un (nl-c x₀ nl))

  apart′ : ∀ {k k′ e e′} → TR P′ k e → TR P′ k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′ → ¬ k ≡ k′
         → ¬ φ′ k ⊑ φ′ k′
  apart′ {k} {k′} x x′ un un′ nl nl′ ne with at x | at x′
  ... | mk refl _ _ | mk refl _ _  = ⊥-elim (ne refl)
  ... | mk refl _ eq | bod x₁ eq′  = subst₂ (λ u v → ¬ u ⊑ v) (sym eq) (sym eq′) (g*-off (R.after-φ x₁ un′ (nl-c x₁ nl′)))
  ... | bod x₀ eq | mk refl _ eq′  = subst₂ (λ u v → ¬ u ⊑ v) (sym eq) (sym eq′) (past-g p* (R.after-φ x₀ un (nl-c x₀ nl)))
  ... | bod x₀ eq | bod x₁ eq′     = subst₂ (λ u v → ¬ u ⊑ v) (sym eq) (sym eq′) (RA.apart x₀ x₁ un un′ (nl-c x₀ nl) (nl-c x₁ nl′) ne)

  -- A row past a body's row is the body's.
  later : ∀ {k e k′ e′} → TR P k e → TR P′ k′ e′ → k ≺ k′ → TR P k′ e′ × φ′ k′ ≡ R.φ k′
  later {k} x x′ lt with at x′
  ... | mk refl _ _ = ⊥-elim (≺-absurd {g} {k} (ab x) lt)
  ... | bod x₁ eq   = x₁ , eq

  put-apart′ : ∀ {k e l k′ e′} → TR P′ k e → Put′ k l → TR P′ k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′
             → ¬ l ⊑ φ′ k′ ⊎ l ≡ φ′ k′
  put-apart′ {l = l} x pu x′ un nl lt =
    let x₀ = placed x pu ; (x₁ , eq) = later x₀ x′ lt in subst (λ v → ¬ l ⊑ v ⊎ l ≡ v) (sym eq) (RA.put-apart x₀ (proj₂ pu) x₁ un (nl-c x₁ nl) lt)

  put-past′ : PutPast R′
  put-past′ {k} {l = l} x sh nl x′ (pu , _ , y) lt =
    let x₀ = shown x sh ; x₁ = placed x′ pu in
    subst (_≺ l) (sym (φ-c {k} (ab x₀))) (RA.put-past x₀ sh (nl-c x₀ nl) x₁ (proj₂ pu , put-on x₁ (proj₂ pu) y) lt)

  put-twin′ : ∀ {k e l k′ e′} → TR P′ k e → ¬ Own (TR P′) Late′ k → Put′ k l → TR P′ k′ e′ → Unpinned e′ → ¬ Late′ k′
            → Aside k l k′ (φ′ k′)
  put-twin′ {k} {l = l} {k′} x nw pu x′ un nl with placed x pu | at x′
  ... | x₀ | mk refl _ eq = subst (Aside k l g) (sym eq) (RA.put-ahead g-seen x₀ (proj₂ pu))
  ... | x₀ | bod x₁ eq    = subst (Aside k l k′) (sym eq)
    (RA.put-twin x₀ (λ (_ , x₂ , un₂ , nl₂) → nw (_ , tr-g← g P x₂ , un₂ , (λ (_ , lt) → nl₂ lt))) (proj₂ pu) x₁ un (nl-c x₁ nl))

  pin-own′ : ∀ {y e} → TR P′ y e → Unpinned e → ¬ Late′ y → ∀ {k r l p′} → TR P′ k (pin r) → Put′ k l → TR Q′ l (pin p′)
           → φ′ y ≺ p′ → y ≺ r
  pin-own′ x un nl {p′ = p′} xk pu yl lt with at x
  ... | mk refl _ eq = RA.pin-fair g-seen (placed xk pu) (proj₂ pu) (pinned* yl) (subst (_≺ p′) eq lt)
  ... | bod x₀ eq    = RA.pin-own x₀ un (nl-c x₀ nl) (placed xk pu) (proj₂ pu) (pinned* yl) (subst (_≺ p′) eq lt)

  fair-below′ : ∀ {y e} → TR P′ y e → Unpinned e → ¬ Late′ y → ∀ l ls l* ls*
              → Parts Ψ ρ R′ (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
  fair-below′ {y} x un nl l ls l* ls* with at x
  ... | mk refl _ eq = subst (λ v → Parts Ψ ρ R′ (g ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ g)) (sym eq)
      (parts (λ _ _ → tt) (λ ne → ⊥-elim (ne refl)) (RA.fair-apart (g-good (l ∷ ls) (l* ∷ ls*))))
  ... | bod x₀ eq = subst (λ v → Parts Ψ ρ R′ (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)) (sym eq)
      (parts (λ _ ne → ne) (λ _ zs zs* → fair-ext zs zs* (from-row x₀ un (nl-c x₀ nl) (l ∷ ls) (l* ∷ ls*) g-seen))
        (RA.fair-below x₀ un (nl-c x₀ nl) l ls l* ls*))

  own-seat′ : ∀ {y e} → TR P′ y e → Unpinned e → ¬ Late′ y → ∀ l ls l* ls* → Seated Ψ ρ (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*))
  own-seat′ {y} x un nl l ls l* ls* with at x
  ... | mk refl _ eq = subst (λ v → Seated Ψ ρ (g ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*))) (sym eq) (seat-dn (ix 0 ∷ l ∷ ls) (ix 0 ∷ l* ∷ ls*) st)
  ... | bod x₀ eq    = subst (λ v → Seated Ψ ρ (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*))) (sym eq) (RA.own-seat x₀ un (nl-c x₀ nl) l ls l* ls*)

  put-roots′ : ∀ {y e e′ m} → TR P′ y e → Unpinned e → ¬ Late′ y → TR P′ y e′ → Put′ y m → ∀ l ls l* ls*
             → ∀ {t c r r*} → instantOf y ≡ cascade t r c → instantOf m ≡ cascade t r* c → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*)) asRoot r r*
  put-roots′ {y} x un nl x′ pu l ls l* ls* iy im =
    let x₀ = placed x pu in subst (λ v → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) asRoot _ _) (sym (φ-c {y} (ab x₀)))
      (RA.put-roots x₀ un (nl-c x₀ nl) (placed x′ pu) (proj₂ pu) l ls l* ls* iy im)

  rest : Rest Ψ ρ R′
  rest = record
    { linked = linked′
    ; cuts = λ {k} x sh → let x₀ = shown x sh in subst (Aligned Ψ ρ k) (sym (φ-c {k} (ab x₀))) (RA.cuts x₀ sh)
    ; seen = λ {z} {z*} al ct zp → let S = RA.seen al (down ct zp (proj₁ ct zp) [ ix 1 ] [ ix 1 ]) (≺-trans {z} {p} {o} zp (≺-ext p [])) in alike
        (λ {k} x un nl → lvl ct zp (λ x₀ → cut S x₀ un (nl-c x₀ nl)) (at x))
        (λ x (pu , _ , y) → let x₀ = placed x pu in cut-put S x₀ (proj₂ pu , put-on x₀ (proj₂ pu) y))
        (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p} {k = k} {v = v} {ys = ys} zp (Rel.after R′ x) eq))
    ; apart = apart′ ; put-apart = put-apart′ ; put-past = put-past′ ; twin = twin′
    ; put-ahead = λ F x pu → RA.put-ahead (to-body F) (placed x pu) (proj₂ pu)
    ; put-twin = put-twin′
    ; pin-fair = λ F x pu y lt → RA.pin-fair (to-body F) (placed x pu) (proj₂ pu) (pinned* y) lt
    ; pin-own = pin-own′
    ; fair-below = fair-below′
    ; fair-apart = λ H → parts (λ _ _ → tt) (λ _ zs zs* → fair-ext (ix 0 ∷ zs) (ix 0 ∷ zs*) (back H)) (RA.fair-apart (good-body H))
    ; own-seat = own-seat′
    ; put-roots = put-roots′ }
    where
      lvl : ∀ {z z* k e} → Lvl z z* p p* → z ≺ p → (TR P k e → Lvl z z* k (R.φ k)) → At k e → Lvl z z* k (φ′ k)
      lvl {z} {z*} ct zp f (mk refl _ eq) = subst (Lvl z z* g) (sym eq) (down ct zp (proj₁ ct zp) [ ix 0 ] [ ix 0 ])
      lvl {z} {z*} {k} ct zp f (bod x₀ eq) = subst (Lvl z z* k) (sym eq) (f x₀)

defer-order : ∀ {Γ A} {Ψ : Maps Γ} {ρ : All Table Γ} p p* {P Q H H*} (R : Rel {A} P Q H H* (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])) (S : Side (Deferred p P) p) (S* : Side (Deferred p* Q) p*)
            → Rest Ψ ρ R → LinkedOn Ψ ρ p p* → Rest Ψ ρ (defer-tab p p* R S S*)
defer-order p p* R S S* Rs lk = DeferRests.rest p p* R S S* Rs lk
