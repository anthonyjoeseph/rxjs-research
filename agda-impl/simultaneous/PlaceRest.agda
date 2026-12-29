{-# OPTIONS --safe --guardedness #-}

-- A TABLE RELABELLED IN PLACE KEEPS ITS ORDER FACTS (`rest`).  A map
-- and a scan emit at each of their source's rows and nowhere else, a
-- value for a value, along the source's own map, placements and
-- late rows; and an order fact reads a row's position and kind,
-- never its value.
module simultaneous.PlaceRest where

open import Data.Bool using (T)
open import Data.List using (_∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Sum using (_⊎_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst; subst₂)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Laws.Worlds using (_⊑_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; end; pin; Unpinned; EmissionSet; _≺_; module Scan)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.OwnRows using (Own)
open import simultaneous.TableCorr using (Rel; module Rel)
open import simultaneous.TableDen using (Maps; Aligned)
open import simultaneous.TableFair using (Fair; Parts; Seated)
open import simultaneous.TableKit using (TR; ev)
open import simultaneous.TableMap using (map-tab; tr-map→; tr-pin←; un→; un←)
open import simultaneous.TableScan using (scan-tab; module ScanTab; tr-scan→; scan-src)
open import simultaneous.TablePos using (Linked; Lvl; Order; alike; cut; cut-put; lane; shownᵇ; asRow; asRoot; _⊕ˡ_)
open import simultaneous.PosDown using (Aside)
open import simultaneous.TableEnv using (Rest; module RestAt)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)
open Scan using (ScanT; acc₀; acc; sval; sstep; send; spin)

-- A row in place of another, of its kind.
record Over {A B : Set} (t : Ev A → Set) (e : Ev B) : Set where
  constructor over
  field
    {e₀} : Ev A
    row  : t e₀
    un→′ : Unpinned e → Unpinned e₀
    un←′ : Unpinned e₀ → Unpinned e
    sh   : T (shownᵇ e) → T (shownᵇ e₀)

module InPlace {Γ A B} {Ψ : Maps Γ} {ρ : All Table Γ} {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set}
  {P′ : Table B} {Q′ : Table (IE B)} {p p*}
  (R : Rel P Q H H* p p*) (R′ : Rel P′ Q′ H H* p p*) (Rs : Rest Ψ ρ R)
  (φ= : Rel.φ R′ ≡ Rel.φ R)
  (put→ : ∀ {k l} → Rel.Put R′ k l → Rel.Put R k l)
  (late← : ∀ {k} → Rel.Late R k → Rel.Late R′ k) (late→ : ∀ {k} → Rel.Late R′ k → Rel.Late R k)
  (ro : ∀ {k e} → TR P′ k e → Over (TR P k) e)
  (ro* : ∀ {l e} → TR Q′ l e → Σ (Ev (IE A)) (TR Q l))
  (pn : ∀ {k r} → TR P′ k (pin r) → TR P k (pin r))
  (pn* : ∀ {l r} → TR Q′ l (pin r) → TR Q l (pin r)) where

  module R  = Rel R
  module R′ = Rel R′
  module RA = RestAt Rs

  eq : ∀ k → R.φ k ≡ R′.φ k
  eq k = cong (λ f → f k) (sym φ=)

  up : ∀ {k} → ¬ R′.Late k → ¬ R.Late k
  up nl lt = nl (late← lt)

  own : ∀ {k} → Own (TR P′) R′.Late k → Own (TR P) R.Late k
  own (_ , x , un , nl) = let r = ro x in _ , Over.row r , Over.un→′ r un , up nl

  parts : ∀ {w w*} {K : Pos → Set} → Parts Ψ ρ R w w* K → Parts Ψ ρ R′ w w* K
  parts {w} {w*} (f₁ , f₂) =
      (λ {k} zs zs* x un nl kk → let r = ro x in subst (λ v → Fair Ψ ρ w w* asRow (k ⊕ˡ zs) (v ⊕ˡ zs*)) (eq k) (f₁ zs zs* (Over.row r) (Over.un→′ r un) (up nl) kk))
    , (λ zs zs* x pl kk → f₂ zs zs* (Over.row (ro x)) (put→ pl) kk)

  rest : Rest Ψ ρ R′
  rest = record
    { linked = λ {k} x un nl → let r = ro x in subst (Linked k) (eq k) (RA.linked (Over.row r) (Over.un→′ r un) (up nl))
    ; cuts = λ {k} x sh → let r = ro x in subst (Aligned Ψ ρ k) (eq k) (RA.cuts (Over.row r) (Over.sh r sh))
    ; seen = λ {z} {z*} al ct zp → let S = RA.seen al ct zp in alike
        (λ {k} x un nl → let r = ro x in subst (Lvl z z* k) (eq k) (cut S (Over.row r) (Over.un→′ r un) (up nl)))
        (λ x (pl , _ , y) → cut-put S (Over.row (ro x)) (put→ pl , ro* y))
        (λ {k} {_} {v} {ys} x e → subst (λ m → Σ Pos λ v* → Σ _ λ ys* → z* ≡ m ⊕ˡ (_ ∷ ys*)) (eq k) (lane S {k} {_} {v} {ys} (Over.row (ro x)) e))
    ; apart = λ {k} {k′} x x′ un un′ nl nl′ ne → let r = ro x ; r′ = ro x′ in subst₂ (λ u v → ¬ u ⊑ v) (eq k) (eq k′)
        (RA.apart (Over.row r) (Over.row r′) (Over.un→′ r un) (Over.un→′ r′ un′) (up nl) (up nl′) ne)
    ; put-apart = λ {k} {e} {l} {k′} x pl x′ un nl lt → let r′ = ro x′ in subst (λ v → ¬ l ⊑ v ⊎ l ≡ v) (eq k′)
        (RA.put-apart (Over.row (ro x)) (put→ pl) (Over.row r′) (Over.un→′ r′ un) (up nl) lt)
    ; put-past = λ {k} {l = l} x sh nl x′ (pl , _ , y) lt → let r = ro x in subst (_≺ l) (eq k)
        (RA.put-past (Over.row r) (Over.sh r sh) (up nl) (Over.row (ro x′)) (put→ pl , ro* y) lt)
    ; twin = λ {b} {u} {u*} F {k} x un nl → let r = ro x in subst (Order b u u* k) (eq k) (RA.twin F (Over.row r) (Over.un→′ r un) (up nl))
    ; put-ahead = λ F x pl → RA.put-ahead F (Over.row (ro x)) (put→ pl)
    ; put-twin = λ {k} {l = l} {k′} x nw pl x′ un nl → let r = ro x ; r′ = ro x′ in subst (Aside k l k′) (eq k′)
        (RA.put-twin (Over.row r) (λ (_ , x₁ , u₁ , nl₁) → nw (_ , x , Over.un←′ r (subst Unpinned (R.func x₁ (Over.row r)) u₁) , λ lt → nl₁ (late→ lt)))
          (put→ pl) (Over.row r′) (Over.un→′ r′ un) (up nl))
    ; pin-fair = λ F x pl y lt → RA.pin-fair F (pn x) (put→ pl) (pn* y) lt
    ; pin-own = λ {y} x un nl {p′ = p′} xk pl yl lt → let r = ro x in
        RA.pin-own (Over.row r) (Over.un→′ r un) (up nl) (pn xk) (put→ pl) (pn* yl) (subst (_≺ p′) (sym (eq y)) lt)
    ; fair-below = λ {y} x un nl l ls l* ls* → let r = ro x in subst (λ v → Parts Ψ ρ R′ (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)) (eq y)
        (parts (RA.fair-below (Over.row r) (Over.un→′ r un) (up nl) l ls l* ls*))
    ; fair-apart = λ G → parts (RA.fair-apart G)
    ; own-seat = λ {y} x un nl l ls l* ls* → let r = ro x in subst (λ v → Seated Ψ ρ (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*))) (eq y)
        (RA.own-seat (Over.row r) (Over.un→′ r un) (up nl) l ls l* ls*)
    ; put-roots = λ {y} x un nl x′ pl l ls l* ls* iy im → let r = ro x in subst (λ v → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) asRoot _ _) (eq y)
        (RA.put-roots (Over.row r) (Over.un→′ r un) (up nl) (Over.row (ro x′)) (put→ pl) l ls l* ls* iy im) }

-- A MAP'S AND A SCAN'S ORDER FACTS: their source's.
map-order : ∀ {Γ A B} (f : A → B) {Ψ : Maps Γ} {ρ : All Table Γ} {P Q H H* s s*} (R : Rel P Q H H* s s*) S S*
          → Rest Ψ ρ R → Rest Ψ ρ (map-tab f R S S*)
map-order f {P = P} {Q} R S S* Rs = InPlace.rest R (map-tab f R S S*) Rs refl (λ x → x) (λ x → x) (λ x → x)
  (λ x → row (tr-map→ f P x)) (λ y → let (e₀ , y₀ , _) = tr-map→ _ Q y in e₀ , y₀) (tr-pin← f P) (tr-pin← _ Q)
  where
    row : ∀ {k e} → (Σ (Ev _) λ e₀ → TR P k e₀ × e ≡ ev f e₀) → Over (TR P k) e
    row (e₀ , x₀ , refl) = over x₀ (un→ f e₀) (un← f e₀) (sh e₀)
      where
        sh : ∀ e₀ → T (shownᵇ (ev f e₀)) → T (shownᵇ e₀)
        sh (out _) t = t
        sh end     t = t

scan-order : ∀ {Γ A B} (f : B → A → B) z {Ψ : Maps Γ} {ρ : All Table Γ} {P Q H H* s s*} (R : Rel P Q H H* s s*) S₁ S₁*
           → Rest Ψ ρ R → Rest Ψ ρ (scan-tab f z R S₁ S₁*)
scan-order f z {P = P} {Q} R S₁ S₁* Rs = InPlace.rest R (scan-tab f z R S₁ S₁*) Rs refl (λ x → x) (λ x → x) (λ x → x)
  (λ x → row x) (λ y → let (_ , sc , _) = S.q′→ y in scan-src sc) (λ x → sc-pin (tr-scan→ f z P x))
  (λ y → sc-pin (tr-scan→ _ _ Q (tr-pin← proj₂ _ y)))
  where
    sc-pin : ∀ {X C : Set} {g : C → X → C} {c : C} {t : EmissionSet X} {l r} → ScanT g c t l (pin r) → t l (pin r)
    sc-pin (spin x) = x

    module S = ScanTab f z R

    row : ∀ {k e} → TR S.P′ k e → Over (TR P k) e
    row x with tr-scan→ f z P x
    ... | sval (acc₀ x₀ _)    = over x₀ (λ _ → tt) (λ _ → tt) (λ _ → tt)
    ... | sval (acc _ x₀ _ _) = over x₀ (λ _ → tt) (λ _ → tt) (λ _ → tt)
    ... | sstep x₀ = over x₀ (λ _ → tt) (λ _ → tt) (λ ())
    ... | send x₀  = over x₀ (λ _ → tt) (λ _ → tt) (λ _ → tt)
    ... | spin x₀  = over x₀ (λ ()) (λ ()) (λ ())
