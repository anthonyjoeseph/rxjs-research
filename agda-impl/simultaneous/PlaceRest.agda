{-# OPTIONS --safe --guardedness #-}

-- A TABLE RELABELLED IN PLACE KEEPS ITS ORDER FACTS (`in-place`).  A map
-- and a scan emit at each of their source's rows and nowhere else, a
-- value for a value, along the source's own map, placements, late rows
-- and boundaries; and an order fact reads a row's position and kind,
-- never its value.
module simultaneous.PlaceRest where

open import Data.Bool using (T)
open import Data.List using (_∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Sum using (_⊎_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst; subst₂)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Laws.Worlds using (_⊑_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; end; pin; Unpinned; EmissionSet; _≺_; module Scan)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.HorizonCorr using (module Inter; module SubX; Own; OwnPut)
open import simultaneous.TableCorr using (Rel; module Rel; OkAt)
open import simultaneous.TableDen using (Maps; AlignedAt)
open import simultaneous.TableFair using (Fair; Parts; BdFair; bdFair; EnvCut; Seated)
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

module InPlace {Γ A B} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))}
  {P′ : ℕ → Maybe (Tb.Listed B)} {Q′ : ℕ → Maybe (Tb.Listed (IE B))} {p p* Sp}
  (R : Rel Sp P Q p p*) (R′ : Rel Sp P′ Q′ p p*) (Rs : Rest Ψ ρ R)
  (φ= : Rel.φ R′ ≡ Rel.φ R)
  (put→ : ∀ {N k l} → Rel.Put R′ N k l → Rel.Put R N k l)
  (late← : ∀ {N k} → Rel.Late R N k → Rel.Late R′ N k) (late→ : ∀ {N k} → Rel.Late R′ N k → Rel.Late R N k)
  (bd→ : ∀ {N b g} → Rel.Bd R N b g → Rel.Bd R′ N b g) (bd← : ∀ {N b g} → Rel.Bd R′ N b g → Rel.Bd R N b g)
  (bd*→ : ∀ {N b g} → Rel.Bd* R N b g → Rel.Bd* R′ N b g) (bd*← : ∀ {N b g} → Rel.Bd* R′ N b g → Rel.Bd* R N b g)
  (ro : ∀ N {k e} → TR (P′ N) k e → Over (TR (P N) k) e)
  (ro* : ∀ N {l e} → TR (Q′ N) l e → Σ (Ev (IE A)) (TR (Q N) l))
  (pn : ∀ N {k r} → TR (P′ N) k (pin r) → TR (P N) k (pin r))
  (pn* : ∀ N {l r} → TR (Q′ N) l (pin r) → TR (Q N) l (pin r)) where

  module R  = Rel R
  module R′ = Rel R′
  module RA = RestAt Rs

  eq : ∀ N k → R.φ N k ≡ R′.φ N k
  eq N k = cong (λ f → f N k) (sym φ=)

  up : ∀ {N k} → ¬ R′.Late N k → ¬ R.Late N k
  up nl lt = nl (late← lt)

  own : ∀ N {k} → Own (TR (P′ N)) (R′.Late N) k → Own (TR (P N)) (R.Late N) k
  own N (_ , x , un , nl) = let r = ro N x in _ , Over.row r , Over.un→′ r un , up nl

  bd-fair : ∀ N {z z*} → BdFair Ψ ρ N p p* (TR (P N)) (R.φ N) (R.Late N) z z* → BdFair Ψ ρ N p p* (TR (P′ N)) (R′.φ N) (R′.Late N) z z*
  bd-fair N {z} {z*} bf = bdFair
    (λ {y} o l ls l* ls* → subst (λ v → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) asRoot z z*) (eq N y) (BdFair.below bf (own N o) l ls l* ls*))
    (BdFair.ords bf) (BdFair.apart bf)

  parts : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} {K : Pos → Set} → Parts Ψ ρ R N w w* K → Parts Ψ ρ R′ N w w* K
  parts N {w} {w*} (f₁ , f₂) =
      (λ {k} zs zs* x un nl kk → let r = ro N x in subst (λ v → Fair Ψ ρ N w w* asRow (k ⊕ˡ zs) (v ⊕ˡ zs*)) (eq N k) (f₁ zs zs* (Over.row r) (Over.un→′ r un) (up nl) kk))
    , (λ zs zs* x pl kk → f₂ zs zs* (Over.row (ro N x)) (put→ pl) kk)

  rest : Rest Ψ ρ R′
  rest = record
    { linked = λ N {k} x un nl → let r = ro N x in subst (Linked k) (eq N k) (RA.linked N (Over.row r) (Over.un→′ r un) (up nl))
    ; cuts = λ N {k} x sh → let r = ro N x in subst (AlignedAt Ψ ρ N k) (eq N k) (RA.cuts N (Over.row r) (Over.sh r sh))
    ; seen = λ N {z} {z*} al ct zp → let S = RA.seen N al ct zp in alike
        (λ {k} x un nl → let r = ro N x in subst (Lvl z z* k) (eq N k) (cut S (Over.row r) (Over.un→′ r un) (up nl)))
        (λ x (pl , _ , y) → cut-put S (Over.row (ro N x)) (put→ pl , ro* N y))
        (λ {k} {_} {v} {ys} x e → subst (λ m → Σ Pos λ v* → Σ _ λ ys* → z* ≡ m ⊕ˡ (_ ∷ ys*)) (eq N k) (lane S {k} {_} {v} {ys} (Over.row (ro N x)) e))
    ; bcorr-env = λ N → subst (λ f → Inter.BCorrX (Own (TR (P′ N)) (R′.Late N)) (f N) (OwnPut (TR (P′ N)) (R′.Put N)) (R′.Bd N) (R′.Bd* N)
                                       (λ z z* → EnvCut Ψ ρ N z z* × BdFair Ψ ρ N p p* (TR (P′ N)) (R′.φ N) (R′.Late N) z z*)) (sym φ=)
        (SubX.restrict (own N) (λ ((_ , x) , pl) → (_ , Over.row (ro N x)) , put→ pl) bd→ bd← bd*→ bd*←
          (Inter.weakenX _ _ _ _ _ (λ (ec , bf) → ec , bd-fair N bf) (RA.bcorr-env N)))
    ; apart = λ N {k} {k′} x x′ un un′ nl nl′ ne → let r = ro N x ; r′ = ro N x′ in subst₂ (λ u v → ¬ u ⊑ v) (eq N k) (eq N k′)
        (RA.apart N (Over.row r) (Over.row r′) (Over.un→′ r un) (Over.un→′ r′ un′) (up nl) (up nl′) ne)
    ; put-apart = λ N {k} {e} {l} {k′} x pl x′ un nl lt → let r′ = ro N x′ in subst (λ v → ¬ l ⊑ v ⊎ l ≡ v) (eq N k′)
        (RA.put-apart N (Over.row (ro N x)) (put→ pl) (Over.row r′) (Over.un→′ r′ un) (up nl) lt)
    ; put-past = λ N {k} {l = l} x sh nl x′ (pl , _ , y) lt → let r = ro N x in subst (_≺ l) (eq N k)
        (RA.put-past N (Over.row r) (Over.sh r sh) (up nl) (Over.row (ro N x′)) (put→ pl , ro* N y) lt)
    ; twin = λ N {b} {u} {u*} F {k} x un nl → let r = ro N x in subst (Order b u u* k) (eq N k) (RA.twin N F (Over.row r) (Over.un→′ r un) (up nl))
    ; put-ahead = λ N F x pl → RA.put-ahead N F (Over.row (ro N x)) (put→ pl)
    ; put-twin = λ N {k} {l = l} {k′} x nw pl x′ un nl → let r = ro N x ; r′ = ro N x′ in subst (Aside k l k′) (eq N k′)
        (RA.put-twin N (Over.row r) (λ (_ , x₁ , u₁ , nl₁) → nw (_ , x , Over.un←′ r (subst Unpinned (R.func {N} x₁ (Over.row r)) u₁) , λ lt → nl₁ (late→ lt)))
          (put→ pl) (Over.row r′) (Over.un→′ r′ un) (up nl))
    ; put-to = λ N ec F x pl lt → RA.put-to N ec F (Over.row (ro N x)) (put→ pl) lt
    ; put-from = λ N wd ec F x pl lt → RA.put-from N wd ec F (Over.row (ro N x)) (put→ pl) lt
    ; pin-fair = λ N F x pl y lt → RA.pin-fair N F (pn N x) (put→ pl) (pn* N y) lt
    ; pin-own = λ N {y} x un nl {p′ = p′} xk pl yl lt → let r = ro N x in
        RA.pin-own N (Over.row r) (Over.un→′ r un) (up nl) (pn N xk) (put→ pl) (pn* N yl) (subst (_≺ p′) (sym (eq N y)) lt)
    ; fair-below = λ N {y} x un nl l ls l* ls* → let r = ro N x in subst (λ v → Parts Ψ ρ R′ N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)) (eq N y)
        (parts N (RA.fair-below N (Over.row r) (Over.un→′ r un) (up nl) l ls l* ls*))
    ; fair-apart = λ N G → parts N (RA.fair-apart N G)
    ; own-seat = λ N {y} x un nl l ls l* ls* → let r = ro N x in subst (λ v → Seated Ψ ρ N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*))) (eq N y)
        (RA.own-seat N (Over.row r) (Over.un→′ r un) (up nl) l ls l* ls*)
    ; put-roots = λ N {y} x un nl x′ pl l ls l* ls* iy im → let r = ro N x in subst (λ v → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) asRoot _ _) (eq N y)
        (RA.put-roots N (Over.row r) (Over.un→′ r un) (up nl) (Over.row (ro N x′)) (put→ pl) l ls l* ls* iy im) }

-- A MAP'S AND A SCAN'S ORDER FACTS: their source's.
map-order : ∀ {Γ A B} (f : A → B) {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {P Q s s* Sp} (R : Rel Sp P Q s s*)
          → Rest Ψ ρ R → Rest Ψ ρ (map-tab f R)
map-order f {P = P} {Q} R Rs = InPlace.rest R (map-tab f R) Rs refl (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x)
  (λ N x → row (tr-map→ f (P N) x)) (λ N y → let (e₀ , y₀ , _) = tr-map→ _ (Q N) y in e₀ , y₀) (λ N → tr-pin← f (P N)) (λ N → tr-pin← _ (Q N))
  where
    row : ∀ {N k e} → (Σ (Ev _) λ e₀ → TR (P N) k e₀ × e ≡ ev f e₀) → Over (TR (P N) k) e
    row (e₀ , x₀ , refl) = over x₀ (un→ f e₀) (un← f e₀) (sh e₀)
      where
        sh : ∀ e₀ → T (shownᵇ (ev f e₀)) → T (shownᵇ e₀)
        sh (out _) t = t
        sh end     t = t

scan-order : ∀ {Γ A B} (f : B → A → B) z {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {P Q s s* Sp} (R : Rel Sp P Q s s*) uP uQ
           → Rest Ψ ρ R → Rest Ψ ρ (scan-tab f z R uP uQ)
scan-order f z {P = P} {Q} R uP uQ Rs = InPlace.rest R (scan-tab f z R uP uQ) Rs refl (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x)
  (λ N x → row N x) (λ N y → let (_ , sc , _) = S.q′→ {N} y in scan-src sc) (λ N x → sc-pin (tr-scan→ f z (P N) x))
  (λ N y → sc-pin (tr-scan→ _ _ (Q N) (tr-pin← proj₂ _ y)))
  where
    sc-pin : ∀ {X C : Set} {g : C → X → C} {c : C} {t : EmissionSet X} {l r} → ScanT g c t l (pin r) → t l (pin r)
    sc-pin (spin x) = x

    module S = ScanTab f z R uP uQ

    row : ∀ N {k e} → TR (S.P′ N) k e → Over (TR (P N) k) e
    row N x with tr-scan→ f z (P N) x
    ... | sval (acc₀ x₀ _)    = over x₀ (λ _ → tt) (λ _ → tt) (λ _ → tt)
    ... | sval (acc _ x₀ _ _) = over x₀ (λ _ → tt) (λ _ → tt) (λ _ → tt)
    ... | sstep x₀ = over x₀ (λ _ → tt) (λ _ → tt) (λ ())
    ... | send x₀  = over x₀ (λ _ → tt) (λ _ → tt) (λ _ → tt)
    ... | spin x₀  = over x₀ (λ ()) (λ ()) (λ ())
