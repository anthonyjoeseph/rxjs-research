{-# OPTIONS --safe --guardedness #-}

-- A ROW-WISE MAP OF EVENTS CARRIES A SUBTERM'S RECORD (`ev-tab`): each
-- side's tables mapped row by row, positions and constructors kept, so
-- the map, the late placement and every lifting fact are the child's.
-- Agreement crosses the map forward row by row, and back through the
-- child's coherence: a mapped table keeps its child's shape.  `map`'s
-- case (`map-tab`) matches a plain value with the elaborated one carrying
-- it, mapped alike.
module sobs.proof.map.TableMap where

open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import denotation.Position using (Pos)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; _≺_; _≼_)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (bind; mapRows)
open import sobs.implementation.InstEmit using (valuesOf; value; begin; IE)
open import sobs.implementation.Operators using (module Operators)
open import library.Readings using (instantOf)
open import library.Attribution using (One; Shown; Live)
open import library.Horizon using (Tag)
open import library.HorizonCorr using (module Sub)
open import library.ReadRows using (Muted)
open import sobs.proof.common.TableCorr using (Corr)
open import library.OkAt using (OkAt)
open import sobs.proof.common.RelRecord using (Side; Rel; module Rel; stable-over)
open import library.TableKit using (TR; ev)
open import sobs.proof.common.Matched using (M)

open import library.MapRows using (Mapped; ev-out; live-map←; tr-map←; tr-map→; tr-pin←; tr-skip←; un←; un→)

open Operators {C = Timeline} ending using (mapIE)

module EvTab {A B : Set} (f : A → B) (g : IE A → IE B)
  (lift : ∀ {e e′} → M e e′ → M (ev f e) (ev g e′))
  (back : ∀ e′ → Shown (One valuesOf) (ev g e′) → Shown (One valuesOf) e′)
  {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {s s* : Pos} {Sp} (R : Rel Sp P Q H H* s s*) where

  module R = Rel R

  P′ : ℕ → Maybe (Tb.Listed B)
  P′ N = Mapped f (P N)

  Q′ : ℕ → Maybe (Tb.Listed (IE B))
  Q′ N = Mapped g (Q N)

  back-row : ∀ N {k e} → TR (P′ N) k e → Unpinned e → Σ (Ev A) λ e₀ → TR (P N) k e₀ × Unpinned e₀
  back-row N x un with tr-map→ f (P N) x
  ... | e₀ , x₀ , refl = e₀ , x₀ , un→ f e₀ un

  Img′ : ℕ → Pos → Ev B → Set
  Img′ N k e = Σ (Ev (IE B)) λ e′ → TR (Q′ N) (R.φ N k) e′ × M e e′

  img→ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → Corr.Imaged (R.corr N) k e → Img′ N k (ev f e)
  img→ {N} (e′ , y , mt) = ev g e′ , tr-map← g (Q N) y , lift mt

  Homed′ : ℕ → Pos → Set
  Homed′ N k = instantOf k ≡ instantOf s
             ⊎ Σ Pos λ k₀ → Σ (Ev B) λ e₀ → TR (P′ N) k₀ e₀ × Unpinned e₀ × ¬ R.Late N k₀ × Img′ N k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

  homed→ : ∀ {N k} ⦃ _ : OkAt Sp N ⦄ → Corr.Homed (R.corr N) k → Homed′ N k
  homed→ (inj₁ e) = inj₁ e
  homed→ {N} (inj₂ (k₀ , e₀ , x , un , nl , im , lt , ie)) = inj₂ (k₀ , ev f e₀ , tr-map← f (P N) x , un← f e₀ un , nl , img→ im , lt , ie)

  PutAt′ : ℕ → Pos → Set
  PutAt′ N k = (Σ Pos λ l → Σ (Ev (IE B)) λ e′ → TR (Q′ N) l e′ × R.Put N k l) × Homed′ N k

  put→ : ∀ {N k} ⦃ _ : OkAt Sp N ⦄ → Corr.PutAt (R.corr N) k → PutAt′ N k
  put→ {N} ((l , e′ , y , pl) , h) = (l , ev g e′ , tr-map← g (Q N) y , pl) , homed→ h

  Leads′ : ℕ → Pos → Set
  Leads′ N k = ∀ {k′ e′} → TR (P′ N) k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′

  leads→ : ∀ {N k} ⦃ _ : OkAt Sp N ⦄ → Corr.Leads (R.corr N) k → Leads′ N k
  leads→ {N} ld x′ un′ ie′ with tr-map→ f (P N) x′
  ... | e₀ , x₀ , refl = ld x₀ (un→ f e₀ un′) ie′

  leadsOr : ∀ {N k m} ⦃ _ : OkAt Sp N ⦄ → R.φ N k ≼ m ⊎ Corr.Leads (R.corr N) k → R.φ N k ≼ m ⊎ Leads′ N k
  leadsOr (inj₁ le) = inj₁ le
  leadsOr (inj₂ ld) = inj₂ (leads→ ld)

  row→′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P′ N) k e → Unpinned e → (Img′ N k e × ¬ R.Late N k) ⊎ (e ≡ skip × R.Late N k × PutAt′ N k)
  row→′ N x un with tr-map→ f (P N) x
  ... | e₀ , x₀ , refl with Corr.row→ (R.corr N) x₀ (un→ f e₀ un)
  ...   | inj₁ (im , nl)   = inj₁ (img→ im , nl)
  ...   | inj₂ (refl , lt , pa) = inj₂ (refl , lt , put→ pa)

  late-put′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → R.Late N k → TR (P′ N) k e → e ≡ skip × PutAt′ N k
  late-put′ N lt x with tr-map→ f (P N) x
  ... | e₀ , x₀ , refl with Corr.late-put (R.corr N) lt x₀
  ...   | refl , pa = refl , put→ pa

  PinAt′ : ℕ → Pos → Pos → Set
  PinAt′ N k p = (Σ Pos λ l → Σ Pos λ p′ → TR (Q′ N) l (pin p′) × R.Put N k l
                   × (∀ {k₀ b} → TR (P′ N) k₀ (out b) → R.φ N k₀ ≺ p′ → k₀ ≺ p))
               × Homed′ N k

  out-back : ∀ N {k b} → TR (P′ N) k (out b) → Σ A λ a → TR (P N) k (out a)
  out-back N x with tr-map→ f (P N) x
  ... | e₀ , x₀ , eq with ev-out f e₀ (sym eq)
  ...   | a , refl , _ = a , x₀

  pin→′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k p} → TR (P′ N) k (pin p) → PinAt′ N k p
  pin→′ N x with Corr.pin→ (R.corr N) (tr-pin← f (P N) x)
  ... | (l , p′ , y , pl , past) , h =
    (l , p′ , tr-map← g (Q N) y , pl , λ x′ lt → past (proj₂ (out-back N x′)) lt) , homed→ h

  put-before′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′ e′} → TR (P′ N) k skip → R.Put N k l → TR (P′ N) k′ e′ → Unpinned e′ → ¬ R.Late N k′ → k ≺ k′ → l ≼ R.φ N k′
  put-before′ N x pl x′ un′ nl′ lt = let (_ , x₀ , u₀) = back-row N x′ un′ in Corr.put-before (R.corr N) (tr-skip← f (P N) x) pl x₀ u₀ nl′ lt

  pin-before′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k p l k′ e′} → TR (P′ N) k (pin p) → R.Put N k l → TR (P′ N) k′ e′ → Unpinned e′ → ¬ R.Late N k′ → k ≺ k′ → l ≼ R.φ N k′
  pin-before′ N x pl x′ un′ nl′ lt = let (_ , x₀ , u₀) = back-row N x′ un′ in Corr.pin-before (R.corr N) (tr-pin← f (P N) x) pl x₀ u₀ nl′ lt

  put-mute′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l} → TR (P′ N) k skip → R.Put N k l → Σ (Ev (IE B)) λ e* → TR (Q′ N) l e* × Muted e*
  put-mute′ N x pl with Corr.put-mute (R.corr N) (tr-skip← f (P N) x) pl
  ... | _ , y , inj₁ refl       = skip , tr-map← g (Q N) y , inj₁ refl
  ... | _ , y , inj₂ (r , refl) = pin r , tr-map← g (Q N) y , inj₂ (r , refl)

  shown←′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {l e′} → TR (Q′ N) l e′ → Shown (One valuesOf) e′
          → Σ Pos λ k → Σ (Ev B) λ e → l ≡ R.φ N k × TR (P′ N) k e × Unpinned e × ¬ R.Late N k × M e e′
  shown←′ N y sh with tr-map→ g (Q N) y
  ... | e₀′ , y₀ , refl with Corr.shown← (R.corr N) y₀ (back e₀′ sh)
  ...   | k , e , eq , x , un , nl , mt = k , ev f e , eq , tr-map← f (P N) x , un← f e un , nl , lift mt

  place′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {m e′} → TR (Q′ N) m e′ → Live (TR (Q′ N)) m
         → (instantOf m ≡ instantOf s* ⊎ Σ Pos λ k → Σ (Ev B) λ e → TR (P′ N) k e × Unpinned e × ¬ R.Late N k × Img′ N k e
             × (R.φ N k ≼ m ⊎ Leads′ N k) × instantOf (R.φ N k) ≡ instantOf m) ⊎ R.Hd N m
  place′ N {m} y lv with tr-map→ g (Q N) y
  ... | e₀′ , y₀ , refl with Corr.place (R.corr N) y₀ (live-map← g (Q N) lv)
  ...   | inj₂ h = inj₂ h
  ...   | inj₁ (inj₁ e) = inj₁ (inj₁ e)
  ...   | inj₁ (inj₂ (k , e , x , un , nl , im , le , ie)) = inj₁ (inj₂ (k , ev f e , tr-map← f (P N) x , un← f e un , nl , img→ im , leadsOr {m = m} le , ie))

  corr′ : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr s s* (R.φ N) (R.Put N) (R.Late N) (R.Hd N) (TR (P′ N)) (TR (Q′ N))
  corr′ N = record
    { row→ = row→′ N ; late-put = late-put′ N ; pin→ = pin→′ N ; put-before = put-before′ N ; put-mute = put-mute′ N ; pin-before = pin-before′ N
    ; shown← = shown←′ N ; place = place′ N
    ; mono = λ x x′ un un′ nl nl′ lt → let (_ , x₀ , u₀) = back-row N x un ; (_ , x₁ , u₁) = back-row N x′ un′ in Corr.mono (R.corr N) x₀ x₁ u₀ u₁ nl nl′ lt
    ; inst = λ x x′ un un′ nl nl′ → let (_ , x₀ , u₀) = back-row N x un ; (_ , x₁ , u₁) = back-row N x′ un′ in Corr.inst (R.corr N) x₀ x₁ u₀ u₁ nl nl′
    ; home = λ x un nl → let (_ , x₀ , u₀) = back-row N x un in Corr.home (R.corr N) x₀ u₀ nl }

  rel′ : Side P′ H s → Side Q′ H* s* → Rel Sp P′ Q′ H H* s s*
  rel′ S S* = record
    { φ = R.φ ; Put = R.Put ; Late = R.Late ; Hd = R.Hd ; corr = λ N → corr′ N
    ; side = S ; side* = S*
    ; after-φ = λ {N} x un nl → let (_ , x₀ , u₀) = back-row N x un in R.after-φ x₀ u₀ nl
    ; bcorr = λ N → Sub.restrict (λ { (_ , x , un , nl) → let (e₀ , x₀ , u₀) = back-row N x un in e₀ , x₀ , u₀ , nl })
        (λ { ((_ , x) , pl) → (_ , proj₁ (proj₂ (tr-map→ f (P N) x))) , pl }) (R.bcorr N)
    ; stable = stable-over R (Side.bounded S) (λ bd → bd) (λ {N} x → let (e₀ , x₀ , eq) = tr-map→ f (P N) x in e₀ , x₀ , λ un → un→ f e₀ (subst Unpinned eq un))
        (λ {N} x → tr-pin← f (P N) x) (λ {N} x → tr-map← f (P N) x) (λ {N} _ _ y → tr-pin← g (Q N) y) }

ev-tab : ∀ {A B : Set} (f : A → B) (g : IE A → IE B)
       → (∀ {e e′} → M e e′ → M (ev f e) (ev g e′))
       → (∀ e′ → Shown (One valuesOf) (ev g e′) → Shown (One valuesOf) e′)
       → ∀ {P Q H H* s s* Sp} → Rel Sp P Q H H* s s* → Side (λ N → Mapped f (P N)) H s → Side (λ N → Mapped g (Q N)) H* s*
       → Rel Sp (λ N → Mapped f (P N)) (λ N → Mapped g (Q N)) H H* s s*
ev-tab f g lift back R = EvTab.rel′ f g lift back R

------------------------------------------------------------------------
-- `map`

private
  vals-map : ∀ {A B : Set} (f : A → B) (x : IE A) {a} → valuesOf x ≡ a ∷ [] → valuesOf (mapIE f x) ≡ f a ∷ []
  vals-map f (value b) refl = refl
  vals-map f begin ()

  shown-map : ∀ {A B : Set} (f : A → B) (e′ : Ev (IE A)) → Shown (One valuesOf) (ev (mapIE f) e′) → Shown (One valuesOf) e′
  shown-map f (out (value a)) _ = a , refl
  shown-map f (out begin) (_ , ())
  shown-map f end _ = tt
  shown-map f skip ()
  shown-map f (pin r) ()

  m-map : ∀ {A B : Set} (f : A → B) {e : Ev A} {e′ : Ev (IE A)} → M e e′ → M (ev f e) (ev (mapIE f) e′)
  m-map f {out a} (c , _) with c tt
  ... | x , refl , rd = (λ _ → mapIE f x , refl , vals-map f x rd) , (λ n → ⊥-elim (n tt))
  m-map f {end} (c , _) with c tt
  ... | refl = (λ _ → refl) , (λ n → ⊥-elim (n tt))
  m-map f {skip} {e′} (_ , d) = (λ ()) , (λ _ sh → d (λ ()) (shown-map f e′ sh))
  m-map f {pin r} {e′} (_ , d) = (λ ()) , (λ _ sh → d (λ ()) (shown-map f e′ sh))

map-tab : ∀ {A B} (f : A → B) {P Q H H* s s* Sp} → Rel Sp P Q H H* s s*
        → Side (λ N → bind (P N) λ l → just (mapRows f l)) H s → Side (λ N → bind (Q N) λ l → just (mapRows (mapIE f) l)) H* s*
        → Rel Sp (λ N → bind (P N) λ l → just (mapRows f l)) (λ N → bind (Q N) λ l → just (mapRows (mapIE f) l)) H H* s s*
map-tab f = ev-tab f (mapIE f) (m-map f) (shown-map f)
