{-# OPTIONS --safe --guardedness #-}

-- A ROW-WISE MAP OF EVENTS CARRIES A SUBTERM'S RECORD (`ev-tab`): each
-- side's tables mapped row by row, positions and constructors kept, so
-- the map, the late placement and every lifting fact are the child's.
-- `map`'s case (`map-tab`) matches a plain value with the elaborated one carrying
-- it, mapped alike.
module simultaneous.TableMap where

open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; _≺_; _≼_)
open import quickcheck.Tabled using (Table; mapRow; mapRows)
open import simultaneous.InstEmit using (valuesOf; instEmit; value; mark)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Attribution using (One; Shown; Live)
open import simultaneous.TableCorr using (Side; Corr; Rel; module Rel)
open import simultaneous.TableKit using (TR; M; ev)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; mapIE)

------------------------------------------------------------------------
-- A table mapped row by row

Mapped : ∀ {A B : Set} → (A → B) → Table A → Table B
Mapped = mapRows

mapRow-ev : ∀ {A B : Set} (f : A → B) k (e : Ev A) → mapRow f (k , e) ≡ (k , ev f e)
mapRow-ev f k (out a) = refl
mapRow-ev f k skip    = refl
mapRow-ev f k end     = refl
mapRow-ev f k (pin r) = refl

tr-map→ : ∀ {A B : Set} (f : A → B) (m : Table A) {k e} → TR (Mapped f m) k e → Σ (Ev A) λ e₀ → TR m k e₀ × e ≡ ev f e₀
tr-map→ f L r with ∈-map⁻ (mapRow f) r
... | (k₀ , e₀) , r₀ , eq =
  let eq′ = trans eq (mapRow-ev f k₀ e₀) in
  e₀ , subst (λ z → TR L z e₀) (sym (cong proj₁ eq′)) r₀ , cong proj₂ eq′

tr-map← : ∀ {A B : Set} (f : A → B) (m : Table A) {k e} → TR m k e → TR (Mapped f m) k (ev f e)
tr-map← f L {k} {e} r = subst (_∈ mapRows f L) (mapRow-ev f k e) (∈-map⁺ (mapRow f) r)

un→ : ∀ {A B : Set} (f : A → B) (e : Ev A) → Unpinned (ev f e) → Unpinned e
un→ f (out a) _ = tt
un→ f skip    _ = tt
un→ f end     _ = tt
un→ f (pin r) ()

un← : ∀ {A B : Set} (f : A → B) (e : Ev A) → Unpinned e → Unpinned (ev f e)
un← f (out a) _ = tt
un← f skip    _ = tt
un← f end     _ = tt
un← f (pin r) ()

-- A mapped row's constructor is its source row's.
ev-pin : ∀ {A B : Set} (f : A → B) (e₀ : Ev A) {r} → ev f e₀ ≡ pin r → e₀ ≡ pin r
ev-pin f (out _) ()
ev-pin f skip    ()
ev-pin f end     ()
ev-pin f (pin r) refl = refl

ev-skip : ∀ {A B : Set} (f : A → B) (e₀ : Ev A) → ev f e₀ ≡ skip → e₀ ≡ skip
ev-skip f (out _) ()
ev-skip f skip    refl = refl
ev-skip f end     ()
ev-skip f (pin r) ()

ev-out : ∀ {A B : Set} (f : A → B) (e₀ : Ev A) {b} → ev f e₀ ≡ out b → Σ A λ a → e₀ ≡ out a × b ≡ f a
ev-out f (out a) refl = a , refl , refl
ev-out f skip    ()
ev-out f end     ()
ev-out f (pin r) ()

module _ {A B : Set} (f : A → B) (m : Table A) where
  tr-pin← : ∀ {k r} → TR (Mapped f m) k (pin r) → TR m k (pin r)
  tr-pin← x with tr-map→ f m x
  ... | e₀ , x₀ , eq = subst (TR m _) (ev-pin f e₀ (sym eq)) x₀

  tr-skip← : ∀ {k} → TR (Mapped f m) k skip → TR m k skip
  tr-skip← x with tr-map→ f m x
  ... | e₀ , x₀ , eq = subst (TR m _) (ev-skip f e₀ (sym eq)) x₀

  -- Live alike: an end maps to an end.
  live-map← : ∀ {k} → Live (TR (Mapped f m)) k → Live (TR m) k
  live-map← lv x = lv (tr-map← f m x)

------------------------------------------------------------------------
-- The record, mapped

module EvTab {A B : Set} (f : A → B) (g : IE A → IE B)
  (lift : ∀ {e e′} → M e e′ → M (ev f e) (ev g e′))
  (back : ∀ e′ → Shown (One valuesOf) (ev g e′) → Shown (One valuesOf) e′)
  {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set} {s s* : Pos} (R : Rel P Q H H* s s*) where

  module R = Rel R

  P′ : Table B
  P′ = Mapped f P

  Q′ : Table (IE B)
  Q′ = Mapped g Q

  back-row : ∀ {k e} → TR P′ k e → Unpinned e → Σ (Ev A) λ e₀ → TR P k e₀ × Unpinned e₀
  back-row x un with tr-map→ f P x
  ... | e₀ , x₀ , refl = e₀ , x₀ , un→ f e₀ un

  Img′ : Pos → Ev B → Set
  Img′ k e = Σ (Ev (IE B)) λ e′ → TR Q′ (R.φ k) e′ × M e e′

  img→ : ∀ {k e} → Corr.Imaged R.corr k e → Img′ k (ev f e)
  img→ (e′ , y , mt) = ev g e′ , tr-map← g Q y , lift mt

  Homed′ : Pos → Set
  Homed′ k = instantOf k ≡ instantOf s
             ⊎ Σ Pos λ k₀ → Σ (Ev B) λ e₀ → TR P′ k₀ e₀ × Unpinned e₀ × ¬ R.Late k₀ × Img′ k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

  homed→ : ∀ {k} → Corr.Homed R.corr k → Homed′ k
  homed→ (inj₁ e) = inj₁ e
  homed→ (inj₂ (k₀ , e₀ , x , un , nl , im , lt , ie)) = inj₂ (k₀ , ev f e₀ , tr-map← f P x , un← f e₀ un , nl , img→ im , lt , ie)

  PutAt′ : Pos → Set
  PutAt′ k = (Σ Pos λ l → Σ (Ev (IE B)) λ e′ → TR Q′ l e′ × R.Put k l) × Homed′ k

  put→ : ∀ {k} → Corr.PutAt R.corr k → PutAt′ k
  put→ ((l , e′ , y , pl) , h) = (l , ev g e′ , tr-map← g Q y , pl) , homed→ h

  Leads′ : Pos → Set
  Leads′ k = ∀ {k′ e′} → TR P′ k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′

  leads→ : ∀ {k} → Corr.Leads R.corr k → Leads′ k
  leads→ ld x′ un′ ie′ with tr-map→ f P x′
  ... | e₀ , x₀ , refl = ld x₀ (un→ f e₀ un′) ie′

  leadsOr : ∀ {k m} → R.φ k ≼ m ⊎ Corr.Leads R.corr k → R.φ k ≼ m ⊎ Leads′ k
  leadsOr (inj₁ le) = inj₁ le
  leadsOr (inj₂ ld) = inj₂ (leads→ ld)

  row→′ : ∀ {k e} → TR P′ k e → Unpinned e → (Img′ k e × ¬ R.Late k) ⊎ (e ≡ skip × R.Late k × PutAt′ k)
  row→′ x un with tr-map→ f P x
  ... | e₀ , x₀ , refl with Corr.row→ R.corr x₀ (un→ f e₀ un)
  ...   | inj₁ (im , nl)   = inj₁ (img→ im , nl)
  ...   | inj₂ (refl , lt , pa) = inj₂ (refl , lt , put→ pa)

  late-put′ : ∀ {k e} → R.Late k → TR P′ k e → e ≡ skip × PutAt′ k
  late-put′ lt x with tr-map→ f P x
  ... | e₀ , x₀ , refl with Corr.late-put R.corr lt x₀
  ...   | refl , pa = refl , put→ pa

  PinAt′ : Pos → Pos → Set
  PinAt′ k p = (Σ Pos λ l → Σ Pos λ p′ → TR Q′ l (pin p′) × R.Put k l
                   × (∀ {k₀ b} → TR P′ k₀ (out b) → R.φ k₀ ≺ p′ → k₀ ≺ p))
               × Homed′ k

  out-back : ∀ {k b} → TR P′ k (out b) → Σ A λ a → TR P k (out a)
  out-back x with tr-map→ f P x
  ... | e₀ , x₀ , eq with ev-out f e₀ (sym eq)
  ...   | a , refl , _ = a , x₀

  pin→′ : ∀ {k p} → TR P′ k (pin p) → PinAt′ k p
  pin→′ x with Corr.pin→ R.corr (tr-pin← f P x)
  ... | (l , p′ , y , pl , past) , h =
    (l , p′ , tr-map← g Q y , pl , λ x′ lt → past (proj₂ (out-back x′)) lt) , homed→ h

  put-before′ : ∀ {k l k′ e′} → TR P′ k skip → R.Put k l → TR P′ k′ e′ → Unpinned e′ → ¬ R.Late k′ → k ≺ k′ → l ≼ R.φ k′
  put-before′ x pl x′ un′ nl′ lt = let (_ , x₀ , u₀) = back-row x′ un′ in Corr.put-before R.corr (tr-skip← f P x) pl x₀ u₀ nl′ lt

  pin-before′ : ∀ {k p l k′ e′} → TR P′ k (pin p) → R.Put k l → TR P′ k′ e′ → Unpinned e′ → ¬ R.Late k′ → k ≺ k′ → l ≼ R.φ k′
  pin-before′ x pl x′ un′ nl′ lt = let (_ , x₀ , u₀) = back-row x′ un′ in Corr.pin-before R.corr (tr-pin← f P x) pl x₀ u₀ nl′ lt

  shown←′ : ∀ {l e′} → TR Q′ l e′ → Shown (One valuesOf) e′
          → Σ Pos λ k → Σ (Ev B) λ e → l ≡ R.φ k × TR P′ k e × Unpinned e × ¬ R.Late k × M e e′
  shown←′ y sh with tr-map→ g Q y
  ... | e₀′ , y₀ , refl with Corr.shown← R.corr y₀ (back e₀′ sh)
  ...   | k , e , eq , x , un , nl , mt = k , ev f e , eq , tr-map← f P x , un← f e un , nl , lift mt

  place′ : ∀ {m e′} → TR Q′ m e′ → Live (TR Q′) m
         → (instantOf m ≡ instantOf s* ⊎ Σ Pos λ k → Σ (Ev B) λ e → TR P′ k e × Unpinned e × ¬ R.Late k × Img′ k e
             × (R.φ k ≼ m ⊎ Leads′ k) × instantOf (R.φ k) ≡ instantOf m) ⊎ R.Hd m
  place′ {m} y lv with tr-map→ g Q y
  ... | e₀′ , y₀ , refl with Corr.place R.corr y₀ (live-map← g Q lv)
  ...   | inj₂ h = inj₂ h
  ...   | inj₁ (inj₁ e) = inj₁ (inj₁ e)
  ...   | inj₁ (inj₂ (k , e , x , un , nl , im , le , ie)) = inj₁ (inj₂ (k , ev f e , tr-map← f P x , un← f e un , nl , img→ im , leadsOr {m = m} le , ie))

  corr′ : Corr s s* R.φ R.Put R.Late R.Hd (TR P′) (TR Q′)
  corr′ = record
    { row→ = row→′ ; late-put = late-put′ ; pin→ = pin→′ ; put-before = put-before′ ; pin-before = pin-before′
    ; shown← = shown←′ ; place = place′
    ; mono = λ x x′ un un′ nl nl′ lt → let (_ , x₀ , u₀) = back-row x un ; (_ , x₁ , u₁) = back-row x′ un′ in Corr.mono R.corr x₀ x₁ u₀ u₁ nl nl′ lt
    ; inst = λ x x′ un un′ nl nl′ → let (_ , x₀ , u₀) = back-row x un ; (_ , x₁ , u₁) = back-row x′ un′ in Corr.inst R.corr x₀ x₁ u₀ u₁ nl nl′
    ; home = λ x un nl → let (_ , x₀ , u₀) = back-row x un in Corr.home R.corr x₀ u₀ nl }

  rel′ : Side P′ s → Side Q′ s* → Rel P′ Q′ H H* s s*
  rel′ S S* = record
    { φ = R.φ ; Put = R.Put ; Late = R.Late ; Hd = R.Hd ; corr = corr′
    ; side = S ; side* = S* ; over = R.over
    ; after-φ = λ x un nl → let (_ , x₀ , u₀) = back-row x un in R.after-φ x₀ u₀ nl }

ev-tab : ∀ {A B : Set} (f : A → B) (g : IE A → IE B)
       → (∀ {e e′} → M e e′ → M (ev f e) (ev g e′))
       → (∀ e′ → Shown (One valuesOf) (ev g e′) → Shown (One valuesOf) e′)
       → ∀ {P Q H H* s s*} → Rel P Q H H* s s* → Side (Mapped f P) s → Side (Mapped g Q) s*
       → Rel (Mapped f P) (Mapped g Q) H H* s s*
ev-tab f g lift back R = EvTab.rel′ f g lift back R

------------------------------------------------------------------------
-- `map`

private
  vals-map : ∀ {A B : Set} (f : A → B) (x : IE A) {a} → valuesOf x ≡ a ∷ [] → valuesOf (mapIE f x) ≡ f a ∷ []
  vals-map f (instEmit (value b) n) refl = refl
  vals-map f (instEmit (mark m) n) ()

  shown-map : ∀ {A B : Set} (f : A → B) (e′ : Ev (IE A)) → Shown (One valuesOf) (ev (mapIE f) e′) → Shown (One valuesOf) e′
  shown-map f (out (instEmit (value a) n)) _ = a , refl
  shown-map f (out (instEmit (mark m) n)) (_ , ())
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

map-tab : ∀ {A B} (f : A → B) {P Q H H* s s*} → Rel P Q H H* s s*
        → Side (mapRows f P) s → Side (mapRows (mapIE f) Q) s*
        → Rel (mapRows f P) (mapRows (mapIE f) Q) H H* s s*
map-tab f = ev-tab f (mapIE f) (m-map f) (shown-map f)
