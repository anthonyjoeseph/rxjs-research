{-# OPTIONS --safe --guardedness #-}

-- A GUARD ROW CARRIES A SUBTERM'S RECORD (`defer-tab`): a `defer`'s
-- tables hold a skip at the subscription's first tick, before every row
-- of the child's, subscribed at its second.  The plain guard is imaged on
-- the elaborated one; every child row keeps the child's image, its late
-- placement and its lifting facts.  Nothing of the child's lies at or
-- under the guard.
module simultaneous.TableDefer where

open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (yes; no; ¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; _≟ⁱ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh; <ᵖ-part)
open import denotation.EmissionSet using (Ev; out; skip; pin; Unpinned; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-absurd; ≺→≼; ≺-≼-≺; ≼-trans; ≺-ext; ticks)
open import denotation.Laws.Worlds using (⊕-assoc)
open import quickcheck.Tabled using (Table)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Attribution using (One; Shown; Live)
open import simultaneous.TableCorr using (Side; Corr; Rel; module Rel)
open import simultaneous.TableKit using (TR; M; m-ss)
open import simultaneous.TakeCut using (inst-⊕)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

------------------------------------------------------------------------
-- A table with a skip at `q` before its rows

Guarded : ∀ {X : Set} → Pos → Table X → Table X
Guarded q m = (q , skip) ∷ m

tr-g→ : ∀ {X : Set} q (m : Table X) {k e} → TR (Guarded q m) k e → (k ≡ q × e ≡ skip) ⊎ TR m k e
tr-g→ q m (here refl) = inj₁ (refl , refl)
tr-g→ q m (there r)   = inj₂ r

tr-g← : ∀ {X : Set} q (m : Table X) {k e} → TR m k e → TR (Guarded q m) k e
tr-g← q _ = there

tr-g0 : ∀ {X : Set} q (m : Table X) → TR (Guarded q m) q skip
tr-g0 q _ = here refl

-- Every row of `m` past `q`.
Past : ∀ {X : Set} → Pos → Table X → Set
Past {X} q m = ∀ {y} {e : Ev X} → TR m y e → q ≺ y

module _ {X : Set} (q : Pos) where
  -- A guarded row past the guard is the child's.
  strip : ∀ (n : Table X) {y e} → q ≺ y → TR (Guarded q n) y e → TR n y e
  strip n lt x with tr-g→ q n x
  ... | inj₁ (refl , _) = ⊥-elim (≺-irrefl {q} lt)
  ... | inj₂ x₀         = x₀

------------------------------------------------------------------------
-- The record, guarded

-- A guard's map over its child's: the guard on its image, any other row
-- along the child's.
guardφ : Pos → Pos → (Pos → Pos) → Pos → Pos
guardφ g g* ψ k with k ≟ᵖ g
... | yes _ = g*
... | no _  = ψ k

module DeferTab {A : Set} (p p* : Pos) {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set}
  (R : Rel P Q H H* (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])) where

  module R = Rel R

  g g* o o* : Pos
  g  = p ⊕ [ ix 0 ]
  g* = p* ⊕ [ ix 0 ]
  o  = p ⊕ [ ix 1 ]
  o* = p* ⊕ [ ix 1 ]

  P′ : Table A
  P′ = Guarded g P

  Q′ : Table (IE A)
  Q′ = Guarded g* Q

  -- The guard's first tick before the child's second.
  ab : Past g P
  ab {y} x = ≺-≼-≺ {g} {o} {y} (ticks p 0) (R.after x)

  -- Nothing of the child's lies under the guard.
  under : ∀ l ys → (g ⊕ (l ∷ ys)) ≺ o
  under l ys = subst (_≺ o) (sym (⊕-assoc p [ ix 0 ] (l ∷ ys))) (Equivalence.from T-≡ (<ᵖ-part p (l ∷ ys) [] refl))

  under* : ∀ l ys → (g* ⊕ (l ∷ ys)) ≺ o*
  under* l ys = subst (_≺ o*) (sym (⊕-assoc p* [ ix 0 ] (l ∷ ys))) (Equivalence.from T-≡ (<ᵖ-part p* (l ∷ ys) [] refl))

  und : ∀ {l ys e} → TR P (g ⊕ (l ∷ ys)) e → ⊥
  und {l} {ys} x = R.after x (under l ys)

  ig : instantOf g ≡ instantOf o
  ig = trans (inst-⊕ p [ ix 0 ]) (sym (inst-⊕ p [ ix 1 ]))

  ig* : instantOf g* ≡ instantOf o*
  ig* = trans (inst-⊕ p* [ ix 0 ]) (sym (inst-⊕ p* [ ix 1 ]))

  -- The map: the guard on the guard, the child's rows on their images.
  φ′ : Pos → Pos
  φ′ = guardφ g g* R.φ

  φ-g : φ′ g ≡ g*
  φ-g with g ≟ᵖ g
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

  φ-c : ∀ {k} → g ≺ k → φ′ k ≡ R.φ k
  φ-c {k} lt with k ≟ᵖ g
  ... | yes refl = ⊥-elim (≺-irrefl {g} lt)
  ... | no _     = refl

  ab-φ : ∀ {k e} → TR P k e → Unpinned e → ¬ R.Late k → g* ≺ R.φ k
  ab-φ {k} x un nl = ≺-≼-≺ {g*} {o*} {R.φ k} (ticks p* 0) (R.after-φ x un nl)

  -- A late placement only of the child's rows, and only they are late.
  Put′ : Pos → Pos → Set
  Put′ k l = o ≼ k × R.Put k l

  Late′ : Pos → Set
  Late′ k = o ≼ k × R.Late k

  nl-c : ∀ {k e} → TR P k e → ¬ Late′ k → ¬ R.Late k
  nl-c x nl lt = nl (R.after x , lt)

  nl-g : ¬ Late′ g
  nl-g (ok , _) = ok (ticks p 0)

  Img′ : Pos → Ev A → Set
  Img′ k e = Σ (Ev (IE A)) λ e′ → TR Q′ (φ′ k) e′ × M e e′

  img→ : ∀ {k e} → TR P k e → Corr.Imaged R.corr k e → Img′ k e
  img→ {k} x (e′ , y , mt) = e′ , subst (λ z → TR Q′ z e′) (sym (φ-c {k} (ab x))) (tr-g← g* Q y) , mt

  img-g : Img′ g skip
  img-g = skip , subst (λ z → TR Q′ z skip) (sym φ-g) (tr-g0 g* Q) , m-ss {A}

  Homed′ : Pos → Set
  Homed′ k = instantOf k ≡ instantOf p
             ⊎ Σ Pos λ k₀ → Σ (Ev A) λ e₀ → TR P′ k₀ e₀ × Unpinned e₀ × ¬ Late′ k₀ × Img′ k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

  homed→ : ∀ {k} → Corr.Homed R.corr k → Homed′ k
  homed→ (inj₁ e) = inj₁ (trans e (inst-⊕ p [ ix 1 ]))
  homed→ (inj₂ (k₀ , e₀ , x , un , nl , im , lt , ie)) = inj₂ (k₀ , e₀ , tr-g← g P x , un , (λ { (_ , l) → nl l }) , img→ x im , lt , ie)

  PutAt′ : Pos → Set
  PutAt′ k = (Σ Pos λ l → Σ (Ev (IE A)) λ e′ → TR Q′ l e′ × Put′ k l) × Homed′ k

  Leads′ : Pos → Set
  Leads′ k = ∀ {k′ e′} → TR P′ k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′

  -- A child's row leading its instant leads it guarded, the guard's
  -- instant aside.
  leads→ : ∀ {k} → Corr.Leads R.corr k → ¬ (instantOf k ≡ instantOf o) → Leads′ k
  leads→ ld ne x′ un′ ie′ with tr-g→ g P x′
  ... | inj₁ (refl , refl) = ⊥-elim (ne (trans (sym ie′) ig))
  ... | inj₂ x₁            = ld x₁ un′ ie′

  row→′ : ∀ {k e} → TR P′ k e → Unpinned e → (Img′ k e × ¬ Late′ k) ⊎ (e ≡ skip × Late′ k × PutAt′ k)
  row→′ x un with tr-g→ g P x
  ... | inj₁ (refl , refl) = inj₁ (img-g , nl-g)
  ... | inj₂ x₀ with Corr.row→ R.corr x₀ un
  ...   | inj₁ (im , nl)                  = inj₁ (img→ x₀ im , λ { (_ , l) → nl l })
  ...   | inj₂ (eq , lt , (l , e′ , y , pl) , h) = inj₂ (eq , (R.after x₀ , lt) , (l , e′ , tr-g← g* Q y , R.after x₀ , pl) , homed→ h)

  late-put′ : ∀ {k e} → Late′ k → TR P′ k e → e ≡ skip × PutAt′ k
  late-put′ (ok , lt) x with tr-g→ g P x
  ... | inj₁ (refl , _) = ⊥-elim (ok (ticks p 0))
  ... | inj₂ x₀ with Corr.late-put R.corr lt x₀
  ...   | eq , (l , e′ , y , pl) , h = eq , (l , e′ , tr-g← g* Q y , R.after x₀ , pl) , homed→ h

  PinAt′ : Pos → Pos → Set
  PinAt′ k r = (Σ Pos λ l → Σ Pos λ p′ → TR Q′ l (pin p′) × Put′ k l
                   × (∀ {k₀ b} → TR P′ k₀ (out b) → φ′ k₀ ≺ p′ → k₀ ≺ r))
               × Homed′ k

  pin→′ : ∀ {k r} → TR P′ k (pin r) → PinAt′ k r
  pin→′ x with tr-g→ g P x
  ... | inj₁ (_ , ())
  ... | inj₂ x₀ with Corr.pin→ R.corr x₀
  ...   | (l , p′ , y , pl , past) , h = (l , p′ , tr-g← g* Q y , (R.after x₀ , pl) , past′) , homed→ h
    where
      past′ : ∀ {k₀ b} → TR P′ k₀ (out b) → φ′ k₀ ≺ p′ → k₀ ≺ _
      past′ {k₀} x′ lt with tr-g→ g P x′
      ... | inj₁ (_ , ())
      ... | inj₂ x₁ = past x₁ (subst (_≺ p′) (φ-c {k₀} (ab x₁)) lt)

  put-before′ : ∀ {k l k′ e′} → TR P′ k skip → Put′ k l → TR P′ k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′ → l ≼ φ′ k′
  put-before′ {k} {l} {k′} x (ok , pl) x′ un′ nl′ lt with tr-g→ g P x | tr-g→ g P x′
  ... | inj₁ (refl , _) | _               = ⊥-elim (ok (ticks p 0))
  ... | inj₂ x₀         | inj₁ (refl , _) = ⊥-elim (≺-absurd {g} {k} (ab x₀) lt)
  ... | inj₂ x₀         | inj₂ x₁         =
    subst (l ≼_) (sym (φ-c {k′} (ab x₁))) (Corr.put-before R.corr x₀ pl x₁ un′ (nl-c x₁ nl′) lt)

  pin-before′ : ∀ {k r l k′ e′} → TR P′ k (pin r) → Put′ k l → TR P′ k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′ → l ≼ φ′ k′
  pin-before′ {k} {l = l} {k′} x (ok , pl) x′ un′ nl′ lt with tr-g→ g P x | tr-g→ g P x′
  ... | inj₁ (_ , ())   | _
  ... | inj₂ x₀         | inj₁ (refl , _) = ⊥-elim (≺-absurd {g} {k} (ab x₀) lt)
  ... | inj₂ x₀         | inj₂ x₁         =
    subst (l ≼_) (sym (φ-c {k′} (ab x₁))) (Corr.pin-before R.corr x₀ pl x₁ un′ (nl-c x₁ nl′) lt)

  shown←′ : ∀ {l e′} → TR Q′ l e′ → Shown (One valuesOf) e′
          → Σ Pos λ k → Σ (Ev A) λ e → l ≡ φ′ k × TR P′ k e × Unpinned e × ¬ Late′ k × M e e′
  shown←′ y sh with tr-g→ g* Q y
  ... | inj₁ (refl , refl) = ⊥-elim sh
  ... | inj₂ y₀ with Corr.shown← R.corr y₀ sh
  ...   | k , e , eq , x , un , nl , mt = k , e , trans eq (sym (φ-c {k} (ab x))) , tr-g← g P x , un , (λ { (_ , l) → nl l }) , mt

  place′ : ∀ {m e′} → TR Q′ m e′ → Live (TR Q′) m
         → (instantOf m ≡ instantOf p* ⊎ Σ Pos λ k → Σ (Ev A) λ e → TR P′ k e × Unpinned e × ¬ Late′ k × Img′ k e
             × (φ′ k ≼ m ⊎ Leads′ k) × instantOf (φ′ k) ≡ instantOf m) ⊎ R.Hd m
  place′ {m} y lv with tr-g→ g* Q y
  ... | inj₁ (refl , refl) = inj₁ (inj₁ (inst-⊕ p* [ ix 0 ]))
  ... | inj₂ y₀ with Corr.place R.corr y₀ (λ yc → lv (tr-g← g* Q yc))
  ...   | inj₂ h = inj₂ h
  ...   | inj₁ (inj₁ e) = inj₁ (inj₁ (trans e (inst-⊕ p* [ ix 1 ])))
  ...   | inj₁ (inj₂ (k , e , x , un , nl , im , inj₁ le , ie)) =
    inj₁ (inj₂ (k , e , tr-g← g P x , un , (λ { (_ , l) → nl l }) , img→ x im , inj₁ (subst (_≼ m) (sym (φ-c {k} (ab x))) le)
         , trans (cong instantOf (φ-c {k} (ab x))) ie))
  ...   | inj₁ (inj₂ (k , e , x , un , nl , im , inj₂ ld , ie)) with instantOf k ≟ⁱ instantOf o
  ...     | yes eq = inj₁ (inj₁ (trans (sym ie) (trans (Equivalence.from (Corr.home R.corr x un nl) eq) (inst-⊕ p* [ ix 1 ]))))
  ...     | no ne  = inj₁ (inj₂ (k , e , tr-g← g P x , un , (λ { (_ , l) → nl l }) , img→ x im , inj₂ (leads→ ld ne) , trans (cong instantOf (φ-c {k} (ab x))) ie))

  -- The guard's instant and a child row's, mapped.
  inst-gc : ∀ {k e} → TR P k e → Unpinned e → ¬ R.Late k → (instantOf g* ≡ instantOf (R.φ k) ⇔ instantOf g ≡ instantOf k)
  inst-gc x un nl =
    mk⇔ (λ h → trans ig (sym (Equivalence.to (Corr.home R.corr x un nl) (trans (sym h) ig*))))
        (λ h → trans ig* (sym (Equivalence.from (Corr.home R.corr x un nl) (trans (sym h) ig))))

  ⇔-sym : ∀ {a b c d : Pos} → (instantOf a ≡ instantOf b ⇔ instantOf c ≡ instantOf d) → (instantOf b ≡ instantOf a ⇔ instantOf d ≡ instantOf c)
  ⇔-sym h = mk⇔ (λ e → sym (Equivalence.to h (sym e))) (λ e → sym (Equivalence.from h (sym e)))

  corr′ : Corr p p* φ′ Put′ Late′ R.Hd (TR P′) (TR Q′)
  corr′ = record
    { row→ = row→′ ; late-put = late-put′ ; pin→ = pin→′ ; put-before = put-before′ ; pin-before = pin-before′
    ; shown← = shown←′ ; place = place′
    ; mono = mono′ ; inst = inst′ ; home = home′ }
    where
      mono′ : ∀ {k k′ e e′} → TR P′ k e → TR P′ k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′ → k ≺ k′ → φ′ k ≺ φ′ k′
      mono′ {k} {k′} x x′ un un′ nl nl′ lt with tr-g→ g P x | tr-g→ g P x′
      ... | inj₁ (refl , _) | inj₁ (refl , _) = ⊥-elim (≺-irrefl {g} lt)
      ... | inj₁ (refl , _) | inj₂ x₁         = subst₂ _≺_ (sym φ-g) (sym (φ-c {k′} (ab x₁))) (ab-φ x₁ un′ (nl-c x₁ nl′))
      ... | inj₂ x₀         | inj₁ (refl , _) = ⊥-elim (≺-absurd {g} {k} (ab x₀) lt)
      ... | inj₂ x₀         | inj₂ x₁         =
        subst₂ _≺_ (sym (φ-c {k} (ab x₀))) (sym (φ-c {k′} (ab x₁))) (Corr.mono R.corr x₀ x₁ un un′ (nl-c x₀ nl) (nl-c x₁ nl′) lt)

      inst′ : ∀ {k k′ e e′} → TR P′ k e → TR P′ k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′
            → (instantOf (φ′ k) ≡ instantOf (φ′ k′) ⇔ instantOf k ≡ instantOf k′)
      inst′ {k} {k′} x x′ un un′ nl nl′ with tr-g→ g P x | tr-g→ g P x′
      ... | inj₁ (refl , _) | inj₁ (refl , _) = mk⇔ (λ _ → refl) (λ _ → refl)
      ... | inj₁ (refl , _) | inj₂ x₁         =
        subst₂ (λ a b → instantOf a ≡ instantOf b ⇔ instantOf g ≡ instantOf k′) (sym φ-g) (sym (φ-c {k′} (ab x₁))) (inst-gc x₁ un′ (nl-c x₁ nl′))
      ... | inj₂ x₀         | inj₁ (refl , _) =
        subst₂ (λ a b → instantOf a ≡ instantOf b ⇔ instantOf k ≡ instantOf g) (sym (φ-c {k} (ab x₀))) (sym φ-g)
               (⇔-sym {g*} {R.φ k} {g} {k} (inst-gc x₀ un (nl-c x₀ nl)))
      ... | inj₂ x₀         | inj₂ x₁         =
        subst₂ (λ a b → instantOf a ≡ instantOf b ⇔ instantOf k ≡ instantOf k′) (sym (φ-c {k} (ab x₀))) (sym (φ-c {k′} (ab x₁)))
               (Corr.inst R.corr x₀ x₁ un un′ (nl-c x₀ nl) (nl-c x₁ nl′))

      home′ : ∀ {k e} → TR P′ k e → Unpinned e → ¬ Late′ k → (instantOf (φ′ k) ≡ instantOf p* ⇔ instantOf k ≡ instantOf p)
      home′ {k} x un nl with tr-g→ g P x
      ... | inj₁ (refl , _) = mk⇔ (λ _ → inst-⊕ p [ ix 0 ]) (λ _ → subst (λ z → instantOf z ≡ instantOf p*) (sym φ-g) (inst-⊕ p* [ ix 0 ]))
      ... | inj₂ x₀ =
        let φk = φ-c {k} (ab x₀) ; H = Corr.home R.corr x₀ un (nl-c x₀ nl) in
        mk⇔ (λ h → trans (Equivalence.to H (trans (sym (cong instantOf φk)) (trans h (sym (inst-⊕ p* [ ix 1 ]))))) (inst-⊕ p [ ix 1 ]))
            (λ h → trans (cong instantOf φk) (trans (Equivalence.from H (trans h (sym (inst-⊕ p [ ix 1 ])))) (inst-⊕ p* [ ix 1 ])))

  rel′ : Side P′ p → Side Q′ p* → Rel P′ Q′ H H* p p*
  rel′ S S* = record
    { φ = φ′ ; Put = Put′ ; Late = Late′ ; Hd = R.Hd ; corr = corr′
    ; side = S ; side* = S*
    ; after-φ = after-φ′
    ; over = R.over }
    where
      p*≼o* : p* ≼ o*
      p*≼o* = ≺→≼ {p*} {o*} (≺-ext p* [])

      after-φ′ : ∀ {k e} → TR P′ k e → Unpinned e → ¬ Late′ k → p* ≼ φ′ k
      after-φ′ {k} x un nl with tr-g→ g P x
      ... | inj₁ (refl , _) = subst (p* ≼_) (sym φ-g) (≺→≼ {p*} {g*} (≺-ext p* []))
      ... | inj₂ x₀ = subst (p* ≼_) (sym (φ-c {k} (ab x₀))) (≼-trans {p*} {o*} {R.φ k} p*≼o* (R.after-φ x₀ un (nl-c x₀ nl)))

-- A defer's cuts: its marker, then its child's rows.
Deferred : ∀ {X : Set} → Pos → Table X → Table X
Deferred p P = Guarded (p ⊕ [ ix 0 ]) P

defer-tab : ∀ {A} p p* {P Q H H*} (R : Rel {A} P Q H H* (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ]))
          → Side (Deferred p P) p → Side (Deferred p* Q) p* → Rel (Deferred p P) (Deferred p* Q) H H* p p*
defer-tab p p* R = DeferTab.rel′ p p* R
