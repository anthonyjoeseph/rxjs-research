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
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _≤_)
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
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows; short; bind; _⊣_)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Attribution using (One; Shown; Live)
open import simultaneous.TableCorr using (Side; Corr; Rel; module Rel; OkAt)
open import simultaneous.TableKit using (TR; M; Got; m-ss)
open import simultaneous.TakeCut using (inst-⊕)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

------------------------------------------------------------------------
-- A table with a skip at `q` before its rows

Guarded : ∀ {X : Set} → Pos → Maybe (Tb.Listed X) → Maybe (Tb.Listed X)
Guarded q m = bind m λ b → just (((q , skip) ∷ rows b) ⊣ short b)

tr-g→ : ∀ {X : Set} q (m : Maybe (Tb.Listed X)) {k e} → TR (Guarded q m) k e → (k ≡ q × e ≡ skip) ⊎ TR m k e
tr-g→ q nothing (_ , () , _)
tr-g→ q (just L) (_ , refl , here refl) = inj₁ (refl , refl)
tr-g→ q (just L) (_ , refl , there r)   = inj₂ (L , refl , r)

tr-g← : ∀ {X : Set} q (m : Maybe (Tb.Listed X)) {k e} → TR m k e → TR (Guarded q m) k e
tr-g← q _ (L , refl , r) = _ , refl , there r

tr-g0 : ∀ {X : Set} q (m : Maybe (Tb.Listed X)) → Got m → TR (Guarded q m) q skip
tr-g0 q _ (L , refl) = _ , refl , here refl

-- Every row of `m` past `q`.
Past : ∀ {X : Set} → Pos → Maybe (Tb.Listed X) → Set
Past {X} q m = ∀ {y} {e : Ev X} → TR m y e → q ≺ y

module _ {X : Set} (q : Pos) where
  -- A guarded row past the guard is the child's.
  strip : ∀ (n : Maybe (Tb.Listed X)) {y e} → q ≺ y → TR (Guarded q n) y e → TR n y e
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

module DeferTab {A : Set} (p p* : Pos) {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Set}
  {Sp} (R : Rel Sp P Q H H* (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])) where

  module R = Rel R

  g g* o o* : Pos
  g  = p ⊕ [ ix 0 ]
  g* = p* ⊕ [ ix 0 ]
  o  = p ⊕ [ ix 1 ]
  o* = p* ⊕ [ ix 1 ]

  P′ : ℕ → Maybe (Tb.Listed A)
  P′ N = Guarded g (P N)

  Q′ : ℕ → Maybe (Tb.Listed (IE A))
  Q′ N = Guarded g* (Q N)

  -- The guard's first tick before the child's second.
  ab : ∀ N → Past g (P N)
  ab N {y} x = ≺-≼-≺ {g} {o} {y} (ticks p 0) (R.after x)

  -- Nothing of the child's lies under the guard.
  under : ∀ l ys → (g ⊕ (l ∷ ys)) ≺ o
  under l ys = subst (_≺ o) (sym (⊕-assoc p [ ix 0 ] (l ∷ ys))) (Equivalence.from T-≡ (<ᵖ-part p (l ∷ ys) [] refl))

  under* : ∀ l ys → (g* ⊕ (l ∷ ys)) ≺ o*
  under* l ys = subst (_≺ o*) (sym (⊕-assoc p* [ ix 0 ] (l ∷ ys))) (Equivalence.from T-≡ (<ᵖ-part p* (l ∷ ys) [] refl))

  und : ∀ N {l ys e} → TR (P N) (g ⊕ (l ∷ ys)) e → ⊥
  und N {l} {ys} x = R.after x (under l ys)

  ig : instantOf g ≡ instantOf o
  ig = trans (inst-⊕ p [ ix 0 ]) (sym (inst-⊕ p [ ix 1 ]))

  ig* : instantOf g* ≡ instantOf o*
  ig* = trans (inst-⊕ p* [ ix 0 ]) (sym (inst-⊕ p* [ ix 1 ]))

  -- The map: the guard on the guard, the child's rows on their images.
  φ′ : ℕ → Pos → Pos
  φ′ N = guardφ g g* (R.φ N)

  φ-g : ∀ {N} → φ′ N g ≡ g*
  φ-g with g ≟ᵖ g
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

  φ-c : ∀ {N k} → g ≺ k → φ′ N k ≡ R.φ N k
  φ-c {N} {k} lt with k ≟ᵖ g
  ... | yes refl = ⊥-elim (≺-irrefl {g} lt)
  ... | no _     = refl

  ab-φ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → Unpinned e → ¬ R.Late N k → g* ≺ R.φ N k
  ab-φ {N} {k} x un nl = ≺-≼-≺ {g*} {o*} {R.φ N k} (ticks p* 0) (R.after-φ x un nl)

  -- A late placement only of the child's rows, and only they are late.
  Put′ : ℕ → Pos → Pos → Set
  Put′ N k l = o ≼ k × R.Put N k l

  Late′ : ℕ → Pos → Set
  Late′ N k = o ≼ k × R.Late N k

  nl-c : ∀ {N k e} → TR (P N) k e → ¬ Late′ N k → ¬ R.Late N k
  nl-c x nl lt = nl (R.after x , lt)

  nl-g : ∀ {N} → ¬ Late′ N g
  nl-g (ok , _) = ok (ticks p 0)

  Img′ : ℕ → Pos → Ev A → Set
  Img′ N k e = Σ (Ev (IE A)) λ e′ → TR (Q′ N) (φ′ N k) e′ × M e e′

  img→ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → Corr.Imaged (R.corr N) k e → Img′ N k e
  img→ {N} {k} x (e′ , y , mt) = e′ , subst (λ z → TR (Q′ N) z e′) (sym (φ-c {N} {k} (ab N x))) (tr-g← g* (Q N) y) , mt

  img-g : ∀ N → Img′ N g skip
  img-g N = skip , subst (λ z → TR (Q′ N) z skip) (sym (φ-g {N})) (tr-g0 g* (Q N) (R.got* N)) , m-ss {A}

  Homed′ : ℕ → Pos → Set
  Homed′ N k = instantOf k ≡ instantOf p
             ⊎ Σ Pos λ k₀ → Σ (Ev A) λ e₀ → TR (P′ N) k₀ e₀ × Unpinned e₀ × ¬ Late′ N k₀ × Img′ N k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

  homed→ : ∀ {N k} ⦃ _ : OkAt Sp N ⦄ → Corr.Homed (R.corr N) k → Homed′ N k
  homed→ (inj₁ e) = inj₁ (trans e (inst-⊕ p [ ix 1 ]))
  homed→ {N} (inj₂ (k₀ , e₀ , x , un , nl , im , lt , ie)) = inj₂ (k₀ , e₀ , tr-g← g (P N) x , un , (λ { (_ , l) → nl l }) , img→ x im , lt , ie)

  PutAt′ : ℕ → Pos → Set
  PutAt′ N k = (Σ Pos λ l → Σ (Ev (IE A)) λ e′ → TR (Q′ N) l e′ × Put′ N k l) × Homed′ N k

  Leads′ : ℕ → Pos → Set
  Leads′ N k = ∀ {k′ e′} → TR (P′ N) k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′

  -- A child's row leading its instant leads it guarded, the guard's
  -- instant aside.
  leads→ : ∀ {N k} ⦃ _ : OkAt Sp N ⦄ → Corr.Leads (R.corr N) k → ¬ (instantOf k ≡ instantOf o) → Leads′ N k
  leads→ {N} ld ne x′ un′ ie′ with tr-g→ g (P N) x′
  ... | inj₁ (refl , refl) = ⊥-elim (ne (trans (sym ie′) ig))
  ... | inj₂ x₁            = ld x₁ un′ ie′

  row→′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P′ N) k e → Unpinned e → (Img′ N k e × ¬ Late′ N k) ⊎ (e ≡ skip × Late′ N k × PutAt′ N k)
  row→′ N x un with tr-g→ g (P N) x
  ... | inj₁ (refl , refl) = inj₁ (img-g N , nl-g {N})
  ... | inj₂ x₀ with Corr.row→ (R.corr N) x₀ un
  ...   | inj₁ (im , nl)                  = inj₁ (img→ x₀ im , λ { (_ , l) → nl l })
  ...   | inj₂ (eq , lt , (l , e′ , y , pl) , h) = inj₂ (eq , (R.after x₀ , lt) , (l , e′ , tr-g← g* (Q N) y , R.after x₀ , pl) , homed→ h)

  late-put′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → Late′ N k → TR (P′ N) k e → e ≡ skip × PutAt′ N k
  late-put′ N (ok , lt) x with tr-g→ g (P N) x
  ... | inj₁ (refl , _) = ⊥-elim (ok (ticks p 0))
  ... | inj₂ x₀ with Corr.late-put (R.corr N) lt x₀
  ...   | eq , (l , e′ , y , pl) , h = eq , (l , e′ , tr-g← g* (Q N) y , R.after x₀ , pl) , homed→ h

  PinAt′ : ℕ → Pos → Pos → Set
  PinAt′ N k r = (Σ Pos λ l → Σ Pos λ p′ → TR (Q′ N) l (pin p′) × Put′ N k l
                   × (∀ {k₀ b} → TR (P′ N) k₀ (out b) → φ′ N k₀ ≺ p′ → k₀ ≺ r))
               × Homed′ N k

  pin→′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r} → TR (P′ N) k (pin r) → PinAt′ N k r
  pin→′ N x with tr-g→ g (P N) x
  ... | inj₁ (_ , ())
  ... | inj₂ x₀ with Corr.pin→ (R.corr N) x₀
  ...   | (l , p′ , y , pl , past) , h = (l , p′ , tr-g← g* (Q N) y , (R.after x₀ , pl) , past′) , homed→ h
    where
      past′ : ∀ {k₀ b} → TR (P′ N) k₀ (out b) → φ′ N k₀ ≺ p′ → k₀ ≺ _
      past′ {k₀} x′ lt with tr-g→ g (P N) x′
      ... | inj₁ (_ , ())
      ... | inj₂ x₁ = past x₁ (subst (_≺ p′) (φ-c {N} {k₀} (ab N x₁)) lt)

  put-before′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′ e′} → TR (P′ N) k skip → Put′ N k l → TR (P′ N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′ → l ≼ φ′ N k′
  put-before′ N {k} {l} {k′} x (ok , pl) x′ un′ nl′ lt with tr-g→ g (P N) x | tr-g→ g (P N) x′
  ... | inj₁ (refl , _) | _               = ⊥-elim (ok (ticks p 0))
  ... | inj₂ x₀         | inj₁ (refl , _) = ⊥-elim (≺-absurd {g} {k} (ab N x₀) lt)
  ... | inj₂ x₀         | inj₂ x₁         =
    subst (l ≼_) (sym (φ-c {N} {k′} (ab N x₁))) (Corr.put-before (R.corr N) x₀ pl x₁ un′ (nl-c x₁ nl′) lt)

  pin-before′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r l k′ e′} → TR (P′ N) k (pin r) → Put′ N k l → TR (P′ N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′ → l ≼ φ′ N k′
  pin-before′ N {k} {l = l} {k′} x (ok , pl) x′ un′ nl′ lt with tr-g→ g (P N) x | tr-g→ g (P N) x′
  ... | inj₁ (_ , ())   | _
  ... | inj₂ x₀         | inj₁ (refl , _) = ⊥-elim (≺-absurd {g} {k} (ab N x₀) lt)
  ... | inj₂ x₀         | inj₂ x₁         =
    subst (l ≼_) (sym (φ-c {N} {k′} (ab N x₁))) (Corr.pin-before (R.corr N) x₀ pl x₁ un′ (nl-c x₁ nl′) lt)

  shown←′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {l e′} → TR (Q′ N) l e′ → Shown (One valuesOf) e′
          → Σ Pos λ k → Σ (Ev A) λ e → l ≡ φ′ N k × TR (P′ N) k e × Unpinned e × ¬ Late′ N k × M e e′
  shown←′ N y sh with tr-g→ g* (Q N) y
  ... | inj₁ (refl , refl) = ⊥-elim sh
  ... | inj₂ y₀ with Corr.shown← (R.corr N) y₀ sh
  ...   | k , e , eq , x , un , nl , mt = k , e , trans eq (sym (φ-c {N} {k} (ab N x))) , tr-g← g (P N) x , un , (λ { (_ , l) → nl l }) , mt

  place′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {m e′} → TR (Q′ N) m e′ → Live (TR (Q′ N)) m
         → (instantOf m ≡ instantOf p* ⊎ Σ Pos λ k → Σ (Ev A) λ e → TR (P′ N) k e × Unpinned e × ¬ Late′ N k × Img′ N k e
             × (φ′ N k ≼ m ⊎ Leads′ N k) × instantOf (φ′ N k) ≡ instantOf m) ⊎ R.Hd N m
  place′ N {m} y lv with tr-g→ g* (Q N) y
  ... | inj₁ (refl , refl) = inj₁ (inj₁ (inst-⊕ p* [ ix 0 ]))
  ... | inj₂ y₀ with Corr.place (R.corr N) y₀ (λ yc → lv (tr-g← g* (Q N) yc))
  ...   | inj₂ h = inj₂ h
  ...   | inj₁ (inj₁ e) = inj₁ (inj₁ (trans e (inst-⊕ p* [ ix 1 ])))
  ...   | inj₁ (inj₂ (k , e , x , un , nl , im , inj₁ le , ie)) =
    inj₁ (inj₂ (k , e , tr-g← g (P N) x , un , (λ { (_ , l) → nl l }) , img→ x im , inj₁ (subst (_≼ m) (sym (φ-c {N} {k} (ab N x))) le)
         , trans (cong instantOf (φ-c {N} {k} (ab N x))) ie))
  ...   | inj₁ (inj₂ (k , e , x , un , nl , im , inj₂ ld , ie)) with instantOf k ≟ⁱ instantOf o
  ...     | yes eq = inj₁ (inj₁ (trans (sym ie) (trans (Equivalence.from (Corr.home (R.corr N) x un nl) eq) (inst-⊕ p* [ ix 1 ]))))
  ...     | no ne  = inj₁ (inj₂ (k , e , tr-g← g (P N) x , un , (λ { (_ , l) → nl l }) , img→ x im , inj₂ (leads→ ld ne) , trans (cong instantOf (φ-c {N} {k} (ab N x))) ie))

  -- The guard's instant and a child row's, mapped.
  inst-gc : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → Unpinned e → ¬ R.Late N k → (instantOf g* ≡ instantOf (R.φ N k) ⇔ instantOf g ≡ instantOf k)
  inst-gc {N} x un nl =
    mk⇔ (λ h → trans ig (sym (Equivalence.to (Corr.home (R.corr N) x un nl) (trans (sym h) ig*))))
        (λ h → trans ig* (sym (Equivalence.from (Corr.home (R.corr N) x un nl) (trans (sym h) ig))))

  ⇔-sym : ∀ {a b c d : Pos} → (instantOf a ≡ instantOf b ⇔ instantOf c ≡ instantOf d) → (instantOf b ≡ instantOf a ⇔ instantOf d ≡ instantOf c)
  ⇔-sym h = mk⇔ (λ e → sym (Equivalence.to h (sym e))) (λ e → sym (Equivalence.from h (sym e)))

  corr′ : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p p* (φ′ N) (Put′ N) (Late′ N) (R.Hd N) (TR (P′ N)) (TR (Q′ N))
  corr′ N = record
    { row→ = row→′ N ; late-put = late-put′ N ; pin→ = pin→′ N ; put-before = put-before′ N ; pin-before = pin-before′ N
    ; shown← = shown←′ N ; place = place′ N
    ; mono = mono′ ; inst = inst′ ; home = home′ }
    where
      mono′ : ∀ {k k′ e e′} → TR (P′ N) k e → TR (P′ N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′ → φ′ N k ≺ φ′ N k′
      mono′ {k} {k′} x x′ un un′ nl nl′ lt with tr-g→ g (P N) x | tr-g→ g (P N) x′
      ... | inj₁ (refl , _) | inj₁ (refl , _) = ⊥-elim (≺-irrefl {g} lt)
      ... | inj₁ (refl , _) | inj₂ x₁         = subst₂ _≺_ (sym (φ-g {N})) (sym (φ-c {N} {k′} (ab N x₁))) (ab-φ x₁ un′ (nl-c x₁ nl′))
      ... | inj₂ x₀         | inj₁ (refl , _) = ⊥-elim (≺-absurd {g} {k} (ab N x₀) lt)
      ... | inj₂ x₀         | inj₂ x₁         =
        subst₂ _≺_ (sym (φ-c {N} {k} (ab N x₀))) (sym (φ-c {N} {k′} (ab N x₁))) (Corr.mono (R.corr N) x₀ x₁ un un′ (nl-c x₀ nl) (nl-c x₁ nl′) lt)

      inst′ : ∀ {k k′ e e′} → TR (P′ N) k e → TR (P′ N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
            → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
      inst′ {k} {k′} x x′ un un′ nl nl′ with tr-g→ g (P N) x | tr-g→ g (P N) x′
      ... | inj₁ (refl , _) | inj₁ (refl , _) = mk⇔ (λ _ → refl) (λ _ → refl)
      ... | inj₁ (refl , _) | inj₂ x₁         =
        subst₂ (λ a b → instantOf a ≡ instantOf b ⇔ instantOf g ≡ instantOf k′) (sym (φ-g {N})) (sym (φ-c {N} {k′} (ab N x₁))) (inst-gc x₁ un′ (nl-c x₁ nl′))
      ... | inj₂ x₀         | inj₁ (refl , _) =
        subst₂ (λ a b → instantOf a ≡ instantOf b ⇔ instantOf k ≡ instantOf g) (sym (φ-c {N} {k} (ab N x₀))) (sym (φ-g {N}))
               (⇔-sym {g*} {R.φ N k} {g} {k} (inst-gc x₀ un (nl-c x₀ nl)))
      ... | inj₂ x₀         | inj₂ x₁         =
        subst₂ (λ a b → instantOf a ≡ instantOf b ⇔ instantOf k ≡ instantOf k′) (sym (φ-c {N} {k} (ab N x₀))) (sym (φ-c {N} {k′} (ab N x₁)))
               (Corr.inst (R.corr N) x₀ x₁ un un′ (nl-c x₀ nl) (nl-c x₁ nl′))

      home′ : ∀ {k e} → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → (instantOf (φ′ N k) ≡ instantOf p* ⇔ instantOf k ≡ instantOf p)
      home′ {k} x un nl with tr-g→ g (P N) x
      ... | inj₁ (refl , _) = mk⇔ (λ _ → inst-⊕ p [ ix 0 ]) (λ _ → subst (λ z → instantOf z ≡ instantOf p*) (sym (φ-g {N})) (inst-⊕ p* [ ix 0 ]))
      ... | inj₂ x₀ =
        let φk = φ-c {N} {k} (ab N x₀) ; H = Corr.home (R.corr N) x₀ un (nl-c x₀ nl) in
        mk⇔ (λ h → trans (Equivalence.to H (trans (sym (cong instantOf φk)) (trans h (sym (inst-⊕ p* [ ix 1 ]))))) (inst-⊕ p [ ix 1 ]))
            (λ h → trans (cong instantOf φk) (trans (Equivalence.from H (trans h (sym (inst-⊕ p [ ix 1 ])))) (inst-⊕ p* [ ix 1 ])))

  rel′ : Side P′ p → Side Q′ p* → Rel Sp P′ Q′ H H* p p*
  rel′ S S* = record
    { φ = φ′ ; Put = Put′ ; Late = Late′ ; Hd = R.Hd ; corr = λ N → corr′ N
    ; side = S ; side* = S*
    ; after-φ = after-φ′
    ; over = λ N → R.over N }
    where
      p*≼o* : p* ≼ o*
      p*≼o* = ≺→≼ {p*} {o*} (≺-ext p* [])

      after-φ′ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → p* ≼ φ′ N k
      after-φ′ {N} {k} x un nl with tr-g→ g (P N) x
      ... | inj₁ (refl , _) = subst (p* ≼_) (sym (φ-g {N})) (≺→≼ {p*} {g*} (≺-ext p* []))
      ... | inj₂ x₀ = subst (p* ≼_) (sym (φ-c {N} {k} (ab N x₀))) (≼-trans {p*} {o*} {R.φ N k} p*≼o* (R.after-φ x₀ un (nl-c x₀ nl)))

-- A defer's cuts: its marker, then its child's rows.
Deferred : ∀ {X : Set} → Pos → (ℕ → Maybe (Tb.Listed X)) → ℕ → Maybe (Tb.Listed X)
Deferred p P N = bind (P N) λ b → just (((p ⊕ [ ix 0 ] , skip) ∷ rows b) ⊣ short b)

defer-tab : ∀ {A} p p* {P Q H H* Sp} (R : Rel {A} Sp P Q H H* (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])) 
          → Side (Deferred p P) p → Side (Deferred p* Q) p* → Rel Sp (Deferred p P) (Deferred p* Q) H H* p p*
defer-tab p p* R = DeferTab.rel′ p p* R
