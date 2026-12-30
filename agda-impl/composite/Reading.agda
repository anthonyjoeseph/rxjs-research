{-# OPTIONS --safe --guardedness #-}

-- ONE RUN READ OFF ANOTHER.  Two sets whose visible rows are matched in
-- order show runs matched row by row; rows of the one the other has no
-- match for are passed over.  So a law between two programs is proven of
-- their rows, all at once, and never by stepping either.
module composite.Reading where

open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_)
import Data.List as L
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import denotation.Position using (Pos; Instant; frame; cascade; _∙_; tick; root)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Den; Seen; _≺_; _≼_; enter; ⟦_⟧)
open import denotation.Read using (Run; []; _∷_; Visible; After)
open import denotation.Laws using (inv-⟦⟧)
open import denotation.Laws.Modulus using (≼-split; entered-few)
open import denotation.Laws.Worlds using (InvAt; Ok)
open import simultaneous.Layers using (after-≺; pinby-vis)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Relations using (Met; values; Ends; events)
open import simultaneous.SObs using (SObs; plain)
open import composite.Runs using (heard; _⊑_)
open import composite.Transfer using (forth; back; EvR; out; end; flip; _⁻)
open import composite.Shifted using (Moved; under; elsewhere)

------------------------------------------------------------------------
-- What a reader reaches

-- One event at a position, and no visible row past an end or a hang.
record Readable {A} (X : EmissionSet A) : Set where
  field
    one  : ∀ {q e e′} → X q e → X q e′ → e ≡ e′
    seen : ∀ {q e} → X q e → Visible e → Seen X q e

open Readable public

readable : ∀ {A H p} (d : Den A) → InvAt H p (enter d p) → Readable (enter d p)
readable {p = p} d I = record { one = InvAt.func I ; seen = go }
  where
    vis-end : ∀ {q e c} → enter d p q e → Visible e → enter d p c end → q ≼ c
    vis-end x vi y cq = pinby-vis vi (InvAt.quiet I y x cq)

    go : ∀ {q e} → enter d p q e → Visible e → Seen (enter d p) q e
    go {e = out _} x _ = (x , vis-end x tt) , entered-few d p tt x
    go {e = end}   x _ = (x , vis-end x tt) , entered-few d p tt x
    go {e = skip}  _ ()
    go {e = pin _} _ ()

-- A closed program, wherever it is subscribed.
closed-at : ∀ {A} (s : SObs [] A) {p} → Ok (λ _ → ⊥) p → Readable (enter (⟦ plain s ⟧ []) p)
closed-at s {p} o = readable (⟦ plain s ⟧ []) (inv-⟦⟧ (plain s) [] (λ ()) p o)

at-root : Ok (λ _ → ⊥) root
at-root = tt , λ ()

closed : ∀ {A} (s : SObs [] A) → Readable (events s)
closed s = closed-at s at-root

------------------------------------------------------------------------
-- Matched rows

-- `g` says what the other shows for an event, `M` where.
record Match {A B} (g : Ev A → Maybe (Ev B)) (M : Pos → Pos → Set) (X : EmissionSet A) (Y : EmissionSet B) : Set where
  field
    fwd : ∀ {q e e′} → X q e → Visible e → g e ≡ just e′ → Σ Pos λ q′ → M q q′ × Y q′ e′ × Visible e′
    -- Short of a row matched, the other shows nothing unmatched.
    bwd : ∀ {q q′ e e′ k′ f′} → X q e → Visible e → g e ≡ just e′ → M q q′ → Y k′ f′ → Visible f′ → k′ ≺ q′
        → Σ Pos λ k → Σ (Ev A) λ f → M k k′ × X k f × Visible f × g f ≡ just f′
    ord : ∀ {k k′ l l′} → M k k′ → M l l′ → (k ≺ l → k′ ≺ l′) × (k′ ≺ l′ → k ≺ l)

-- The runs, row by row.
data Read {A B} (g : Ev A → Maybe (Ev B)) (M : Pos → Pos → Set) : List (Pos × Ev A) → List (Pos × Ev B) → Set where
  []   : Read g M [] []
  keep : ∀ {q q′ e e′ rs rs′} → M q q′ → g e ≡ just e′ → Read g M rs rs′ → Read g M ((q , e) ∷ rs) ((q′ , e′) ∷ rs′)
  drop : ∀ {q e rs rs′} → g e ≡ nothing → Read g M rs rs′ → Read g M ((q , e) ∷ rs) rs′

module _ {A B} {g : Ev A → Maybe (Ev B)} {M : Pos → Pos → Set} {X : EmissionSet A} {Y : EmissionSet B}
         (rx : Readable X) (ry : Readable Y) (m : Match g M X Y) where
  open Match m

  private
    -- The cursors pass matched rows together.
    With : Maybe Pos → Maybe Pos → Set
    With c c′ = ∀ {k k′ e e′} → M k k′ → X k e → Visible e → Y k′ e′ → Visible e′ → g e ≡ just e′ → (After c k → After c′ k′) × (After c′ k′ → After c k)

    go : ∀ {c c′ rs} → With c c′ → Run X c rs → Σ _ λ rs′ → Run Y c′ rs′ × Read g M rs rs′
    go w [] = [] , [] , []
    go {c} {c′} w (_∷_ {q = q} {e = e} (((x , _) , _) , vi , aft , lst) run) with g e in ge
    ... | nothing = let (rs′ , run′ , r) = go w′ run in rs′ , run′ , drop ge r
      where
        w′ : With (just q) c′
        w′ {k} mk xk vk yk vk′ gk = (λ lt → proj₁ (w mk xk vk yk vk′ gk) (after-≺ c aft lt)) , λ a → past xk gk (≼-split {q} {k} (lst xk vk (proj₂ (w mk xk vk yk vk′ gk) a)))
          where
            past : ∀ {k e₁ e₁′} → X k e₁ → g e₁ ≡ just e₁′ → q ≺ k ⊎ q ≡ k → q ≺ k
            past xk gk (inj₁ lt)   = lt
            past xk gk (inj₂ refl) with one rx x xk
            ... | refl with trans (sym ge) gk
            ...   | ()
    ... | just e′ with fwd x vi ge
    ...   | q′ , mq , y , vi′ with go w′ run
      where
        w′ : With (just q) (just q′)
        w′ mk _ _ _ _ _ = ord mq mk
    ...     | rs′ , run′ , r = (q′ , e′) ∷ rs′ , (seen ry y vi′ , vi′ , proj₁ (w mq x vi y vi′ ge) aft , least) ∷ run′ , keep mq ge r
      where
        least : ∀ {k e} → Y k e → Visible e → After c′ k → q′ ≼ k
        least yk vk ak lt = let (k₀ , e₀ , mk , xk , vk₀ , gk) = bwd x vi ge mq yk vk lt in
          lst xk vk₀ (proj₂ (w mk xk vk₀ yk vk gk) ak) (proj₂ (ord mk mq) lt)

  read-off : ∀ {rs} → Met X rs → Σ _ λ rs′ → Met Y rs′ × Read g M rs rs′
  read-off = go λ _ _ _ _ _ _ → (λ _ → tt) , (λ _ → tt)

------------------------------------------------------------------------
-- Matched row for row

-- What a subscriber is told, each thing in its instant.
within : ∀ {A : Set} → List (Pos × Ev A) → List (Instant × Ev A)
within = L.map (λ r → instantOf (proj₁ r) , proj₂ r)

tick-is : ∀ p → tick p ≡ tick (instantOf p ∙ [])
tick-is (frame ∙ _)         = refl
tick-is (cascade _ _ _ ∙ _) = refl

module _ {A} {M : Pos → Pos → Set} (on-time : ∀ {k k′} → M k k′ → tick k ≡ tick k′) where

  same-heard : ∀ {rs rs′ : List (Pos × Ev A)} → Read just M rs rs′ → heard rs ≡ heard rs′
  same-heard []              = refl
  same-heard (keep m refl r) = cong₂ _∷_ (cong (_, _) (on-time m)) (same-heard r)

same-values : ∀ {A} {M : Pos → Pos → Set} {rs rs′ : List (Pos × Ev A)} → Read just M rs rs′ → values rs ≡ values rs′
same-values []                        = refl
same-values (keep {e = out _} _ refl r) = cong (_ ∷_) (same-values r)
same-values (keep {e = skip} _ refl r)  = same-values r
same-values (keep {e = pin _} _ refl r) = same-values r
same-values (keep {e = end} _ refl r)   = same-values r

same-ends : ∀ {A} {M : Pos → Pos → Set} {rs rs′ : List (Pos × Ev A)} → Read just M rs rs′ → Ends rs → Ends rs′
same-ends (keep _ refl _) (here e)  = here e
same-ends (keep _ refl r) (there h) = there (same-ends r h)

-- Matched all through, a match either way.
module Total {A} {M : Pos → Pos → Set} {X Y : EmissionSet A}
             (fwd : ∀ {q e} → X q e → Visible e → Σ Pos λ q′ → M q q′ × Y q′ e)
             (bwd : ∀ {q′ e} → Y q′ e → Visible e → Σ Pos λ q → M q q′ × X q e)
             (ord : ∀ {k k′ l l′} → M k k′ → M l l′ → (k ≺ l → k′ ≺ l′) × (k′ ≺ l′ → k ≺ l)) where

  there-on : Match just M X Y
  there-on = record
    { fwd = λ { x vi refl → let (q′ , m , y) = fwd x vi in q′ , m , y , vi }
    ; bwd = λ _ _ _ _ y vi _ → let (q , m , x) = bwd y vi in q , _ , m , x , vi , refl
    ; ord = ord }

  back-on : Match just (λ k k′ → M k′ k) Y X
  back-on = record
    { fwd = λ { y vi refl → let (q , m , x) = bwd y vi in q , m , x , vi }
    ; bwd = λ _ _ _ _ x vi _ → let (q′ , m , y) = fwd x vi in q′ , _ , m , y , vi , refl
    ; ord = λ a b → proj₂ (ord a b) , proj₁ (ord a b) }

-- A PROGRAM MATCHED INTO ANOTHER, row for row and on time, runs as it does.
carries : ∀ {A} (s t : SObs [] A) {M : Pos → Pos → Set} → (∀ {k k′} → M k k′ → tick k ≡ tick k′)
        → Match just M (events s) (events t) → s ⊑ t
carries s t on-time m run = let (rs′ , run′ , r) = read-off (closed s) (closed t) m run in rs′ , run′ , same-heard on-time r

------------------------------------------------------------------------
-- A program subscribed elsewhere

module Elsewhere {A} (s : SObs [] A) {p p′} (o : Ok (λ _ → ⊥) p) (o′ : Ok (λ _ → ⊥) p′) where
  private r = elsewhere s o o′

  to-there : ∀ {q e} → enter (⟦ plain s ⟧ []) p q e → Visible e → Σ Pos λ q′ → Moved p p′ q q′ × enter (⟦ plain s ⟧ []) p′ q′ e
  to-there x vi = go (forth r x) vi
    where
      go : ∀ {q e} → (Σ Pos λ q′ → Σ _ λ e′ → Moved p p′ q q′ × EvR (under p p′) _≡_ e e′ × enter (⟦ plain s ⟧ []) p′ q′ e′) → Visible e
         → Σ Pos λ q′ → Moved p p′ q q′ × enter (⟦ plain s ⟧ []) p′ q′ e
      go (q′ , _ , mq , out refl , y) _ = q′ , mq , y
      go (q′ , _ , mq , end , y)      _ = q′ , mq , y

  from-there : ∀ {q′ e} → enter (⟦ plain s ⟧ []) p′ q′ e → Visible e → Σ Pos λ q → Moved p p′ q q′ × enter (⟦ plain s ⟧ []) p q e
  from-there y vi = go (back r y) vi
    where
      go : ∀ {q′ e} → Σ Pos (λ q → Σ _ λ e′ → Moved p p′ q q′ × EvR (flip (under p p′)) (_≡_ ⁻) e e′ × enter (⟦ plain s ⟧ []) p q e′) → Visible e
         → Σ Pos λ q → Moved p p′ q q′ × enter (⟦ plain s ⟧ []) p q e
      go (q , _ , mq , out refl , x) _ = q , mq , x
      go (q , _ , mq , end , x)      _ = q , mq , x
