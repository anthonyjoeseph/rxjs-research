{-# OPTIONS --safe --guardedness #-}

-- `takeWhile`'S CASE (`take-tab`): a plain takeWhile and the elaborated
-- one carry their child's record.  The map is the child's, but for the
-- two rows under the first failing value, which go under its image
-- (`moved`); the correspondence is `TakeCut`'s.
--
-- Past the elaborated first failure only pins survive, kept where their
-- connect lies before it.
module simultaneous.TableTake where

open import simultaneous.ListTR using (self-exact)
open import Data.Bool using (Bool; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Membership.Propositional using (find; lose)
open import Data.List.Relation.Unary.Any using (any?)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import denotation.Position using (Pos; Label; root; _≟ᵖ_; _<ᵖ_; ix; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; EmissionSet; _≺_; _≼_; module TakeWhile)
open import denotation.Laws.Modulus using (≼-refl; ≼-trans; ≺→≼; ≺-ext)
open import denotation.Laws.Worlds using (⊕-injˡ; ⊕-injʳ)
open import quickcheck.Tabled using (Table; takeRows)
open import quickcheck.Tabled.Exact using (module TakeX)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Side; Corr; Rel; module Rel; corr-≃; keys; in-keys)
open import simultaneous.TableKit using (TR)
open import simultaneous.TakeKit using (Run; Lab; module Take)
open import simultaneous.TakeCut using (module TakeCut₀; module TakeCut)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; passes)

------------------------------------------------------------------------
-- A table's takeWhile

Took : ∀ {X : Set} → Bool → (X → Bool) → Table X → Table X
Took = takeRows

module _ {X : Set} (i : Bool) (keep : X → Bool) where
  open TakeWhile i keep using (TakeT; pass; fail; stop; step; tend; left)

  tr-take→ : ∀ (m : Table X) {k e} → TR (Took i keep m) k e → TakeT (TR m) k e
  tr-take→ m = TakeX.sound-t i keep (TR m) m (self-exact {L = m})

  tr-take← : ∀ (m : Table X) {k e} → TakeT (TR m) k e → TR (Took i keep m) k e
  tr-take← m = TakeX.complete-t i keep (TR m) m (self-exact {L = m})

  -- A take's row lies at or under its child's.
  take-row : ∀ {t : EmissionSet X} {k e} → TakeT t k e → Σ Pos λ y → Σ (Ev X) λ e₀ → t y e₀ × y ≼ k
  take-row {k = k} (pass x _ _)      = k , _ , x , ≼-refl {k}
  take-row (fail {q} x _ _ _)        = q , _ , x , ≺→≼ {q} {q ⊕ [ ix 0 ]} (≺-ext q [])
  take-row (stop {q} x _ _)          = q , _ , x , ≺→≼ {q} {q ⊕ [ last ]} (≺-ext q [])
  take-row {k = k} (step x _)        = k , _ , x , ≼-refl {k}
  take-row {k = k} (tend x _)        = k , _ , x , ≼-refl {k}
  take-row {k = k} (left x _ _)      = k , _ , x , ≼-refl {k}

  -- Whether a row fails before `k`, a table fails at all, a position is
  -- under a failing value: each read off the table's rows.
  private
    bad? : ∀ k (r : Pos × Ev X) → Dec (Σ X λ a → proj₂ r ≡ out a × T (not (keep a)) × proj₁ r ≺ k)
    bad? k (q , out a) with T? (not (keep a)) | T? (q <ᵖ k)
    ... | yes nk | yes lt = yes (a , refl , nk , lt)
    ... | no n   | _      = no λ { (_ , refl , nk , _) → n nk }
    ... | yes _  | no n   = no λ { (_ , refl , _ , lt) → n lt }
    bad? k (q , skip)  = no λ { (_ , () , _) }
    bad? k (q , end)   = no λ { (_ , () , _) }
    bad? k (q , pin _) = no λ { (_ , () , _) }

    val? : ∀ (r : Pos × Ev X) → Dec (Σ X λ a → proj₂ r ≡ out a × T (not (keep a)))
    val? (q , out a) with T? (not (keep a))
    ... | yes nk = yes (a , refl , nk)
    ... | no n   = no λ { (_ , refl , nk) → n nk }
    val? (q , skip)  = no λ { (_ , () , _) }
    val? (q , end)   = no λ { (_ , () , _) }
    val? (q , pin _) = no λ { (_ , () , _) }

    at? : ∀ w (r : Pos × Ev X) → Dec (Σ X λ a → Σ Label λ l → proj₂ r ≡ out a × T (not (keep a)) × Lab l × w ≡ proj₁ r ⊕ [ l ])
    at? w (y , out a) with T? (not (keep a)) | w ≟ᵖ (y ⊕ [ ix 0 ]) | w ≟ᵖ (y ⊕ [ last ])
    ... | no n   | _      | _      = no λ { (_ , _ , refl , nk , _) → n nk }
    ... | yes nk | yes e  | _      = yes (a , ix 0 , refl , nk , inj₁ refl , e)
    ... | yes nk | no _   | yes e  = yes (a , last , refl , nk , inj₂ refl , e)
    ... | yes nk | no n₀  | no n₁  = no λ { (_ , _ , refl , _ , inj₁ refl , e) → n₀ e ; (_ , _ , refl , _ , inj₂ refl , e) → n₁ e }
    at? w (y , skip)  = no λ { (_ , _ , () , _) }
    at? w (y , end)   = no λ { (_ , _ , () , _) }
    at? w (y , pin _) = no λ { (_ , _ , () , _) }

  failed? : ∀ (m : Table X) w → Dec (TakeWhile.Failed i keep (TR m) w)
  failed? L w with any? (bad? w) L
  ... | yes h with find h
  ...   | (q , _) , mem , (a , refl , nk , lt) = yes (q , a , mem , nk , lt)
  failed? L w | no n = no λ { (q , a , mem , nk , lt) → n (lose mem (a , refl , nk , lt)) }

  UnderAt : Table X → Pos → Set
  UnderAt m w = Σ Pos λ y → Σ X λ a → Σ Label λ l → TR m y (out a) × T (not (keep a)) × Lab l × w ≡ y ⊕ [ l ]

  under? : ∀ (m : Table X) w → Dec (UnderAt m w)
  under? L w with any? (at? w) L
  ... | yes h with find h
  ...   | (y , _) , mem , (a , l , refl , nk , lb , eq) = yes (y , a , l , mem , nk , lb , eq)
  under? L w | no n = no λ { (y , a , l , mem , nk , lb , eq) → n (lose mem (a , l , refl , nk , lb , eq)) }

  -- THE TAKE'S MAP: the child's, but under a failing value, which goes
  -- under its image.
  moved : (Pos → Pos) → Table X → Pos → Pos
  moved φ m w with under? m w
  ... | yes (y , _ , l , _) = φ y ⊕ [ l ]
  ... | no _ = φ w

  moved-old : ∀ φ m → (∀ {y e l ys e′} → TR m y e → TR m (y ⊕ (l ∷ ys)) e′ → ⊥) → ∀ {k e} → TR m k e → moved φ m k ≡ φ k
  moved-old φ m fl {k} x with under? m k
  ... | yes (y , _ , l , xy , _ , _ , refl) = ⊥-elim (fl xy x)
  ... | no _ = refl

  moved-new : ∀ φ m {y a l} → TR m y (out a) → T (not (keep a)) → Lab l → moved φ m (y ⊕ [ l ]) ≡ φ y ⊕ [ l ]
  moved-new φ m {y} {a} {l} x nk lb with under? m (y ⊕ [ l ])
  ... | yes (y′ , _ , l′ , _ , _ , _ , eq) with ⊕-injˡ y y′ eq | ⊕-injʳ y y′ eq
  ...   | refl | refl = refl
  moved-new φ m {y} {a} {l} x nk lb | no n = ⊥-elim (n (y , a , l , x , nk , lb , refl))

------------------------------------------------------------------------
-- The record

-- Its rows, their map and where each comes from.
module TakeRows {A : Set} (i : Bool) (q : A → Bool) {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set} {s s* : Pos}
  (R : Rel P Q H H* s s*) where

  module R = Rel R
  module Tp = Take i q
  module Te = Take i (passes q)

  P′ : Table A
  P′ = Took i q P

  Q′ : Table (IE A)
  Q′ = Took i (passes q) Q

  run : Run (TR P)
  run = record { func = R.func ; flat = R.flat ; pin-in = R.pin-in }

  run* : Run (TR Q)
  run* = record { func = R.func* ; flat = R.flat* ; pin-in = R.pin-in* }

  φ′ : Pos → Pos
  φ′ = moved i q R.φ P

  old : ∀ {k e} → TR P k e → φ′ k ≡ R.φ k
  old = moved-old i q R.φ P R.flat

  new : ∀ {y a l} → TR P y (out a) → T (not (q a)) → Lab l → φ′ (y ⊕ [ l ]) ≡ R.φ y ⊕ [ l ]
  new = moved-new i q R.φ P

  module K₀ = TakeCut₀ i q {s} {R.Late} {TR P} {TR Q} run run*
    (λ w → keys P , λ x _ → in-keys x) (λ w → keys Q , λ x _ → in-keys x)
    (failed? i q P) (failed? i (passes q) Q) φ′ {R.Put}

  to : ∀ {k e} → K₀.TT k e → TR P′ k e
  to = tr-take← i q P

  from : ∀ {k e} → TR P′ k e → K₀.TT k e
  from = tr-take→ i q P

  to* : ∀ {k e} → K₀.UU k e → TR Q′ k e
  to* = tr-take← i (passes q) Q

  from* : ∀ {k e} → TR Q′ k e → K₀.UU k e
  from* = tr-take→ i (passes q) Q

module TakeTab {A : Set} (i : Bool) (q : A → Bool) {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set} {s s* : Pos}
  (R : Rel P Q H H* s s*) where

  open TakeRows i q R

  module K = TakeCut i q R.corr run run*
    (λ w → keys P , λ x _ → in-keys x) (λ w → keys Q , λ x _ → in-keys x)
    (failed? i q P) (failed? i (passes q) Q) φ′ old new

  corr : Corr s s* φ′ K₀.Put′ K₀.Late′ R.Hd (TR P′) (TR Q′)
  corr = corr-≃ to from to* from* K.corr-take

  under≼ : ∀ o l → o ≼ (o ⊕ [ l ])
  under≼ o l = ≺→≼ {o} {o ⊕ [ l ]} (≺-ext o [])

  after-φ : ∀ {k e} → TR P′ k e → Unpinned e → ¬ K₀.Late′ k → s* ≼ φ′ k
  after-φ x un nl with K₀.O.kind (from x) un
  ... | K₀.O.kept xk _ _ = subst (s* ≼_) (sym (old xk)) (R.after-φ xk un (K₀.nl-kept xk nl))
  ... | K₀.O.made {o} xo nk _ (l , refl , m) =
    subst (s* ≼_) (sym (new xo nk (Tp.made-lab m))) (≼-trans {s*} {R.φ o} {R.φ o ⊕ [ l ]} (R.after-φ xo tt (K.nl-out xo)) (under≼ (R.φ o) l))

  rel′ : Side P′ s → Side Q′ s* → Rel P′ Q′ H H* s s*
  rel′ S S* = record
    { φ = φ′ ; Put = K₀.Put′ ; Late = K₀.Late′ ; Hd = R.Hd ; corr = corr ; side = S ; side* = S* ; over = R.over ; after-φ = after-φ }

-- A take's cuts.
Taken : ∀ {X : Set} → Bool → (X → Bool) → Table X → Table X
Taken i q P = takeRows i q P

-- Kept folded: a consumer needs only its type, and unfolding the record
-- in a conversion costs the whole table.
opaque
  take-tab : ∀ {A} (i : Bool) (q : A → Bool) {P Q H H* s s*} → Rel P Q H H* s s*
           → Side (Taken i q P) s → Side (Taken i (passes q) Q) s*
           → Rel (Taken i q P) (Taken i (passes q) Q) H H* s s*
  take-tab i q R = TakeTab.rel′ i q R

opaque
  unfolding take-tab
  take-hears : ∀ {A} (i : Bool) (q : A → Bool) {P Q H H* s s*} (R : Rel P Q H H* s s*) S S* {m} → Rel.Hd (take-tab i q R S S*) m → Rel.Hd R m
  take-hears i q R S S* h = h
