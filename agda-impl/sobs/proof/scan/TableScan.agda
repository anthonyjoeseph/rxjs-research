{-# OPTIONS --safe --guardedness #-}

-- `scan`'S CASE (`scan-tab`): a scan keeps its child's positions and
-- constructors, so the map and the late placement are the child's.  A
-- plain fold and the elaborated one meet at an image (`acc*→`): the
-- elaborated accumulator at any row is the plain fold of the latest value
-- imaged at or before it, a mark folding nothing, and a shown fold is a
-- value's image.  Agreement crosses the scan forward by `scan-ag`, and
-- back through the child's coherence: a scanned table keeps its child's
-- shape, every value of a table having a fold (`fold?`).
module sobs.proof.scan.TableScan where

open import Data.Empty using (⊥; ⊥-elim)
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
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; EmissionSet; _≺_; _≼_; module Scan; module Values)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-absurd; ≼-refl; ≺→≼; ≼-trans; ≼-antisym; ≼-or-≻; ≼-split; ≼-≺-≺)
open import denotation.Laws.Worlds.Leaves using (module AccF)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (bind; scanRows)
open import sobs.implementation.InstEmit using (valuesOf; value; begin; IE)
open import sobs.implementation.Operators using (module Operators)
open import library.Readings using (instantOf)
open import library.Attribution using (One; Shown; Live)
open import library.ReadRows using (Muted)
open import sobs.proof.common.TableCorr using (Corr)
open import library.OkAt using (OkAt)
open import sobs.proof.common.RelRecord using (Side; Rel; module Rel; stable-over)
open import library.TableKit using (TR; ev)
open import sobs.proof.common.Matched using (M; ends; m-back; m-val; m-ee)
open import library.MapRows using (Mapped; tr-map→; tr-map←; tr-pin←)
open import library.Horizon using (Tag)
open import library.HorizonCorr using (module Sub)

open import library.ScanRows using (Scanned; Whole; fold?; row-of; row-to; sval-inv; tr-scan←; tr-scan→)

open Operators {C = Timeline} ending using (scanIE)
open Scan using (Acc; acc₀; acc; ScanT; sval; sstep; spin; send)

-- A scanned value shows the fold its value folds.
private
  sv : ∀ {A B : Set} (f : B → A → B) (w₀ : B × IE B) (x₀ : IE A) {a} → valuesOf x₀ ≡ a ∷ []
     → valuesOf (proj₂ (scanIE f w₀ x₀)) ≡ proj₁ (scanIE f w₀ x₀) ∷ []
  sv f w₀ (value a) refl = refl
  sv f w₀ begin ()

  uv : ∀ {A B : Set} (f : B → A → B) (w₀ : B × IE B) (x₀ : IE A) {c} → valuesOf (proj₂ (scanIE f w₀ x₀)) ≡ c ∷ []
     → Σ A λ a → valuesOf x₀ ≡ a ∷ []
  uv f w₀ (value a) _ = a , refl
  uv f w₀ begin ()

module ScanTab {A B : Set} (f : B → A → B) (z : B)
  {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {s s* : Pos} {Sp} (R : Rel Sp P Q H H* s s*)
  (uP : ∀ N → Whole (P N)) (uQ : ∀ N → Whole (Q N)) where

  module R = Rel R

  z* : B × IE B
  z* = z , begin

  S* : ℕ → Maybe (Tb.Listed (B × IE B))
  S* N = Scanned (scanIE f) z* (Q N)

  P′ : ℕ → Maybe (Tb.Listed B)
  P′ N = Scanned f z (P N)

  Q′ : ℕ → Maybe (Tb.Listed (IE B))
  Q′ N = Mapped proj₂ (S* N)

  q′← : ∀ {N y e₁} → ScanT (scanIE f) z* (TR (Q N)) y e₁ → TR (Q′ N) y (ev proj₂ e₁)
  q′← {N} sc = tr-map← proj₂ (S* N) (tr-scan← (scanIE f) z* (Q N) sc)

  q′→ : ∀ {N y e} → TR (Q′ N) y e → Σ (Ev (B × IE B)) λ e₁ → ScanT (scanIE f) z* (TR (Q N)) y e₁ × e ≡ ev proj₂ e₁
  q′→ {N} y with tr-map→ proj₂ (S* N) y
  ... | e₁ , y₁ , eq = e₁ , tr-scan→ (scanIE f) z* (Q N) y₁ , eq

  -- One cut.
  module At (N : ℕ) ⦃ _ : OkAt Sp N ⦄ where
    t : EmissionSet A
    t = TR (P N)

    u : EmissionSet (IE A)
    u = TR (Q N)

    module C = Corr (R.corr N)

    φ : Pos → Pos
    φ = R.φ N

    fu : ∀ {y e e′} → t y e → t y e′ → e ≡ e′
    fu {y} {e} {e′} = R.func {N} {y} {e} {e′}

    fu* : ∀ {y e e′} → u y e → u y e′ → e ≡ e′
    fu* {y} {e} {e′} = R.func* {N} {y} {e} {e′}

    acc-val : ∀ {q b} → Acc f z t q b → Σ A λ a → t q (out a)
    acc-val = AccF.acc-val f z fu

    acc-func : ∀ {q q′ b b′} → q ≡ q′ → Acc f z t q b → Acc f z t q′ b′ → b ≡ b′
    acc-func = AccF.acc-func f z fu

    -- A value is never late.
    nl-out : ∀ {k a} → t k (out a) → ¬ R.Late N k
    nl-out x lt with C.late-put lt x
    ... | () , _

    -- A plain value's image is a shown value.
    img-out : ∀ {k a} → t k (out a) → Σ (IE A) λ x₀ → u (φ k) (out x₀) × valuesOf x₀ ≡ a ∷ []
    img-out x with C.row→ x tt
    ... | inj₁ ((e′ , y , mt) , _) with proj₁ mt tt
    ...   | x₀ , refl , rd = x₀ , y , rd
    img-out x | inj₂ (() , _)

    φ-le : ∀ {k k′ a a′} → t k (out a) → t k′ (out a′) → φ k′ ≼ φ k → k′ ≼ k
    φ-le x x′ le lt = le (C.mono x x′ tt tt (nl-out x) (nl-out x′) lt)

    φ-back : ∀ {k₀ k a₀ a} → t k₀ (out a₀) → t k (out a) → φ k₀ ≺ φ k → k₀ ≺ k
    φ-back {k₀} {k} x₀ x lt with ≼-or-≻ k k₀
    ... | inj₂ k₀k = k₀k
    ... | inj₁ le with ≼-split {k} {k₀} le
    ...   | inj₁ kk₀  = ⊥-elim (≺-absurd {φ k₀} {φ k} lt (C.mono x x₀ tt tt (nl-out x) (nl-out x₀) kk₀))
    ...   | inj₂ refl = ⊥-elim (≺-irrefl {φ k} lt)

    φ-inj : ∀ {k k′ a a′} → t k (out a) → t k′ (out a′) → φ k ≡ φ k′ → k ≡ k′
    φ-inj {k} {k′} x x′ eq =
      ≼-antisym {k} {k′} (φ-le x′ x (subst (φ k ≼_) eq (≼-refl {φ k}))) (φ-le x x′ (subst (_≼ φ k) eq (≼-refl {φ k})))

    mono-out : ∀ {k k′ a a′} → t k (out a) → t k′ (out a′) → k ≺ k′ → φ k ≺ φ k′
    mono-out x x′ = C.mono x x′ tt tt (nl-out x) (nl-out x′)

    -- An image is not a mark.
    mark-img : ∀ {y k′ a′} → u y (out begin) → t k′ (out a′) → φ k′ ≡ y → ⊥
    mark-img xm x′ refl with img-out x′
    ... | x₁ , y₁ , rd with fu* y₁ xm
    ...   | refl with rd
    ...     | ()

    open Values u using (Next)

    -- A value imaged before the next elaborated value is imaged at or
    -- before the previous one.
    below-prev : ∀ {y₀ y k′ a′} → Next y₀ y → t k′ (out a′) → φ k′ ≺ y → φ k′ ≼ y₀
    below-prev {y₀} {y} {k′} nx x′ lt y₀k′ = nx (proj₁ (proj₂ (img-out x′))) y₀k′ lt

    -- THE FOLDS MEET: the elaborated accumulator at `y` is the plain fold
    -- of the latest value imaged at or before it, or `z` if none is; a
    -- shown fold is a value's image, folded alike.
    Latest′ : Pos → Pos → Set
    Latest′ k y = ∀ {k′ a′} → t k′ (out a′) → φ k′ ≼ y → k′ ≼ k

    None : Pos → Set
    None y = ∀ {k′ a′} → t k′ (out a′) → φ k′ ≼ y → ⊥

    Before : Pos → B → Set
    Before y b = (Σ Pos λ k → Acc f z t k b × φ k ≼ y × Latest′ k y) ⊎ (b ≡ z × None y)

    Says : Pos → B × IE B → Set
    Says y w = ∀ {c} → valuesOf (proj₂ w) ≡ c ∷ [] → c ≡ proj₁ w × Σ Pos λ k → y ≡ φ k × Acc f z t k (proj₁ w)

    -- A shown elaborated value read back to its plain value.
    shown-val : ∀ {y a} → u y (out (value a)) → Σ Pos λ k → y ≡ φ k × t k (out a)
    shown-val xu with C.shown← xu (_ , refl)
    ... | k , e , eq , x , un , _ , mt with m-back un mt (_ , refl)
    ...   | a′ , refl , refl = k , eq , x

    acc*→ : ∀ {y w} → Acc (scanIE f) z* u y w → Before y (proj₁ w) × Says y w
    acc*→ (acc₀ {a = value a} xu mn) with shown-val xu
    ... | k , refl , x = inj₁ (k , pac , ≼-refl {φ k} , λ x′ le → φ-le x x′ le) , λ { refl → refl , k , refl , pac }
      where
        pac : Acc f z t k (f z a)
        pac = acc₀ x λ x′ k′k → mn (proj₁ (proj₂ (img-out x′))) (mono-out x′ x k′k)
    acc*→ {y} (acc₀ {a = begin} xu mn) =
      inj₂ (refl , λ {k′} x′ le → mark-img xu x′ (≼-antisym {φ k′} {y} le (mn (proj₁ (proj₂ (img-out x′)))))) , λ ()
    acc*→ (acc {q = y₀} {b = w₀} {a′ = value a} ac xu lt nx) with shown-val xu
    ... | k , refl , x = inj₁ (k , pac , ≼-refl {φ k} , λ x′ le → φ-le x x′ le) , λ { refl → refl , k , refl , pac }
      where
        pac : Acc f z t k (f (proj₁ w₀) a)
        pac with proj₁ (acc*→ ac)
        ... | inj₁ (k₀ , ac₀ , le₀ , lat) =
          acc ac₀ x (φ-back (proj₂ (acc-val ac₀)) x (≼-≺-≺ {φ k₀} {y₀} {φ k} le₀ lt))
            λ x′ k₀k′ k′k → lat x′ (below-prev {y₀} {φ k} nx x′ (mono-out x′ x k′k)) k₀k′
        ... | inj₂ (eq , none) =
          subst (λ b → Acc f z t k (f b a)) (sym eq) (acc₀ x λ x′ k′k → none x′ (below-prev {y₀} {φ k} nx x′ (mono-out x′ x k′k)))
    acc*→ {y} (acc {q = y₀} {b = w₀} {a′ = begin} ac xu lt nx) = before (proj₁ (acc*→ ac)) , λ ()
      where
        shift : ∀ {k′ a′} → t k′ (out a′) → φ k′ ≼ y → φ k′ ≼ y₀
        shift {k′} x′ le y₀k′ = mark-img xu x′ (≼-antisym {φ k′} {y} le (nx (proj₁ (proj₂ (img-out x′))) y₀k′))

        before : Before y₀ (proj₁ w₀) → Before y (proj₁ w₀)
        before (inj₁ (k₀ , ac₀ , le₀ , lat)) = inj₁ (k₀ , ac₀ , ≼-trans {φ k₀} {y₀} {y} le₀ (≺→≼ {y₀} {y} lt) , λ x′ le → lat x′ (shift x′ le))
        before (inj₂ (eq , none))            = inj₂ (eq , λ x′ le → none x′ (shift x′ le))

    -- The elaborated value an accumulator folds last.
    last* : ∀ {y w} → Acc (scanIE f) z* u y w → Σ (IE A) λ x₀ → u y (out x₀) × Σ (B × IE B) λ w₀ → w ≡ scanIE f w₀ x₀
    last* (acc₀ xu _)     = _ , xu , z* , refl
    last* (acc _ xu _ _)  = _ , xu , _ , refl

    -- Shown alike.
    shown-w : ∀ {y w x₀ a} → Acc (scanIE f) z* u y w → u y (out x₀) → valuesOf x₀ ≡ a ∷ [] → valuesOf (proj₂ w) ≡ proj₁ w ∷ []
    shown-w ac y rd with last* ac
    ... | x₁ , xu , w₀ , refl with fu* y xu
    ...   | refl = sv f w₀ x₁ rd

    unshown-w : ∀ {y w c} → Acc (scanIE f) z* u y w → valuesOf (proj₂ w) ≡ c ∷ [] → Σ (IE A) λ x₀ → u y (out x₀) × Σ A λ a → valuesOf x₀ ≡ a ∷ []
    unshown-w ac rd with last* ac
    ... | x₁ , xu , w₀ , refl = x₁ , xu , uv f w₀ x₁ rd

    -- A plain fold's image folds it.
    acc-at : ∀ {k b} → Acc f z t k b → Σ (IE B) λ x → Acc (scanIE f) z* u (φ k) (b , x) × valuesOf x ≡ b ∷ []
    acc-at {k} {b} ac with acc-val ac
    ... | a , x with img-out x
    ...   | x₀ , y₀ , rd with fold? (scanIE f) z* (Q N) y₀
    ...     | w , ac* with shown-w ac* y₀ rd
    ...       | sw with proj₂ (acc*→ ac*) sw
    ...         | _ , k″ , eq , ac″ with φ-inj x (proj₂ (acc-val ac″)) eq
    ...           | refl with acc-func refl ac ac″
    ...             | refl = proj₂ w , ac* , sw

    -- Every elaborated row is scanned; a scanned row is its child's.
    row-to* : ∀ {y e′} → u y e′ → Σ (Ev (B × IE B)) λ e₁ → ScanT (scanIE f) z* u y e₁
    row-to* y = let (e₁ , sc , _) = row-to (scanIE f) z* (Q N) y in e₁ , sc

    shown-back : ∀ {l e′ e₁} → u l e′ → ScanT (scanIE f) z* u l e₁ → Shown (One valuesOf) (ev proj₂ e₁) → Shown (One valuesOf) e′
    shown-back y (sval ac*) sh with unshown-w ac* (proj₂ sh)
    ... | x₀ , xu , shx with fu* y xu
    ...   | refl = shx
    shown-back y (send xe) sh with fu* y xe
    ... | refl = tt

    -- The scanned image of each plain row.
    Imaged′ : Pos → Ev B → Set
    Imaged′ k e = Σ (Ev (IE B)) λ e″ → TR (Q′ N) (φ k) e″ × M e e″

    img-val : ∀ {k b} → Acc f z t k b → Imaged′ k (out b)
    img-val ac = let (x , ac* , rd) = acc-at ac in out x , q′← (sval ac*) , m-val rd

    img-skip : ∀ {k} → C.Imaged k skip → Imaged′ k skip
    img-skip (e′ , y , mt) = let (e₁ , sc) = row-to* y in ev proj₂ e₁ , q′← sc , ((λ ()) , λ _ sh → proj₂ mt (λ ()) (shown-back y sc sh))

    img-end : ∀ {k} → C.Imaged k end → Imaged′ k end
    img-end (e′ , y , mt) with proj₁ mt tt
    ... | refl = end , q′← (send y) , m-ee

    img-of : ∀ {k e₀ e} → t k e₀ → Unpinned e₀ → C.Imaged k e₀ → TR (P′ N) k e → Imaged′ k e
    img-of x₀ u₀ im x with tr-scan→ f z (P N) x
    ... | sval ac   = img-val ac
    ... | sstep xs with fu x₀ xs
    ...   | refl = img-skip im
    img-of x₀ u₀ im x | send xe with fu x₀ xe
    ... | refl = img-end im
    img-of x₀ u₀ im x | spin xp with fu x₀ xp
    ... | refl = ⊥-elim u₀

    back-row : ∀ {k e} → TR (P′ N) k e → Unpinned e → Σ (Ev A) λ e₀ → t k e₀ × Unpinned e₀
    back-row x un with tr-scan→ f z (P N) x
    ... | sval ac = let (_ , x₀) = acc-val ac in _ , x₀ , tt
    ... | sstep x₀ = _ , x₀ , tt
    ... | send x₀  = _ , x₀ , tt
    ... | spin _   = ⊥-elim un

    fwd-row : ∀ {k e₀} → t k e₀ → Unpinned e₀ → Σ (Ev B) λ e → TR (P′ N) k e × Unpinned e
    fwd-row {e₀ = out a} x un = let (b , ac) = fold? f z (P N) x in out b , tr-scan← f z (P N) (sval ac) , tt
    fwd-row {e₀ = skip}  x un = skip , tr-scan← f z (P N) (sstep x) , tt
    fwd-row {e₀ = end}   x un = end , tr-scan← f z (P N) (send x) , tt
    fwd-row {e₀ = pin r} x un = ⊥-elim un

    Homed′ : Pos → Set
    Homed′ k = instantOf k ≡ instantOf s
             ⊎ Σ Pos λ k₀ → Σ (Ev B) λ e₀ → TR (P′ N) k₀ e₀ × Unpinned e₀ × ¬ R.Late N k₀ × Imaged′ k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

    homed→ : ∀ {k} → C.Homed k → Homed′ k
    homed→ (inj₁ e) = inj₁ e
    homed→ (inj₂ (k₀ , e₀ , x , un , nl , im , lt , ie)) =
      let (e , x′ , un′) = fwd-row x un in inj₂ (k₀ , e , x′ , un′ , nl , img-of x un im x′ , lt , ie)

    PutAt′ : Pos → Set
    PutAt′ k = (Σ Pos λ l → Σ (Ev (IE B)) λ e′ → TR (Q′ N) l e′ × R.Put N k l) × Homed′ k

    put→ : ∀ {k} → C.PutAt k → PutAt′ k
    put→ ((l , e′ , y , pl) , h) = let (e₁ , sc) = row-to* y in (l , ev proj₂ e₁ , q′← sc , pl) , homed→ h

    Leads′ : Pos → Set
    Leads′ k = ∀ {k′ e′} → TR (P′ N) k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′

    leads→ : ∀ {k} → C.Leads k → Leads′ k
    leads→ ld x′ un′ ie′ = let (_ , x₀ , u₀) = back-row x′ un′ in ld x₀ u₀ ie′

    row→′ : ∀ {k e} → TR (P′ N) k e → Unpinned e → (Imaged′ k e × ¬ R.Late N k) ⊎ (e ≡ skip × R.Late N k × PutAt′ k)
    row→′ x un with tr-scan→ f z (P N) x
    ... | sval ac = inj₁ (img-val ac , nl-out (proj₂ (acc-val ac)))
    ... | sstep xs with C.row→ xs tt
    ...   | inj₁ (im , nl) = inj₁ (img-skip im , nl)
    ...   | inj₂ (_ , lt , pa) = inj₂ (refl , lt , put→ pa)
    row→′ x un | send xe with C.row→ xe tt
    ... | inj₁ (im , nl) = inj₁ (img-end im , nl)
    ... | inj₂ (() , _)
    row→′ x un | spin _ = ⊥-elim un

    late-put′ : ∀ {k e} → R.Late N k → TR (P′ N) k e → e ≡ skip × PutAt′ k
    late-put′ lt x with tr-scan→ f z (P N) x
    ... | sval ac = ⊥-elim (nl-out (proj₂ (acc-val ac)) lt)
    ... | sstep xs with C.late-put lt xs
    ...   | _ , pa = refl , put→ pa
    late-put′ lt x | send xe with C.late-put lt xe
    ... | () , _
    late-put′ lt x | spin xp with C.late-put lt xp
    ... | () , _

    PinAt′ : Pos → Pos → Set
    PinAt′ k p = (Σ Pos λ l → Σ Pos λ p′ → TR (Q′ N) l (pin p′) × R.Put N k l
                   × (∀ {k₀ b} → TR (P′ N) k₀ (out b) → φ k₀ ≺ p′ → k₀ ≺ p))
               × Homed′ k

    pin→′ : ∀ {k p} → TR (P′ N) k (pin p) → PinAt′ k p
    pin→′ x with tr-scan→ f z (P N) x
    ... | spin xp with C.pin→ xp
    ...   | (l , p′ , y , pl , past) , h =
      (l , p′ , q′← (spin y) , pl , λ x′ lt → past (proj₂ (acc-val (sval-inv f z (tr-scan→ f z (P N) x′)))) lt) , homed→ h

    put-before′ : ∀ {k l k′ e′} → TR (P′ N) k skip → R.Put N k l → TR (P′ N) k′ e′ → Unpinned e′ → ¬ R.Late N k′ → k ≺ k′ → l ≼ φ k′
    put-before′ x pl x′ un′ nl′ lt with tr-scan→ f z (P N) x
    ... | sstep xs = let (_ , x₀ , u₀) = back-row x′ un′ in C.put-before xs pl x₀ u₀ nl′ lt

    put-mute′ : ∀ {k l} → TR (P′ N) k skip → R.Put N k l → Σ (Ev (IE B)) λ e* → TR (Q′ N) l e* × Muted e*
    put-mute′ x pl with tr-scan→ f z (P N) x
    ... | sstep xs with C.put-mute xs pl
    ...   | _ , y , inj₁ refl       = skip , q′← (sstep y) , inj₁ refl
    ...   | _ , y , inj₂ (r , refl) = pin r , q′← (spin y) , inj₂ (r , refl)

    pin-before′ : ∀ {k p l k′ e′} → TR (P′ N) k (pin p) → R.Put N k l → TR (P′ N) k′ e′ → Unpinned e′ → ¬ R.Late N k′ → k ≺ k′ → l ≼ φ k′
    pin-before′ x pl x′ un′ nl′ lt with tr-scan→ f z (P N) x
    ... | spin xp = let (_ , x₀ , u₀) = back-row x′ un′ in C.pin-before xp pl x₀ u₀ nl′ lt

    shown←′ : ∀ {l e′} → TR (Q′ N) l e′ → Shown (One valuesOf) e′
            → Σ Pos λ k → Σ (Ev B) λ e → l ≡ φ k × TR (P′ N) k e × Unpinned e × ¬ R.Late N k × M e e′
    shown←′ y sh with q′→ {N} y
    ... | out w , sval ac* , refl with proj₂ (acc*→ ac*) (proj₂ sh)
    ...   | refl , k , eq , ac = k , out (proj₁ w) , eq , tr-scan← f z (P N) (sval ac) , tt , nl-out (proj₂ (acc-val ac)) , m-val (proj₂ sh)
    shown←′ y sh | end , send xe , refl with C.shown← xe tt
    ... | k , e , eq , x , un , nl , mt with ends un mt
    ...   | refl = k , end , eq , tr-scan← f z (P N) (send x) , tt , nl , m-ee

    leadsOr : ∀ {k m} → φ k ≼ m ⊎ C.Leads k → φ k ≼ m ⊎ Leads′ k
    leadsOr (inj₁ le) = inj₁ le
    leadsOr (inj₂ ld) = inj₂ (leads→ ld)

    row-of* : ∀ {y e₁} → ScanT (scanIE f) z* u y e₁ → Σ (Ev (IE A)) (u y)
    row-of* = row-of (scanIE f) z*

    place′ : ∀ {m e′} → TR (Q′ N) m e′ → Live (TR (Q′ N)) m
           → (instantOf m ≡ instantOf s* ⊎ Σ Pos λ k → Σ (Ev B) λ e → TR (P′ N) k e × Unpinned e × ¬ R.Late N k × Imaged′ k e × (φ k ≼ m ⊎ Leads′ k) × instantOf (φ k) ≡ instantOf m) ⊎ R.Hd N m
    place′ {m} y lv with q′→ {N} y
    ... | e₁ , sc , _ with C.place (proj₂ (row-of* sc)) (λ xe → lv (q′← (send xe)))
    ...   | inj₂ h = inj₂ h
    ...   | inj₁ (inj₁ e) = inj₁ (inj₁ e)
    ...   | inj₁ (inj₂ (k , e₀ , x , un , nl , im , le , ie)) =
      let (e , x′ , un′) = fwd-row x un in inj₁ (inj₂ (k , e , x′ , un′ , nl , img-of x un im x′ , leadsOr {k} {m} le , ie))

    corr′ : Corr s s* φ (R.Put N) (R.Late N) (R.Hd N) (TR (P′ N)) (TR (Q′ N))
    corr′ = record
      { row→ = row→′ ; late-put = late-put′ ; pin→ = pin→′ ; put-before = put-before′ ; put-mute = put-mute′ ; pin-before = pin-before′ ; shown← = shown←′ ; place = place′
      ; mono = λ x x′ un un′ nl nl′ lt → let (_ , x₀ , u₀) = back-row x un ; (_ , x₁ , u₁) = back-row x′ un′ in C.mono x₀ x₁ u₀ u₁ nl nl′ lt
      ; inst = λ x x′ un un′ nl nl′ → let (_ , x₀ , u₀) = back-row x un ; (_ , x₁ , u₁) = back-row x′ un′ in C.inst x₀ x₁ u₀ u₁ nl nl′
      ; home = λ x un nl → let (_ , x₀ , u₀) = back-row x un in C.home x₀ u₀ nl }

  rel′ : Side P′ H s → Side Q′ H* s* → Rel Sp P′ Q′ H H* s s*
  rel′ Sd Sd* = record
    { φ = R.φ ; Put = R.Put ; Late = R.Late ; Hd = R.Hd ; corr = λ N → At.corr′ N
    ; side = Sd ; side* = Sd*
    ; after-φ = λ {N} x un nl → let (_ , x₀ , u₀) = At.back-row N x un in R.after-φ x₀ u₀ nl
    ; bcorr = λ N → Sub.restrict (λ { (_ , x , un , nl) → let (e₀ , x₀ , u₀) = At.back-row N x un in e₀ , x₀ , u₀ , nl })
        (λ { ((_ , x) , pl) → row-of f z (tr-scan→ f z (P N) x) , pl }) (R.bcorr N)
    ; stable = stable-over R (Side.bounded Sd) (λ bd → bd) (λ {N} x → sc-row (tr-scan→ f z (P N) x))
        (λ {N} x → sc-pin (tr-scan→ f z (P N) x)) (λ {N} x → tr-scan← f z (P N) (spin x))
        (λ {N} _ _ y → sc-pin (tr-scan→ (scanIE f) z* (Q N) (tr-pin← proj₂ (S* N) y))) }
    where
      sc-pin : ∀ {X C : Set} {g : C → X → C} {c : C} {t : EmissionSet X} {l r} → ScanT g c t l (pin r) → t l (pin r)
      sc-pin (spin x) = x

      sc-row : ∀ {t : EmissionSet A} {k e} → ScanT f z t k e → Σ (Ev A) λ e₀ → t k e₀ × (Unpinned e → Unpinned e₀)
      sc-row (sval (acc₀ x _))    = _ , x , λ _ → tt
      sc-row (sval (acc _ x _ _)) = _ , x , λ _ → tt
      sc-row (sstep x)  = _ , x , λ _ → tt
      sc-row (send x)   = _ , x , λ _ → tt
      sc-row (spin x)   = _ , x , λ ()

scan-tab : ∀ {A B} (f : B → A → B) (z : B) {P Q H H* s s* Sp} → Rel Sp P Q H H* s s* → (∀ N → Whole (P N)) → (∀ N → Whole (Q N))
         → Side (λ N → bind (P N) λ l → just (scanRows f z l)) H s
         → Side (λ N → bind (bind (Q N) λ l → just (scanRows (scanIE f) (z , begin) l)) λ l → just (Tb.mapRows proj₂ l)) H* s*
         → Rel Sp (λ N → bind (P N) λ l → just (scanRows f z l))
               (λ N → bind (bind (Q N) λ l → just (scanRows (scanIE f) (z , begin) l)) λ l → just (Tb.mapRows proj₂ l)) H H* s s*
scan-tab f z R uP uQ = ScanTab.rel′ f z R uP uQ
