{-# OPTIONS --guardedness #-}

-- THE PLAIN PROGRAM'S BOUNDARIES AND THE ELABORATION'S, AT ONE CUT.  Two
-- boundaries correspond when the same plain rows lie before each: before
-- the plain one exactly when their images lie before the elaborated one
-- (`Btw`).  The rows are a term's own and its environment's, each read
-- through one map, so a body sees its connect's source as rows too.
-- Every boundary has a partner on the other side (`Inter.BCorr`), and a
-- held one has a held partner, waiting on a connect with the same rows
-- before it (`Inter.TagTo`, `Inter.TagFrom`); the elaborated side may
-- hold free what the plain side holds, never the reverse.  Then a plain
-- row and its image are clear together (`Inter.clear→`, `Inter.clear←`),
-- so settled together (`Root`).
--
-- A FORMER KEEPS THE CORRESPONDENCE: a take keeps a boundary where its
-- partner's take does, since a failing value lies before the one exactly
-- when its image lies before the other (`simultaneous.TakePair`).  A layer that wraps
-- the elaborated side alone keeps every boundary in place, and its rows
-- keep their order against them (`Wrap`), as a hot row read past a
-- subscription does (`ReaderMove`).  Two spins cut alike correspond, the
-- environment cut alike at their positions (`SpinPair`).  The connect is
-- in `simultaneous.HorizonConn`.
--
-- A RELOCATED SUBTERM NEEDS NO MORE: a correspondence is stated at a pair
-- of subscriptions, so a source the elaboration subscribes inside a lane
-- is the same pair entered there, its boundaries already in the lane.
module simultaneous.HorizonCorr where

open import Level using (Level)
open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import denotation.Position using (Pos; root; _≟ᵖ_; inside; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh; <ᵖ-part)
open import denotation.EmissionSet using (Ev; Unpinned; EmissionSet; _≺_)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≺-irrefl; ≺→≼; ≼-or-≻)
open import denotation.Laws.Worlds using (_⊑_; ⊕-assoc; ⊕-identityʳ; ⊑-snoc⁺; ⊑-inside; inside-⊑)
open import denotation.Laws.Cut using (ix-asc)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableKit using (TR)
open import simultaneous.SpinKit using (S; sp→)
open import simultaneous.Horizon using (Tag; free; held; module Cuts; module Settle; module SpinB; past-child; sub-between)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

------------------------------------------------------------------------
-- Order against a pair of positions

-- The rows `R` lie before `z` exactly when their images lie before `z*`.
Btw : (Pos → Set) → (Pos → Pos) → Pos → Pos → Set
Btw R φ z z* = ∀ {k} → R k → (k ≺ z → φ k ≺ z*) × (φ k ≺ z* → k ≺ z)

-- A late row before `z` has its placement before `z*`.
PB : (Pos → Pos → Set) → Pos → Pos → Set
PB P z z* = ∀ {k l} → P k l → k ≺ z → l ≺ z*

-- A late row whose placement is before `z*` lies before `z`.
PA : (Pos → Pos → Set) → Pos → Pos → Set
PA P z z* = ∀ {k l} → P k l → l ≺ z* → k ≺ z

-- A term's own rows: unpinned and not late.
Own : ∀ {A} → EmissionSet A → (Pos → Set) → Pos → Set
Own {A} L Late k = Σ (Ev A) λ e → L k e × Unpinned e × ¬ Late k

OwnPut : ∀ {A} → EmissionSet A → (Pos → Pos → Set) → Pos → Pos → Set
OwnPut {A} L Put k l = Σ (Ev A) (L k) × Put k l

infixr 4 _∪_ _∪²_
_∪_ : (Pos → Set) → (Pos → Set) → Pos → Set
(R ∪ R′) k = R k ⊎ R′ k

_∪²_ : (Pos → Pos → Set) → (Pos → Pos → Set) → Pos → Pos → Set
(P ∪² P′) k l = P k l ⊎ P′ k l

pb-∪ : ∀ {P P′ z z*} → PB P z z* → PB P′ z z* → PB (P ∪² P′) z z*
pb-∪ b b′ (inj₁ x) = b x
pb-∪ b b′ (inj₂ x) = b′ x

pa-∪ : ∀ {P P′ z z*} → PA P z z* → PA P′ z z* → PA (P ∪² P′) z z*
pa-∪ a a′ (inj₁ x) = a x
pa-∪ a a′ (inj₂ x) = a′ x

-- Placements lie on one side of a pair as their late rows do.
PW : (Pos → Pos → Set) → Pos → Pos → Set
PW P z z* = PB P z z* × PA P z z*

pw-∪ : ∀ {P P′ z z*} → PW P z z* → PW P′ z z* → PW (P ∪² P′) z z*
pw-∪ {P} {P′} {z} {z*} (b , a) (b′ , a′) = pb-∪ {P} {P′} {z} {z*} b b′ , pa-∪ {P} {P′} {z} {z*} a a′

pw-sub : ∀ {P P′ : Pos → Pos → Set} {z z*} → (∀ {k l} → P k l → P′ k l) → PW P′ z z* → PW P z z*
pw-sub f (b , a) = (λ x → b (f x)) , (λ x → a (f x))

-- Past a position: past its first child, unless over that.
ix0-first : ∀ {j z} → j ≺ z → ¬ (j ⊕ [ ix 0 ]) ⊑ z → (j ⊕ [ ix 0 ]) ≺ z
ix0-first {j} {z} lt nj with T? (inside j z)
... | no ni = past-child {j} {z} (ix 0) lt (λ h → ni (⊑-inside h))
... | yes ins with inside-⊑ j z ins
...   | [] , refl                  = ⊥-elim (≺-irrefl {j} (subst (j ≺_) (⊕-identityʳ j) lt))
...   | (ix zero ∷ ys) , refl      = ⊥-elim (nj (ys , sym (⊕-assoc j [ ix 0 ] ys)))
...   | (ix (suc _) ∷ ys) , refl   = Equivalence.from T-≡ (<ᵖ-part j [] ys refl)
...   | (sub _ ∷ ys) , refl        = Equivalence.from T-≡ (<ᵖ-part j [] ys refl)
...   | (last ∷ ys) , refl         = Equivalence.from T-≡ (<ᵖ-part j [] ys refl)

-- A row made at a row's first child keeps that row's order against a pair
-- no made row lies over.
first-child : ∀ {j j* z z*} → (j ≺ z → j* ≺ z*) × (j* ≺ z* → j ≺ z)
            → ¬ (j ⊕ [ ix 0 ]) ⊑ z → ¬ (j* ⊕ [ ix 0 ]) ⊑ z*
            → ((j ⊕ [ ix 0 ]) ≺ z → (j* ⊕ [ ix 0 ]) ≺ z*) × ((j* ⊕ [ ix 0 ]) ≺ z* → (j ⊕ [ ix 0 ]) ≺ z)
first-child {j} {j*} {z} {z*} (f , b) n n* =
  (λ lt → ix0-first (f (≺-trans {j} {j ⊕ [ ix 0 ]} {z} (≺-ext j []) lt)) n*)
  , (λ lt → ix0-first (b (≺-trans {j*} {j* ⊕ [ ix 0 ]} {z*} (≺-ext j* []) lt)) n)

-- A position not under `p`: before `p`'s child exactly when before `p`.
off-child : ∀ {p k} l → ¬ p ⊑ k → (k ≺ p → k ≺ (p ⊕ [ l ])) × (k ≺ (p ⊕ [ l ]) → k ≺ p)
off-child {p} {k} l np = (λ lt → ≺-trans {k} {p} {p ⊕ [ l ]} lt (≺-ext p [])) , back
  where
    back : k ≺ (p ⊕ [ l ]) → k ≺ p
    back lt with ≼-or-≻ p k
    ... | inj₂ kp = kp
    ... | inj₁ pk = ⊥-elim (np (sub-between {p} {p ⊕ [ l ]} {k} (⊑-snoc⁺ p) pk (≺→≼ {k} {p ⊕ [ l ]} lt)))

------------------------------------------------------------------------
-- Boundaries corresponding at one cut

module Inter (Row : Pos → Set) (φ : Pos → Pos) (Puts : Pos → Pos → Set) (Bd Bd* : Pos → Tag → Set) where

  Between : Pos → Pos → Set
  Between = Btw Row φ

  PutBefore PutAfter Placed : Pos → Pos → Set
  PutBefore = PB Puts
  PutAfter  = PA Puts
  Placed    = PW Puts

  -- A plain held boundary has a held partner.
  data TagTo : Tag → Tag → Set where
    plain-free : ∀ {g*} → TagTo free g*
    both-held  : ∀ {q q*} → Between q q* → TagTo (held q) (held q*)

  -- An elaborated held boundary has a held partner.
  data TagFrom : Tag → Tag → Set where
    elab-free : ∀ {g} → TagFrom g free
    both-held : ∀ {q q*} → Between q q* → TagFrom (held q) (held q*)

  record BCorr : Set where
    field
      to   : ∀ {b g} → Bd b g → Σ Pos λ b* → Σ Tag λ g* → Bd* b* g* × Between b b* × Placed b b* × TagTo g g*
      from : ∀ {b* g*} → Bd* b* g* → Σ Pos λ b → Σ Tag λ g → Bd b g × Between b b* × Placed b b* × TagFrom g g*

  -- A correspondence whose pairs, held ones too, cut more alike (`X`):
  -- rows read along maps of their own, as an environment's are.
  data TagToX {ℓ : Level} (X : Pos → Pos → Set ℓ) : Tag → Tag → Set ℓ where
    plain-free : ∀ {g*} → TagToX X free g*
    both-held  : ∀ {q q*} → Between q q* → Placed q q* → X q q* → TagToX X (held q) (held q*)

  data TagFromX {ℓ : Level} (X : Pos → Pos → Set ℓ) : Tag → Tag → Set ℓ where
    elab-free : ∀ {g} → TagFromX X g free
    both-held : ∀ {q q*} → Between q q* → Placed q q* → X q q* → TagFromX X (held q) (held q*)

  record BCorrX {ℓ : Level} (X : Pos → Pos → Set ℓ) : Set ℓ where
    field
      to   : ∀ {b g} → Bd b g → Σ Pos λ b* → Σ Tag λ g* → Bd* b* g* × Between b b* × Placed b b* × X b b* × TagToX X g g*
      from : ∀ {b* g*} → Bd* b* g* → Σ Pos λ b → Σ Tag λ g → Bd b g × Between b b* × Placed b b* × X b b* × TagFromX X g g*

  -- What is cut alike carries to what that implies.
  weakenX : ∀ {ℓ ℓ′} {X : Pos → Pos → Set ℓ} {X′ : Pos → Pos → Set ℓ′} → (∀ {z z*} → X z z* → X′ z z*) → BCorrX X → BCorrX X′
  weakenX {X = X} {X′} w C = record
    { to   = λ bd → let (b* , g* , bd* , btw , pa , x , tg) = BCorrX.to C bd in b* , g* , bd* , btw , pa , w x , tagTo tg
    ; from = λ bd* → let (b , g , bd , btw , pb , x , tg) = BCorrX.from C bd* in b , g , bd , btw , pb , w x , tagFrom tg }
    where
      tagTo : ∀ {g g*} → TagToX X g g* → TagToX X′ g g*
      tagTo plain-free         = plain-free
      tagTo (both-held btw pw x)  = both-held btw pw (w x)

      tagFrom : ∀ {g g*} → TagFromX X g g* → TagFromX X′ g g*
      tagFrom elab-free        = elab-free
      tagFrom (both-held btw pw x) = both-held btw pw (w x)

  -- Forgetting what more is cut alike.
  forget : ∀ {ℓ} {X : Pos → Pos → Set ℓ} → BCorrX X → BCorr
  forget {X = X} C = record
    { to   = λ bd → let (b* , g* , bd* , btw , pa , _ , tg) = BCorrX.to C bd in b* , g* , bd* , btw , pa , tagTo tg
    ; from = λ bd* → let (b , g , bd , btw , pb , _ , tg) = BCorrX.from C bd* in b , g , bd , btw , pb , tagFrom tg }
    where
      tagTo : ∀ {g g*} → TagToX X g g* → TagTo g g*
      tagTo plain-free        = plain-free
      tagTo (both-held btw _ _) = both-held btw

      tagFrom : ∀ {g g*} → TagFromX X g g* → TagFrom g g*
      tagFrom elab-free         = elab-free
      tagFrom (both-held btw _ _) = both-held btw

  Clear Clear* : Pos → Set
  Clear k  = ∀ {b g} → Bd b g → k ≺ b
  Clear* l = ∀ {b g} → Bd* b g → l ≺ b

  module _ (C : BCorr) where
    open BCorr C

    clear→ : ∀ {k} → Row k → Clear k → Clear* (φ k)
    clear→ r cl bd* with from bd*
    ... | _ , _ , bd , btw , _ = proj₁ (btw r) (cl bd)

    clear← : ∀ {k} → Row k → Clear* (φ k) → Clear k
    clear← r cl* bd with to bd
    ... | _ , _ , bd* , btw , _ = proj₂ (btw r) (cl* bd*)

    clear-put : ∀ {k l} → Puts k l → Clear k → Clear* l
    clear-put x cl bd* with from bd*
    ... | _ , _ , bd , _ , pw , _ = proj₁ pw x (cl bd)

    clear-put← : ∀ {k l} → Puts k l → Clear* l → Clear k
    clear-put← x cl* bd with to bd
    ... | _ , _ , bd* , _ , pw , _ = proj₂ pw x (cl* bd*)

-- No boundary on either side corresponds trivially.
none-corr : ∀ {Row φ Puts} → Inter.BCorr Row φ Puts (λ _ _ → ⊥) (λ _ _ → ⊥)
none-corr = record { to = λ () ; from = λ () }

-- A correspondence over more rows and placements holds over fewer.
module Sub {Row Row′ : Pos → Set} {φ : Pos → Pos} {Puts Puts′ : Pos → Pos → Set} {Bd Bd* : Pos → Tag → Set}
  (r : ∀ {k} → Row k → Row′ k) (pt : ∀ {k l} → Puts k l → Puts′ k l) where
  module I  = Inter Row φ Puts Bd Bd*
  module I′ = Inter Row′ φ Puts′ Bd Bd*

  tagTo : ∀ {g g*} → I′.TagTo g g* → I.TagTo g g*
  tagTo I′.plain-free       = I.plain-free
  tagTo (I′.both-held btw)  = I.both-held (λ x → btw (r x))

  tagFrom : ∀ {g g*} → I′.TagFrom g g* → I.TagFrom g g*
  tagFrom I′.elab-free      = I.elab-free
  tagFrom (I′.both-held btw) = I.both-held (λ x → btw (r x))

  restrict : I′.BCorr → I.BCorr
  restrict C = record
    { to   = λ bd → let (b* , g* , bd* , btw , pa , tg) = I′.BCorr.to C bd in b* , g* , bd* , (λ x → btw (r x)) , pw-sub pt pa , tagTo tg
    ; from = λ bd* → let (b , g , bd , btw , pb , tg) = I′.BCorr.from C bd* in b , g , bd , (λ x → btw (r x)) , pw-sub pt pb , tagFrom tg }

-- And carrying what more its pairs cut alike, at the same boundaries
-- named otherwise.
module SubX {Row Row′ : Pos → Set} {φ : Pos → Pos} {Puts Puts′ : Pos → Pos → Set} {Bd Bd* Bd′ Bd*′ : Pos → Tag → Set}
  (r : ∀ {k} → Row k → Row′ k) (pt : ∀ {k l} → Puts k l → Puts′ k l)
  (to′ : ∀ {b g} → Bd b g → Bd′ b g) (fr′ : ∀ {b g} → Bd′ b g → Bd b g)
  (to* : ∀ {b g} → Bd* b g → Bd*′ b g) (fr* : ∀ {b g} → Bd*′ b g → Bd* b g) where
  module I  = Inter Row φ Puts Bd′ Bd*′
  module I′ = Inter Row′ φ Puts′ Bd Bd*

  module _ {ℓ : Level} {X : Pos → Pos → Set ℓ} where
    tagTo : ∀ {g g*} → I′.TagToX X g g* → I.TagToX X g g*
    tagTo I′.plain-free         = I.plain-free
    tagTo (I′.both-held btw pw x)  = I.both-held (λ y → btw (r y)) (pw-sub pt pw) x

    tagFrom : ∀ {g g*} → I′.TagFromX X g g* → I.TagFromX X g g*
    tagFrom I′.elab-free        = I.elab-free
    tagFrom (I′.both-held btw pw x) = I.both-held (λ y → btw (r y)) (pw-sub pt pw) x

    restrict : I′.BCorrX X → I.BCorrX X
    restrict C = record
      { to   = λ bd → let (b* , g* , bd* , btw , pa , x , tg) = I′.BCorrX.to C (fr′ bd) in b* , g* , to* bd* , (λ y → btw (r y)) , pw-sub pt pa , x , tagTo tg
      ; from = λ bd* → let (b , g , bd , btw , pb , x , tg) = I′.BCorrX.from C (fr* bd*) in b , g , to′ bd , (λ y → btw (r y)) , pw-sub pt pb , x , tagFrom tg }

------------------------------------------------------------------------
-- At the root: settled together

module Root {A : Set}
  (c : ℕ → EmissionSet A) (d : ℕ → EmissionSet (IE A)) (Bd Bd* : ℕ → Pos → Tag → Set)
  (B : Cuts.Bounded c Bd) (B* : Cuts.Bounded d Bd*)
  (off : ∀ {N k e} → c N k e → Cuts.Off c Bd N k) (off* : ∀ {N k e} → d N k e → Cuts.Off d Bd* N k)
  (R : Cuts.Real c Bd) (R* : Cuts.Real d Bd*)
  (φ : ℕ → Pos → Pos) (Put : ℕ → Pos → Pos → Set) (Late : ℕ → Pos → Set)
  (C : ∀ N → Inter.BCorr (Own (c N) (Late N)) (φ N) (OwnPut (c N) (Put N)) (Bd N) (Bd* N))
  where
  module I (N : ℕ) = Inter (Own (c N) (Late N)) (φ N) (OwnPut (c N) (Put N)) (Bd N) (Bd* N)

  open Settle c d Bd Bd* B B* R R* off off* φ Put Late
    (λ {N} x un nl → I.clear→ N (C N) (_ , x , un , nl))
    (λ {N} x un nl → I.clear← N (C N) (_ , x , un , nl))
    (λ {N} x pl → I.clear-put N (C N) ((_ , x) , pl))
    public using (settle→; settle←; settle-put)

------------------------------------------------------------------------
-- Two spins cut alike

-- Every own row lies before the spin's boundary, on both sides; the
-- environment lies before it as before the spin's subscription.
module SpinPair {X Y : Set} (p p* : Pos) (N : ℕ) (φ : Pos → Pos)
  (Env : Pos → Set) (EnvPut : Pos → Pos → Set)
  (rows* : ∀ {k e} → SpinB.c {X} p N k e → Σ (Ev Y) (SpinB.c {Y} p* N (φ k)))
  (env-at : Btw Env φ p p*) (env-off : ∀ {k} → Env k → ¬ p ⊑ k) (env-off* : ∀ {k} → Env k → ¬ p* ⊑ φ k)
  (put-at : PB EnvPut p p*) (put-off : ∀ {k l} → EnvPut k l → ¬ p ⊑ k)
  (put-at← : PA EnvPut p p*) (put-off* : ∀ {k l} → EnvPut k l → ¬ p* ⊑ l)
  where
  module P = SpinB {X} p
  module E = SpinB {Y} p*

  b b* : Pos
  b  = p ⊕ [ ix (3 + N) ]
  b* = p* ⊕ [ ix (3 + N) ]

  module I = Inter (Own (P.c N) (λ _ → ⊥) ∪ Env) φ ((λ _ _ → ⊥) ∪² EnvPut) (P.Bd N) (E.Bd N)

  before : ∀ {Z} (q : Pos) {k e} → TR {Z} (S (3 + N) q) k e → k ≺ (q ⊕ [ ix (3 + N) ])
  before q x with sp→ x
  ... | i , lt , refl , _ = ix-asc q lt

  between : I.Between b b*
  between (inj₁ (_ , x , _ , _)) = (λ _ → before p* (proj₂ (rows* x))) , (λ _ → before p x)
  between {k} (inj₂ en) =
    (λ lt → proj₁ (off-child {p*} {φ k} (ix (3 + N)) (env-off* en)) (proj₁ (env-at en) (proj₂ (off-child {p} {k} (ix (3 + N)) (env-off en)) lt)))
    , (λ lt → proj₁ (off-child {p} {k} (ix (3 + N)) (env-off en)) (proj₂ (env-at en) (proj₂ (off-child {p*} {φ k} (ix (3 + N)) (env-off* en)) lt)))

  put-before : I.PutBefore b b*
  put-before (inj₁ ())
  put-before {k} {l} (inj₂ x) lt =
    ≺-trans {l} {p*} {b*} (put-at x (proj₂ (off-child {p} {k} (ix (3 + N)) (put-off x)) lt)) (≺-ext p* [])

  put-after : I.PutAfter b b*
  put-after (inj₁ ())
  put-after {k} {l} (inj₂ x) lt =
    ≺-trans {k} {p} {b} (put-at← x (proj₂ (off-child {p*} {l} (ix (3 + N)) (put-off* x)) lt)) (≺-ext p [])

  corr : I.BCorr
  corr = record
    { to   = λ { {g = .free} (refl , refl) → b* , free , (refl , refl) , between , (put-before , put-after) , I.plain-free }
    ; from = λ { {g* = .free} (refl , refl) → b , free , (refl , refl) , between , (put-before , put-after) , I.elab-free } }

------------------------------------------------------------------------
-- A layer wrapping the elaborated side alone

-- The wrapper holds the wrapped boundaries a plain one partners, in place
-- with their tags; it holds no other, save freed; and its rows keep the
-- wrapped rows' order against those boundaries and the connects they
-- wait on.
module Wrap (Row : Pos → Set) (φ φw : Pos → Pos) (Puts Putsw : Pos → Pos → Set) (Bd Bd* Bdw : Pos → Tag → Set)
  (C : Inter.BCorr Row φ Puts Bd Bd*)
  (keeps : ∀ {b b* g g*} → Bd b g → Bd* b* g* → Btw Row φ b b* → Bdw b* g*)
  (only : ∀ {b g} → Bdw b g → Σ Tag λ g₀ → Bd* b g₀ × (g ≡ g₀ ⊎ g ≡ free))
  (moved : ∀ {k b g} → Row k → Bd* b g → (φ k ≺ b → φw k ≺ b) × (φw k ≺ b → φ k ≺ b))
  (moved-q : ∀ {k b q} → Row k → Bd* b (held q) → (φ k ≺ q → φw k ≺ q) × (φw k ≺ q → φ k ≺ q))
  (putw : ∀ {b b* g*} → Bd* b* g* → PW Puts b b* → PW Putsw b b*)
  where
  module I  = Inter Row φ Puts Bd Bd*
  module Iw = Inter Row φw Putsw Bd Bdw
  open Inter.BCorr C

  between-at : ∀ {b b*} → (∀ {k} → Row k → (φ k ≺ b* → φw k ≺ b*) × (φw k ≺ b* → φ k ≺ b*))
             → I.Between b b* → Iw.Between b b*
  between-at mv btw r = (λ lt → proj₁ (mv r) (proj₁ (btw r) lt)) , (λ lt → proj₂ (btw r) (proj₂ (mv r) lt))

  tag→ : ∀ {b* g g*} → Bd* b* g* → I.TagTo g g* → Iw.TagTo g g*
  tag→ _   I.plain-free       = Iw.plain-free
  tag→ bd* (I.both-held btw)  = Iw.both-held (between-at (λ r → moved-q r bd*) btw)

  tag← : ∀ {b* g g* g′} → Bd* b* g* → I.TagFrom g g* → (g′ ≡ g* ⊎ g′ ≡ free) → Iw.TagFrom g g′
  tag← _ _ (inj₂ refl)                     = Iw.elab-free
  tag← _ I.elab-free (inj₁ refl)           = Iw.elab-free
  tag← bd* (I.both-held btw) (inj₁ refl)   = Iw.both-held (between-at (λ r → moved-q r bd*) btw)

  corr : Iw.BCorr
  corr = record
    { to = λ bd → case-to bd
    ; from = λ bdw → case-from bdw }
    where
      case-to : ∀ {b g} → Bd b g → Σ Pos λ b* → Σ Tag λ g* → Bdw b* g* × Iw.Between b b* × Iw.Placed b b* × Iw.TagTo g g*
      case-to bd with to bd
      ... | b* , g* , bd* , btw , pa , tt = b* , g* , keeps bd bd* btw , between-at (λ r → moved r bd*) btw , putw bd* pa , tag→ bd* tt

      case-from : ∀ {b* g′} → Bdw b* g′ → Σ Pos λ b → Σ Tag λ g → Bd b g × Iw.Between b b* × Iw.Placed b b* × Iw.TagFrom g g′
      case-from bdw with only bdw
      ... | g* , bd* , eq with from bd*
      ...   | b , g , bd , btw , pb , tf = b , g , bd , between-at (λ r → moved r bd*) btw , putw bd* pb , tag← bd* tf eq

-- A hot row read past a reader's subscription keeps its order against
-- every position no hot row lies over.
module ReaderMove {X : Set} (s : Pos) (h : EmissionSet X)
  where

  moved : ∀ {y e b} → h y e → ¬ y ⊑ b → (y ≺ b → (y ⊕ [ sub s ]) ≺ b) × ((y ⊕ [ sub s ]) ≺ b → y ≺ b)
  moved {y} {b = b} x ng = (λ lt → past-child (sub s) lt ng) , (λ lt → ≺-trans {y} {y ⊕ [ sub s ]} {b} (≺-ext y []) lt)
