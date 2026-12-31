{-# OPTIONS --safe --guardedness #-}

-- A SUBTERM'S CUTS CORRESPOND (`Rel`): at every cut the record speaks for,
-- the plain table and the elaborated one correspond
-- (`simultaneous.TableCorr.Corr`) and so do their boundaries, and the map
-- between them is one map across cuts (`Stable`, `Same`).
module simultaneous.RelRecord where

open import Data.List using (_∷_)
open import Data.Bool using (T)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]) renaming (map₁ to ⊎-map₁)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; inside; _⊕_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Ev; pin; Unpinned; EmissionSet; _≺_; _≼_)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (module Elaborate)

open import library.Horizon using (Tag; module Cuts)
open import library.HorizonCorr using (module Inter; Own; OwnPut)
open import library.HorizonConn using (Mark)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans)
open import denotation.Laws.Modulus using (upto; ≼-refl)
open import library.TableKit using (Got; TR)
open import simultaneous.Matched using (M)

open Elaborate {C = Timeline} ending using (IE)
open import simultaneous.TableCorr using (Corr)
open import library.OkAt using (OkAt)

-- A PIN SETTLES WITH ITS CONNECT: a deeper cut's pin whose elaborated pin's
-- connect lies before a shallower cut's elaborated hangs, and the pin
-- before those the connect holds, is a pin of the shallower cut, placed
-- there too, where the pin's own connect lies before its plain hangs.
-- That last is no corollary: a pin whose connect the shallower cut leaves
-- open sits on an elaborated pin settled there.
PinPull : ∀ {A : Set} (Sp : ℕ → Set) (P : ℕ → EmissionSet A) (Q : ℕ → EmissionSet (IE A)) (Put : ℕ → Pos → Pos → Set) (Bd Bd* : ℕ → Pos → Tag → Set) → Set
PinPull Sp P Q Put Bd Bd* =
  ∀ {N N′ k r l r*} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → P N′ k (pin r) → Put N′ k l → Q N′ l (pin r*)
  → Cuts.Clear P Bd N r → Cuts.Clear Q Bd* N r* → Cuts.HeldClear Q Bd* N r* l → P N k (pin r) × Put N k l

-- THE TWO SIDES ACROSS CUTS.  A row is cut-independent before the
-- elaborated hangs: a deeper cut's own row whose image lies before a
-- shallower cut's elaborated hangs is a row of the shallower cut, own
-- there and on the same image (`pull`); a placed row whose placement lies
-- before them is one of the shallower cut, placed there too, and late
-- there where it was (`put-pull`).  No plain hang is mentioned: that the
-- row lies before those is one cut's correspondence (`rel-pull`).
record Stable {A : Set} (Sp : ℕ → Set) (P : ℕ → EmissionSet A) (Q : ℕ → EmissionSet (IE A)) (φ : ℕ → Pos → Pos)
  (Put : ℕ → Pos → Pos → Set) (Late : ℕ → Pos → Set) (Bd Bd* : ℕ → Pos → Tag → Set) : Set where
  field
    pull     : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → P N′ k e → Unpinned e → ¬ Late N′ k
             → Cuts.Clear Q Bd* N (φ N′ k) → P N k e × ¬ Late N k × φ N k ≡ φ N′ k
    put-pull : ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → P N′ k e → Put N′ k l → Cuts.Clear Q Bd* N l
             → Σ (Ev A) (P N k) × Put N k l × (Late N′ k → Late N k)

    pin-pull : PinPull Sp P Q Put Bd Bd*

-- WHAT EVERY TABLE OF CUTS OWES, on either side alone: it stops at its
-- boundaries (`Bd`), past which a deeper cut may differ and before which
-- none does (`library.Horizon.Cuts.Bounded`), and it is a run's:
-- there is one, of one event per position, none under another's, a pin
-- inside its connect, every row and every pin's connect at or past the
-- subscription.  Every program's tables do
-- (`simultaneous.TableSide.tab-side`), so no former proves it of its own.
record Side {X : Set} (P : ℕ → Maybe (Tb.Listed X)) (Bd : ℕ → Pos → Tag → Set) (s : Pos) : Set where
  field
    bounded   : Cuts.Bounded (λ N → TR (P N)) Bd
    func      : ∀ {N y e e′} → TR (P N) y e → TR (P N) y e′ → e ≡ e′
    flat      : ∀ {N y e l ys e′} → TR (P N) y e → TR (P N) (y ⊕ (l ∷ ys)) e′ → ⊥
    pin-in    : ∀ {N l r} → TR (P N) l (pin r) → T (inside r l)
    got       : ∀ N → Got (P N)
    after     : ∀ {N k e} → TR (P N) k e → s ≼ k
    pin-after : ∀ {N l r} → TR (P N) l (pin r) → s ≼ r

-- A SUBTERM'S CUTS CORRESPOND, each along its own map and late
-- placement, read off the two families of tables, each table a run's
-- (`side`, `side*`), every image at or past the subscription.
--
-- WHERE EACH CUT HANGS is the index (`H`, `H*`): the plain and the
-- elaborated boundaries correspond at each cut, the same rows before
-- each (`bcorr`).  Two cuts agree up to a row because no boundary lies
-- before it: the subterm never decides where a hang is, only that the
-- two sides hang alike, a row imaged alike across cuts before the
-- elaborated hangs (`stable`).
--
-- LATE ROWS (`Late`) have no image: the order facts are over the rest.
record Rel {A : Set} (Sp : ℕ → Set) (P : ℕ → Maybe (Tb.Listed A)) (Q : ℕ → Maybe (Tb.Listed (IE A))) (H H* : ℕ → Pos → Tag → Set) (s s* : Pos) : Set₁ where
  field
    φ       : ℕ → Pos → Pos
    Put     : ℕ → Pos → Pos → Set
    Late    : ℕ → Pos → Set
    Hd      : ℕ → Pos → Set
    side    : Side P H s
    side*   : Side Q H* s*
    corr    : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr s s* (φ N) (Put N) (Late N) (Hd N) (TR (P N)) (TR (Q N))
    bcorr   : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (P N)) (Late N)) (φ N) (OwnPut (TR (P N)) (Put N)) (H N) (H* N)
    stable  : Stable Sp (λ N → TR (P N)) (λ N → TR (Q N)) φ Put Late H H*
    after-φ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → Unpinned e → ¬ Late N k → s* ≼ φ N k

  -- The hangs, by name.
  Bd Bd* : ℕ → Pos → Tag → Set
  Bd  = H
  Bd* = H*

  open Side side public
  open Side side* public renaming (bounded to bounded*; func to func*; flat to flat*; pin-in to pin-in*; got to got*; after to after*; pin-after to pin-after*)

-- NO OWN ROW'S IMAGE LIES OVER AN ELABORATED BOUNDARY: it is a row.
off* : ∀ {A Sp P Q H H* s s*} (R : Rel {A} Sp P Q H H* s s*) {N k b g} ⦃ _ : OkAt Sp N ⦄ → Own (TR (P N)) (Rel.Late R N) k → Rel.Bd* R N b g → ¬ Rel.φ R N k ⊑ b
off* R {N} (e , x , un , nl) bd with Corr.row→ (Rel.corr R N) x un
... | inj₁ ((_ , y , _) , _)        = Cuts.Bounded.gap (Rel.bounded* R) bd y
... | inj₂ (_ , lt , _)             = ⊥-elim (nl lt)

-- Nor over a connect a boundary waits on, which lies under it.
off*-mark : ∀ {A Sp P Q H H* s s*} (R : Rel {A} Sp P Q H H* s s*) {N k z*} ⦃ _ : OkAt Sp N ⦄ → Own (TR (P N)) (Rel.Late R N) k → Mark (Rel.Bd* R N) z* → ¬ Rel.φ R N k ⊑ z*
off*-mark R o (_ , _ , bd , inj₁ refl) = off* R o bd
off*-mark R o (_ , _ , bd , inj₂ refl) h = off* R o bd (⊑-trans h (Cuts.Bounded.held-under (Rel.bounded* R) bd))

-- A DEEPER CUT'S ROW BEFORE THE ELABORATED HANGS IS THE SHALLOWER'S, own
-- there and imaged alike, so before the plain hangs too.
rel-pull : ∀ {A Sp P Q H H* s s*} (R : Rel {A} Sp P Q H H* s s*) {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P N′) k e → Unpinned e → ¬ Rel.Late R N′ k
         → Cuts.Clear (λ M → TR (Q M)) (Rel.Bd* R) N (Rel.φ R N′ k)
         → TR (P N) k e × ¬ Rel.Late R N k × Rel.φ R N k ≡ Rel.φ R N′ k × Cuts.Clear (λ M → TR (P M)) (Rel.Bd R) N k
rel-pull R {N} {k = k} {e} le x un nl cl* =
  let (x₀ , nl₀ , eq) = Stable.pull (Rel.stable R) le x un nl cl*
  in x₀ , nl₀ , eq , Inter.clear← _ (Rel.φ R N) _ _ _ (Rel.bcorr R N) {k} (e , x₀ , un , nl₀) (λ {b} bd* → subst (_≺ b) (sym eq) (cl* bd*))

-- And a deeper cut's placed row, placed before them.
rel-put-pull : ∀ {A Sp P Q H H* s s*} (R : Rel {A} Sp P Q H H* s s*) {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P N′) k e → Rel.Put R N′ k l
             → Cuts.Clear (λ M → TR (Q M)) (Rel.Bd* R) N l
             → TR (P N) k e × Rel.Put R N k l × Cuts.Clear (λ M → TR (P M)) (Rel.Bd R) N k × (Rel.Late R N′ k → Rel.Late R N k)
rel-put-pull R {N} {N′} {k} {e} le x pl cl* = proj₂ (upto (Cuts.Bounded.fwd (Rel.bounded R) {N} {k} cl le) {k} {e} (≼-refl {k})) x , proj₁ (proj₂ st) , cl , proj₂ (proj₂ st)
  where
    st = Stable.put-pull (Rel.stable R) le x pl cl*
    cl = Inter.clear-put← _ (Rel.φ R N) _ _ _ (Rel.bcorr R N) {k} (proj₁ st , proj₁ (proj₂ st)) cl*

-- STABLE BY CONSTRUCTION: a table holding a child's rows and pins where
-- the child holds them, imaged and placed as the child images and places
-- them, its elaborated hangs the child's and more, is stable as the child
-- is.  Every operator that only rewrites its rows' values is one.
module _ {A B : Set} {Sp : ℕ → Set} {P Q H H* s s*} (R : Rel {A} Sp P Q H H* s s*) {P′ : ℕ → EmissionSet B} {Q′ : ℕ → EmissionSet (IE B)} {H*′ : ℕ → Pos → Tag → Set} where
  stable-over : Cuts.Bounded P′ H → (∀ {N b g} → H* N b g → H*′ N b g)
              → (∀ {N k e} → P′ N k e → Σ (Ev A) λ e₀ → TR (P N) k e₀ × (Unpinned e → Unpinned e₀))
              → (∀ {N k r} → P′ N k (pin r) → TR (P N) k (pin r)) → (∀ {N k r} → TR (P N) k (pin r) → P′ N k (pin r))
              → (∀ {N k r l r*} → P′ N k (pin r) → Rel.Put R N k l → Q′ N l (pin r*) → TR (Q N) l (pin r*))
              → Stable Sp P′ Q′ (Rel.φ R) (Rel.Put R) (Rel.Late R) H H*′
  stable-over B hang* row pin← pin→ pin*← = record
    { pull = λ {N} {N′} {k} le x un nl cl* →
        let (_ , x₀ , u₀) = row x ; (_ , nl₀ , eq , cl) = rel-pull R le x₀ (u₀ un) nl (λ bd → cl* (hang* bd))
        in keep le cl x , nl₀ , eq
    ; put-pull = λ {N} {N′} {k} {e} {l} le x pl cl* →
        let (_ , x₀ , _) = row x ; (_ , pl₀ , cl , lt) = rel-put-pull R {l = l} le x₀ pl (λ bd → cl* (hang* bd))
        in (_ , keep le cl x) , pl₀ , lt
    ; pin-pull = λ le x pl y cl cl* hc* →
        let (x₀ , pl₀) = Stable.pin-pull (Rel.stable R) le (pin← x) pl (pin*← x pl y) cl (λ bd → cl* (hang* bd)) (λ bd → hc* (hang* bd))
        in pin→ x₀ , pl₀ }
    where
      keep : ∀ {N N′ k e} → N ≤ N′ → Cuts.Clear P′ H N k → P′ N′ k e → P′ N k e
      keep {N} {k = k} le cl = proj₂ (upto (Cuts.Bounded.fwd B {N} {k} cl le) (≼-refl {k}))

-- Two records of one stream alike at a row: one image, late in both or
-- in neither, and placed in the second wherever it is placed in the first.
record Same {A} {Sp Sp′ : ℕ → Set} {P P′ : ℕ → Maybe (Tb.Listed A)} {Q Q′ : ℕ → Maybe (Tb.Listed (IE A))} {H H′ H* H*′ : ℕ → Pos → Tag → Set} {s s′ s* s*′} (R : Rel Sp P Q H H* s s*) (R′ : Rel Sp′ P′ Q′ H′ H*′ s′ s*′) (N : ℕ) (y : Pos) : Set where
  constructor same
  field
    φ≡  : Rel.φ R N y ≡ Rel.φ R′ N y
    nl→ : ¬ Rel.Late R N y → ¬ Rel.Late R′ N y
    lt→ : Rel.Late R N y → Rel.Late R′ N y
    put→ : ∀ {l} → Rel.Put R N y l → Rel.Put R′ N y l
open Same public

-- Alike records compose, over three subscriptions of one stream.
same-trans : ∀ {A} {Sp₁ Sp₂ Sp₃ : ℕ → Set} {P₁ P₂ P₃ : ℕ → Maybe (Tb.Listed A)} {Q₁ Q₂ Q₃ : ℕ → Maybe (Tb.Listed (IE A))}
             {H₁ H₂ H₃ J₁ J₂ J₃ : ℕ → Pos → Tag → Set} {s₁ s₂ s₃ s₁* s₂* s₃*}
             {R₁ : Rel Sp₁ P₁ Q₁ H₁ J₁ s₁ s₁*} {R₂ : Rel Sp₂ P₂ Q₂ H₂ J₂ s₂ s₂*} {R₃ : Rel Sp₃ P₃ Q₃ H₃ J₃ s₃ s₃*} {N y}
           → Same R₁ R₂ N y → Same R₂ R₃ N y → Same R₁ R₃ N y
same-trans a b = same (trans (φ≡ a) (φ≡ b)) (λ nl → nl→ b (nl→ a nl)) (λ l → lt→ b (lt→ a l)) (λ pl → put→ b (put→ a pl))
