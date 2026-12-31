{-# OPTIONS --safe --guardedness #-}

-- A TABLE'S SCAN (`Scanned`): a scan row stands on a row of its source at
-- its own position (`row-of`, `row-to`), a value showing the fold of the
-- values at or before it (`scan-of`, `scan-src`), and its cuts are bounded
-- where its source's are (`scan-bounded`).
module library.ScanRows where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_; find; lose)
open import Data.List.Relation.Unary.Any using (any?; here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import denotation.Position using (Pos; _≟ᵖ_; _<ᵖ_)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; _≺_; module Scan)
open import denotation.Laws.Fold using (Latest)
open import denotation.Laws.Modulus using (few-ind; ≼-refl; ≺→≼; ≼-trans; ≼-or-≻)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows; bind; scanRows)
open import quickcheck.Tabled.Exact.Scan using (module ScanX)
open import library.TableKit using (keys; in-keys)
open import library.TableKit using (TR; ev)
open import library.TakeRows using (ex-just)
open import library.Horizon using (Tag; module Cuts; bounded-≃)
open import library.Listing using (Uncut)
open import library.ListTR using (self-exact)
open import quickcheck.Tabled.Exact.Scan using (scan-exact)
open import quickcheck.Tabled.Exact.Base using (sound; complete)
open import denotation.Laws using (scan-ag)

open Scan using (Acc; acc₀; acc; ScanT; sval; sstep; spin; send)

------------------------------------------------------------------------
-- A table's scan

Scanned : ∀ {X B : Set} → (B → X → B) → B → Maybe (Tb.Listed X) → Maybe (Tb.Listed B)
Scanned f z m = bind m λ l → just (scanRows f z l)

-- A table there, uncut.
Whole : ∀ {X : Set} → Maybe (Tb.Listed X) → Set
Whole {X} m = Σ (Tb.Listed X) λ L → m ≡ just L × Uncut L

-- An uncut table's scan holds its rows' scan.
scan-of : ∀ {X Y : Set} (f : Y → X → Y) (z : Y) {m : Maybe (Tb.Listed X)} → Whole m → ∀ {y e}
        → (TR (Scanned f z m) y e → ScanT f z (TR m) y e) × (ScanT f z (TR m) y e → TR (Scanned f z m) y e)
scan-of f z (L , refl , u) = (λ { (_ , refl , r) → sound ex r }) , (λ sc → _ , refl , complete ex sc)
  where ex = scan-exact f z L (self-exact refl) u

-- A scan row stands on a row of its child, at its own position.
scan-src : ∀ {X Y : Set} {f : Y → X → Y} {z : Y} {t : EmissionSet X} {y e} → ScanT f z t y e → Σ (Ev X) (t y)
scan-src (sval (acc₀ x _))   = _ , x
scan-src (sval (acc _ x _ _)) = _ , x
scan-src (sstep x)           = _ , x
scan-src (spin x)            = _ , x
scan-src (send x)            = _ , x

-- A SCAN KEEPS ITS CHILD'S HANGS: a scan neither adds nor removes a
-- position, and folds each value from the rows before it (`scan-ag`), so
-- the child's boundaries bound the scanned cuts.  Uncut: a fold runs in
-- list order, so two tables holding one set of rows in two orders scan
-- apart.
scan-bounded : ∀ {X Y : Set} (f : Y → X → Y) (z : Y) (P : ℕ → Maybe (Tb.Listed X)) → (∀ N → Whole (P N)) → {Bd : ℕ → Pos → Tag → Set}
             → Cuts.Bounded (λ N → TR (P N)) Bd → Cuts.Bounded (λ N → TR (Scanned f z (P N))) Bd
scan-bounded {X} f z P uP {Bd} B = bounded-≃ (λ {N} → proj₂ (scan-of f z (uP N))) (λ {N} → proj₁ (scan-of f z (uP N))) SB
  where
    module B = Cuts.Bounded B

    SB : Cuts.Bounded (λ N → ScanT f z (TR (P N))) Bd
    SB = record
      { gap = λ bd sc → B.gap bd (proj₂ (scan-src sc)) ; held-in = B.held-in ; held-under = B.held-under
      ; fwd = λ {N} {k} cl le → scan-ag f z (B.fwd {N} {k} cl le)
      ; fwd-pin = λ {N} {q} {k} cl hc {N′} le {y} yk →
          (λ { (spin x) → spin (proj₁ (B.fwd-pin {N} {q} {k} cl hc le yk) x) })
        , (λ { (spin x) → spin (proj₂ (B.fwd-pin {N} {q} {k} cl hc le yk) x) }) }

-- The latest position before `w` among `ks` where a decidable `V` holds.
latest? : ∀ (V : Pos → Set) → (∀ k → Dec (V k)) → ∀ w ks → Latest V w ks
latest? V V? w []       = inj₁ λ ()
latest? V V? w (k ∷ ks) with latest? V V? w ks | V? k | T? (k <ᵖ w)
... | inj₁ none | no ¬v | _ = inj₁ λ { {_} (here refl) vk _ → ¬v vk ; {_} (there m) → none m }
... | inj₁ none | yes _ | no ¬kw = inj₁ λ { {_} (here refl) _ kw → ¬kw kw ; {_} (there m) → none m }
... | inj₁ none | yes vk | yes kw =
  inj₂ (k , vk , kw , λ { {_} (here refl) _ _ → ≼-refl {k} ; {_} (there m) vk′ k′w → ⊥-elim (none m vk′ k′w) })
... | inj₂ (v , vv , vw , mx) | no ¬v | _ = inj₂ (v , vv , vw , λ { {_} (here refl) vk _ → ⊥-elim (¬v vk) ; {_} (there m) → mx m })
... | inj₂ (v , vv , vw , mx) | yes _ | no ¬kw = inj₂ (v , vv , vw , λ { {_} (here refl) _ kw → ⊥-elim (¬kw kw) ; {_} (there m) → mx m })
... | inj₂ (v , vv , vw , mx) | yes vk | yes kw with ≼-or-≻ v k
...   | inj₁ vk≼ = inj₂ (k , vk , kw , λ { {_} (here refl) _ _ → ≼-refl {k} ; {k′} (there m) vk′ k′w → ≼-trans {k′} {v} {k} (mx m vk′ k′w) vk≼ })
...   | inj₂ kv  = inj₂ (v , vv , vw , λ { {_} (here refl) _ _ → ≺→≼ {k} {v} kv ; {_} (there m) → mx m })

module _ {X B : Set} (f : B → X → B) (z : B) where
  tr-scan→ : ∀ (m : Maybe (Tb.Listed X)) {k e} → TR (Scanned f z m) k e → ScanT f z (TR m) k e
  tr-scan→ nothing (_ , () , _)
  tr-scan→ (just L) (_ , refl , r) = ScanX.sound-s f z (TR (just L)) L (ex-just L) r

  tr-scan← : ∀ (m : Maybe (Tb.Listed X)) {k e} → ScanT f z (TR m) k e → TR (Scanned f z m) k e
  tr-scan← nothing (sval (acc₀ (_ , () , _) _))
  tr-scan← nothing (sval (acc _ (_ , () , _) _ _))
  tr-scan← nothing (sstep (_ , () , _))
  tr-scan← nothing (spin (_ , () , _))
  tr-scan← nothing (send (_ , () , _))
  tr-scan← (just L) s = scanRows f z L , refl , ScanX.complete-s f z (TR (just L)) L (ex-just L) s

  -- Whether a table holds a value at `k`.
  val? : ∀ (m : Maybe (Tb.Listed X)) k → Dec (Σ X λ a → TR m k (out a))
  val? nothing k = no λ { (_ , _ , () , _) }
  val? (just L) k with any? isval (rows L)
    where
      isval : ∀ (r : Pos × Ev X) → Dec (Σ X λ a → r ≡ (k , out a))
      isval (k′ , out a) with k′ ≟ᵖ k
      ... | yes refl = yes (a , refl)
      ... | no n     = no λ { (_ , refl) → n refl }
      isval (k′ , skip)  = no λ { (_ , ()) }
      isval (k′ , end)   = no λ { (_ , ()) }
      isval (k′ , pin _) = no λ { (_ , ()) }
  ... | yes h with find h
  ...   | _ , mem , (a , refl) = yes (a , L , refl , mem)
  val? (just L) k | no n = no λ { (a , _ , refl , mem) → n (lose mem (a , refl)) }

  -- EVERY VALUE OF A TABLE HAS A FOLD, from the latest value before it.
  fold? : ∀ (m : Maybe (Tb.Listed X)) {w a} → TR m w (out a) → Σ B (Acc f z (TR m) w)
  fold? m {w} = few-ind (λ w → ∀ {a} → TR m w (out a) → Σ B (Acc f z (TR m) w)) step (keys m , λ x _ → in-keys x)
    where
      step : ∀ {w} → Σ (List Pos) (λ ks → ∀ {k e′} → TR m k e′ → k ≺ w → k ∈ ks)
           → (∀ {v e} → TR m v e → v ≺ w → ∀ {a} → TR m v (out a) → Σ B (Acc f z (TR m) v))
           → ∀ {a} → TR m w (out a) → Σ B (Acc f z (TR m) w)
      step {w} (ks , h) ih {a} x with latest? (λ k → Σ X λ a → TR m k (out a)) (val? m) w ks
      ... | inj₁ none = f z a , acc₀ x (λ y kw → none (h y kw) (_ , y) kw)
      ... | inj₂ (v , (_ , xv) , vw , mx) =
        let (b , av) = ih xv vw xv in f b a , acc av x vw (λ y vk kw → mx (h y kw) (_ , y) kw vk)

  -- A scan's row is its child's row at the same position, of the same
  -- constructor; every child row is scanned.
  row-of : ∀ {t : EmissionSet X} {k e} → ScanT f z t k e → Σ (Ev X) (t k)
  row-of (sval (acc₀ x _))    = _ , x
  row-of (sval (acc _ x _ _)) = _ , x
  row-of (sstep x)            = _ , x
  row-of (spin x)             = _ , x
  row-of (send x)             = _ , x

  row-to : ∀ (m : Maybe (Tb.Listed X)) {k e₀} → TR m k e₀ → Σ (Ev B) λ e → ScanT f z (TR m) k e × ev (λ _ → tt) e ≡ ev (λ _ → tt) e₀
  row-to m {e₀ = out a} x = let (b , ac) = fold? m x in out b , sval ac , refl
  row-to m {e₀ = skip}  x = skip , sstep x , refl
  row-to m {e₀ = end}   x = end , send x , refl
  row-to m {e₀ = pin r} x = pin r , spin x , refl

  sval-inv : ∀ {t : EmissionSet X} {k b} → ScanT f z t k (out b) → Acc f z t k b
  sval-inv (sval ac) = ac
