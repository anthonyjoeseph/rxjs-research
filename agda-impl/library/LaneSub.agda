{-# OPTIONS --safe --guardedness #-}

-- TWO LANES UNDER ONE ROW are ordered as their readers are; and whether a
-- row lies in a reader's lane is decided.
module library.LaneSub where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Bool using (T?)
open import Data.Bool.Properties using (T-≡)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _,_)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Function using (Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import denotation.EmissionSet using (_≺_)
open import denotation.Events using (<ᵖ-part)
open import denotation.Laws.Modulus using (≺-absurd; ≺-irrefl; ≼-or-≻; ≼-split)
open import denotation.Laws.Worlds using (_⊑_; ⊑-inside; inside-⊑; ⊑-refl; ⊕-cancelˡ)
open import denotation.Position using (Pos; Label; ix; sub; last; shut; inside; _⊕_)
import quickcheck.Tabled as Tb
open import library.PosDown using (two-off)
open import library.Readings using (inst-⊕)
open import library.TableDen using (Maps)
open import library.TableFair using (Clears; Fair; fair)
open import library.TablePos using (Twin; _⊕ˡ_; twin-ext; ⊕ˡ-⊕)

------------------------------------------------------------------------
-- Two lanes under one row

InLane : Pos → Pos → Set
InLane h u = Σ Pos λ v → Σ (List Label) λ ys → u ≡ h ⊕ˡ (sub v ∷ ys)

lane? : ∀ h u → Dec (InLane h u)
lane? h u with T? (inside h u)
... | no ni = no λ (v , ys , e) → ni (⊑-inside (sub v ∷ ys , trans e (⊕ˡ-⊕ h (sub v ∷ ys))))
... | yes i with inside-⊑ h u i
...   | [] , refl         = no λ (v , ys , e) → nil (⊕-cancelˡ h [] (sub v ∷ ys) (trans e (⊕ˡ-⊕ h (sub v ∷ ys))))
  where
    nil : ∀ {v ys} → ¬ [] ≡ sub v ∷ ys
    nil ()
...   | sub v ∷ ys , refl = yes (v , ys , sym (⊕ˡ-⊕ h (sub v ∷ ys)))
...   | ix n ∷ ys , refl  = no λ (v , ys′ , e) → off (⊕-cancelˡ h (ix n ∷ ys) (sub v ∷ ys′) (trans e (⊕ˡ-⊕ h (sub v ∷ ys′))))
  where
    off : ∀ {v ys′} → ¬ ix n ∷ ys ≡ sub v ∷ ys′
    off ()
...   | last ∷ ys , refl  = no λ (v , ys′ , e) → off (⊕-cancelˡ h (last ∷ ys) (sub v ∷ ys′) (trans e (⊕ˡ-⊕ h (sub v ∷ ys′))))
  where
    off : ∀ {v ys′} → ¬ last ∷ ys ≡ sub v ∷ ys′
    off ()
...   | shut k r ∷ ys , refl = no λ (v , ys′ , e) → off (⊕-cancelˡ h (shut k r ∷ ys) (sub v ∷ ys′) (trans e (⊕ˡ-⊕ h (sub v ∷ ys′))))
  where
    off : ∀ {v ys′} → ¬ shut k r ∷ ys ≡ sub v ∷ ys′
    off ()

-- Two readers' lanes under one row are ordered as the readers are.
sub-lt : ∀ h {x q} → x ≺ q → (h ⊕ [ sub x ]) ≺ (h ⊕ [ sub q ])
sub-lt h lt = Equivalence.from T-≡ (<ᵖ-part h [] [] (Equivalence.to T-≡ lt))

sub-gt : ∀ h {x q} → (h ⊕ [ sub x ]) ≺ (h ⊕ [ sub q ]) → x ≺ q
sub-gt h {x} {q} lt with ≼-or-≻ q x
... | inj₂ h′ = h′
... | inj₁ le with ≼-split {q} {x} le
...   | inj₁ qx   = ⊥-elim (≺-absurd {h ⊕ [ sub x ]} {h ⊕ [ sub q ]} lt (sub-lt h qx))
...   | inj₂ refl = ⊥-elim (≺-irrefl {h ⊕ [ sub x ]} lt)

sub-twin : ∀ h h* {x x* q q*} ys ys* zs zs* → Twin x x* q q*
         → Twin (h ⊕ˡ (sub x ∷ ys)) (h* ⊕ˡ (sub x* ∷ ys*)) (h ⊕ˡ (sub q ∷ zs)) (h* ⊕ˡ (sub q* ∷ zs*))
sub-twin h h* {x} {x*} {q} {q*} ys ys* zs zs* (o , _ , a , b , c , d) = twin-ext ys ys* zs zs*
  ( mk⇔ (λ lt → sub-lt h* (Equivalence.to o (sub-gt h lt))) (λ lt → sub-lt h (Equivalence.from o (sub-gt h* lt)))
  , mk⇔ (λ _ → trans (inst-⊕ h* _) (sym (inst-⊕ h* _))) (λ _ → trans (inst-⊕ h _) (sym (inst-⊕ h _)))
  , off h a , off h b , off h* c , off h* d )
  where
    off : ∀ g {y z} → ¬ y ⊑ z → ¬ (g ⊕ [ sub y ]) ⊑ (g ⊕ [ sub z ])
    off g {y} ne = two-off g (λ { refl → ne (⊑-refl y) })

------------------------------------------------------------------------
-- A reader's rows

fair-clears : ∀ {Γ} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {N p p* b u u*} → Fair Ψ ρ N p p* b u u* → Clears Ψ ρ N b u u*
fair-clears (fair _ _ cl _ _ _) = cl
