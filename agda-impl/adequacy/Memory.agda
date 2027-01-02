{-# OPTIONS --safe --guardedness #-}

-- MEMORY'S LAWS CAN BE MET, so a theorem for every `Memory` says
-- something.  No memory is given outright: a cell read at a type must be
-- known to hold that type, which Haskell's typing knows and Agda cannot
-- decide.  Where propositions are decided, and functions that agree are
-- equal, a table of what each reference reads is one.  Neither is assumed
-- by any other module.
module adequacy.Memory where

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; suc)
open import Data.Nat.Properties using (<-irrefl)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong)
open import Relation.Nullary using (Dec; yes; no)

open import operation.driver.Scripted using (Memory)

Decided : Set₂
Decided = (P : Set₁) → Dec P

Extensional : Set₂
Extensional = {A : Set₁} {B : A → Set} {f g : (x : A) → B x} → (∀ x → f x ≡ g x) → f ≡ g

-- A reference of any type: its cell, and what it was made with.
private
  Any : Set₁
  Any = Σ Set λ A → ℕ × A

  Table : Set₁
  Table = (r : Any) → proj₁ r

memory : Decided → Extensional → Memory
memory decide ext = record
  { Mem        = ℕ × Table
  ; Ref        = λ A → ℕ × A
  ; blank      = 0 , λ (_ , _ , a) → a
  ; size       = proj₁
  ; at         = proj₁
  ; new        = λ a (n , t) → (n , a) , suc n , put (_ , n , a) a t
  ; read       = λ r (_ , t) → t (_ , r)
  ; write      = λ r a (n , t) → n , put (_ , r) a t
  ; new-at     = λ a m → refl
  ; new-size   = λ a m → refl
  ; new-read   = λ a (n , t) → put-here (_ , n , a) a t
  ; new-else   = λ a (n , t) r lt → put-else (_ , n , a) a t (_ , r) λ { refl → <-irrefl refl lt }
  ; write-size = λ r a m → refl
  ; write-read = λ r a (_ , t) → put-here (_ , r) a t
  ; write-back = λ r (n , t) → cong (n ,_) (ext (put-back (_ , r) t))
  ; write-else = λ r a (_ , t) r′ ne → put-else (_ , r) a t (_ , r′) λ { refl → ne refl }
  }
  where
    put : (r : Any) → proj₁ r → Table → Table
    put r a t q with decide (r ≡ q)
    ... | yes refl = a
    ... | no  _    = t q

    put-here : ∀ r a t → put r a t r ≡ a
    put-here r a t with decide (r ≡ r)
    ... | yes refl = refl
    ... | no ne    = ⊥-elim (ne refl)

    put-else : ∀ r a t q → r ≢ q → put r a t q ≡ t q
    put-else r a t q ne with decide (r ≡ q)
    ... | yes e = ⊥-elim (ne e)
    ... | no _  = refl

    put-back : ∀ r t q → put r (t r) t q ≡ t q
    put-back r t q with decide (r ≡ q)
    ... | yes refl = refl
    ... | no _     = refl
