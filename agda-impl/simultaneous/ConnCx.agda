{-# OPTIONS --safe --guardedness #-}

-- WHAT THE CONNECT IS PROVEN FROM: the program and its scope, the two
-- subscriptions, its source's stream and its body's in the scope the
-- source's hot extends, and the connect aligned and linked there.  One
-- record, for the modules that take it.
module simultaneous.ConnCx where

open import Data.List using (List; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Timeline)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (ext)
open import simultaneous.TablePos using (Ren)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (Out; EnvR; maps; lw; lw*)
open import simultaneous.TableHot using (module ConnEnv)

record ConnCx (Γ : List Set) (A B : Set) : Set₂ where
  no-eta-equality
  field
    {Δ}  : List Set
    n    : ℕ
    s    : Obs Timeline Γ A
    b    : Obs Timeline (A ∷ Γ) B
    ρ    : ℕ → All Table Γ
    ρι   : Ren Γ Δ
    ρ*   : ℕ → All Table Δ
    env  : EnvR ρ ρι ρ*
    p p* : Pos
    a    : Admits (lw env) p
    a*   : Admits (lw* env) p*

  open ConnEnv n s ρ ρι ρ* env p p* a a* using (Src; ρ′; ρ*′; Ψ′; D′; D*′)

  field
    {Sp} : ℕ → Set
    Rs   : Src Sp
    Ob   : Out n b ρ′ (ext ρι) ρ*′ (Ψ′ Rs) Sp D′ D*′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
    al   : Aligned (maps env) ρ Sp p p*
    lk   : LinkedOn (maps env) ρ Sp p p*
