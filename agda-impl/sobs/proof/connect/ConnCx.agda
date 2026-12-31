{-# OPTIONS --safe --guardedness #-}

-- WHAT THE CONNECT IS PROVEN FROM: the program and its scope, what its
-- children elaborate to, whatever that is, the two subscriptions, its source's stream and its body's in the scope the
-- source's hot extends, and the connect aligned and linked there.  One
-- record, for the modules that take it.
module sobs.proof.connect.ConnCx where

open import Data.List using (List; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Timeline)
import quickcheck.Tabled as Tb
open import sobs.implementation.InstEmit using (IE)
open import sobs.implementation.Operators using (ext)
open import library.Listing using (UncutEnv)
open import sobs.proof.common.ElabTab using (Ren)
open import library.TableDen using (Aligned; Admits)
open import library.TableFair using (LinkedOn)
open import sobs.proof.common.TableEnv using (Out; EnvR; maps; lw; lw*)
open import sobs.proof.connect.TableHot using (module ConnEnv)

record ConnCx (Γ : List Set) (A B : Set) : Set₂ where
  no-eta-equality
  field
    {Δ}  : List Set
    n    : ℕ
    s    : Obs Timeline Γ A
    b    : Obs Timeline (A ∷ Γ) B
    ρ    : ℕ → All Tb.Listed Γ
    uρ   : ∀ N → UncutEnv (ρ N)
    ρι   : Ren Γ Δ
    sᵉ   : Obs Timeline Δ (IE A)
    bᵉ   : Obs Timeline (IE A ∷ Δ) (IE B)
    ρ*   : ℕ → All Tb.Listed Δ
    uρ*  : ∀ N → UncutEnv (ρ* N)
    env  : EnvR ρ ρι ρ*
    p p* : Pos
    a    : Admits (lw env) p
    a*   : Admits (lw* env) p*

  open ConnEnv n s ρ uρ ρι sᵉ ρ* uρ* env p p* a a* using (Src; ρ′; uρ′; ρ*′; uρ*′; Ψ′; D′; D*′)

  field
    {Sp} : ℕ → Set
    Rs   : Src Sp
    Ob   : Out n b bᵉ ρ′ uρ′ (ext ρι) ρ*′ uρ*′ (Ψ′ Rs) Sp D′ D*′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
    al   : Aligned (maps env) ρ Sp p p*
    lk   : LinkedOn (maps env) ρ Sp p p*
