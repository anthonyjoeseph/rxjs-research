{-# OPTIONS --safe --guardedness #-}

-- THE RECORD IN EVERY ENVIRONMENT.  `Full n o e`: the program `o` and
-- the InstEmit program `e` correspond wherever both are subscribed alike,
-- whatever their scopes hold.  `Coh`: the map between them is read off the
-- two subscriptions, not the environment.
--
-- Both are of ANY TWO PROGRAMS.  Each former's case (`sobs.proof.assembly.TableFormers`,
-- `sobs.proof.connect.ConnRel`, `sobs.proof.flatMap.LayerRest`) builds one from its children's, and
-- none knows how `e` was made; `sobs.proof.assembly.TableRel` folds the cases
-- over the author's program and its elaboration.
module sobs.proof.common.Full where

open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)

open import Tree using (Obs)
open import denotation.Position using (Pos)
open import denotation.Events using (Timeline)
import quickcheck.Tabled as Tb
open import sobs.implementation.InstEmit using (IE)
open import library.Listing using (UncutEnv)
open import sobs.proof.common.RelRecord using (Same)

open import sobs.proof.common.ElabTab using (Ren; Elabs)
open import library.TableDen using (Admits; Aligned)
open import library.TableFair using (LinkedOn)
open import sobs.proof.common.TableEnv using (EnvEq; EnvR; Out; lw; lw*; maps)

-- Wherever the two are subscribed alike, each admissibly.
Holds : ∀ {Γ Δ A} → ℕ → Obs Timeline Γ A → Obs Timeline Δ (IE A) → (ρ : ℕ → All Tb.Listed Γ) → (∀ N → UncutEnv (ρ N)) → (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ)
      → (∀ N → UncutEnv (ρ* N)) → EnvR ρ ρι ρ* → Set₁
Holds n o e ρ uρ ρι ρ* uρ* env = ∀ p p* → Admits (lw env) p → Admits (lw* env) p* → ∀ {Sp} → Aligned (maps env) ρ Sp p p* → LinkedOn (maps env) ρ Sp p p*
                             → Out n o e ρ uρ ρι ρ* uρ* (maps env) Sp (lw env) (lw* env) p p*

-- In every environment of uncut tables whose hots are related.
Full : ∀ {Γ A} → ℕ → Obs Timeline Γ A → Elabs Γ A → Set₂
Full {Γ} n o e = ∀ (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N))
             → ∀ {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N)) → (env : EnvR ρ ρι ρ*) → Holds n o (e ρι) ρ uρ ρι ρ* uρ* env

-- One row's coherence: the two records' maps and late rows alike.  Named,
-- so a former's proof states it in the spelling `Coh` checks it against.
CohAt : ∀ {Γ A} n (o : Obs Timeline Γ A) {e : Elabs Γ A} → Full n o e → ∀ (ρ : ℕ → All Tb.Listed Γ) uρ {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) uρ*
      → (E E′ : EnvR ρ ρι ρ*) → ∀ p p* (a : Admits (lw E) p) (a′ : Admits (lw E′) p) (a* : Admits (lw* E) p*) (a*′ : Admits (lw* E′) p*)
      → ∀ {Sp Sp′} → Aligned (maps E) ρ Sp p p* → Aligned (maps E′) ρ Sp′ p p* → LinkedOn (maps E) ρ Sp p p* → LinkedOn (maps E′) ρ Sp′ p p* → ℕ → Pos → Set
CohAt n o F ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ al al′ lk lk′ N y =
  Same (Out.rel (F ρ uρ ρι ρ* uρ* E p p* a a* al lk)) (Out.rel (F ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) N y

-- THE MAP IS THE SUBSCRIPTIONS': a record's map and its late rows are
-- had from its subscriptions and its environment's maps, never from how
-- either is admitted.  A flatMap's lane is related at each cut from that cut's
-- row, so two cuts' records of one lane are two records, which only
-- this relates.
Coh : ∀ {Γ A} n (o : Obs Timeline Γ A) {e : Elabs Γ A} → Full n o e → Set₂
Coh {Γ} n o F = ∀ (ρ : ℕ → All Tb.Listed Γ) uρ {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) uρ* (E E′ : EnvR ρ ρι ρ*) → EnvEq E E′
              → ∀ p p* (a : Admits (lw E) p) (a′ : Admits (lw E′) p) (a* : Admits (lw* E) p*) (a*′ : Admits (lw* E′) p*)
                  {Sp Sp′} (al : Aligned (maps E) ρ Sp p p*) (al′ : Aligned (maps E′) ρ Sp′ p p*) (lk : LinkedOn (maps E) ρ Sp p p*) (lk′ : LinkedOn (maps E′) ρ Sp′ p p*) N y
              → CohAt n o F ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ al al′ lk lk′ N y
