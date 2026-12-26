{-# OPTIONS --safe --guardedness #-}

-- A BOUNDED MERGE'S CUTS, AS ONE RECORD (`Cc`): the outer's and the
-- lanes', their boundaries, the scope they are subscribed in, and what
-- `simultaneous.HorizonCc.CcB` asks of them; and a tree's (`cc-tree`).
module simultaneous.TreeCc where

open import Data.Bool using (Bool; T)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (proj₂)
open import Data.List using ([_])
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; ix; _⊕_; inside)
open import denotation.EmissionSet using (out; pin; EmissionSet; _≼_; Reach; module Bounded)
open import denotation.Laws.Worlds using (Hots; _⊑_; Ok; InvAt; W⁼)
import denotation.Laws.Join as LJ
open import simultaneous.Horizon using (Tag; module Cuts)
open import simultaneous.Placed using (module Placing)
open import simultaneous.HorizonTree using (Cut; bdM; EnvB)
open import simultaneous.TreeBounded using (tree-bounded; tree-placed; env-lead)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableDen using (DenOf; Admits; den; dbd; admits-at; tab-at; tab-inv; den-ex; den-ok; admits-row)
open import simultaneous.ListTR using (ent)
open import simultaneous.TablePos using (pin-after-ok; pin-ok)
open import denotation.Events using (Timeline)
open import Tree using (Obs)
open import Data.List.Relation.Unary.All using (All)
import denotation.Laws.Connect as Cn
import quickcheck.Tabled as Tb

record Cc (A B : Set) : Set₁ where
  no-eta-equality
  field
    m : ℕ
    o : ℕ → EmissionSet A
    Bdo : ℕ → Pos → Tag → Set
    Bo : Cuts.Bounded o Bdo
    L : A → Pos → ℕ → EmissionSet B
    BdL : A → Pos → ℕ → Pos → Tag → Set
    Adm : Pos → Set
    BL : ∀ {a s} → Adm s → Cuts.Bounded (L a s) (BdL a s)
    reach : ∀ {N a s y e} → L a s N y e → Reach (L a s N) y e
    pin-after : ∀ {N a s y r} → L a s N y (pin r) → s ≼ r
    pin-in : ∀ {N a s y r} → L a s N y (pin r) → T (inside r y)
    H : ℕ → Pos → Set
    Env : ℕ → Pos → Tag → Set
    p : Pos
    ok : ∀ N → Ok (H N) p
    io : ∀ N → InvAt (H N) p (o N)
    li : ∀ N a s → Ok (H N) s → InvAt (H N) s (L a s N)
    adm-row : ∀ {N q a} → o N q (out a) → Adm (q ⊕ [ ix 1 ])
    adm-end : ∀ {N a s c e} → Adm s → L a s N c e → Adm (c ⊕ [ ix 1 ])
    po : Placing.Placed H Env p o Bdo
    pl : ∀ {a s} → Adm s → Placing.Placed H Env s (L a s) (BdL a s)
    el : ∀ {N b g} → Env N b g → ∀ {w} → W⁼ (H N) p w → ¬ w ⊑ b

cc-tree : (t : Bool) → ∀ {Γ A B} n k (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ)
        → ∀ p → Admits D p → Cc A B
cc-tree t n k f s ρ uρ D p a = record
  { m = k ; o = Cut n s ρ p ; Bdo = bdM t n s ρ uρ (dbd D) p ; Bo = tree-bounded t n s ρ uρ D p a
  ; L = λ v q → Cut n (f v) ρ q ; BdL = λ v q → bdM t n (f v) ρ uρ (dbd D) q ; Adm = Admits D
  ; BL = λ {v} {q} ad → tree-bounded t n (f v) ρ uρ D q ad
  ; reach = λ {N} {v} {q} x → proj₂ (ent (3 + N) n (f v) (uρ N) q x)
  ; pin-after = λ {N} {v} {q} l → pin-after-ok (3 + N) n (f v) (uρ N) q l
  ; pin-in = λ {N} {v} {q} l → pin-ok (3 + N) n (f v) (uρ N) q l
  ; H = λ N → Hots (den D N) ; Env = EnvB (dbd D) ; p = p ; ok = λ N → admits-at D a N ; io = λ N → tab-at n s uρ D a N
  ; li = λ N v q oks → tab-inv (3 + N) n (f v) (den-ex D N) (den-ok D N) (uρ N) q oks
  ; adm-row = λ {N} x → admits-row n s uρ D a x ; adm-end = λ {N} {v} {q} ad x → admits-row n (f v) uρ D ad x
  ; po = λ {N} {b} {g} → tree-placed t n s ρ uρ D p a {N} {b} {g}
  ; pl = λ {v} {q} ad {M} {b} {g} → tree-placed t n (f v) ρ uρ D q ad {M} {b} {g}
  ; el = λ {N} {b} {g} env {w} → env-lead D a {N} {b} {g} env {w} }
