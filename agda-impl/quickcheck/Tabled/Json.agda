{-# OPTIONS --safe --guardedness #-}

-- A LISTING AS THE ORACLE READS IT: its rows as a trace (`traceT`), and a
-- generated program's listing as JSON (`tableJSON`) or traced node by node
-- (`tableTrace`).
module quickcheck.Tabled.Json where

open import Data.Bool using (if_then_else_)
open import Data.List using (List; []; _∷_; _++_; [_]; foldr; length; null; deduplicate; reverse) renaming (map to mapL)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _+_; _≡ᵇ_)
open import Data.Product using (_×_; _,_)

open import Tree using (Obs; LaterOf; mergeᶠ; switchᶠ; exhaustᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
import denotation.Events as E
open import denotation.Position using (tick; Pos; Time; ix; root; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (out)
open import quickcheck.Trace using (Event; val; _▸_; Trace; completed; silent; cut; depth; showTrace)
open import quickcheck.Code using (Prog; toObs; timeline)
open import Data.String using (String)
import Data.String as S
open import Data.Nat.Show using () renaming (show to showℕ)
import quickcheck.Trace as O
open import quickcheck.Tabled using (Listed; Row; _⊣_; afterL; anyᵇ; bind; hotOf; isEnd; lanes; listT; proper; rows; sort; values)

-- Values in position order, a tick opening each frame; completed if the
-- emission set ends, cut if a budget cut it short, silent otherwise.
traceT : ∀ {A} → Listed A → Trace A
traceT {A} (rs ⊣ b) = go nothing (sort (proper rs)) ▸ finish
  where
    go : Maybe Time → List (Row A) → List (Event A)
    go t []                   = []
    go t ((q , out a) ∷ xs) with t
    ... | just s = if s ≡ᵇ tick q then val a ∷ go t xs else O.tick (tick q) ∷ val a ∷ go (just (tick q)) xs
    ... | nothing = O.tick (tick q) ∷ val a ∷ go (just (tick q)) xs
    go t (_ ∷ xs)             = go t xs

    finish : O.End
    finish = if anyᵇ (λ { (_ , e) → isEnd e }) rs then completed else if b then cut else silent

-- A generated program's emission set, as the oracle reads it, unfolded as the
-- denotation's trace is; `null` if it lists nothing.
tableJSON : ∀ {t} → ℕ → Prog t → String
tableJSON {t} u p with listT (depth u p) (toObs timeline u p [] [] []) [] root
... | just l  = showTrace t (traceT l)
... | nothing = "null"

------------------------------------------------------------------------
-- Where the listing spends its time

private
  nodeName : ∀ {Γ A} → Obs Timeline Γ A → String
  nodeName (cold _)                    = "cold"
  nodeName empty                       = "empty"
  nodeName (of _)                      = "of"
  nodeName (map _ _)                   = "map"
  nodeName (scan _ _ _)                = "scan"
  nodeName (takeWhile _ _ _)           = "takeWhile"
  nodeName (flatMap (mergeᶠ nothing) _ _)  = "merge"
  nodeName (flatMap (mergeᶠ (just k)) _ _) = "merge " S.++ showℕ k
  nodeName (flatMap switchᶠ _ _)       = "switch"
  nodeName (flatMap exhaustᶠ _ _)      = "exhaust"
  nodeName (connect _ _)               = "connect"
  nodeName (connected _)               = "connected"
  nodeName (defer _)                   = "defer"

  size : ∀ {A} → Maybe (Listed A) → String
  size (just l) = showℕ (length (rows l)) S.++ " rows"
  size nothing  = "nothing"

  laneSize : ∀ {A B : Set} → Maybe (List (Pos × A × Listed B)) → String
  laneSize (just ls) = showℕ (length ls) S.++ " lanes, " S.++ showℕ (foldr (λ { (_ , _ , l) k → length (rows l) + k }) 0 ls) S.++ " rows"
  laneSize nothing   = "nothing"

  lanesOf : ∀ {Γ A B} → ℕ → (A → Obs Timeline Γ B) → Obs Timeline Γ A → All Listed Γ → Pos → List String
  lanesOf n f s ρ p = [ "lanes: " S.++ laneSize (bind (listT n s ρ p) λ o → lanes (afterL (λ a → listT n (f a) ρ)) (values (rows o))) ]

-- Each node of `listT`'s walk: a line opening it, its parts' lines, and a
-- line closing it with its rows; a flatMap's lanes get a line of their own.
mutual
  traceL : ∀ {Γ A} → ℕ → Obs Timeline Γ A → All Listed Γ → Pos → List String
  traceL n o ρ p = ("open " S.++ nodeName o) ∷ (parts n o ρ p ++ [ "close " S.++ nodeName o S.++ ": " S.++ size (listT n o ρ p) ])

  parts : ∀ {Γ A} → ℕ → Obs Timeline Γ A → All Listed Γ → Pos → List String
  parts n (map _ s)                       ρ p = traceL n s ρ p
  parts n (scan _ _ s)                    ρ p = traceL n s ρ p
  parts n (takeWhile _ _ s)               ρ p = traceL n s ρ p
  parts n (flatMap (mergeᶠ (just _)) _ s) ρ p = traceL n s ρ p
  parts n (flatMap k f s)                 ρ p = traceL n s ρ p ++ lanesOf n f s ρ p
  parts n (connect s b)                   ρ p with listT n s ρ (p ⊕ [ ix 1 ])
  ... | just σ  = traceL n s ρ (p ⊕ [ ix 1 ]) ++ traceL n b (hotOf σ ∷ ρ) (p ⊕ [ ix 0 ])
  ... | nothing = traceL n s ρ (p ⊕ [ ix 1 ])
  parts (suc n) (defer l)                 ρ p = traceL n (LaterOf.force l) ρ (p ⊕ [ ix 1 ])
  parts _ _                               ρ p = []

-- A generated program's listing, traced node by node.
tableTrace : ∀ {t} → ℕ → Prog t → List String
tableTrace u p = traceL (depth u p) (toObs timeline u p [] [] []) [] root
