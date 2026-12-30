{-# OPTIONS --guardedness #-}

-- THE COMPOSITE LAWS' RUNNER: `make laws`.  Compiled, so it needs only
-- what IO.Primitive offers.
module quickcheck.Laws-Runner where

open import Agda.Builtin.IO using (IO)
open import Agda.Builtin.Unit using () renaming (⊤ to Unit)
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Show using (show)
open import Data.Product using (_×_; _,_)
open import Data.String using (String; _++_)
open import IO.Primitive.Core using (_>>=_)
open import IO.Primitive.Finite using (putStrLn)

open import quickcheck.Laws using (laws)

private
  record Tally : Set where
    constructor tally
    field
      judged failed : ℕ
      seeds         : String

  count : ℕ → Maybe Bool → Tally → Tally
  count i nothing      t                = t
  count i (just true)  (tally j f s)    = tally (suc j) f s
  count i (just false) (tally j f s)    = tally (suc j) (suc f) (s ++ " " ++ show i)

  sweep : ℕ → (ℕ → Maybe Bool) → Tally
  sweep zero    p = tally 0 0 ""
  sweep (suc n) p = count n (p n) (sweep n p)

  line : String → Tally → String
  line l (tally j zero    s) = "laws: ok   " ++ l ++ ", " ++ show j ++ " judged"
  line l (tally j (suc f) s) = "laws: FAIL " ++ l ++ ", " ++ show (suc f) ++ " of " ++ show j ++ " at" ++ s

  report : List (String × ℕ × (ℕ → Maybe Bool)) → IO Unit
  report []                 = putStrLn "laws: done"
  report ((l , n , p) ∷ rs) = putStrLn (line l (sweep n p)) >>= λ _ → report rs

main : IO Unit
main = report laws
