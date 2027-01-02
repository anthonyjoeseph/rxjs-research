{-# OPTIONS --guardedness #-}

-- THE ORACLE'S AGDA HALF: the generated programs, and what the three
-- semantics make of them, as JSON lines for `typescript/` to replay in
-- rxjs.  Same seeds, unfolding budget and step budget as `Quickcheck`.
--
--   Oracle-CLI prog FROM COUNT   one line per seed: the program, the
--                                denotation's trace, the pure
--                                semantics', the enumerator's, and its
--                                values cut into batches by instant; and
--                                the seed's program with batches inside,
--                                with its elaboration's trace; and the
--                                one with inputs told as an instant
--                                ends, with both semantics' traces
--   Oracle-CLI io SEED           the IO engine's trace of one seed
--   Oracle-CLI batched-io SEED   its trace of that program elaborated and
--                                batched, a value a batch
--   Oracle-CLI nested-io SEED    its trace of the seed's program with
--                                batches inside, elaborated
--   Oracle-CLI nested-code SEED  that program
--   Oracle-CLI ending-io SEED    its trace of the seed's program with
--                                inputs told as an instant ends
--   Oracle-CLI denote SEED       the denotation's trace of one seed, its
--                                emission set listed
--   Oracle-CLI pure SEED         the pure semantics' trace of one seed
--   Oracle-CLI table SEED        the enumerator's listing of one seed
--   Oracle-CLI table-trace SEED  its walk node by node, unbuffered, which
--                                a timeout does not swallow
--   Oracle-CLI hand              `quickcheck.Quickcheck.prop` over
--                                `quickcheck.Adversary`
--
-- The IO engine runs one seed per process because a program that never
-- finishes never returns: the caller's timeout is the only way out.
module quickcheck.Oracle-CLI where

open import Agda.Builtin.IO using (IO)
open import Data.Bool using (if_then_else_)
open import Data.List using (List; []; _∷_; _++_; upTo) renaming (map to mapL)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List.Relation.Unary.All using ([])
open import Data.Nat using (ℕ; suc; _+_)
open import Data.Nat.Show using (readMaybe) renaming (show to showℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.String using (String) renaming (_++_ to _+++_)
open import Data.Unit using (⊤)
open import IO.Primitive.Core using (pure; _>>=_)
open import IO.Primitive.Finite using (putStrLn)
open import System.Environment.Primitive using (getArgs)

open import denotation.Position using (_≟ⁱ_; root)
open import library.Readings using (instantOf)
open import library.Stamps using (outs)
import sobs.proof.Spec as Grouping
open import quickcheck.Ty using (natᵗ; listᵗ; ⟦_⟧ᵀ)
open import quickcheck.Code using (Prog; showCode; toObs; timeline)
open import quickcheck.Trace using (Event; tick; val; Trace; _▸_; depth; showTrace)
open import quickcheck.Oracle using (denoteTrace; pureTrace; batchedIO; nestedTrace; nestedIO; oracle; ioOp)
open import quickcheck.Quickcheck using (prop; program; nested; ended)
open import quickcheck.Adversary using (cases)
open import quickcheck.Tabled using (Listed; rows; listT; sort; proper)
open import quickcheck.Tabled.Json using (traceT; tableJSON; tableTrace)

open import IO.Primitive.Handle using (hSetBuffering; stdout; noBuffering)

private
  -- Unbuffered, so what a killed run printed survives it.
  eachLine : List String → IO ⊤
  eachLine xs = hSetBuffering stdout noBuffering >>= λ _ → go xs
    where
    go : List String → IO ⊤
    go []       = pure _
    go (x ∷ xs) = putStrLn x >>= λ _ → go xs

  each : List ℕ → (ℕ → IO ⊤) → IO ⊤
  each []       f = pure _
  each (x ∷ xs) f = f x >>= λ _ → each xs f

  -- A listing's values cut by instant, `tick n` opening the n-th batch.
  batchesT : ∀ {A} → Listed A → Trace A
  batchesT l = numbered 0 (Grouping.batchSimultaneousᴰ _≟ⁱ_ (mapL (λ r → instantOf (proj₁ r) , proj₂ r) (outs (sort (proper (rows l))))))
               ▸ Trace.end (traceT l)
    where
    numbered : ∀ {I A : Set} → ℕ → List (I × List A) → List (Event A)
    numbered n []             = []
    numbered n ((_ , b) ∷ bs) = tick n ∷ mapL val b ++ numbered (suc n) bs

  -- The enumerator's trace and its batches, from one listing.
  tabled : ∀ t → Prog t → String
  tabled t p = shown (listT (depth 3 p) (toObs timeline 3 p [] [] []) [] root)
    where
    shown : Maybe (Listed ⟦ t ⟧ᵀ) → String
    shown (just l) = ",\"table\":" +++ showTrace t (traceT l) +++ ",\"batches\":" +++ showTrace t (batchesT l)
    shown nothing  = ",\"table\":null,\"batches\":null"

  -- The seed's program with batches inside, and its trace.
  inside : ℕ → String
  inside s = ",\"nested\":{\"prog\":" +++ showCode natᵗ (nested s) +++ ",\"trace\":" +++ showTrace natᵗ (nestedTrace 3 (nested s)) +++ "}"

  -- The one with inputs told as an instant ends, and both its traces.
  ends : ℕ → String
  ends s = ",\"ending\":{\"prog\":" +++ showCode natᵗ (ended s) +++ ",\"denote\":" +++ showTrace natᵗ (denoteTrace 3 (ended s))
           +++ ",\"pure\":" +++ showTrace natᵗ (pureTrace 3 500 (ended s)) +++ "}"

  prog : ℕ → IO ⊤
  prog s = putStrLn ("{\"seed\":" +++ showℕ s +++ ",\"prog\":" +++ showCode natᵗ (program s)
                     +++ ",\"denote\":" +++ showTrace natᵗ (denoteTrace 3 (program s))
                     +++ ",\"pure\":" +++ showTrace natᵗ (pureTrace 3 500 (program s))
                     +++ tabled natᵗ (program s) +++ inside s +++ ends s +++ "}")

  io : ℕ → IO ⊤
  io s = oracle ioOp 3 500 (program s)

  batched : ℕ → IO ⊤
  batched s = batchedIO 3 (program s) >>= λ tr → putStrLn (showTrace (listᵗ natᵗ) tr)

  endedRun : ℕ → IO ⊤
  endedRun s = oracle ioOp 3 500 (ended s)

  nestedRun : ℕ → IO ⊤
  nestedRun s = nestedIO 3 (nested s) >>= λ tr → putStrLn (showTrace natᵗ tr)

  hand : List (String × Prog natᵗ) → IO ⊤
  hand []             = putStrLn "hand: done"
  hand ((l , p) ∷ cs) = putStrLn ((if prop natᵗ p then "hand: ok   " else "hand: FAIL ") +++ l) >>= λ _ → hand cs

  nat : String → Maybe ℕ
  nat = readMaybe 10

  usage : IO ⊤
  usage = putStrLn "usage: Oracle-CLI prog FROM COUNT | Oracle-CLI code SEED | Oracle-CLI batched-io SEED | Oracle-CLI nested-io SEED | Oracle-CLI ending-io SEED | Oracle-CLI nested-code SEED | Oracle-CLI denote SEED | Oracle-CLI pure SEED | Oracle-CLI table SEED | Oracle-CLI table-trace SEED | Oracle-CLI io SEED | Oracle-CLI hand"

  dispatch : List String → IO ⊤
  dispatch ("prog" ∷ f ∷ c ∷ []) with nat f | nat c
  ... | just f′ | just c′ = each (mapL (f′ +_) (upTo c′)) prog
  ... | _       | _       = usage
  dispatch ("batched-io" ∷ s ∷ []) with nat s
  ... | just s′ = batched s′
  ... | nothing = usage
  dispatch ("nested-io" ∷ s ∷ []) with nat s
  ... | just s′ = nestedRun s′
  ... | nothing = usage
  dispatch ("ending-io" ∷ s ∷ []) with nat s
  ... | just s′ = endedRun s′
  ... | nothing = usage
  dispatch ("nested-code" ∷ s ∷ []) with nat s
  ... | just s′ = putStrLn (showCode natᵗ (nested s′))
  ... | nothing = usage
  dispatch ("code" ∷ s ∷ []) with nat s
  ... | just s′ = putStrLn (showCode natᵗ (program s′))
  ... | nothing = usage
  dispatch ("denote" ∷ s ∷ []) with nat s
  ... | just s′ = putStrLn (showTrace natᵗ (denoteTrace 3 (program s′)))
  ... | nothing = usage
  dispatch ("pure" ∷ s ∷ []) with nat s
  ... | just s′ = putStrLn (showTrace natᵗ (pureTrace 3 500 (program s′)))
  ... | nothing = usage
  dispatch ("table" ∷ s ∷ []) with nat s
  ... | just s′ = putStrLn (tableJSON 3 (program s′))
  ... | nothing = usage
  dispatch ("table-trace" ∷ s ∷ []) with nat s
  ... | just s′ = eachLine (tableTrace 3 (program s′))
  ... | nothing = usage
  dispatch ("io" ∷ s ∷ []) with nat s
  ... | just s′ = io s′
  ... | nothing = usage
  dispatch ("hand" ∷ []) = hand cases
  dispatch _ = usage

main : IO ⊤
main = getArgs >>= dispatch
