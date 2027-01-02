{-# OPTIONS --safe --guardedness #-}

-- WHAT A PROGRAM THAT BATCHES MEANS, said of its runs and never of a
-- rewritten program.  A batch is the instants of the run it batches, each
-- one list (`sobs.proof.batchSimultaneous.Batch`): nothing here says how a list is
-- gathered, or how an instant's end is come by.
--
-- THE OTHER FORMERS MEAN WHAT THEY MEAN PLAIN, over runs whose emits are
-- marked: a value is worked on as itself, and a `begin` goes through.
-- A flatMap maps its outer's values, and says the outer's begins ahead of
-- them; a reader of a shared run says a begin as it joins.
--
-- A `defer` is the one recursion.  `means n` cuts it off after `n` of
-- them, and the meaning is what every `means` past some index has.
module sobs.proof.Meaning where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (_∷_; lookup) renaming ([] to []ᴬ)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_,_; proj₂)
open import Data.Unit using (⊤)

open import Tree using (ObsOf; LaterOf; FlatOp; mergeᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect;
  connected; defer; batch-simultaneous)
open import denotation.Position using (ix; _⊕_; tick)
open import denotation.Events using (Timeline; ending; fixed)
open import denotation.EmissionSet using (Den; DenEnv; coldAt; enter; module Op)
open import denotation.Laws.Modulus using (LimD)
open import sobs.proof.batchSimultaneous.Batch using (BatchT)
open import sobs.proof.batchSimultaneous.Batched using (batcherᴰ)
open import sobs.implementation.InstEmit using (begin; value; valuesOf; IE)
open import library.Programs using (when; Fixed; fixedˢ)
open import sobs.implementation.Operators using (module Operators)

open Operators {C = Timeline} ending using (both; beginsOf; mapIE; scanIE; passes)

-- Each value of a run as a list of them, in place.
eachᴰ : ∀ {A B} → (A → List B) → Den A → Den B
eachᴰ f = Op.flatMap (mergeᶠ nothing) (λ a → Op.of (f a))

-- Two runs merged, the first's burst first.
pairᴰ : ∀ {A} → Den A → Den A → Bool → Den A
pairᴰ d d′ true  = d
pairᴰ d d′ false = d′

mergedᴰ : ∀ {A} → Den A → Den A → Den A
mergedᴰ d d′ = Op.flatMap (mergeᶠ nothing) (pairᴰ d d′) (Op.of both)

-- One pair of lanes run in turn and shared by a second, starting once the
-- second has subscribed.  Opaque, so that comparing two meanings never opens
-- the layers.
opaque
  sharedᴰ : ∀ {A B : Set} → (Den ⊤ → Bool → Den A) → (Den A → Bool → Den B) → Den B
  sharedᴰ K M = Op.connect (Op.empty {A = ⊤}) λ h → Op.connect (Op.flatMap (mergeᶠ (just 1)) (K h) (Op.of both)) λ h → Op.flatMap (mergeᶠ nothing) (M h) (Op.of both)

-- The outer, shared: its begins, and the plain flatMap over its values.
flatMapᴰ : ∀ {A B : Set} → FlatOp → Den (IE A) → (A → Den (IE B)) → Den (IE B)
flatMapᴰ op d f = sharedᴰ (λ h → pairᴰ (eachᴰ (λ _ → []) h) d) λ h → pairᴰ (eachᴰ beginsOf h) (Op.flatMap op f (eachᴰ valuesOf h))

-- A batch of the run of `d`: its unseen work is the batcher's.
opaque
  batchᴰ : ∀ {A : Set} → Den (IE A) → Den (IE (List A))
  batchᴰ d = coldAt λ p → BatchT (enter d (p ⊕ [ ix 1 ])) (enter (batcherᴰ d) p) p

means : ∀ {B k Γ A} → ℕ → ObsOf B (Fixed k) Γ A → DenEnv (L.map IE Γ) → Den (IE A)
means {k = k} n (cold (fixedˢ m))    ρ = Op.map value (Op.cold (fixed λ p → m (when k (tick p))))
means n       empty                  ρ = Op.empty
means n       (of xs)                ρ = Op.of (L.map value xs)
means n       (map f s)              ρ = Op.map (mapIE f) (means n s ρ)
means n       (scan f z s)           ρ = Op.map proj₂ (Op.scan (scanIE f) (z , begin) (means n s ρ))
means n       (takeWhile i p s)      ρ = Op.takeWhile i (passes p) (means n s ρ)
means n       (flatMap op f s)       ρ = flatMapᴰ op (means n s ρ) (λ a → means n (f a) ρ)
means n       (connect s b)          ρ = Op.connect (means n s ρ) λ h → means n b (h ∷ ρ)
means n       (connected i)          ρ = mergedᴰ (Op.of (begin ∷ [])) (lookup ρ (∈-map⁺ IE i))
means zero    (defer l)              ρ = Op.⊥
means (suc n) (defer l)              ρ = Op.defer (means n (LaterOf.force l) ρ)
means n       (batch-simultaneous s) ρ = batchᴰ (means n s ρ)

meaning : ∀ {B k A} → ObsOf B (Fixed k) [] A → Den (IE A)
meaning o = LimD λ n → means n o []ᴬ
