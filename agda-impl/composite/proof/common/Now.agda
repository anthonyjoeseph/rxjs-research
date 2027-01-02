{-# OPTIONS --safe --guardedness #-}

-- PROGRAMS OVER AT ONCE.  A program that shows its list and completes in
-- the call that subscribes it is `of` that list, whatever it is built
-- from: every operator over such programs is its list function.
module composite.proof.common.Now where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; [_]; concatMap)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (++-identityʳ; map-++; map-∘; map-id)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup; tabulate)
open import Data.Nat.Properties using (≤-reflexive)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Tree using (of; map; scan; merge)
open import denotation.Position using (Pos; ix; _⊕_; tick)
open import denotation.Simultaneity using (effect-tick)
open import denotation.EmissionSet using (out; end; module Joining; LaneOf)
open import denotation.Read using ([]; _∷_)
open import library.Programs using (steady; events; Unbatched)
open import library.Stepped using (instantly; stepped)
open import composite.proof.common.Machine using (machine-finishes)
open import composite.proof.common.Chain using (module Chain)
open import library.SyncRows using (same-rows)
open import composite.proof.common.Synced using (module Synced)
open import library.Living using (live-merged)
open import library.Merged using (module Merged; listed)
open import composite.proof.common.Onto using (chain-over)
open import composite.implementation.Operators using (mergeMap; machine)
import composite.implementation.Operators as Op
open import library.Reading using (at-root)
open import library.Runs using (Finishes)
open import library.SyncShapes using (SyncAt)
open import library.Finishing using (over-finishes)
open import library.NowRuns using (finishes-⊑; Now; module Now; now-live; now-over; at-value; ends-now; still-at; now-sync;
  now-as; now-rows; now-of; now-scan)

open Now

module _ {A B} (f : A → Unbatched steady [] B) (h : A → List B) (s : Unbatched steady [] A) {as} (n : Now s as) (ls : All (λ a → Now (f a) (h a)) as) where
  private
    module M = Merged f s at-root

    lane : ∀ {q a} → events s q (out a) → Now (f a) (h a)
    lane x = lookup ls (at-value s n x)

    synced : ∀ {q a} → events s q (out a) → SyncAt (f a) (q ⊕ [ ix 1 ])
    synced {a = a} x = now-sync (f a) (lane x) (M.ok-lane x)

    in-lane : ∀ {q a k e} → events s q (out a) → LaneOf M.F q a k e → tick k ≡ 0
    in-lane {q} x l = trans (still-at (f _) (lane x) (M.ok-lane x) (proj₁ l)) (trans (effect-tick q [ ix 1 ]) (still n x))

    still-row : ∀ {k e} → M.JoinT k e → tick k ≡ 0
    still-row (Joining.val {q = q} x)      = trans (effect-tick q [ ix 0 ]) (still n x)
    still-row (Joining.step x)             = still n x
    still-row (Joining.opin x)             = still n x
    still-row (Joining.oend x _)           = still n x
    still-row (Joining.opass x _)          = still n x
    still-row (Joining.lane x _ l _ _)     = in-lane x l
    still-row (Joining.lend x _ l _ _ _)   = in-lane x l
    still-row (Joining.lpass x _ l _ _ _)  = in-lane x l
    still-row (Joining.left x _ l _ _)     = in-lane x l
    still-row (Joining.hand _ _ _ _ ())
    still-row (Joining.run () _)
    still-row (Joining.rend () _ _)
    still-row (Joining.rpass () _ _)
    still-row (Joining.rhand () _)

    in-turn : Finishes (Op.concatMap f s) (concatMap h as)
    in-turn = go (laid as ls)
      where
        open Chain f s using (Parts; []; _∷_)

        laid : ∀ as → All (λ a → Now (f a) (h a)) as → Σ _ λ bs → Parts 0 (instantly as) bs 0 × L.map proj₂ bs ≡ concatMap h as
        laid []       []       = [] , [] , refl
        laid (a ∷ as) (l ∷ ls) = let (bs , ps , eq) = laid as ls in _ , now-over (f a) l ∷ ps ,
          trans (map-++ proj₂ (L.map _ (instantly (h a))) bs) (cong₂ _++_ (trans (sym (map-∘ (instantly (h a)))) (trans (sym (map-∘ (h a))) (map-id (h a)))) eq)

        go : (Σ _ λ bs → Parts 0 (instantly as) bs 0 × L.map proj₂ bs ≡ concatMap h as) → Finishes (Op.concatMap f s) (concatMap h as)
        go (bs , ps , eq) = subst (Finishes (Op.concatMap f s)) eq
          (over-finishes (Op.concatMap f s) (chain-over f s (now-live s n) (λ x → now-live (f _) (lane x)) (now-over s n) ps))

  now-merge : Now (mergeMap f s) (concatMap h as)
  now-merge = record
    { rows  = go (ends-now s n)
    ; still = λ x → still-row (proj₁ x)
    ; fin   = finishes-⊑ (Op.concatMap f s) (mergeMap f s) (proj₁ (same-rows (Op.concatMap f s) (mergeMap f s) (Synced.all-at-once f s synced) (Synced.one-by-one f s synced))) in-turn }
    where
      go : (Σ Pos λ c → events s c end) → Σ (List Pos) λ ks → ∀ {k e} → events (mergeMap f s) k e → k ∈ ks
      go (_ , y) = let (vs , cov) = listed s at-root y ; (ks , h) = live-merged f s at-root (now-live s n) (λ x → now-live (f _) (lane x)) vs cov 0 in
        ks , λ x → h (proj₁ x) (≤-reflexive (still-row (proj₁ x)))

  now-concat : Now (Op.concatMap f s) (concatMap h as)
  now-concat = now-rows (mergeMap f s) (Op.concatMap f s) (Synced.all-at-once f s synced) now-merge in-turn

now-machine : ∀ {S A B} (f : S → A → S × List B) z (s : Unbatched steady [] A) {as} → Now s as → Now (machine f z s) (stepped f z as)
now-machine f z s n = go (now-scan _ (z , []) s n)
  where
    go : (Σ _ λ bs → Now (scan (λ st a → f (proj₁ st) a) (z , []) s) bs) → Now (machine f z s) _
    go (bs , n′) = now-as (machine f z s) (now-merge (λ st → of (proj₂ st)) proj₂ (scan (λ st a → f (proj₁ st) a) (z , []) s) n′ (tabulate λ {st} _ → now-of (proj₂ st))) (machine-finishes f z s (fin n))

-- Two at once, and one after the other.
module _ {A} {s t : Unbatched steady [] A} {as bs} (n : Now s as) (m : Now t bs) where
  private
    shown : Bool → List A
    shown b = if b then as else bs

    both : concatMap shown (true ∷ false ∷ []) ≡ as ++ bs
    both = cong (as ++_) (++-identityʳ bs)

  now-both : Now (merge s t) (as ++ bs)
  now-both = subst (Now (merge s t)) both (now-merge (λ b → if b then s else t) shown (of (true ∷ false ∷ [])) (now-of _) (n ∷ m ∷ []))

  now-then : Now (Op.concatᵒ s t) (as ++ bs)
  now-then = subst (Now (Op.concatᵒ s t)) both (now-concat (λ b → if b then s else t) shown (of (true ∷ false ∷ [])) (now-of _) (n ∷ m ∷ []))
