{-# OPTIONS --guardedness #-}

-- A BEGIN KEPT UP TO A ROW STAYS KEPT PAST IT WHILE A CONNECT PARKS THE
-- INSTANT OR THE SCAN COUNTS A ROUTE (`park-kept`).  The scan's counters run out, live, only past a
-- last drop no connect holds (`simultaneous.FlatDrop`): the parked stretch
-- puts the row past any such drop, the keep puts the begin past it too,
-- and a run past a drop sends no begin, so meets none
-- (`simultaneous.ScanSpent`).
module simultaneous.ParkKept where

open import Data.List using (List; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-∃++)
open import Data.List.Relation.Unary.Any using (here)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Properties using (++-assoc)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ)
open import Data.Bool using (false)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst; cong)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; DenEnv; out; end; _≺_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-trans)
open import simultaneous.SObs using (lone; module Elaborate; Flat)
open import simultaneous.Relations using (Met)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import Function using (_|>′_)
open import simultaneous.ScanPast using (run-catch)
open import simultaneous.Routed using (Held; Early; Placed; nameOf)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.FlatSim using (NoCB; tot)
open import simultaneous.FlatDrop using (Drop; last-drop′)
open import simultaneous.HeldComb using (ev; past; init)
open import simultaneous.HeldIdle using (past-++)
open import simultaneous.ScanSpent using (begin-free)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldShut using (module CombShut)
open import simultaneous.FlatKept using (module KeptComb)
open import simultaneous.FlatKeep using (module OwnKeep)
open import simultaneous.HeldBase using (EnvHeld; Fresh; FirstBegun; IH; Own)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; anyHolds)

module ParkKeep (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
                (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs)
                (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
                (hs : ∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
                (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p)
                (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                           ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs)) (T₁ : FirstBegun eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                (TO : Own eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) p)
                (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p))
                (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p))
                (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p))
                (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p))
                (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p))
                          (FlatHots.p₀₀ m ρ op f s env p))
                (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p))
                (ep₃ : Early (FlatHots.P m ρ op f s env p)) where

  open FlatHots m ρ op f s env p using (M)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (I-M; end-free; met-before)
  open CombShut m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (nc-of)
  open KeptComb m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (St)
  open OwnKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (KeptAt)

  -- At every cut holding a row, ahead of another's, the scan at the
  -- instant and unspent, a connect in scope holds the instant or the scan
  -- counts a route.
  Keeping : Pos → Pos → Set
  Keeping t q = ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → (Σ _ λ e → (t , e) ∈ rx₀) → ∀ {e₀} → (q , e₀) ∈ rest
              → Flat.at (St rx₀) ≡ nameOf q → Flat.spent (St rx₀) ≡ false → anyHolds (Flat.at (St rx₀)) (Flat.live (St rx₀)) ≡ false
              → tot (St rx₀) ≡ 0 → ⊥

  -- A begin keeps every row before it: no cut holds the begin ahead of one.
  kept-after : ∀ {qb t} → t ≺ qb → KeptAt qb t
  kept-after {qb} {t} tb rx₀ {rest} mx (e , bi) {e₀} ti _ _ _ =
    ≺-irrefl {t} (≺-trans {t} {qb} {t} tb (met-before (rx₀ ++ proj₁ (∈-∃++ ti)) mx′ (∈-++⁺ˡ bi)))
    where
      mx′ : Met M ((rx₀ ++ proj₁ (∈-∃++ ti)) ++ (t , e₀) ∷ proj₁ (proj₂ (∈-∃++ ti)))
      mx′ = subst (Met M) (trans (cong (rx₀ ++_) (proj₂ (proj₂ (∈-∃++ ti)))) (sym (++-assoc rx₀ (proj₁ (∈-∃++ ti)) _))) mx

  park-kept : ∀ {qb br n t xt q} → M qb (out (just (inj₁ (br , instEmit (mark begin) n)))) → M t (out xt) → t ≺ q → nameOf t ≡ nameOf q
            → KeptAt qb t → Keeping t q → KeptAt qb q
  park-kept {qb} {br} {n} {t} {xt} {q} mb mt tq nt kt pk rx₀ {rest} mx (e , bi) {e₀} qi at sp t0 =
    split (last-drop′ op init rx₀ (nameOf q) nc at sp t0)
    where
      r₁ : List _
      r₁ = proj₁ (∈-∃++ qi)

      eqr : rest ≡ r₁ ++ (q , e₀) ∷ proj₁ (proj₂ (∈-∃++ qi))
      eqr = proj₂ (proj₂ (∈-∃++ qi))

      mx′ : Met M ((rx₀ ++ r₁) ++ (q , e₀) ∷ proj₁ (proj₂ (∈-∃++ qi)))
      mx′ = subst (Met M) (trans (cong (rx₀ ++_) eqr) (sym (++-assoc rx₀ r₁ _))) mx

      ne₀ : ∀ {c} → (c , end) ∈ rx₀ → ⊥
      ne₀ i = end-free (rx₀ ++ r₁) mx′ (∈-++⁺ˡ i)

      nc : ∀ {q′ x} → (q′ , out x) ∈ rx₀ → NoCB x
      nc i = nc-of (rx₀ ++ r₁) mx′ (∈-++⁺ˡ i)

      bi′ : (qb , out (just (inj₁ (br , instEmit (mark begin) n)))) ∈ rx₀
      bi′ = subst (λ v → (qb , v) ∈ rx₀) (InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ˡ bi))) mb) bi

      -- The row lies in the run ahead of the other's.
      ti : Σ _ λ e″ → (t , e″) ∈ rx₀ ++ r₁
      ti = run-catch (rx₀ ++ r₁) mx′ mt tt tt tq |>′ λ (w₁ , w₂ , e″ , eq) → e″ , subst ((t , e″) ∈_) (sym eq) (∈-++⁺ʳ w₁ (here refl))

      split : Drop op init rx₀ (nameOf q) → ⊥
      split (inj₂ (_ , _ , _ , nb)) = begin-free op init rx₀ ne₀ nb sp bi′
      split (inj₁ (d₀ , d₀′ , eq , (atD , spD , t0D , dr) , nb)) =
        side (∈-++⁻ d₀ (subst (_ ∈_) eq bi′)) (∈-++⁻ (d₀ ++ d₀′) (subst (λ l → _ ∈ l ++ r₁) eq (proj₂ ti)))
        where
          md : Met M (d₀ ++ (d₀′ ++ rest))
          md = subst (Met M) (trans (cong (_++ rest) eq) (++-assoc d₀ d₀′ rest)) mx

          ne₁ : ∀ {c} → (c , end) ∈ d₀ ++ d₀′ → ⊥
          ne₁ i = ne₀ (subst (_ ∈_) (sym eq) i)

          sp′ : Flat.spent (proj₁ (past op (past op init d₀) d₀′)) ≡ false
          sp′ = subst (λ o → Flat.spent (proj₁ o) ≡ false) (past-++ op init d₀ d₀′ (λ i → ne₁ (∈-++⁺ˡ i)))
                  (subst (λ l → Flat.spent (St l) ≡ false) eq sp)

          t-at : Flat.at (St d₀) ≡ nameOf t
          t-at = trans atD (sym nt)

          side : (_ ∈ d₀) ⊎ (_ ∈ d₀′) → ((t , proj₁ ti) ∈ d₀ ++ d₀′) ⊎ ((t , proj₁ ti) ∈ r₁) → ⊥
          side (inj₂ b′) _ = begin-free op (past op init d₀) d₀′ (λ i → ne₁ (∈-++⁺ʳ d₀ i)) nb sp′ b′
          side (inj₁ b₀) (inj₂ tr) = kt d₀ md (_ , b₀) (∈-++⁺ʳ d₀′ (subst (λ l → (t , proj₁ ti) ∈ l) (sym eqr) (∈-++⁺ˡ tr))) t-at spD t0D
          side (inj₁ b₀) (inj₁ td) =
            [ (λ t₀ → pk d₀ md (_ , t₀) (∈-++⁺ʳ d₀′ qi) atD spD dr t0D)
            , (λ t₁ → kt d₀ md (_ , b₀) (∈-++⁺ˡ t₁) t-at spD t0D) ]′ (∈-++⁻ d₀ td)
