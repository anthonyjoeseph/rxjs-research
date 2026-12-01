{-# OPTIONS --guardedness #-}

-- WHAT A RUN OF FLATMAP'S SCAN LEAVES OF THE OUTER IN ITS INSTANT, split
-- by what each row lies under in the outer's world: the outer's own
-- subscription or a timer it created, or a hot row it joined.  In its own
-- world the outer is the branch that begins the instant, and the scan's
-- outer counter holds its routes; in a hot's, its rows there lie under
-- the hot's, which the binders' tracking bounds.
module simultaneous.LaidTrig where

open import Data.List using (List; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.Maybe using (Maybe; nothing)
open import Data.Nat using (ℕ)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (Obs; FlatOp; empty)
open import denotation.Position using (Pos; Label; _⊕_; ix; sub; root; _≟ᵖ_; fired; _▸_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; DenEnv; out; end)
open import denotation.Read using (After; cursor)
open import denotation.Laws using (good-cons)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; ok-step; InvAt; W; W⁼; step; timer; join; here; inW; _⊑_; ⊑-refl; ⊑-trans)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.Readings using (rootOf)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (cnt)
open import simultaneous.HeldIn using (Upto)
open import simultaneous.HeldComb using (ev; init; outRows)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.HeldBase using (EnvHeld; Fresh; IH; module FlatHots)
open import simultaneous.Routed using (Early)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE)

------------------------------------------------------------------------
-- Where an instant comes from

-- What a row of a world lies under: the world's subscription, a step of
-- a timer created in it, or a hot row it joined.
data Origin (H : Pos → Set) (p : Pos) (y : Pos) : Set where
  o-self  : p ⊑ y → Origin H p y
  o-timer : ∀ {t e l} → W⁼ H p e → (fired t e ▸ l) ⊑ y → Origin H p y
  o-hot   : ∀ {h e} → H h → W⁼ H p e → (h ⊕ [ sub e ]) ⊑ y → Origin H p y

-- An anchor of a row's anchor is the row's.
origin-up : ∀ {H p x y} → x ⊑ y → Origin H p x → Origin H p y
origin-up xy (o-self a)      = o-self (⊑-trans a xy)
origin-up xy (o-timer w a)   = o-timer w (⊑-trans a xy)
origin-up xy (o-hot hh w a)  = o-hot hh w (⊑-trans a xy)

mutual
  origin : ∀ {H p y} → W H p y → Origin H p y
  origin (step {x} {l} w _)            = origin-up ([ l ] , refl) (origin⁼ w)
  origin (timer {e} {l} t w _ _)       = o-timer w (⊑-refl _)
  origin (join {h} {e} (inj₁ hh) w _ ) = o-hot hh w (⊑-refl _)
  origin (join {h} {e} (inj₂ wh) _ _)  = origin-up ([ sub e ] , refl) (origin wh)

  origin⁼ : ∀ {H p y} → W⁼ H p y → Origin H p y
  origin⁼ here    = o-self (⊑-refl _)
  origin⁼ (inW w) = origin w

------------------------------------------------------------------------
-- The outer, read off a run of the scan's source

module LaidTrig (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
                (s : Obs Timeline Γ A)
                (hs : ∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
                (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
                (env : DenEnv Δ) (cs : List Pos) (g : GoodEnv env) (eh : EnvHeld ρ env cs)
                (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p) where
  open FlatHots m ρ op f s env p using (trig; c; σ₀; env₀; M; scanned; Laid)

  L₀ : Lawful σ₀
  L₀ = src-lawful {A = ⊤} {B = ⊤} {s = ev m empty env} {F = λ h → ev m empty (h ∷ env)} (inv-ev m empty env g) (λ L → inv-ev m empty (hot _ ∷ env) (good-cons L g)) p ok

  ok₀′ : Ok (Hots env₀) c
  ok₀′ = body-ok {A = ⊤} {B = ⊤} {s = ev m empty env} {F = λ h → ev m empty (h ∷ env)} (inv-ev m empty env g) (λ L → inv-ev m empty (hot _ ∷ env) (good-cons L g)) p ok

  -- The outer, where the scan's source reads it.
  O : _
  O = enter (ev m trig env₀) (c ⊕ [ ix 1 ])

  I₁ : InvAt (Hots env₀) (c ⊕ [ ix 1 ]) O
  I₁ = inv-ev m trig env₀ (good-cons L₀ g) (c ⊕ [ ix 1 ]) (ok-step c ok₀′)

  -- `Laid`, for the outer's rows of an instant of one origin.
  LaidAt : (Pos → Set) → (Pos → Set) → Set
  LaidAt Or D = ∀ {rx rs ext} → Met M rx → rs ++ ext ≡ outRows op init rx → Met scanned rs → (∀ {k} → (k , end) ∈ rs → ⊥) → Upto D rs
              → proj₂ (cnt rs) ≡ 0 → ∀ {q} → (q , out (instEmit (mark begin) (proj₁ (cnt rs)))) ∈ rs
              → Σ (List Pos) λ ks → ∀ {k e} → O k e → After (cursor nothing rs) k → rootOf k ≡ rootOf q → Or k → k ∈ ks

  -- A row of the outer's own: below its subscription, or below a step of
  -- a timer made in its world.
  Own : Pos → Set
  Own k = (c ⊕ [ ix 1 ]) ⊑ k ⊎ Σ Pos λ e → Σ ℕ λ t → Σ Label λ l → W⁼ (Hots env₀) (c ⊕ [ ix 1 ]) e × (fired t e ▸ l) ⊑ k

  -- A row below a hot row the outer joined.
  Hot : Pos → Set
  Hot k = Σ Pos λ h → Σ Pos λ e → Hots env₀ h × W⁼ (Hots env₀) (c ⊕ [ ix 1 ]) e × (h ⊕ [ sub e ]) ⊑ k

  postulate
    -- IN ITS OWN WORLD THE OUTER BEGINS THE INSTANT, and the scan's outer
    -- counter holds its routes: the scan empties only once the outer's
    -- count does, or past its end.
    trig-own : ∀ {D} → LaidAt Own D
    -- IN A HOT'S INSTANT THE OUTER'S ROWS LIE UNDER THE HOT'S: past the
    -- scan's zero finitely many of those, none a value, each answered
    -- with finitely many rows.
    trig-hot : ∀ {D} → LaidAt Hot D

  laid-trig : ∀ {D} → Laid D O
  laid-trig {D} {rx} {rs} {ext} mx eq mt ne up z {q} bq = proj₁ own ++ proj₁ hh , λ r a rk → from (origin (InvAt.world I₁ r)) r a rk
    where
      own = trig-own {D} {rx} {rs} {ext} mx eq mt ne up z {q} bq
      hh  = trig-hot {D} {rx} {rs} {ext} mx eq mt ne up z {q} bq
      from : ∀ {k e} → Origin (Hots env₀) (c ⊕ [ ix 1 ]) k → O k e → After (cursor nothing rs) k → rootOf k ≡ rootOf q → k ∈ proj₁ own ++ proj₁ hh
      from (o-self a′)                r a rk = ∈-++⁺ˡ (proj₂ own r a rk (inj₁ a′))
      from (o-timer {t} {e} {l} w a′) r a rk = ∈-++⁺ˡ (proj₂ own r a rk (inj₂ (e , t , l , w , a′)))
      from (o-hot {h} {e} hh′ w a′)   r a rk = ∈-++⁺ʳ (proj₁ own) (proj₂ hh r a rk (h , e , hh′ , w , a′))
