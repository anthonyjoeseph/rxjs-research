{-# OPTIONS --safe --guardedness #-}

-- A COLD'S FIRST FRAME, in the live run: while its script's next step is
-- within the subscription it is what the pushed loop takes next, and once
-- it is not the subscription returns (`burst-at`).
open import operation.driver.Scripted using (Memory; module Scripted)
open import operation.driver.Pure using (PureObs; Tape; over; due; opening; module Machine; module World)
open import Data.List using (List; []; _∷_; [_]; _++_; map; length)

module adequacy.Lived.Bursts (V : Memory) (R : Set) (o : PureObs [] R) where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (length-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_; tabulate; zipWith) renaming (map to all-map; lookup to all-look)
open import Data.List.Relation.Unary.All.Properties using (++⁺; ++⁻ˡ; ++⁻ʳ)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _<_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; n≤1+n; m≤n+m; <-irrefl)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Tree using (cold)
open import denotation.Events using (Timeline; fixed; seat; tape) renaming (ending to endingᵀ)
open import denotation.Position using (Time; Pos; Instant; instant; nested; ix; shutAt; _∙_)
open import operation.Key using (Key; after; _<ᴷ_; clash; at-after) renaming (at to atᴷ)
open import operation.Live using (Inbox; Leaf; made; told; opened; returned)
open import operation.driver.Scripted using (Script; script; early)
import operation.Places as Places
import operation.Reread as Reread
open import adequacy.KeyOrder using (module Driver)
open import adequacy.Pushed.Nest using (Local)
open import adequacy.Pushed.Search using (Sinceᵀ)
open import adequacy.Pushed.Reach using (Reached; reached; same; onto; pop-by; open-by; step-by; hush-by; none-left) renaming (goes to onwards; last to finally)
open import adequacy.Pushed.Tapes using (at-all; begun; burst-done; own-cold; must-open; ready-least; pushed-at)
import adequacy.Pushed.Tapes as Tapes
open import adequacy.Pushed.Under using (Below; below-under; below-not; under-refl; shut-past)
open import adequacy.Lived.Moves V R o
open import adequacy.Lived.Reads V R using (see; unsee; tape-in; next-in; viewed-as; K-as; apart-out; ends-none; ends-as; Within)
open import adequacy.Lived.Sane V R
open import adequacy.Lived.Turn V R
open import adequacy.Lived.Settles V R o using (rested; K-same; quelled; halts-of; at-hole; apart-at; none-waits; stands-at)
import adequacy.Lived.Word as Word
open import adequacy.Lived.Word using (Near; Ahead; Stray; Told; ahead-past; local-near; near-back; near-opening; open-far; played-on; stray-on; told-new; told-due; told-on)

open Memory V using (Mem; at; size; read; new; new-at; new-size; new-read; new-else)
open Scripted V R using (Made; view; Sim; sim; viewed; module Liveᴹ)
open Scripted.Live V R using (module Ends)
open Liveᴹ using (Conf; Shown; ⟨_,_,_,_⟩; Ctx; St; plug; dirs; pend; coldS; absorbed; subscribing; rising; poke)
open Places Timeline (Leaf Made) using (before; around; hole; hole-of; poke-leaf) renaming (after to afterᶜ)
open Driver R using (outcome)
private
  module Lᴸ = Scripted.Live.Loop V R
  Own = λ {A} (r : Made A) m → Inbox.own (read r m)

------------------------------------------------------------------------
-- A first frame played

-- Its script's next step is not of the burst.
not-early : ∀ {A p} (s : Script A) → Script.from s ≡ p → Sinceᵀ (after p) (Script.left s) → early s ≡ false
not-early s refl h with due (Script.left s)
... | just κ  = h refl
... | nothing = refl

is-early : ∀ {A p κ} (s : Script A) → Script.from s ≡ p → due (Script.left s) ≡ just κ → κ <ᴷ after p ≡ true → early s ≡ true
is-early s refl d lt with due (Script.left s)
is-early s refl refl lt | just κ = lt

-- A turn of the burst, by what the script does.
bursts-as : ∀ {A} {r : Made A} {k : Conf R} {m x} {π} → early (Own r m) ≡ x → ∀ h rs n
          → let t = L.burstsᵐ r π x (L.scripted [] r π (Lᴸ.asked (poke π k)) (Script.from (Own r m)) (Script.left (Own r m)) m) m in
            L.turned (L.burst r π) (sim k m h rs n) ≡ (proj₁ t , sim k (proj₂ t) h rs n)
bursts-as refl h rs n = refl

module _ {I A hs ls fs Lv Γ X} {c : Ctx R Γ X} {s q m rs k₀} {r : Made A} {π p b} (H : Halts hs) (Ls : Loops ls fs Lv)
         (S : Sane (within I) (level r π p ∷ Lv) m (everyK ⟨ c , s , absorbed , q ⟩)) (R₀ : Reached o I rs (P.burst (just p) ∷ P.settle b ∷ fs) k₀ (K m ⟨ c , s , absorbed , q ⟩)) where
  private
    k   = ⟨ c , s , absorbed , q ⟩
    top : Running (within I) m (everyK k) (level r π p)
    top = all-look (Sane.levels S) (here refl)
    mem = Running.there′ top
    mine = all-look (Sane.each S) mem
    Goal = Next (live (L.burst r π ∷ L.shuts r π ∷ L.settle b ∷ hs ++ ls) k m) rs k₀

  -- It is done: the cold is ahead.
  burst-over : proj₁ (P.turned (P.burst (just p)) (pure (K m k))) ≡ [] → Goal
  burst-over pu = falls (one (freely (quietly tt id (bursts-as {k = k} (not-early (Own r m) (Running.began top) since))) shut-free)) (s≤s (s≤s (n≤1+n _)))
                    (settling H Ls S₂ (subst (Reached o I rs _ k₀) (K-same k (Sane.apart S) mem w refl) (pop-by o R₀ pu)))
    where
      since : Sinceᵀ (after p) (view m (made r))
      since {κ} d with κ <ᴷ after p in lt
      ... | false = refl
      ... | true with must-open o (Reached.inv R₀) (tape-in k mem) d lt
      ...   | π′ , κ′ , e , tk with trans (sym pu) (cong (λ z → proj₁ (P.looped (just p) z (pure (K m k)))) e)
      ...     | f rewrite tk with f
      ...       | ()
      w = returned-as r m (waits mine)
        where
          waits : ∀ {φ Lv} → Each φ Lv m (π , A , made r) → Inbox.waiting (read r m) ≡ [] ⊎ view m (made r) ≡ over
          waits (made _ (fits w _)) = w
      S₁ = returns S since
      S₂ = rewrote S₁ mem w refl (λ _ h → h) (stands-at (all-look (Sane.each S₁) mem))

  -- Its next step.
  burst-more : ∀ {κ} → P.turned (P.burst (just p)) (pure (K m k)) ≡ (P.push π ∷ P.burst (just p) ∷ [] , pure (K m k)) → due (view m (made r)) ≡ just κ → κ <ᴷ after p ≡ true → Goal
  burst-more {κ} pu d lt with open-by o R₀ (cong proj₁ pu)
  ... | _ , inj₂ () , _
  ... | _ , inj₁ refl , R₁ with hole-of {t = plug c s} mem
  ...   | hole c′ b′ fit refl = by _ (a-turn [] c′ b′ r m fit (apart-at c s {absorbed} {q} c′ b′ r fit S) (none-waits mine d) d) (bursts-as {k = k} (is-early (Own r m) (Running.began top) d lt))
    where
      atI : instant p ≡ I
      atI = Running.inside top refl
      loc : Local p (view m (made r))
      loc = all-look (see k {T = λ l → ∀ {κ} → due l ≡ just κ → κ <ᴷ after p ≡ true → Local p l} (own-cold o (Reached.inv R₀))) mem d lt
      stand : ∀ {t} → Local p t ⊎ Ahead (instant p) t → Stands π r t (within I) (level r π p ∷ Lv)
      stand (inj₁ l) = first (here refl) refl l
      stand (inj₂ a) = later (subst (λ J → Ahead J _) atI a)
      by : ∀ sc → Says k m π r [] sc → (∀ h rs n → L.turned (L.burst r π) (sim k m h rs n) ≡ (proj₁ sc ++ L.burst r π ∷ [] , sim k (proj₂ sc) h rs n)) → Goal
      by _ (hush hd) lv with quelled R₁ hd
      ... | _ , _ , e , R₂ = steps (one (quietly tt id lv)) e tt
              (looping (first r π p b H Ls) (rewrote S mem (Hushed.cell hd) (Hushed.from hd) (λ q → near-back q (Hushed.next hd)) (stand (played-on p (Hushed.next hd) loc))) R₂)
      by _ (drop no hd) lv with quelled R₁ hd
      ... | _ , _ , e , R₂ = steps (quietly tt id lv then one (freely (quietly tt id no) (halts-free (halt r)))) e tt
              (looping (first r π p b H Ls) (rewrote S mem (Hushed.cell hd) (Hushed.from hd) (λ q → near-back q (Hushed.next hd)) (stand (played-on p (Hushed.next hd) loc))) R₂)
      by _ (says hs′ eh lv₂ pu₂ _ _ kp w nx fr) lv with step-by o R₁ (λ ()) pu₂
      ... | onwards e _ R₂ = settles eh
        where
          S₂ = subst (Sane _ _ _) (sym kp) (rewrote S mem w fr (λ q → near-back q nx) (stand (played-on p nx loc)))
          settles : hs′ ≡ [] ⊎ hs′ ≡ L.halts r ∷ [] → Goal
          settles (inj₁ refl) = steps (quietly tt id lv then one (quietly tt id lv₂)) e tt (settling none (first r π p b H Ls) S₂ R₂)
          settles (inj₂ refl) = steps (quietly tt id lv then one (quietly tt id lv₂)) e tt (settling (halt r) (first r π p b H Ls) S₂ R₂)

  burst-at : Goal
  burst-at = by (Machine.ready (K m k)) refl
    where
      by : ∀ x → Machine.ready (K m k) ≡ x → Goal
      by nothing e = burst-over (cong (λ z → proj₁ (P.looped (just p) z (pure (K m k)))) e)
      by (just (π′ , κ)) e with κ <ᴷ after p in tk
      ... | false = burst-over (trans (cong (λ z → proj₁ (P.looped (just p) z (pure (K m k)))) e) (cong (λ x → if x then P.push π′ ∷ P.burst (just p) ∷ [] else []) tk))
      ... | true with next-in k e
      ...   | x , j , refl , d with all-look (Running.only top) j (local-near p _ (all-look (see k {T = λ l → ∀ {κ} → due l ≡ just κ → κ <ᴷ after p ≡ true → Local p l} (own-cold o (Reached.inv R₀))) j d tk))
      ...     | refl = burst-more (trans (cong (λ z → P.looped (just p) z (pure (K m k))) e) (cong (λ x → (if x then P.push π ∷ P.burst (just p) ∷ [] else []) , pure (K m k)) tk)) d tk
