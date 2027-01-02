{-# OPTIONS --safe --guardedness #-}

-- WHAT THE LIVE RUN DOES NEXT, whatever its top call: a settling runs the
-- machine and starts colds, a first frame plays its cold's script, the
-- instant's ends are told, and the world's clock wakes one (`next`).
open import operation.driver.Scripted using (Memory; module Scripted)
open import operation.driver.Pure using (PureObs; Tape; over; due; opening; module Machine; module World)
open import Data.List using (List; []; _∷_; [_]; _++_; map; length)

module adequacy.Lived.Next (V : Memory) (R : Set) (o : PureObs [] R) where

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
open import adequacy.Lived.Settles V R o using (rested; quelled; apart-at; none-waits; settle-next)
open import adequacy.Lived.Bursts V R o using (burst-at)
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
-- The instant's ends told

private
  -- With no end due, every end is told.
  all-ended : ∀ {I ps m} → All (Each (within I) [] m) ps → (∀ {π A} {t : Tape A} {y} → (π , A , told t) ∈ ps → due t ≡ just (atᴷ y) → instant y ≡ I → ⊥) → All Ended ps
  all-ended {m = m} ea no = tabulate λ {x} i → by x (all-look ea i) i
    where
      by : ∀ x → Each (within _) [] m x → x ∈ _ → Ended x
      by (_ , _ , made _) _         i = tt
      by (_ , _ , told t) (told tl) i with told-due tl
      ... | inj₁ e             = e
      ... | inj₂ (y , d , atI) = ⊥-elim (no i d atI)

  is-ahead : ∀ {I m π A} {r : Made A} → Each (within I) [] m (π , A , made r) → Ahead I (view m (made r))
  is-ahead (made _ (fits _ (later a)))         = a
  is-ahead (made _ (fits _ (first () _ _)))

  within-all : ∀ {I m x} → Each (within I) [] m x → Within I m x
  within-all {x = _ , _ , made _} ea        = is-ahead ea
  within-all {x = _ , _ , told _} (told tl) = tl

  ends-quiet : ∀ {k m} → All Ended (everyK k) → ∀ h rs n → L.turned L.drains (sim k m h rs n) ≡ ([] , sim k m h rs n)
  ends-quiet {k} en h rs n = cong (λ z → L.drained z _) (ends-none k en)

  drains-at : ∀ {I Γ X} {c : Ctx R Γ X} {s q m rs k₀} → let k = ⟨ c , s , absorbed , q ⟩ in
              Sane (within I) [] m (everyK k) → Reached o I rs (P.burst nothing ∷ []) k₀ (K m k) → Next (live (L.drains ∷ L.frees ∷ L.ticks ∷ []) k m) rs k₀
  drains-at {I} {c = c} {s} {q} {m} {rs} {k₀} S R₀ = by (Machine.ready (K m k)) refl
    where
      k = ⟨ c , s , absorbed , q ⟩
      Goal = Next (live (L.drains ∷ L.frees ∷ L.ticks ∷ []) k m) rs k₀
      over-by : (∀ {π A} {t : Tape A} {y} → (π , A , told t) ∈ everyK k → due t ≡ just (atᴷ y) → instant y ≡ I → ⊥) → Goal
      over-by no = falls (one (freely (quietly tt id (ends-quiet {k} en)) frees-free)) (s≤s (s≤s z≤n)) (ticking (calmed S en) R₀)
        where en = all-ended (Sane.each S) no
      by : ∀ x → Machine.ready (K m k) ≡ x → Goal
      by nothing e = over-by λ i d _ → absurd (must-open o (Reached.inv R₀) (tape-in k i) d refl)
        where
          absurd : (Σ (List ℕ) λ π → Σ Key λ κ → Machine.ready (K m k) ≡ just (π , κ) × true ≡ true) → ⊥
          absurd (_ , _ , e′ , _) with trans (sym e) e′
          ... | ()
      by (just (π , κ)) e with next-in k e
      ... | (_ , _ , made r) , j , refl , d = over-by λ {_} {_} {t} {y} i dt atI →
              clash (ahead-past {t = view m (made r)} y (is-ahead (all-look (Sane.each S) j)) d atI) (ready-least o (K m k) e (tape-in k i) dt)
      ... | (_ , _ , told t) , j , refl , d with all-look (Sane.each S) j | hole-of {t = plug c s} j | open-by o {π = π} R₀ (cong (λ z → proj₁ (P.looped nothing z (pure (K m k)))) e)
      ...   | told tl | hole c′ b′ fit refl | J , _ , R₁ with told-due tl
      ...     | inj₁ refl with d
      ...       | ()
      by (just (π , κ)) e | (_ , _ , told t) , j , refl , d | told tl | hole c′ b′ fit refl | J , _ , R₁ | inj₂ (y , dy , atI) with trans (sym dy) d
      ...       | refl with trans (sym (pushed-at o (Reached.inv R₁) e)) atI
      ...         | refl with tells-turn c′ b′ t m fit d
      ...           | tells {B = B} nx lv pu hr th with step-by o R₁ (λ ()) pu
      ...             | onwards e₁ _ R₂ =
                steps (quietly tt id (λ h rs n → cong (λ z → L.drained z (sim k m h rs n)) (trans (ends-as I k (all-map within-all (Sane.each S)) j d) e)) then one (quietly tt id lv)) e₁ tt
                  (settling none ends (subst (Sane _ [] m) (sym th) (retold B (subst (Sane _ [] m) hr S) (told-on nx tl))) R₂)

------------------------------------------------------------------------
-- The clock

  ticks-at : ∀ {I Γ X} {c : Ctx R Γ X} {s q m rs k₀} → let k = ⟨ c , s , absorbed , q ⟩ in
             Sane between [] m (everyK k) → Reached o I rs (P.burst nothing ∷ []) k₀ (K m k) → Next (live (L.ticks ∷ []) k m) rs k₀
  ticks-at {I} {c = c} {s} {q} {m} {rs} {k₀} S R₀ = by (Machine.ready (K m k)) refl
    where
      k = ⟨ c , s , absorbed , q ⟩
      Goal = Next (live (L.ticks ∷ []) k m) rs k₀
      to-end : ∀ {m x} → Each between [] m x → Ended x
      to-end (made _ _)  = tt
      to-end (told refl) = refl
      stray : ∀ {m π A} {r : Made A} → Each between [] m (π , A , made r) → Stray (view m (made r))
      stray (made _ (fits _ (alone st))) = st

      tick-as : ∀ {x} → Machine.ready (K m k) ≡ x → ∀ h rs n → L.turned L.ticks (sim k m h rs n) ≡ L.ticked x (sim k m h rs n)
      tick-as e h rs n = cong (λ z → L.ticked z (sim k m h rs n)) (trans (viewed-as k) e)

      by : ∀ x → Machine.ready (K m k) ≡ x → Goal
      by nothing e = falls (one (quietly tt id (tick-as e))) (s≤s z≤n) (done (pop-by o R₀ (cong (λ z → proj₁ (P.looped nothing z (pure (K m k)))) e)))
      by (just (π , κ)) e with next-in k e
      ... | (_ , _ , told t) , j , refl , d with all-look (Sane.each S) j | d
      ...   | told refl | ()
      by (just (π , κ)) e | (_ , B , made r) , j , refl , d with hole-of {t = plug c s} j | open-by o {π = π} R₀ (cong (λ z → proj₁ (P.looped nothing z (pure (K m k)))) e)
      ...   | hole c′ b′ fit refl | J , _ , R₁ = wakes _ (a-turn (L.drains ∷ L.frees ∷ []) c′ b′ r m fit (apart-at c s {absorbed} {q} c′ b′ r fit S) (none-waits mine d) d)
                (λ h rs n → trans (tick-as e h rs n) (cong (λ z → L.woken π z (sim k m h rs n)) (poke-leaf c s {absorbed} {q} c′ b′ (made r) fit)))
        where
          mine = all-look (Sane.each S) j
          st = stray mine
          sane-on : ∀ {s′ m₁} → Wrote r s′ m m₁ → Word.Next (view m (made r)) (Script.left s′) → Script.from s′ ≡ Script.from (Own r m) → Sane between [] m₁ (everyK k)
          sane-on w nx fr = rewrote S j w fr (λ q → near-back q nx) (alone (stray-on nx st))
          wakes : ∀ sc → Says k m π r (L.drains ∷ L.frees ∷ []) sc → (∀ h rs n → L.turned L.ticks (sim k m h rs n) ≡ L.entersᵐ sc (sim k m h rs n)) → Goal
          wakes _ (hush hd) lv with quelled R₁ hd
          ... | _ , _ , e₁ , R₂ = steps (one (quietly tt id lv)) e₁ tt (ticking (sane-on (Hushed.cell hd) (Hushed.next hd) (Hushed.from hd)) R₂)
          wakes _ (drop no hd) lv with quelled R₁ hd
          ... | _ , _ , e₁ , R₂ =
                steps (quietly tt (λ _ → true) lv then freely (quietly tt id no) (halts-free (halt r)) then one (freely (quietly tt id (ends-quiet {k} (all-map to-end (Sane.each S)))) frees-free)) e₁ tt
                  (ticking (sane-on (Hushed.cell hd) (Hushed.next hd) (Hushed.from hd)) R₂)
          wakes _ (says hs {k′ = k₁} {m₂ = m₂} eh lv₂ pu₂ nsub dy kp w nx fr) lv with step-by o R₁ (λ ()) pu₂
          ... | onwards e₁ _ R₂ = with-halts eh
            where
              b = Lᴸ.next k
              S₂ : Sane between [] m₂ (everyK k₁)
              S₂ = subst (Sane _ _ _) (sym kp) (sane-on w nx fr)
              pos = Conf.pos k₁
              atJ : instant pos ≡ J
              atJ = pushed-at o (Reached.inv R₁) (trans e (cong (λ z → just (π , z)) (just-inj (trans (sym d) dy))))
                where
                  just-inj : ∀ {x y : Key} → just x ≡ just y → x ≡ y
                  just-inj refl = refl

              more : ∀ {hs} → Halts hs → Goes [] (live (L.ticks ∷ []) k m) (live (L.settle b ∷ hs ++ L.drains ∷ L.frees ∷ L.ticks ∷ []) k₁ m₂) → Goal
              more {hs} H g = on k₁ refl
                where
                  on : ∀ k′ → k₁ ≡ k′ → Goal
                  on ⟨ _ , _ , subscribing , _ ⟩ refl = ⊥-elim (nsub refl)
                  on ⟨ _ , _ , rising _ , _ ⟩ refl = steps g e₁ tt (settling H ends (subst (λ J → Sane (within J) [] m₂ (everyK k₁)) atJ (woken pos S₂ (see k₁ {T = Sinceᵀ (after pos)} (Tapes.told o (Reached.inv R₂))) timed)) R₂)
                    where
                      timed : pos ≡ (instant pos ∙ [])
                      timed with st dy
                      ... | _ , refl = refl
                  on ⟨ _ , _ , absorbed , _ ⟩ refl = quiet (settled-as b k₁ m₂)
                    where
                      hu = hush-by o R₁ pu₂ refl
                      quiet : Settled b k₁ m₂ → Goal
                      quiet (stops lv₃ _) = steps (g ⟫ one (freely (quietly tt id lv₃) (halts-free H)) ⟫ one (freely (quietly tt id (ends-quiet {k₁} (all-map to-end (Sane.each S₂)))) frees-free)) e₁ tt (ticking S₂ (pop-by o R₂ hu))
                      quiet (goes _ pu₃ _) with trans (sym hu) (cong proj₁ pu₃)
                      ... | ()
                      quiet (starts () _ _)

              with-halts : hs ≡ [] ⊎ hs ≡ L.halts r ∷ [] → Goal
              with-halts (inj₁ refl) = more none     (quietly tt (λ _ → true) lv then one (quietly tt id lv₂))
              with-halts (inj₂ refl) = more (halt r) (quietly tt (λ _ → true) lv then one (quietly tt id lv₂))

------------------------------------------------------------------------
-- Whatever is on top

next : ∀ {x rs k₀} → Rel x rs k₀ → Next x rs k₀
next (settling H Ls S R₀) = settle-next H Ls S R₀
next (looping {k = k} ends S R₀) with rested k R₀
next (looping {k = ⟨ _ , _ , absorbed , _ ⟩} ends S R₀) | refl = drains-at S R₀
next (looping {k = k} (first r π p b H Ls) S R₀) with rested k R₀
next (looping {k = ⟨ _ , _ , absorbed , _ ⟩} (first r π p b H Ls) S R₀) | refl = burst-at H Ls S R₀
next (ticking {k = k} S R₀) with rested k R₀
next (ticking {k = ⟨ _ , _ , absorbed , _ ⟩} S R₀) | refl = ticks-at S R₀
next (done R₀) = stops refl (none-left o R₀)
