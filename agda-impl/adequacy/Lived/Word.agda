{-# OPTIONS --safe --guardedness #-}

-- WHAT A LIVE RUN KNOWS OF EACH SCRIPT.  A cold still in its first frame
-- has its next step under where it began; every other's sits in an instant
-- of its own, later than the one running (`Ahead`).  What is told as an
-- instant ends says its one value and its end in that instant (`Told`).
-- Each is kept as the script is played on (`played-on`, `stray-on`,
-- `told-on`).
module adequacy.Lived.Word where

open import Data.Bool using (Bool; true; false; _∨_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Properties using (∷ʳ-injectiveˡ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _+_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (m<m+n; <-≤-trans)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import denotation.Events using (Timeline; fixed; Frame; Frame∞; From; From∞; done; quiet; at; emit; stall; close; seat; tape) renaming (ending to endingᵀ)
open import denotation.Position using (Pos; Label; Instant; frame; cascade; Root; nested; fired; ix; last; _∙_; _▸_; _⊕_; _<ⁱ_; cmpInstant; cmpPath; Cmp; lt; eq; gt; lexi; isLt; tick; instant; path; shutAt)
open import denotation.Simultaneity using (frame-first; later-tick; eqⁱ; gtⁱ; reflⁱ)
open import operation.Key using (Key; after; _<ᴷ_; clash; at-after; at-<ᴷ) renaming (at to atᴷ)
open import operation.driver.Pure using (Tape; play; ending; over; due; rest; opening)
open import adequacy.Pushed.Nest using (Local)
open import adequacy.Pushed.Search using (Sinceᵀ)

------------------------------------------------------------------------
-- Instants

private
  tri : ∀ i j → i <ⁱ j ≡ false → (i ≡ j → ⊥) → j <ⁱ i ≡ true
  tri i j h ne with cmpInstant i j in e
  tri i j () ne | lt
  ... | eq = ⊥-elim (ne (eqⁱ i j e))
  ... | gt = cong isLt (gtⁱ i j e)

  -- Of two instants' steps, the earlier instant's.
  before : ∀ i p j q → i <ⁱ j ≡ true → atᴷ (i ∙ p) <ᴷ atᴷ (j ∙ q) ≡ true
  before i p j q h = trans (at-<ᴷ (i ∙ p) (j ∙ q)) (by (cmpInstant i j) h)
    where
      by : ∀ c → isLt c ≡ true → isLt (lexi c (cmpPath p q)) ≡ true
      by lt h = refl

-- A cascade later than an instant.
cascaded : ∀ i {t} e l → tick (i ∙ []) < t → i <ⁱ cascade t e l ≡ true
cascaded frame {t}       e l h = frame-first t e l
cascaded (cascade t d a) e l h = later-tick d e a l h

------------------------------------------------------------------------
-- A script's next step

-- Its next step is an instant of its own; and that is later than `I`.
Stray : ∀ {A} → Tape A → Set
Stray t = ∀ {κ} → due t ≡ just κ → Σ Instant λ J → κ ≡ atᴷ (J ∙ [])

Ahead : Instant → ∀ {A} → Tape A → Set
Ahead I t = ∀ {κ} → due t ≡ just κ → Σ Instant λ J → κ ≡ atᴷ (J ∙ []) × I <ⁱ J ≡ true

strayed : ∀ {I A} {t : Tape A} → Ahead I t → Stray t
strayed h d with h d
... | J , e , _ = J , e

-- Past the whole of an instant's step, an instant of its own is later.
ahead : ∀ y {A} {t : Tape A} → Stray t → Sinceᵀ (after y) t → y ≡ (instant y ∙ []) → Ahead (instant y) t
ahead (I ∙ []) st sn refl d with st d | sn d
... | J , refl | h = J , refl , tri J I (fst {J} h) (λ { refl → same h })
  where
    fst : ∀ {J} → atᴷ (J ∙ []) <ᴷ after (I ∙ []) ≡ false → J <ⁱ I ≡ false
    fst {J} h with J <ⁱ I
    ... | false = refl
    same : atᴷ (I ∙ []) <ᴷ after (I ∙ []) ≡ false → ⊥
    same h = clash (at-after (I ∙ []) []) h

-- A step ahead is not before one of this instant.
ahead-past : ∀ {I A} {t : Tape A} {κ} y → Ahead I t → due t ≡ just κ → instant y ≡ I → atᴷ y <ᴷ κ ≡ true
ahead-past (i ∙ p) h d refl with h d
... | J , refl , less = before i p J [] less

-- It could be the step of a first frame begun at `q`.
Near : Pos → ∀ {A} → Tape A → Set
Near q (play τ u i t fr) = u ≡ nested q
Near q (ending y)        = y ≡ q ⊕ [ last ]
Near q over              = ⊥

local-near : ∀ q {A} (t : Tape A) → Local q t → Near q t
local-near q (play τ u i t fr) (_ , e) = e
local-near q (ending y)        e       = e

unnear : ∀ q {A} (t : Tape A) → Near q t → Sinceᵀ (after q) t → ⊥
unnear q (play τ u i t fr) refl h = clash (at-after q [ ix i ]) (h refl)
unnear q (ending y)        refl h = clash (at-after q [ last ]) (h refl)

private
  no-last : ∀ (xs : List Label) {x} → [] ≡ xs ++ [ x ] → ⊥
  no-last []      ()
  no-last (_ ∷ _) ()

  seat-inj : ∀ p q → p ⊕ [ last ] ≡ q ⊕ [ last ] → p ≡ q
  seat-inj (i ∙ p) (j ∙ q) e with cong instant e
  ... | refl = cong (i ∙_) (∷ʳ-injectiveˡ p q (cong path e))

  timed : ∀ q {J} → (J ∙ []) ≡ q ⊕ [ last ] → ⊥
  timed (i ∙ q) e = no-last q (cong path e)

near-rest : ∀ q {A t} τ u (m : From A t) → Near q (rest τ (u ▸ last) m) → u ≡ nested q
near-rest q τ (nested p)  done        e = cong nested (seat-inj p q e)
near-rest q τ (fired _ _) done        e = ⊥-elim (timed q e)
near-rest q τ u           (at _ _ _)  ()

near-opening : ∀ q p {A} (m : From A 0) → Near q (opening p m) → p ≡ q
near-opening q p done            e    = seat-inj p q e
near-opening q p (at 0 _ _)      refl = refl
near-opening q p (at (suc _) _ _) ()

private
  -- After a first frame: its end, or a step ahead.
  rest-far : ∀ {A t} p (m : From A (suc t)) → Local p (rest (tick p) (p ⊕ [ last ]) m) ⊎ Ahead (instant p) (rest (tick p) (p ⊕ [ last ]) m)
  rest-far p done         = inj₁ refl
  rest-far p quiet        = inj₂ λ ()
  rest-far p@(i ∙ xs) (at t le _) = inj₂ λ { refl → _ , refl , cascaded i (p ⊕ [ last ]) (ix 0) (past i {xs} (<-≤-trans (s≤s z≤n) le)) }
    where
      past : ∀ i {xs} → 0 < t → tick (i ∙ []) < tick (i ∙ xs) + t
      past frame           h = h
      past (cascade _ _ _) h = m<m+n _ h

open-far : ∀ {A} p (m : From A 0) → Local p (opening p m) ⊎ Ahead (instant p) (opening p m)
open-far p done             = inj₁ refl
open-far p quiet            = inj₂ λ ()
open-far p (at 0 _ _)       = inj₁ (refl , refl)
open-far p@(frame ∙ _)         (at (suc t) _ _) = inj₂ λ { refl → _ , refl , cascaded frame {suc t} (p ⊕ [ last ]) (ix 0) (s≤s z≤n) }
open-far p@(cascade _ _ _ ∙ _) (at (suc t) _ _) = inj₂ λ { refl → _ , refl , cascaded (instant p) (p ⊕ [ last ]) (ix 0) (m<m+n _ (s≤s z≤n)) }

------------------------------------------------------------------------
-- A script played on

-- One step on.
data Next {A} : Tape A → Tape A → Set where
  ended : ∀ {y} → Next (ending y) over
  shut  : ∀ {τ u i t fr} → Next (play τ u i t fr) over
  said  : ∀ {τ u i t a fr} → Next (play τ u i t (emit a fr)) (play τ u (suc i) t fr)
  held  : ∀ {τ u i t fr} → Next (play τ u i t (stall fr)) (play τ u (suc i) t (Frame∞.force fr))
  moved : ∀ {τ u i t m} → Next (play τ u i t (close m)) (rest τ (u ▸ last) (From∞.force m))

near-back : ∀ q {A} {s t : Tape A} → Next s t → Near q t → Near q s
near-back q ended  ()
near-back q shut   ()
near-back q said   e = e
near-back q held   e = e
near-back q (moved {τ} {u} {m = m}) e = near-rest q τ u (From∞.force m) e

-- Of a first frame, in it still or ahead of it.
played-on : ∀ p {A} {s t : Tape A} → Next s t → Local p s → Local p t ⊎ Ahead (instant p) t
played-on p ended h             = inj₂ λ ()
played-on p shut  h             = inj₂ λ ()
played-on p said  h             = inj₁ h
played-on p held  h             = inj₁ h
played-on p (moved {m = m}) (refl , refl) = rest-far p (From∞.force m)

private
  deep : ∀ p {l} → (Σ Instant λ J → atᴷ (p ⊕ [ l ]) ≡ atᴷ (J ∙ [])) → ⊥
  deep (i ∙ [])      (J , ())
  deep (i ∙ (_ ∷ _)) (J , ())

stray-on : ∀ {A} {s t : Tape A} → Next s t → Stray s → Stray t
stray-on ended h ()
stray-on shut  h ()
stray-on (said {u = fired _ _}) h refl = _ , refl
stray-on (held {u = fired _ _}) h refl = _ , refl
stray-on (said {u = nested p})  h e    = ⊥-elim (deep p (h refl))
stray-on (held {u = nested p})  h e    = ⊥-elim (deep p (h refl))
stray-on (moved {u = nested p}) h e    = ⊥-elim (deep p (h refl))
stray-on (moved {u = fired _ _} {m = m}) h e with From∞.force m
stray-on (moved {u = fired _ _} {m = m}) h refl | done     = _ , refl
stray-on (moved {u = fired _ _} {m = m}) h ()   | quiet
stray-on (moved {u = fired _ _} {m = m}) h refl | at _ _ _ = _ , refl

------------------------------------------------------------------------
-- What an instant's end is told

-- A frame that says so much and then is done.
data Ends {A t} : Frame A t → Set where
  done : ∀ {m} → From∞.force m ≡ done → Ends (close m)
  says : ∀ {a fr} → Ends fr → Ends (emit a fr)

data Told (I : Instant) {A} : Tape A → Set where
  over   : Told I over
  ending : ∀ {y} → instant y ≡ I → Told I (ending y)
  play   : ∀ {τ p i t fr} → instant p ≡ I → Ends fr → Told I (play τ (nested p) i t fr)

private
  under : ∀ p l → instant (p ⊕ [ l ]) ≡ instant p
  under (i ∙ _) l = refl

told-on : ∀ {I A} {s t : Tape A} → Next s t → Told I s → Told I t
told-on ended h                      = over
told-on shut  h                      = over
told-on said  (play e (says h))      = play e h
told-on held  (play e ())
told-on (moved {m = m}) (play {p = p} e (done d)) rewrite d = ending (trans (under p last) e)

-- Begun as it is asked for.
told-new : ∀ {A} p (a : A) → Told (instant p) (opening (shutAt p) (tape (endingᵀ a) p))
told-new (i ∙ _) a = play refl (says (done refl))

-- It is over, or due in the instant.
told-due : ∀ {I A} {t : Tape A} → Told I t → t ≡ over ⊎ Σ Pos λ y → due t ≡ just (atᴷ y) × instant y ≡ I
told-due over                     = inj₁ refl
told-due (ending e)               = inj₂ (_ , refl , e)
told-due (play {p = p} {i} e _)   = inj₂ (_ , refl , trans (under p (ix i)) e)
