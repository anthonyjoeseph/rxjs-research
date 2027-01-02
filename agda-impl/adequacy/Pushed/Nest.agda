{-# OPTIONS --safe --guardedness #-}

-- PUSHES INSIDE PUSHES.  A delivery at `e` is settled under the least
-- mark owed as it arrived, `b`; a cold begun meanwhile at `p` pushes its
-- first frame from there, each of its values settled in turn.  So at
-- every level a mark is fresh under that level's delivery or past its
-- bound, and a tape is the one begun there, still in its first frame, or
-- has its next step past the whole of the delivery.
module adequacy.Pushed.Nest where

open import Data.Bool using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.Maybe using (Maybe; just; nothing) renaming (map to mapᴹ)
open import Data.Nat using (suc; _+_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (<-irrefl; m<m+n; <-≤-trans)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import denotation.Events using (Timeline; fixed; From; done; quiet; at; seat; tape) renaming (ending to endingᵀ)
open import denotation.Position using (Pos; ix; last; tick; nested; fired; _▸_; _⊕_; _∙_; frame; cascade; instant)
open import denotation.Simultaneity using (earlier-tick)
open import operation.Key using (Key; after; _<ᴷ_; clash; at-after) renaming (at to atᴷ)
open import operation.driver.Pure using (Tape; play; ending; over; due; rest; opening)
open import adequacy.Pushed.Search using (Past; Sinceᵀ)
open import adequacy.Pushed.Stack using (module Stack)
open import adequacy.Pushed.Under using (Under; Fresh; fresh-under; under-trans; past-down; later-past; shut-past)

------------------------------------------------------------------------
-- A tape in its first frame, or past it

-- The tape of a cold begun at `p`, its next step under `p` still.
Local : Pos → ∀ {A} → Tape A → Set
Local p (play τ u i t fr) = τ ≡ tick p × u ≡ nested p
Local p (ending y)        = y ≡ p ⊕ [ last ]
Local p over              = ⊥

-- Its next step is past the whole of every position `p` is under.
Clear : Pos → ∀ {A} → Tape A → Set
Clear p l = ∀ {e} → Under e p → Sinceᵀ (after e) l

-- A first frame's step is not past where it began.
unlocal : ∀ p {A} (l : Tape A) → Local p l → Sinceᵀ (after p) l → ⊥
unlocal p (play τ u i t fr) (_ , refl) h = clash (at-after p [ ix i ]) (h refl)
unlocal p (ending y)        refl       h = clash (at-after p [ last ]) (h refl)
unlocal p over              ()         h

private
  tick-⊕ : ∀ e ys → tick (e ⊕ ys) ≡ tick e
  tick-⊕ (frame ∙ _)         ys = refl
  tick-⊕ (cascade _ _ _ ∙ _) ys = refl

  -- A later frame's step.
  later : ∀ p {t} e → 0 < t → ∀ {A fr} → Clear p (play {A} (tick p) (fired (tick p + t) e) 0 t fr)
  later p {t} e₀ 0<t {e = e} (ys , _ , eq) refl =
    later-past e (cascade (tick p + t) e₀ (ix 0) ∙ []) (earlier-tick e e₀ (ix 0) [] lt) (apart e lt)
    where
      lt : tick e < tick p + t
      lt = subst (_< tick p + t) (trans (cong tick eq) (tick-⊕ e ys)) (m<m+n (tick p) 0<t)
      apart : ∀ e → tick e < tick p + t → instant e ≡ cascade (tick p + t) e₀ (ix 0) → ⊥
      apart (_ ∙ _) lt refl = <-irrefl refl lt

-- After its first frame, the end it owes or a later frame.
rest-ok : ∀ {A t} p (m : From A (suc t)) → Local p (rest (tick p) (p ⊕ [ last ]) m) ⊎ Clear p (rest (tick p) (p ⊕ [ last ]) m)
rest-ok p done        = inj₁ refl
rest-ok p quiet       = inj₂ λ _ ()
rest-ok p (at t le fr) = inj₂ (later p (p ⊕ [ last ]) (<-≤-trans (s≤s z≤n) le) {fr = fr})

open-ok : ∀ {A} p (x : Timeline A) → Local p (opening (seat x p) (tape x)) ⊎ Clear p (opening (seat x p) (tape x))
open-ok p (fixed done)            = inj₁ refl
open-ok p (fixed quiet)           = inj₂ λ _ ()
open-ok p (fixed (at 0 _ _))       = inj₁ (refl , refl)
open-ok p (fixed (at (suc t) _ fr)) = inj₂ (later p (p ⊕ [ last ]) (s≤s z≤n) {fr = fr})
open-ok p (endingᵀ a)             = inj₂ λ { u refl → shut-past [ ix 0 ] u }

------------------------------------------------------------------------
-- The levels

-- The bound a loop of pushes runs up to: past where its cold began, or,
-- the clock's, with nothing owed.
bnd : Maybe Pos → Maybe Key
bnd = mapᴹ after

Beneath : Maybe Pos → Pos → Set
Beneath nothing  e = ⊤
Beneath (just p) e = Under p e

beneath-trans : ∀ q {e p} → Beneath q e → Under e p → Beneath q p
beneath-trans nothing  _ _ = tt
beneath-trans (just _) h u = under-trans h u

-- A delivery at `e` settled under `b`, as a loop of pushes makes it.
record Held (q : Maybe Pos) (e : Pos) (b : Maybe Key) : Set where
  constructor held
  field
    place : Beneath q e
    lower : ∀ {κ} → Past b κ → Past (bnd q) κ

module _ {R : Set} where
  open Stack R using (Frame; settle; burst; takes?)

  -- What a loop of pushes was begun from: the clock, or a cold begun at
  -- `p` while a delivery at `e` was settling.
  data Nest : Maybe Pos → List Frame → Set₁ where
    clock  : Nest nothing []
    inside : ∀ {q fs e b p} → Nest q fs → Held q e b → Under e p → Nest (just p) (settle b ∷ burst q ∷ fs)

  mutual
    -- Every level's word on a mark, and on a tape.
    MN : ∀ {q fs} → Nest q fs → Key → Set
    MN clock                       κ = ⊤
    MN (inside {e = e} {b} N _ _) κ = MR N e b κ

    MR : ∀ {q fs} → Nest q fs → Pos → Maybe Key → Key → Set
    MR N e b κ = (Fresh e κ ⊎ Past b κ) × MN N κ

  TN : ∀ {q fs} → Nest q fs → ∀ {A} → Tape A → Set
  TN clock                       l = ⊤
  TN (inside {e = e} {p = p} N _ _) l = Local p l ⊎ (Sinceᵀ (after e) l × TN N l)

  TR : ∀ {q fs} → Nest q fs → Pos → ∀ {A} → Tape A → Set
  TR N e l = Sinceᵀ (after e) l × TN N l

  mn-fresh : ∀ {q fs} (N : Nest q fs) {e} κ → Beneath q e → Fresh e κ → MN N κ
  mn-fresh clock                             κ _ f = tt
  mn-fresh (inside {q} N (held bn _) u) κ v f =
    inj₁ (fresh-under κ (under-trans u v) f) , mn-fresh N κ (beneath-trans q bn (under-trans u v)) f

  tn-clear : ∀ {q fs} (N : Nest q fs) {p A} {l : Tape A} → Beneath q p → Clear p l → TN N l
  tn-clear clock                     _ h = tt
  tn-clear (inside {q} N (held bn _) u) v h = inj₂ (h (under-trans u v) , tn-clear N (beneath-trans q bn (under-trans u v)) h)

  tn-over : ∀ {q fs} (N : Nest q fs) {A} → TN N {A} over
  tn-over clock          = tt
  tn-over (inside N _ _) = inj₂ ((λ ()) , tn-over N)

  -- A cold begun under a delivery.
  tn-new : ∀ {q fs e b p} (N : Nest q fs) (h : Held q e b) (u : Under e p) {A} (x : Timeline A)
         → TN (inside N h u) (opening (seat x p) (tape x))
  tn-new {q} {p = p} N h u x with open-ok p x
  ... | inj₁ lc = inj₁ lc
  ... | inj₂ cl = inj₂ (cl u , tn-clear N (beneath-trans q (Held.place h) u) cl)

  ----------------------------------------------------------------------
  -- A tape's turn taken

  private
    -- The tape a first frame's loop takes from is its own cold's.
    mine : ∀ {q fs e b p} (N : Nest q fs) (h : Held q e b) (u : Under e p) {A} {l : Tape A} {κ}
         → TN (inside N h u) l → due l ≡ just κ → κ <ᴷ after p ≡ true → Local p l
    mine N h u         (inj₁ lc)      d lt = lc
    mine N h u {κ = κ} (inj₂ (s , _)) d lt = ⊥-elim (clash lt (past-down κ u (s d)))

  -- A frame's next step is beneath its loop, and every later state of its
  -- tape keeps every level's word.
  play-on : ∀ {q fs} (N : Nest q fs) {A} τ u i t fr → TN N (play {A} τ u i t fr) → takes? q (atᴷ (u ▸ ix i)) ≡ true
          → Beneath q (u ▸ ix i) × (∀ j t′ fr′ → TN N (play {A} τ u j t′ fr′)) × (∀ {s} (m : From A (suc s)) → TN N (rest τ (u ▸ last) m))
  play-on clock τ u i t fr h lt = tt , (λ _ _ _ → tt) , λ _ → tt
  play-on (inside {q} {p = p} N hd u) τ r i t fr h lt with mine N hd u h refl lt
  ... | refl , refl = ([ ix i ] , tt , refl) , (λ _ _ _ → inj₁ (refl , refl)) , on
    where
      on : ∀ {s} (m : From _ (suc s)) → TN (inside N hd u) (rest τ (r ▸ last) m)
      on m with rest-ok p m
      ... | inj₁ lc = inj₁ lc
      ... | inj₂ cl = inj₂ (cl u , tn-clear N (beneath-trans q (Held.place hd) u) cl)

  ending-on : ∀ {q fs} (N : Nest q fs) {A} y → TN N (ending {A} y) → takes? q (atᴷ y) ≡ true → Beneath q y
  ending-on clock             y h lt = tt
  ending-on (inside N hd u) y h lt with mine N hd u h refl lt
  ... | refl = [ last ] , tt , refl
