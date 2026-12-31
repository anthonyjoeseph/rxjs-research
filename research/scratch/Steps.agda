{-# OPTIONS --safe --guardedness #-}

-- RESEARCH SCRATCH: THE POSITION MAP AS STEPS, ORDER KEPT ONCE.  Today
-- each former builds its own map from plain rows to elaborated rows, cut
-- by cut, and proves pair by pair that it keeps order against whatever
-- stands outside it (`library.TablePos.Twin`, `library.TableFair.Fair`).
-- This asks whether the map can be one translation of positions, label
-- by label, whose order is kept by one theorem.
--
-- A position is a path of labels.  A former says how the labels it owns
-- are rewritten (`Step`): a connect keeps its two children's labels and
-- its source rows' echo; a leaf keeps its items' and its end's; a reader
-- of a shared source goes under the image of the row it reads, at the
-- image of its own subscription, three labels deeper for the `merge` the
-- elaboration wraps it in; and its late end goes under that merge.  A
-- path is translated one step at a time (`Tr`), each step chosen by the
-- path so far.
--
-- ORDER IS KEPT (`tr-lt`), for every pair of translated paths at once.
-- It asks two things of the plain program alone: one kind of node at a
-- path (`one`), and no reader subscribed under another (`readers-apart`).
-- Nothing is asked of the elaboration, and no pair is carried through a
-- former.
--
-- A reader's step holds a translation of its subscription, so the steps
-- and the translation are one mutual family, and so are their proofs.
--
-- Not covered: an instant made by a timer, whose creator is a position
-- translated the same way a reader's subscription is; a flatMap's lane,
-- whose steps depend on the value at its row; a row with no image.
module scratch.Steps where

open import Data.List using ([]; _∷_; _++_; [_])
open import Data.Nat using (ℕ)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)

open import denotation.Position using (Label; Path; ix; sub; last; frame; _∙_; Cmp; lt; eq; gt; lexi; cmpLabel; cmpPath)
open import denotation.Simultaneity using (eqˡ; reflˡ)

-- One path before another at a label both have: neither under the other.
data Apart : Path → Path → Set where
  here  : ∀ {a b r s} → cmpLabel a b ≡ lt → Apart (a ∷ r) (b ∷ s)
  there : ∀ {a r s} → Apart r s → Apart (a ∷ r) (a ∷ s)

-- Apart whatever follows.
apart-++ : ∀ {r s} x y → Apart r s → Apart (r ++ x) (s ++ y)
apart-++ x y (here h)  = here h
apart-++ x y (there h) = there (apart-++ x y h)

-- Apart under one prefix.
same-++ : ∀ ls {x y} → Apart x y → Apart (ls ++ x) (ls ++ y)
same-++ []       h = h
same-++ (l ∷ ls) h = there (same-++ ls h)

-- Paths apart are in order.
apart-lt : ∀ {r s} → Apart r s → cmpPath r s ≡ lt
apart-lt (here {r = r} {s} h)  = cong (λ c → lexi c (cmpPath r s)) h
apart-lt (there {a} {r} {s} h) = trans (cong (λ c → lexi c (cmpPath r s)) (reflˡ a)) (apart-lt h)

-- One prefix compares as what follows it.
pre-++ : ∀ ls x y → cmpPath (ls ++ x) (ls ++ y) ≡ cmpPath x y
pre-++ []       x y = refl
pre-++ (l ∷ ls) x y = trans (cong (λ c → lexi c (cmpPath (ls ++ x) (ls ++ y))) (reflˡ l)) (pre-++ ls x y)

-- What stands at a path of the plain program.
data Kind : Set where
  conn reader leaf row : Kind

module Slice (Node : Path → Kind → Set)
             (one : ∀ {a κ κ′} → Node a κ → Node a κ′ → κ ≡ κ′)
             (readers-apart : ∀ {q q′} → Node q reader → Node q′ reader → cmpPath q q′ ≡ lt → Apart q q′) where

  -- Under the elaborated reader's merge: its second lane.
  inner : Path
  inner = ix 1 ∷ ix 1 ∷ []

  mutual
    -- How a label is rewritten after a path.
    data Step : Path → Label → Path → Set where
      body   : ∀ {p} → Node p conn → Step p (ix 0) [ ix 0 ]
      source : ∀ {p} → Node p conn → Step p (ix 1) [ ix 1 ]
      item   : ∀ {s} (i : ℕ) → Node s leaf → Step s (ix i) [ ix i ]
      done   : ∀ {s} → Node s leaf → Step s last [ last ]
      echo   : ∀ {k} → Node k row → Step k (ix 0) [ ix 0 ]
      read   : ∀ {h q q*} → Node h row → Node q reader → Tr [] q q* → Step h (sub (frame ∙ q)) [ sub (frame ∙ (q* ++ inner)) ]
      late   : ∀ {q} → Node q reader → Step q last (ix 1 ∷ ix 1 ∷ last ∷ [])

    -- A path translated from `a` on.
    data Tr (a : Path) : Path → Path → Set where
      []  : Tr a [] []
      _∷_ : ∀ {l ls r r*} → Step a l ls → Tr (a ++ [ l ]) r r* → Tr a (l ∷ r) (ls ++ r*)

  clash : ∀ {a κ κ′} {X : Set} → Node a κ → Node a κ′ → (κ ≡ κ′ → ⊥) → X
  clash n n′ no = ⊥-elim (no (one n n′))

  -- A step leaves at least one label.
  step-lt : ∀ {a l ls} → Step a l ls → ∀ x → cmpPath [] (ls ++ x) ≡ lt
  step-lt (body _)     x = refl
  step-lt (source _)   x = refl
  step-lt (item _ _)   x = refl
  step-lt (done _)     x = refl
  step-lt (echo _)     x = refl
  step-lt (read _ _ _) x = refl
  step-lt (late _)     x = refl

  mutual
    -- One step a label.
    func : ∀ {a l ls ls′} → Step a l ls → Step a l ls′ → ls ≡ ls′
    func (body _)     (body _)       = refl
    func (body n)     (item _ n′)    = clash n n′ λ ()
    func (body n)     (echo n′)      = clash n n′ λ ()
    func (source _)   (source _)     = refl
    func (source n)   (item _ n′)    = clash n n′ λ ()
    func (item _ n)   (body n′)      = clash n n′ λ ()
    func (item _ n)   (source n′)    = clash n n′ λ ()
    func (item _ _)   (item _ _)     = refl
    func (item _ n)   (echo n′)      = clash n n′ λ ()
    func (done _)     (done _)       = refl
    func (done n)     (late n′)      = clash n n′ λ ()
    func (echo n)     (body n′)      = clash n n′ λ ()
    func (echo n)     (item _ n′)    = clash n n′ λ ()
    func (echo _)     (echo _)       = refl
    func (read _ _ d) (read _ _ d′)  = cong (λ z → [ sub (frame ∙ (z ++ inner)) ]) (tr-func d d′)
    func (late n)     (done n′)      = clash n n′ λ ()
    func (late _)     (late _)       = refl

    -- Two labels in order after one path are rewritten apart, in order.
    mono : ∀ {a l l′ ls ls′} → Step a l ls → Step a l′ ls′ → cmpLabel l l′ ≡ lt → Apart ls ls′
    mono (body _)     (source _)     h = here refl
    mono (body _)     (item _ _)     h = here h
    mono (body _)     (done _)       h = here refl
    mono (body _)     (read _ _ _)   h = here refl
    mono (body _)     (late _)       h = here refl
    mono (source _)   (item _ _)     h = here h
    mono (source _)   (done _)       h = here refl
    mono (source _)   (read _ _ _)   h = here refl
    mono (source n)   (late n′)      h = clash n n′ λ ()
    mono (item _ _)   (body _)       h = here h
    mono (item _ _)   (source _)     h = here h
    mono (item _ _)   (item _ _)     h = here h
    mono (item _ _)   (done _)       h = here refl
    mono (item _ _)   (echo _)       h = here h
    mono (item _ _)   (read _ _ _)   h = here refl
    mono (item _ n)   (late n′)      h = clash n n′ λ ()
    mono (echo _)     (source _)     h = here refl
    mono (echo _)     (item _ _)     h = here h
    mono (echo _)     (done _)       h = here refl
    mono (echo _)     (read _ _ _)   h = here refl
    mono (echo _)     (late _)       h = here refl
    mono (read _ _ _) (done _)       h = here refl
    mono (read n _ _) (late n′)      h = clash n n′ λ ()
    mono (read _ r d) (read _ r′ d′) h = here (apart-lt (apart-++ inner inner (tr-apart d d′ (readers-apart r r′ h))))

    -- One translation a path.
    tr-func : ∀ {a r r* r′*} → Tr a r r* → Tr a r r′* → r* ≡ r′*
    tr-func []      []        = refl
    tr-func (s ∷ t) (s′ ∷ t′) with func s s′
    ... | refl = cong (_ ++_) (tr-func t t′)

    -- Paths apart are translated apart, in order.
    tr-apart : ∀ {a r r′ r* r′*} → Tr a r r* → Tr a r′ r′* → Apart r r′ → Apart r* r′*
    tr-apart (s ∷ t) (s′ ∷ t′) (here h)  = apart-++ _ _ (mono s s′ h)
    tr-apart (s ∷ t) (s′ ∷ t′) (there h) with func s s′
    ... | refl = same-++ _ (tr-apart t t′ h)

  -- ORDER IS KEPT: of two translated paths, the earlier is translated
  -- earlier, one under the other included.
  mutual
    tr-lt : ∀ {a r r′ r* r′*} → Tr a r r* → Tr a r′ r′* → cmpPath r r′ ≡ lt → cmpPath r* r′* ≡ lt
    tr-lt []      (s′ ∷ t′) h = step-lt s′ _
    tr-lt (_∷_ {l} s t) (_∷_ {l′} s′ t′) h = at-label s t s′ t′ (cmpLabel l l′) refl h

    at-label : ∀ {a l l′ ls ls′ r r′ r* r′*} → Step a l ls → Tr (a ++ [ l ]) r r* → Step a l′ ls′ → Tr (a ++ [ l′ ]) r′ r′*
             → ∀ c → cmpLabel l l′ ≡ c → lexi c (cmpPath r r′) ≡ lt → cmpPath (ls ++ r*) (ls′ ++ r′*) ≡ lt
    at-label s t s′ t′ lt e h = apart-lt (apart-++ _ _ (mono s s′ e))
    at-label {l = l} {l′} {ls} {r* = r*} {r′*} s t s′ t′ eq e h with eqˡ l l′ e
    ... | refl with func s s′
    ...   | refl = trans (pre-++ ls r* r′*) (tr-lt t t′ h)
