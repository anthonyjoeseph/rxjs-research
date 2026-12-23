module Thy where

-- NESTED: a GHC pragma inside an Agda one, whose first `#-}` is not its close.
{-# FOREIGN GHC {-# LANGUAGE StrictData #-} #-}

postulate Nat : Set

-- WIRED: applied by a real body that Main reaches.
good-lemma : Nat → Nat
good-lemma x = x

-- PASSED-ONLY: its ONLY use is as a bare argument to a postulate.
bad-lemma : Nat → Nat
bad-lemma x = x

-- NESTED VALUE COMPUTATION: `nested` is applied inside parens to build a
-- value, NOT handed over as a proof.  Must keep its reachability.
nested : Nat → Nat
nested x = x

postulate parent-core : (Nat → Nat) → Nat → Nat

-- PASSED-ONLY VIA ETA.  CLAUDE.md MANDATES `(λ {n} → f {n})` for any lemma
-- with implicits, so this is the form R2 most needs to see — and the parens
-- used to hide it, which is how `merge-cert` kept a route home for months
-- while being an ingredient of nothing (2026-08-18).  Must be REPORTED.
eta-lemma : Nat → Nat
eta-lemma x = x

-- COMPUTED INSIDE A LAMBDA: the arrow's right-hand side is an APPLICATION,
-- not a bare head, so the lambda builds a value rather than passing a proof.
-- Must keep its reachability.
computed : Nat → Nat
computed x = x

postulate eta-parent : (Nat → Nat) → (Nat → Nat) → Nat → Nat

-- A GAP INSIDE A SEAL.  A nested block opener must be sliced off the
-- STRIPPED line: slicing the raw one cuts the keyword's length off a line
-- that starts with indent, leaving a tail of the keyword itself.  That
-- tail is non-empty, so it registers as a phantom member and the block is
-- never recursed into — every real member is then invisible to the
-- ledger, which is a postulate hiding inside an `abstract`.
abstract
  postulate
    sealed-gap : Nat → Nat

other : Nat → Nat
other y = good-lemma (sealed-gap (via-with y))

-- USED ONLY INSIDE A `with` ARM.  A column-0 `... | p = body` continues the
-- clause above it, so it has to be a registered head or its lines are
-- mis-attributed to the definition above — but registering every arm under
-- ONE shared `...` node left that node with no route home, and a helper
-- whose only consumers are `with` arms read as dead (measured in
-- agda/evidence/refuted).  Neither of these may be reported.
postulate Two : Set
postulate decide : Nat → Two

consume : Two → Nat → Nat
consume t x = x

with-only : Nat → Nat
with-only x = x

via-with : Nat → Nat
via-with x with decide x
... | d = consume d (with-only x)

-- COPATTERNS.  `Pair.fst cop-pair = …` is a clause OF `cop-pair`, not a
-- definition of `Pair.fst`: its body's uses are `cop-pair`'s.
record Pair : Set where
  field fst : Nat → Nat

cop-helper : Nat → Nat
cop-helper x = x

cop-pair : Pair
Pair.fst cop-pair = cop-helper

-- The value of an argument, `Pick.snd (cop-of n) = …`, is `cop-of`'s,
-- though the projection is only ever read opened.
record Pick : Set where
  field snd : Nat → Nat

arg-helper : Nat → Nat
arg-helper x = x

cop-of : Nat → Pick
Pick.snd (cop-of n) = arg-helper

read-pick : Pick → Nat → Nat
read-pick p = snd
  where open Pick p

top-line : Nat → Nat
top-line z = Pair.fst cop-pair (read-pick (cop-of z) (other (parent-core bad-lemma
                     (nested (both-mods
                       (eta-parent (λ w → eta-lemma w)
                                   (λ w → computed (nested w)) z))))))

-- MODULE APPLICATIONS.  `module M = F args` is a BINDING, not a scope: the
-- names on its right are real uses, and a scanner that skips the line hands
-- them no consumer.  Both loops must see it — `via-top` exercises the
-- file-level scan, `via-mod` the nested one, which is the case that bit
-- (2026-08-18: `module V = Walk … burstH` was `burstH`'s only consumer, and
-- skipping it reported a 39-name LIVE cluster as dead).
module Box (f : Nat → Nat) where
  run : Nat → Nat
  run x = f x

via-top : Nat → Nat
via-top x = x

module TopInst = Box via-top

module Scope where
  via-mod : Nat → Nat
  via-mod x = x

  module Inst = Box via-mod

  -- the same, one scope down: the NESTED scanner registers arms too
  nested-with-only : Nat → Nat
  nested-with-only x = x

  via-nested-with : Nat → Nat
  via-nested-with x with decide x
  ... | d = consume d (nested-with-only x)

  -- A MODULE INSIDE A MODULE IS A SCOPE TOO: its members must be
  -- registered, or `deep-dead` hides and `deep-live`'s uses are charged to
  -- whatever was declared above it
  module Deep (k : Nat) where
    deep-dead : Nat → Nat
    deep-dead x = x

    deep-live : Nat → Nat
    deep-live x = x

both-mods : Nat → Nat
both-mods w = TopInst.run (Scope.Inst.run (Scope.via-nested-with (Scope.Deep.deep-live w w)))

-- MODULE ARGUMENT ARM.  `import-arg` is passed to `Param` on the import line
-- and used NOWHERE else, so it is reachable only if the scanner reads module
-- arguments.  Before it did, the real tree reported `plainPalette` as dead
-- while the entire evaluator ran at it -- `open import Rx.Slots plainPalette`.
-- The `using` clause beside it must still confer nothing: that exclusion is
-- what `depth-capped` proved load-bearing in 2026-08.
import-arg : Nat → Nat
import-arg x = x

open import Param import-arg using (apply)

via-import-arg : Nat → Nat
via-import-arg w = apply (both-mods w)

-- A HEADER LONGER THAN A WINDOW.  The `where` of a module whose telescope
-- runs many lines must still be found, or its whole body, postulates
-- included, is invisible to the ledger.
module Long (a₀ : Nat)
            (a₁ : Nat)
            (a₂ : Nat)
            (a₃ : Nat)
            (a₄ : Nat)
            (a₅ : Nat)
            (a₆ : Nat)
            (a₇ : Nat)
            (a₈ : Nat)
            (a₉ : Nat)
            (a₁₀ : Nat)
            (a₁₁ : Nat)
            (a₁₂ : Nat)
            (a₁₃ : Nat) where
  postulate
    long-gap : Nat → Nat
