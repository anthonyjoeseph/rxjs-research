{-# OPTIONS --safe --guardedness #-}

-- THE SIMULTANEOUS SPEC, over the emission set, in one statement:
-- elaborate the author's program, put `batchSimultaneous` on top, and the
-- batched run, each batch stamped with the instant it leaves in, is the
-- spec's grouping of the plain run, each value stamped with the instant
-- it leaves in.  The stamps are the denotation's own
-- (`simultaneous.Relations`): no program can read one, so the batcher is
-- held to a property of stamps it never sees.
--
-- A PROGRAM MAY BATCH INSIDE ITSELF, and be batched again: the batches
-- of the outer are the grouping of what the inner's program runs, inner
-- batches its values.  That run is the elaborated one: plain rxjs has no
-- `batchSimultaneous` to compare it with.  Where the program batches
-- nothing it does, and the grouping is of the plain run.
--
-- WHAT ONE EQUATION CLOSES.  Elaborating every program to `empty` fails
-- it: the grouping is not empty.  Stamping every emit alike fails it:
-- one batch where the grouping has one per instant.  Releasing a batch
-- late fails it: a batch released in the next instant carries that
-- instant's stamp, and no row of the grouping does.  Restamping a batch
-- to its release instant cannot be written: the stamp is read off the
-- batch's own position.  Holding a value to a later instant inside the
-- elaboration fails it: the plain run's stamps are the plain program's,
-- which the elaboration never touches.
--
-- WHAT IT DOES NOT PIN: where inside its instant a batch leaves, past the
-- instant's last value.  The batcher releases when its instant is over,
-- and the equation asks only that the batch leave within it, after its
-- last value.
--
-- AN INSTANT'S END IS A FACT OF THE ROWS, NOT OF WHAT IS SHOWN: work no
-- subscriber sees (a skip, a pin) still runs in some instant, so an
-- instant is left by every row past it.  Those are read off the emission
-- set directly, over its reached rows (`Seen`), never through a reader.
--
-- EACH DIRECTION IS OVER PREFIXES, since a run need not end: what has
-- come out is within what the grouping allows, and everything the
-- grouping allows, once its instant is over, comes out.  A prefix is what
-- a subscriber is shown first (`denotation.Read.Meets`), the reader
-- adequacy reads by.
module simultaneous.Statement where

open import Data.Bool using (Bool)
open import Data.List using ([]; [_])
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix)
open import Data.Product using (_×_; Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; sym) renaming (trans to ≡-trans)

open import Tree using (batch-simultaneous)
open import denotation.Position using (root)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (EmissionSet; enter; ⟦_⟧)
open import simultaneous.InstEmit using (InstEmit)
open import simultaneous.SObs using (SObs; Unbatched; timed; module Elaborate)
open import simultaneous.Relations using (events; elaborated; batched; batchedObs; Met; ranked; Closes; Settles; Ends; joined; values; stampedᴰ; stampedᴮ; grouped;
  Groups; Batches; Erases; EndsWith)
open import simultaneous.Batches using (batches; batcher-ends)
open import simultaneous.Erasure using (erases)

open Elaborate {C = Timeline} ending using (elaborate)

------------------------------------------------------------------------
-- The statement

-- A program's run, elaborated, subscribed at the root.
run : ∀ {A} → SObs [] A → EmissionSet (InstEmit A)
run o = enter (⟦ elaborate (timed o) ⟧ []ᴬ) root

record Spec : Set₁ where
  field
    -- `batch-simultaneous` over any program, batches inside it included,
    -- shows the grouping of what that program runs, and ends when it does.
    over-batched : ∀ {A} (o : SObs [] A) → Batches (run (batch-simultaneous o)) (elaborated o) × EndsWith (run (batch-simultaneous o)) (elaborated o)

    -- Over a program batching nothing, what it runs is plain rxjs.
    over-plain   : ∀ {A} (o : Unbatched [] A) → Groups (batched o) (events o)

-- A batched prefix is within the grouping of an elaborated prefix, which
-- erases, stamp for stamp, to a plain one; and back.  At the end, the
-- values: the batcher ends with the elaborated run, which ends with the
-- plain one.  Composed over the three runs as variables, so no proof's
-- body is ever unfolded to check the composition.
grouping : ∀ {A} {b x} {e : EmissionSet A} → Batches b x → Erases x e → EndsWith b x → Groups b e
grouping {b = b} {x} {e} bat era bend = sound , complete , ends-out , ends-in
  where
    sound : ∀ {rs} → Met (ranked b) rs →
            Σ _ λ rs′ → Σ Bool λ ov → Met (ranked e) rs′ × Settles [_] e rs′ ov ×
            Prefix _≡_ (stampedᴮ rs) (grouped ov (stampedᴰ rs′))
    sound {rs} m with proj₁ bat m
    ... | rx , ov , mx , cl , p with proj₁ era {ov = ov} mx cl
    ...   | rs′ , me , cl′ , eq = rs′ , ov , me , cl′ , subst (λ ys → Prefix _≡_ (stampedᴮ rs) (grouped ov ys)) eq p

    complete : ∀ {rs′ ov} → Met (ranked e) rs′ → Closes [_] e rs′ ov →
               Σ _ λ rs → Met (ranked b) rs × Prefix _≡_ (grouped ov (stampedᴰ rs′)) (stampedᴮ rs)
    complete {rs′} {ov} m cl with proj₁ (proj₂ era) {ov = ov} m cl
    ... | rx , mx , clx , eq with proj₂ bat {ov = ov} mx clx
    ...   | rs , mb , p = rs , mb , subst (λ ys → Prefix _≡_ (grouped ov ys) (stampedᴮ rs)) (sym eq) p

    ends-out : ∀ {rs} → Met b rs → Ends rs → Σ _ λ rs′ → Met e rs′ × Ends rs′ × joined rs ≡ values rs′
    ends-out m en with proj₁ bend m en
    ... | rx , mx , ex , eq with proj₁ (proj₂ (proj₂ era)) mx ex
    ...   | rs′ , me , es , eq′ = rs′ , me , es , ≡-trans eq eq′

    ends-in : ∀ {rs′} → Met e rs′ → Ends rs′ → Σ _ λ rs → Met b rs × Ends rs × values rs′ ≡ joined rs
    ends-in m en with proj₂ (proj₂ (proj₂ era)) m en
    ... | rx , mx , ex , eq with proj₂ bend mx ex
    ...   | rs , mb , eb , eq′ = rs , mb , eb , ≡-trans eq eq′

-- A batch on top of a program elaborates to the batcher over it: said of
-- the programs, so their meanings are never unfolded to compare them.
on-top : ∀ {A} (o : SObs [] A) → elaborate (timed (batch-simultaneous o)) ≡ batchedObs o
on-top o = refl

-- So the two run the same.
same-run : ∀ {A} (o : SObs [] A) → run (batch-simultaneous o) ≡ batched o
same-run o = cong (λ p → enter (⟦ p ⟧ []ᴬ) root) (on-top o)

-- Carried between runs as variables, as `grouping` is.
along : ∀ {A} {b b′ x} → b ≡ b′ → Batches {A} b′ x × EndsWith b′ x → Batches b x × EndsWith b x
along refl held = held

spec : Spec
spec = record
  { over-batched = λ o → along (same-run o) (batches o , batcher-ends o)
  ; over-plain   = λ o → grouping (batches o) (erases o) (batcher-ends o)
  }
