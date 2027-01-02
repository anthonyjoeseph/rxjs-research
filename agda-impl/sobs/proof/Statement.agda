{-# OPTIONS --safe --guardedness #-}

-- THE SIMULTANEOUS SPEC, over the emission set, for every program an author
-- writes, batches at any depth included.  Its two halves meet at a meaning
-- (`sobs.proof.Meaning`) that never mentions the elaboration: there a
-- batch is the values of each instant as one list, said of the run it
-- batches.
--
-- THE ELABORATION RUNS THE MEANING: elaborate the program, and the rows are
-- exactly the ones it means.  So a batch inside a batch, or inside a
-- `switchMap` that drops it, is held to that definition and not to what the
-- elaboration happens to do.
--
-- A BATCH IS THE STAMPS' GROUPING: each batch, stamped with the instant it
-- leaves in, is the grouping of the values it batches, each stamped with
-- the instant it leaves in.  The stamps are the denotation's own
-- (`sobs.proof.Relations`): no program can read one, so the batcher is
-- held to a property of stamps it never sees.
--
-- WHERE A PROGRAM BATCHES NOTHING, what is grouped is plain rxjs's own run.
-- With batches inside it is the meaning's: rxjs has no such operator to be
-- compared with.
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
-- WHERE INSIDE ITS INSTANT A BATCH LEAVES is not a fact of its stamp, and
-- the meaning says it: after every value of the instant and every batch it
-- reads (`sobs.proof.batchSimultaneous.Batch`).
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
module sobs.proof.Statement where

open import Data.Bool using (Bool)
open import Data.List using ([]; [_])
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix)
open import Data.Product using (_×_; Σ; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; sym) renaming (trans to ≡-trans)

open import Tree using (batch-simultaneous)
open import denotation.Position using (root)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (EmissionSet; enter; ⟦_⟧)
open import denotation.Laws.Alike using (_≐_)
open import sobs.implementation.InstEmit using (InstEmit)
open import library.Programs using (Unbatched; timed; events)
open import sobs.implementation.SObs using (SObs; module Elaborate)
open import library.Stamps using (Met; ranked; Closes; Settles; Ends; values; stampedᴰ)
open import sobs.implementation.Operators using (core)
open import sobs.proof.Relations using (batched; batchedObs; joined; stampedᴮ; grouped; Groups; Batches; Erases; EndsWith)
open import sobs.proof.batchSimultaneous.Batches using (batches; batcher-ends)
open import sobs.proof.batchSimultaneous.Carried using (batches-alike; ends-alike)
open import sobs.proof.assembly.Erasure using (erases)
open import sobs.proof.Meaning using (meaning)
open import sobs.proof.assembly.Meant using (meant)

open Elaborate {C = Timeline} ending using (elaborate)

------------------------------------------------------------------------
-- The statement

-- A program's run, elaborated, subscribed at the root.
run : ∀ {A} → SObs [] A → EmissionSet (InstEmit A)
run o = enter (⟦ elaborate (timed o) ⟧ []ᴬ) root

record Spec : Set₁ where
  field
    -- Every program runs what it means.
    runs-meaning : ∀ {A} (o : SObs [] A) → run o ≐ enter (meaning o) root

    -- A batch on top shows the grouping of what the program under it means,
    -- and ends when it does.
    over-batched : ∀ {A} (o : SObs [] A) → Batches (run (batch-simultaneous o)) (enter (meaning o) core) × EndsWith (run (batch-simultaneous o)) (enter (meaning o) core)

    -- Over a program batching nothing, what it runs is plain rxjs, whether
    -- or not its inputs answer by when they are asked.
    over-plain   : ∀ {k A} (o : Unbatched k [] A) → Groups (batched o) (events o)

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
along : ∀ {A} {b b′ x x′} → b ≡ b′ → x ≐ x′ → Batches {A} b′ x × EndsWith b′ x → Batches b x′ × EndsWith b x′
along refl a (bat , en) = batches-alike a bat , ends-alike a en

spec : Spec
spec = record
  { runs-meaning = λ o → meant o root (tt , λ ())
  ; over-batched = λ o → along (same-run o) (meant o core (tt , λ ())) (batches o , batcher-ends o)
  ; over-plain   = λ o → grouping (batches o) (erases o) (batcher-ends o)
  }
