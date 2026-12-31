{-# OPTIONS --safe --guardedness #-}

-- THE BATCHER SHOWS EXACTLY WHAT A BATCH MEANS, whatever it batches: the
-- rows of `batcherᴰ d` subscribed at `p` are `BatchT`'s, of the run of `d`
-- it subscribes there and its own silent rows (`to-batch`, `from-batch`).
-- Asked of `d` are the invariant, that each asking of an instant's end is
-- answered, and that a hang is shown.
module sobs.proof.batchSimultaneous.Batched where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ; _∷_ to _∷ᴬ_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_×_; _,_; proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import Tree using (Obs; map; of; connected; mergeᶠ; switchᶠ)
open import denotation.Position using (Pos; ix; last; shutAt; _⊕_)
open import denotation.Events using (Timeline; ending; ofᴱ)
open import denotation.EmissionSet using (EmissionSet; Den; out; skip; end; pin; hush; held; InE; at-out; on-out; at-end; Few; Ended;
  LaneOf; hot; enter; ⟦_⟧; _≺_; module Op; module Joining; module Scan)
open import denotation.Laws.ColdInv using (cold-inv)
open import denotation.Laws.Connect using (connect-inv)
open import denotation.Laws.FlatInv using (flatMap-inv)
open import denotation.Laws.HotInv using (lawful-hot)
open import denotation.Laws.Modulus using (≺-ext; ≺→≼; ≼-refl)
open import denotation.Laws.TakeInv using (takeWhile-inv)
open import denotation.Laws.Worlds using (InvAt; InvD; Lawful; Ok; Shows; ok-step; _∪ʰ_; ⊕-assoc)
open import denotation.Laws.Worlds.Leaves using (map-inv; scan-inv; of-inv; of-reach; of-end-row)
open import sobs.proof.batchSimultaneous.Batch using (BatchT; marks; leaves; closes; ends; quiet)
open import sobs.proof.batchSimultaneous.Begun using (Ans)
open import sobs.proof.batchSimultaneous.BegunOps using (IsBegin)
open import sobs.proof.batchSimultaneous.Folded using (module Folding)
open import sobs.proof.batchSimultaneous.Heeded using (fB; fH; module Reading)
open import sobs.proof.common.Layers using (module EachLayer; module ScanLayer)
open import sobs.proof.batchSimultaneous.Place using (module Place)
open import sobs.implementation.Operators using (module Operators)
open import sobs.implementation.InstEmit using (IE)
open import library.Spread using (By; by-ext; few-beneath; few-of; few-spread; join-spread; reached)
open import sobs.proof.batchSimultaneous.Told using (both; body)

open Operators {C = Timeline} ending using (Read; emit; over; done; going; Batching; bstep)

------------------------------------------------------------------------
-- The batcher, of a denotation

-- The run handed on, then `done`.
toldᴰ : ∀ {A : Set} → Den (IE A) → Den (Read A)
toldᴰ d = Op.connect d λ h → ⟦ body ⟧ (h ∷ᴬ []ᴬ)

-- What a batcher reads: each emit and what was asked for with it, until
-- the run is done.
readsᴰ : ∀ {A : Set} → Den (IE A) → Den (Read A)
readsᴰ d = Op.takeWhile true going (Op.flatMap switchᶠ fH (toldᴰ d))

foldᴰ : ∀ {A : Set} → Den (IE A) → Den (Batching A)
foldᴰ d = Op.scan bstep ([] , []) (readsᴰ d)

batcherᴰ : ∀ {A : Set} → Den (IE A) → Den (IE (List A))
batcherᴰ d = Op.flatMap (mergeᶠ nothing) (λ b → Op.of (proj₂ b)) (foldᴰ d)

------------------------------------------------------------------------
-- It is lawful where its source is

module _ {A : Set} {H : Pos → Set} where
  fH-inv : ∀ r → InvD H (fH {A} r)
  fH-inv over     = of-inv _
  fH-inv done     = of-inv _
  fH-inv (emit e) = flatMap-inv (mergeᶠ nothing) {f = fB e} {s = Op.of both} (of-inv both) λ { true → cold-inv (ending over) ; false → of-inv _ }

  body-inv : ∀ {t} → Lawful t → InvD (H ∪ʰ t) (⟦ body {A} ⟧ (hot t ∷ᴬ []ᴬ))
  body-inv {t} L = flatMap-inv (mergeᶠ (just 1)) {f = λ c → ⟦ lane c ⟧ (hot t ∷ᴬ []ᴬ)} {s = Op.of both} (of-inv both) λ { true → map-inv emit {hot t} (lawful-hot L) ; false → of-inv _ }
    where
      lane : Bool → Obs Timeline (IE A ∷ []) (Read A)
      lane c = if c then map emit (connected (here refl)) else of (done ∷ [])

  -- Opaque: a consumer needs the laws, never how they were had.
  opaque
    reads-inv : ∀ {d : Den (IE A)} → InvD H d → InvD H (readsᴰ d)
    reads-inv {d} I = takeWhile-inv true going {Op.flatMap switchᶠ fH (toldᴰ d)}
      (flatMap-inv switchᶠ {f = fH} {s = toldᴰ d} (connect-inv {s = d} {F = λ h → ⟦ body ⟧ (h ∷ᴬ []ᴬ)} I body-inv) fH-inv)

    fold-inv : ∀ {d : Den (IE A)} → InvD H d → InvD H (foldᴰ d)
    fold-inv {d} I = scan-inv bstep ([] , []) {readsᴰ d} (reads-inv {d} I)

------------------------------------------------------------------------
-- Row for row

module Rows {A : Set} (d : Den (IE A)) (p : Pos) {H : Pos → Set} (Id : InvD H d) (ok : Ok H p)
  (begun : ∀ {u} → (p ⊕ [ ix 1 ]) ≺ shutAt u → Ans (λ _ → ⊥) IsBegin u (enter d (p ⊕ [ ix 1 ])))
  (sh : Shows (enter d (p ⊕ [ ix 1 ]))) where
  open Place p

  X : EmissionSet (IE A)
  X = enter d src

  W : EmissionSet (IE (List A))
  W = enter (batcherᴰ d) p

  private
    I = Id src (ok-step p ok)
    open Reading d p I using (r-row; r-end; end-read; RRow)
    open Folding d p I begun sh using (folds; Folds; at-emit; at-over; at-done; at-bare; held-acc; over-acc; done-acc)

    Is : InvAt H p (enter (foldᴰ d) p)
    Is = fold-inv {d = d} Id p ok

    one-read : ∀ {y e e′} → enter (readsᴰ d) p y e → enter (readsᴰ d) p y e′ → e ≡ e′
    one-read = InvAt.func (reads-inv {d = d} Id p ok)

    open EachLayer proj₂ (foldᴰ d) p Is using (ln; vis; Vis; vlane; vend; past-under; F; module M) renaming (S to Sc)
    open ScanLayer bstep ([] , []) (readsᴰ d) p one-read using (toSc)

  private
    -- What a step released, in its lane.
    released : ∀ {q st k v} → Folds q st → InE (ofᴱ (ln q) 0 (proj₂ st)) k (out v) → BatchT X W p k (out v)
    released (at-emit h)                    at-out      = marks h
    released (at-emit h)                    (on-out ())
    released (at-over {vs = []} _ _ _ _)    ()
    released (at-over {vs = _ ∷ _} h l g f) at-out      = leaves h l g f
    released (at-over {vs = _ ∷ _} _ _ _ _) (on-out ())
    released (at-done {vs = []} _ _ _ _)    ()
    released (at-done {vs = _ ∷ _} h l x i) at-out      = closes h l x i
    released (at-done {vs = _ ∷ _} _ _ _ _) (on-out ())
    released (at-bare _ _)                  ()

    told-end : ∀ {y} → RRow y end → BatchT X W p y end
    told-end (r-end x) = ends x

    told : ∀ {k q e} → Vis k q e → BatchT X W p k e
    told (vlane (Scan.sval a , _) y) = released (folds a) y
    told (vend (Scan.send r , _))    = told-end (r-row r tt)

  -- What the batcher shows, a batch means.
  to-batch : ∀ {k e} → W k e → BatchT X W p k e
  to-batch {e = skip}  w = quiet w hush
  to-batch {e = pin _} w = quiet w held
  to-batch {e = out _} w = told (proj₂ (vis w tt))
  to-batch {e = end}   w = told (proj₂ (vis w tt))

  private
    shape : Pos → List Pos
    shape s = (s ⊕ [ ix 0 ]) ∷ (s ⊕ [ last ]) ∷ []

    -- A step releases one emit at most.
    in-shape : ∀ {q st} → Sc q (out st) → ∀ s {k e} → enter (F st) s k e → k ∈ shape s × By s k
    in-shape (Scan.sval a , _) s = go (folds a)
      where
        one : ∀ {x : IE (List A)} {k e} → enter (Op.of (x ∷ [])) s k e → k ∈ shape s × By s k
        one (at-out , _)        = here refl , by-ext s [ ix 0 ]
        one (on-out at-end , _) = there (here refl) , by-ext s [ last ]

        none : ∀ {k e} → enter (Op.of {A = IE (List A)} []) s k e → k ∈ shape s × By s k
        none (at-end , _) = there (here refl) , by-ext s [ last ]

        go : ∀ {q st k e} → Folds q st → enter (F st) s k e → k ∈ shape s × By s k
        go (at-emit _)                    = one
        go (at-over {vs = []} _ _ _ _)    = none
        go (at-over {vs = _ ∷ _} _ _ _ _) = one
        go (at-done {vs = []} _ _ _ _)    = none
        go (at-done {vs = _ ∷ _} _ _ _ _) = one
        go (at-bare _ _)                  = none

    few : ∀ {w} → Few Sc w → Few M.JoinT w
    few = few-spread (join-spread F Sc (λ _ → ⊤) (λ _ _ → ⊥) shape in-shape)

    -- What a step released, first in its lane.
    shown : ∀ {q vs x xs} → Sc q (out (vs , x ∷ xs)) → W (shows q) (out x)
    shown {q} {_} {x} {xs} s = reached (Joining.lane s tt ((at-out , of-reach (ln q) 0 (x ∷ xs) {shows q} {out x}) , ≺-ext (ln q) []) (λ ()) tt)
      (few (subst (Few Sc) (sym (⊕-assoc q [ ix 1 ] [ ix 0 ])) (few-beneath {X = Sc} (InvAt.flat Is) {q} (ix 1 ∷ ix 0 ∷ []) s (few-of (foldᴰ d) p s tt))))

    -- The fold's end is the batch's: every lane ended before it.
    ended : ∀ {c} → Sc c end → W c end
    ended {c} s = reached (Joining.oend s over-by) (few (few-of (foldᴰ d) p s tt))
      where
        lane : ∀ {q st} → Sc q (out st) → q ≺ c → Ended (LaneOf F q st) c
        lane {q} {st} y lt = ln q ⊕ [ last ] , ((of-end-row (ln q) 0 (proj₂ st) , of-reach (ln q) 0 (proj₂ st) {ln q ⊕ [ last ]} {end}) , ≺-ext (ln q) []) ,
          ≺→≼ {ln q ⊕ [ last ]} {c} (subst (_≺ c) (sym (⊕-assoc q [ ix 1 ] [ last ])) (past-under y s lt (ix 1 ∷ last ∷ [])))

        over-by : M.Done c
        over-by = (c , s , ≼-refl {c}) , λ y _ lt _ → lane y lt

  -- And the other way.
  from-batch : ∀ {k e} → BatchT X W p k e → W k e
  from-batch (marks h)          = shown (toSc (Scan.sval (held-acc h)))
  from-batch (leaves h l g f)   = shown (toSc (Scan.sval (over-acc h l g f)))
  from-batch (closes h l x i)   = shown (toSc (Scan.sval (done-acc h l x i)))
  from-batch (ends x)           = ended (toSc (Scan.send (end-read x)))
  from-batch (quiet w _)        = w
