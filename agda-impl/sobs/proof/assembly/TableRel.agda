{-# OPTIONS --safe --guardedness #-}

-- THE POSITION MAP, PER SUBTERM.  A subterm's plain cuts and its
-- elaborated cuts, subscribed at `s` and `s*`, correspond along a map of
-- positions per cut (`Rel`), read off the cuts' tables and never
-- asserted: the map, the late placement, the correspondence of the two
-- tables at each cut, and the lifting facts that carry agreement between
-- cuts across it.  `rel` builds the record by recursion over the tree,
-- each former's case from its children's, in any environment whose hots
-- are related as the record relates them (`sobs.proof.common.TableEnv`): a
-- `connected` meets its hot through the environment, and a `connect`
-- relates the plain hot to the elaborated one for its body.
--
-- Each case touches only its own operator: a one-to-one former carries
-- its child's record through its operator's table (`map-tab`,
-- `scan-tab`, `take-tab`, `defer-tab`) and its child's order facts
-- through the rows it keeps; `flatMap` and `connect` take their
-- children's records for every environment, so their cases never unfold
-- a child's elaboration.
module sobs.proof.assembly.TableRel where

open import Data.Nat using (zero; suc)

open import Tree using (LaterOf; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Events using (Timeline; ending)
open import library.Programs using (when; Unbatched; fixedˢ; plain; timedˡ)
open import sobs.implementation.SObs using (module Elaborate)
open import sobs.proof.common.RelRecord using (same; φ≡; nl→; lt→; put→)
open import sobs.proof.common.Full using (Full; Coh)
open import sobs.proof.connect.JoinedRead using (module JoinedRead; joined-coh)
open import sobs.proof.assembly.TableFormers using (map-rel; map-coh; scan-rel; scan-coh; take-rel; take-coh; defer-rel; defer-coh; cold-rel; cold-coh; of-rel; of-coh; empty-rel; empty-coh; spin-rel; spin-coh)
open import sobs.proof.flatMap.FlatRel using (flat-rel; flat-coh)
open import sobs.proof.connect.ConnRel using (conn-rel; conn-coh)

open Elaborate {C = Timeline} ending using (elab; elabˡ)

------------------------------------------------------------------------
-- Every author subterm

-- EVERY AUTHOR SUBTERM'S CUTS CORRESPOND.  An author's cold only: a
-- `fresh` cold emits the position it is subscribed at, and its
-- elaboration is subscribed deeper, so no map matches its value to the
-- plain one.
rel : ∀ {k Γ A} n (o : Unbatched k Γ A) → Full n (plain o) (λ ρι → elab ρι (plain o))

-- EVERY AUTHOR SUBTERM'S MAP AND LATE ROWS ARE ITS SUBSCRIPTIONS' (`Coh`): a leaf's map
-- reads no environment, a one-to-one former's is its child's through its
-- table, a `connected`'s is its hot's, and a `flatMap`'s and a
-- `connect`'s are their children's.
rel-coh : ∀ {k Γ A} n (o : Unbatched k Γ A) → Coh n (plain o) (rel n o)

rel {k} n (cold (fixedˢ m)) = cold-rel n (λ t → m (when k t))
rel n empty             = empty-rel n
rel n (of xs)           = of-rel n xs
rel n (map f s)         = map-rel n f (plain s) (rel n s)
rel n (scan f z s)      = scan-rel n f z (plain s) (rel n s)
rel n (takeWhile i q s) = take-rel n i q (plain s) (rel n s)
rel n (flatMap op f s)  = flat-rel n op (λ a → plain (f a)) (plain s) (rel n s) (λ a → rel n (f a)) (λ a → rel-coh n (f a))
rel n (connect s b)     = conn-rel n (plain s) (plain b) (rel n s) (rel n b)
rel n (connected i)     ρ uρ ρι ρ* uρ* env p p* a a* al lk = JoinedRead.joined-out n i ρ uρ ρι ρ* uρ* env p p* a a* al lk
rel zero    (defer l)   = spin-rel (timedˡ l) {λ ρι → elabˡ ρι (timedˡ l)}
rel (suc n) (defer l)   = defer-rel n (timedˡ l) {λ ρι → elabˡ ρι (timedˡ l)} (rel n (LaterOf.force l))

rel-coh {k} n (cold (fixedˢ m)) = cold-coh n (λ t → m (when k t))
rel-coh n empty             = empty-coh n
rel-coh n (of xs)           = of-coh n xs
rel-coh n (map f s)         = map-coh n f (plain s) (rel n s) (rel-coh n s)
rel-coh n (scan f z s)      = scan-coh n f z (plain s) (rel n s) (rel-coh n s)
rel-coh n (takeWhile i q s) = take-coh n i q (plain s) (rel n s) (rel-coh n s)
rel-coh n (flatMap op f s)  =
  flat-coh n op (λ a → plain (f a)) (plain s) (rel n s) (λ a → rel n (f a)) (λ a → rel-coh n (f a)) (rel-coh n s)
rel-coh n (connect s b)     = conn-coh n (plain s) (plain b) (rel n s) (rel n b) (rel-coh n s) (rel-coh n b)
-- Rebuilt from its parts, or the two readers' whole records are compared.
rel-coh n (connected i)     ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same (φ≡ r) (nl→ r) (lt→ r) (put→ r)
  where r = joined-coh n i ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y
rel-coh zero    (defer l)   = spin-coh (timedˡ l) {λ ρι → elabˡ ρι (timedˡ l)}
rel-coh (suc n) (defer l)   = defer-coh n (timedˡ l) {λ ρι → elabˡ ρι (timedˡ l)} (rel n (LaterOf.force l)) (rel-coh n (LaterOf.force l))
