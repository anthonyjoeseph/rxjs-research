{-# OPTIONS --guardedness #-}

-- EVERY ELABORATED STREAM HOLDS (`simultaneous.Routed.Held`), former by
-- former, and so the batcher's source keeps its dead instants dead.
--
-- A `defer` is reached through its approximants: each is a finite tree,
-- so the formers' leaves hold of it by induction on the bound, and the
-- meaning is their limit.
module simultaneous.Held where

open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup; _∷_) renaming ([] to []ᵉ)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (refl; trans)

open import Tree using (Obs; Later; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer; mergeᶠ)
open import denotation.Position using (root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; ⟦_⟧; DenEnv; approx; spin; Few)
open import simultaneous.SObs using (SObs; plain; lone; module Elaborate)
open import simultaneous.Relations using (elaborated)
open import simultaneous.Routed using (Shut; Held; Early; ExI; atI; pastI; HeldD)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; ok-step; ⊑-refl)
open import simultaneous.Relabel using (same-mark; same-value)
open import simultaneous.HeldWrap using (held-wrapped)
open import simultaneous.HeldScan using (held-scan-at; Relabels)
open import simultaneous.HeldDefer using (held-defer; placed-defer; module DeferRun)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.HeldTrigger using (held-trigger)
open import simultaneous.CombSent using (src-op; own-op; cat-op; tag-op; no-track; no-close; tag-branch; Cat-of; Tag; sent-branch; Closing; closing-mark; closing-value; closer-marks; closer-good; src-where; Where) renaming (under to w-under; past to w-past)
open import denotation.EmissionSet using (map-end) renaming (ended to r-ended; late to r-late; shown to r-shown)
open import simultaneous.HeldConnect using (early-inst; rootOf-ext)
open import denotation.Laws using (good-cons)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import Data.List.Relation.Unary.Any using (there)
open import simultaneous.InstEmit using (begin; stop; subscribed; completed; laneStart; laneDone; burstEnd; instEmit; value; mark; over; outerOpen; outerClose; outerDone)
open import Data.Product using (Σ; _,_)
open import Data.Unit using (⊤; tt)
import denotation.Laws.ShowsJoin as SJ
open import simultaneous.HeldBase using (EnvHeld; Fresh; quiet-sends)
open import simultaneous.HeldFirst using (FirstBegun; FirstD; fresh-adm; IH; ih; SendsD; OwnD; end-hot; OwnHD; HeldRow; row-sub; before-up)
open import simultaneous.HeldCold using (module Quiet; held-empty; held-of)
open import denotation.EmissionSet using () renaming (guard to d-guard; body to d-body)
open import simultaneous.ReaderMoves using (off-world; sub-up; sub≢ix; reader-moves)
open import denotation.Laws.Worlds using (InvAt; join; ⊑-inside)
open import denotation.Laws using (inv-approx)
open import Data.Sum using (inj₁)
open import Relation.Binary.PropositionalEquality using (sym)
open import simultaneous.ConnOwn using (own-conn; own-conn-h)
open import simultaneous.TrigOwn using (own-trigger; own-held-trigger)
open import simultaneous.FlatOwnEnd using (module OwnEnd)
open import simultaneous.FlatOwnLate using (module OwnLate)
open import simultaneous.HeldFormers using (held-cold; held-map; held-scan; held-takeWhile)
open import simultaneous.HeldConnEv using (module FlatHots; conn-ev; placed-conn)
open import simultaneous.Sends using (Sort; own-in)
open import Relation.Binary.PropositionalEquality using (refl)
open import denotation.Laws.Worlds using (step; here; inW)
open import simultaneous.Routed using (Adm; PlacedD; Placed; adm-∪)
open import denotation.Laws.Worlds using (plain-ix)
open import simultaneous.LaneLocal using (Fit; FitD; held-fit; flatE; blockE; of-outer; empty-ends)
open import denotation.EmissionSet using (EmissionSet; Proper)
open import Data.Bool using (true; false)
open import Data.Product using (proj₁; proj₂)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; count; elab; srcLane; laneSrc; annotate; marked; trackers; closer; combined; laneˢ; each; coldˢ;
  Input; react; going; fed; opening; anyHolds; branch; restamp; wrapped; Out; cut; left)
open import simultaneous.HeldComb using (ev; from)
open import simultaneous.ReaderBegun using (held-connected)
open import simultaneous.FlatPlaced using (module FlatPlaced)
open import simultaneous.FlatBegun using (first-conn; first-comb; first-trigger; eh-there; unlisted-conn; unlisted-comb; unlisted-trigger)
open import simultaneous.HeldBase using (UnlistedD; listed-ext)
open import simultaneous.HeldConnMade using (held-connect)
open import simultaneous.FlatSends using (module CombSends)
open import simultaneous.ConnSends using (sends-conn)
open import simultaneous.HeldComb using (ev)
import Relation.Nullary as Nl
open import Data.Sum using ([_,_]′)
open import simultaneous.Layers using (run-tail; run-after) renaming (run-row to run-row∈)
open import denotation.Read using (Visible; After; cursor; Run; loud) renaming (_∷_ to _∷ᴿ_)
import denotation.Read as Run
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
import denotation.EmissionSet as ES
open import denotation.Laws.Truthful using (reached)
open import simultaneous.HeldLim using (module LimHeld)
open import simultaneous.HeldScanned using (comb-held)
open import simultaneous.HeldIdle using (module CombIdle)
open import simultaneous.EndDrop using (module CombDrop)
open import simultaneous.HeldIn using (HeldIn; held-in)
open import denotation.Laws.Shows using (few-down)
open import denotation.Laws.Modulus using (upto; ≼-refl; entered-few; ≺→≼)
open import simultaneous.HeldLim using (run-ag; upto-last)
open import denotation.EmissionSet using (Dep; Ev)
open import simultaneous.HeldBase using (Leaves; lv-out; lv-end)

held-comb : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) op (f : A → Obs Timeline Γ B) s
            (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs)
          → (∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
          → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
          → ∀ p → Ok (Hots env) p → Fresh eh p → Early p
          → let open FlatHots m ρ op f s env p in
            Held (enter (ev m trig env₀) (c ⊕ [ ix 1 ])) ((c ⊕ [ ix 1 ]) ∷ p ∷ cs)
          → FirstBegun eh (enter (ev m trig env₀) (c ⊕ [ ix 1 ])) (c ⊕ [ ix 1 ]) → Placed (Fresh eh) σ₁
          → Lawful σ₁ → Lawful σ₂ → Lawful σ₃ → Ok (Hots (hot σ₁ ∷ env₀)) p₀ → Ok (Hots (hot σ₂ ∷ hot σ₁ ∷ env₀)) p₀₀
          → Ok (Hots env′) P → Early P
          → HeldIn (Few R) scanned (P ∷ p₀₀ ∷ p₀ ∷ c ∷ p ∷ cs)
held-comb m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ =
  comb-held m op src env′ P _ (good-cons L₃ (good-cons L₂ (good-cons L₁ (good-cons L₀ gd)))) ok₃ (λ kw F → few-down F kw)
    (CombDrop.comb m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃)
    (CombIdle.scan-idle m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃)
  where
    open FlatHots m ρ op f s env p using (src; env′; P)
    L₀ = src-lawful {A = ⊤} {B = ⊤} {s = ev m empty env} {F = λ h → ev m empty (h ∷ env)} (inv-ev m empty env gd) (λ L → inv-ev m empty (hot _ ∷ env) (good-cons L gd)) p ok

-- THE TRIGGER FITS: its blocker's end is admissible, and the source below
-- is held and placed where the bounded merge subscribes it.
trig-fit : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs → GoodEnv env
         → (eh : EnvHeld ρ env cs) → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
         → ∀ p → Ok (Hots env) p → Fresh eh p → Early p
         → (L₀ : Lawful (Proper (enter (ev m empty env) (p ⊕ [ ix 1 ]))))
         → FitD (Hots (hot (Proper (enter (ev m empty env) (p ⊕ [ ix 1 ]))) ∷ env)) (Fresh eh)
                (ev m (flatMap (mergeᶠ (just 1)) (λ c → srcLane ρ s c) (of (true ∷ false ∷ []))) (hot (Proper (enter (ev m empty env) (p ⊕ [ ix 1 ]))) ∷ env))
trig-fit m {A = A} ρ s env cs g eh hs p ok fr ep L₀ =
  flatE m (mergeᶠ (just 1)) (λ c → srcLane ρ s c) (of (true ∷ false ∷ [])) (hot σ₀ ∷ env) g₀ ad₀ lane (of-outer m _ _ ad₀)
  where
    σ₀ : EmissionSet ⊤
    σ₀ = Proper (enter (ev m empty env) (p ⊕ [ ix 1 ]))
    g₀ : GoodEnv (hot σ₀ ∷ env)
    g₀ = good-cons L₀ g
    ad₀ : Adm (Hots (hot σ₀ ∷ env)) (Fresh eh)
    ad₀ = adm-∪ {t = σ₀} (fresh-adm eh)
    eh₀ : EnvHeld (λ i → there (ρ i)) (hot σ₀ ∷ env) cs
    eh₀ = record { bound = EnvHeld.bound eh ; apart = EnvHeld.apart eh ; worlds = EnvHeld.worlds eh ; outside = EnvHeld.outside eh ; src-worlds = EnvHeld.src-worlds eh ; above = EnvHeld.above eh ; sends = EnvHeld.sends eh ; first = EnvHeld.first eh ; clear = EnvHeld.clear eh ; unlisted = EnvHeld.unlisted eh ; within = EnvHeld.within eh ; owned = EnvHeld.owned eh }
    E = empty-ends m env (fresh-adm eh) (p ⊕ [ ix 1 ]) (early-inst [ ix 1 ] ep) (Adm.step (fresh-adm eh) ok fr plain-ix)
    lane : ∀ c → FitD (Hots (hot σ₀ ∷ env)) (Fresh eh) (ev m (srcLane ρ s c) (hot σ₀ ∷ env))
    lane true  = blockE m σ₀ env ad₀ L₀ (proj₁ E) (proj₂ E)
    lane false q okq fq eq = held-fit (IH.holds (hs (λ i → there (ρ i))) (hot σ₀ ∷ env) cs g₀ eh₀ q okq fq eq)
                                      (IH.placed (hs (λ i → there (ρ i))) (hot σ₀ ∷ env) cs g₀ eh₀ q okq fq eq)

-- A FLATMAP HANGS ITS LANES ON ADMISSIBLE ROWS: its rows are its scan's,
-- read past the four connects that share its outer.
placed-flatMap : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) op (f : A → Obs Timeline Γ B) s
               → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
               → (∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
               → ∀ env cs → GoodEnv env → (eh : EnvHeld ρ env cs) → PlacedD (Hots env) (Fresh eh) (ev m (elab ρ (flatMap op f s)) env)
placed-flatMap m ρ op f s hs hf env cs g eh p ok fr ep =
  let open FlatHots m ρ op f s env p using (trig; real; c; p₀; p₀₀; σ₀) in
  placed-conn m empty _ env g {F = Fresh eh} {G = Fresh eh} (λ x → x) p ok λ L₀ ok₀ →
    placed-conn m trig _ _ (good-cons L₀ g) {F = Fresh eh} {G = Fresh eh} (λ x → x) c ok₀ λ L₁ ok₁ →
      placed-conn m closer _ _ (good-cons L₁ (good-cons L₀ g)) {F = Fresh eh} {G = Fresh eh} (λ x → x) p₀ ok₁ λ L₂ ok₂ →
        placed-conn m real _ _ (good-cons L₂ (good-cons L₁ (good-cons L₀ g))) {F = Fresh eh} {G = Fresh eh} (λ x → x) p₀₀ ok₂ λ L₃ ok₃ →
          FlatPlaced.placed m ρ op f s env cs g eh hf p ok fr ep
            (held-trigger m ρ s env cs p g ok ep (fresh-adm eh) fr
              (IH.holds (hs (λ i → there (ρ i))) _ cs (good-cons L₀ g) record { bound = EnvHeld.bound eh ; apart = EnvHeld.apart eh ; worlds = EnvHeld.worlds eh ; outside = EnvHeld.outside eh ; src-worlds = EnvHeld.src-worlds eh ; above = EnvHeld.above eh ; sends = EnvHeld.sends eh ; first = EnvHeld.first eh ; clear = EnvHeld.clear eh ; unlisted = EnvHeld.unlisted eh ; within = EnvHeld.within eh ; owned = EnvHeld.owned eh }))
            (λ r sh → Fit.placed (trig-fit m ρ s env cs g eh hs p ok fr ep L₀ (c ⊕ [ ix 1 ]) (ok-step c ok₀)
                                    (Adm.step (adm-∪ {t = σ₀} (fresh-adm eh)) ok₀ (Adm.bare (fresh-adm eh) fr λ ()) plain-ix)
                                    (early-inst [ ix 1 ] (early-inst [ ix 0 ] ep)))
                                  (proj₁ r) sh)
            L₁ L₂ L₃ ok₁ ok₂ ok₃
            (early-inst [ ix 0 ] (early-inst [ ix 0 ] (early-inst [ ix 0 ] (early-inst [ ix 0 ] ep))))

-- A FLATMAP KEEPS ITS FIRST BEGIN AHEAD OF A BINDER TIMER'S END: its
-- scan's, read past the connects that share its outer.
first-flatMap : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) op (f : A → Obs Timeline Γ B) s
              → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
              → (∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
              → ∀ env cs → GoodEnv env → (eh : EnvHeld ρ env cs) → FirstD eh (ev m (elab ρ (flatMap op f s)) env)
first-flatMap m ρ op f s hs hf env cs g eh p ok fr ep =
  let open FlatHots m ρ op f s env p using (trig; real; c; p₀; p₀₀; σ₀) in
  first-conn m eh empty _ env g p ok ep λ L₀ ok₀ ep₀ →
    first-conn m eh trig _ _ (good-cons L₀ g) c ok₀ ep₀ λ L₁ ok₁ ep₁ →
      first-conn m eh closer _ _ (good-cons L₁ (good-cons L₀ g)) p₀ ok₁ ep₁ λ L₂ ok₂ ep₂ →
        first-conn m eh real _ _ (good-cons L₂ (good-cons L₁ (good-cons L₀ g))) p₀₀ ok₂ ep₂ λ L₃ ok₃ ep₃ →
          first-comb m ρ op f s env cs g eh hf p ok fr ep
            (held-trigger m ρ s env cs p g ok ep (fresh-adm eh) fr
              (IH.holds (hs (λ i → there (ρ i))) _ cs (good-cons L₀ g) record { bound = EnvHeld.bound eh ; apart = EnvHeld.apart eh ; worlds = EnvHeld.worlds eh ; outside = EnvHeld.outside eh ; src-worlds = EnvHeld.src-worlds eh ; above = EnvHeld.above eh ; sends = EnvHeld.sends eh ; first = EnvHeld.first eh ; clear = EnvHeld.clear eh ; unlisted = EnvHeld.unlisted eh ; within = EnvHeld.within eh ; owned = EnvHeld.owned eh }))
            (first-trigger m ρ s env cs p g ok ep eh fr (IH.first (hs (λ i → there (ρ i))) _ cs (good-cons L₀ g) (eh-there σ₀ eh)))
            (λ r sh → Fit.placed (trig-fit m ρ s env cs g eh hs p ok fr ep L₀ (c ⊕ [ ix 1 ]) (ok-step c ok₀)
                                    (Adm.step (adm-∪ {t = σ₀} (fresh-adm eh)) ok₀ (Adm.bare (fresh-adm eh) fr λ ()) plain-ix) (early-inst [ ix 1 ] ep₀))
                                  (proj₁ r) sh)
            L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃

-- A FLATMAP BEGINS NO INSTANT UNDER A LISTED POSITION: its begins are
-- its scan's, read past the connects that share its outer.
unlisted-flatMap : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) op (f : A → Obs Timeline Γ B) s
                 → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
                 → (∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
                 → ∀ env cs → GoodEnv env → (eh : EnvHeld ρ env cs) → UnlistedD eh (ev m (elab ρ (flatMap op f s)) env)
unlisted-flatMap m ρ op f s hs hf env cs g eh p ok fr ep =
  let open FlatHots m ρ op f s env p using (trig; real; c; p₀; p₀₀; σ₀) in
  unlisted-conn m eh empty _ env g p ok ep λ L₀ ok₀ ep₀ →
    unlisted-conn m eh trig _ _ (good-cons L₀ g) c ok₀ ep₀ λ L₁ ok₁ ep₁ →
      unlisted-conn m eh closer _ _ (good-cons L₁ (good-cons L₀ g)) p₀ ok₁ ep₁ λ L₂ ok₂ ep₂ →
        unlisted-conn m eh real _ _ (good-cons L₂ (good-cons L₁ (good-cons L₀ g))) p₀₀ ok₂ ep₂ λ L₃ ok₃ ep₃ →
          unlisted-comb m ρ op f s env cs g eh hf p ok fr ep
            (held-trigger m ρ s env cs p g ok ep (fresh-adm eh) fr
              (IH.holds (hs (λ i → there (ρ i))) _ cs (good-cons L₀ g) (eh-there σ₀ eh)))
            (unlisted-trigger m ρ s env cs p g ok ep eh fr (IH.unlisted (hs (λ i → there (ρ i))) _ cs (good-cons L₀ g) (eh-there σ₀ eh)))
            (λ r sh → Fit.placed (trig-fit m ρ s env cs g eh hs p ok fr ep L₀ (c ⊕ [ ix 1 ]) (ok-step c ok₀)
                                    (Adm.step (adm-∪ {t = σ₀} (fresh-adm eh)) ok₀ (Adm.bare (fresh-adm eh) fr λ ()) plain-ix) (early-inst [ ix 1 ] ep₀))
                                  (proj₁ r) sh)
            L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃

holds-flatMap : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) op (f : A → Obs Timeline Γ B) s
              → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
              → (∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
              → ∀ env cs → GoodEnv env → (eh : EnvHeld ρ env cs) → HeldD (Hots env) (Fresh eh) (ev m (elab ρ (flatMap op f s)) env) cs
holds-flatMap m ρ op f s hs hf env cs g eh p ok fr ep =
  let open FlatHots m ρ op f s env p using (trig; real; c; p₀; p₀₀; σ₀; σ₁; σ₂; env₀; tk) in
  conn-ev m empty _ env cs g p ok ep λ L₀ ok₀ ep₀ → held-in (
    conn-ev m trig _ _ (p ∷ cs) (good-cons L₀ g) c ok₀ ep₀ λ L₁ ok₁ ep₁ → held-in (
      conn-ev m closer _ _ (c ∷ p ∷ cs) (good-cons L₁ (good-cons L₀ g)) p₀ ok₁ ep₁ λ L₂ ok₂ ep₂ → held-in (
        conn-ev m real _ _ (p₀ ∷ c ∷ p ∷ cs) (good-cons L₂ (good-cons L₁ (good-cons L₀ g))) p₀₀ ok₂ ep₂ λ L₃ ok₃ ep₃ →
          held-comb m ρ op f s env cs g eh hf hs p ok fr ep
            (held-trigger m ρ s env cs p g ok ep (fresh-adm eh) fr
              (IH.holds (hs (λ i → there (ρ i))) _ cs (good-cons L₀ g) record { bound = EnvHeld.bound eh ; apart = EnvHeld.apart eh ; worlds = EnvHeld.worlds eh ; outside = EnvHeld.outside eh ; src-worlds = EnvHeld.src-worlds eh ; above = EnvHeld.above eh ; sends = EnvHeld.sends eh ; first = EnvHeld.first eh ; clear = EnvHeld.clear eh ; unlisted = EnvHeld.unlisted eh ; within = EnvHeld.within eh ; owned = EnvHeld.owned eh }))
            (first-trigger m ρ s env cs p g ok ep eh fr (IH.first (hs (λ i → there (ρ i))) _ cs (good-cons L₀ g) (eh-there σ₀ eh)))
            (λ r sh → Fit.placed (trig-fit m ρ s env cs g eh hs p ok fr ep L₀ (c ⊕ [ ix 1 ]) (ok-step c ok₀)
                                    (Adm.step (adm-∪ {t = σ₀} (fresh-adm eh)) ok₀ (Adm.bare (fresh-adm eh) fr λ ()) plain-ix) (early-inst [ ix 1 ] ep₀))
                                  (proj₁ r) sh)
            L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃)))

-- A FLATMAP SENDS ROWS OF EVERY SORT its source and lanes send: its
-- scan's, read past the connects that share its outer.
sends-flatMap : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) op (f : A → Obs Timeline Γ B) s
              → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
              → (∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
              → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → SendsD eh (ev m (elab ρ (flatMap op f s)) env)
sends-flatMap m ρ op f s hs hf env cs g eh S p ok fr ep bo own cl =
  let open FlatHots m ρ op f s env p using (trig; real; c; p₀; p₀₀; σ₀) in
  sends-conn m empty _ env g p ok ep S λ L₀ ok₀ ep₀ →
    sends-conn m trig _ _ (good-cons L₀ g) c ok₀ ep₀ S λ L₁ ok₁ ep₁ →
      sends-conn m closer _ _ (good-cons L₁ (good-cons L₀ g)) p₀ ok₁ ep₁ S λ L₂ ok₂ ep₂ →
        sends-conn m real _ _ (good-cons L₂ (good-cons L₁ (good-cons L₀ g))) p₀₀ ok₂ ep₂ S λ L₃ ok₃ ep₃ →
          CombSends.sends m ρ op f s env cs g eh hf p ok fr ep
            (held-trigger m ρ s env cs p g ok ep (fresh-adm eh) fr
              (IH.holds (hs (λ i → there (ρ i))) _ cs (good-cons L₀ g) record { bound = EnvHeld.bound eh ; apart = EnvHeld.apart eh ; worlds = EnvHeld.worlds eh ; outside = EnvHeld.outside eh ; src-worlds = EnvHeld.src-worlds eh ; above = EnvHeld.above eh ; sends = EnvHeld.sends eh ; first = EnvHeld.first eh ; clear = EnvHeld.clear eh ; unlisted = EnvHeld.unlisted eh ; within = EnvHeld.within eh ; owned = EnvHeld.owned eh }))
            (first-trigger m ρ s env cs p g ok ep eh fr (IH.first (hs (λ i → there (ρ i))) _ cs (good-cons L₀ g) (eh-there σ₀ eh)))
            (λ r sh → Fit.placed (trig-fit m ρ s env cs g eh hs p ok fr ep L₀ (c ⊕ [ ix 1 ]) (ok-step c ok₀)
                                    (Adm.step (adm-∪ {t = σ₀} (fresh-adm eh)) ok₀ (Adm.bare (fresh-adm eh) fr λ ()) plain-ix) (early-inst [ ix 1 ] ep₀))
                                  (proj₁ r) sh)
            L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ hs S bo own cl

-- WHAT A FLATMAP OWNS of a held binder's row below an older binder's
-- end: its scan's, read past the connects that share its outer.
own-held-flatMap : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) op (f : A → Obs Timeline Γ B) s
                 → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
                 → (∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
                 → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → OwnHD eh (ev m (elab ρ (flatMap op f s)) env)
own-held-flatMap m ρ op f s hs hf env cs g eh p ok fr ep =
  let open FlatHots m ρ op f s env p using (trig; real; c; p₀; p₀₀; σ₀) in
  own-conn-h m eh empty _ env g p ok ep p λ L₀ ok₀ ep₀ →
    own-conn-h m eh trig _ _ (good-cons L₀ g) c ok₀ ep₀ p λ L₁ ok₁ ep₁ →
      own-conn-h m eh closer _ _ (good-cons L₁ (good-cons L₀ g)) p₀ ok₁ ep₁ p λ L₂ ok₂ ep₂ →
        own-conn-h m eh real _ _ (good-cons L₂ (good-cons L₁ (good-cons L₀ g))) p₀₀ ok₂ ep₂ p λ L₃ ok₃ ep₃ →
          OwnLate.own-comb-h m ρ op f s env cs g eh hf hs p ok fr ep
            (held-trigger m ρ s env cs p g ok ep (fresh-adm eh) fr
              (IH.holds (hs (λ i → there (ρ i))) _ cs (good-cons L₀ g) record { bound = EnvHeld.bound eh ; apart = EnvHeld.apart eh ; worlds = EnvHeld.worlds eh ; outside = EnvHeld.outside eh ; src-worlds = EnvHeld.src-worlds eh ; above = EnvHeld.above eh ; sends = EnvHeld.sends eh ; first = EnvHeld.first eh ; clear = EnvHeld.clear eh ; unlisted = EnvHeld.unlisted eh ; within = EnvHeld.within eh ; owned = EnvHeld.owned eh }))
            (first-trigger m ρ s env cs p g ok ep eh fr (IH.first (hs (λ i → there (ρ i))) _ cs (good-cons L₀ g) (eh-there σ₀ eh)))
            (own-trigger m ρ s env cs p g ok ep eh fr (IH.own (hs (λ i → there (ρ i))) _ cs (good-cons L₀ g) (eh-there σ₀ eh)))
            (λ r sh → Fit.placed (trig-fit m ρ s env cs g eh hs p ok fr ep L₀ (c ⊕ [ ix 1 ]) (ok-step c ok₀)
                                    (Adm.step (adm-∪ {t = σ₀} (fresh-adm eh)) ok₀ (Adm.bare (fresh-adm eh) fr λ ()) plain-ix) (early-inst [ ix 1 ] ep₀))
                                  (proj₁ r) sh)
            L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
            (own-held-trigger m ρ s env cs p g ok ep eh fr (IH.own-held (hs (λ i → there (ρ i))) _ cs (good-cons L₀ g) (eh-there σ₀ eh)))

-- WHAT A FLATMAP OWNS of a held binder's instant: its scan's, read past
-- the connects that share its outer.
own-flatMap : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) op (f : A → Obs Timeline Γ B) s
            → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
            → (∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
            → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → OwnD eh (ev m (elab ρ (flatMap op f s)) env)
own-flatMap m ρ op f s hs hf env cs g eh p ok fr ep =
  let open FlatHots m ρ op f s env p using (trig; real; c; p₀; p₀₀; σ₀) in
  own-conn m eh empty _ env g p ok ep p λ L₀ ok₀ ep₀ →
    own-conn m eh trig _ _ (good-cons L₀ g) c ok₀ ep₀ p λ L₁ ok₁ ep₁ →
      own-conn m eh closer _ _ (good-cons L₁ (good-cons L₀ g)) p₀ ok₁ ep₁ p λ L₂ ok₂ ep₂ →
        own-conn m eh real _ _ (good-cons L₂ (good-cons L₁ (good-cons L₀ g))) p₀₀ ok₂ ep₂ p λ L₃ ok₃ ep₃ →
          OwnEnd.own-comb m ρ op f s env cs g eh hf hs p ok fr ep
            (held-trigger m ρ s env cs p g ok ep (fresh-adm eh) fr
              (IH.holds (hs (λ i → there (ρ i))) _ cs (good-cons L₀ g) record { bound = EnvHeld.bound eh ; apart = EnvHeld.apart eh ; worlds = EnvHeld.worlds eh ; outside = EnvHeld.outside eh ; src-worlds = EnvHeld.src-worlds eh ; above = EnvHeld.above eh ; sends = EnvHeld.sends eh ; first = EnvHeld.first eh ; clear = EnvHeld.clear eh ; unlisted = EnvHeld.unlisted eh ; within = EnvHeld.within eh ; owned = EnvHeld.owned eh }))
            (first-trigger m ρ s env cs p g ok ep eh fr (IH.first (hs (λ i → there (ρ i))) _ cs (good-cons L₀ g) (eh-there σ₀ eh)))
            (own-trigger m ρ s env cs p g ok ep eh fr (IH.own (hs (λ i → there (ρ i))) _ cs (good-cons L₀ g) (eh-there σ₀ eh)))
            (λ r sh → Fit.placed (trig-fit m ρ s env cs g eh hs p ok fr ep L₀ (c ⊕ [ ix 1 ]) (ok-step c ok₀)
                                    (Adm.step (adm-∪ {t = σ₀} (fresh-adm eh)) ok₀ (Adm.bare (fresh-adm eh) fr λ ()) plain-ix) (early-inst [ ix 1 ] ep₀))
                                  (proj₁ r) sh)
            L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃

-- WHAT A DEFERRAL AND ITS LIMIT OWN of a held binder's instant.
-- The limit's row is an approximant's agreeing with it up to the row: the
-- begin found there, and every run met up to the row, are the limit's too.
own-lim : ∀ {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) env cs → GoodEnv env → (eh : EnvHeld ρ env cs)
        → (∀ n → OwnD eh (approx n (elab ρ (defer l)) env)) → OwnD eh (⟦ elab ρ (defer l) ⟧ env)
own-lim ρ l env cs g eh ows p ok fr ep Js E w lt {y} hy ry lv x nx κ =
  let (N , ag) = reached (elab ρ (defer l)) env g p ok (entered-few (⟦ elab ρ (defer l) ⟧ env) p (λ {k} {e′} → dep {k = k} {e′ = e′} lv) x)
      a = ag N ℕP.≤-refl
  in ows N p ok fr ep Js E w lt hy ry lv (proj₁ (upto a (≼-refl {y})) x) nx
       λ (yb , b , yby , ybh , k) → κ (yb , proj₂ (upto a (≺→≼ {yb} {y} yby)) b , yby , ybh ,
             λ rs₁ rs₂ mt → k rs₁ rs₂ (run-ag a mt (upto-last (rs₁ L.++ rs₂) mt)))
  where
    dep : ∀ {X : Set} {q k} {e e′ : Ev (IE X)} → Leaves e → Dep q e k e′
    dep (lv-out _) = tt
    dep lv-end     = tt


own-held-lim : ∀ {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) env cs → GoodEnv env → (eh : EnvHeld ρ env cs)
             → (∀ n → OwnHD eh (approx n (elab ρ (defer l)) env)) → OwnHD eh (⟦ elab ρ (defer l) ⟧ env)
own-held-lim ρ l env cs g eh ows p ok fr ep Js E hr w lt {y} hy ry lv x nx κ =
  let (N , ag) = reached (elab ρ (defer l)) env g p ok (entered-few (⟦ elab ρ (defer l) ⟧ env) p (λ {k} {e′} → dep {k = k} {e′ = e′} lv) x)
      a = ag N ℕP.≤-refl
  in ows N p ok fr ep Js E hr w lt hy ry lv (proj₁ (upto a (≼-refl {y})) x) nx
       λ (yb , b , yby , ybh , k) → κ (yb , proj₂ (upto a (≺→≼ {yb} {y} yby)) b , yby , ybh ,
             λ rs₁ rs₂ mt → k rs₁ rs₂ (run-ag a mt (upto-last (rs₁ L.++ rs₂) mt)))
  where
    dep : ∀ {X : Set} {q k} {e e′ : Ev (IE X)} → Leaves e → Dep q e k e′
    dep (lv-out _) = tt
    dep lv-end     = tt

-- The bottom approximant has no row.
own-⊥ : ∀ {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) (env : DenEnv Δ) cs (eh : EnvHeld ρ env cs)
      → OwnD eh (approx zero (elab ρ (defer l)) env)
own-⊥ ρ l env cs eh p ok fr ep Js E w lt hy ry () (spin _ , _) nx κ

own-held-⊥ : ∀ {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) (env : DenEnv Δ) cs (eh : EnvHeld ρ env cs)
           → OwnHD eh (approx zero (elab ρ (defer l)) env)
own-held-⊥ ρ l env cs eh p ok fr ep Js E hr w lt hy ry () (spin _ , _) nx κ

-- A deferral's rows are its body's, one label down: a reader joined above
-- one reads the body's world, or leads the deferral.
own-next : ∀ n {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs)
         → OwnD eh (approx n (elab ρ (Later.force l)) env) → OwnD eh (approx (suc n) (elab ρ (defer l)) env)
own-next n ρ l env cs g eh ow p ok fr ep Js E w lt hy ry () (d-guard , _) nx κ
own-next n ρ l env cs g eh ow p ok fr ep Js {h} E {e₁} w lt hy ry lv (d-body x , _) nx κ =
  [ (λ r → off-world (proj₁ ok) w lt (sub-up h p r sub≢ix))
  , (λ w′ → ow (p ⊕ [ ix 1 ]) (ok-step p ok) (Adm.step (fresh-adm eh) ok fr plain-ix) (early-inst [ ix 1 ] ep) Js E w′ lt hy
               (trans ry (sym (rootOf-ext p [ ix 1 ]))) lv x nx
               λ (yb , b , yby , ybh , k) → κ (yb , DR.lift b , yby , before-up eh {Hots env} {p} {p ⊕ [ ix 1 ]} 1 (λ q → q) (proj₂ ok) (⊑-refl _) ybh , λ rs₁ rs₂ mt → k rs₁ rs₂ (DR.back mt))) ]′
  (reader-moves (inW (InvAt.world (inv-approx n (elab ρ (Later.force l)) env g (p ⊕ [ ix 1 ]) (ok-step p ok)) x)) hy
     λ hh le → proj₂ ok hh (join (inj₁ (end-hot eh E)) w lt) (⊑-inside le))
  where module DR = DeferRun (approx n (elab ρ (Later.force l)) env) p

own-held-next : ∀ n {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs)
              → OwnHD eh (approx n (elab ρ (Later.force l)) env) → OwnHD eh (approx (suc n) (elab ρ (defer l)) env)
own-held-next n ρ l env cs g eh ow p ok fr ep Js E hr w lt hy ry () (d-guard , _) nx κ
own-held-next n ρ l env cs g eh ow p ok fr ep Js {h} E hr {e₁} w lt hy ry lv (d-body x , _) nx κ =
  [ (λ r → off-world (proj₁ ok) w lt (sub-up (HeldRow.g hr) p r sub≢ix))
  , (λ w′ → ow (p ⊕ [ ix 1 ]) (ok-step p ok) (Adm.step (fresh-adm eh) ok fr plain-ix) (early-inst [ ix 1 ] ep) Js E (row-sub [ ix 1 ] hr) w′ lt hy
               (trans ry (sym (rootOf-ext p [ ix 1 ]))) lv x nx
               λ (yb , b , yby , ybh , k) → κ (yb , DR.lift b , yby , before-up eh {Hots env} {p} {p ⊕ [ ix 1 ]} 1 (λ q → q) (proj₂ ok) (⊑-refl _) ybh , λ rs₁ rs₂ mt → k rs₁ rs₂ (DR.back mt))) ]′
  (reader-moves (inW (InvAt.world (inv-approx n (elab ρ (Later.force l)) env g (p ⊕ [ ix 1 ]) (ok-step p ok)) x)) hy
     λ hh le → proj₂ ok hh (join (inj₁ (HeldRow.g-hot hr)) w lt) (⊑-inside le))
  where
    module DR = DeferRun (approx n (elab ρ (Later.force l)) env) p

held-flatMap : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) op (f : A → Obs Timeline Γ B) s
             → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
             → (∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a)) → IH m ρ (flatMap op f s)
held-flatMap m ρ op f s hs hf = ih
  (holds-flatMap m ρ op f s hs hf)
  (placed-flatMap m ρ op f s hs hf)
  (first-flatMap m ρ op f s hs hf)
  (sends-flatMap m ρ op f s hs hf)
  (own-flatMap m ρ op f s hs hf)
  (own-held-flatMap m ρ op f s hs hf)
  (unlisted-flatMap m ρ op f s hs hf)

-- THE BOTTOM APPROXIMANT shows only skips; each further one is the body
-- under a `defer`'s guard; the meaning is the approximants' limit, held
-- wherever the approximants agree with it.
-- Every row of the limit is some approximant's.
lim-row : ∀ {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) (env : DenEnv Δ) p {y e}
        → enter (⟦ elab ρ (defer l) ⟧ env) p y e → Σ ℕ λ N → enter (approx N (elab ρ (defer l)) env) p y e
lim-row ρ l env p (ES.from N h , _) = N , h N ℕP.≤-refl

-- THE LIMIT'S BEGIN IS AN APPROXIMANT'S agreeing with it that far, and
-- so is the begin at or before it.
first-lim : ∀ {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) env cs → GoodEnv env → (eh : EnvHeld ρ env cs)
          → (∀ n → FirstD eh (approx n (elab ρ (defer l)) env)) → FirstD eh (⟦ elab ρ (defer l) ⟧ env)
first-lim ρ l env cs g eh bgs p ok fr ep {b} x nx J w aE iy iE k =
  let (N , ag) = reached (elab ρ (defer l)) env g p ok (entered-few (⟦ elab ρ (defer l) ⟧ env) p tt x)
      a = ag N ℕP.≤-refl
  in bgs N p ok fr ep (proj₁ (upto a (≼-refl {b})) x) nx J w aE iy iE
       λ (w′ , xw , wb , wE) → k (w′ , proj₂ (upto a wb) xw , wb , wE)

-- A deferral's begin is its body's, one step down, and so is the begin
-- at or before it: whatever names the body's label names the defer's.
first-next : ∀ n {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) env cs (eh : EnvHeld ρ env cs) p
           → FirstBegun eh (enter (approx n (elab ρ (Later.force l)) env) (p ⊕ [ ix 1 ])) (p ⊕ [ ix 1 ])
           → FirstBegun eh (enter (approx (suc n) (elab ρ (defer l)) env) p) p
first-next n ρ l env cs eh p bg (d-body x , _) nx J w aE rE iE k =
  bg x (λ e → nx (exI e)) J w aE rE iE λ (w′ , wb , lt) → k (w′ , DeferRun.lift (approx n (elab ρ (Later.force l)) env) p wb , lt)
  where
    exI : ∀ {y} → ExI ((p ⊕ [ ix 1 ]) ∷ cs) y → ExI (p ∷ cs) y
    exI (atI r)   = atI (trans r (rootOf-ext p [ ix 1 ]))
    exI (pastI x) = pastI x

-- THE LIMIT SENDS what its approximants send: each of its rows is one's.
sends-lim : ∀ {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) → (∀ n → IH (just n) ρ (defer l))
          → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → SendsD eh (⟦ elab ρ (defer l) ⟧ env)
sends-lim ρ l hs env cs g eh S p ok fr ep bd own cl x =
  let (N , h) = lim-row ρ l env p x in IH.sends (hs N) env cs g eh S p ok fr ep bd own cl h

-- A DEFERRAL SENDS what its body sends, one step down, and a skip.
sends-next : ∀ n {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) → IH (just n) ρ (Later.force l)
           → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → SendsD eh (approx (suc n) (elab ρ (defer l)) env)
sends-next n ρ l hs env cs g eh S p ok fr ep bd own cl (ES.guard , _) = Sort.fit-skip S
sends-next n ρ l hs env cs g eh S p ok fr ep bd own cl (d-body x , _) =
  IH.sends hs env cs g eh S (p ⊕ [ ix 1 ]) (ok-step p ok) (Adm.step (fresh-adm eh) ok fr plain-ix) (early-inst [ ix 1 ] ep) bd
    (λ s nw w → own s nw (own-in (inW (step here plain-ix)) w)) cl x

held-lim : ∀ {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A)
         → (∀ n → IH (just n) ρ (defer l)) → IH nothing ρ (defer l)
held-lim ρ l hs = ih (λ env cs g eh p ok fr ep →
  LimHeld.held (enter (⟦ elab ρ (defer l) ⟧ env) p) (λ n → enter (approx n (elab ρ (defer l)) env) p) (p ∷ cs)
    (lim-row ρ l env p)
    (λ fw → let (N , ag) = reached (elab ρ (defer l)) env g p ok fw in N , ag N ℕP.≤-refl)
    (λ n → IH.holds (hs n) env cs g eh p ok fr ep))
  (λ env cs g eh p ok fr ep x sh → let (N , h) = lim-row ρ l env p x in IH.placed (hs N) env cs g eh p ok fr ep h sh)
  (λ env cs g eh → first-lim ρ l env cs g eh (λ n → IH.first (hs n) env cs g eh))
  (sends-lim ρ l hs)
  (λ env cs g eh → own-lim ρ l env cs g eh (λ n → IH.own (hs n) env cs g eh))
  (λ env cs g eh → own-held-lim ρ l env cs g eh (λ n → IH.own-held (hs n) env cs g eh))
  (λ env cs g eh p ok fr ep x → let (N , h) = lim-row ρ l env p x in IH.unlisted (hs N) env cs g eh p ok fr ep h)

held-⊥ : ∀ {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) → IH (just zero) ρ (defer l)
held-⊥ ρ l = ih (λ env cs g eh p ok fr ep → Quiet.held _ p cs ep (λ { (spin _ , _) () }) λ { (() , _) })
  (λ { env cs g eh p ok fr ep (spin _ , _) () })
  (λ env cs g eh p ok fr ep → Quiet.first (enter (ev (just zero) (elab ρ (defer l)) env) p) p cs ep (λ { (spin _ , _) () }) (λ { (() , _) }) eh)
  (λ env cs g eh S p ok fr ep bd own cl x → quiet-sends {t = enter (ev (just zero) (elab ρ (defer l)) env) p} (λ { (spin _ , _) () }) S x)
  (λ env cs g eh → own-⊥ ρ l env cs eh)
  (λ env cs g eh → own-held-⊥ ρ l env cs eh)
  (λ env cs g eh p ok fr ep → λ { (() , _) })

held-next : ∀ n {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A)
          → IH (just n) ρ (Later.force l) → IH (just (suc n)) ρ (defer l)
held-next n ρ l hs@(ih h pl bg _ ow oh ul) = ih
  (λ env cs g eh p ok fr ep →
    held-defer (approx n (elab ρ (Later.force l)) env) p cs (h env cs g eh (p ⊕ [ ix 1 ]) (ok-step p ok) (Adm.step (fresh-adm eh) ok fr plain-ix) (early-inst [ ix 1 ] ep)))
  (λ env cs g eh p ok fr ep →
    placed-defer (approx n (elab ρ (Later.force l)) env) p (pl env cs g eh (p ⊕ [ ix 1 ]) (ok-step p ok) (Adm.step (fresh-adm eh) ok fr plain-ix) (early-inst [ ix 1 ] ep)))
  (λ env cs g eh p ok fr ep →
    first-next n ρ l env cs eh p (bg env cs g eh (p ⊕ [ ix 1 ]) (ok-step p ok) (Adm.step (fresh-adm eh) ok fr plain-ix) (early-inst [ ix 1 ] ep)))
  (sends-next n ρ l hs)
  (λ env cs g eh → own-next n ρ l env cs g eh (ow env cs g eh))
  (λ env cs g eh → own-held-next n ρ l env cs g eh (oh env cs g eh))
  (λ { env cs g eh p ok fr ep (d-body x , _) ls cy →
       ul env cs g eh (p ⊕ [ ix 1 ]) (ok-step p ok) (Adm.step (fresh-adm eh) ok fr plain-ix) (early-inst [ ix 1 ] ep) x (listed-ext eh [ ix 1 ] ls) cy })

held-approx : ∀ n {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (o : Obs Timeline Γ A) → IH (just n) ρ o
held-approx n       ρ (cold c)          = held-cold (just n) ρ c
held-approx n       ρ empty             = held-empty (just n) ρ
held-approx n       ρ (of xs)           = held-of (just n) ρ xs
held-approx n       ρ (map f s)         = held-map (just n) ρ f s (held-approx n ρ s)
held-approx n       ρ (scan f z s)      = held-scan (just n) ρ f z s (held-approx n ρ s)
held-approx n       ρ (takeWhile i p s) = held-takeWhile (just n) ρ i p s (held-approx n ρ s)
held-approx n       ρ (flatMap op f s)  = held-flatMap (just n) ρ op f s (λ ρ′ → held-approx n ρ′ s) λ a ρ′ → held-approx n ρ′ (f a)
held-approx n       ρ (connect s b)     = held-connect (just n) ρ s b (held-approx n ρ s) λ ρ′ → held-approx n ρ′ b
held-approx n       ρ (connected i)     = held-connected (just n) ρ i
held-approx zero    ρ (defer l)         = held-⊥ ρ l
held-approx (suc n) ρ (defer l)         = held-next n ρ l (held-approx n ρ (Later.force l))

held-⟦⟧ : ∀ {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (o : Obs Timeline Γ A) → IH nothing ρ o
held-⟦⟧ ρ (cold c)          = held-cold nothing ρ c
held-⟦⟧ ρ empty             = held-empty nothing ρ
held-⟦⟧ ρ (of xs)           = held-of nothing ρ xs
held-⟦⟧ ρ (map f s)         = held-map nothing ρ f s (held-⟦⟧ ρ s)
held-⟦⟧ ρ (scan f z s)      = held-scan nothing ρ f z s (held-⟦⟧ ρ s)
held-⟦⟧ ρ (takeWhile i p s) = held-takeWhile nothing ρ i p s (held-⟦⟧ ρ s)
held-⟦⟧ ρ (flatMap op f s)  = held-flatMap nothing ρ op f s (λ ρ′ → held-⟦⟧ ρ′ s) λ a ρ′ → held-⟦⟧ ρ′ (f a)
held-⟦⟧ ρ (connect s b)     = held-connect nothing ρ s b (held-⟦⟧ ρ s) λ ρ′ → held-⟦⟧ ρ′ b
held-⟦⟧ ρ (connected i)     = held-connected nothing ρ i
held-⟦⟧ ρ (defer l)         = held-lim ρ l λ n → held-approx n ρ (defer l)

------------------------------------------------------------------------
-- The top

-- The restamp renames only what no count reads: a begin keeps its own.
same-restamp : ∀ {A} → Relabels (restamp {A})
same-restamp st (instEmit (value _) _)        = same-value
same-restamp st (instEmit (mark begin) _)      = same-mark (λ _ → refl)
same-restamp st (instEmit (mark stop) _)       = same-mark λ ()
same-restamp st (instEmit (mark over) _)       = same-mark λ ()
same-restamp st (instEmit (mark outerOpen) _)  = same-mark λ ()
same-restamp st (instEmit (mark outerClose) _) = same-mark λ ()
same-restamp st (instEmit (mark laneStart) _)  = same-mark λ ()
same-restamp st (instEmit (mark (laneDone _)) _)   = same-mark λ ()
same-restamp st (instEmit (mark burstEnd) _)   = same-mark λ ()
same-restamp st (instEmit (mark outerDone) _)  = same-mark λ ()
same-restamp st (instEmit (mark subscribed) _) = same-mark λ ()
same-restamp st (instEmit (mark completed) _)  = same-mark λ ()

-- THE BATCHER'S SOURCE HOLDS: the wrapped program, restamped.
held-top : ∀ {A} (o : SObs [] A) → IH nothing (λ i → i) (plain o) → Held (elaborated o) (root ∷ [])
held-top o hy = held-scan-at restamp same-restamp (root , marked begin) (⟦ wrapped s ⟧ []ᵉ) root
  (held-wrapped s (tt , (λ ()) , tt , (tt , tt)) (IH.holds hy []ᵉ [] (λ ()) record { bound = λ () ; apart = λ () ; worlds = λ () ; outside = λ () ; src-worlds = λ () ; above = λ () ; sends = λ () ; first = λ () ; clear = λ () ; unlisted = λ () ; within = λ () ; owned = λ () }))
  where
    s = elab (λ i → i) (plain o)

-- Opaque: a consumer projects its fields, and a `with` on one would
-- otherwise unfold the whole induction.
opaque
  held : ∀ {A} (o : SObs [] A) → Held (elaborated o) (root ∷ [])
  held o = held-top o (held-⟦⟧ (λ i → i) (plain o))

-- The elaborated program's instants stay dead.
shut : ∀ {A : Set} (o : SObs [] A) → Shut (root ∷ []) (elaborated o)
shut o = Held.shut (held o)
