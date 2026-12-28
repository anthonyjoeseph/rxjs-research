{-# OPTIONS --safe --guardedness #-}

-- EVERY CUT OF AN ELABORATED PROGRAM HOLDS (`simultaneous.Routed.Held`),
-- former by former: a cut is a finite tree, so this is one induction, a
-- `defer` spending one of its depth.
module simultaneous.Held where

open import Data.Bool using (true; false)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Relation.Unary.Any using (there)
open import Data.Nat using (zero; suc)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; [_,_]′)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (sym; trans)

open import Tree using (Obs; Later; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer; mergeᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; hot; enter; DenEnv; spin; Few; Proper; guard) renaming (body to d-body)
open import denotation.Laws using (good-cons)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful)
open import denotation.Laws.Shows using (few-down)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; ok-step; ⊑-refl; ⊑-inside; _⊑_; join; step; here; inW; plain-ix)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Sends using (Sort; own-in; shape; ashape; NoWrap; OwnRow)
open import simultaneous.Routed using (Held; Early; ExI; atI; pastI; Adm; Placed; adm-∪)
open import simultaneous.HeldBase using (EnvHeld; Fresh; UnlistedAt; Ann; Binders; Rows; listed-ext; quiet-sends)
open import simultaneous.HeldComb using (Cutoff; upto; ev; inv-ev)
open import simultaneous.HeldFirst using (FirstBegun; fresh-adm; IH; ih; SendsD; Own; OwnH; OwnD; end-hot; OwnHD; HeldRow; row-sub; before-up)
open import simultaneous.HeldConnect using (early-inst; rootOf-ext)
open import simultaneous.HeldCold using (module Quiet; held-empty; held-of)
open import simultaneous.HeldFormers using (held-cold; held-map; held-scan; held-takeWhile)
open import simultaneous.HeldDefer using (held-defer; placed-defer; module DeferRun)
open import simultaneous.HeldTrigger using (held-trigger)
open import simultaneous.HeldConnEv using (module FlatHots; conn-ev; placed-conn)
open import simultaneous.HeldConnMade using (held-connect)
open import simultaneous.HeldIn using (HeldIn; held-in)
open import simultaneous.HeldIdle using (module CombIdle)
open import simultaneous.HeldScanned using (comb-held)
open import simultaneous.EndDrop using (module CombDrop)
open import simultaneous.LaneLocal using (Fit; FitD; held-fit; flatE; blockE; of-outer; empty-ends)
open import simultaneous.ReaderMoves using (off-world; sub-up; sub≢ix; reader-moves)
open import simultaneous.ReaderBegun using (held-connected)
open import simultaneous.ConnOwn using (own-conn; own-conn-h)
open import simultaneous.ConnSends using (sends-conn)
open import simultaneous.TrigOwn using (own-trigger; own-held-trigger)
open import simultaneous.FlatCtx using (FlatCtx; flatCtx)
open import simultaneous.FlatPlaced using (module FlatPlaced)
open import simultaneous.FlatBegun using (first-conn; first-comb; first-trigger; eh-there; unlisted-conn; unlisted-comb; unlisted-trigger)
open import simultaneous.FlatOwnEnd using (module OwnEnd)
open import simultaneous.FlatOwnLate using (module OwnLate)
open import simultaneous.FlatSends using (module CombSends)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; srcLane; closer)

held-comb : (Φ : FlatCtx) → let open FlatCtx Φ in
            (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
          → FirstBegun eh (enter (ev m trig env₀) (c ⊕ [ ix 1 ])) (c ⊕ [ ix 1 ])
          → HeldIn (Few R) scanned (P ∷ p₀₀ ∷ p₀ ∷ c ∷ p ∷ cs)
held-comb Φ hs T₁ =
  comb-held m op src env′ P _ (good-cons L₃ (good-cons L₂ (good-cons L₁ (good-cons L₀ gd)))) ok₃ (λ kw F → few-down F kw)
    (CombDrop.comb Φ hs T₁) (CombIdle.scan-idle Φ)
  where
    open FlatCtx Φ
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
    eh₀ = eh-there σ₀ eh
    E = empty-ends m env (fresh-adm eh) (p ⊕ [ ix 1 ]) (early-inst [ ix 1 ] ep) (Adm.step (fresh-adm eh) ok fr plain-ix)
    lane : ∀ c → FitD (Hots (hot σ₀ ∷ env)) (Fresh eh) (ev m (srcLane ρ s c) (hot σ₀ ∷ env))
    lane true  = blockE m σ₀ env ad₀ L₀ (proj₁ E) (proj₂ E)
    lane false q okq fq eq = held-fit (IH.holds (hs (λ i → there (ρ i))) (hot σ₀ ∷ env) cs g₀ eh₀ q okq fq eq)
                                      (IH.placed (hs (λ i → there (ρ i))) (hot σ₀ ∷ env) cs g₀ eh₀ q okq fq eq)

-- What a stream sends, at one subscription.
SendsAt : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → Sort → ∀ {A} → EmissionSet (IE A) → Pos → Set₁
SendsAt {Γ} eh S t p =
    (∀ {X} (j : X ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → Sort.Fit S y (ashape e))
  → (∀ {y} s → NoWrap s → OwnRow (Binders Γ (λ j → Rows (EnvHeld.bound eh j))) p y → Sort.Fit S y s)
  → (∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
  → ∀ {y e} → t y e → Sort.Fit S y (shape e)

-- A FLATMAP AT `p`: the four connects sharing its outer, and the scan
-- they feed, in one context (`Φ`).  Each fact of it is its scan's, read
-- past the connects.
module Flat (m : Cutoff) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) op (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
            (hs : ∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
            (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
            (env : DenEnv Δ) cs (g : GoodEnv env) (eh : EnvHeld ρ env cs) p (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p) where
  open FlatHots m ρ op f s env p using (trig; real; c; p₀; p₀₀; P; env₀; env′; σ₀; σ₁; σ₂; σ₃)

  private
    module Src = IH (hs (λ i → there (ρ i)))

    hn : EnvHeld (λ i → there (ρ i)) env₀ cs
    hn = eh-there σ₀ eh

  module _ (L₀ : Lawful σ₀) (ok₀ : Ok (Hots env₀) c) (ep₀ : Early c) where
    ctx : (L₁ : Lawful σ₁) (L₂ : Lawful σ₂) (L₃ : Lawful σ₃) → Ok (Hots (hot σ₁ ∷ env₀)) p₀ → Ok (Hots (hot σ₂ ∷ hot σ₁ ∷ env₀)) p₀₀
        → Ok (Hots env′) P → Early P → FlatCtx
    ctx L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ = flatCtx m ρ op f s env cs g eh hf p ok fr ep
      (held-trigger m ρ s env cs p g ok ep (fresh-adm eh) fr (Src.holds env₀ cs (good-cons L₀ g) hn))
      (λ r sh → Fit.placed (trig-fit m ρ s env cs g eh hs p ok fr ep L₀ (c ⊕ [ ix 1 ]) (ok-step c ok₀)
                              (Adm.step (adm-∪ {t = σ₀} (fresh-adm eh)) ok₀ (Adm.bare (fresh-adm eh) fr λ ()) plain-ix) (early-inst [ ix 1 ] ep₀))
                           (proj₁ r) sh)
      L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃

    begun : FirstBegun eh (enter (ev m trig env₀) (c ⊕ [ ix 1 ])) (c ⊕ [ ix 1 ])
    begun = first-trigger m ρ s env cs p g ok ep eh fr (Src.first env₀ cs (good-cons L₀ g) hn)

  g₁ : Lawful σ₀ → Lawful σ₁ → GoodEnv (hot σ₁ ∷ env₀)
  g₁ L₀ L₁ = good-cons L₁ (good-cons L₀ g)

  g₂ : Lawful σ₀ → Lawful σ₁ → Lawful σ₂ → GoodEnv (hot σ₂ ∷ hot σ₁ ∷ env₀)
  g₂ L₀ L₁ L₂ = good-cons L₂ (g₁ L₀ L₁)

  T : EmissionSet (IE B)
  T = enter (ev m (elab ρ (flatMap op f s)) env) p

  -- Its lanes hang on admissible rows.
  placed : Placed (Fresh eh) T
  placed =
    placed-conn m empty _ env g {F = Fresh eh} {G = Fresh eh} (λ x → x) p ok λ L₀ ok₀ →
      placed-conn m trig _ _ (good-cons L₀ g) {F = Fresh eh} {G = Fresh eh} (λ x → x) c ok₀ λ L₁ ok₁ →
        placed-conn m closer _ _ (g₁ L₀ L₁) {F = Fresh eh} {G = Fresh eh} (λ x → x) p₀ ok₁ λ L₂ ok₂ →
          placed-conn m real _ _ (g₂ L₀ L₁ L₂) {F = Fresh eh} {G = Fresh eh} (λ x → x) p₀₀ ok₂ λ L₃ ok₃ →
            FlatPlaced.placed (ctx L₀ ok₀ (early-inst [ ix 0 ] ep) L₁ L₂ L₃ ok₁ ok₂ ok₃
              (early-inst [ ix 0 ] (early-inst [ ix 0 ] (early-inst [ ix 0 ] (early-inst [ ix 0 ] ep)))))

  -- Its first begin lies ahead of a binder timer's end.
  first : FirstBegun eh T p
  first =
    first-conn m eh empty _ env g p ok ep λ L₀ ok₀ ep₀ →
      first-conn m eh trig _ _ (good-cons L₀ g) c ok₀ ep₀ λ L₁ ok₁ ep₁ →
        first-conn m eh closer _ _ (g₁ L₀ L₁) p₀ ok₁ ep₁ λ L₂ ok₂ ep₂ →
          first-conn m eh real _ _ (g₂ L₀ L₁ L₂) p₀₀ ok₂ ep₂ λ L₃ ok₃ ep₃ →
            first-comb (ctx L₀ ok₀ ep₀ L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃) (begun L₀ ok₀ ep₀)

  -- It begins no instant under a listed position.
  unlisted : UnlistedAt eh T p
  unlisted =
    unlisted-conn m eh empty _ env g p ok ep λ L₀ ok₀ ep₀ →
      unlisted-conn m eh trig _ _ (good-cons L₀ g) c ok₀ ep₀ λ L₁ ok₁ ep₁ →
        unlisted-conn m eh closer _ _ (g₁ L₀ L₁) p₀ ok₁ ep₁ λ L₂ ok₂ ep₂ →
          unlisted-conn m eh real _ _ (g₂ L₀ L₁ L₂) p₀₀ ok₂ ep₂ λ L₃ ok₃ ep₃ →
            unlisted-comb (ctx L₀ ok₀ ep₀ L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃)
              (unlisted-trigger m ρ s env cs p g ok ep eh fr (Src.unlisted env₀ cs (good-cons L₀ g) hn))

  holds : Held T (p ∷ cs)
  holds =
    conn-ev m empty _ env cs g p ok ep λ L₀ ok₀ ep₀ → held-in (
      conn-ev m trig _ _ (p ∷ cs) (good-cons L₀ g) c ok₀ ep₀ λ L₁ ok₁ ep₁ → held-in (
        conn-ev m closer _ _ (c ∷ p ∷ cs) (g₁ L₀ L₁) p₀ ok₁ ep₁ λ L₂ ok₂ ep₂ → held-in (
          conn-ev m real _ _ (p₀ ∷ c ∷ p ∷ cs) (g₂ L₀ L₁ L₂) p₀₀ ok₂ ep₂ λ L₃ ok₃ ep₃ →
            held-comb (ctx L₀ ok₀ ep₀ L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃) hs (begun L₀ ok₀ ep₀))))

  -- It sends rows of every sort its source and lanes send.
  sends : ∀ (S : Sort) → SendsAt eh S T p
  sends S bo own cl =
    sends-conn m empty _ env g p ok ep S λ L₀ ok₀ ep₀ →
      sends-conn m trig _ _ (good-cons L₀ g) c ok₀ ep₀ S λ L₁ ok₁ ep₁ →
        sends-conn m closer _ _ (g₁ L₀ L₁) p₀ ok₁ ep₁ S λ L₂ ok₂ ep₂ →
          sends-conn m real _ _ (g₂ L₀ L₁ L₂) p₀₀ ok₂ ep₂ S λ L₃ ok₃ ep₃ →
            CombSends.sends (ctx L₀ ok₀ ep₀ L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃) (begun L₀ ok₀ ep₀) hs S bo own cl

  -- What it owns of a held binder's instant.
  owns : Own eh T p
  owns =
    own-conn m eh empty _ env g p ok ep p λ L₀ ok₀ ep₀ →
      own-conn m eh trig _ _ (good-cons L₀ g) c ok₀ ep₀ p λ L₁ ok₁ ep₁ →
        own-conn m eh closer _ _ (g₁ L₀ L₁) p₀ ok₁ ep₁ p λ L₂ ok₂ ep₂ →
          own-conn m eh real _ _ (g₂ L₀ L₁ L₂) p₀₀ ok₂ ep₂ p λ L₃ ok₃ ep₃ →
            OwnEnd.own-comb (ctx L₀ ok₀ ep₀ L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃) hs (begun L₀ ok₀ ep₀)
              (own-trigger m ρ s env cs p g ok ep eh fr (Src.own env₀ cs (good-cons L₀ g) hn))

  -- What it owns of a held binder's row below an older binder's end.
  owns-held : OwnH eh T p
  owns-held =
    own-conn-h m eh empty _ env g p ok ep p λ L₀ ok₀ ep₀ →
      own-conn-h m eh trig _ _ (good-cons L₀ g) c ok₀ ep₀ p λ L₁ ok₁ ep₁ →
        own-conn-h m eh closer _ _ (g₁ L₀ L₁) p₀ ok₁ ep₁ p λ L₂ ok₂ ep₂ →
          own-conn-h m eh real _ _ (g₂ L₀ L₁ L₂) p₀₀ ok₂ ep₂ p λ L₃ ok₃ ep₃ →
            OwnLate.own-comb-h (ctx L₀ ok₀ ep₀ L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃) hs (begun L₀ ok₀ ep₀)
              (own-trigger m ρ s env cs p g ok ep eh fr (Src.own env₀ cs (good-cons L₀ g) hn))
              (own-held-trigger m ρ s env cs p g ok ep eh fr (Src.own-held env₀ cs (good-cons L₀ g) hn))

-- A deferral's rows are its body's, one label down: a reader joined above
-- one reads the body's world, or leads the deferral.
own-next : ∀ K n {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs)
         → OwnD eh (ev (upto K n) (elab ρ (Later.force l)) env) → OwnD eh (ev (upto K (suc n)) (elab ρ (defer l)) env)
own-next K n ρ l env cs g eh ow p ok fr ep Js E w lt hy ry () (guard , _) nx κ
own-next K n ρ l env cs g eh ow p ok fr ep Js {h} E {e₁} w lt hy ry lv (d-body x , _) nx κ =
  [ (λ r → off-world (proj₁ ok) w lt (sub-up h p r sub≢ix))
  , (λ w′ → ow (p ⊕ [ ix 1 ]) (ok-step p ok) (Adm.step (fresh-adm eh) ok fr plain-ix) (early-inst [ ix 1 ] ep) Js E w′ lt hy
               (trans ry (sym (rootOf-ext p [ ix 1 ]))) lv x nx
               λ (yb , b , yby , ybh , k) → κ (yb , DR.lift b , yby , before-up eh {Hots env} {p} {p ⊕ [ ix 1 ]} 1 (λ q → q) (proj₂ ok) (⊑-refl _) ybh , λ rs₁ rs₂ mt → k rs₁ rs₂ (DR.back mt))) ]′
  (reader-moves (inW (InvAt.world (inv-ev (upto K n) (elab ρ (Later.force l)) env g (p ⊕ [ ix 1 ]) (ok-step p ok)) x)) hy
     λ hh le → proj₂ ok hh (join (inj₁ (end-hot eh E)) w lt) (⊑-inside le))
  where module DR = DeferRun (ev (upto K n) (elab ρ (Later.force l)) env) p

own-held-next : ∀ K n {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs)
              → OwnHD eh (ev (upto K n) (elab ρ (Later.force l)) env) → OwnHD eh (ev (upto K (suc n)) (elab ρ (defer l)) env)
own-held-next K n ρ l env cs g eh ow p ok fr ep Js E hr w lt hy ry () (guard , _) nx κ
own-held-next K n ρ l env cs g eh ow p ok fr ep Js {h} E hr {e₁} w lt hy ry lv (d-body x , _) nx κ =
  [ (λ r → off-world (proj₁ ok) w lt (sub-up (HeldRow.g hr) p r sub≢ix))
  , (λ w′ → ow (p ⊕ [ ix 1 ]) (ok-step p ok) (Adm.step (fresh-adm eh) ok fr plain-ix) (early-inst [ ix 1 ] ep) Js E (row-sub [ ix 1 ] hr) w′ lt hy
               (trans ry (sym (rootOf-ext p [ ix 1 ]))) lv x nx
               λ (yb , b , yby , ybh , k) → κ (yb , DR.lift b , yby , before-up eh {Hots env} {p} {p ⊕ [ ix 1 ]} 1 (λ q → q) (proj₂ ok) (⊑-refl _) ybh , λ rs₁ rs₂ mt → k rs₁ rs₂ (DR.back mt))) ]′
  (reader-moves (inW (InvAt.world (inv-ev (upto K n) (elab ρ (Later.force l)) env g (p ⊕ [ ix 1 ]) (ok-step p ok)) x)) hy
     λ hh le → proj₂ ok hh (join (inj₁ (HeldRow.g-hot hr)) w lt) (⊑-inside le))
  where
    module DR = DeferRun (ev (upto K n) (elab ρ (Later.force l)) env) p

-- A deferral's begin is its body's, one step down, and so is the begin
-- at or before it: whatever names the body's label names the defer's.
first-next : ∀ K n {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) env cs (eh : EnvHeld ρ env cs) p
           → FirstBegun eh (enter (ev (upto K n) (elab ρ (Later.force l)) env) (p ⊕ [ ix 1 ])) (p ⊕ [ ix 1 ])
           → FirstBegun eh (enter (ev (upto K (suc n)) (elab ρ (defer l)) env) p) p
first-next K n ρ l env cs eh p bg (d-body x , _) nx J w aE rE iE k =
  bg x (λ e → nx (exI e)) J w aE rE iE λ (w′ , wb , lt) → k (w′ , DeferRun.lift (ev (upto K n) (elab ρ (Later.force l)) env) p wb , lt)
  where
    exI : ∀ {y} → ExI ((p ⊕ [ ix 1 ]) ∷ cs) y → ExI (p ∷ cs) y
    exI (atI r)   = atI (trans r (rootOf-ext p [ ix 1 ]))
    exI (pastI x) = pastI x

-- A DEFERRAL SENDS what its body sends, one step down, and a skip.
sends-next : ∀ K n {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) → IH (upto K n) ρ (Later.force l)
           → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → SendsD eh (ev (upto K (suc n)) (elab ρ (defer l)) env)
sends-next K n ρ l hs env cs g eh S p ok fr ep bd own cl (guard , _) = Sort.fit-skip S
sends-next K n ρ l hs env cs g eh S p ok fr ep bd own cl (d-body x , _) =
  IH.sends hs env cs g eh S (p ⊕ [ ix 1 ]) (ok-step p ok) (Adm.step (fresh-adm eh) ok fr plain-ix) (early-inst [ ix 1 ] ep) bd
    (λ s nw w → own s nw (own-in (inW (step here plain-ix)) w)) cl x

held-flatMap : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) op (f : A → Obs Timeline Γ B) s
             → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
             → (∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a)) → IH m ρ (flatMap op f s)
held-flatMap m ρ op f s hs hf = ih
  (λ env cs g eh p ok fr ep → Flat.holds m ρ op f s hs hf env cs g eh p ok fr ep)
  (λ env cs g eh p ok fr ep → Flat.placed m ρ op f s hs hf env cs g eh p ok fr ep)
  (λ env cs g eh p ok fr ep → Flat.first m ρ op f s hs hf env cs g eh p ok fr ep)
  (λ env cs g eh S p ok fr ep → Flat.sends m ρ op f s hs hf env cs g eh p ok fr ep S)
  (λ env cs g eh p ok fr ep → Flat.owns m ρ op f s hs hf env cs g eh p ok fr ep)
  (λ env cs g eh p ok fr ep → Flat.owns-held m ρ op f s hs hf env cs g eh p ok fr ep)
  (λ env cs g eh p ok fr ep → Flat.unlisted m ρ op f s hs hf env cs g eh p ok fr ep)

-- PAST ITS DEPTH a deferral shows only skips.
held-zero : ∀ K {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) → IH (upto K zero) ρ (defer l)
held-zero K ρ l = ih (λ env cs g eh p ok fr ep → Quiet.held _ p cs ep (λ { ((spin _ , _) , _) () }) λ { ((() , _) , _) })
  (λ { env cs g eh p ok fr ep ((spin _ , _) , _) () })
  (λ env cs g eh p ok fr ep → Quiet.first (enter (ev (upto K zero) (elab ρ (defer l)) env) p) p cs ep (λ { ((spin _ , _) , _) () }) (λ { ((() , _) , _) }) eh)
  (λ env cs g eh S p ok fr ep bd own cl x → quiet-sends {t = enter (ev (upto K zero) (elab ρ (defer l)) env) p} (λ { ((spin _ , _) , _) () }) S x)
  (λ { env cs g eh p ok fr ep Js E w lt hy ry () ((spin _ , _) , _) nx κ })
  (λ { env cs g eh p ok fr ep Js E hr w lt hy ry () ((spin _ , _) , _) nx κ })
  (λ { env cs g eh p ok fr ep ((() , _) , _) })

held-next : ∀ K n {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A)
          → IH (upto K n) ρ (Later.force l) → IH (upto K (suc n)) ρ (defer l)
held-next K n ρ l hs@(ih h pl bg _ ow oh ul) = ih
  (λ env cs g eh p ok fr ep →
    held-defer (ev (upto K n) (elab ρ (Later.force l)) env) p cs (h env cs g eh (p ⊕ [ ix 1 ]) (ok-step p ok) (Adm.step (fresh-adm eh) ok fr plain-ix) (early-inst [ ix 1 ] ep)))
  (λ env cs g eh p ok fr ep →
    placed-defer (ev (upto K n) (elab ρ (Later.force l)) env) p (pl env cs g eh (p ⊕ [ ix 1 ]) (ok-step p ok) (Adm.step (fresh-adm eh) ok fr plain-ix) (early-inst [ ix 1 ] ep)))
  (λ env cs g eh p ok fr ep →
    first-next K n ρ l env cs eh p (bg env cs g eh (p ⊕ [ ix 1 ]) (ok-step p ok) (Adm.step (fresh-adm eh) ok fr plain-ix) (early-inst [ ix 1 ] ep)))
  (sends-next K n ρ l hs)
  (λ env cs g eh → own-next K n ρ l env cs g eh (ow env cs g eh))
  (λ env cs g eh → own-held-next K n ρ l env cs g eh (oh env cs g eh))
  (λ { env cs g eh p ok fr ep (d-body x , _) ls cy →
       ul env cs g eh (p ⊕ [ ix 1 ]) (ok-step p ok) (Adm.step (fresh-adm eh) ok fr plain-ix) (early-inst [ ix 1 ] ep) x (listed-ext eh [ ix 1 ] ls) cy })

-- EVERY CUT HOLDS: a finite tree, former by former.
held-cut : ∀ K n {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (o : Obs Timeline Γ A) → IH (upto K n) ρ o
held-cut K n       ρ (cold c)          = held-cold (upto K n) ρ c
held-cut K n       ρ empty             = held-empty (upto K n) ρ
held-cut K n       ρ (of xs)           = held-of (upto K n) ρ xs
held-cut K n       ρ (map f s)         = held-map (upto K n) ρ f s (held-cut K n ρ s)
held-cut K n       ρ (scan f z s)      = held-scan (upto K n) ρ f z s (held-cut K n ρ s)
held-cut K n       ρ (takeWhile i p s) = held-takeWhile (upto K n) ρ i p s (held-cut K n ρ s)
held-cut K n       ρ (flatMap op f s)  = held-flatMap (upto K n) ρ op f s (λ ρ′ → held-cut K n ρ′ s) λ a ρ′ → held-cut K n ρ′ (f a)
held-cut K n       ρ (connect s b)     = held-connect (upto K n) ρ s b (held-cut K n ρ s) λ ρ′ → held-cut K n ρ′ b
held-cut K n       ρ (connected i)     = held-connected (upto K n) ρ i
held-cut K zero    ρ (defer l)         = held-zero K ρ l
held-cut K (suc n) ρ (defer l)         = held-next K n ρ l (held-cut K n ρ (Later.force l))
