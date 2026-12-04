{-# OPTIONS --guardedness #-}

-- A READER KEEPS ITS FIRST BEGIN AHEAD OF A BINDER TIMER'S END: it
-- copies the binder's begins, whose first comes before the end
-- (`EnvHeld.first`), and shows every annotated row past its subscription;
-- a begin no later than the subscription shares the exempt instant, and
-- so does a join.  The copy lies before the end too: the end is no row
-- under the binder's begin, since one binder's annotation is flat, a
-- binder bound outside another has no row in an instant of the inner
-- one's own timer, and an inner binder's world holds no row of an outer
-- one's.
module simultaneous.ReaderBegun where

import Data.List as L
open import Data.List using ([]; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (lookup)
open import Data.Maybe using (just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Relation.Nullary as Nl
import Data.Nat.Properties as ℕP
open import Tree using (connected)
open import denotation.Position using (Pos; ix; sub; last; _⊕_; instant; fired; _▸_; cascade)
open import denotation.EmissionSet using (DenEnv; enter; out; end; _≺_)
open import denotation.Laws.Worlds using (GoodEnv; ok-step; ⊑-inside; W; InvAt; _⊑_; ⊑-≼; ⊑-snoc⁺; ⊑-trans)
open import denotation.Laws.Truth using (instant-⊑)
open import denotation.Laws.Modulus using (≼-or-≻; ≺-≼-≺)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.Routed using (Carried; c-value; c-stop; c-over; c-done; c-end; ExI; atI; pastI; nameOf)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldBase using (EnvHeld; Bound; Ann; Outside; IH; ih; FirstBegun; FirstD;
  root-inst; under-root; apart-at; module Binds; Fresh)
open import simultaneous.HeldRead using (read-at; read-end-at)
open import simultaneous.HeldReader using (module Reader; placed-connected; hots-one)
open import simultaneous.HeldRead using (RD; nameOf-rl)
open import simultaneous.HeldShow using (module Show; to-rd)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.HeldBase using (sandwich)
open import denotation.Laws.Worlds using (⊕-identityʳ)
open import denotation.Laws.Modulus using (≼-split; ≺-irrefl; ≼-refl; ≺→≼)
open import simultaneous.Horizon using (past-sub)
open import Data.Sum using (_⊎_)
open import simultaneous.HeldRead using (Rl)
open import denotation.Events using (<ᵖ-apart)
open import denotation.EmissionSet using (_≼_)
open import Data.Bool.Properties using (T-≡)
open import Function using (Equivalence)
open import simultaneous.Routed using (exI-ext)
open import simultaneous.TableEnv using (ok-mono)
open import simultaneous.HeldBack using (ann-proper)
open import simultaneous.WorldInst using (w-map)
open import simultaneous.TrackShows using (pos)
open import simultaneous.LaneFirst using (SameIx; same; pos-inj; outside-of)
open import simultaneous.SObs using (lone; module Elaborate)
open import denotation.Events using (Timeline; fresh)
open import denotation.Position using (root; _≟ᵖ_)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; elab; annotate)

module ReadBegun {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs)
                 {A} (i : A ∈ Γ) {p} (fr : Fresh eh p) where
  open Binds eh using (BR)

  b = EnvHeld.bound eh i
  ng = apart-at (proj₁ fr) i
  T′ = enter (RD (lookup env (ρ (∈-map⁺ AIE i)))) p
  IA = inv-ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b) (Bound.good b) (Bound.at b ⊕ [ ix 1 ]) (ok-step (Bound.at b) (Bound.ok b))

  ext : ∀ {q y} → q ⊑ y → ExI cs q → ExI cs y
  ext (zs , refl) x = exI-ext zs x

  -- Where the reader shows an annotated row.
  Wv : Pos → Pos
  Wv w = ((((w ⊕ [ sub p ]) ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

  wv : ∀ w → w ⊑ Wv w
  wv w = ⊑-trans (⊑-trans (⊑-trans (⊑-trans (⊑-snoc⁺ w) (⊑-snoc⁺ _)) (⊑-snoc⁺ _)) (⊑-snoc⁺ _)) (⊑-snoc⁺ _)

  -- A begin no later than the subscription, in the row's instant:
  -- the subscription is in that instant too.
  at-p : ∀ w {q} → w ≼ p → p ≺ q → instant w ≡ instant q → instant w ≡ instant p
  at-p w {q} le pq iw with ≼-split {w} {p} le
  ... | inj₁ wp   = sym (sandwich {w} {p} {q} wp pq (sym iw))
  ... | inj₂ refl = refl

  -- A row before another it does not lie over: shown before it too.
  past : ∀ w {q} → w ≺ q → (∀ l ls → q ≡ w ⊕ (l ∷ ls) → ⊥) → Wv w ≺ q
  past w {q} wq nu with wv w
  ... | zs , eq = subst (_≺ q) (sym eq) (Equivalence.from T-≡ (<ᵖ-apart w q zs (Equivalence.to T-≡ wq) noext))
    where
      noext : ∀ ys → q ≡ w ⊕ ys → ⊥
      noext []       eq′ = ≺-irrefl {w} (subst (w ≺_) (trans eq′ (⊕-identityʳ w)) wq)
      noext (l ∷ ls) eq′ = nu l ls eq′

  -- Two annotated rows lie apart, the annotation being flat.
  before : ∀ w {q e e′} → Ann b q e → w ≺ q → Ann b w e′ → Wv w ≺ q
  before w {q} {e} aq wq aw = past w wq λ l ls eq → InvAt.flat IA aw (subst (λ z → Ann b z e) eq aq)

  -- No binder's end lies under another's row in an instant of the end
  -- binder's own timer.
  over : ∀ {Y} (J : Y ∈ Γ) {tm ev′ l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev′ ▸ l′)
       → ∀ {w yE r′} → Ann b w (out r′) → Ann (EnvHeld.bound eh J) yE end → instant w ≡ cascade tm ev′ l′
       → ∀ l ls → yE ≡ w ⊕ (l ∷ ls) → ⊥
  over J wt {w} {yE} aw aE iw l ls eq with ℕP.<-cmp (pos J) (pos i)
  ... | tri< lt _ _ =
    proj₂ (ok-step (Bound.at (EnvHeld.bound eh J)) (Bound.ok (EnvHeld.bound eh J)))
      (EnvHeld.outside eh J (outside-of Γ BR J i lt (_ , ann-proper b aw tt)))
      (w-map (EnvHeld.outside eh J) wt) (⊑-inside (under-root w iw))
  ... | tri> _ _ gt =
    proj₂ (ok-step (Bound.at b) (Bound.ok b))
      (EnvHeld.outside eh i (outside-of Γ BR i J gt (end , ann-proper (EnvHeld.bound eh J) aE tt)))
      (w-map (EnvHeld.outside eh i) (EnvHeld.worlds eh i aw)) (⊑-inside (l ∷ ls , eq))
  ... | tri≈ _ q _ = flat (pos-inj i J (sym q)) aE
    where
      flat : ∀ {Y} {J′ : Y ∈ Γ} → SameIx i J′ → Ann (EnvHeld.bound eh J′) yE end → ⊥
      flat same aE′ = InvAt.flat IA aw (subst (λ z → Ann b z end) eq aE′)

  -- A binder's end lies under no annotated row in its timer's instant.
  off : ∀ {Y} (J : Y ∈ Γ) {tm ev′ l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev′ ▸ l′)
      → ∀ {w yE r′} → Ann b w (out r′) → Ann (EnvHeld.bound eh J) yE end → instant w ≡ cascade tm ev′ l′ → w ≺ yE → Nl.¬ w ⊑ yE
  off J wt {w} aw aE iw wE ([] , refl) = ≺-irrefl {w} (subst (w ≺_) (⊕-identityʳ w) wE)
  off J wt aw aE iw wE (l ∷ ls , refl) = over J wt aw aE iw l ls refl

  postulate
    -- A READER'S BEGIN NO ANNOTATED BEGIN SENT IS A JOIN, sent at the
    -- first annotated row past the subscription, of an instant begun no
    -- later than it: the subscription's own.
    join-exempt : ∀ {q₁ r me y} → Ann b q₁ (out (r , me)) → p ≺ q₁ → Rl y (q₁ ⊕ [ sub p ]) → T′ y (out (instEmit (mark begin) (nameOf y)))
                → me ≡ just (instEmit (mark begin) (nameOf y)) ⊎ ExI (p ∷ cs) y

  -- A begin the reader copies from an annotated begin: the binder's first
  -- begin of the instant, copied, or the subscription's instant.
  from : ∀ {q₁ r n y} → Ann b q₁ (out (r , just (instEmit (mark begin) n))) → p ≺ q₁ → Rl y (q₁ ⊕ [ sub p ])
       → T′ y (out (instEmit (mark begin) n)) → Nl.¬ ExI (p ∷ cs) y
       → ∀ {Y} (J : Y ∈ Γ) {tm ev′ l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev′ ▸ l′)
       → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant y ≡ instant yE → instant yE ≡ cascade tm ev′ l′
       → Nl.¬ Nl.¬ Σ Pos λ w → T′ w (out (instEmit (mark begin) n)) × w ≼ y × w ≺ yE × instant w ≡ instant y
  from {q₁} {_} {n} {y} aq pq yq x nx J wt {yE} aE iy iE k =
    EnvHeld.first eh i J aq (λ e → nx (pastI (ext qy e))) wt aE iq iE λ (wb , r′ , ab , wq , wE , iw) →
    [ (λ le → nx (atI (root-inst {y} {p} (trans (instant-⊑ qy) (trans (sym iw) (at-p wb le pq iw))))))
    , (λ pw → pick pw ab wq wE iw)
    ]′ (≼-or-≻ wb p)
    where
      qy : q₁ ⊑ y
      qy = ⊑-trans (⊑-snoc⁺ q₁) yq
      iq : instant q₁ ≡ instant yE
      iq = trans (sym (instant-⊑ qy)) iy
      pick : ∀ {wb r′} → p ≺ wb → Ann b wb (out (r′ , just (instEmit (mark begin) n))) → wb ≼ q₁ → wb ≺ yE → instant wb ≡ instant q₁ → ⊥
      pick {wb} pw ab wq wE iw with ≼-split {wb} {q₁} wq
      ... | inj₂ refl = k (y , x , ≼-refl {y} , past-sub qy (≺→≼ {q₁} {yE} wE) (off J wt aq aE (trans iq iE) wE) , refl)
      ... | inj₁ lt   =
        k ( Wv wb , to-rd b p ng (Show.val-row b p ng pw ab) , ≺→≼ {Wv wb} {y} (≺-≼-≺ {Wv wb} {q₁} {y} (before wb aq lt ab) (⊑-≼ qy))
           , past wb wE (over J wt ab aE (trans iw (trans iq iE)))
           , trans (instant-⊑ (wv wb)) (trans iw (sym (instant-⊑ qy))) )

  first : FirstBegun eh T′ p
  first x nx J wt aE iy iE κ with read-at b p x
  ... | q₁ , r , me , aq , pq , yq , inj₁ refl = from aq pq yq x nx J wt aE iy iE κ
  ... | q₁ , r , me , aq , pq , yq , inj₂ refl with join-exempt aq pq yq x
  ...   | inj₁ refl = from aq pq yq x nx J wt aE iy iE κ
  ...   | inj₂ e    = nx e

first-connected : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (i : A ∈ Γ) (env : DenEnv Δ) cs → GoodEnv env
                → (eh : EnvHeld ρ env cs) → FirstD eh (ev m (elab ρ (connected i)) env)
first-connected nothing  ρ i env cs g eh p ok fr ep = ReadBegun.first eh i fr
first-connected (just n) ρ i env cs g eh p ok fr ep = ReadBegun.first eh i fr

held-connected : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (i : A ∈ Γ) → IH m ρ (connected i)
held-connected nothing  ρ i = ih (λ env cs g eh p ok fr ep → Reader.held (EnvHeld.bound eh i) p (apart-at (proj₁ fr) i) ep
                                 (ok-mono (hots-one env (ρ (∈-map⁺ AIE i))) ok)) (placed-connected nothing ρ i) (first-connected nothing ρ i)
held-connected (just n) ρ i = ih (λ env cs g eh p ok fr ep → Reader.held (EnvHeld.bound eh i) p (apart-at (proj₁ fr) i) ep
                                 (ok-mono (hots-one env (ρ (∈-map⁺ AIE i))) ok)) (placed-connected (just n) ρ i) (first-connected (just n) ρ i)
