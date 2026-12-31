{-# OPTIONS --safe --guardedness #-}

-- A BATCH MEANS WHAT THE BATCHER RUNS (`batch-meant`), over any run alike
-- to the one it subscribes; and an elaborated batch runs the batcher
-- (`batcher-runs`), whatever environment it is read in.
module simultaneous.BatchMeant where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (_∷_; lookup) renaming ([] to []ᴬ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (Obs; ObsOf; LaterOf; mergeᶠ; switchᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect;
  connected; defer; batch-simultaneous)
open import denotation.Position using (Pos; ix; shutAt; _⊕_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (EmissionSet; Den; DenEnv; hot; Proper; enter; approx; ⟦_⟧; _≺_; module Op)
open import denotation.Laws using (inv-approx; good-cons; settle) renaming (from to within)
open import denotation.Laws.Alike using (_≐_; rows; to; ≐-refl; ≐-sym; ≐-trans; ≐-cut; map-alike; scan-alike; take-alike;
  defer-alike; hot-alike; conn-alike; lim-alike; flat-alike; subscribed)
open import denotation.Laws.Connect using (ok₀)
open import denotation.Laws.Count using (agree-all; limit; ≈ᶜ-trans)
open import denotation.Laws.FlatInv using (flatMap-inv)
open import denotation.Laws.HotInv using (lawful-hot)
open import denotation.Laws.Modulus using (LimD; ≺-trans; ≺-ext; trunc-to)
open import denotation.Laws.Shows using (k-shows)
open import denotation.Laws.ShowsEv using (sk-approx)
open import denotation.Laws.Worlds using (Ok; InvD; GoodEnv; Hots; Lawful; Shows; ok-step; _∪ʰ_)
open import denotation.Laws.Worlds.Leaves using (of-inv; empty-inv)
open import simultaneous.Answered using (elab-at; Told; told-by; block-at; module Share) renaming (more to told-more)
open import simultaneous.Batch using (Held; first; more; fresh; BatchT; marks; leaves; closes; ends; quiet)
open import simultaneous.Batched using (toldᴰ; readsᴰ; foldᴰ; batcherᴰ; module Rows)
open import simultaneous.Begun using (Ans; At; widen)
open import simultaneous.BegunOps using (IsBegin; Or; Src; src-at)
open import simultaneous.Heeded using (fH)
open import simultaneous.InstEmit using (begin; valuesOf)
open import simultaneous.Meaning using (eachᴰ; mergedᴰ; pairᴰ; batchᴰ; means; meaning)
open import simultaneous.SObs using (Fixed; fixedˢ; timed; ext; module Elaborate)
open import simultaneous.Told using (body)

open Elaborate {C = Timeline} ending using (IE; Read; emit; over; done; going; heed; Batching; bstep; both; beginsOf; mapIE; scanIE; passes;
  batchˢ; reads; told; concatˢ; elab; elaborate; srcLane; outLane)

------------------------------------------------------------------------
-- A batch reads only its run's rows

module Carry {A : Set} {X X′ : EmissionSet (IE A)} {W W′ : EmissionSet (IE (List A))} {p : Pos}
             (f : ∀ {k e} → X k e → X′ k e) (b : ∀ {k e} → X′ k e → X k e) (w : ∀ {k e} → W k e → W′ k e) where
  held : ∀ {q vs} → Held X q vs → Held X′ q vs
  held (first x mn)          = first (f x) (λ y → mn (b y))
  held (more h x lt nx same) = more (held h) (f x) lt (λ y → nx (b y)) same
  held (fresh h x lt nx ne)  = fresh (held h) (f x) lt (λ y → nx (b y)) ne

  carry : ∀ {k e} → BatchT X W p k e → BatchT X′ W′ p k e
  carry (marks h)                 = marks (held h)
  carry (leaves h l g (ks , few)) = leaves (held h) (λ y → l (b y)) (λ y → g (b y)) (ks , λ y → few (b y))
  carry (closes h l x same)       = closes (held h) (λ y → l (b y)) (f x) same
  carry (ends x)                  = ends (f x)
  carry (quiet y s)               = quiet (w y) s

batchT-alike : ∀ {A : Set} {X X′ : EmissionSet (IE A)} {W W′ p} → X ≐ X′ → W ≐ W′ → BatchT X W p ≐ BatchT X′ W′ p
batchT-alike a c = rows (Carry.carry (to a) (to (≐-sym a)) (to c) , Carry.carry (to (≐-sym a)) (to a) (to (≐-sym c)))

------------------------------------------------------------------------
-- The batcher, whatever environment it is read in

module _ {A : Set} where
  -- The run handed on, then `done`.
  lane : ∀ {Δ} → Bool → Obs Timeline (IE A ∷ Δ) (Read A)
  lane c = if c then map emit (connected (here refl)) else of (done ∷ [])

  handed : ∀ {Δ} → Obs Timeline (IE A ∷ Δ) (Read A)
  handed = concatˢ (map emit (connected (here refl))) (of (done ∷ []))

  handed-alike : ∀ {n Δ} {ρ : DenEnv Δ} {t t′ : EmissionSet (IE A)} → t ≐ t′ → ∀ q → enter (approx n handed (hot t ∷ ρ)) q ≐ enter (⟦ body ⟧ (hot t′ ∷ []ᴬ)) q
  handed-alike {n} {ρ = ρ} {t} {t′} a q = flat-alike (mergeᶠ (just 1)) (λ c → approx n (lane c) (hot t ∷ ρ)) (λ c → ⟦ lane c ⟧ (hot t′ ∷ []ᴬ)) (Op.of both) (Op.of both) ≐-refl
    λ { true {z} _ → map-alike emit (hot t) (hot t′) (hot-alike a z) ; false _ → ≐-refl }

  heed-alike : ∀ {n Δ} {ρ : DenEnv Δ} (r : Read A) q → enter (approx n (heed r) ρ) q ≐ enter (fH r) q
  heed-alike {n} {Δ} {ρ} (emit e) q = flat-alike (mergeᶠ nothing) (λ c → approx n (asks c) ρ) (λ c → ⟦ asks c ⟧ []ᴬ) (Op.of both) (Op.of both) ≐-refl λ { true _ → ≐-refl ; false _ → ≐-refl }
    where
      asks : ∀ {Δ} → Bool → Obs Timeline Δ (Read A)
      asks c = if c then cold (ending over) else of (emit e ∷ [])
  heed-alike over     q = ≐-refl
  heed-alike done     q = ≐-refl

  told-alike : ∀ {t t′ : EmissionSet (IE A)} → t ≐ t′ → ∀ q → enter (⟦ body ⟧ (hot t ∷ []ᴬ)) q ≐ enter (⟦ body ⟧ (hot t′ ∷ []ᴬ)) q
  told-alike {t} {t′} a q = flat-alike (mergeᶠ (just 1)) (λ c → ⟦ lane c ⟧ (hot t ∷ []ᴬ)) (λ c → ⟦ lane c ⟧ (hot t′ ∷ []ᴬ)) (Op.of both) (Op.of both) ≐-refl
    λ { true {z} _ → map-alike emit (hot t) (hot t′) (hot-alike a z) ; false _ → ≐-refl }

  released : Batching A → Den (IE (List A))
  released b = Op.of (proj₂ b)

  -- An elaborated batch runs the batcher.
  batcher-runs : ∀ n {Δ} (s : Obs Timeline Δ (IE A)) (ρ : DenEnv Δ) p → enter (approx n (batchˢ s) ρ) p ≐ enter (batcherᴰ (approx n s ρ)) p
  batcher-runs n s ρ p =
    flat-alike (mergeᶠ nothing) released released (approx n (scan bstep ([] , []) (reads s)) ρ) (foldᴰ d)
      (scan-alike bstep ([] , []) (approx n (reads s) ρ) (readsᴰ d)
        (take-alike true going (approx n (flatMap switchᶠ heed (told s)) ρ) (Op.flatMap switchᶠ fH (toldᴰ d))
          (flat-alike switchᶠ (λ r → approx n (heed r) ρ) fH (approx n (told s) ρ) (toldᴰ d)
            (conn-alike p d d (λ h → approx n handed (h ∷ ρ)) (λ h → ⟦ body ⟧ (h ∷ []ᴬ)) ≐-refl λ a → handed-alike {n} {ρ = ρ} a (p ⊕ [ ix 0 ]))
            λ r {z} _ → heed-alike {n} {ρ = ρ} r z)))
      λ _ _ → ≐-refl
    where
      d : Den (IE A)
      d = approx n s ρ

  -- And reads its source's rows alone.
  batcher-alike : ∀ (d d′ : Den (IE A)) p → enter d (p ⊕ [ ix 1 ]) ≐ enter d′ (p ⊕ [ ix 1 ]) → enter (batcherᴰ d) p ≐ enter (batcherᴰ d′) p
  batcher-alike d d′ p a =
    flat-alike (mergeᶠ nothing) released released (foldᴰ d) (foldᴰ d′)
      (scan-alike bstep ([] , []) (readsᴰ d) (readsᴰ d′)
        (take-alike true going (Op.flatMap switchᶠ fH (toldᴰ d)) (Op.flatMap switchᶠ fH (toldᴰ d′))
          (flat-alike switchᶠ fH fH (toldᴰ d) (toldᴰ d′)
            (conn-alike p d d′ (λ h → ⟦ body ⟧ (h ∷ []ᴬ)) (λ h → ⟦ body ⟧ (h ∷ []ᴬ)) a λ a → told-alike a (p ⊕ [ ix 0 ]))
            λ _ _ → ≐-refl)))
      λ _ _ → ≐-refl

  -- WHAT A BATCH MEANS IS WHAT THE BATCHER RUNS, over a run alike.
  opaque
    unfolding batchᴰ

    batch-meant : ∀ {H} (d d′ : Den (IE A)) p → InvD H d → Ok H p
                → (∀ {u} → (p ⊕ [ ix 1 ]) ≺ shutAt u → Ans (λ _ → ⊥) IsBegin u (enter d (p ⊕ [ ix 1 ]))) → Shows (enter d (p ⊕ [ ix 1 ]))
                → enter d (p ⊕ [ ix 1 ]) ≐ enter d′ (p ⊕ [ ix 1 ]) → enter (batcherᴰ d) p ≐ enter (batchᴰ d′) p
    batch-meant d d′ p Id ok begun sh a = ≐-trans (≐-cut (batcherᴰ d) p) λ Q → trunc-to (≐-trans (rows (R.to-batch , R.from-batch))
        (batchT-alike a (batcher-alike d d′ p a)) Q)
      where module R = Rows d p Id ok begun sh

  -- So an elaborated batch runs what a batch means.  The tree comes with an
  -- equation, so a goal is matched as a tree and never as what it means.
  batch-agree : ∀ n {Δ} (s : Obs Timeline Δ (IE A)) {E} → E ≡ batchˢ s → ∀ (ρ : DenEnv Δ) (d′ : Den (IE A)) p → GoodEnv ρ → Ok (Hots ρ) p
              → (∀ {u} → (p ⊕ [ ix 1 ]) ≺ shutAt u → Ans (λ _ → ⊥) IsBegin u (enter (approx n s ρ) (p ⊕ [ ix 1 ])))
              → enter (approx n s ρ) (p ⊕ [ ix 1 ]) ≐ enter d′ (p ⊕ [ ix 1 ]) → enter (approx n E ρ) p ≐ enter (batchᴰ d′) p
  batch-agree n s refl ρ d′ p g ok begun a = ≐-trans (batcher-runs n s ρ p)
    (batch-meant (approx n s ρ) d′ p (inv-approx n s ρ g) ok begun (k-shows λ m → sk-approx m n s ρ g (p ⊕ [ ix 1 ]) (ok-step p ok)) a)
