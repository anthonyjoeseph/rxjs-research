{-# OPTIONS --guardedness #-}

-- WHERE THE FLATMAP'S SCAN HANGS, read off its tree: at every hot in
-- scope, which its watch reads (`watch-bd→`, `watch-bd←`), and at the
-- three hots its branches read (`fed-bd→`, `fed-lane`), each while the
-- take over them runs (`comb-bd→`, `comb-bd←`).  And where a concat
-- does: at one of its children's hangs, wherever that child is
-- subscribed (`concat-bd`).
module simultaneous.WatchBd where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.Fin using () renaming (zero to fz; suc to fs)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; nothing; just)
open import Data.Nat using (ℕ; suc; _+_; _*_; s≤s; z≤n)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; mergeᶠ; flatMap; of)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; out; _≼_; module TakeWhile; module Values; module Bounded)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼)
import quickcheck.Tabled as Tb
open import simultaneous.Horizon using (Tag; free; held; hold; module TakeBd)
open import simultaneous.HorizonJoin using (module JoinBd)
open import simultaneous.HorizonTree using (BdEnv; EnvB; Cut; bd)
open import simultaneous.ListTR using (of2; Of2; o₀; o₁)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.OfRows using (of-rows; oi)
open import simultaneous.SObs using (lone; Branch; outerB; laneB; closeB; module Elaborate)
open import simultaneous.TableRows using (part-≺)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; Input; watch; trackers; drops; fed; own; going; combined; concatˢ)

------------------------------------------------------------------------
-- A join's hangs, its outer's or a value's lane's

j-view : ∀ {A : Set} {o : EmissionSet A} {Runs Cut′ Bdo BdL b g} → JoinBd.JBd o Runs Cut′ Bdo BdL b g
       → Bdo b g ⊎ Σ Pos λ q → Σ A λ a → o q (out a) × Runs q × BdL q a b g
j-view (JoinBd.outerB x)      = inj₁ x
j-view (JoinBd.laneB x r y _) = inj₂ (_ , _ , x , r , y)
j-view (JoinBd.laneH x r y _) = inj₂ (_ , _ , x , r , y)

j-mk : ∀ {A : Set} {o : EmissionSet A} {Runs : Pos → Set} {Cut′ : Pos → Pos → Set} {Bdo BdL q a b g} → o q (out a) → Runs q → BdL q a b g → (∀ z → ¬ Cut′ q z)
     → JoinBd.JBd o Runs Cut′ Bdo BdL b g
j-mk {g = free}   x r y nc = JoinBd.laneB x r y (nc _)
j-mk {g = held _} x r y nc = JoinBd.laneH x r y (nc _)

-- The hangs of the hots an author's scope names, through a renaming.
Named : ∀ {Δ} → BdEnv Δ → ∀ Γ → (∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → BdEnv Γ
Named β Γ ρι i = β (ρι (∈-map⁺ AIE i))

-- The hangs of the hots the scan's own branches read.
Hot3 : ∀ {A B Θ} → BdEnv (IE B ∷ IE B ∷ IE A ∷ Θ) → ℕ → Pos → Tag → Set
Hot3 β N b g = β (there (there (here refl))) N b g ⊎ β (here refl) N b g ⊎ β (there (here refl)) N b g

module _ {Δ} n {ρ : ℕ → All Tb.Listed Δ} (uρ : ∀ N → UncutEnv (ρ N)) (β : BdEnv Δ) where
  private
    -- The first and second of two items.
    fst-of : ∀ {N} q → Cut n (of (true ∷ false ∷ [])) ρ q N (q ⊕ [ ix 0 ]) (out true)
    fst-of {N} q = Equivalence.from (of2 (3 + N) n true false q) o₀

    snd-of : ∀ {N} q → Cut n (of (true ∷ false ∷ [])) ρ q N (q ⊕ [ ix 1 ]) (out false)
    snd-of {N} q = Equivalence.from (of2 (3 + N) n true false q) o₁

  -- A CONCAT HANGS WHERE A CHILD OF ITS DOES.
  concat-bd : ∀ {X} (s t : Obs Timeline Δ X) {q N b g} → bd n (concatˢ s t) ρ uρ β q N b g
            → (Σ Pos λ q′ → bd n s ρ uρ β q′ N b g) ⊎ (Σ Pos λ q′ → bd n t ρ uρ β q′ N b g)
  concat-bd s t x with j-view x
  ... | inj₁ ()
  ... | inj₂ (_ , true  , _ , _ , _ , q′ , _ , y) = inj₁ (q′ , y)
  ... | inj₂ (_ , false , _ , _ , _ , q′ , _ , y) = inj₂ (q′ , y)

  -- At its first child's, subscribed at once.
  concat-bd← : ∀ {X} (s t : Obs Timeline Δ X) {q N b g} → bd n s ρ uρ β (q ⊕ [ ix 0 ] ⊕ [ ix 1 ]) N b g → bd n (concatˢ s t) ρ uρ β q N b g
  concat-bd← s t {q} {N} y = j-mk (fst-of q) (0 , true , first′) (0 , q ⊕ [ ix 0 ] ⊕ [ ix 1 ] , (first′ , Bounded.room (s≤s z≤n)) , y) (λ _ ())
    where
      least : ∀ {k c} → Of2 q true false k (out c) → (q ⊕ [ ix 0 ]) ≼ k
      least o₀ = ≼-refl {q ⊕ [ ix 0 ]}
      least o₁ = ≺→≼ {q ⊕ [ ix 0 ]} {q ⊕ [ ix 1 ]} (part-≺ q {ix 0} {ix 1} [] [] refl)

      first′ : Values.Nth (Cut n (of (true ∷ false ∷ [])) ρ q N) 0 (q ⊕ [ ix 0 ]) true
      first′ = Values.first (fst-of q) (λ {k} x → least {k} (Equivalence.to (of2 (3 + N) n true false q) x))

  ----------------------------------------------------------------------
  -- The watch

  private
    trackers→ : ∀ Γ j (ρι : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) q {N b g} → bd n (trackers Γ j ρι) ρ uρ β q N b g → EnvB (Named β Γ ρι) N b g
    trackers→ []      j ρι q ()
    trackers→ (_ ∷ Γ) j ρι q x with j-view x
    ... | inj₁ ()
    ... | inj₂ (_ , true  , _ , _ , y) = inj₁ y
    ... | inj₂ (q′ , false , _ , _ , y) = inj₂ (trackers→ Γ (suc j) (λ i → ρι (there i)) (q′ ⊕ [ ix 1 ]) y)

    trackers← : ∀ Γ j (ρι : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) q {N b g} → EnvB (Named β Γ ρι) N b g → bd n (trackers Γ j ρι) ρ uρ β q N b g
    trackers← []      j ρι q ()
    trackers← (_ ∷ Γ) j ρι q (inj₁ y) = j-mk (fst-of q) tt y (λ _ ())
    trackers← (_ ∷ Γ) j ρι q (inj₂ y) = j-mk (snd-of q) tt (trackers← Γ (suc j) (λ i → ρι (there i)) (q ⊕ [ ix 1 ] ⊕ [ ix 1 ]) y) (λ _ ())

    drops→ : ∀ Γ j (ρι : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) q {N b g} → bd n (drops Γ j ρι) ρ uρ β q N b g → EnvB (Named β Γ ρι) N b g
    drops→ []      j ρι q ()
    drops→ (_ ∷ Γ) j ρι q x with j-view x
    ... | inj₁ ()
    ... | inj₂ (q′ , false , _ , _ , y) = inj₂ (drops→ Γ (suc j) (λ i → ρι (there i)) (q′ ⊕ [ ix 1 ]) y)
    ... | inj₂ (q′ , true  , _ , _ , y) with concat-bd _ _ {q′ ⊕ [ ix 1 ]} y
    ...   | inj₂ (_ , ())
    ...   | inj₁ (_ , z) with j-view z
    ...     | inj₁ w = inj₁ w
    ...     | inj₂ (_ , _ , _ , _ , ())

  -- THE WATCH HANGS WHERE A HOT IT NAMES DOES, and nowhere else.
  watch-bd→ : ∀ Γ (ρι : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) {q N b g} → bd n (watch Γ ρι) ρ uρ β q N b g → EnvB (Named β Γ ρι) N b g
  watch-bd→ Γ ρι x with j-view x
  ... | inj₁ ()
  ... | inj₂ (q′ , true  , _ , _ , y) = trackers→ Γ 0 ρι (q′ ⊕ [ ix 1 ]) y
  ... | inj₂ (q′ , false , _ , _ , y) = drops→ Γ 0 ρι (q′ ⊕ [ ix 1 ]) y

  watch-bd← : ∀ Γ (ρι : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) {q N b g} → EnvB (Named β Γ ρι) N b g → bd n (watch Γ ρι) ρ uρ β q N b g
  watch-bd← Γ ρι {q} y = j-mk (fst-of q) tt (trackers← Γ 0 ρι (q ⊕ [ ix 0 ] ⊕ [ ix 1 ]) y) (λ _ ())

------------------------------------------------------------------------
-- The scan's source

module _ {A B Θ} (tk : Obs Timeline (IE B ∷ IE B ∷ IE A ∷ Θ) (ℕ × Routes)) where
  -- The watch and the flatMap's own branches, merged.
  Fed : Obs Timeline (IE B ∷ IE B ∷ IE A ∷ Θ) (Maybe (Input B))
  Fed = flatMap (mergeᶠ nothing) (fed tk) (of (true ∷ false ∷ []))

  -- The take over them has stopped by a position.
  Stop : ℕ → (ℕ → All Tb.Listed (IE B ∷ IE B ∷ IE A ∷ Θ)) → Pos → ℕ → Pos → Set
  Stop n ρ q N = TakeWhile.Failed false going (Cut n Fed ρ q N)

module _ {A B Θ} n (op : FlatOp) (tk : Obs Timeline (IE B ∷ IE B ∷ IE A ∷ Θ) (ℕ × Routes))
  {ρ : ℕ → All Tb.Listed (IE B ∷ IE B ∷ IE A ∷ Θ)} (uρ : ∀ N → UncutEnv (ρ N)) (β : BdEnv (IE B ∷ IE B ∷ IE A ∷ Θ)) where

  -- IT HANGS WHERE THE WATCH OR A BRANCH'S HOT DOES.
  fed-bd→ : ∀ {q N b g} → bd n (Fed tk) ρ uρ β q N b g → (Σ Pos λ q′ → bd n tk ρ uρ β q′ N b g) ⊎ Hot3 β N b g
  fed-bd→ x with j-view x
  ... | inj₁ ()
  ... | inj₂ (q′ , true  , _ , _ , y) = inj₁ (q′ ⊕ [ ix 1 ] , y)
  ... | inj₂ (q′ , false , _ , _ , y) with concat-bd n uρ β _ _ {q′ ⊕ [ ix 1 ]} y
  ...   | inj₂ (_ , ())
  ...   | inj₁ (_ , z) with j-view z
  ...     | inj₁ ()
  ...     | inj₂ (_ , outerB , _ , _ , w) = inj₂ (inj₁ w)
  ...     | inj₂ (_ , laneB  , _ , _ , w) = inj₂ (inj₂ (inj₁ w))
  ...     | inj₂ (_ , closeB , _ , _ , w) = inj₂ (inj₂ (inj₂ w))

  -- At every hang of the watch's, and of the lane branch's hot.
  fed-watch : ∀ {q N b g} → bd n tk ρ uρ β (q ⊕ [ ix 0 ] ⊕ [ ix 1 ]) N b g → bd n (Fed tk) ρ uρ β q N b g
  fed-watch {q} {N} y = j-mk (Equivalence.from (of2 (3 + N) n true false q) o₀) tt y (λ _ ())

  fed-lane : ∀ {q N b g} → β (here refl) N b g → bd n (Fed tk) ρ uρ β q N b g
  fed-lane {q} {N} y = j-mk (Equivalence.from (of2 (3 + N) n true false q) o₁) tt
    (concat-bd← n uρ β _ _ {q ⊕ [ ix 1 ] ⊕ [ ix 1 ]}
      (j-mk (Equivalence.from (of-rows (3 + N) n (outerB ∷ laneB ∷ closeB ∷ []) (q ⊕ [ ix 1 ] ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ])) (oi (fs fz))) tt y (λ _ ())))
    (λ _ ())

  ----------------------------------------------------------------------
  -- The scan: a hang is kept while no stop precedes where it holds

  comb-bd→ : ∀ {q N b g} → bd n (combined op tk) ρ uρ β q N b g → bd n (Fed tk) ρ uρ β q N b g × ¬ Stop tk n ρ q N (hold g b)
  comb-bd→ {g = g} x with j-view x
  ... | inj₂ (_ , _ , _ , _ , ())
  ... | inj₁ (y , kp) = y , keep g kp
    where
      keep : ∀ {q N b} g → TakeBd.Keep false going (Cut n (Fed tk) ρ q) (bd n (Fed tk) ρ uρ β q) N b g → ¬ Stop tk n ρ q N (hold g b)
      keep free     k = k
      keep (held _) k = k

  comb-bd← : ∀ {q N b} g → bd n (Fed tk) ρ uρ β q N b g → ¬ Stop tk n ρ q N (hold g b) → bd n (combined op tk) ρ uρ β q N b g
  comb-bd← free     y ns = JoinBd.outerB (y , ns)
  comb-bd← (held _) y ns = JoinBd.outerB (y , ns)
