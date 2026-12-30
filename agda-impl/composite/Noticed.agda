{-# OPTIONS --safe --guardedness #-}

-- `notices(s)`, SUBSCRIBED ANYWHERE: a value it tells is one of `s`'s,
-- where `s` shows it.
module composite.Noticed where

open import Data.Bool using (false)
open import Data.Empty using (⊥)
open import Data.List using ([]; [_])
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (just; nothing)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import Data.Nat using (_≤_)
open import Data.Nat.Properties using (≤-antisym)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; subst)

open import Tree using (of; map)
open import denotation.Position using (Pos; ix; tick; _⊕_)
open import denotation.EmissionSet using (out; end; MapT; map-out; map-skip; map-pin; map-end; at-out; on-out; at-end; Few; _≺_; EmissionSet; enter; ⟦_⟧)
open import denotation.Laws using (inv-⟦⟧)
open import denotation.Laws.Modulus using (entered-few; ≺→≼; ≺-≼-≺; ≺-ext)
open import denotation.Laws.Shows using (few-reach)
open import denotation.Laws.Worlds using (Ok; InvAt; _⊑_; ⊑-≼; ⊑-trans; ⊑-snoc⁺; world-after)
open import denotation.Simultaneity using (effect-tick)
open import simultaneous.SObs using (SObs; plain)
open import composite.Behind using (module Then)
open import composite.Operators using (notices)
open import composite.Pair using (tick-≼)
open import composite.Reading using (at-root; module Elsewhere)

few-map : ∀ {X Y : Set} {f : X → Y} {t : EmissionSet X} {q} → Few t q → Few (MapT f t) q
few-map (ks , h) = ks , λ { (map-out x) → h x ; (map-skip x) → h x ; (map-pin x) → h x ; (map-end x) → h x }

module Notices {A : Set} (s : SObs [] A) {p : Pos} (ok : Ok (λ _ → ⊥) p) where
  open Then {ρ = []} (λ ()) (map just s) (of [ nothing ]) ok public
  open Elsewhere s at-root (ok-lane x₀) public using (from-there; to-there)

  -- The source where the notices read it.
  Source : EmissionSet A
  Source = enter (⟦ plain s ⟧ []) p₀

  source-inv : InvAt (λ _ → ⊥) p₀ Source
  source-inv = inv-⟦⟧ (plain s) [] (λ ()) p₀ (ok-lane x₀)

  a-value : ∀ {q a} → JoinT q (out (just a)) → Source q (out a)
  a-value x = go (value-of x)
    where
      go : ∀ {q a} → First q (out (just a)) ⊎ (Σ Pos λ u → Turn u × enter (F false) u q (out (just a))) → Source q (out a)
      go (inj₁ (map-out y , _))     = y
      go (inj₂ (_ , _ , on-out () , _))

  -- And each value of the source is told.
  is-told : ∀ {q a} → Source q (out a) → enter (⟦ plain (notices s) ⟧ []) p q (out (just a))
  is-told {q} {a} y = of-first z , few-reach {e = out (just a)} (few-first deep z)
    where
      z : First q (out (just a))
      z = map-out y , few-reach {e = out (just a)} (few-map (entered-few (⟦ plain s ⟧ []) p₀ tt y))

      deep : ∀ {u k e} → enter (F false) u k e → u ⊑ k
      deep (at-out , _)        = ⊑-snoc⁺ _
      deep (on-out at-end , _) = ⊑-snoc⁺ _

  -- Its completion is told where the source has completed, past its values.
  a-completion : ∀ {q} → JoinT q (out nothing) → Σ Pos λ c → Source c end × c ≺ q × tick q ≡ tick c
  a-completion x = go (value-of x)
    where
      go : ∀ {q} → First q (out nothing) ⊎ (Σ Pos λ u → Turn u × enter (F false) u q (out nothing)) → Σ Pos λ c → Source c end × c ≺ q × tick q ≡ tick c
      go (inj₁ (() , _))
      go (inj₂ (u , tn , at-out , _)) = turn tn
        where
          turn : Turn u → Σ Pos λ c → Source c end × c ≺ (u ⊕ [ ix 0 ]) × tick (u ⊕ [ ix 0 ]) ≡ tick c
          turn (now {c} (map-end y , _) lt refl) = c , y , ≺-≼-≺ {c} {q₁} {k₁} lt (⊑-≼ {q₁} {k₁} (⊑-trans {q₁} (⊑-snoc⁺ q₁) (⊑-snoc⁺ (q₁ ⊕ [ ix 1 ])))) , trans at-p (≤-antisym (subst (_≤ tick c) (trans (effect-tick q₀ [ ix 1 ]) (effect-tick p [ ix 0 ])) (tick-≼ {p₀} {c} (≺→≼ {p₀} {c} (world-after (InvAt.world source-inv y) (InvAt.real source-inv y))))) (subst (tick c ≤_) (effect-tick p [ ix 1 ]) (tick-≼ {c} {q₁} (≺→≼ {c} {q₁} lt))))
            where
              k₁ = (q₁ ⊕ [ ix 1 ]) ⊕ [ ix 0 ]
              at-p : tick k₁ ≡ tick p
              at-p = trans (effect-tick (q₁ ⊕ [ ix 1 ]) [ ix 0 ]) (trans (effect-tick q₁ [ ix 1 ]) (effect-tick p [ ix 1 ]))
          turn (then {c} (map-end y , _) lt refl) = c , y , ≺-≼-≺ {c} {c ⊕ [ ix 1 ]} {(c ⊕ [ ix 1 ]) ⊕ [ ix 0 ]} (≺-ext c []) (⊑-≼ {c ⊕ [ ix 1 ]} {(c ⊕ [ ix 1 ]) ⊕ [ ix 0 ]} (⊑-snoc⁺ (c ⊕ [ ix 1 ]))) , trans (effect-tick (c ⊕ [ ix 1 ]) [ ix 0 ]) (effect-tick c [ ix 1 ])
      go (inj₂ (_ , _ , on-out () , _))
