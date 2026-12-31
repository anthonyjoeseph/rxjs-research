{-# OPTIONS --safe --guardedness #-}

-- ONE LANE'S REPORTS: a program told of from its start to its end.  It
-- first reports, at one place, that it opened; then each value; and last
-- that it closed, before it ends itself.
module composite.proof.flatMap.Announced where

open import Data.Bool using (T; true; false)
open import Data.List using (List; []; _∷_; [_])
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Tree using (of; map)
open import denotation.Position using (Pos; ix; last; _⊕_)
open import denotation.Events using (<ᵖ-part)
open import denotation.EmissionSet using (out; end; at-out; on-out; at-end; map-out; DenEnv; EmissionSet; _≺_; _≼_; enter; After; ⟦_⟧)
open import denotation.Laws using (inv-⟦⟧)
open import denotation.Laws.Modulus using (≺→≼; ≺-trans; ≺-≼-≺; ≺-ext)
open import denotation.Laws.Worlds using (Ok; Hots; GoodEnv; InvAt; ⊕-assoc; world-after)
open import denotation.Laws.Worlds.Leaves using (of-reach)
open import denotation.Laws.Shows using (few-reach)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.proof.common.Behind using (module Then)
open import composite.proof.common.Merged using (few-visible; reached)
open import composite.implementation.Operators using (Report; opened; said; closed; announced; concatᵒ)

module Told {Γ : List Set} {A B : Set} {ρ : DenEnv Γ} (g : GoodEnv ρ) (f : A → Unbatched Γ B) (a : A) {s : Pos} (ok : Ok (Hots ρ) s) where
  private
    rest : Unbatched Γ (Report A B)
    rest = concatᵒ (map (said a) (f a)) (of (closed a ∷ []))

    module One = Then {ρ = ρ} g (of (opened a ∷ [])) rest ok

  Rows : EmissionSet (Report A B)
  Rows = enter (⟦ plain (announced f a) ⟧ ρ) s

  op : Pos
  op = One.p₀ ⊕ [ ix 0 ]

  private
    first-out : One.First op (out (opened a))
    first-out = at-out , of-reach One.p₀ 0 _ {e = out (opened a)}

    first-end : One.First (One.p₀ ⊕ [ last ]) end
    first-end = on-out at-end , of-reach One.p₀ 0 _ {e = end}

    ends-soon : (One.p₀ ⊕ [ last ]) ≺ One.q₁
    ends-soon = subst (_≺ One.q₁) (sym eq) (subst T (sym (<ᵖ-part s {ix 0} {ix 1} (ix 1 ∷ last ∷ []) [] refl)) tt)
      where
        eq : One.p₀ ⊕ [ last ] ≡ s ⊕ (ix 0 ∷ ix 1 ∷ last ∷ [])
        eq = trans (⊕-assoc One.q₀ [ ix 1 ] [ last ]) (⊕-assoc s [ ix 0 ] (ix 1 ∷ last ∷ []))

    -- The rest is subscribed as the first report completes.
    u : Pos
    u = One.q₁ ⊕ [ ix 1 ]

    turn : One.Turn u
    turn = One.now first-end ends-soon refl

    module Two = Then {ρ = ρ} g (map (said a) (f a)) (of (closed a ∷ [])) (One.turn-ok turn)

    op-u : op ≺ u
    op-u = One.turn-past first-out turn

  opens : Rows op (out (opened a))
  opens = One.of-first first-out , few-reach {e = out (opened a)} (One.few-first first-out)

  -- A report lies past where the lane is subscribed.
  in-lane : ∀ {k r} → Rows k (out r) → After (⟦ plain (announced f a) ⟧ ρ) s k (out r)
  in-lane y = y , world-after (InvAt.world I y) (InvAt.real I y)
    where I = inv-⟦⟧ (plain (announced f a)) ρ g s ok

  -- A report, and where it stands.
  data At (k : Pos) : Report A B → Set where
    opens-at  : k ≡ op → At k (opened a)
    says-at   : ∀ {b} → Two.First k (out (said a b)) → At k (said a b)
    closes-at : ∀ {v} → Two.Turn v → k ≡ v ⊕ [ ix 0 ] → At k (closed a)

  told : ∀ {k r} → Rows k (out r) → At k r
  told {k} {r} (x , _) = go (One.value-of x)
    where
      in-rest : Two.First k (out r) ⊎ (Σ Pos λ v → Two.Turn v × enter (Two.F false) v k (out r)) → At k r
      in-rest (inj₁ y@(map-out _ , _))         = says-at y
      in-rest (inj₂ (v , tv , (at-out , _)))   = closes-at tv refl
      in-rest (inj₂ (v , tv , (on-out () , _)))

      go : One.First k (out r) ⊎ (Σ Pos λ u′ → One.Turn u′ × enter (One.F false) u′ k (out r)) → At k r
      go (inj₁ (at-out , _))    = opens-at refl
      go (inj₁ (on-out () , _))
      go (inj₂ (u′ , tn , y))   = in-rest (Two.value-of (proj₁ (subst (λ u′ → enter (One.F false) u′ k (out r)) (One.turn-fun tn turn) y)))

  open-at : ∀ {k a′} → At k (opened a′) → a′ ≡ a × k ≡ op
  open-at (opens-at e) = refl , e

  says-after : ∀ {k a′ b} → At k (said a′ b) → a′ ≡ a × op ≺ k
  says-after {k} (says-at y) = refl , ≺-trans {op} {u} {k} op-u (≺-trans {u} {Two.p₀} {k}
    (≺-trans {u} {Two.q₀} {Two.p₀} (≺-ext u []) (≺-ext Two.q₀ [])) (world-after (InvAt.world I y) (InvAt.real I y)))
    where I = Two.lane-inv Two.x₀ true

  closes-after : ∀ {k a′} → At k (closed a′) → a′ ≡ a × op ≺ k
  closes-after (closes-at {v} tv refl) = refl , ≺-trans {op} {u} {v ⊕ [ ix 0 ]} op-u (≺-trans {u} {v} {v ⊕ [ ix 0 ]} (Two.turn-in tv) (≺-ext v []))

  close-one : ∀ {k k′ a₁ a₂} → At k (closed a₁) → At k′ (closed a₂) → k ≡ k′
  close-one (closes-at tv refl) (closes-at tv′ refl) = cong (_⊕ [ ix 0 ]) (Two.turn-fun tv tv′)

  says-first : ∀ {k k′ a₁ a₂ b} → At k (said a₁ b) → At k′ (closed a₂) → k ≺ k′
  says-first {k} (says-at y) (closes-at {v} tv refl) = ≺-trans {k} {v} {v ⊕ [ ix 0 ]} (Two.turn-past y tv) (≺-ext v [])

  -- Its end lies past its last report.
  ended : ∀ {c} → Rows c end → Σ Pos λ y → Rows y (out (closed a)) × y ≺ c
  ended {c} x = go (One.end-of (proj₁ x))
    where
      go : (Σ Pos λ u′ → Σ Pos λ c₁ → One.Turn u′ × enter (One.F false) u′ c₁ end × c₁ ≼ c) → Σ Pos λ y → Rows y (out (closed a)) × y ≺ c
      go (u′ , c₁ , tn , y , le) = at-rest (subst (λ u′ → enter (One.F false) u′ c₁ end) (One.turn-fun tn turn) y)
        where
          at-rest : enter (One.F false) u c₁ end → Σ Pos λ y → Rows y (out (closed a)) × y ≺ c
          at-rest y = last-of (Two.end-of (proj₁ y))
            where
              last-of : (Σ Pos λ v → Σ Pos λ c₂ → Two.Turn v × enter (Two.F false) v c₂ end × c₂ ≼ c₁) → Σ Pos λ y → Rows y (out (closed a)) × y ≺ c
              last-of (v , _ , tv , (on-out at-end , _) , le′) = z , here-too , before
                where
                  z = v ⊕ [ ix 0 ]
                  z-c₁ : z ≺ c₁
                  z-c₁ = ≺-≼-≺ {z} {v ⊕ [ last ]} {c₁} (subst T (sym (<ᵖ-part v {ix 0} {last} [] [] refl)) tt) le′
                  before : z ≺ c
                  before = ≺-≼-≺ {z} {c₁} {c} z-c₁ le
                  in-rest : enter (One.F false) u z (out (closed a))
                  in-rest = reached (few-visible y tt) (≺→≼ {z} {c₁} z-c₁) (Two.of-second tv (at-out , of-reach v 0 _ {e = out (closed a)}))
                  here-too : Rows z (out (closed a))
                  here-too = reached (few-visible x tt) (≺→≼ {z} {c} before) (One.of-second turn in-rest)
