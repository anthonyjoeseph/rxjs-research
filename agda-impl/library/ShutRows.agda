{-# OPTIONS --safe --guardedness #-}

-- WHAT AN END MAY BE EXCUSED FOR (`Past`), a connect's rows from its
-- source's and its body's, and where a reader's rows stand to its
-- subscription's.
module library.ShutRows where

import Data.List as L
open import Data.List.Relation.Unary.All using (_∷_; lookup) renaming ([] to []ᴬ)
open import denotation.Laws using (inv-approx; good-cons; settle) renaming (from to within)
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.Bool using (T)
open import Data.Empty using (⊥)
open import Data.List using ([]; _∷_; [_]; List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (_,_; Σ)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong; _≢_)
open import Tree using (Obs; connect)
open import denotation.Position using (Pos; ix; shutAt; _⊕_; sub; last; shut; instant; _∙_; Instant; lt; frame; cascade; root; isLt;
  lexi)
open import denotation.Events using (Timeline; <ᵖ-part; <ᵖ-between)
open import denotation.EmissionSet using (Den; DenEnv; hot; Proper; enter; approx; _≺_; module Op; coldAt; _≼_)
open import denotation.Laws.Alike using (_≐_; conn-alike)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≺-irrefl; ≼-≺-≺; ≺→≼)
open import denotation.Laws.Worlds using (Ok; Hots; step; here; plain-ix; ⊑-inside; ⊕-assoc; shut-after)
open import library.SrcAt using (Or)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using ([]; _∷_; lookup)
open import Data.Bool.Properties using (T-≡)
open import Function using (Equivalence)
open import denotation.Simultaneity using (reflⁱ; ℕ-lt)
open import library.Spread using (By; by-ext; by-trans)
open import library.Place using (up-lane; low-lane)
open import Data.Nat.Properties using (<-irrefl; n<1+n)
open import library.Instants using (_≺ⁱ_; ≺-instant)

------------------------------------------------------------------------
-- Excuses

-- Nothing excused is asked past `p`.
Past : (Pos → Set) → Pos → Set
Past C p = ∀ {u} → p ≺ shutAt u → C u → ⊥

past-on : ∀ {C p z} → p ≺ z → Past C p → Past C z
past-on {p = p} {z} pz h {u} zu = h {u} (≺-trans {p} {z} {shutAt u} pz zu)

past-or : ∀ {C p z} → p ≺ z → Past C p → Past (Or C p) z
past-or {p = p} {z} pz h {u} zu (inj₁ c) = h {u} (≺-trans {p} {z} {shutAt u} pz zu) c
past-or {p = p} {z} pz h {u} zu (inj₂ l) = l (≺-trans {p} {z} {shutAt u} pz zu)

-- A connect's, given its source's and its body's.
connect-agree : ∀ n {Δ} {X Y : Set} (s : Obs Timeline Δ X) (b : Obs Timeline (X ∷ Δ) Y) (ρ : DenEnv Δ) (d : Den X) (F : Den X → Den Y) p
              → enter (approx n s ρ) (p ⊕ [ ix 1 ]) ≐ enter d (p ⊕ [ ix 1 ])
              → (Proper (enter (approx n s ρ) (p ⊕ [ ix 1 ])) ≐ Proper (enter d (p ⊕ [ ix 1 ]))
                 → enter (approx n b (hot (Proper (enter (approx n s ρ) (p ⊕ [ ix 1 ]))) ∷ ρ)) (p ⊕ [ ix 0 ]) ≐ enter (F (hot (Proper (enter d (p ⊕ [ ix 1 ]))))) (p ⊕ [ ix 0 ]))
              → enter (approx n (connect s b) ρ) p ≐ enter (Op.connect d F) p
connect-agree n s b ρ d F p = conn-alike p (approx n s ρ) d (λ h → approx n b (h ∷ ρ)) F

------------------------------------------------------------------------
-- A reader of a shared run

hot-in : ∀ {Γ X} (ρ : DenEnv Γ) (i : X ∈ Γ) {t k e} → lookup ρ i ≡ hot t → t k e → Hots ρ k
hot-in (hot t ∷ ρ)    (here refl) refl x = inj₁ (_ , x)
hot-in (coldAt _ ∷ ρ) (here refl) ()   x
hot-in (hot _ ∷ ρ)    (there i)   e    x = inj₂ (hot-in ρ i e x)
hot-in (coldAt _ ∷ ρ) (there i)   e    x = hot-in ρ i e x

-- No hot row falls between a subscription and its second child's.
none-between : ∀ {H p k} → Ok H p → H k → p ≺ k → k ≼ ((p ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) → ⊥
none-between {H} {p} {k} (_ , dj) hk pk le = by (<ᵖ-between p k (ix 1 ∷ ix 1 ∷ ix 0 ∷ []) (Equivalence.to T-≡ pk) (Equivalence.to T-≡ below))
  where
    s = (p ⊕ [ ix 1 ]) ⊕ [ ix 1 ]

    far : ∀ zs → s ⊕ zs ≡ p ⊕ (ix 1 ∷ ix 1 ∷ zs)
    far zs = trans (⊕-assoc (p ⊕ [ ix 1 ]) [ ix 1 ] zs) (⊕-assoc p [ ix 1 ] (ix 1 ∷ zs))

    below : k ≺ (p ⊕ (ix 1 ∷ ix 1 ∷ ix 0 ∷ []))
    below = subst (k ≺_) (far [ ix 0 ]) (≼-≺-≺ {k} {s} {s ⊕ [ ix 0 ]} le (≺-ext s []))

    past : ∀ l zs → k ≡ p ⊕ (l ∷ zs) → (p ⊕ (ix 1 ∷ ix 1 ∷ [])) ≺ (p ⊕ (l ∷ zs)) → ⊥
    past l zs refl h = le (subst (_≺ k) (sym (⊕-assoc p [ ix 1 ] [ ix 1 ])) h)

    by : Σ _ (λ zs → k ≡ p ⊕ zs) → ⊥
    by ([] , refl)          = ≺-irrefl {p} (subst (p ≺_) (⊕-[] p) pk)
      where
        ⊕-[] : ∀ p → p ⊕ [] ≡ p
        ⊕-[] (i ∙ x) rewrite ++-identityʳ x = refl
    by (ix j ∷ zs , e)      = dj hk (step here (plain-ix {j})) (⊑-inside (zs , trans e (sym (⊕-assoc p [ ix j ] zs))))
    by (sub a ∷ zs , e)     = past (sub a) zs e (Equivalence.from T-≡ (<ᵖ-part p {ix 1} {sub a} [ ix 1 ] zs refl))
    by (last ∷ zs , e)      = past last zs e (Equivalence.from T-≡ (<ᵖ-part p {ix 1} {last} [ ix 1 ] zs refl))
    by (shut r a ∷ zs , e)  = past (shut r a) zs e (Equivalence.from T-≡ (<ᵖ-part p {ix 1} {shut r a} [ ix 1 ] zs refl))

-- A timer's burst is before its instant's end.
timer-before : ∀ {u i} → instant u ≡ i → (i ∙ []) ≺ shutAt u
timer-before {u} refl rewrite reflⁱ (instant u) = tt

-- The end of the instant `e` is in, told to a leaf subscribed there.
by-shut : ∀ e zs → By e (shutAt e ⊕ zs)
by-shut (i ∙ p) zs = by-trans {i ∙ p} {shutAt (i ∙ p)} {shutAt (i ∙ p) ⊕ zs} (≺→≼ {i ∙ p} {shutAt (i ∙ p)} (shut-after (i ∙ p)) , refl) (by-ext (shutAt (i ∙ p)) zs)

shut-past : ∀ p → p ≺ (shutAt p ⊕ [ ix 0 ])
shut-past p = ≺-trans {p} {shutAt p} {shutAt p ⊕ [ ix 0 ]} (shut-after p) (≺-ext (shutAt p) {ix 0} [])

-- Where a lane subscribed at `s` has rows, whatever it reads.
shape : Pos → List Pos
shape s = (s ⊕ [ ix 0 ]) ∷ (s ⊕ [ ix 1 ]) ∷ (s ⊕ [ last ]) ∷ ((s ⊕ [ ix 0 ]) ⊕ [ ix 0 ]) ∷ ((s ⊕ [ ix 1 ]) ⊕ [ ix 0 ])
        ∷ (shutAt (up-lane s) ⊕ [ ix 0 ]) ∷ (shutAt (up-lane s) ⊕ [ ix 1 ]) ∷ (shutAt (up-lane s) ⊕ [ last ])
        ∷ (low-lane s ⊕ [ ix 0 ]) ∷ (low-lane s ⊕ [ last ]) ∷ []

------------------------------------------------------------------------
-- A position past every instant met

timeOf : Instant → ℕ
timeOf frame           = 0
timeOf (cascade t _ _) = t

-- Past `c`, in a later instant.
beyond : Pos → Pos
beyond (i ∙ _) = cascade (suc (timeOf i)) root last ∙ []

beyond-past : ∀ c → instant c ≺ⁱ instant (beyond c)
beyond-past c = ≺-instant c (beyond c) (past c) (other c)
  where
    bump : ∀ {c r s} → c ≡ lt → T (isLt (lexi (lexi c r) s))
    bump refl = tt

    past : ∀ c → c ≺ beyond c
    past (frame ∙ _)         = tt
    past (cascade t e l ∙ p) = bump (ℕ-lt (n<1+n t))

    other : ∀ c → instant c ≢ instant (beyond c)
    other (cascade t e l ∙ _) eq = <-irrefl (cong timeOf eq) (n<1+n t)
