{-# OPTIONS --safe --guardedness #-}

-- BUFFERS HOLD EVERY VALUE ONCE.  A `bufferCount` is a machine over its
-- source's values and one word more at the completion, and what a machine
-- shows is a list function of what it was fed; so each law is a fact
-- about lists.
module composite.proof.buffer.Buffers where

open import Data.Bool using (true; false; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; _∷ʳ_; [_]; concat; length; filterᵇ)
import Data.List as L
open import Data.List.Properties using (++-assoc; ++-identityʳ; length-++; ∷-injective)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as All
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; suc; _≤_; _<_; _≡ᵇ_; z≤n; s≤s; s≤s⁻¹)
open import Data.Nat.Properties using (≡ᵇ⇒≡; ≡⇒≡ᵇ; ≤∧≢⇒<; ≤-reflexive; +-comm; ≤-trans; n≤1+n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
import Data.Sum as Sum
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Tree using (of; map; merge)
open import denotation.EmissionSet using (end)
open import denotation.Read using ([]; _∷_)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import library.Prefixes using (prefix-trans; prefix-self)
open import library.Stamps using (Met; values; Ends)
open import library.Programs using (steady; events; Unbatched)
open import library.Beside using (left-read)
open import library.Living using (live-of)
open import composite.implementation.Operators using (notices; bufferCount; filled; buffer; tokens; Token; item; cut; stop; going; held)
open import library.Finishing using (values-timed)
open import library.Runs using (Finishes; Live; timed)
open import composite.proof.Shapes using (Sized)
open import library.PrefixRows using (of-run)
open import library.Stepped using (stepped; through; stepped-pre)
open import library.Finishing using (concat-pre; live-map; map-finishes; through-read; filter-map)
open import composite.proof.common.Machine using (machine-read; machine-finishes)
open import composite.proof.common.Told using (concat-finishes; Told; some; all; told-read; mine; unstopped; lhs; rhs; ours; theirs)

------------------------------------------------------------------------
-- What the buffers hold

module _ {A : Set} (n : ℕ) where
  private
    fill = filled {A = A} n

  held-most : ∀ b (vs : List A) → Σ _ λ rest → b ++ vs ≡ concat (stepped fill b (L.map just vs)) ++ rest
  held-most b []       = b , ++-identityʳ b
  held-most b (a ∷ vs) with length (b ∷ʳ a) ≡ᵇ suc n
  ... | false = let (rest , eq) = held-most (b ∷ʳ a) vs in rest , trans (sym (++-assoc b [ a ] vs)) eq
  ... | true  = let (rest , eq) = held-most [] vs in
    rest , trans (sym (++-assoc b [ a ] vs)) (trans (cong ((b ∷ʳ a) ++_) eq) (sym (++-assoc (b ∷ʳ a) (concat (stepped fill [] (L.map just vs))) rest)))

  held-all : ∀ b (vs : List A) → concat (stepped fill b (L.map just vs ++ [ nothing ])) ≡ b ++ vs
  held-all []      []       = refl
  held-all (_ ∷ _) []       = refl
  held-all b       (a ∷ vs) with length (b ∷ʳ a) ≡ᵇ suc n
  ... | false = trans (held-all (b ∷ʳ a) vs) (++-assoc b [ a ] vs)
  ... | true  = trans (cong ((b ∷ʳ a) ++_) (held-all [] vs)) (++-assoc b [ a ] vs)

  sized-∷ : ∀ {b : List A} {bs} → length b ≡ suc n → Sized (suc n) bs → Sized (suc n) (b ∷ bs)
  sized-∷ {bs = []}    eq _ = subst (0 <_) (sym eq) (s≤s z≤n) , ≤-reflexive eq
  sized-∷ {bs = _ ∷ _} eq h = eq , h

  sized-pre : ∀ {xs ys : List (List A)} → Prefix _≡_ xs ys → Sized (suc n) ys → Sized (suc n) xs
  sized-pre []                               _        = tt
  sized-pre (refl ∷ [])                      h        = one h
    where
      one : ∀ {b : List A} {bs} → Sized (suc n) (b ∷ bs) → Sized (suc n) (b ∷ [])
      one {bs = []}    h        = h
      one {b} {_ ∷ _} (eq , _) = sized-∷ {b} {[]} eq tt
  sized-pre (refl ∷ (refl ∷ p))              (eq , h) = eq , sized-pre (refl ∷ p) h

  sized : ∀ b (vs : List A) {end} → end ≡ [] ⊎ end ≡ [ nothing ] → length b ≤ n → Sized (suc n) (stepped fill b (L.map just vs ++ end))
  sized b       []       (inj₁ refl) le = tt
  sized []      []       (inj₂ refl) le = tt
  sized (_ ∷ _) []       (inj₂ refl) le = s≤s z≤n , ≤-trans le (n≤1+n n)
  sized b       (a ∷ vs) h le with length (b ∷ʳ a) ≡ᵇ suc n in eq
  ... | true  = sized-∷ (≡ᵇ⇒≡ _ _ (subst T (sym eq) tt)) (sized [] vs h z≤n)
  ... | false = sized (b ∷ʳ a) vs h (s≤s⁻¹ (≤∧≢⇒< short λ e → subst T eq (≡⇒≡ᵇ _ _ e)))
    where
      short : length (b ∷ʳ a) ≤ suc n
      short = ≤-trans (≤-reflexive (trans (length-++ b) (+-comm (length b) 1))) (s≤s le)

bufferCount-joins : ∀ {A} n (s : Unbatched steady [] A) {rs} → Met (events (bufferCount n s)) rs
  → Σ _ λ rs′ → Met (events s) rs′ × Prefix _≡_ (concat (values rs)) (values rs′)
              × (Ends rs → Ends rs′ × concat (values rs) ≡ values rs′)
bufferCount-joins {A} n s {rs} m = fed (machine-read (filled n) [] (notices s) m)
  where
    Out = Σ _ λ rs′ → Met (events s) rs′ × Prefix _≡_ (concat (values rs)) (values rs′) × (Ends rs → Ends rs′ × concat (values rs) ≡ values rs′)

    fed : (Σ _ λ rx → Met (events (notices s)) rx × Prefix _≡_ (values rs) (stepped (filled n) [] (values rx)) × (Ends rs → Ends rx × values rs ≡ stepped (filled n) [] (values rx))) → Out
    fed (rx , mx , p , ended) = by (told-read just nothing s mx)
      where
        by : Told just nothing s (values rx) (Ends rx) → Out
        by (some {ry} my n′ eq) =
          ry , my , prefix-trans (concat-pre (subst (λ w → Prefix _≡_ (values rs) (stepped (filled n) [] w)) eq p)) (subst (Prefix _≡_ _) (sym (proj₂ most)) (prefix-self _ _)) , λ e → ⊥-elim (n′ (proj₁ (ended e)))
          where
            most = held-most n [] (values ry)
        by (all {ry} my ey eq) =
          ry , my , subst (Prefix _≡_ _) every (concat-pre p) , λ e → ey , trans (cong concat (proj₂ (ended e))) every
          where
            every : concat (stepped (filled n) [] (values rx)) ≡ values ry
            every = trans (cong (λ w → concat (stepped (filled n) [] w)) eq) (held-all n [] (values ry))

bufferCount-finishes : ∀ {A} n (s : Unbatched steady [] A) {vs} → Live s → Finishes s vs → Σ _ λ bs → Finishes (bufferCount n s) bs × concat bs ≡ vs
bufferCount-finishes n s {vs} lv fin = _ , machine-finishes (filled n) [] (notices s) (concat-finishes (map just s) (of [ nothing ]) (live-map just s lv) (live-of _) (map-finishes just s fin) (_ , of-run _ , there (here refl) , refl)) , held-all n [] vs

bufferCount-sizes : ∀ {A} n (s : Unbatched steady [] A) {rs} → Met (events (bufferCount n s)) rs → Sized (suc n) (values rs)
bufferCount-sizes n s {rs} m = fed (machine-read (filled n) [] (notices s) m)
  where
    fed : (Σ _ λ rx → Met (events (notices s)) rx × Prefix _≡_ (values rs) (stepped (filled n) [] (values rx)) × _) → Sized (suc n) (values rs)
    fed (rx , mx , p , _) = by (told-read just nothing s mx)
      where
        by : Told just nothing s (values rx) (Ends rx) → Sized (suc n) (values rs)
        by (some {ry} _ _ eq) = sized-pre n p (subst (λ w → Sized (suc n) (stepped (filled n) [] w)) (trans (++-identityʳ _) (sym eq)) (sized n [] (values ry) (inj₁ refl) z≤n))
        by (all {ry} _ _ eq)  = sized-pre n p (subst (λ w → Sized (suc n) (stepped (filled n) [] w)) (sym eq) (sized n [] (values ry) (inj₂ refl) z≤n))

------------------------------------------------------------------------
-- What is held between the words

module _ {A : Set} where
  private
    hold : List A → List (Token A) → List (List A)
    hold = stepped held

  -- Whatever the source told so far, some of it is held yet.
  hold-most : ∀ b ts (vs : List A) → filterᵇ mine ts ≡ L.map item vs → Σ _ λ rest → b ++ vs ≡ concat (hold b (through going ts)) ++ rest
  hold-most b []            []       _  = b , ++-identityʳ b
  hold-most b (item a ∷ ts) (_ ∷ vs) eq with ∷-injective eq
  ... | refl , eq′ = let (rest , e) = hold-most (b ∷ʳ a) ts vs eq′ in rest , trans (sym (++-assoc b [ a ] vs)) e
  hold-most b (cut ∷ ts)    vs       eq =
    let (rest , e) = hold-most [] ts vs eq in rest , trans (cong (b ++_) e) (sym (++-assoc b (concat (hold [] (through going ts))) rest))
  hold-most b (stop ∷ ts)   []       ()
  hold-most b (stop ∷ ts)   (_ ∷ _)  ()

  -- All of it leaves once the source is told to have completed.
  hold-all : ∀ b ts (vs : List A) → filterᵇ mine ts ≡ L.map item vs ++ [ stop ] → concat (hold b (through going ts)) ≡ b ++ vs
  hold-all b (item a ∷ ts) []       ()
  hold-all b (item a ∷ ts) (_ ∷ vs) eq with ∷-injective eq
  ... | refl , eq′ = trans (hold-all (b ∷ʳ a) ts vs eq′) (++-assoc b [ a ] vs)
  hold-all b (cut ∷ ts)    vs       eq = cong (b ++_) (hold-all [] ts vs eq)
  hold-all b (stop ∷ ts)   []       _  = refl
  hold-all b (stop ∷ ts)   (_ ∷ _)  ()

  module _ {X : Set} (c : Unbatched steady [] X) (s : Unbatched steady [] A) where
    private
      Out : List (List A) → Set → Set
      Out bs done = Σ _ λ rs′ → Met (events s) rs′ × Prefix _≡_ (concat bs) (values rs′) × (done → Ends rs′ × concat bs ≡ values rs′)

    -- What a buffer made of a run of the tokens.
    held-read : ∀ {rs ry r₁} → Prefix _≡_ (values rs) (hold [] (through going (values ry)))
      → (Ends rs → (Ends ry ⊎ Any (λ t → going t ≡ false) (values ry)) × values rs ≡ hold [] (through going (values ry)))
      → values r₁ ≡ filterᵇ mine (values ry) → (Ends ry → Ends r₁) → Told item stop s (values r₁) (Ends r₁) → Out (values rs) (Ends rs)
    held-read {ry = ry} p ended eq e₁ (some {rz} mz n told) =
      rz , mz , prefix-trans (concat-pre p) (subst (Prefix _≡_ _) (sym (proj₂ most)) (prefix-self _ _)) , λ e → ⊥-elim (still (proj₁ (ended e)))
      where
        told′ = trans (sym eq) told
        most  = hold-most [] (values ry) (values rz) told′

        still : Ends ry ⊎ Any (λ t → going t ≡ false) (values ry) → ⊥
        still (inj₁ e) = n (e₁ e)
        still (inj₂ i) = unstopped (values ry) (values rz) told′ i
    held-read {ry = ry} p ended eq e₁ (all {rz} mz ez told) =
      rz , mz , subst (Prefix _≡_ _) every (concat-pre p) , λ e → ez , trans (cong concat (proj₂ (ended e))) every
      where
        every = hold-all [] (values ry) (values rz) (trans (sym eq) told)

    buffer-joins : ∀ {rs} → Met (events (buffer c s)) rs → Out (values rs) (Ends rs)
    buffer-joins {rs} m = tokened (machine-read held [] (tokens c s) m)
      where
        tokened : (Σ _ λ rx → Met (events (tokens c s)) rx × Prefix _≡_ (values rs) (hold [] (values rx)) × (Ends rs → Ends rx × values rs ≡ hold [] (values rx))) → Out (values rs) (Ends rs)
        tokened (rx , mx , p , e) = cut-off (through-read going (merge (lhs c s) (rhs c s)) mx)
          where
            cut-off : (Σ _ λ ry → Met (events (merge (lhs c s) (rhs c s))) ry × Prefix _≡_ (values rx) (through going (values ry))
                        × (Ends rx → (Ends ry ⊎ Any (λ t → going t ≡ false) (values ry)) × values rx ≡ through going (values ry))) → Out (values rs) (Ends rs)
            cut-off (ry , my , q , e′) = sided (left-read mine (lhs c s) (rhs c s) (ours c s) (theirs c s) my)
              where
                sided : (Σ _ λ r₁ → Met (events (lhs c s)) r₁ × timed r₁ ≡ filterᵇ (λ r → mine (proj₂ r)) (timed ry) × (Ends ry → Ends r₁)) → Out (values rs) (Ends rs)
                sided (r₁ , m₁ , eq , e₁) = held-read {rs} {ry} {r₁} (prefix-trans p (stepped-pre held [] q))
                  (λ e″ → let (ex , eqx) = e e″ ; (ey , eqy) = e′ ex in ey , trans eqx (cong (hold []) eqy))
                  (trans (values-timed r₁) (trans (cong (L.map proj₂) eq) (trans (filter-map (timed ry)) (cong (filterᵇ mine) (sym (values-timed ry)))))) e₁ (told-read item stop s m₁)
