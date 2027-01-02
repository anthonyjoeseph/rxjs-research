{-# OPTIONS --safe --guardedness #-}

-- ONE PROGRAM AFTER ANOTHER (`joined`), and the use most made of it: a
-- source's values and then one word at its completion (`told-timed`), which
-- is how an operator hears that its source is over.
--
-- THE WORDS OF A SOURCE AND A NOTIFIER: the source's values and its last
-- word beside the notifier's cuts, each side known by its words.
module composite.proof.common.Told where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; _∷ʳ_; [_]; filterᵇ)
import Data.List as L
open import Data.List.Properties using (++-identityʳ; map-∘; map-id; map-++; ∷-injective)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using ([]; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
import Data.List.Relation.Unary.All.Properties as All
open import Data.List.Relation.Unary.Any using (Any; there)
open import Data.Nat using (ℕ; _⊔_)
open import Data.Nat.Properties using (⊔-identityʳ)
open import Data.Product using (Σ; _×_; _,_; proj₂)
import Data.Sum as Sum
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)

open import Tree using (of; map)
open import denotation.Position using (ix; last; _⊕_; root)
open import denotation.EmissionSet using (out; end; map-out)
open import denotation.Read using ([]; _∷_)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import library.Stamps using (Met; values; Ends)
open import library.Programs using (steady; events; Unbatched)
open import library.SameList using (ends-snoc; later; Over)
open import composite.proof.common.Chain using (module Chain)
open import library.LayoutRows using (Rows)
open import library.Living using (live-of)
open import composite.proof.common.Onto using (chain-over)
open import composite.implementation.Operators using (concatᵒ; Token; item; cut; stop; going)
open import library.Finishing using (values-timed; finished; over-finishes)
open import library.Runs using (Finishes; Live; timed)
open import library.PrefixRows using (of-run)
open import library.Stepped using (instantly)
open import library.Finishing using (of-timed; apply; applied; map-read; shown-in)

------------------------------------------------------------------------
-- One program after another

module _ {A : Set} (s t : Unbatched steady [] A) where

  -- What a run of `concatᵒ s t` is made of.
  data Joined (rs : Rows A) : Set where
    first : ∀ {r₁} → ¬ Ends rs → Met (events s) r₁ → timed rs ≡ timed r₁ → Joined rs
    both  : ∀ {vs d r₂} → Over s vs d → Met (events t) r₂ → timed rs ≡ vs ++ later d (timed r₂) → (Ends rs → Ends r₂) → Joined rs

  private
    f : Bool → Unbatched steady [] A
    f b = if b then s else t

    open Chain f (of (true ∷ false ∷ []))

    now : ∀ {X : Set} (xs : List (ℕ × X)) → later 0 xs ≡ xs
    now = map-id

    two : ∀ {vs bs u} → vs ≡ (0 , true) ∷ (0 , false) ∷ [] → Parts 0 vs bs u
        → Σ _ λ r₂ → Σ _ λ vs₁ → Σ ℕ λ d → Over s vs₁ d × Met (events t) r₂ × Ends r₂ × bs ≡ vs₁ ++ later d (timed r₂)
    two refl (_∷_ {vs = vs₁} {d = d} p ((r₂ , c₂ , m₂ , refl , _) ∷ [])) = _ , vs₁ , d , p , m₂ , ends-snoc r₂ ,
      cong₂ _++_ (now vs₁) (trans (++-identityʳ _) (cong (λ z → later z (timed (r₂ ++ [ (c₂ , end) ]))) (⊔-identityʳ d)))

    part : ∀ {rs r bs u t₀} as a {ws} → ¬ Ends rs → (0 , true) ∷ (0 , false) ∷ [] ≡ (as ∷ʳ (t₀ , a)) ++ ws → Parts 0 as bs u → Met (events (f a)) r
         → timed rs ≡ bs ++ later (u ⊔ t₀) (timed r) → Joined rs
    part []               _ n refl []                                 m eq = first n m (trans eq (now _))
    part (_ ∷ [])         _ n refl (_∷_ {vs = vs₁} {d = d} p [])      m eq =
      both p m (trans eq (cong₂ _++_ (trans (++-identityʳ _) (now vs₁)) (cong (λ z → later z _) (⊔-identityʳ d)))) (λ e → ⊥-elim (n e))
    part (_ ∷ _ ∷ [])     _ n ()   _                                  _ _
    part (_ ∷ _ ∷ _ ∷ _)  _ n ()   _                                  _ _

  joined : ∀ {rs} → Met (events (concatᵒ s t)) rs → Joined rs
  joined {rs} m = made (chain m)
    where
      made : Reads rs → Joined rs
      made (none refl)                                     = first (λ ()) [] refl
      made (within {as = as} {t₀} {a} n mx vals ps mr eq)  = let (ws , all , _) = of-timed _ mx in part as a n (trans all (cong (_++ ws) vals)) ps mr eq
      made (whole refl (rx , c , mx , refl , _) ps e _)    =
        let (_ , _ , all) = of-timed _ mx ; (_ , _ , _ , p , m₂ , e₂ , eq) = two (all (ends-snoc rx)) ps in both p m₂ (trans e eq) (λ _ → e₂)

concat-finishes : ∀ {A} (s t : Unbatched steady [] A) {vs ws} → Live s → Live t → Finishes s vs → Finishes t ws → Finishes (concatᵒ s t) (vs ++ ws)
concat-finishes s t lvs lvt fs ft = go (finished s fs) (finished t ft)
  where
    f : Bool → Unbatched steady [] _
    f b = if b then s else t

    two : Unbatched steady [] Bool
    two = of (true ∷ false ∷ [])

    open Chain f two using ([]; _∷_)

    live : ∀ b → Live (f b)
    live true  = lvs
    live false = lvt

    go : ∀ {vs ws} → (Σ _ λ xs → Σ ℕ λ d → Over s xs d × L.map proj₂ xs ≡ vs) → (Σ _ λ ys → Σ ℕ λ e → Over t ys e × L.map proj₂ ys ≡ ws) → Finishes (concatᵒ s t) (vs ++ ws)
    go (xs , d , p , refl) (ys , e , q , refl) = subst (Finishes (concatᵒ s t)) same (over-finishes (concatᵒ s t) (chain-over f two (live-of _) (λ {_} {b} _ → live b) ((root ⊕ [ ix 0 ] , out true) ∷ (root ⊕ [ ix 1 ] , out false) ∷ [] , root ⊕ [ last ] , of-run _ , refl , refl) (p ∷ (q ∷ []))))
      where
        same : L.map proj₂ (later 0 xs ++ later (d ⊔ 0) ys ++ []) ≡ L.map proj₂ xs ++ L.map proj₂ ys
        same = trans (map-++ proj₂ (later 0 xs) _) (cong₂ _++_ (sym (map-∘ xs)) (trans (cong (L.map proj₂) (++-identityʳ _)) (sym (map-∘ ys))))

------------------------------------------------------------------------
-- The values, then the completion

module _ {A B : Set} (f : A → B) (w : B) (s : Unbatched steady [] A) where
  -- What was told: some of the values, or all of them and the word.
  data Told (vs : List B) (done : Set) : Set where
    some : ∀ {rx} → Met (events s) rx → ¬ done → vs ≡ L.map f (values rx) → Told vs done
    all  : ∀ {rx} → Met (events s) rx → Ends rx → vs ≡ L.map f (values rx) ++ [ w ] → Told vs done

  -- The same with each at its tick, the word at some.
  data Timed (ts : List (ℕ × B)) (done : Set) : Set where
    some : ∀ {rx} → Met (events s) rx → ¬ done → ts ≡ L.map (apply f) (timed rx) → Timed ts done
    all  : ∀ {rx d} → Met (events s) rx → Ends rx → ts ≡ L.map (apply f) (timed rx) ++ [ (d , w) ] → Timed ts done

  told-timed : ∀ {rs} → Met (events (concatᵒ (map f s) (of [ w ]))) rs → Timed (timed rs) (Ends rs)
  told-timed {rs} m = made (joined (map f s) (of [ w ]) m)
    where
      -- The one word is told, or nothing past the source's values is.
      word : ∀ {vs d rx} → Met (events s) rx → Ends rx → vs ≡ L.map (apply f) (timed rx) → ∀ ws {us} → instantly [ w ] ≡ ws ++ us → (Ends rs → ws ≡ instantly [ w ])
           → timed rs ≡ vs ++ later d ws → Timed (timed rs) (Ends rs)
      word mx ex refl []       _    n eq = some mx (λ e → empty (n e)) (trans eq (++-identityʳ _))
        where
          empty : [] ≡ instantly [ w ] → ⊥
          empty ()
      word mx ex refl (_ ∷ []) refl _ eq = all mx ex eq

      made : Joined (map f s) (of [ w ]) rs → Timed (timed rs) (Ends rs)
      made (first n m₁ eq) = let (rx , mx , vals , _) = map-read f s m₁ in some mx n (trans eq vals)
      made (both (r₁ , c , m₁ , refl , _) m₂ eq ends) =
        let (rx , mx , vals , ex) = map-read f s m₁ ; (_ , whole , full) = of-timed [ w ] m₂ in
        word mx (ex (ends-snoc r₁)) vals _ whole (λ e → full (ends e)) eq

  told-read : ∀ {rs} → Met (events (concatᵒ (map f s) (of [ w ]))) rs → Told (values rs) (Ends rs)
  told-read {rs} m = bare (told-timed m)
    where
      vals : ∀ rx → L.map proj₂ (L.map (apply f) (timed rx)) ≡ L.map f (values rx)
      vals rx = trans (applied f (timed rx)) (cong (L.map f) (sym (values-timed rx)))

      bare : Timed (timed rs) (Ends rs) → Told (values rs) (Ends rs)
      bare (some {rx} mx n eq) = some mx n (trans (values-timed rs) (trans (cong (L.map proj₂) eq) (vals rx)))
      bare (all {rx} mx e eq)  = all mx e (trans (values-timed rs) (trans (cong (L.map proj₂) eq) (trans (map-++ proj₂ (L.map (apply f) (timed rx)) _) (cong (_++ [ w ]) (vals rx)))))

------------------------------------------------------------------------
-- The source's words beside a notifier's

module _ {A : Set} where
  -- The source's own words.
  mine : Token A → Bool
  mine cut = false
  mine _   = true

  unstopped : ∀ ts (vs : List A) → filterᵇ mine ts ≡ L.map item vs → ¬ Any (λ t → going t ≡ false) ts
  unstopped (item a ∷ ts) (_ ∷ vs) eq (there i) = unstopped ts vs (proj₂ (∷-injective eq)) i
  unstopped (cut ∷ ts)    vs       eq (there i) = unstopped ts vs eq i
  unstopped (stop ∷ ts)   []       ()
  unstopped (stop ∷ ts)   (_ ∷ _)  ()

  module _ {X : Set} (c : Unbatched steady [] X) (s : Unbatched steady [] A) where
    -- The source's words, and the notifier's.
    lhs rhs : Unbatched steady [] (Token A)
    lhs = concatᵒ (map item s) (of [ stop ])
    rhs = map (λ _ → cut) c

    ours : ∀ {q a} → events lhs q (out a) → mine a ≡ true
    ours x = let (rs , m , i) = shown-in lhs x in lookup (by (told-read item stop s m)) i
      where
        items : ∀ vs → All (λ t → mine t ≡ true) (L.map item vs)
        items []       = []
        items (_ ∷ vs) = refl ∷ items vs

        by : ∀ {ts D} → Told item stop s ts D → All (λ t → mine t ≡ true) ts
        by (some {rx} _ _ refl) = items (values rx)
        by (all {rx} _ _ refl)  = All.++⁺ (items (values rx)) (refl ∷ [])

    theirs : ∀ {q a} → events rhs q (out a) → mine a ≡ false
    theirs (map-out _ , _) = refl
