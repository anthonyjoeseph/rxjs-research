{-# OPTIONS --safe --guardedness #-}

-- A SOURCE'S VALUES AS ITEMS.  What the windows share is an opening, then
-- the source's values between shuttings and openings, one pane at a time;
-- its items alone are the source's values, each at its tick.
module composite.proof.window.Panes where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_]; filterᵇ)
import Data.List as L
open import Data.List.Properties using (++-identityʳ; ∷-injective; map-id)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
import Data.List.Relation.Binary.Prefix.Heterogeneous as Prefix
import Data.List.Relation.Binary.Prefix.Heterogeneous.Properties as Prefix
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Tree using (of; takeWhile; merge; mergeᶠ)
open import denotation.Position using (ix; tick; root; last; _⊕_)
open import denotation.Simultaneity using (effect-tick)
open import denotation.EmissionSet using (out; skip; end; pin; EmissionSet)
open import denotation.Read using (Run; []; _∷_)
open import sobs.proof.common.Layers using (run-past-end; prefix-end; laneRows; eachRows)
open import library.Prefixes using (prefix-ext; prefix-trans; prefix-++; prefix-self)
open import library.Stamps using (Met; values; Ends)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched)
open import composite.proof.common.Beside using (left-read)
open import composite.proof.buffer.Buffers using (timed-++; of-timed; joined; first; both; lane-ends; through; takeRows-ends; Halted; Timed; some; all; told-timed;
  mine; lhs; rhs; ours; theirs; unstopped; apply; applied; filter-map)
open import composite.proof.common.Chain using (over-fun; later)
open import composite.proof.common.Layout using (Rows; from; onto; takeRows; takeWhile-laid; spread-laid)
open import composite.implementation.Operators using (Pane; item; shut; open′; Token; cut; stop; going; panes; inPane; tokens; spread; concatᵒ; window)
open import composite.proof.window.Paned using (Paned; []; item; shut; open′)
open import composite.proof.Runs using (timed)
open import composite.proof.oneSource.Through using (of-run)
open import composite.proof.flatMap.Turns using (values-timed)
open import composite.proof.window.Windowed using (windows-read)

------------------------------------------------------------------------
-- Layouts, each value at its tick

-- Each value's list, all of it at the value's tick.
along : ∀ {A B : Set} → (A → List B) → List (ℕ × A) → List (ℕ × B)
along f []             = []
along f ((t , a) ∷ xs) = L.map (t ,_) (f a) ++ along f xs

along-pre : ∀ {A B : Set} (f : A → List B) {xs ys} → Prefix _≡_ xs ys → Prefix _≡_ (along f xs) (along f ys)
along-pre f []         = []
along-pre f (_∷_ {a = t , a} refl p) = prefix-++ (L.map (t ,_) (f a)) (along-pre f p)

through-pre : ∀ {A : Set} (p : A → Bool) {xs ys} → Prefix _≡_ xs ys → Prefix _≡_ (through p xs) (through p ys)
through-pre p []         = []
through-pre p (_∷_ {a = x} refl q) with p x
... | true  = refl ∷ through-pre p q
... | false = refl ∷ []

timed-pre : ∀ {A : Set} {rs ss : Rows A} → Prefix _≡_ rs ss → Prefix _≡_ (timed rs) (timed ss)
timed-pre {rs = rs} p = let (ws , eq) = prefix-ext p in subst (Prefix _≡_ (timed rs)) (sym (trans (cong timed eq) (timed-++ rs ws))) (prefix-self (timed rs) (timed ws))

lane-timed : ∀ {B : Set} q i (ys : List B) rs → timed (laneRows q i ys ++ rs) ≡ L.map (tick q ,_) ys ++ timed rs
lane-timed q i []       rs = refl
lane-timed q i (y ∷ ys) rs =
  cong₂ _∷_ (cong (_, y) (trans (effect-tick (q ⊕ [ ix 1 ]) _) (effect-tick q _))) (lane-timed q (suc i) ys rs)

module _ {A B : Set} (f : A → List B) where
  eachRows-timed : ∀ {t : EmissionSet A} {c rx} → Run t c rx → timed (eachRows f rx) ≡ along f (timed rx)
  eachRows-timed []                                 = refl
  eachRows-timed (_∷_ {q = q} {e = out a} {rs} _ run) = trans (lane-timed q 0 (f a) (eachRows f rs)) (cong (L.map (tick q ,_) (f a) ++_) (eachRows-timed run))
  eachRows-timed (_∷_ {e = skip} _ run)             = eachRows-timed run
  eachRows-timed (_∷_ {e = pin _} _ run)            = eachRows-timed run
  eachRows-timed (_∷_ {e = end} (((x , _) , _) , _) run) with run-past-end x run
  ... | refl = refl

  eachRows-ends : ∀ rx → Ends (eachRows f rx) → Ends rx
  eachRows-ends ((q , out a) ∷ rx) e = there (eachRows-ends rx (lane-ends q 0 (f a) e))
  eachRows-ends ((_ , end) ∷ rx)   _ = here refl
  eachRows-ends ((_ , skip) ∷ rx)  e = there (eachRows-ends rx e)
  eachRows-ends ((_ , pin _) ∷ rx) e = there (eachRows-ends rx e)

  spread-read : ∀ (s : Unbatched [] A) {rs} → Met (events (spread f s)) rs
    → Σ _ λ rx → Met (events s) rx × Prefix _≡_ (timed rs) (along f (timed rx)) × (Ends rs → Ends rx × timed rs ≡ along f (timed rx))
  spread-read s {rs} m = laid (from (spread-laid f s) m)
    where
      laid : (Σ _ λ rx → Met (events s) rx × Prefix _≡_ rs (eachRows f rx))
           → Σ _ λ rx → Met (events s) rx × Prefix _≡_ (timed rs) (along f (timed rx)) × (Ends rs → Ends rx × timed rs ≡ along f (timed rx))
      laid (rx , mx , p) = rx , mx , subst (Prefix _≡_ (timed rs)) (eachRows-timed mx) (timed-pre p) , ended
        where
          ended : Ends rs → Ends rx × timed rs ≡ along f (timed rx)
          ended e = eachRows-ends rx (subst Ends eq e) , trans (cong timed eq) (eachRows-timed mx)
            where eq = prefix-end (onto (spread-laid f s) mx) p e

module _ {A : Set} (p : A → Bool) where
  private
    p′ : ℕ × A → Bool
    p′ r = p (proj₂ r)

  takeRows-timed : ∀ {t : EmissionSet A} {c rx} → Run t c rx → timed (takeRows true p rx) ≡ through p′ (timed rx)
  takeRows-timed []                        = refl
  takeRows-timed (_∷_ {q = q} {e = out a} _ run) with p a
  ... | true  = cong ((tick q , a) ∷_) (takeRows-timed run)
  ... | false = cong (λ t → [ (t , a) ]) (effect-tick q [ ix 0 ])
  takeRows-timed (_∷_ {e = skip} _ run)    = takeRows-timed run
  takeRows-timed (_∷_ {e = pin _} _ run)   = takeRows-timed run
  takeRows-timed (_∷_ {e = end} (((x , _) , _) , _) run) with run-past-end x run
  ... | refl = refl

  while-read : ∀ (s : Unbatched [] A) {rs} → Met (events (takeWhile true p s)) rs
    → Σ _ λ rx → Met (events s) rx × Prefix _≡_ (timed rs) (through p′ (timed rx)) × (Ends rs → Halted p rx × timed rs ≡ through p′ (timed rx))
  while-read s {rs} m = laid (from (takeWhile-laid true p s) m)
    where
      laid : (Σ _ λ rx → Met (events s) rx × Prefix _≡_ rs (takeRows true p rx))
           → Σ _ λ rx → Met (events s) rx × Prefix _≡_ (timed rs) (through p′ (timed rx)) × (Ends rs → Halted p rx × timed rs ≡ through p′ (timed rx))
      laid (rx , mx , q) = rx , mx , subst (Prefix _≡_ (timed rs)) (takeRows-timed mx) (timed-pre q) , ended
        where
          ended : Ends rs → Halted p rx × timed rs ≡ through p′ (timed rx)
          ended e = takeRows-ends p rx (subst Ends eq e) , trans (cong timed eq) (takeRows-timed mx)
            where eq = prefix-end (onto (takeWhile-laid true p s) mx) q e

------------------------------------------------------------------------
-- Lists of panes

module _ {A : Set} where
  private
    goes : ℕ × Token A → Bool
    goes r = going (proj₂ r)

    own : ℕ × Token A → Bool
    own r = mine (proj₂ r)

  paned-pre : ∀ {b} {xs ys : List (Pane A)} → Prefix _≡_ xs ys → Paned b ys → Paned b xs
  paned-pre []         _         = []
  paned-pre (refl ∷ p) (item q)  = item (paned-pre p q)
  paned-pre (refl ∷ p) (shut q)  = shut (paned-pre p q)
  paned-pre (refl ∷ p) (open′ q) = open′ (paned-pre p q)

  -- Each word shuts the pane it finds open, and all but the last open one.
  paned-through : ∀ ts → Paned true (L.map proj₂ (along panes (through goes ts)))
  paned-through []                 = []
  paned-through ((_ , item _) ∷ ts) = item (paned-through ts)
  paned-through ((_ , cut) ∷ ts)    = shut (open′ (paned-through ts))
  paned-through ((_ , stop) ∷ ts)   = shut []

  -- The items among them are the source's values.
  kept : ∀ ts vs tail → tail ≡ [] ⊎ (Σ ℕ λ d → tail ≡ [ (d , stop) ]) → filterᵇ own ts ≡ L.map (apply item) vs ++ tail → along inPane (along panes (through goes ts)) ≡ vs
  kept []                  []       _ _                 _  = refl
  kept []                  (_ ∷ _)  _ _                 ()
  kept ((t , item a) ∷ ts) []       _ (inj₁ refl)       ()
  kept ((t , item a) ∷ ts) []       _ (inj₂ (_ , refl)) ()
  kept ((t , item a) ∷ ts) (_ ∷ vs) w h                 eq with ∷-injective eq
  ... | refl , eq′ = cong (_ ∷_) (kept ts vs w h eq′)
  kept ((t , cut) ∷ ts)    vs       w h                 eq = kept ts vs w h eq
  kept ((t , stop) ∷ ts)   []       _ _                 _  = refl
  kept ((t , stop) ∷ ts)   (_ ∷ _)  _ _                 ()

------------------------------------------------------------------------
-- What the windows share

module _ {A X : Set} (c : Unbatched [] X) (s : Unbatched [] A) where
  private
    -- The words, before the stream of them is cut.
    words : Unbatched [] (Token A)
    words = merge (lhs c s) (rhs c s)

    shared : Unbatched [] (Pane A)
    shared = concatᵒ (of [ open′ ]) (spread panes (tokens c s))

    goes : ℕ × Token A → Bool
    goes r = going (proj₂ r)

    start : ℕ × Pane A
    start = 0 , open′

    -- An opening, then the tokens' panes.
    shared-read : ∀ {rs} → Met (events shared) rs
      → Σ _ λ rx → Met (events (tokens c s)) rx × Prefix _≡_ (timed rs) (start ∷ along panes (timed rx)) × (Ends rs → Ends rx × timed rs ≡ start ∷ along panes (timed rx))
    shared-read {rs} m = made (joined (of [ open′ ]) (spread panes (tokens c s)) m)
      where
        Goal = Σ _ λ rx → Met (events (tokens c s)) rx × Prefix _≡_ (timed rs) (start ∷ along panes (timed rx)) × (Ends rs → Ends rx × timed rs ≡ start ∷ along panes (timed rx))

        made : _ → Goal
        made (first {r₁} n m₁ eq) = let (ws , whole , _) = of-timed [ open′ ] m₁ in
          [] , [] , subst (λ w → Prefix _≡_ w [ start ]) (sym eq) (subst (Prefix _≡_ (timed r₁)) (sym whole) (prefix-self (timed r₁) ws)) , λ e → ⊥-elim (n e)
        made (both {r₂ = r₂} p m₂ eq ends) = at (over-fun (of [ open′ ]) p ((root ⊕ [ ix 0 ] , out open′) ∷ [] , root ⊕ [ last ] , of-run _ , refl , refl)) (spread-read panes (tokens c s) m₂) eq
          where
            at : ∀ {vs d} → vs ≡ [ start ] × d ≡ 0 → _ → timed rs ≡ vs ++ later d (timed r₂) → Goal
            at (refl , refl) (rx , mx , q , e) eq = rx , mx , subst (λ w → Prefix _≡_ w _) (sym eq′) (refl ∷ q) , λ e₁ → let (ex , same) = e (ends e₁) in ex , trans eq′ (cong (start ∷_) same)
              where
                eq′ : timed rs ≡ start ∷ timed r₂
                eq′ = trans eq (cong (start ∷_) (map-id (timed r₂)))

    shared-paned : ∀ {rs} → Met (events shared) rs → Paned false (values rs)
    shared-paned {rs} m = go (shared-read m)
      where
        go : _ → Paned false (values rs)
        go (rx , mx , p , _) = by (while-read going words mx)
          where
            by : _ → Paned false (values rs)
            by (ry , _ , q , _) = subst (Paned false) (sym (values-timed rs))
              (paned-pre (Prefix.map⁺ proj₂ proj₂ (Prefix.map (cong proj₂) (prefix-trans p (refl ∷ along-pre panes q)))) (open′ (paned-through (timed ry))))

    Out : Rows A → Set
    Out rs = Σ _ λ rs′ → Met (events s) rs′ × Prefix _≡_ (timed rs) (timed rs′) × (Ends rs → Ends rs′ × timed rs ≡ timed rs′)

    -- Its items are the source's values.
    items-read : ∀ {rs} → Met (events (spread inPane shared)) rs → Out rs
    items-read {rs} m = panes-of (spread-read inPane shared m)
      where
        panes-of : _ → Out rs
        panes-of (rT , mT , p₁ , e₁) = tokens-of (shared-read mT)
          where
            tokens-of : _ → Out rs
            tokens-of (rx , mx , p₂ , e₂) = merged-of (while-read going words mx)
              where
                merged-of : _ → Out rs
                merged-of (ry , my , p₃ , e₃) = told-of (left-read mine (lhs c s) (rhs c s) (ours c s) (theirs c s) my)
                  where
                    laid : List (ℕ × A)
                    laid = along inPane (along panes (through goes (timed ry)))

                    begun : Prefix _≡_ (timed rs) laid
                    begun = prefix-trans p₁ (along-pre inPane (prefix-trans p₂ (refl ∷ along-pre panes p₃)))

                    full : Ends rs → Halted going ry × timed rs ≡ laid
                    full e = let (eT , q₁) = e₁ e ; (ex , q₂) = e₂ eT ; (ey , q₃) = e₃ ex in
                      ey , trans q₁ (trans (cong (along inPane) q₂) (cong (λ w → along inPane (along panes w)) q₃))

                    told-of : _ → Out rs
                    told-of (r₅ , m₅ , eq , e₅) = by (told-timed item stop s m₅)
                      where
                        by : Timed item stop s (timed r₅) (Ends r₅) → Out rs
                        by (some {rz} mz n told) = rz , mz , subst (Prefix _≡_ (timed rs)) same begun , λ e → ⊥-elim (still (proj₁ (full e)))
                          where
                            left : filterᵇ (λ r → mine (proj₂ r)) (timed ry) ≡ L.map (apply item) (timed rz)
                            left = trans (sym eq) told

                            same = kept (timed ry) (timed rz) [] (inj₁ refl) (trans left (sym (++-identityʳ _)))

                            vals : filterᵇ mine (values ry) ≡ L.map item (values rz)
                            vals = trans (cong (filterᵇ mine) (values-timed ry)) (trans (sym (filter-map (timed ry)))
                              (trans (cong (L.map proj₂) left) (trans (applied item (timed rz)) (cong (L.map item) (sym (values-timed rz))))))

                            still : Halted going ry → ⊥
                            still (inj₁ e) = n (e₅ e)
                            still (inj₂ i) = unstopped (values ry) (values rz) vals i
                        by (all {rz} {d} mz ez told) = rz , mz , subst (Prefix _≡_ (timed rs)) same begun , λ e → ez , trans (proj₂ (full e)) same
                          where
                            same = kept (timed ry) (timed rz) _ (inj₂ (d , refl)) (trans (sym eq) told)

  window-merges : ∀ {rs} → Met (events (window (mergeᶠ nothing) id c s)) rs
    → Σ _ λ rs′ → Met (events s) rs′ × Prefix _≡_ (timed rs) (timed rs′)
                × (Ends rs → Ends rs′ × timed rs ≡ timed rs′)
  window-merges {rs} m = go (windows-read shared shared-paned m)
    where
      go : _ → Out rs
      go (r₁ , m₁ , eq , e) = by (items-read m₁)
        where
          by : Out r₁ → Out rs
          by (rs′ , m′ , p , e′) = rs′ , m′ , subst (λ w → Prefix _≡_ w (timed rs′)) (sym eq) p , λ x → let (x′ , same) = e′ (e x) in x′ , trans eq same
