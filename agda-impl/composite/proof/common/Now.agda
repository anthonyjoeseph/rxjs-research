{-# OPTIONS --safe --guardedness #-}

-- PROGRAMS OVER AT ONCE.  A program that shows its list and completes in
-- the call that subscribes it is `of` that list, whatever it is built
-- from: every operator over such programs is its list function.
module composite.proof.common.Now where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_]; concatMap)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-map⁺)
open import Data.List.Properties using (++-identityʳ; map-++; map-∘; map-id; ∷-injective)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup; tabulate)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; _+_; _≤_)
open import Data.Nat.Properties using (≤-reflexive; +-identityʳ; <-irrefl)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Tree using (Later; LaterOf; empty; of; map; scan; merge; defer)
open import denotation.Position using (Pos; _∙_; ix; last; _⊕_; root; tick)
open import denotation.Simultaneity using (effect-tick)
open import denotation.EmissionSet using (out; skip; end; pin; enter; ⟦_⟧; module Joining; module Scan; LaneOf; MapT; map-out; map-skip; map-pin; map-end)
open import denotation.Laws.Worlds using (Ok; ok-step)
open import denotation.Laws.Worlds.Leaves using (of-in; of-idx; of-rows)
open import denotation.Read using (Run; []; _∷_)
open import library.Layers using (inv-at; at-func; run-row; run-det; run-past-end; prefix-end; scanRows)
open import library.Prefixes using (prefix-refl)
open import library.Readings using (instantOf)
open import library.Stamps using (Met; values; Ends)
open import library.Programs using (events; Unbatched; Fixed; plain)
open import library.Stepped using (instantly; stepped)
open import composite.proof.buffer.Buffers using (of-values; map-finishes; machine-finishes)
open import library.SameList using (Over)
open import composite.proof.common.Chain using (module Chain)
open import library.Under using (here-or-later)
open import library.SyncRows using (same-rows)
open import composite.proof.flatMap.Flatten using (module Synced)
open import library.Deferred using (unfolds; live-defer; tick-defer)
open import library.LayoutRows using (Rows)
open import composite.proof.common.Layout using (scan-laid; module Laid)
open import library.Living using (live-merged)
open import library.Merged using (module Merged; listed)
open import composite.proof.common.Onto using (chain-over)
open import composite.implementation.Operators using (mergeMap; machine)
import composite.implementation.Operators as Op
open import library.Reading using (at-root; module Elsewhere)
open import library.Runs using (heard; timed; _⊑_; _≈_; Finishes; Live)
open import library.SyncShapes using (SyncAt)
open import library.Shifted using (Moved; delayed; elsewhere; under)
open import library.PrefixRows using (of-run; of-ends)
open import composite.proof.oneSource.Through using (whole-⊑)
open import library.Transfer using (back; EvR; flip; _⁻)
open import composite.proof.flatMap.Turns using (all-met; finished; over-finishes; values-timed)

------------------------------------------------------------------------
-- What is told decides what is finished

heard-values : ∀ {A : Set} (rs ss : Rows A) → heard rs ≡ heard ss → values rs ≡ values ss
heard-values []       []       _  = refl
heard-values ((_ , e) ∷ rs) ((_ , e′) ∷ ss) eq with cong proj₂ (proj₁ (∷-injective eq))
heard-values ((_ , out a) ∷ rs) (_ ∷ ss) eq | refl = cong (a ∷_) (heard-values rs ss (proj₂ (∷-injective eq)))
heard-values ((_ , end) ∷ rs)   (_ ∷ ss) eq | refl = heard-values rs ss (proj₂ (∷-injective eq))
heard-values ((_ , skip) ∷ rs)  (_ ∷ ss) eq | refl = heard-values rs ss (proj₂ (∷-injective eq))
heard-values ((_ , pin _) ∷ rs) (_ ∷ ss) eq | refl = heard-values rs ss (proj₂ (∷-injective eq))

heard-ends : ∀ {A : Set} (rs ss : Rows A) → heard rs ≡ heard ss → Ends rs → Ends ss
heard-ends (_ ∷ rs) (_ ∷ ss) eq (here refl) = here (sym (cong proj₂ (proj₁ (∷-injective eq))))
heard-ends (_ ∷ rs) (_ ∷ ss) eq (there i)   = there (heard-ends rs ss (proj₂ (∷-injective eq)) i)

finishes-⊑ : ∀ {A} (s t : Unbatched [] A) {vs} → s ⊑ t → Finishes s vs → Finishes t vs
finishes-⊑ s t le (rs , m , e , refl) = let (ss , m′ , eq) = le m in ss , m′ , heard-ends rs ss eq e , sym (heard-values rs ss eq)

------------------------------------------------------------------------
-- Over at once

record Now {A : Set} (s : Unbatched [] A) (as : List A) : Set where
  field
    rows  : Σ (List Pos) λ ks → ∀ {k e} → events s k e → k ∈ ks
    still : ∀ {k e} → events s k e → tick k ≡ 0
    fin   : Finishes s as

open Now

now-live : ∀ {A} (s : Unbatched [] A) {as} → Now s as → Live s
now-live s n _ = proj₁ (rows n) , λ x _ → proj₂ (rows n) x

-- Its run is its values, then the end, all at tick 0.
module _ {A} (s : Unbatched [] A) {as} (n : Now s as) where
  still-run : ∀ {c rs} → Run (events s) c rs → timed rs ≡ instantly (values rs)
  still-run []                                      = refl
  still-run (_∷_ {e = out a} (((x , _) , _) , _) run) = cong₂ (λ t us → (t , a) ∷ us) (still n x) (still-run run)
  still-run (_∷_ {e = end} _ run)                   = still-run run
  still-run (_∷_ {e = skip} (_ , () , _) _)
  still-run (_∷_ {e = pin _} (_ , () , _) _)

  now-over : Over s (instantly as) 0
  now-over = go (finished s (fin n))
    where
      go : (Σ _ λ ws → Σ ℕ λ d → Over s ws d × L.map proj₂ ws ≡ as) → Over s (instantly as) 0
      go (ws , d , (xs , c , m , refl , refl) , eq) =
        xs , c , m , trans (still-run m) (cong instantly (trans (values-timed (xs ++ [ (c , end) ])) eq)) , still n (proj₁ (run-row m (∈-++⁺ʳ xs (here refl))))

  at-value : ∀ {q a} → events s q (out a) → a ∈ as
  at-value {q} {a} x = go (fin n)
    where
      go : Finishes s as → a ∈ as
      go (rs , m , e , eq) = subst (a ∈_) eq (∈-map⁺ proj₂ (all-met (inv-at (plain s)) m e x))

  ends-now : Σ Pos λ c → events s c end
  ends-now = let (xs , c , m , _) = now-over in c , proj₁ (run-row m (∈-++⁺ʳ xs (here refl)))

  -- Subscribed anywhere, it is over in that call.
  still-at : ∀ {p} → Ok (λ _ → ⊥) p → ∀ {k e} → enter (⟦ plain s ⟧ []) p k e → tick k ≡ tick p
  still-at {p} ok x = go (back (elsewhere s at-root ok) x)
    where
      go : ∀ {k e} → Σ Pos (λ q → Σ _ λ e′ → Moved root p q k × EvR (flip (under root p)) (_≡_ ⁻) e e′ × events s q e′) → tick k ≡ tick p
      go (_ , _ , m , _ , y) = let (u , a , b) = delayed m in trans b (trans (cong (tick p +_) (trans (sym a) (still n y))) (+-identityʳ (tick p)))

  now-sync : ∀ {p} → Ok (λ _ → ⊥) p → SyncAt s p
  now-sync {p} ok = go (Elsewhere.to-there s at-root ok (proj₂ ends-now) tt)
    where
      below : ∀ p ys → instantOf (p ⊕ ys) ≡ instantOf p
      below (_ ∙ _) _ = refl

      go : (Σ Pos λ c → Moved root p (proj₁ ends-now) c × enter (⟦ plain s ⟧ []) p c end) → SyncAt s p
      go (c , _ , y) with here-or-later s y
      ... | inj₁ (ys , refl) = c , y , below p ys
      ... | inj₂ lt          = ⊥-elim (<-irrefl (sym (still-at ok y)) lt)

-- What completes with two lists completes with one.
now-as : ∀ {A} (s : Unbatched [] A) {as bs} → Now s as → Finishes s bs → Now s bs
now-as s n f = record { rows = rows n ; still = still n ; fin = f }

-- The same rows, the same list.
now-rows : ∀ {A} (s t : Unbatched [] A) {as} → (∀ {q e} → events t q e → events s q e) → Now s as → Finishes t as → Now t as
now-rows s t fro n f = record { rows = proj₁ (rows n) , λ x → proj₂ (rows n) (fro x) ; still = λ x → still n (fro x) ; fin = f }

------------------------------------------------------------------------
-- Two of one list are one program

now-⊑ : ∀ {A} (s t : Unbatched [] A) {as} → Now s as → Now t as → s ⊑ t
now-⊑ s t {as} n n′ = go (fin n) (fin n′)
  where
    told : ∀ (u : Unbatched [] _) {c rs} → Now u as → Run (events u) c rs → Ends rs → heard rs ≡ L.map (λ a → 0 , out a) (values rs) ++ [ (0 , end) ]
    told u nu (_∷_ {e = out a} (((x , _) , _) , _) run) (there i) = cong₂ (λ t us → (t , out a) ∷ us) (still nu x) (told u nu run i)
    told u nu (_∷_ {e = end} (((x , _) , _) , _) run) _ with run-past-end x run
    ... | refl = cong (λ t → (t , end) ∷ []) (still nu x)
    told u nu (_∷_ {e = skip} (_ , () , _) _) _
    told u nu (_∷_ {e = pin _} (_ , () , _) _) _

    go : Finishes s as → Finishes t as → s ⊑ t
    go (rs , m , e , refl) (ss , m′ , e′ , eq) =
      whole-⊑ {s = s} {t} most m′ (trans (told s n m e) (trans (cong (λ vs → L.map (λ a → 0 , out a) vs ++ [ (0 , end) ]) (sym eq)) (sym (told t n′ m′ e′))))
      where
        most : ∀ {xs} → Met (events s) xs → Prefix _≡_ xs rs
        most mx with run-det (λ x _ x′ _ → at-func (plain s) x x′) mx m
        ... | inj₁ p = p
        ... | inj₂ p = subst (λ w → Prefix _≡_ w rs) (prefix-end mx p e) (prefix-refl rs)

now-≈ : ∀ {A} (s t : Unbatched [] A) {as} → Now s as → Now t as → s ≈ t
now-≈ s t n n′ = now-⊑ s t n n′ , now-⊑ t s n′ n

------------------------------------------------------------------------
-- The operators over them

now-of : ∀ {A} (xs : List A) → Now (of xs) xs
now-of xs = record
  { rows  = of-rows root 0 xs , λ x → of-in root 0 xs (proj₁ x)
  ; still = λ x → at (of-idx root 0 xs (proj₁ x))
  ; fin   = _ , of-run xs , of-ends 0 xs , proj₂ (proj₂ (of-values xs (of-run xs))) (of-ends 0 xs) }
  where
    at : ∀ {q} → (Σ ℕ λ j → 0 ≤ j × q ≡ root ⊕ [ ix j ]) ⊎ q ≡ root ⊕ [ last ] → tick q ≡ 0
    at (inj₁ (_ , _ , refl)) = refl
    at (inj₂ refl)           = refl

now-empty : ∀ {A} → Now (empty {A = A}) []
now-empty = now-rows (of []) empty id (now-of []) (fin (now-of []))

now-map : ∀ {A B} (f : A → B) (s : Unbatched [] A) {as} → Now s as → Now (map f s) (L.map f as)
now-map f s n = record { rows = proj₁ (rows n) , λ x → proj₂ (rows n) (proj₂ (src (proj₁ x))) ; still = λ x → still n (proj₂ (src (proj₁ x))) ; fin = map-finishes f s (fin n) }
  where
    src : ∀ {k e} → MapT f (events s) k e → Σ _ (events s k)
    src (map-out x)  = _ , x
    src (map-skip x) = _ , x
    src (map-pin x)  = _ , x
    src (map-end x)  = _ , x

module _ {A B} (f : A → Unbatched [] B) (h : A → List B) (s : Unbatched [] A) {as} (n : Now s as) (ls : All (λ a → Now (f a) (h a)) as) where
  private
    module M = Merged f s at-root

    lane : ∀ {q a} → events s q (out a) → Now (f a) (h a)
    lane x = lookup ls (at-value s n x)

    synced : ∀ {q a} → events s q (out a) → SyncAt (f a) (q ⊕ [ ix 1 ])
    synced {a = a} x = now-sync (f a) (lane x) (M.ok-lane x)

    in-lane : ∀ {q a k e} → events s q (out a) → LaneOf M.F q a k e → tick k ≡ 0
    in-lane {q} x l = trans (still-at (f _) (lane x) (M.ok-lane x) (proj₁ l)) (trans (effect-tick q [ ix 1 ]) (still n x))

    still-row : ∀ {k e} → M.JoinT k e → tick k ≡ 0
    still-row (Joining.val {q = q} x)      = trans (effect-tick q [ ix 0 ]) (still n x)
    still-row (Joining.step x)             = still n x
    still-row (Joining.opin x)             = still n x
    still-row (Joining.oend x _)           = still n x
    still-row (Joining.opass x _)          = still n x
    still-row (Joining.lane x _ l _ _)     = in-lane x l
    still-row (Joining.lend x _ l _ _ _)   = in-lane x l
    still-row (Joining.lpass x _ l _ _ _)  = in-lane x l
    still-row (Joining.left x _ l _ _)     = in-lane x l
    still-row (Joining.hand _ _ _ _ ())
    still-row (Joining.run () _)
    still-row (Joining.rend () _ _)
    still-row (Joining.rpass () _ _)
    still-row (Joining.rhand () _)

    in-turn : Finishes (Op.concatMap f s) (concatMap h as)
    in-turn = go (laid as ls)
      where
        open Chain f s using (Parts; []; _∷_)

        laid : ∀ as → All (λ a → Now (f a) (h a)) as → Σ _ λ bs → Parts 0 (instantly as) bs 0 × L.map proj₂ bs ≡ concatMap h as
        laid []       []       = [] , [] , refl
        laid (a ∷ as) (l ∷ ls) = let (bs , ps , eq) = laid as ls in _ , now-over (f a) l ∷ ps ,
          trans (map-++ proj₂ (L.map _ (instantly (h a))) bs) (cong₂ _++_ (trans (sym (map-∘ (instantly (h a)))) (trans (sym (map-∘ (h a))) (map-id (h a)))) eq)

        go : (Σ _ λ bs → Parts 0 (instantly as) bs 0 × L.map proj₂ bs ≡ concatMap h as) → Finishes (Op.concatMap f s) (concatMap h as)
        go (bs , ps , eq) = subst (Finishes (Op.concatMap f s)) eq
          (over-finishes (Op.concatMap f s) (chain-over f s (now-live s n) (λ x → now-live (f _) (lane x)) (now-over s n) ps))

  now-merge : Now (mergeMap f s) (concatMap h as)
  now-merge = record
    { rows  = go (ends-now s n)
    ; still = λ x → still-row (proj₁ x)
    ; fin   = finishes-⊑ (Op.concatMap f s) (mergeMap f s) (proj₁ (same-rows (Op.concatMap f s) (mergeMap f s) (Synced.all-at-once f s synced) (Synced.one-by-one f s synced))) in-turn }
    where
      go : (Σ Pos λ c → events s c end) → Σ (List Pos) λ ks → ∀ {k e} → events (mergeMap f s) k e → k ∈ ks
      go (_ , y) = let (vs , cov) = listed s at-root y ; (ks , h) = live-merged f s at-root (now-live s n) (λ x → now-live (f _) (lane x)) vs cov 0 in
        ks , λ x → h (proj₁ x) (≤-reflexive (still-row (proj₁ x)))

  now-concat : Now (Op.concatMap f s) (concatMap h as)
  now-concat = now-rows (mergeMap f s) (Op.concatMap f s) (Synced.all-at-once f s synced) now-merge in-turn

-- A fold's rows are its source's.
now-scan : ∀ {A B} (f : B → A → B) z (s : Unbatched [] A) {as} → Now s as → Σ _ λ bs → Now (scan f z s) bs
now-scan f z s n = go (fin n)
  where
    src : ∀ {k e} → Scan.ScanT f z (events s) k e → Σ _ (events s k)
    src (Scan.sval (Scan.acc₀ x _))    = _ , x
    src (Scan.sval (Scan.acc _ x _ _)) = _ , x
    src (Scan.sstep x)                 = _ , x
    src (Scan.spin x)                  = _ , x
    src (Scan.send x)                  = _ , x

    ended : ∀ z rs → Ends rs → Ends (scanRows f z rs)
    ended z ((_ , end) ∷ _)    _         = here refl
    ended z ((_ , out a) ∷ rs) (there i) = there (ended (f z a) rs i)
    ended z ((_ , skip) ∷ rs)  (there i) = ended z rs i
    ended z ((_ , pin _) ∷ rs) (there i) = ended z rs i

    go : Finishes s _ → Σ _ λ bs → Now (scan f z s) bs
    go (rs , m , e , _) = _ , record
      { rows  = proj₁ (rows n) , λ x → proj₂ (rows n) (proj₂ (src (proj₁ x)))
      ; still = λ x → still n (proj₂ (src (proj₁ x)))
      ; fin   = _ , Laid.onto (scan-laid f z s) m , ended z rs e , refl }

now-machine : ∀ {S A B} (f : S → A → S × List B) z (s : Unbatched [] A) {as} → Now s as → Now (machine f z s) (stepped f z as)
now-machine f z s n = go (now-scan _ (z , []) s n)
  where
    go : (Σ _ λ bs → Now (scan (λ st a → f (proj₁ st) a) (z , []) s) bs) → Now (machine f z s) _
    go (bs , n′) = now-as (machine f z s) (now-merge (λ st → of (proj₂ st)) proj₂ (scan (λ st a → f (proj₁ st) a) (z , []) s) n′ (tabulate λ {st} _ → now-of (proj₂ st))) (machine-finishes f z s (fin n))

now-defer : ∀ {A} (l : Later Fixed [] A) {as} → Now (LaterOf.force l) as → Now (defer l) as
now-defer l n = record
  { rows  = let (ks , h) = live-defer l (now-live (LaterOf.force l) n) 0 in ks , λ x → h x (≤-reflexive (at-once x))
  ; still = at-once
  ; fin   = finishes-⊑ (LaterOf.force l) (defer l) (proj₂ (unfolds l)) (fin n) }
  where
    at-once : ∀ {k e} → events (defer l) k e → tick k ≡ 0
    at-once = tick-defer l (_≡ 0) refl (still-at (LaterOf.force l) n (ok-step root at-root))

-- Two at once, and one after the other.
module _ {A} {s t : Unbatched [] A} {as bs} (n : Now s as) (m : Now t bs) where
  private
    shown : Bool → List A
    shown b = if b then as else bs

    both : concatMap shown (true ∷ false ∷ []) ≡ as ++ bs
    both = cong (as ++_) (++-identityʳ bs)

  now-both : Now (merge s t) (as ++ bs)
  now-both = subst (Now (merge s t)) both (now-merge (λ b → if b then s else t) shown (of (true ∷ false ∷ [])) (now-of _) (n ∷ m ∷ []))

  now-then : Now (Op.concatᵒ s t) (as ++ bs)
  now-then = subst (Now (Op.concatᵒ s t)) both (now-concat (λ b → if b then s else t) shown (of (true ∷ false ∷ [])) (now-of _) (n ∷ m ∷ []))
