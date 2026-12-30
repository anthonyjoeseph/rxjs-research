{-# OPTIONS --guardedness #-}

-- THE COMPOSITE LAWS, SAMPLED: each law of `composite.Laws` as a check on
-- a drawn program, whose whole run is listed and held to it.  A draw
-- whose listing a budget cuts, or that a law says nothing of, is not
-- judged.  It says where a statement is false; it is no evidence that one
-- is true.
module quickcheck.Laws where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; [_]; length; replicate; foldr; concat) renaming (map to mapL)
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _∸_; _≡ᵇ_; _<ᵇ_; _≤ᵇ_; _%_; _≟_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.String using (String)
open import Function using (id)
open import Relation.Nullary using (does)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; empty; of; map; scan; takeWhile; flatMap; merge)
open import denotation.Events using (Timeline)
open import denotation.Position using (Pos; tick; root; _≟ᵖ_; _≟ⁱ_)
open import denotation.EmissionSet using (Ev; out; end; skip; pin)
open import simultaneous.SObs using (SObs; Fixed; fixedˢ; plain)
open import simultaneous.Readings using (instantOf)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.Relations using (batchedObs)
open import composite.Operators using (mergeMap; concatMap; switchMap; exhaustMap; filter; take; distinctUntilChanged; pairwise; concatᵒ; repeat; bufferCount; buffer; window; halves; diamond; delay; debounceTime; throttleTime; expand; expandOne; announced; Report; opened; closed; said)
open import composite.Runs using (wait)
open import composite.Shapes using (Pipeline; done; mapᵖ; filterᵖ; scanᵖ; takeWhileᵖ; piped; listed; Rose; rose; kids; preorder; levelorder; started)
open import quickcheck.Code using (Leaf; toObs; scriptML; script)
open import quickcheck.Quickcheck using (small)
open import quickcheck.Tabled using (listT; Listed; rows; short; sort; proper)
open Leaf

------------------------------------------------------------------------
-- Runs

Run : Set → Set
Run A = List (Pos × Ev A)

private
  shown : ∀ {A : Set} → Run A → Run A
  shown []                = []
  shown ((q , skip) ∷ rs)  = shown rs
  shown ((q , pin _) ∷ rs) = shown rs
  shown (r ∷ rs)           = r ∷ shown rs

  whole : ∀ {A} → Maybe (Listed A) → Maybe (List (Pos × Ev A))
  whole nothing  = nothing
  whole (just l) = if short l then nothing else just (sort (proper (rows l)))

  -- Every row, in order, skips and pins too.
  work : ∀ {A} → Obs Timeline [] A → Maybe (Run A)
  work o = whole (listT 60 o [] root)

  onᵀ : ∀ {A} → Obs Timeline [] A → Maybe (Run A)
  onᵀ o with work o
  ... | nothing = nothing
  ... | just rs = just (shown rs)

  on : ∀ {A} → SObs [] A → Maybe (Run A)
  on s = onᵀ (plain s)

  both : ∀ {A B : Set} → Maybe A → Maybe B → (A → B → Bool) → Maybe Bool
  both (just a) (just b) f = just (f a b)
  both _        _        _ = nothing

  one : ∀ {A : Set} → Maybe A → (A → Bool) → Maybe Bool
  one (just a) f = just (f a)
  one nothing  f = nothing

  when : Bool → Maybe Bool → Maybe Bool
  when b r = if b then r else nothing

  timed : ∀ {A : Set} → Run A → List (ℕ × A)
  timed []                 = []
  timed ((q , out a) ∷ rs) = (tick q , a) ∷ timed rs
  timed (_ ∷ rs)           = timed rs

  vals : ∀ {A : Set} → Run A → List A
  vals rs = mapL proj₂ (timed rs)

  placed : ∀ {A : Set} → Run A → List (Pos × A)
  placed []                 = []
  placed ((q , out a) ∷ rs) = (q , a) ∷ placed rs
  placed (_ ∷ rs)           = placed rs

  ended : ∀ {A : Set} → Run A → Maybe ℕ
  ended []                = nothing
  ended ((q , end) ∷ _)   = just (tick q)
  ended (_ ∷ rs)          = ended rs

------------------------------------------------------------------------
-- Comparing

private
  Eq : Set → Set
  Eq A = A → A → Bool

  listᵉ : ∀ {A : Set} → Eq A → Eq (List A)
  listᵉ e []       []       = true
  listᵉ e (x ∷ xs) (y ∷ ys) = e x y ∧ listᵉ e xs ys
  listᵉ e _        _        = false

  pairᵉ : ∀ {A B : Set} → Eq A → Eq B → Eq (A × B)
  pairᵉ e f (a , b) (c , d) = e a c ∧ f b d

  maybeᵉ : ∀ {A : Set} → Eq A → Eq (Maybe A)
  maybeᵉ e (just a) (just b) = e a b
  maybeᵉ e nothing  nothing  = true
  maybeᵉ e _        _        = false

  isJust : ∀ {A : Set} → Maybe A → Bool
  isJust (just _) = true
  isJust nothing  = false

  sameRun : ∀ {A : Set} → Eq A → Eq (Run A)
  sameRun e x y = listᵉ (pairᵉ _≡ᵇ_ e) (timed x) (timed y) ∧ maybeᵉ _≡ᵇ_ (ended x) (ended y)

  sub : ∀ {A : Set} → Eq A → List A → List A → Bool
  sub e []       _        = true
  sub e (x ∷ xs) []       = false
  sub e (x ∷ xs) (y ∷ ys) = if e x y then sub e xs ys else sub e (x ∷ xs) ys

  prefixᵉ : ∀ {A : Set} → Eq A → List A → List A → Bool
  prefixᵉ e []       _        = true
  prefixᵉ e (x ∷ xs) []       = false
  prefixᵉ e (x ∷ xs) (y ∷ ys) = e x y ∧ prefixᵉ e xs ys

  linked : ∀ {A : Set} → (A → A → Bool) → List A → Bool
  linked r []           = true
  linked r (x ∷ [])     = true
  linked r (x ∷ y ∷ ys) = r x y ∧ linked r (y ∷ ys)

  all : ∀ {A : Set} → (A → Bool) → List A → Bool
  all p []       = true
  all p (x ∷ xs) = p x ∧ all p xs

  any : ∀ {A : Set} → (A → Bool) → List A → Bool
  any p []       = false
  any p (x ∷ xs) = p x ∨ any p xs

  remove : ℕ → List ℕ → Maybe (List ℕ)
  remove x []       = nothing
  remove x (y ∷ ys) = if x ≡ᵇ y then just ys else cons (remove x ys)
    where
      cons : Maybe (List ℕ) → Maybe (List ℕ)
      cons (just zs) = just (y ∷ zs)
      cons nothing   = nothing

  permuted : List ℕ → List ℕ → Bool
  permuted []       []      = true
  permuted []       (_ ∷ _) = false
  permuted (x ∷ xs) ys      = go (remove x ys)
    where
      go : Maybe (List ℕ) → Bool
      go (just zs) = permuted xs zs
      go nothing   = false

------------------------------------------------------------------------
-- Drawing

private
  leafˢ : Leaf Fixed
  leafˢ .scripted (script fs c l) = fixedˢ (scriptML 0 fs fs c l)
  leafˢ .named                    = fixedˢ (scriptML 0 [] [] true false)

  prog : ℕ → ℕ → SObs [] ℕ
  prog d seed = toObs leafˢ 1 (small d (seed * 7919 + 13)) [] [] []

  src src′ : ℕ → SObs [] ℕ
  src seed  = prog 2 seed
  src′ seed = prog 2 (seed + 50000)

  lane : ℕ → ℕ → SObs [] ℕ
  lane seed a = map (_+ a) (prog 1 (seed * 3 + a % 3 + 90000))

  lane′ : ℕ → ℕ → SObs [] ℕ
  lane′ seed a = map (_+ 2 * a) (prog 1 (seed * 3 + a % 3 + 70000))

  odd big : ℕ → Bool
  odd a = a % 2 ≡ᵇ 1
  big a = 2 <ᵇ a

  opOf : ℕ → FlatOp
  opOf seed = pick (seed % 5)
    where
      pick : ℕ → FlatOp
      pick 0 = mergeᶠ nothing
      pick 1 = mergeᶠ (just 1)
      pick 2 = mergeᶠ (just 2)
      pick 3 = switchᶠ
      pick _ = exhaustᶠ

  -- A tree of results, each node labelled with its path.
  tree : ℕ → ℕ → ℕ → Rose ℕ
  forest : ℕ → ℕ → ℕ → ℕ → List (Rose ℕ)
  tree zero    seed l = rose l []
  tree (suc d) seed l = rose l (forest d seed l ((seed * 31 + l * 17) % 4))
  forest d seed l zero    = []
  forest d seed l (suc k) = tree d seed (l * 4 + suc k) ∷ forest d seed l k

  label : ∀ {A} → Rose A → A
  label (rose a _) = a

  -- A node's kids, each in its own time.
  slowly : Rose ℕ → SObs [] (Rose ℕ)
  slowly t = mergeMap (λ u → if label u % 3 ≡ᵇ 0 then of [ u ] else delay (wait (label u % 3)) (of [ u ])) (of (kids t))

  pipeline : ℕ → Pipeline ℕ ℕ
  pipeline seed = go (seed % 4) (seed % 5)
    where
      go : ℕ → ℕ → Pipeline ℕ ℕ
      go zero    k = done
      go (suc n) 0 = mapᵖ (_+ 1) (go n 1)
      go (suc n) 1 = filterᵖ odd (go n 2)
      go (suc n) 2 = scanᵖ _+_ 0 (go n 3)
      go (suc n) _ = takeWhileᵖ (_<ᵇ 6) (go n 0)

------------------------------------------------------------------------
-- The laws

private
  infix 4 _≃_
  _≃_ : SObs [] ℕ → SObs [] ℕ → Maybe Bool
  s ≃ t = both (on s) (on t) (sameRun _≡ᵇ_)

  joins : SObs [] (List ℕ) → SObs [] ℕ → Maybe Bool
  joins b s = both (on b) (on s) λ x y →
    if isJust (ended x) then isJust (ended y) ∧ listᵉ _≡ᵇ_ (concat (vals x)) (vals y) else prefixᵉ _≡ᵇ_ (concat (vals x)) (vals y)

  sized : ℕ → List (List ℕ) → Bool
  sized n []           = true
  sized n (b ∷ [])     = (0 <ᵇ length b) ∧ (length b ≤ᵇ n)
  sized n (b ∷ c ∷ bs) = (length b ≡ᵇ n) ∧ sized n (c ∷ bs)

  settledᵇ : (ℕ → ℕ) → List (ℕ × ℕ) → Bool
  settledᵇ f []             = true
  settledᵇ f ((a , b) ∷ []) = b ≡ᵇ f a
  settledᵇ f (_ ∷ p ∷ ps)   = settledᵇ f (p ∷ ps)

  atMost : ∀ {A B : Set} → ℕ → ℕ → List (Report A B) → Bool
  atMost n k []              = true
  atMost n k (opened _ ∷ rs) = (k <ᵇ n) ∧ atMost n (suc k) rs
  atMost n k (said _ _ ∷ rs) = (0 <ᵇ k) ∧ atMost n k rs
  atMost n k (closed _ ∷ rs) = (0 <ᵇ k) ∧ atMost n (k ∸ 1) rs

  latestᵇ : ∀ {B : Set} → Maybe ℕ → List (Report ℕ B) → Bool
  latestᵇ m []              = true
  latestᵇ m (opened a ∷ rs) = latestᵇ (just a) rs
  latestᵇ m (said a _ ∷ rs) = maybeᵉ _≡ᵇ_ m (just a) ∧ latestᵇ m rs
  latestᵇ m (closed a ∷ rs) = maybeᵉ _≡ᵇ_ m (just a) ∧ latestᵇ m rs

  batches : ∀ {A} → SObs [] A → Maybe (List (Pos × List A))
  batches s with onᵀ (batchedObs s)
  ... | nothing = nothing
  ... | just rs = just (concat (mapL (λ (q , e) → mapL (q ,_) (valuesOf e)) (placed rs)))

  -- A source numbered, so no two lanes are for one value.
  numbered : SObs [] ℕ → SObs [] ℕ
  numbered = scan (λ n _ → suc n) 0

  blind : ℕ → SObs [] ℕ → SObs [] ℕ
  blind seed s = go (seed % 5)
    where
      go : ℕ → SObs [] ℕ
      go 0 = take 2 s
      go 1 = merge s (repeat 2 s)
      go 2 = concatMap (λ _ → s) s
      go 3 = switchMap (λ a → delay (wait 1) (of (a ∷ a ∷ []))) s
      go _ = throttleTime (wait 1) (debounceTime (wait 0) s)

  sameRows : Run ℕ → Run ℕ → Bool
  sameRows x y = listᵉ (pairᵉ (λ p q → does (p ≟ᵖ q)) _≡ᵇ_) (placed x) (placed y) ∧ maybeᵉ _≡ᵇ_ (ended x) (ended y)

  shared : Run ℕ → Run ℕ → Bool
  shared x y = any (λ { (t , _) → any (λ { (u , _) → t ≡ᵇ u }) (timed y) }) (timed x)

laws : List (String × ℕ × (ℕ → Maybe Bool))
laws =
    ("buffer-joins" , 200 , λ i → joins (buffer (src′ i) (src i)) (src i))
  ∷ ("bufferCount-joins" , 200 , λ i → joins (bufferCount (i % 4) (src i)) (src i))
  ∷ ("bufferCount-finishes" , 200 , λ i → both (on (bufferCount (i % 4) (src i))) (on (src i)) λ x y →
      not (isJust (ended y)) ∨ (isJust (ended x) ∧ listᵉ _≡ᵇ_ (concat (vals x)) (vals y)))
  ∷ ("bufferCount-sizes" , 200 , λ i → one (on (bufferCount (i % 4) (src i))) λ x → sized (suc (i % 4)) (vals x))
  ∷ ("window-merges" , 200 , λ i → both (on (window (mergeᶠ nothing) id (src′ i) (src i))) (on (src i)) λ x y →
      prefixᵉ (pairᵉ _≡ᵇ_ _≡ᵇ_) (timed x) (timed y) ∧ (not (isJust (ended x)) ∨ (isJust (ended y) ∧ (length (timed x) ≡ᵇ length (timed y)))))
  ∷ ("partition-merges" , 200 , λ i → halves odd (src i) ≃ src i)
  ∷ ("scan-linked" , 200 , λ i → one (on (scan _+_ 0 (src i))) λ x → linked _≤ᵇ_ (vals x))
  ∷ ("distinct-neighbours" , 200 , λ i → one (on (distinctUntilChanged _≟_ (src i))) λ x → linked (λ a b → not (a ≡ᵇ b)) (vals x))
  ∷ ("pairwise-chains" , 200 , λ i → one (on (pairwise (src i))) λ x → linked (λ p q → proj₂ p ≡ᵇ proj₁ q) (vals x))
  ∷ ("filter-holds" , 200 , λ i → one (on (filter odd (src i))) λ x → all odd (vals x))
  ∷ ("take-bounds" , 200 , λ i → one (on (take (i % 4) (src i))) λ x → length (vals x) ≤ᵇ (i % 4))
  ∷ ("mergeMap-of" , 200 , λ i → mergeMap (λ a → of [ a + 1 ]) (src i) ≃ map (_+ 1) (src i))
  ∷ ("concatMap-sync" , 200 , λ i → concatMap (λ a → take 2 (of (a ∷ i ∷ a ∷ []))) (src i) ≃ mergeMap (λ a → take 2 (of (a ∷ i ∷ a ∷ []))) (src i))
  ∷ ("filter-filter" , 200 , λ i → filter big (filter odd (src i)) ≃ filter (λ a → odd a ∧ big a) (src i))
  ∷ ("takeWhile-takeWhile" , 200 , λ i → takeWhile odd? big (takeWhile odd? odd (src i)) ≃ takeWhile odd? (λ a → odd a ∧ big a) (src i))
  ∷ ("takeWhile-inclusive" , 200 , λ i → takeWhile true big (takeWhile true odd (src i)) ≃ takeWhile true (λ a → odd a ∧ big a) (src i))
  ∷ ("merge-comm" , 400 , λ i → apart (on (src i)) (on (src′ i)) (merge (src i) (src′ i) ≃ merge (src′ i) (src i)))
  ∷ ("pipeline-of" , 200 , λ i → piped (pipeline i) (of (i % 7 ∷ i % 5 ∷ i % 3 ∷ [])) ≃ of (listed (pipeline i) (i % 7 ∷ i % 5 ∷ i % 3 ∷ [])))
  ∷ ("flatMap-of-left" , 200 , λ i → flatMap (opOf i) (λ _ → src i) (of [ i ]) ≃ src i)
  ∷ ("flatMap-of-right" , 200 , λ i → flatMap (opOf i) (λ a → of [ a ]) (src i) ≃ src i)
  ∷ ("mergeMap-assoc" , 200 , λ i → mergeMap (lane′ i) (mergeMap (lane i) (src i)) ≃ mergeMap (λ a → mergeMap (lane′ i) (lane i a)) (src i))
  ∷ ("concatMap-assoc" , 200 , λ i → both (on (concatMap (lane′ i) (concatMap (lane i) (src i)))) (on (concatMap (λ a → concatMap (lane′ i) (lane i a)) (src i))) λ x y →
      listᵉ _≡ᵇ_ (vals x) (vals y) ∧ maybeᵉ (λ _ _ → true) (ended x) (ended y))
  ∷ ("diamond-settles" , 25 , λ i → one (batches (diamond (_+ 1) (prog 1 i))) λ bs → all (λ b → settledᵇ (_+ 1) (proj₂ b)) bs)
  ∷ ("batched-once" , 25 , λ i → one (batches (prog 1 i)) λ bs → linked (λ x y → not (does (instantOf (proj₁ x) ≟ⁱ instantOf (proj₁ y)))) bs)
  ∷ ("map-instants" , 200 , λ i → both (on (map (_+ 1) (src i))) (on (src i)) λ x y → listᵉ (pairᵉ (λ p q → does (p ≟ᵖ q)) (λ a b → a ≡ᵇ suc b)) (placed x) (mapL (λ r → r) (placed y)))
  ∷ ("scan-instants" , 200 , λ i → both (on (scan _+_ 0 (src i))) (on (src i)) λ x y → listᵉ (λ p q → does (p ≟ᵖ q)) (mapL proj₁ (placed x)) (mapL proj₁ (placed y)))
  ∷ ("filter-instants" , 200 , λ i → both (on (filter odd (src i))) (on (src i)) λ x y →
      sub (λ p q → does (instantOf (proj₁ p) ≟ⁱ instantOf (proj₁ q)) ∧ (proj₂ p ≡ᵇ proj₂ q)) (placed x) (placed y))
  ∷ ("merge-bounded" , 200 , λ i → one (on (flatMap (mergeᶠ (just (i % 3))) (announced (lane i)) (src i))) λ x → atMost (i % 3) 0 (vals x))
  ∷ ("exhaust-bounded" , 200 , λ i → one (on (exhaustMap (announced (lane i)) (src i))) λ x → atMost 1 0 (vals x))
  ∷ ("switch-latest" , 200 , λ i → one (on (switchMap (announced (lane i)) (numbered (src i)))) λ x → latestᵇ nothing (vals x))
  ∷ ("end-stops" , 200 , λ i → one (work (plain (src i))) quiet)
  ∷ ("lanes-in-order" , 200 , λ i → both (on (flatMap (mergeᶠ (just (i % 3))) (announced (lane i)) (src i))) (on (src i)) λ x y →
      prefixᵉ _≡ᵇ_ (started (vals x)) (vals y))
  ∷ ("debounce-silence" , 200 , λ i → both (on (debounceTime (wait (i % 3)) (src i))) (on (src i)) λ x y → all (heldBack (i % 3) y) (timed x))
  ∷ ("delay-shifts" , 200 , λ i → both (on (delay (wait (i % 3)) (src i))) (on (src i)) λ x y →
      listᵉ (pairᵉ _≡ᵇ_ _≡ᵇ_) (timed x) (mapL (λ r → proj₁ r + suc (i % 3) , proj₂ r) (timed y)) ∧ maybeᵉ (λ _ _ → true) (ended x) (ended y))
  ∷ ("throttle-spaced" , 200 , λ i → one (on (throttleTime (wait (i % 3)) (src i))) λ x → linked (λ a b → proj₁ a + suc (i % 3) ≤ᵇ proj₁ b) (timed x))
  ∷ ("throttle-selects" , 200 , λ i → both (on (throttleTime (wait (i % 3)) (src i))) (on (src i)) λ x y → sub (pairᵉ _≡ᵇ_ _≡ᵇ_) (timed x) (timed y))
  ∷ ("expand-finishes" , 100 , λ i → one (on (expand slowly (of [ tree 3 i 0 ]))) λ x →
      isJust (ended x) ∧ permuted (mapL label (vals x)) (mapL label (preorder (tree 3 i 0))))
  ∷ ("expand-depth" , 100 , λ i → map label (expand (λ u → of (kids u)) (of [ tree 3 i 0 ])) ≃ of (mapL label (preorder (tree 3 i 0))))
  ∷ ("expandOne-breadth" , 100 , λ i → map label (expandOne (λ u → of (kids u)) [ tree 3 i 0 ]) ≃ of (mapL label (levelorder (tree 3 i 0))))
  ∷ ("repeat-concats" , 200 , λ i → repeat (i % 4) (src i) ≃ foldr concatᵒ empty (replicate (i % 4) (src i)))
  ∷ ("alike" , 100 , λ i → both (on (blind i (map (_+ 3) (src i)))) (on (map (_+ 3) (blind i (src i)))) sameRows)
  ∷ []
  where
    odd? : Bool
    odd? = false

    apart : Maybe (Run ℕ) → Maybe (Run ℕ) → Maybe Bool → Maybe Bool
    apart (just x) (just y) r = if shared x y then nothing else r
    apart _        _        _ = nothing

    -- No row but a pin past the end.
    quiet : Run ℕ → Bool
    quiet []                = true
    quiet ((q , end) ∷ rs)   = all (λ { (_ , pin _) → true ; _ → false }) rs
    quiet (_ ∷ rs)          = quiet rs

    -- `v` shown at `T` is a value silent since, or the last as the
    -- source completes.
    heldBack : ℕ → Run ℕ → ℕ × ℕ → Bool
    heldBack d y (T , v) = go (timed y)
      where
        go : List (ℕ × ℕ) → Bool
        go []             = false
        go ((t , a) ∷ rs) = ((a ≡ᵇ v) ∧ (((T ≡ᵇ t + suc d) ∧ all (λ r → T ≤ᵇ proj₁ r) rs) ∨ (maybeᵉ _≡ᵇ_ (ended y) (just T) ∧ none rs))) ∨ go rs
          where
            none : List (ℕ × ℕ) → Bool
            none []      = true
            none (_ ∷ _) = false
