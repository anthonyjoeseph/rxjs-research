{-# OPTIONS --safe --guardedness #-}

-- THE BATCHER PAST A VALUE, MARK BY MARK.  Late once it has met a
-- subscribe mark, named for the last begin, and holding: a mark either
-- keeps the batch, and then is of its name or read by no route, or
-- releases it whole.  So past the last value the batcher keeps marks of
-- its name until the first release.
module simultaneous.Marking where

open import Data.Bool using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans; subst)

open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import simultaneous.Overrun using (FiniteInstants)
open import simultaneous.InstEmit using (instEmit; value; mark; completed)
import simultaneous.InstEmit as Marks
open import simultaneous.SObs using (plain; SObs; Batching; batching; lone; module Elaborate)
open import simultaneous.Routed using (Routing)
open import simultaneous.Relations using (Met; values; elaborated)
open import simultaneous.Protocol using (nameStep; lastBegin; subStep; lb-snoc; NameOk; Stamps; stamps-of; stamps-at; module Leaves)
open import simultaneous.Readings using (stamped)
open import simultaneous.Batcher using (after; after-snoc)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; Step; bstep; bstart; pending; asEmits; mark-step)

-- No value among emits.
Marked : ∀ {A : Set} → List (IE A) → Set
Marked {A} ws = ∀ {a : A} {j} → instEmit (value a) j ∈ ws → ⊥

-- Nothing stamped, no value.
unstamped : ∀ {A : Set} (ws : List (IE A)) → stamped ws ≡ [] → Marked ws
unstamped (instEmit (value _) _ ∷ ws) ()
unstamped (instEmit (mark _) _ ∷ ws)  e (there i) = unstamped ws e i

asEmits-[] : ∀ {A : Set} (P : List (Pos × List A)) → asEmits P ≡ [] → P ≡ []
asEmits-[] []      _ = refl
asEmits-[] (_ ∷ _) ()

------------------------------------------------------------------------
-- The state's flags

late-step : ∀ {A : Set} (s : Step A) w → Batching.late (proj₁ (bstep s w)) ≡ subStep (Batching.late (proj₁ s)) w
late-step s (instEmit (value _) _) = refl
late-step (batching true a h r , _) (instEmit (mark Marks.begin) n) with n ≟ᵖ a
... | yes _ = refl
... | no _  = refl
late-step (batching false a h r , _) (instEmit (mark Marks.begin) n) = refl
late-step (batching true a h r , _) (instEmit (mark Marks.over) n) = refl
late-step (batching false a h r , _) (instEmit (mark Marks.over) n) = refl
late-step (batching true a h zero , _) (instEmit (mark Marks.stop) n) = refl
late-step (batching true a h (suc zero) , _) (instEmit (mark Marks.stop) n) = refl
late-step (batching true a h (suc (suc r)) , _) (instEmit (mark Marks.stop) n) = refl
late-step (batching false a h r , _) (instEmit (mark Marks.stop) n) = refl
late-step s (instEmit (mark Marks.subscribed) n) = refl
late-step s (instEmit (mark completed) n) = refl
late-step s (instEmit (mark Marks.outerOpen) n) = refl
late-step s (instEmit (mark Marks.outerClose) n) = refl
late-step s (instEmit (mark Marks.laneStart) n) = refl
late-step s (instEmit (mark (Marks.laneDone _)) n) = refl
late-step s (instEmit (mark Marks.burstEnd) n) = refl
late-step s (instEmit (mark Marks.outerDone) n) = refl

-- THE BATCHER IS LATE ONCE A SUBSCRIBE MARK IS MET.
late-seen : ∀ {A : Set} (s : Step A) ws → Batching.late (proj₁ (after s ws)) ≡ L.foldl subStep (Batching.late (proj₁ s)) ws
late-seen s []       = refl
late-seen s (w ∷ ws) = trans (late-seen (bstep s w) ws) (cong (λ b → L.foldl subStep b ws) (late-step s w))

name-step : ∀ {A : Set} (s : Step A) w → (∀ {n} → w ≡ instEmit (mark Marks.begin) n → Batching.late (proj₁ s) ≡ true)
          → Batching.at (proj₁ (bstep s w)) ≡ nameStep (Batching.at (proj₁ s)) w
name-step s (instEmit (value _) _) _ = refl
name-step (batching true a h r , _) (instEmit (mark Marks.begin) n) _ with n ≟ᵖ a
... | yes refl = refl
... | no _     = refl
name-step (batching false a h r , _) (instEmit (mark Marks.begin) n) lt with lt refl
... | ()
name-step (batching true a h r , _) (instEmit (mark Marks.over) n) _ = refl
name-step (batching false a h r , _) (instEmit (mark Marks.over) n) _ = refl
name-step (batching true a h zero , _) (instEmit (mark Marks.stop) n) _ = refl
name-step (batching true a h (suc zero) , _) (instEmit (mark Marks.stop) n) _ = refl
name-step (batching true a h (suc (suc r)) , _) (instEmit (mark Marks.stop) n) _ = refl
name-step (batching false a h r , _) (instEmit (mark Marks.stop) n) _ = refl
name-step s (instEmit (mark Marks.subscribed) n) _ = refl
name-step s (instEmit (mark completed) n) _ = refl
name-step s (instEmit (mark Marks.outerOpen) n) _ = refl
name-step s (instEmit (mark Marks.outerClose) n) _ = refl
name-step s (instEmit (mark Marks.laneStart) n) _ = refl
name-step s (instEmit (mark (Marks.laneDone _)) n) _ = refl
name-step s (instEmit (mark Marks.burstEnd) n) _ = refl
name-step s (instEmit (mark Marks.outerDone) n) _ = refl

-- What is held names the batch.
pending-at : ∀ {A : Set} (b b′ : Batching A Pos) → pending b ≡ pending b′ → pending b ≢ [] → Batching.at b ≡ Batching.at b′
pending-at (batching _ _ [] _)      _                          _    ne = ⊥-elim (ne refl)
pending-at (batching _ _ (_ ∷ _) _) (batching _ _ [] _)        ()   _
pending-at (batching _ _ (_ ∷ _) _) (batching _ _ (_ ∷ _) _)   refl _  = refl

-- A value met is held.
holds-value : ∀ {A : Set} (s : Step A) a j → pending (proj₁ (bstep s (instEmit (value a) j))) ≢ []
holds-value (batching _ _ [] _ , _)      a j ()
holds-value (batching _ _ (_ ∷ _) _ , _) a j ()

------------------------------------------------------------------------
-- Marks kept, and the first release

-- Marks the batcher keeps, sending nothing.
data Kept {A : Set} : Step A → List (IE A) → Set where
  []   : ∀ {s} → Kept s []
  keep : ∀ {s m n ks} → proj₂ (bstep s (instEmit (mark m) n)) ≡ []
       → Kept (bstep s (instEmit (mark m) n)) ks → Kept s (instEmit (mark m) n ∷ ks)

kept-++ : ∀ {A : Set} {s : Step A} {ks ls} → Kept s ks → Kept (after s ks) ls → Kept s (ks ++ ls)
kept-++ []         k′ = k′
kept-++ (keep z k) k′ = keep z (kept-++ k k′)

-- A mark the batcher keeps past a value named `j`: a begin or a stop or
-- over named `j`, or a mark no route reads.
data Keeps {A : Set} (j : Pos) : IE A → Set where
  k-begin : Keeps j (instEmit (mark Marks.begin) j)
  k-stop  : Keeps j (instEmit (mark Marks.stop) j)
  k-over  : Keeps j (instEmit (mark Marks.over) j)
  k-lane  : ∀ {m n} → ¬ Routing m → Keeps j (instEmit (mark m) n)

-- With nothing held and no value left, nothing is held after.
stays-empty : ∀ {A : Set} (s : Step A) ys → pending (proj₁ s) ≡ [] → Marked ys → pending (proj₁ (after s ys)) ≡ []
stays-empty s [] e _ = e
stays-empty (b , rel) (instEmit (mark m) n ∷ ys) e st with mark-step (Batching.late b) m n b
... | inj₁ (_ , ep) = stays-empty (bstep (b , rel) (instEmit (mark m) n)) ys (trans ep e) (λ i → st (there i))
... | inj₂ (_ , ep) = stays-empty (bstep (b , rel) (instEmit (mark m) n)) ys ep (λ i → st (there i))
stays-empty s (instEmit (value _) _ ∷ ys) e st = ⊥-elim (st (here refl))

-- A mark kept while holding holds what was held.
kept-step : ∀ {A : Set} (s : Step A) m n → proj₂ (bstep s (instEmit (mark m) n)) ≡ [] → pending (proj₁ s) ≢ []
          → pending (proj₁ (bstep s (instEmit (mark m) n))) ≡ pending (proj₁ s)
kept-step (b , _) m n z ne with mark-step (Batching.late b) m n b
... | inj₁ (_ , ep) = ep
... | inj₂ (e , _)  = ⊥-elim (ne (asEmits-[] (pending b) (trans (sym e) z)))

-- Holding past marks alone, the batcher kept them all.
through : ∀ {A : Set} (s : Step A) ms → Marked ms → pending (proj₁ (after s ms)) ≢ [] → Kept s ms × pending (proj₁ (after s ms)) ≡ pending (proj₁ s)
through s [] _ _ = [] , refl
through s (instEmit (value _) _ ∷ ms) mk _ = ⊥-elim (mk (here refl))
through s@(b , _) (instEmit (mark m) n ∷ ms) mk ne with mark-step (Batching.late b) m n b | through (bstep s (instEmit (mark m) n)) ms (λ i → mk (there i)) ne
... | inj₁ (z , ep) | kp , eq = keep z kp , trans eq ep
... | inj₂ (_ , ep) | _       = ⊥-elim (ne (stays-empty (bstep s (instEmit (mark m) n)) ms ep (λ i → mk (there i))))

-- Holding before marks alone and not after, the batcher released first at
-- one of them.
first-out : ∀ {A : Set} (s : Step A) ms → Marked ms → pending (proj₁ s) ≢ [] → pending (proj₁ (after s ms)) ≡ []
          → Σ _ λ ns → Σ Marks.Mark λ m → Σ Pos λ n → Σ _ λ rest → ms ≡ ns ++ instEmit (mark m) n ∷ rest × Kept s ns
            × proj₂ (bstep (after s ns) (instEmit (mark m) n)) ≢ []
first-out s [] _ ne e = ⊥-elim (ne e)
first-out s (instEmit (value _) _ ∷ ms) mk _ _ = ⊥-elim (mk (here refl))
first-out {A} s (instEmit (mark m) n ∷ ms) mk ne e = at (proj₂ (bstep s w)) refl
  where
    w = instEmit (mark m) n

    at : ∀ es → proj₂ (bstep s w) ≡ es
       → Σ (List (IE A)) λ ns → Σ Marks.Mark λ m′ → Σ Pos λ n′ → Σ _ λ rest → w ∷ ms ≡ ns ++ instEmit (mark m′) n′ ∷ rest × Kept s ns
         × proj₂ (bstep (after s ns) (instEmit (mark m′) n′)) ≢ []
    at (x ∷ xs) eq = [] , m , n , ms , refl , [] , λ z → cons≢ (trans (sym eq) z)
      where
        cons≢ : x ∷ xs ≢ []
        cons≢ ()
    at [] eq with first-out (bstep s w) ms (λ i → mk (there i)) (λ z → ne (trans (sym (kept-step s m n eq ne)) z)) e
    ... | ns , m′ , n′ , rest , refl , kp , rl = w ∷ ns , m′ , n′ , rest , refl , keep eq kp , rl

-- A mark kept while holding is of the batch's name.
kept-view : ∀ {A : Set} (s : Step A) m n → pending (proj₁ s) ≢ [] → proj₂ (bstep s (instEmit (mark m) n)) ≡ []
          → (m ≡ Marks.begin → Batching.late (proj₁ s) ≡ true) → NameOk (Batching.at (proj₁ s)) (instEmit {A = A} (mark m) n)
          → Keeps {A} (Batching.at (proj₁ s)) (instEmit (mark m) n)
kept-view (batching _ _ [] _ , _) _ _ ne _ _ _ = ⊥-elim (ne refl)
kept-view (batching true a (_ ∷ _) r , _) Marks.begin n _ z _ _ with n ≟ᵖ a
... | yes refl = k-begin
kept-view (batching true a (_ ∷ _) r , _) Marks.begin n _ () _ _ | no _
kept-view (batching false _ (_ ∷ _) _ , _) Marks.begin n _ _ lt _ with lt refl
... | ()
kept-view (batching _ _ (_ ∷ _) _ , _) Marks.stop _ _ _ _ refl = k-stop
kept-view (batching _ _ (_ ∷ _) _ , _) Marks.over _ _ _ _ refl = k-over
kept-view (batching _ _ (_ ∷ _) _ , _) Marks.subscribed _ _ () _ _
kept-view (batching _ _ (_ ∷ _) _ , _) Marks.completed _ _ () _ _
kept-view (batching _ _ (_ ∷ _) _ , _) Marks.outerOpen _ _ _ _ _ = k-lane λ ()
kept-view (batching _ _ (_ ∷ _) _ , _) Marks.outerClose _ _ _ _ _ = k-lane λ ()
kept-view (batching _ _ (_ ∷ _) _ , _) Marks.laneStart _ _ _ _ _ = k-lane λ ()
kept-view (batching _ _ (_ ∷ _) _ , _) (Marks.laneDone _) _ _ _ _ _ = k-lane λ ()
kept-view (batching _ _ (_ ∷ _) _ , _) Marks.burstEnd _ _ _ _ _ = k-lane λ ()
kept-view (batching _ _ (_ ∷ _) _ , _) Marks.outerDone _ _ _ _ _ = k-lane λ ()

------------------------------------------------------------------------
-- The last value among emits

last-val : ∀ {A : Set} (ws : List (IE A)) → Marked ws
         ⊎ Σ _ λ xs → Σ A λ a → Σ Pos λ j → Σ _ λ ms → ws ≡ xs ++ instEmit (value a) j ∷ ms × Marked ms
last-val [] = inj₁ λ ()
last-val (w ∷ ws) with last-val ws
... | inj₂ (xs , a , j , ms , refl , mk) = inj₂ (w ∷ xs , a , j , ms , refl , mk)
last-val (instEmit (value a) j ∷ ws) | inj₁ mk = inj₂ ([] , a , j , ws , refl , mk)
last-val (instEmit (mark m) n ∷ ws)  | inj₁ mk = inj₁ λ { (here ()) ; (there i) → mk i }

------------------------------------------------------------------------
-- Along a run

module Along {A : Set} (o : SObs [] A) (fin : FiniteInstants (plain o)) {r} (mr : Met (elaborated o) r) where
  open Leaves o fin mr using (begin-late)

  st : List (IE A) → Step A
  st = after bstart

  snoc-at : ∀ (xs : List (IE A)) w ys → xs ++ w ∷ ys ≡ (xs ++ [ w ]) ++ ys
  snoc-at xs w ys = sym (++-assoc xs [ w ] ys)

  late-at : ∀ xs {n ys} → values r ≡ xs ++ instEmit (mark Marks.begin) n ∷ ys → Batching.late (proj₁ (st xs)) ≡ true
  late-at xs e = trans (late-seen bstart xs) (begin-late xs _ _ e)

  -- THE BATCHER IS NAMED FOR THE LAST BEGIN.
  at-name : ∀ zs {rest} → values r ≡ zs ++ rest → Batching.at (proj₁ (st zs)) ≡ lastBegin root zs
  at-name zs {rest} e = go [] zs e refl
    where
      go : ∀ xs ys → values r ≡ xs ++ ys ++ rest → Batching.at (proj₁ (st xs)) ≡ lastBegin root xs
         → Batching.at (proj₁ (st (xs ++ ys))) ≡ lastBegin root (xs ++ ys)
      go xs [] _ ea = subst (λ zs → Batching.at (proj₁ (st zs)) ≡ lastBegin root zs) (sym (++-identityʳ xs)) ea
      go xs (w ∷ ys) e′ ea =
        subst (λ zs → Batching.at (proj₁ (st zs)) ≡ lastBegin root zs) (sym (snoc-at xs w ys))
          (go (xs ++ [ w ]) ys (trans e′ (snoc-at xs w (ys ++ rest)))
            (trans (cong (λ s → Batching.at (proj₁ s)) (after-snoc bstart xs w))
              (trans (name-step (st xs) w (λ { refl → late-at xs e′ })) (trans (cong (λ a → nameStep a w) ea) (sym (lb-snoc xs w))))))

  -- MARKS KEPT WHILE HOLDING ARE OF THE BATCH'S NAME, which they leave
  -- the last begun.
  kept-names : ∀ xs ns {rest j} → values r ≡ xs ++ ns ++ rest → lastBegin root xs ≡ j → pending (proj₁ (st xs)) ≢ [] → Kept (st xs) ns
             → lastBegin root (xs ++ ns) ≡ j × (∀ {x} → x ∈ ns → Keeps j x)
  kept-names xs [] _ lb _ _ = trans (cong (lastBegin root) (++-identityʳ xs)) lb , λ ()
  kept-names xs (instEmit (mark m) n ∷ ns) {rest} {j} e lb ne (keep z kp)
    with kept-names (xs ++ [ w ]) ns (trans e (snoc-at xs w (ns ++ rest))) lb′ ne′ (subst (λ s → Kept s ns) (sym (after-snoc bstart xs w)) kp)
    where
      w = instEmit (mark m) n
      ea : Batching.at (proj₁ (st xs)) ≡ j
      ea = trans (at-name xs e) lb
      ne′ : pending (proj₁ (st (xs ++ [ w ]))) ≢ []
      ne′ z′ = ne (trans (sym (kept-step (st xs) m n z ne)) (trans (cong (λ s → pending (proj₁ s)) (sym (after-snoc bstart xs w))) z′))
      lb′ : lastBegin root (xs ++ [ w ]) ≡ j
      lb′ = trans (sym (at-name (xs ++ [ w ]) (trans e (snoc-at xs w (ns ++ rest)))))
              (trans (cong (λ s → Batching.at (proj₁ s)) (after-snoc bstart xs w))
                (trans (pending-at (proj₁ (bstep (st xs) w)) (proj₁ (st xs)) (kept-step (st xs) m n z ne)
                         (λ z′ → ne (trans (sym (kept-step (st xs) m n z ne)) z′))) ea))
  ... | lbn , ks = trans (cong (lastBegin root) (snoc-at xs w ns)) lbn , λ { (here refl) → kw ; (there i) → ks i }
    where
      w = instEmit (mark m) n
      ea : Batching.at (proj₁ (st xs)) ≡ j
      ea = trans (at-name xs e) lb
      ok : NameOk (lastBegin root xs) w
      ok = stamps-at root xs (subst (Stamps root) e (stamps-of o mr))
      kw : Keeps j w
      kw = subst (λ i → Keeps i w) ea
        (kept-view (st xs) m n ne z (λ { refl → late-at xs e }) (subst (λ i → NameOk i w) (trans lb (sym ea)) ok))

  -- Past a value, the marks kept are of its name.
  past-value : ∀ xs {a j} ns {rest} → values r ≡ xs ++ instEmit (value a) j ∷ ns ++ rest → Kept (st (xs ++ [ instEmit (value a) j ])) ns
             → lastBegin root (xs ++ instEmit (value a) j ∷ ns) ≡ j × (∀ {x} → x ∈ ns → Keeps j x)
  past-value xs {a} {j} ns {rest} e kp with kept-names (xs ++ [ v ]) ns (trans e (snoc-at xs v (ns ++ rest))) lb ne kp
    where
      v = instEmit (value a) j
      lb : lastBegin root (xs ++ [ v ]) ≡ j
      lb = trans (lb-snoc xs v) (sym (stamps-at root xs (subst (Stamps root) e (stamps-of o mr))))
      ne : pending (proj₁ (st (xs ++ [ v ]))) ≢ []
      ne z = holds-value (st xs) a j (trans (cong (λ s → pending (proj₁ s)) (sym (after-snoc bstart xs v))) z)
  ... | lbn , ks = trans (cong (lastBegin root) (snoc-at xs _ ns)) lbn , ks
