{-# OPTIONS --safe --guardedness #-}

-- THE BATCHER AGAINST THE RUN IT BATCHES: over a reading worth its run
-- (`Heard.Hears`), what the batcher has released is the grouping of a run
-- met, its last group kept once nothing more of its instant comes, and
-- once an instant is over its group is released.
module sobs.proof.batchSimultaneous.BatchRun where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_]; concat)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁻; ∈-map⁺; ∈-map⁻)
open import Data.List.Properties using (++-identityʳ; ++-conicalˡ; map-∘; map-++)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; [])
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _≟_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no)

open import denotation.Position using (Pos; instant; _≟ⁱ_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (EmissionSet; Ev; out; skip; end; pin; _≺_; _≼_)
open import denotation.Read using (Run; []; _∷_; Visible; After)
open import denotation.Laws.Modulus using (≺-trans; ≺→≼; ≼-refl; ≼-split; ≺-absurd; ≼-≺-≺)
open import sobs.proof.batchSimultaneous.BatchList using (shed; taken; rank; rank-++; Good; Is; grouped-run; all-out; but-last; every; none)
open import library.BatchRows using (ends-row)
open import sobs.proof.batchSimultaneous.Heard using (Closing; c-over; c-done; module Hears; Hears)
open import sobs.implementation.InstEmit using (value; begin; valuesOf; IE)
open import library.Instants using (_≺ⁱ_; ≺-instant; instant-≺; btw)
open import library.Layers using (run-after; run-row; run-has; run-past-end; before-last; snoc-view; snoc≢[])
open import library.Prefixes using (prefix-≡; closed-prefix)
open import sobs.proof.assembly.Ranks using (unrankᴱ; unrank; ranked→; instant-rank; rank-instant; Ranks)
open import library.Readings using (closed)
open import library.Stamps using (Met; ranked; Rank; values; values-++; carried; Closes; Settles; Settled; Over; Left; Ends; lastValue)
open import sobs.proof.Relations using (stampedᴮ; grouped)
open import sobs.implementation.Operators using (module Operators)
open import library.SameList using (same-list)
import sobs.proof.Spec as Grouping

open Grouping _≟_ using (batchSimultaneousᴰ)
open Operators {C = Timeline} ending using (Read; emit; over; done)

------------------------------------------------------------------------
-- Ranked rows

-- Rows alike but for their ranks, of one rank, are one.
unrank-inj : ∀ {A : Set} (e e′ : Ev (ℕ × A)) → unrankᴱ e ≡ unrankᴱ e′ → (∀ {n a m b} → e ≡ out (n , a) → e′ ≡ out (m , b) → n ≡ m) → e ≡ e′
unrank-inj (out (n , a)) (out (m , .a)) refl f = cong (λ k → out (k , a)) (f refl refl)
unrank-inj (out _)       skip           ()   _
unrank-inj (out _)       end            ()   _
unrank-inj (out _)       (pin _)        ()   _
unrank-inj skip          (out _)        ()   _
unrank-inj skip          skip           _    _ = refl
unrank-inj skip          end            ()   _
unrank-inj skip          (pin _)        ()   _
unrank-inj end           (out _)        ()   _
unrank-inj end           skip           ()   _
unrank-inj end           end            _    _ = refl
unrank-inj end           (pin _)        ()   _
unrank-inj (pin _)       (out _)        ()   _
unrank-inj (pin _)       skip           ()   _
unrank-inj (pin _)       end            ()   _
unrank-inj (pin p)       (pin .p)       refl _ = refl

ranked-func : ∀ {A : Set} {t : EmissionSet A} → (∀ {y e e′} → t y e → t y e′ → e ≡ e′) → ∀ {y e e′} → ranked t y e → ranked t y e′ → e ≡ e′
ranked-func {t = t} fu {y} {e} {e′} x x′ = unrank-inj e e′ (fu (ranked→ {t = t} {y} {e} x) (ranked→ {t = t} {y} {e′} x′)) λ { refl refl → instant-rank (proj₂ x) (proj₂ x′) refl }

unrank-snoc : ∀ {A : Set} (xs : List (Pos × Ev (ℕ × A))) ys {k e} → unrank xs ≡ ys ++ [ (k , e) ] → Σ _ λ zs → Σ _ λ e′ → xs ≡ zs ++ [ (k , e′) ] × unrankᴱ e′ ≡ e
unrank-snoc []             []       ()
unrank-snoc []             (_ ∷ _)  ()
unrank-snoc ((q , e) ∷ []) []       refl = [] , e , refl , refl
unrank-snoc (_ ∷ _ ∷ _)    []       ()
unrank-snoc (x ∷ xs)       (y ∷ ys) eq with unrank-snoc xs ys (cong (L.drop 1) eq)
... | zs , e′ , refl , e = x ∷ zs , e′ , refl , e

-- The last row met is past the others.
upto-last : ∀ {A} {t : EmissionSet A} {c} xs {k e y e′} → Run t c (xs ++ [ (k , e) ]) → (y , e′) ∈ xs ++ [ (k , e) ] → y ≼ k
upto-last xs {k} {y = y} run i with ∈-++⁻ xs i
... | inj₁ m           = ≺→≼ {y} {k} (before-last xs run m)
... | inj₂ (here refl) = ≼-refl {k}

-- The last item of a list in order is past the others.
upto-end : ∀ {T : Set} hs {l t : Pos × T} → AllPairs (λ x y → proj₁ x ≺ proj₁ y) (hs ++ [ l ]) → t ∈ hs ++ [ l ] → proj₁ t ≼ proj₁ l
upto-end []       {l} _       (here refl) = ≼-refl {proj₁ l}
upto-end (h ∷ hs) {l} (a ∷ _) (here refl) = ≺→≼ {proj₁ h} {proj₁ l} (All.lookup a (∈-++⁺ʳ hs (here refl)))
upto-end (_ ∷ hs)     (_ ∷ s) (there i)   = upto-end hs s i

------------------------------------------------------------------------
-- The values of a run read, placed

heard : ∀ {A : Set} → List (Pos × Ev (ℕ × Read A)) → List (Pos × ℕ × A)
heard []                                      = []
heard ((k , out (n , emit (value a))) ∷ rr) = (k , n , a) ∷ heard rr
heard ((k , out (n , emit begin)) ∷ rr)     = heard rr
heard ((k , out (n , over)) ∷ rr)           = heard rr
heard ((k , out (n , done)) ∷ rr)           = heard rr
heard ((k , skip) ∷ rr)                     = heard rr
heard ((k , end) ∷ rr)                      = heard rr
heard ((k , pin _) ∷ rr)                    = heard rr

heard-taken : ∀ {A : Set} (rr : List (Pos × Ev (ℕ × Read A))) → L.map proj₂ (heard rr) ≡ taken (values rr)
heard-taken []                                      = refl
heard-taken ((k , out (n , emit (value a))) ∷ rr) = cong ((n , a) ∷_) (heard-taken rr)
heard-taken ((k , out (n , emit begin)) ∷ rr)     = heard-taken rr
heard-taken ((k , out (n , over)) ∷ rr)           = heard-taken rr
heard-taken ((k , out (n , done)) ∷ rr)           = heard-taken rr
heard-taken ((k , skip) ∷ rr)                     = heard-taken rr
heard-taken ((k , end) ∷ rr)                      = heard-taken rr
heard-taken ((k , pin _) ∷ rr)                    = heard-taken rr

heard⁻ : ∀ {A : Set} (rr : List (Pos × Ev (ℕ × Read A))) {k n a} → (k , n , a) ∈ heard rr → (k , out (n , emit (value a))) ∈ rr
heard⁻ ((k , out (n , emit (value a))) ∷ rr) (here refl) = here refl
heard⁻ ((k , out (n , emit (value a))) ∷ rr) (there i)   = there (heard⁻ rr i)
heard⁻ ((k , out (n , emit begin)) ∷ rr)     i           = there (heard⁻ rr i)
heard⁻ ((k , out (n , over)) ∷ rr)           i           = there (heard⁻ rr i)
heard⁻ ((k , out (n , done)) ∷ rr)           i           = there (heard⁻ rr i)
heard⁻ ((k , skip) ∷ rr)                     i           = there (heard⁻ rr i)
heard⁻ ((k , end) ∷ rr)                      i           = there (heard⁻ rr i)
heard⁻ ((k , pin _) ∷ rr)                    i           = there (heard⁻ rr i)

heard⁺ : ∀ {A : Set} (rr : List (Pos × Ev (ℕ × Read A))) {k n a} → (k , out (n , emit (value a))) ∈ rr → (k , n , a) ∈ heard rr
heard⁺ (_ ∷ _)                                 (here refl) = here refl
heard⁺ ((k , out (n , emit (value a))) ∷ rr) (there i)   = there (heard⁺ rr i)
heard⁺ ((k , out (n , emit begin)) ∷ rr)     (there i)   = heard⁺ rr i
heard⁺ ((k , out (n , over)) ∷ rr)           (there i)   = heard⁺ rr i
heard⁺ ((k , out (n , done)) ∷ rr)           (there i)   = heard⁺ rr i
heard⁺ ((k , skip) ∷ rr)                     (there i)   = heard⁺ rr i
heard⁺ ((k , end) ∷ rr)                      (there i)   = heard⁺ rr i
heard⁺ ((k , pin _) ∷ rr)                    (there i)   = heard⁺ rr i

carried⁻ : ∀ {A : Set} (rx : List (Pos × Ev (ℕ × IE A))) {q n a} → (q , n , a) ∈ carried valuesOf rx → (q , out (n , value a)) ∈ rx
carried⁻ ((q , out (n , value a)) ∷ rx) (here refl) = here refl
carried⁻ ((q , out (n , value a)) ∷ rx) (there i)   = there (carried⁻ rx i)
carried⁻ ((q , out (n , begin)) ∷ rx)   i           = there (carried⁻ rx i)
carried⁻ ((q , skip) ∷ rx)              i           = there (carried⁻ rx i)
carried⁻ ((q , end) ∷ rx)               i           = there (carried⁻ rx i)
carried⁻ ((q , pin _) ∷ rx)             i           = there (carried⁻ rx i)

carried⁺ : ∀ {A : Set} (rx : List (Pos × Ev (ℕ × IE A))) {q n a} → (q , out (n , value a)) ∈ rx → (q , n , a) ∈ carried valuesOf rx
carried⁺ (_ ∷ _)                        (here refl) = here refl
carried⁺ ((q , out (n , value a)) ∷ rx) (there i)   = there (carried⁺ rx i)
carried⁺ ((q , out (n , begin)) ∷ rx)   (there i)   = carried⁺ rx i
carried⁺ ((q , skip) ∷ rx)              (there i)   = carried⁺ rx i
carried⁺ ((q , end) ∷ rx)               (there i)   = carried⁺ rx i
carried⁺ ((q , pin _) ∷ rx)             (there i)   = carried⁺ rx i

carried-snoc : ∀ {A : Set} (rs : List (Pos × Ev (ℕ × IE A))) {q n a} → lastValue valuesOf (rs ++ [ (q , out (n , value a)) ]) ≡ just q
carried-snoc rs = go rs
  where
    last-∷ : ∀ (y : Pos) ys {q} → L.last ys ≡ just q → L.last (y ∷ ys) ≡ just q
    last-∷ y (_ ∷ _) e = e

    go : ∀ rs {q n a} → lastValue valuesOf (rs ++ [ (q , out (n , value a)) ]) ≡ just q
    go []                             = refl
    go ((p , out (m , value b)) ∷ rs) {q} {n} {a} = last-∷ p (L.map proj₁ (carried valuesOf (rs ++ [ (q , out (n , value a)) ]))) (go rs)
    go ((q , out (n , begin)) ∷ rs)   = go rs
    go ((q , skip) ∷ rs)              = go rs
    go ((q , end) ∷ rs)               = go rs
    go ((q , pin _) ∷ rs)             = go rs

------------------------------------------------------------------------
-- The runs in order

In-order : ∀ {T : Set} → List (Pos × T) → Set
In-order = AllPairs (λ x y → proj₁ x ≺ proj₁ y)

heard-order : ∀ {A : Set} {t : EmissionSet (ℕ × Read A)} {c rr} → Run t c rr → In-order (heard rr)
heard-order [] = []
heard-order (_∷_ {q = k} {e = out (n , emit (value a))} {rs = rr} _ run) = All.tabulate (λ i → run-after run (heard⁻ rr i)) ∷ heard-order run
heard-order (_∷_ {e = out (n , emit begin)} _ run) = heard-order run
heard-order (_∷_ {e = out (n , over)} _ run)       = heard-order run
heard-order (_∷_ {e = out (n , done)} _ run)       = heard-order run
heard-order (_∷_ {e = skip} _ run)                 = heard-order run
heard-order (_∷_ {e = end} _ run)                  = heard-order run
heard-order (_∷_ {e = pin _} _ run)                = heard-order run

carried-order : ∀ {A : Set} {t : EmissionSet (ℕ × IE A)} {c rx} → Run t c rx → In-order (carried valuesOf rx)
carried-order [] = []
carried-order (_∷_ {e = out (n , value a)} {rs = rx} _ run) = All.tabulate (λ i → run-after run (carried⁻ rx i)) ∷ carried-order run
carried-order (_∷_ {e = out (n , begin)} _ run) = carried-order run
carried-order (_∷_ {e = skip} _ run)            = carried-order run
carried-order (_∷_ {e = end} _ run)             = carried-order run
carried-order (_∷_ {e = pin _} _ run)           = carried-order run

------------------------------------------------------------------------
-- What is asked of either run

record Runs {A : Set} (t : EmissionSet A) : Set where
  field
    func    : ∀ {y e e′} → t y e → t y e′ → e ≡ e′
    vis-end : ∀ {q e c} → t q e → Visible e → t c end → q ≼ c
    rank-at : ∀ {q e} → t q e → Visible e → Σ ℕ (Rank t q)
    reaches : ∀ {k e} → t k e → Visible e → Σ _ λ rs → Met t (rs ++ [ (k , e) ])
    ranks   : Ranks t

  -- A run up to a row, ranked.
  reached : ∀ {k e} → t k e → Visible e → Σ _ λ rs → Σ _ λ e′ → Met (ranked t) (rs ++ [ (k , e′) ]) × unrankᴱ e′ ≡ e
  reached x v with reaches x v
  ... | rs , m with proj₁ ranks m
  ...   | rs′ , m′ , eq with unrank-snoc rs′ rs eq
  ...     | zs , e′ , refl , e = zs , e′ , m′ , e

  -- A row at or before one met is met.
  has : ∀ {rs v e k ek} → Met (ranked t) rs → ranked t v e → Visible e → v ≼ k → (k , ek) ∈ rs → (v , e) ∈ rs
  has m x v le i = run-has (ranked-func func) m x v tt le i

module _ {A : Set} {X : EmissionSet (IE A)} {R : EmissionSet (Read A)} (h : Hears X R) (RX : Runs X) (RR : Runs R) where
  open Hears h
  private
    module RX = Runs RX
    module RR = Runs RR

  ----------------------------------------------------------------------
  -- One run's values are the other's

  private
    shift : Pos × ℕ × A → Pos × ℕ × A
    shift (q , n , a) = rq q , n , a

    shift-order : ∀ {c rx} → Run (ranked X) c rx → In-order (L.map shift (carried valuesOf rx))
    shift-order [] = []
    shift-order (_∷_ {q = q} {e = out (n , value a)} {rs = rx} (((x , _) , _) , _) run) = All.tabulate later ∷ shift-order run
      where
        later : ∀ {t} → t ∈ L.map shift (carried valuesOf rx) → rq q ≺ proj₁ t
        later i with ∈-map⁻ shift i
        ... | _ , i′ , refl = rq-mono (proj₁ x) (proj₁ (proj₁ (run-row run (carried⁻ rx i′)))) (run-after run (carried⁻ rx i′))
    shift-order (_∷_ {e = out (n , begin)} _ run) = shift-order run
    shift-order (_∷_ {e = skip} _ run)            = shift-order run
    shift-order (_∷_ {e = end} _ run)             = shift-order run
    shift-order (_∷_ {e = pin _} _ run)           = shift-order run

    mono-≼ : ∀ {q e q′ e′} → X q e → X q′ e′ → q ≼ q′ → rq q ≼ rq q′
    mono-≼ {q} {_} {q′} x x′ le with ≼-split {q} {q′} le
    ... | inj₁ lt   = ≺→≼ {rq q} {rq q′} (rq-mono x x′ lt)
    ... | inj₂ refl = ≼-refl {rq q}

    mono-back : ∀ {q e q′ e′} → X q e → X q′ e′ → rq q ≼ rq q′ → q ≼ q′
    mono-back x x′ le lt = le (rq-mono x′ x lt)

  -- Runs that reach as far as each other carry the same values, stamp for stamp.
  alike : ∀ {rx rr} → Met (ranked X) rx → Met (ranked R) rr
        → (∀ {q a} → X q (out (value a)) → Σ _ (λ n → (q , out (n , value a)) ∈ rx) → Σ Pos λ k → Σ _ λ e → (k , e) ∈ rr × rq q ≼ k)
        → (∀ {q a} → X q (out (value a)) → Σ _ (λ n → (rq q , out (n , emit (value a))) ∈ rr) → Σ Pos λ k → Σ _ λ e → (k , e) ∈ rx × q ≼ k)
        → stampedᴮ rx ≡ taken (values rr)
  alike {rx} {rr} mx mr far far′ =
    trans (map-∘ {g = proj₂} {f = shift} (carried valuesOf rx)) (trans (cong (L.map proj₂) (same-list (shift-order mx) (heard-order mr) there′ back′)) (heard-taken rr))
    where
      there′ : ∀ {t} → t ∈ L.map shift (carried valuesOf rx) → t ∈ heard rr
      there′ i with ∈-map⁻ shift i
      ... | (q , n , a) , i′ , refl with proj₁ (run-row mx (carried⁻ rx i′))
      ...   | x , rk with far x (n , carried⁻ rx i′) | RR.rank-at (val-in x) tt
      ...     | k , _ , m , le | n′ , rk′ with rank-same x rk rk′
      ...       | refl = heard⁺ rr (RR.has mr (val-in x , rk′) tt le m)

      back′ : ∀ {t} → t ∈ heard rr → t ∈ L.map shift (carried valuesOf rx)
      back′ {k , n , a} i with proj₁ (run-row mr (heard⁻ rr i))
      ... | y , rk with val-out y
      ...   | q , x , refl with far′ x (n , heard⁻ rr i) | RX.rank-at x tt
      ...     | _ , _ , m , le | n′ , rk′ with rank-same x rk′ rk
      ...       | refl = ∈-map⁺ shift (carried⁺ rx (RX.has mx (x , rk′) tt le m))

  ----------------------------------------------------------------------
  -- The batches held

  private
    -- The value at `q` is held at `c`, of rank `n`: its instant is not yet told over.
    record Hold (c : Maybe Pos) (n : ℕ) (q : Pos) : Set where
      constructor holding
      field
        {val} : A
        row   : X q (out (value val))
        rk    : Rank R (rq q) n
        past  : ∀ {k} → After c k → rq q ≺ k
        ahead : ∀ {z r} → R z (out r) → Closing r → instant z ≡ instant q → After c z

    Held : Maybe Pos → Maybe ℕ → Set
    Held c nothing  = ⊤
    Held c (just n) = Σ Pos (Hold c n)

    -- The next row read is of the instant held.
    stay : ∀ {c n q k e} → Hold c n q → R k e → Visible e → After c k → (∀ {k′ e′} → ranked R k′ e′ → Visible e′ → After c k′ → k ≼ k′) → instant k ≡ instant q
    stay {q = q} {k} (holding x _ past ahead) y v aft lst with instant (rq q) ≟ⁱ instant k
    ... | yes e = trans (sym e) (rq-inst q)
    ... | no ne with closer x y v (subst (_≺ⁱ instant k) (rq-inst q) (≺-instant (rq q) k (past aft) ne))
    ...   | z , r , yz , cl , same =
      ⊥-elim (lst {z} {out (proj₁ (RR.rank-at yz tt) , r)} (yz , proj₂ (RR.rank-at yz tt)) tt (ahead yz cl same)
        (instant-≺ z k (subst (_≺ⁱ instant k) (trans (rq-inst q) (sym same)) (≺-instant (rq q) k (past aft) ne))))

    -- A value read is held.
    take : ∀ {q n a} → X q (out (value a)) → Rank R (rq q) n → Hold (just (rq q)) n q
    take x rk = holding x rk (λ lt → lt) (λ y cl same → after y cl x same)

    -- A begin changes nothing.
    keep : ∀ {c n q k} → Hold c n q → R k (out (emit begin)) → After c k → (∀ {k′ e′} → ranked R k′ e′ → Visible e′ → After c k′ → k ≼ k′) → Hold (just k) n q
    keep {q = q} {k} (holding x rk past ahead) y aft lst = holding x rk (λ {k′} lt → ≺-trans {rq q} {k} {k′} (past aft) lt) λ {z} yz cl same → on yz cl (≼-split {k} {z} (lst {z} {out (proj₁ (RR.rank-at yz tt) , _)} (yz , proj₂ (RR.rank-at yz tt)) tt (ahead yz cl same)))
      where
        on : ∀ {z r} → R z (out r) → Closing r → k ≺ z ⊎ k ≡ z → k ≺ z
        on yz cl     (inj₁ lt)   = lt
        on yz cl     (inj₂ refl) with RR.func y yz
        on yz ()     (inj₂ refl) | refl

    is-held : ∀ {c m k n e} → Held c m → R k e → Rank R k n → Visible e → After c k → (∀ {k′ e′} → ranked R k′ e′ → Visible e′ → After c k′ → k ≼ k′) → Is n m
    is-held {m = nothing} _       _ _  _ _   _   = tt
    is-held {m = just _} (q , h) y rk v aft lst = instant-rank (Hold.rk h) rk (trans (rq-inst q) (sym (stay h y v aft lst)))

    -- Past an instant told over, no value of its rank.
    fresh : ∀ {z n r rr} → R z (out r) → Rank R z n → Closing r → Run (ranked R) (just z) rr → All.All (λ v → n ≢ proj₁ v) (taken (values rr))
    fresh {z} {n} {rr = rr} yz rk cl run = subst (All.All (λ v → n ≢ proj₁ v)) (heard-taken rr) (All.tabulate λ i → no-more (∈-map⁻ proj₂ i))
      where
        no-more : ∀ {v} → (Σ (Pos × ℕ × A) λ t → t ∈ heard rr × v ≡ proj₂ t) → n ≢ proj₁ v
        no-more ((k , .n , a) , i , refl) refl with proj₁ (run-row run (heard⁻ rr i))
        ... | y , rk′ with val-out y
        ...   | q , x , refl = ≺-absurd {z} {rq q} (run-after run (heard⁻ rr i)) (after yz cl x (trans (rank-instant yz y rk rk′) (rq-inst q)))

    good : ∀ {c m rr} → Run (ranked R) c rr → Held c m → Good m (values rr)
    good [] _ = tt
    good (_∷_ {e = out (n , emit (value a))} ((((y , rk) , _) , _) , v , aft , lst) run) hm with val-out y
    ... | q , x , refl = is-held hm y rk tt aft lst , good run (q , take x rk)
    good {m = nothing} (_∷_ {e = out (n , emit begin)} _ run) _ = good run tt
    good {m = just _}  (_∷_ {e = out (n , emit begin)} ((((y , rk) , _) , _) , v , aft , lst) run) (q , hq) = good run (q , keep hq y aft lst)
    good (_∷_ {e = out (n , over)} ((((y , rk) , _) , _) , v , aft , lst) run) hm = is-held hm y rk tt aft lst , fresh y rk c-over run , good run tt
    good (_∷_ {e = out (n , done)} ((((y , rk) , _) , _) , v , aft , lst) run) hm = is-held hm y rk tt aft lst , fresh y rk c-done run , good run tt
    good (_∷_ {e = end} (((y , _) , _) , _) run) _ with run-past-end {t = ranked R} y run
    ... | refl = tt
    good (_∷_ {e = skip}  (_ , () , _) _) _
    good (_∷_ {e = pin _} (_ , () , _) _) _

    Shut : List (Pos × Ev (ℕ × Read A)) → Pos → Set
    Shut rr q = Σ Pos λ z → Σ ℕ λ n → Σ (Read A) λ r → (z , out (n , r)) ∈ rr × Closing r × instant z ≡ instant q

    shut-there : ∀ q {x rr} → Shut rr q → Shut (x ∷ rr) q
    shut-there q (z , n , r , i , rest) = z , n , r , there i , rest

    -- A batch no longer held was told over.
    shut : ∀ {c n q rr} → Run (ranked R) c rr → Hold c n q → heard rr ≡ [] → rank (just n) (values rr) ≡ nothing → Shut rr q
    shut [] _ _ ()
    shut (_∷_ {e = out (n , emit (value a))} _ run) _ ()
    shut {q = q} (_∷_ {e = out (n , emit begin)} ((((y , _) , _) , _) , v , aft , lst) run) hq e r = shut-there q (shut run (keep hq y aft lst) e r)
    shut (_∷_ {e = out (n , over)} ((((y , _) , _) , _) , v , aft , lst) run) hq e r = _ , n , over , here refl , c-over , stay hq y tt aft lst
    shut (_∷_ {e = out (n , done)} ((((y , _) , _) , _) , v , aft , lst) run) hq e r = _ , n , done , here refl , c-done , stay hq y tt aft lst
    shut (_∷_ {e = end} (((y , _) , _) , _) run) _ _ r with run-past-end {t = ranked R} y run
    shut (_∷_ {e = end} (((y , _) , _) , _) run) _ _ () | refl
    shut (_∷_ {e = skip}  (_ , () , _) _) _ _ _
    shut (_∷_ {e = pin _} (_ , () , _) _) _ _ _

    last-shut : ∀ {c m q n a rr} hs → Run (ranked R) c rr → heard rr ≡ hs ++ [ (rq q , n , a) ] → X q (out (value a)) → rank m (values rr) ≡ nothing → Shut rr q
    last-shut []       [] ()
    last-shut (_ ∷ _)  [] ()
    last-shut {q = q} [] (_∷_ {e = out (n , emit (value a))} {rs = rr} ((((y , rk) , _) , _) , _) run) e x r with heard rr in eq | e
    ... | [] | refl = shut-there q (shut run (take x rk) eq r)
    last-shut {q = q} (_ ∷ hs) (_∷_ {e = out (n , emit (value a))} _ run) e x r = shut-there q (last-shut hs run (cong (L.drop 1) e) x r)
    last-shut {q = q} hs (_∷_ {e = out (n , emit begin)} _ run) e x r = shut-there q (last-shut hs run e x r)
    last-shut {q = q} hs (_∷_ {e = out (n , over)} _ run) e x r       = shut-there q (last-shut hs run e x r)
    last-shut {q = q} hs (_∷_ {e = out (n , done)} _ run) e x r       = shut-there q (last-shut hs run e x r)
    last-shut hs (_∷_ {e = end} (((y , _) , _) , _) run) e x r with run-past-end {t = ranked R} y run
    ... | refl = ⊥-elim (snoc≢[] hs _ (sym e))
    last-shut _ (_∷_ {e = skip}  (_ , () , _) _) _ _ _
    last-shut _ (_∷_ {e = pin _} (_ , () , _) _) _ _ _

  ----------------------------------------------------------------------
  -- The batches released, and a run met

  -- WHAT IS RELEASED GROUPS A RUN MET.
  released : ∀ {rr} → Met (ranked R) rr → Σ _ λ rx → Σ Bool λ ov → Met (ranked X) rx × Settles valuesOf X rx ov × shed [] (values rr) ≡ grouped ov (stampedᴮ rx)
  released {rr} mr with snoc-view (heard rr)
  ... | inj₁ e = [] , false , [] , tt , ++-conicalˡ _ _ (trans (proj₁ (grouped-run (values rr) none (good mr tt))) (cong batchSimultaneousᴰ (trans (sym (heard-taken rr)) (cong (L.map proj₂) e))))
  ... | inj₂ (hs , (k , n , a) , e) with proj₁ (run-row mr (heard⁻ rr (subst ((k , n , a) ∈_) (sym e) (∈-++⁺ʳ hs (here refl)))))
  ...   | y , rk with val-out y
  ...     | q , x , refl with RX.reached x tt
  ...       | rs , out (n′ , .(value a)) , mx , refl = go (rank nothing (values rr)) refl
    where
      rx = rs ++ [ (q , out (n′ , value a)) ]

      upto : ∀ {q′ n₁ b} → (rq q′ , out (n₁ , emit (value b))) ∈ rr → rq q′ ≼ rq q
      upto i = upto-end hs (subst In-order e (heard-order mr)) (subst (_ ∈_) e (heard⁺ rr i))

      same : stampedᴮ rx ≡ taken (values rr)
      same = alike mx mr
        (λ x′ (_ , i) → rq q , _ , heard⁻ rr (subst ((rq q , n , a) ∈_) (sym e) (∈-++⁺ʳ hs (here refl))) , mono-≼ x′ x (upto-last rs mx i))
        (λ x′ (_ , i) → q , _ , ∈-++⁺ʳ rs (here refl) , mono-back x′ x (upto i))

      -- Told over, the instant shows no more values.
      settled : rank nothing (values rr) ≡ nothing → Left valuesOf X q
      settled r {a = begin}   _  _  _    = refl
      settled r {k} {value b} x′ lt same′ with last-shut hs mr e x r
      ... | z , nz , r′ , i , cl , sz with proj₁ (run-row mr i) | RR.rank-at (val-in x′) tt
      ...   | yz , _ | _ , rk′ = ⊥-elim (upto (RR.has mr (val-in x′ , rk′) tt (≺→≼ {rq k} {z} (after yz cl x′ (trans sz (sym same′)))) i) (rq-mono x x′ lt))

      go : ∀ m → rank nothing (values rr) ≡ m → Σ _ λ rx → Σ Bool λ ov → Met (ranked X) rx × Settles valuesOf X rx ov × shed [] (values rr) ≡ grouped ov (stampedᴮ rx)
      go (just _) r = rx , false , mx , tt , trans (but-last (values rr) (good mr tt) r) (cong (grouped false) (sym same))
      go nothing  r = rx , true , mx , subst (Settled valuesOf X) (sym (carried-snoc rs)) (settled r) , trans (proj₁ (all-out (values rr) (good mr tt) r)) (cong (grouped true) (sym same))

  private
    no-value : ∀ {r v} → Closing r → _≡_ {A = Ev (Read A)} (out (emit v)) (out r) → ⊥
    no-value c-over ()
    no-value c-done ()

  -- WHAT A RUN'S GROUPING HOLDS IS RELEASED, its last group once over.
  releases : ∀ {rx ov} → Met (ranked X) rx → Closes valuesOf X rx ov → Σ _ λ rr → Met (ranked R) rr × Prefix _≡_ (grouped ov (stampedᴮ rx)) (shed [] (values rr))
  releases {rx} {ov} mx cl with snoc-view (carried valuesOf rx)
  ... | inj₁ e = [] , [] , subst (λ ys → Prefix _≡_ (grouped ov (L.map proj₂ ys)) []) (sym e) (nil ov)
    where
      nil : ∀ ov → Prefix _≡_ (closed ov (batchSimultaneousᴰ {A} [])) []
      nil true  = []
      nil false = []
  ... | inj₂ (ys , (q , n , a) , e) = by ov cl
    where
      last∈ : (q , out (n , value a)) ∈ rx
      last∈ = carried⁻ rx (subst ((q , n , a) ∈_) (sym e) (∈-++⁺ʳ ys (here refl)))

      x : X q (out (value a))
      x = proj₁ (proj₁ (run-row mx last∈))

      upto : ∀ {q′ n₁ b} → (q′ , out (n₁ , value b)) ∈ rx → q′ ≼ q
      upto i = upto-end ys (subst In-order e (carried-order mx)) (subst (_ ∈_) e (carried⁺ rx i))

      last≡ : lastValue valuesOf rx ≡ just q
      last≡ = trans (cong (λ zs → L.last (L.map proj₁ zs)) e) (trans (cong L.last (map-++ proj₁ ys _)) (last-snoc (L.map proj₁ ys)))
        where
          last-snoc : ∀ (zs : List Pos) → L.last (zs ++ [ q ]) ≡ just q
          last-snoc []            = refl
          last-snoc (z ∷ [])      = refl
          last-snoc (z ∷ z′ ∷ zs) = last-snoc (z′ ∷ zs)

      by : ∀ ov → Closes valuesOf X rx ov → Σ _ λ rr → Met (ranked R) rr × Prefix _≡_ (grouped ov (stampedᴮ rx)) (shed [] (values rr))
      by false _ with RR.reached (val-in x) tt
      ... | rs , e′ , mr , _ = rr , mr , subst (λ zs → Prefix _≡_ (grouped false zs) (shed [] (values rr))) (sym same) (pre (rank nothing (values rr)) refl)
        where
          rr = rs ++ [ (rq q , e′) ]

          same : stampedᴮ rx ≡ taken (values rr)
          same = alike mx mr
            (λ x′ (_ , i) → rq q , _ , ∈-++⁺ʳ rs (here refl) , mono-≼ x′ x (upto i))
            (λ x′ (_ , i) → q , _ , last∈ , mono-back x′ x (upto-last rs mr i))

          pre : ∀ m → rank nothing (values rr) ≡ m → Prefix _≡_ (grouped false (taken (values rr))) (shed [] (values rr))
          pre nothing  r = subst (Prefix _≡_ _) (sym (proj₁ (all-out (values rr) (good mr tt) r))) (closed-prefix false _)
          pre (just _) r = prefix-≡ (sym (but-last (values rr) (good mr tt) r))
      by true cl′ with subst (Over valuesOf X) last≡ cl′
      ... | left , exits with closing x exits
      ...   | z , r , yz , clz , sz with RR.reached yz tt
      ...     | rs , out (nz , .r) , mr , refl = rr , mr , prefix-≡ (trans (cong (grouped true) same) (sym (proj₁ (all-out (values rr) (good mr tt) told))))
        where
          rr = rs ++ [ (z , out (nz , r)) ]

          near : ∀ {q′ b n₁} → X q′ (out (value b)) → (rq q′ , out (n₁ , emit (value b))) ∈ rr → q′ ≼ q
          near {q′} x′ i lt with ≼-split {rq q′} {z} (upto-last rs mr i)
          ... | inj₂ eq = no-value clz (RR.func (subst (λ k → R k (out (emit (value _)))) eq (proj₁ (proj₁ (run-row mr i)))) yz)
          ... | inj₁ qz with left x′ lt (trans (sym (rq-inst q′)) (trans (btw (rq q) (rq q′) z (rq-mono x x′ lt) qz (trans (rq-inst q) (sym sz))) (rq-inst q)))
          ... | ()

          same : stampedᴮ rx ≡ taken (values rr)
          same = alike mx mr
            (λ {q′} x′ (_ , i) → z , _ , ∈-++⁺ʳ rs (here refl) , ≺→≼ {rq q′} {z} (≼-≺-≺ {rq q′} {rq q} {z} (mono-≼ x′ x (upto i)) (after yz clz x sz)))
            (λ x′ (_ , i) → q , _ , last∈ , near x′ i)

          told : rank nothing (values rr) ≡ nothing
          told = trans (cong (rank nothing) (values-++ rs _)) (trans (rank-++ nothing (values rs) _) (after-told (rank nothing (values rs)) clz))
            where
              after-told : ∀ m {r} → Closing r → rank m ((nz , r) ∷ []) ≡ nothing
              after-told m c-over = refl
              after-told m c-done = refl

  ----------------------------------------------------------------------
  -- Both run out

  private
    idle : ∀ (rr : List (Pos × Ev (ℕ × Read A))) → (∀ {t} → t ∈ heard rr → ⊥) → rank nothing (values rr) ≡ nothing
    idle [] _ = refl
    idle ((k , out (n , emit (value a))) ∷ rr) unheard = ⊥-elim (unheard (here refl))
    idle ((k , out (n , emit begin)) ∷ rr)     unheard = idle rr unheard
    idle ((k , out (n , over)) ∷ rr)           unheard = idle rr unheard
    idle ((k , out (n , done)) ∷ rr)           unheard = idle rr unheard
    idle ((k , skip) ∷ rr)                     unheard = idle rr unheard
    idle ((k , end) ∷ rr)                      unheard = idle rr unheard
    idle ((k , pin _) ∷ rr)                    unheard = idle rr unheard

    -- Past the end's telling, nothing is held.
    emptied : ∀ {c m z n rr} → Run (ranked R) c rr → (z , out (n , done)) ∈ rr → (∀ {t} → t ∈ heard rr → proj₁ t ≺ z) → rank m (values rr) ≡ nothing
    emptied {z = z} {rr = _ ∷ rr} (_ ∷ run) (here refl) lt = idle rr λ {t} i → ≺-absurd {z} {proj₁ t} (run-after run (heard⁻ rr i)) (lt i)
    emptied (_∷_ {e = out (n , emit (value a))} _ run) (there i) lt = emptied run i (λ j → lt (there j))
    emptied (_∷_ {e = out (n , emit begin)} _ run)     (there i) lt = emptied run i lt
    emptied (_∷_ {e = out (n , over)} _ run)           (there i) lt = emptied run i lt
    emptied (_∷_ {e = out (n , done)} _ run)           (there i) lt = emptied run i lt
    emptied (_∷_ {e = end} _ run)                      (there i) lt = emptied run i lt
    emptied (_∷_ {e = skip} _ run)                     (there i) lt = emptied run i lt
    emptied (_∷_ {e = pin _} _ run)                    (there i) lt = emptied run i lt

  -- ENDED, BOTH CARRY THE SAME VALUES, all of them released.
  whole : ∀ {rx c rr y} → Met (ranked X) rx → (c , end) ∈ rx → Met (ranked R) rr → (y , end) ∈ rr
        → concat (L.map proj₂ (shed [] (values rr))) ≡ L.map proj₂ (stampedᴮ rx)
  whole {rx} {c} {rr} {y} mx ic mr iy with proj₁ (run-row mx ic) | proj₁ (run-row mr iy)
  ... | xc | yy with at-end xc
  ...   | z , _ , yz , _ , _ , before with RR.rank-at yz tt
  ...     | nz , rkz =
    trans (sym (++-identityʳ _)) (trans (cong (concat (L.map proj₂ (shed [] (values rr))) ++_) (sym (proj₂ (all-out (values rr) (good mr tt) spent))))
      (trans (every [] (values rr)) (cong (L.map proj₂) (sym same))))
    where
      same : stampedᴮ rx ≡ taken (values rr)
      same = alike mx mr (λ x′ _ → y , _ , iy , RR.vis-end (val-in x′) tt yy) (λ x′ _ → c , _ , ic , RX.vis-end x′ tt xc)

      values-before : ∀ {t} → t ∈ heard rr → proj₁ t ≺ z
      values-before i with val-out (proj₁ (proj₁ (run-row mr (heard⁻ rr i))))
      ... | q , x , refl = before x

      spent : rank nothing (values rr) ≡ nothing
      spent = emptied mr (RR.has mr (yz , rkz) tt (RR.vis-end yz tt yy) iy) values-before

  private
    ends-snoc : ∀ {B : Set} {c : Pos} (rs : List (Pos × Ev B)) → Ends (rs ++ [ (c , end) ])
    ends-snoc []       = here refl
    ends-snoc (_ ∷ rs) = there (ends-snoc rs)

  ended : ∀ {rr} → Met (ranked R) rr → Ends rr → Σ _ λ rx → Met (ranked X) rx × Ends rx × concat (L.map proj₂ (shed [] (values rr))) ≡ L.map proj₂ (stampedᴮ rx)
  ended {rr} mr en with ends-row rr en
  ... | y , i with end-out (proj₁ (run-row mr i))
  ...   | c , x with RX.reached x tt
  ...     | rs , end , mx , _ = _ , mx , ends-snoc rs , whole mx (∈-++⁺ʳ rs (here refl)) mr i

  ends : ∀ {rx} → Met (ranked X) rx → Ends rx → Σ _ λ rr → Met (ranked R) rr × Ends rr × concat (L.map proj₂ (shed [] (values rr))) ≡ L.map proj₂ (stampedᴮ rx)
  ends {rx} mx en with ends-row rx en
  ... | c , i with at-end (proj₁ (run-row mx i))
  ...   | _ , y , _ , yy , _ with RR.reached yy tt
  ...     | rs , end , mr , _ = _ , mr , ends-snoc rs , whole mx i mr (∈-++⁺ʳ rs (here refl))
