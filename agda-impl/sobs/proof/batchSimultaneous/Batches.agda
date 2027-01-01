{-# OPTIONS --safe --guardedness #-}

-- THE BATCHER IS THE GROUPING of the elaborated run's values, and ends
-- with it: what it shows is, row for row, what it releases over what it
-- reads (`placed`), each batch in the instant of the row that released it.
module sobs.proof.batchSimultaneous.Batches where

open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; _++_; [_]; concat)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Properties using (∷-injective; ∷-injectiveʳ)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (false)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (,-injective)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Tree using (Obs; ObsOf; scan)
open import denotation.Position using (Pos; root; instant; ix; shutAt; _⊕_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (EmissionSet; Ev; out; skip; end; pin; ⟦_⟧; enter; _≺_)
open import denotation.Laws using (inv-⟦⟧)
open import denotation.Laws.Modulus using (≺→≼; ≼-refl; upto)
open import denotation.Laws.Limit using (at-stage)
open import denotation.Laws.Worlds using (Hots; InvAt)
open import denotation.Read using (Run; []; _∷_)
open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import sobs.proof.batchSimultaneous.Answered using (elab-at)
open import sobs.proof.assembly.Approximants using (module Toward)
open import sobs.proof.batchSimultaneous.BatchList using (shed)
open import library.BatchRows using (scan-src; scan-has; scan-few; module EachRows)
open import sobs.proof.batchSimultaneous.BegunOps using (IsBegin)
open import library.Begun using (Ans; At; found; excused; answer; sooner; module Found)
open import sobs.proof.batchSimultaneous.BatchRun using (Runs; unrank-inj; released; releases; ended; ends)
open import library.CutLimit using (listed)
open import library.EnterFew using (enter-few)
open import sobs.proof.batchSimultaneous.Heard using (Hears; module Hearing)
open import sobs.implementation.InstEmit using (value; begin; IE)
open import library.Layers using (at; at-func; inv-at; pinby-vis; seen-at; vis-end-at; run-row; run-past-end; snoc-view; ends-last; prefix-end; scanRows; eachRows; laneRows; module ScanLayer; module EachLayer)
open import library.InstantRanks using (unrankᴱ; unrank; carry-before; before-rank; rank-of; Ranks; ranks)
open import sobs.proof.assembly.Ranks using (ranks-x)
open import library.MetAtEnd using (visible-unpinned)
open import sobs.proof.assembly.Reaching using (reach-row)
open import library.Stamps using (Met; ranked; Rank; values; Ends)
open import sobs.implementation.Operators using (core)
open import library.Programs using (Fixed; timed)
open import sobs.proof.Relations using (vals; joined; stampedᴮ; Batches; EndsWith; elaborated; batched)
open import sobs.proof.assembly.RootDeep using (ok-core)
open import sobs.implementation.SObs using (module Elaborate)
open import library.Spread using (few-of; few-down)
open import library.Readings using (inst-⊕)

open Elaborate {C = Timeline} ending using (Read; Batching; emit; over; done; bstep; each; reads; elaborate)

------------------------------------------------------------------------
-- What the batcher shows, over what it reads

placedᴸ : ∀ {Y : Set} → Pos → ℕ → ℕ → List Y → List (Pos × Ev (ℕ × Y))
placedᴸ q i n []       = []
placedᴸ q i n (y ∷ ys) = ((q ⊕ [ ix 1 ]) ⊕ [ ix i ] , out (n , y)) ∷ placedᴸ q (suc i) n ys

placed : ∀ {A : Set} → Batching A → List (Pos × Ev (ℕ × Read A)) → List (Pos × Ev (ℕ × IE (List A)))
placed s []                       = []
placed s ((q , out (n , r)) ∷ rr) = placedᴸ q 0 n (proj₂ (bstep s r)) ++ placed (bstep s r) rr
placed s ((q , end) ∷ rr)         = (q , end) ∷ []
placed s ((q , skip) ∷ rr)        = placed s rr
placed s ((q , pin _) ∷ rr)       = placed s rr

unrank-++ : ∀ {A : Set} (xs ys : List (Pos × Ev (ℕ × A))) → unrank (xs ++ ys) ≡ unrank xs ++ unrank ys
unrank-++ []             ys = refl
unrank-++ ((q , e) ∷ xs) ys = cong ((q , unrankᴱ e) ∷_) (unrank-++ xs ys)

unrank-lane : ∀ {Y : Set} q i n (ys : List Y) → unrank (placedᴸ q i n ys) ≡ laneRows q i ys
unrank-lane q i n []       = refl
unrank-lane q i n (y ∷ ys) = cong (_ ∷_) (unrank-lane q (suc i) n ys)

-- Unranked, they are the two layers' rows.
unrank-placed : ∀ {A : Set} (s : Batching A) rr → unrank (placed s rr) ≡ eachRows proj₂ (scanRows bstep s (unrank rr))
unrank-placed s []                       = refl
unrank-placed s ((q , out (n , r)) ∷ rr) =
  trans (unrank-++ (placedᴸ q 0 n (proj₂ (bstep s r))) (placed (bstep s r) rr)) (cong₂ _++_ (unrank-lane q 0 n (proj₂ (bstep s r))) (unrank-placed (bstep s r) rr))
unrank-placed s ((q , end) ∷ rr)         = refl
unrank-placed s ((q , skip) ∷ rr)        = unrank-placed s rr
unrank-placed s ((q , pin _) ∷ rr)       = unrank-placed s rr

-- Stamped, they are the batches released.
placed-shed : ∀ {A : Set} {t : EmissionSet (ℕ × Read A)} {c rr} (s : Batching A) → Run t c rr → stampedᴮ (placed s rr) ≡ shed (proj₁ s) (values rr)
placed-shed s [] = refl
placed-shed s (_∷_ {e = out (n , emit (value a))} _ run) = placed-shed _ run
placed-shed s (_∷_ {e = out (n , emit begin)} _ run)     = placed-shed _ run
placed-shed (vs , p) (_∷_ {e = out (n , over)} _ run) with vs
... | []    = placed-shed _ run
... | _ ∷ _ = cong (_ ∷_) (placed-shed _ run)
placed-shed (vs , p) (_∷_ {e = out (n , done)} _ run) with vs
... | []    = placed-shed _ run
... | _ ∷ _ = cong (_ ∷_) (placed-shed _ run)
placed-shed {t = t} s (_∷_ {e = end} (((x , _) , _) , _) run) with run-past-end {t = t} x run
... | refl = refl
placed-shed s (_∷_ {e = skip}  (_ , () , _) _)
placed-shed s (_∷_ {e = pin _} (_ , () , _) _)

private
  lane-from : ∀ {Y : Set} q i (ys : List Y) {k n n′ y} → (k , out (n′ , y)) ∈ placedᴸ q i n ys → Σ ℕ λ i → k ≡ (q ⊕ [ ix 1 ]) ⊕ [ ix i ] × n′ ≡ n
  lane-from q i (_ ∷ ys) (here refl) = i , refl , refl
  lane-from q i (_ ∷ ys) (there m)   = lane-from q (suc i) ys m

-- A row placed was released by one read, in its lane.
placed-from : ∀ {A : Set} (s : Batching A) rr {k n y} → (k , out (n , y)) ∈ placed s rr → Σ Pos λ q → Σ (Read A) λ r → Σ ℕ λ i → (q , out (n , r)) ∈ rr × k ≡ (q ⊕ [ ix 1 ]) ⊕ [ ix i ]
placed-from s ((q , out (n , r)) ∷ rr) m with ∈-++⁻ (placedᴸ q 0 n (proj₂ (bstep s r))) m
... | inj₂ m′ = let (q′ , r′ , i , m″ , e) = placed-from (bstep s r) rr m′ in q′ , r′ , i , there m″ , e
... | inj₁ m′ with lane-from q 0 (proj₂ (bstep s r)) m′
...   | i , e , refl = q , r , i , here refl , e
placed-from s ((q , end) ∷ rr) (here ())
placed-from s ((q , end) ∷ rr) (there ())
placed-from s ((q , skip) ∷ rr)  m = let (q′ , r , i , m′ , e) = placed-from s rr m in q′ , r , i , there m′ , e
placed-from s ((q , pin _) ∷ rr) m = let (q′ , r , i , m′ , e) = placed-from s rr m in q′ , r , i , there m′ , e

------------------------------------------------------------------------
-- Runs alike but for their ranks

private
  cell : ∀ {A : Set} {q q′ : Pos} (e e′ : Ev (ℕ × A)) → (q , unrankᴱ e) ≡ (q′ , unrankᴱ e′) → (∀ {n a m b} → q ≡ q′ → e ≡ out (n , a) → e′ ≡ out (m , b) → n ≡ m) → (q , e) ≡ (q′ , e′)
  cell e e′ eq f with ,-injective eq
  ... | refl , eq₂ = cong (_ ,_) (unrank-inj e e′ eq₂ (f refl))

rank-prefix : ∀ {A : Set} (xs ys : List (Pos × Ev (ℕ × A))) → Prefix _≡_ (unrank xs) (unrank ys)
            → (∀ {k n m a b} → (k , out (n , a)) ∈ xs → (k , out (m , b)) ∈ ys → n ≡ m) → Prefix _≡_ xs ys
rank-prefix []       ys       _        _ = []
rank-prefix (_ ∷ _)  []       ()       _
rank-prefix ((_ , e) ∷ xs) ((_ , e′) ∷ ys) (eq ∷ p) f = cell e e′ eq (λ { refl refl refl → f (here refl) (here refl) }) ∷ rank-prefix xs ys p (λ i j → f (there i) (there j))

rank-eq : ∀ {A : Set} (xs ys : List (Pos × Ev (ℕ × A))) → unrank xs ≡ unrank ys
        → (∀ {k n m a b} → (k , out (n , a)) ∈ xs → (k , out (m , b)) ∈ ys → n ≡ m) → xs ≡ ys
rank-eq []       []       _  _ = refl
rank-eq []       (_ ∷ _)  () _
rank-eq (_ ∷ _)  []       () _
rank-eq ((_ , e) ∷ xs) ((_ , e′) ∷ ys) eq f = cong₂ _∷_ (cell e e′ (proj₁ (∷-injective eq)) (λ { refl refl refl → f (here refl) (here refl) })) (rank-eq xs ys (∷-injectiveʳ eq) (λ i j → f (there i) (there j)))

stamped-prefix : ∀ {A : Set} {xs ys : List (Pos × Ev (ℕ × IE A))} → Prefix _≡_ xs ys → Prefix _≡_ (stampedᴮ xs) (stampedᴮ ys)
stamped-prefix [] = []
stamped-prefix (_∷_ {a = _ , out (_ , value _)} refl p) = refl ∷ stamped-prefix p
stamped-prefix (_∷_ {a = _ , out (_ , begin)}   refl p) = stamped-prefix p
stamped-prefix (_∷_ {a = _ , skip}              refl p) = stamped-prefix p
stamped-prefix (_∷_ {a = _ , end}               refl p) = stamped-prefix p
stamped-prefix (_∷_ {a = _ , pin _}             refl p) = stamped-prefix p

vals-stamped : ∀ {A : Set} (xs : List (Pos × Ev (ℕ × IE A))) → vals (unrank xs) ≡ L.map proj₂ (stampedᴮ xs)
vals-stamped []                             = refl
vals-stamped ((_ , out (_ , value a)) ∷ xs) = cong (a ∷_) (vals-stamped xs)
vals-stamped ((_ , out (_ , begin)) ∷ xs)   = vals-stamped xs
vals-stamped ((_ , skip) ∷ xs)              = vals-stamped xs
vals-stamped ((_ , end) ∷ xs)               = vals-stamped xs
vals-stamped ((_ , pin _) ∷ xs)             = vals-stamped xs

unrank-ends : ∀ {A : Set} (xs : List (Pos × Ev (ℕ × A))) → Ends xs → Ends (unrank xs)
unrank-ends (_ ∷ _)  (here refl) = here refl
unrank-ends (_ ∷ xs) (there i)   = there (unrank-ends xs i)

ranked-ends : ∀ {A : Set} (xs : List (Pos × Ev (ℕ × A))) → Ends (unrank xs) → Ends xs
ranked-ends ((_ , out _) ∷ xs) (here ())
ranked-ends ((_ , skip) ∷ xs)  (here ())
ranked-ends ((_ , end) ∷ xs)   (here _) = here refl
ranked-ends ((_ , pin _) ∷ xs) (here ())
ranked-ends (_ ∷ xs)           (there i) = there (ranked-ends xs i)

------------------------------------------------------------------------
-- A closed program, read at the root

ranks-at : ∀ {A} (s : Obs Timeline [] A) → Ranks (at s)
ranks-at s = ranks (λ {q} {e} r v → enter-few (⟦ s ⟧ []ᴬ) root {q} {e} r (visible-unpinned v)) (λ {q} → listed s root (tt , λ ()) {q})

runs-at : ∀ {A} (s : Obs Timeline [] A) → Runs (at s)
runs-at s = record
  { func    = at-func s
  ; vis-end = vis-end-at s
  ; rank-at = λ x v → rank-of (listed s root (tt , λ ()) (few-of (⟦ s ⟧ []ᴬ) root x v))
  ; reaches = λ x v → reach s (simulated s) [] (seen-at s x v) v tt
  ; ranks   = ranks-at s
  }

------------------------------------------------------------------------
-- The batcher's two layers, over what it reads

module Layered {A : Set} (read : Obs Timeline [] (Read A)) where
  private
    s₀ : Batching A
    s₀ = [] , []

    Sᵒ : Obs Timeline [] (Batching A)
    Sᵒ = scan bstep s₀ read

    Bᵒ : Obs Timeline [] (IE (List A))
    Bᵒ = each proj₂ Sᵒ

    R = at read
    B = at Bᵒ

    module ER = EachRows proj₂ Sᵒ
    module EL = EachLayer proj₂ (⟦ Sᵒ ⟧ []ᴬ) root (inv-at Sᵒ)
    module SL = ScanLayer bstep s₀ (⟦ read ⟧ []ᴬ) root (at-func read)

  -- A batch has the rank of the row that released it.
  lane-rank : ∀ {q r n m} i → R q (out r) → Rank R q n → Rank B ((q ⊕ [ ix 1 ]) ⊕ [ ix i ]) m → n ≡ m
  lane-rank {q} i x rk rk′ = before-rank {t = R} {t′ = B} {q = q} {k} (carry-before {t = R} {B} {q} {k} into (sym same)) (carry-before {t = B} {R} {k} {q} from same) rk rk′
    where
      k = (q ⊕ [ ix 1 ]) ⊕ [ ix i ]

      same : instant k ≡ instant q
      same = trans (inst-⊕ (q ⊕ [ ix 1 ]) [ ix i ]) (inst-⊕ q [ ix 1 ])

      into : ∀ {k₀ e} → R k₀ e → k₀ ≺ q → Σ Pos λ k′ → Σ (Ev (IE (List A))) λ e′ → B k′ e′ × instant k′ ≡ instant k₀
      into {k₀} y lt with ER.own (proj₂ (scan-has bstep s₀ read y)) (scan-few bstep s₀ read (few-down {v = k₀} {q} (≺→≼ {k₀} {q} lt) (few-of (⟦ read ⟧ []ᴬ) root x tt)))
      ... | k′ , e′ , z , ys , refl = k′ , e′ , z , inst-⊕ k₀ ys

      from : ∀ {k₀ e} → B k₀ e → k₀ ≺ k → Σ Pos λ k′ → Σ (Ev (Read A)) λ e′ → R k′ e′ × instant k′ ≡ instant k₀
      from z _ with ER.home z
      ... | q₀ , _ , y , ys , refl with scan-src bstep s₀ read y
      ...   | e′ , w = q₀ , e′ , w , sym (inst-⊕ q₀ ys)

  private
    ranks-agree : ∀ {rs rr} → Met (ranked B) rs → Met (ranked R) rr → ∀ {k n m a b} → (k , out (n , a)) ∈ rs → (k , out (m , b)) ∈ placed s₀ rr → n ≡ m
    ranks-agree {rs} {rr} mb mr i j with placed-from s₀ rr j
    ... | q , r , l , i′ , refl with proj₁ (run-row mb i) | proj₁ (run-row mr i′)
    ...   | _ , rk | x , rk′ = sym (lane-rank l x rk′ rk)

  -- What the batcher shows is placed over a run read.
  down : ∀ {rs} → Met (ranked B) rs → rs ≡ [] ⊎ Σ _ λ rr → Met (ranked R) rr × Prefix _≡_ rs (placed s₀ rr) × (Ends rs → rs ≡ placed s₀ rr × Ends rr)
  down {rs} m with proj₂ (ranks-at Bᵒ) m
  ... | mB with snoc-view (unrank rs)
  ...   | inj₁ e = inj₁ (none rs e)
    where
      none : ∀ (rs : List (Pos × Ev (ℕ × IE (List A)))) → unrank rs ≡ [] → rs ≡ []
      none [] _ = refl
      none (_ ∷ _) ()
  ...   | inj₂ (ys , (k , e) , eq) with subst (Met B) eq mB
  ...     | mB′ with run-row mB′ (∈-++⁺ʳ ys (here refl))
  ...       | kB , vi with EL.vis kB vi
  ...         | q , v with EL.vis-anc v
  ...           | eq₀ , x₀ , vi₀ with reach Sᵒ (simulated Sᵒ) [] (EL.seenS x₀ vi₀) vi₀ tt
  ...             | rs″ , mS with EL.found (at-func Bᵒ) mB′ v rs″ mS | SL.out-go SL.none mS
  ...               | rs′ , mE , longer , _ , laid | rx , mR , _ , en , laid′ with proj₁ (ranks-at read) mR
  ...                 | rr , mr , refl = inj₂ (rr , mr , rank-prefix rs (placed s₀ rr) (subst (Prefix _≡_ (unrank rs)) at-rows (subst (λ w → Prefix _≡_ w rs′) (sym eq) longer)) (ranks-agree m mr) , ended′)
    where
      at-rows : rs′ ≡ unrank (placed s₀ rr)
      at-rows = trans laid (trans (cong (eachRows proj₂) laid′) (sym (unrank-placed s₀ rr)))

      ended′ : Ends rs → rs ≡ placed s₀ rr × Ends rr
      ended′ en′ = rank-eq rs (placed s₀ rr) (trans eq (trans (prefix-end mE longer enᴮ) at-rows)) (ranks-agree m mr) , ranked-ends rr (en (ends-src (ends-last ys mB′ enᴮ) v))
        where
          enᴮ : Ends (ys ++ [ (k , e) ])
          enᴮ = subst Ends eq (unrank-ends rs en′)

          snoc-ends : ∀ {X : Set} (zs : List (Pos × Ev X)) {c} → Ends (zs ++ [ (c , end) ])
          snoc-ends []       = here refl
          snoc-ends (_ ∷ zs) = there (snoc-ends zs)

          ends-src : e ≡ end → EL.Vis k q e → Ends (rs″ ++ [ (q , eq₀) ])
          ends-src refl v with at-func Sᵒ x₀ (EL.vend-src v)
          ... | refl = snoc-ends rs″

  -- And what is placed over a run read is shown.
  up : ∀ {rr} → Met (ranked R) rr → Σ _ λ rs → Met (ranked B) rs × rs ≡ placed s₀ rr × (Ends rr → Ends rs)
  up {rr} mr with SL.in-go SL.none (proj₂ (ranks-at read) mr)
  ... | sc , mS , _ , en , laid with EL.Over.each-go sc mS (λ i → i) (λ _ → (λ _ → tt) , (λ _ → tt)) mS
  ...   | rs₀ , mE , _ , en′ , laid′ , _ with proj₁ (ranks-at Bᵒ) mE
  ...     | rs , mb , refl = rs , mb , rank-eq rs (placed s₀ rr) (trans laid′ (trans (cong (eachRows proj₂) laid) (sym (unrank-placed s₀ rr)))) (ranks-agree mb mr) ,
                             λ i → ranked-ends rs (en′ (en (unrank-ends rr i)))

  --------------------------------------------------------------------
  -- Over a run worth its reading

  module _ {X : EmissionSet (IE A)} (h : Hears X R) (RX : Runs X) where
    private RR = runs-at read

    batches-of : Batches B X
    batches-of = sound , complete
      where
        sound : ∀ {rs} → Met (ranked B) rs → _
        sound m with down m
        ... | inj₁ refl = [] , false , [] , tt , []
        ... | inj₂ (rr , mr , p , _) with released h RX RR mr
        ...   | rx , ov , mx , st , e = rx , ov , mx , st , subst (Prefix _≡_ _) (trans (placed-shed s₀ mr) e) (stamped-prefix p)

        complete : ∀ {rx ov} → Met (ranked X) rx → _ → _
        complete {rx} {ov} mx cl with releases h RX RR {ov = ov} mx cl
        ... | rr , mr , p with up mr
        ...   | rs , mb , e , _ = rs , mb , subst (Prefix _≡_ _) (sym (trans (cong stampedᴮ e) (placed-shed s₀ mr))) p

    ends-of : EndsWith B X
    ends-of = out′ , into
      where
        joined-shed : ∀ {rs rr} → Met (ranked R) rr → rs ≡ placed s₀ rr → joined (unrank rs) ≡ concat (L.map proj₂ (shed [] (values rr)))
        joined-shed {rs} mr e = cong concat (trans (vals-stamped rs) (cong (L.map proj₂) (trans (cong stampedᴮ e) (placed-shed s₀ mr))))

        out′ : ∀ {rs} → Met B rs → Ends rs → _
        out′ mB en with proj₁ (ranks-at Bᵒ) mB
        ... | rs , m , refl with down m
        out′ mB () | .[] , m , refl | inj₁ refl
        out′ mB en | rs , m , refl | inj₂ (rr , mr , _ , f) with f (ranked-ends rs en)
        ...   | e , enr with ended h RX RR mr enr
        ...     | rx , mx , enx , eqv = unrank rx , proj₂ (Runs.ranks RX) mx , unrank-ends rx enx , trans (joined-shed mr e) (trans eqv (sym (vals-stamped rx)))

        into : ∀ {rx} → Met X rx → Ends rx → _
        into mX en with proj₁ (Runs.ranks RX) mX
        ... | rx , mx , refl with ends h RX RR mx (ranked-ends rx en)
        ...   | rr , mr , enr , eqv with up mr
        ...     | rs , mb , e , enb = unrank rs , proj₂ (ranks-at Bᵒ) mb , unrank-ends rs (enb enr) , trans (vals-stamped rx) (trans (sym eqv) (sym (joined-shed mr e)))

------------------------------------------------------------------------
-- The elaborated run, batched

-- Read where a batcher reads it, nobody else to answer.
begun-core : ∀ {B A} (o : ObsOf B Fixed [] A) {u} → core ≺ shutAt u → Ans (λ _ → ⊥) IsBegin u (enter (⟦ elaborate (timed o) ⟧ []ᴬ) core)
begun-core o {u} lt .Ans.answers {y} x v a k = at-stage (T.down x v) λ m ag →
    elab-at m o (λ i → i) []ᴬ (λ ()) {C = λ _ → ⊥} (tt , λ ()) (record { runs = λ () }) .At.reads lt .Ans.answers (proj₁ (upto ag (≼-refl {y})) x) v a λ
      { (excused ()) ; (answer r) → k (answer (found (proj₂ (upto ag (≺→≼ {r .Found.at} {y} (sooner r a))) (r .Found.row)) (r .Found.is) (r .Found.from) (r .Found.to))) }
  where module T = Toward (elaborate (timed o)) core ok-core

module _ {B : Set} {A : Set} (o : ObsOf B Fixed [] A) where
  private
    opaque
      inv : InvAt (Hots []ᴬ) core (elaborated o)
      inv = inv-⟦⟧ (elaborate (timed o)) []ᴬ (λ ()) core (tt , λ ())

    runs : Runs (elaborated o)
    runs = record
      { func    = InvAt.func inv
      ; vis-end = λ x v y cq → pinby-vis v (InvAt.quiet inv y x cq)
      ; rank-at = λ x v → rank-of (listed (elaborate (timed o)) core (tt , λ ()) (few-of (⟦ elaborate (timed o) ⟧ []ᴬ) core x v))
      ; reaches = reach-row o
      ; ranks   = ranks-x o
      }

    module HR = Hearing (elaborate (timed o)) inv (begun-core o) (λ {q} → listed (elaborate (timed o)) core (tt , λ ()) {q})

  batches : Batches (batched o) (elaborated o)
  batches = Layered.batches-of (reads (elaborate (timed o))) HR.hears runs

  batcher-ends : EndsWith (batched o) (elaborated o)
  batcher-ends = Layered.ends-of (reads (elaborate (timed o))) HR.hears runs
