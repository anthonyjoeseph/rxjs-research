{-# OPTIONS --safe --guardedness #-}

-- AN ELABORATED PROGRAM ENDS NO LANE: none of its rows shows a
-- `laneDone`, wherever none of the hots it reads does (`elab-undone`).
-- A lane's frame sends one, and only the flatMap's scan reads it, which
-- sends values and routes alone (`react-u`); every other former passes
-- on what it reads, or sends routes.  Proved once, over any evaluator
-- its formers' equations hold of (`Over`); a `defer` alone reads its
-- evaluator's own way, and the meaning's, a limit, holds what some
-- approximant holds.
module simultaneous.ElabUndone where

open import Data.Bool using (Bool; true; false; T; if_then_else_; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
import Data.List as L
open import Data.List using (List; []; _∷_; [_]; replicate)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (lookup) renaming (_∷_ to _∷ᴬ_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊓_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; trans; cong)
open import Relation.Nullary using (does)

open import Tree using (Obs; Later; mergeᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; Den; hot; Proper; DenEnv; enter; module DeferT; approx; ⟦_⟧; from)
open import denotation.Laws.Cut using (capprox; capprox-is)
open import denotation.Laws.Reads using (Eval; Reads; approx-reads; sem-reads; capprox-reads; row-is)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; over; stop; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed)
open import simultaneous.SObs using (lone; ext; Tag; val; cdone; tick; Flat; isZero; module Elaborate)
open import simultaneous.EvalRows using (module EvalRows)
open import simultaneous.DenRows using (hot-out)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; E; AIE; Routes; elab; srcLane; laneSrc; annotate; undone; joins;
  joinStep; annStep; tell; render; phase; passes; mapIE; scanIE; combined; react; onMark; cut; unpark; arrive; ended; burstOver;
  left; begun; stopped; overed; share; setAt; concatˢ; elabˡ; marked; closer; laneˢ; each; Out; Input; going; fed; bump)

------------------------------------------------------------------------
-- What ends no lane

-- A lane's tell ends a lane just where its emit does.
tell-undone : ∀ {X} r (e : IE X) → undone (tell r e) ≡ undone e
tell-undone r (instEmit (value _) _)        = refl
tell-undone r (instEmit (mark (laneDone _)) _) = refl
tell-undone r (instEmit (mark begin) _)      = refl
tell-undone r (instEmit (mark over) _)       = refl
tell-undone r (instEmit (mark stop) _)       = refl
tell-undone r (instEmit (mark outerOpen) _)  = refl
tell-undone r (instEmit (mark outerClose) _) = refl
tell-undone r (instEmit (mark laneStart) _)  = refl
tell-undone r (instEmit (mark burstEnd) _)   = refl
tell-undone r (instEmit (mark outerDone) _)  = refl
tell-undone r (instEmit (mark subscribed) _) = refl
tell-undone r (instEmit (mark completed) _)  = refl

-- What a lane tells that ends no lane is what it read.
tell-back : ∀ {X} r (e : IE X) {a} → tell r e ≡ a → T (undone a) → e ≡ a
tell-back r (instEmit (mark (laneDone _)) _) refl ()
tell-back r (instEmit (value _) _)        q _ = q
tell-back r (instEmit (mark begin) _)      q _ = q
tell-back r (instEmit (mark over) _)       q _ = q
tell-back r (instEmit (mark stop) _)       q _ = q
tell-back r (instEmit (mark outerOpen) _)  q _ = q
tell-back r (instEmit (mark outerClose) _) q _ = q
tell-back r (instEmit (mark laneStart) _)  q _ = q
tell-back r (instEmit (mark burstEnd) _)   q _ = q
tell-back r (instEmit (mark outerDone) _)  q _ = q
tell-back r (instEmit (mark subscribed) _) q _ = q
tell-back r (instEmit (mark completed) _)  q _ = q

-- A told `laneDone` carries its lane's routes.
tell-done : ∀ {X} r (e : IE X) {kd n} → tell r e ≡ instEmit (mark (laneDone kd)) n → kd ≡ proj₂ r
tell-done r (instEmit (mark (laneDone _)) _) refl = refl
tell-done r (instEmit (value _) _)        ()
tell-done r (instEmit (mark begin) _)      ()
tell-done r (instEmit (mark over) _)       ()
tell-done r (instEmit (mark stop) _)       ()
tell-done r (instEmit (mark outerOpen) _)  ()
tell-done r (instEmit (mark outerClose) _) ()
tell-done r (instEmit (mark laneStart) _)  ()
tell-done r (instEmit (mark burstEnd) _)   ()
tell-done r (instEmit (mark outerDone) _)  ()
tell-done r (instEmit (mark subscribed) _) ()
tell-done r (instEmit (mark completed) _)  ()

-- No row of `d` ends a lane.
Undone : ∀ {X} → Den (IE X) → Set
Undone d = ∀ p {k y} → enter d p k (out y) → T (undone y)

-- No annotated row of `d` ends a lane.
AUndone : ∀ {X} → Den (AIE X) → Set
AUndone d = ∀ p {k r y} → enter d p k (out (r , just y)) → T (undone y)

-- No hot a program reads ends a lane.
EnvU : ∀ {Γ Δ} → (∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → DenEnv Δ → Set₁
EnvU {Γ} ρ env = ∀ {X} (i : X ∈ Γ) → AUndone (lookup env (ρ (∈-map⁺ AIE i)))

env-ext : ∀ {Γ Δ A} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {h : Den (AIE A)}
        → AUndone h → EnvU ρ env → EnvU {A ∷ Γ} (ext ρ) (h ∷ᴬ env)
env-ext uh eu (here refl) = uh
env-ext uh eu (there i)   = eu i

------------------------------------------------------------------------
-- Lists sent

-- What the flatMap's scan and a reader send satisfy `P`, wherever `P`
-- holds of every route, value and completion: each sends routes, or an
-- emit it read.
module Sent {B : Set} (P : IE B → Set)
  (p-begin : ∀ n → P (instEmit (mark begin) n)) (p-stop : ∀ n → P (instEmit (mark stop) n))
  (p-over : ∀ n → P (instEmit (mark over) n)) (p-value : ∀ v n → P (instEmit (value v) n))
  (p-done : ∀ n → P (instEmit (mark completed) n)) where

  -- A list each of whose emits satisfies `P`.
  Sends : List (IE B) → Set
  Sends xs = ∀ {y} → y ∈ xs → P y

  sd-[] : Sends []
  sd-[] ()

  sd-one : ∀ {y} → P y → Sends (y ∷ [])
  sd-one u (here refl) = u
  sd-one u (there ())

  sd-rep : ∀ k {y} → P y → Sends (replicate k y)
  sd-rep (suc k) u (here refl) = u
  sd-rep (suc k) u (there i)   = sd-rep k u i

  cut-u : ∀ k n s → Sends (proj₂ (cut k n s))
  cut-u k n s with Flat.spent s | Elaborate.anyHolds {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone (Flat.at s) (Flat.live s)
  ... | true  | _     = sd-[]
  ... | false | true  = sd-[]
  ... | false | false = sd-rep k (p-stop n)

  unpark-u : ∀ n s → Sends (proj₂ (unpark n s))
  unpark-u n s with Elaborate.anyHolds {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone (Flat.at s) (Flat.live s)
  ... | true  = sd-[]
  ... | false = sd-rep (Flat.parked s) (p-stop n)

  arrive-u : ∀ op n s → Sends (proj₂ (arrive op n s))
  arrive-u (mergeᶠ (just _)) n s = sd-[]
  arrive-u (mergeᶠ nothing)  n s = sd-[]
  arrive-u Tree.switchᶠ      n s = cut-u (Flat.lanes s) n (record s { active = 0 ; lanes = 0 })
  arrive-u Tree.exhaustᶠ     n s = sd-[]

  ended-u : ∀ k n s → Sends (proj₂ (ended k n s))
  ended-u k n s with isZero (Flat.queue s)
  ... | false = sd-[]
  ... | true with Flat.finished s ∧ isZero (Flat.active s)
  ...   | true  = sd-[]
  ...   | false = cut-u (k + Flat.held s) n (record s { held = 0 })

  burstOver-u : ∀ b n s → Sends (proj₂ (burstOver b n s))
  burstOver-u true  n s = sd-[]
  burstOver-u false n s = cut-u (Flat.held s) n (record s { held = 0 })

  left-u : ∀ n s → Sends (proj₂ (left n s))
  left-u n s with isZero (Flat.active s) ∧ isZero (Flat.queue s)
  ... | true  = sd-[]
  ... | false = cut-u (Flat.outer s) n (record s { outer = 0 })

  begun-u : ∀ b n s → Sends (proj₂ (begun b n s))
  begun-u b n s with does (n ≟ᵖ Flat.at s) ∧ Flat.spent s
  ... | true  = sd-[]
  ... | false = sd-one (p-begin n)

  stopped-u : ∀ b n s k → Sends (proj₂ (stopped b n s k))
  stopped-u b n s zero    = sd-[]
  stopped-u b n s (suc _) = cut-u 1 n (bump b (_∸ 1) s)

  overed-u : ∀ n s → Sends (proj₂ (overed n s))
  overed-u n s with Flat.spent s
  ... | true  = sd-[]
  ... | false = sd-one (p-over n)

  -- A mark the scan reads is sent on only as a subscribe or completion.
  onMark-u : ∀ op b s m n → (m ≡ subscribed → P (instEmit (mark m) n)) → Sends (proj₂ (onMark op b s m n))
  onMark-u op b s begin      n _ = begun-u b n s
  onMark-u op b s stop       n _ = stopped-u b n s (if Flat.spent s then 0 else share b s)
  onMark-u op b s over       n _ = overed-u n s
  onMark-u op b s outerOpen  n _ = arrive-u op n s
  onMark-u op b s outerClose n _ = sd-[]
  onMark-u op b s laneStart  n _ = sd-[]
  onMark-u op b s (laneDone k) n _ =
    ended-u (k ⊓ Flat.lanes s) n
      (record s { active = Flat.active s ∸ 1 ; lanes = Flat.lanes s ∸ k ; dead = true })
  onMark-u op b s burstEnd   n _ = burstOver-u (isZero (Flat.held s) Data.Bool.∨ Flat.dead s) n s
  onMark-u op b s outerDone  n _ = left-u n (record s { finished = true })
  onMark-u op b s subscribed n u = sd-one (u refl)
  onMark-u op b s completed  n _ = sd-one (p-done n)

  -- THE SCAN SENDS A VALUE, ROUTES, OR A SUBSCRIBE IT READ.
  react-sends : ∀ op (st : Out B) inp → (∀ {br m n} → inp ≡ just (inj₁ (br , instEmit (mark m) n)) → m ≡ subscribed → P (instEmit (mark m) n))
              → Sends (proj₂ (react op st inp))
  react-sends op (s , _) (just (inj₁ (br , instEmit (value v) nm))) _ (here refl) = p-value v nm
  react-sends op (s , _) (just (inj₁ (br , instEmit (value v) nm))) _ (there ())
  react-sends op (s , _) (just (inj₁ (br , instEmit (mark m) nm))) u i = onMark-u op br s m nm (u refl) i
  react-sends op (s , _) (just (inj₂ (ix′ , r))) _ i = unpark-u root (record s { live = setAt ix′ r (Flat.live s) }) i
  react-sends op (s , _) nothing _ ()

  joins-u : (r : Routes) (e : IE B) → Sends (joins r e)
  joins-u (m , k) (instEmit (value _) _) i = sd-rep k (p-begin m) i
  joins-u (m , k) (instEmit (mark begin) n) i with does (n ≟ᵖ m)
  ... | true  = sd-rep k (p-begin m) i
  joins-u (m , k) (instEmit (mark begin) n) () | false
  joins-u (m , k) (instEmit (mark over) _)       i = sd-rep k (p-begin m) i
  joins-u (m , k) (instEmit (mark stop) _)       i = sd-rep k (p-begin m) i
  joins-u (m , k) (instEmit (mark outerOpen) _)  i = sd-rep k (p-begin m) i
  joins-u (m , k) (instEmit (mark outerClose) _) i = sd-rep k (p-begin m) i
  joins-u (m , k) (instEmit (mark laneStart) _)  i = sd-rep k (p-begin m) i
  joins-u (m , k) (instEmit (mark (laneDone _)) _)   i = sd-rep k (p-begin m) i
  joins-u (m , k) (instEmit (mark burstEnd) _)   i = sd-rep k (p-begin m) i
  joins-u (m , k) (instEmit (mark outerDone) _)  i = sd-rep k (p-begin m) i
  joins-u (m , k) (instEmit (mark subscribed) _) i = sd-rep k (p-begin m) i
  joins-u (m , k) (instEmit (mark completed) _)  i = sd-rep k (p-begin m) i

  -- A reader's step sends routes, or the emit it met.
  join-u : ∀ (β : Bool × (List (IE B) × List (IE B))) (a : AIE B) (b : Bool) {y}
         → y ∈ (if b then proj₁ (proj₂ (joinStep β a)) else proj₂ (proj₂ (joinStep β a))) → P y ⊎ proj₂ a ≡ just y
  join-u (true , _)  (r , just e) true  i = inj₁ (joins-u r e i)
  join-u (true , _)  (r , just e) false (here refl) = inj₂ refl
  join-u (true , _)  (r , just e) false (there ())
  join-u (true , _)  ((m , k) , nothing) true i = inj₁ (sd-rep k (p-begin m) i)
  join-u (true , _)  ((m , k) , nothing) false ()
  join-u (false , _) (r , just e) true ()
  join-u (false , _) (r , just e) false (here refl) = inj₂ refl
  join-u (false , _) (r , just e) false (there ())
  join-u (false , _) (r , nothing) true ()
  join-u (false , _) (r , nothing) false ()

-- Ending no lane.
module U {B : Set} = Sent {B} (λ y → T (undone y)) (λ _ → tt) (λ _ → tt) (λ _ → tt) (λ _ _ → tt) (λ _ → tt)

-- A subscribe ends no lane.
u-sub : ∀ {B} {inp : Maybe (Input B)} {br m n} → inp ≡ just (inj₁ (br , instEmit (mark m) n)) → m ≡ subscribed → T (undone {B} (instEmit (mark m) n))
u-sub _ refl = tt

-- A mark ends no lane at any type, or at every one.
mark-u : ∀ {A B} m n → T (undone {A} (instEmit (mark m) n)) → T (undone {B} (instEmit (mark m) n))
mark-u begin      _ u = u
mark-u over       _ u = u
mark-u stop       _ u = u
mark-u outerOpen  _ u = u
mark-u outerClose _ u = u
mark-u laneStart  _ u = u
mark-u (laneDone _) _ ()
mark-u burstEnd   _ u = u
mark-u outerDone  _ u = u
mark-u subscribed _ u = u
mark-u completed  _ u = u

mapIE-u : ∀ {A B} (f : A → B) (x : IE A) → T (undone x) → T (undone (mapIE f x))
mapIE-u f (instEmit (value _) _) u = tt
mapIE-u f (instEmit (mark m) n)  u = mark-u m n u

scanIE-u : ∀ {A B} (f : B → A → B) (st : B × IE B) (x : IE A) → T (undone x) → T (undone (proj₂ (scanIE f st x)))
scanIE-u f st (instEmit (value _) _) u = tt
scanIE-u f st (instEmit (mark m) n)  u = mark-u m n u

-- An annotated step shows the emit it met.
ann-step : ∀ {A} (st : Routes × AIE A) (a : Maybe (IE A)) {r y} → (r , just y) ≡ proj₂ (annStep st a) → a ≡ just y
ann-step st (just e) refl = refl
ann-step st nothing ()

------------------------------------------------------------------------
-- One layer

-- A binder's hot ends no lane where its annotated source ends none.
hot-u : ∀ {X} (d : Den (AIE X)) {q} → AUndone d → AUndone (hot (Proper (enter d q)))
hot-u d u z r = let (_ , (x , _) , _) = hot-out {t = Proper (enter d _)} r in u _ x

-- An annotated source's first state.
z₀ : ∀ {A} → Routes × AIE A
z₀ = (root , 0) , ((root , 0) , nothing)

------------------------------------------------------------------------
-- The elaboration, under any evaluator

module Over (𝓔 : Eval) (R : Reads 𝓔) where
  open EvalRows 𝓔 R

  -- A cold's steps send values and routes.
  render-u : ∀ {Δ A} (x : Bool × Tag A) (env : DenEnv Δ) → Undone (𝓔 (render x) env)
  render-u (false , val a) env p r with of-r _ env r
  ... | here refl = tt
  ... | there ()
  render-u (true , val a) env p r with merge-r _ _ env p r
  ... | q , m , _ , l , _ with of-r (instEmit (mark begin) m ∷ instEmit (value a) m ∷ instEmit (mark over) m ∷ []) env l
  ...   | here refl                 = tt
  ...   | there (here refl)         = tt
  ...   | there (there (here refl)) = tt
  ...   | there (there (there ()))
  render-u (true , cdone) env p r with map-r _ _ env p r
  ... | _ , _ , refl = tt
  render-u (false , cdone) env p r = ⊥-elim (empty-r env r)
  render-u (false , tick)  env p r = ⊥-elim (empty-r env r)
  render-u (true , tick)   env p r = ⊥-elim (empty-r env r)

  -- The flatMap's scan sends values and routes, whatever it reads.
  comb-u : ∀ {Δ A B} op (tk : E (IE B ∷ IE B ∷ IE A ∷ Δ) (ℕ × Routes)) (env : DenEnv (IE B ∷ IE B ∷ IE A ∷ Δ)) → Undone (𝓔 (combined op tk) env)
  comb-u op tk env p r with merge-r _ _ env p r
  ... | _ , x , dx , l , _ with scan-r _ _ _ env p dx
  ...   | st , inp , _ , eq = U.react-sends op st inp u-sub (subst (λ w → _ ∈ proj₂ w) eq (of-r _ env l))

  connH : ∀ {Δ A B} (s : E Δ A) (b : E (A ∷ Δ) (IE B)) (env : DenEnv Δ)
        → (∀ q → Undone (𝓔 b (hot (Proper (enter (𝓔 s env) q)) ∷ᴬ env))) → Undone (𝓔 (connect s b) env)
  connH s b env h p r = h _ _ (conn-r s b env p r)

  -- Four connects show their innermost body's rows.
  conn⁴ : ∀ {Δ X₁ X₂ X₃ X₄ B} (o : E Δ (IE B)) (s₁ : E Δ X₁) (s₂ : E (X₁ ∷ Δ) X₂) (s₃ : E (X₂ ∷ X₁ ∷ Δ) X₃) (s₄ : E (X₃ ∷ X₂ ∷ X₁ ∷ Δ) X₄)
          (k : E (X₄ ∷ X₃ ∷ X₂ ∷ X₁ ∷ Δ) (IE B)) (env : DenEnv Δ) → o ≡ connect s₁ (connect s₂ (connect s₃ (connect s₄ k)))
        → (∀ e → Undone (𝓔 k e)) → Undone (𝓔 o env)
  conn⁴ o s₁ s₂ s₃ s₄ k env refl h = connH s₁ _ env λ _ → connH s₂ _ _ λ _ → connH s₃ _ _ λ _ → connH s₄ k _ λ _ → h _

  -- An annotated source shows the source's emits: what holds of each of
  -- the source's emits holds of each the annotation shows.
  ann-p : ∀ {Δ A} (P : IE A → Set) (s : E Δ (IE A)) (env : DenEnv Δ) → (∀ p {k y} → enter (𝓔 s env) p k (out y) → P y)
        → ∀ p {k r y} → enter (𝓔 (annotate s) env) p k (out (r , just y)) → P y
  ann-p P s env us p {y = y} rw with map-r proj₂ _ env p rw
  ... | x , sx , eq with scan-r annStep z₀ _ env p sx
  ...   | st , a , ca , eq′ with ann-step st a (trans eq (cong proj₂ eq′))
  ...     | refl with cat-r _ _ _ (conn-r _ _ env p ca)
  ...       | inj₂ (_ , l) with of-r _ _ l
  ...         | here ()
  ...         | there ()
  ann-p P s env us p {y = y} rw | x , sx , eq | st , a , ca , eq′ | refl | inj₁ l with hot-out {b = just y} (cd-r _ _ _ l)
  ... | _ , (σx , _) , _ , _ with map-r just s env _ σx
  ...   | _ , sy , refl = us _ sy

  ann-u : ∀ {Δ A} (s : E Δ (IE A)) (env : DenEnv Δ) → Undone (𝓔 s env) → AUndone (𝓔 (annotate s) env)
  ann-u = ann-p (λ y → T (undone y))

  -- A program's elaboration ends no lane where a `defer`'s does not.
  elab-u : (∀ {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (l : Later Timeline Γ A) (env : DenEnv Δ) → EnvU ρ env → Undone (𝓔 (elab ρ (defer l)) env))
         → ∀ {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (o : Obs Timeline Γ A) (env : DenEnv Δ) → EnvU ρ env → Undone (𝓔 (elab ρ o) env)
  elab-u D ρ (cold c) env eu p r with merge-r _ _ env p r
  ... | _ , x , _ , l , _ = render-u x env _ l
  elab-u D ρ empty env eu p r = ⊥-elim (empty-r env r)
  elab-u D ρ (of xs) env eu p r with ∈-map⁻ _ (of-r _ env r)
  ... | _ , _ , refl = tt
  elab-u D ρ (map f s) env eu p r with map-r (mapIE f) _ env p r
  ... | x , sx , refl = mapIE-u f x (elab-u D ρ s env eu p sx)
  elab-u D ρ (scan f z s) env eu p r with map-r proj₂ _ env p r
  ... | _ , sx , refl with scan-r (scanIE f) (z , marked begin) _ env p sx
  ...   | st , x , dx , refl = scanIE-u f st x (elab-u D ρ s env eu p dx)
  elab-u D ρ (takeWhile i keep s) env eu p r =
    let (_ , sx) = take-r i (passes keep) _ env p r in elab-u D ρ s env eu p sx
  elab-u D ρ (flatMap op f s) env eu = conn⁴ (elab _ (flatMap op f s)) _ _ _ _ _ env refl λ e → comb-u op _ e
  elab-u D ρ (connect s b) env eu = connH (annotate (elab ρ s)) (elab (ext ρ) b) env λ q →
    elab-u D (ext ρ) b _ (env-ext (hot-u (𝓔 (annotate (elab ρ s)) env) (ann-u (elab ρ s) env (elab-u D ρ s env eu))) eu)
  elab-u D ρ (connected i) env eu p r with merge-r _ _ env p r
  ... | _ , x , dx , l₁ , _ with merge-r _ _ env _ l₁
  ...   | _ , b , _ , l₂ , _ with scan-r joinStep (true , ([] , [])) _ env p dx
  ...     | st , a , da , refl with U.join-u st a b (of-r _ env l₂)
  ...       | inj₁ u = u
  ...       | inj₂ e = eu i p (subst (λ m → enter (lookup env (ρ (∈-map⁺ AIE i))) p _ (out (proj₁ a , m))) e (cd-r _ env p da))
  elab-u D ρ (defer l) env eu = D ρ l env eu

------------------------------------------------------------------------
-- The cuts, the approximants and the meaning

ann-u : ∀ N n {Δ A} (s : E Δ (IE A)) (env : DenEnv Δ) → Undone (capprox N n s env) → AUndone (capprox N n (annotate s) env)
ann-u N n = Over.ann-u (capprox N n) (capprox-reads N n)

-- A cut `defer`'s value: none unreached, its body's reached.
defer-none : ∀ N {Γ A} (l : Later Timeline Γ A) (env : DenEnv Γ) p {k y} → enter (capprox N zero (defer l) env) p k (out y) → ⊥
defer-none N l env p r with row-is (capprox-is N zero (defer l) env) r
... | ((() , _) , _)

defer-late : ∀ N n {Γ A} (l : Later Timeline Γ A) (env : DenEnv Γ) p {k y} → enter (capprox N (suc n) (defer l) env) p k (out y)
           → enter (capprox N n (Later.force l) env) (p ⊕ [ ix 1 ]) k (out y)
defer-late N n l env p r with row-is (capprox-is N (suc n) (defer l) env) r
... | (DeferT.body x , _) = x

opaque
  elab-undone : ∀ N n {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (o : Obs Timeline Γ A) (env : DenEnv Δ) → EnvU ρ env
              → Undone (capprox N n (elab ρ o) env)
  elab-undone N zero    = Over.elab-u (capprox N zero) (capprox-reads N zero) λ ρ l env eu p r → ⊥-elim (defer-none N (elabˡ ρ l) env p r)
  elab-undone N (suc n) = Over.elab-u (capprox N (suc n)) (capprox-reads N (suc n))
    λ ρ l env eu p r → elab-undone N n ρ (Later.force l) env eu _ (defer-late N n (elabˡ ρ l) env p r)

elab-undoneᵃ : ∀ n {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (o : Obs Timeline Γ A) (env : DenEnv Δ) → EnvU ρ env
             → Undone (approx n (elab ρ o) env)
elab-undoneᵃ zero    = Over.elab-u (approx zero) (approx-reads zero) λ { ρ l env eu p (() , _) }
elab-undoneᵃ (suc n) = Over.elab-u (approx (suc n)) (approx-reads (suc n))
  λ { ρ l env eu p (DeferT.body r , _) → elab-undoneᵃ n ρ (Later.force l) env eu _ r }

elab-undone⟦⟧ : ∀ {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (o : Obs Timeline Γ A) (env : DenEnv Δ) → EnvU ρ env
              → Undone (⟦ elab ρ o ⟧ env)
elab-undone⟦⟧ = Over.elab-u ⟦_⟧ sem-reads λ { ρ l env eu p (from N h , _) → elab-undoneᵃ N ρ (defer l) env eu p (h N ≤-refl) }
