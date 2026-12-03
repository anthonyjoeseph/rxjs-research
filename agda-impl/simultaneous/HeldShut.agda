{-# OPTIONS --guardedness #-}

-- THE SCAN'S DEAD INSTANT STAYS DEAD (`CombShut`): past a point where the
-- routes the scan has sent run out, a value of their instant would need
-- them counted again, so a begin of the instant past the point; every
-- begin between is of the instant, the first is a re-begin the scan sends
-- with its counters empty, which no value of the instant follows
-- (`rejoin-dry`); with none, the value finds the counters empty, which
-- the branches' own counts (`value-open`) rule out outside the exempt
-- bursts.  Inside one, the subscription holds the route above.
module simultaneous.HeldShut where

open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Properties using (++-assoc; ++-identityʳ; ++-cancelˡ; ∷-injectiveʳ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-∃++)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; _∸_)
import Data.Nat as ℕ
open import Data.Nat.Properties using (0≢1+n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Bool using (true; false; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂; subst)
import Relation.Nullary as Nl
open import Relation.Nullary using (¬_; does)
open import Relation.Nullary.Decidable using (dec-true)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_; _∙_; instant)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; DenEnv; Ev; out; end; skip; pin; _≺_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful)
open import denotation.Laws.Modulus using (≺→≼)
open import simultaneous.SObs using (lone; module Elaborate; Flat; outerB; laneB; closeB)
open import simultaneous.InstEmit using (instEmit; mark; value; begin; stop; over; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed)
open import simultaneous.Relations using (Met)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (Held; Early; Placed; Ex; nameOf; nm; cnt)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.HeldComb using (ev; outRows; init; from; past; lay; lay-in; from-++; run-row; laid-in; laid; ShutRun;
  inv-past; inv-at; exact-past)
open import simultaneous.ColdRuns using (run-order; beg-open)
open import simultaneous.FlatSim using (react-sent; routed; passed; tot)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldIdle using (cut-lay; comb-in)
open import simultaneous.WaitIdle using (outRows-++)
open import simultaneous.FlatLanes using (end-last)
open import simultaneous.ScanPast using (nonempty)
open import simultaneous.HeldBase using (EnvHeld; module FlatHots; IH; Fresh)
open import simultaneous.HeldSrc using (module CombSrc; between-inst; o-value; open-value)
open import simultaneous.CombSent using (closing-mark; closing-value)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import Data.Unit using (tt)
open import simultaneous.HeldTake using (ex-ext)
open import simultaneous.HeldReal using (module CombReal)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; count; begun; react)

-- A row other than a begin keeps the count's name, and a count of none.
quiet-step : ∀ {B} (c : Routes) (x : IE B) → (Σ Pos λ n → x ≡ instEmit (mark begin) n)
           ⊎ (proj₁ (count c x) ≡ proj₁ c × (proj₂ c ≡ 0 → proj₂ (count c x) ≡ 0))
quiet-step c       (instEmit (value _) _)          = inj₂ (refl , λ z → z)
quiet-step c       (instEmit (mark begin) n)       = inj₁ (n , refl)
quiet-step (m , k) (instEmit (mark stop) _)        = inj₂ (refl , λ z → cong (_∸ 1) z)
quiet-step (m , k) (instEmit (mark over) _)        = inj₂ (refl , λ _ → refl)
quiet-step c       (instEmit (mark outerOpen) _)   = inj₂ (refl , λ z → z)
quiet-step c       (instEmit (mark outerClose) _)  = inj₂ (refl , λ z → z)
quiet-step c       (instEmit (mark laneStart) _)   = inj₂ (refl , λ z → z)
quiet-step c       (instEmit (mark (laneDone _)) _) = inj₂ (refl , λ z → z)
quiet-step c       (instEmit (mark burstEnd) _)    = inj₂ (refl , λ z → z)
quiet-step c       (instEmit (mark outerDone) _)   = inj₂ (refl , λ z → z)
quiet-step c       (instEmit (mark subscribed) _)  = inj₂ (refl , λ z → z)
quiet-step c       (instEmit (mark completed) _)   = inj₂ (refl , λ z → z)

-- Rows whose every begin is of one name keep a count of it of that name.
name-stays : ∀ {B} N c (rs : List (Pos × Ev (IE B))) → proj₁ c ≡ N
           → (∀ {p n} → (p , out (instEmit (mark begin) n)) ∈ rs → n ≡ N) → proj₁ (from c rs) ≡ N
name-stays N c []                 h nb = h
name-stays N c ((p , end) ∷ rs)   h nb = name-stays N c rs h (λ i → nb (there i))
name-stays N c ((p , skip) ∷ rs)  h nb = name-stays N c rs h (λ i → nb (there i))
name-stays N c ((p , pin _) ∷ rs) h nb = name-stays N c rs h (λ i → nb (there i))
name-stays {B} N c ((p , out x) ∷ rs) h nb with quiet-step c x
... | inj₁ (n , refl) = name-stays N (count c x) rs (trans (cong proj₁ (proj₂ (beg-open {B} c n))) (nb (here refl))) (λ i → nb (there i))
... | inj₂ (e₁ , _)   = name-stays N (count c x) rs (trans e₁ h) (λ i → nb (there i))

-- THE FIRST RISE FROM NONE: rows whose every begin is of one name raise a
-- count of none of it only at a begin, before which the count stays none.
-- A count of none of a name rises first at a begin of it.
Rise : ∀ {B} → Pos → List (Pos × Ev (IE B)) → Set
Rise N rs = Σ _ λ u → Σ Pos λ p″ → Σ _ λ w → rs ≡ u ++ (p″ , out (instEmit (mark begin) N)) ∷ w × from (N , 0) u ≡ (N , 0)

rise-cons : ∀ {B} N (r : Pos × Ev (IE B)) {rs} → from (N , 0) (r ∷ []) ≡ (N , 0) → Rise N rs → Rise N (r ∷ rs)
rise-cons N r f₁ (u , p″ , w , refl , fu) = r ∷ u , p″ , w , refl , trans (from-++ (N , 0) (r ∷ []) u) (trans (cong (λ c → from c u) f₁) fu)

first-rise : ∀ {B} N (rs : List (Pos × Ev (IE B))) → (∀ {p n} → (p , out (instEmit (mark begin) n)) ∈ rs → n ≡ N)
           → ¬ proj₂ (from (N , 0) rs) ≡ 0 → Rise N rs
first-rise N [] nb nz = ⊥-elim (nz refl)
first-rise N ((p , end) ∷ rs)   nb nz = rise-cons N _ refl (first-rise N rs (λ i → nb (there i)) nz)
first-rise N ((p , skip) ∷ rs)  nb nz = rise-cons N _ refl (first-rise N rs (λ i → nb (there i)) nz)
first-rise N ((p , pin _) ∷ rs) nb nz = rise-cons N _ refl (first-rise N rs (λ i → nb (there i)) nz)
first-rise N ((p , out x) ∷ rs) nb nz with quiet-step (N , 0) x
... | inj₁ (n , refl) = [] , p , rs , cong (λ n′ → (p , out (instEmit (mark begin) n′)) ∷ rs) (nb (here refl)) , refl
... | inj₂ (e₁ , e₂) =
  rise-cons N _ (cong₂ _,_ e₁ (e₂ refl))
    (first-rise N rs (λ i → nb (there i)) (λ z → nz (subst (λ c → proj₂ (from c rs) ≡ 0) (sym (cong₂ _,_ e₁ (e₂ refl))) z)))

-- A begin the scan reads is sent alone, or not at all: not when the
-- instant's routes are over.
begun-view : ∀ {B} b n (s : Flat Pos) → proj₂ (begun {B} b n s) ≡ []
           ⊎ (proj₂ (begun {B} b n s) ≡ instEmit (mark begin) n ∷ [] × (does (n ≟ᵖ Flat.at s) ∧ Flat.spent s) ≡ false)
begun-view b n s with does (n ≟ᵖ Flat.at s) ∧ Flat.spent s
... | true  = inj₁ refl
... | false = inj₂ (refl , refl)

-- What lies before a row of a step laying out one row is nothing of the step's.
single-lay : ∀ {X : Set} (L₀ : List X) {u v ext} → L₀ ++ u ∷ ext ≡ v ∷ [] → L₀ ≡ []
single-lay []            _  = refl
single-lay (_ ∷ [])      ()
single-lay (_ ∷ _ ∷ _)   ()

module CombShut (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
               (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs)
               (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
               (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p)
               (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                          ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs))
               (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p))
               (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p))
               (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p))
               (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p))
               (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p))
                         (FlatHots.p₀₀ m ρ op f s env p))
               (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p))
               (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (g₃; named; cs′; I-M; met-before; m-rows; close-marks; outer; close)
  open CombReal m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (value-open; nocb)

  full : ∀ {rx} → Met M rx → Met scanned (outRows op init rx)
  full = comb-in m op src env′ P g₃ ok₃

  -- A value the scan reads is a lane's: the outer's open, the closer's close.
  value-lane : ∀ {y b′ a j} → M y (out (just (inj₁ (b′ , instEmit (value a) j)))) → b′ ≡ laneB
  value-lane {b′ = laneB} x = refl
  value-lane {b′ = outerB} x with m-rows x tt
  ... | outer _ eq = ⊥-elim (open-value eq)
  value-lane {b′ = closeB} x with m-rows x tt
  ... | close y = ⊥-elim (closing-value (close-marks y))

  postulate
    -- AN OUTER RE-BEGIN OF THE SCAN'S LIVE INSTANT AT EMPTY COUNTERS IS
    -- DRY: once the scan has sent a begin of its instant, and no over
    -- since, the outer beginning that instant again with every counted
    -- route of it stopped is a reader joining it late, and no lane's
    -- value of the instant follows.
    rejoin-outer : ∀ rx₁ {q n rx₂} → Met M (rx₁ ++ (q , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∷ rx₂)
                 → Flat.at (proj₁ (past op init rx₁)) ≡ n → Flat.spent (proj₁ (past op init rx₁)) ≡ false
                 → tot (proj₁ (past op init rx₁)) ≡ 0 → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₁
                 → ∀ {y a j} → (y , out (just (inj₁ (laneB , instEmit (value a) j)))) ∈ rx₂ → nameOf y ≡ n → ⊥

    -- A LANE RE-BEGIN OF THE SCAN'S LIVE INSTANT AT EMPTY COUNTERS IS DRY:
    -- a lane beginning the instant again with every counted route of it
    -- stopped is a reader joining it at its over, or at its source's end,
    -- and no lane's value of the instant follows.
    --
    -- The counters can be empty there.  A bounded merge whose lane ends on
    -- a hot source's value hands its route to the queued lane, whose burst
    -- ends with the route parked, the source's tracker holding the instant;
    -- at the source's over the tracker releases first, the parked stop
    -- leaves, and the queued lane, meeting the over as its first row, joins
    -- the instant with a begin.
    --
    -- REFUTED: 6b9f42a3 `rebegin-open` as a route the scan counts at every re-begin, by the queued lane joining at the over
    rejoin-lane : ∀ rx₁ {q n rx₂} → Met M (rx₁ ++ (q , out (just (inj₁ (laneB , instEmit (mark begin) n)))) ∷ rx₂)
                → Flat.at (proj₁ (past op init rx₁)) ≡ n → Flat.spent (proj₁ (past op init rx₁)) ≡ false
                → tot (proj₁ (past op init rx₁)) ≡ 0 → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₁
                → ∀ {y a j} → (y , out (just (inj₁ (laneB , instEmit (value a) j)))) ∈ rx₂ → nameOf y ≡ n → ⊥

  -- A RE-BEGIN OF THE SCAN'S LIVE INSTANT AT EMPTY COUNTERS IS DRY: the
  -- closer begins nothing, and only a lane's value is a value the scan reads.
  rejoin-dry : ∀ rx₁ {q b n rx₂} → Met M (rx₁ ++ (q , out (just (inj₁ (b , instEmit (mark begin) n)))) ∷ rx₂)
             → Flat.at (proj₁ (past op init rx₁)) ≡ n → Flat.spent (proj₁ (past op init rx₁)) ≡ false
             → tot (proj₁ (past op init rx₁)) ≡ 0 → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₁
             → ∀ {y b′ a j} → (y , out (just (inj₁ (b′ , instEmit (value a) j)))) ∈ rx₂ → nameOf y ≡ n → ⊥
  rejoin-dry rx₁ {b = closeB} mx at sp t0 bk vy ny with m-rows (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₁ (here refl)))) tt
  ... | close y = closing-mark (close-marks y) (λ ()) (λ ())
  rejoin-dry rx₁ {b = outerB} mx at sp t0 bk vy ny with value-lane (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₁ (there vy))))
  ... | refl = rejoin-outer rx₁ mx at sp t0 bk vy ny
  rejoin-dry rx₁ {b = laneB} mx at sp t0 bk vy ny with value-lane (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₁ (there vy))))
  ... | refl = rejoin-lane rx₁ mx at sp t0 bk vy ny

  -- A begin the scan sends is named for its row.
  out-named : ∀ {rx} → Met M rx → ∀ {k n} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx → n ≡ nameOf k
  out-named {rx} mx i with laid-in op init rx i
  ... | laid rx₁ {q} {x} rx₂ {j} refl vi with react-sent op (past op init rx₁) x vi
  ...   | routed _ refl = trans (named (proj₁ (run-row rx₁ mx))) (cong nm (sym (rootOf-ext q (ix 1 ∷ ix j ∷ []))))

  -- Every begin between a begin and a value of its instant is of it.
  between-N : ∀ {rx} → Met M rx → ∀ r₁ r₂a {q y e r₂b N} → outRows op init rx ≡ r₁ ++ r₂a ++ (y , e) ∷ r₂b
            → (q , out (instEmit (mark begin) N)) ∈ r₁ → rootOf y ≡ rootOf q
            → ∀ {p′ n} → (p′ , out (instEmit (mark begin) n)) ∈ r₂a → n ≡ N
  between-N {rx} mx r₁ r₂a {q} {y} {e} {r₂b} {N} eq bq iq {p′} {n} bp =
    trans (out-named mx (in-rs (∈-++⁺ʳ r₁ (∈-++⁺ˡ bp))))
      (trans (cong (λ i → nm (i ∙ [])) (sym inst)) (sym (out-named mx (in-rs (∈-++⁺ˡ bq)))))
    where
      Rn : Met scanned (r₁ ++ r₂a ++ (y , e) ∷ r₂b)
      Rn = subst (Met scanned) eq (full mx)

      in-rs : ∀ {x} → x ∈ r₁ ++ r₂a ++ (y , e) ∷ r₂b → x ∈ outRows op init rx
      in-rs i = subst (_ ∈_) (sym eq) i

      qp : q ≺ p′
      qp = run-order r₁ Rn bq (∈-++⁺ˡ bp)

      py : p′ ≺ y
      py = run-order (r₁ ++ r₂a) (subst (Met scanned) (sym (++-assoc r₁ r₂a ((y , e) ∷ r₂b))) Rn) (∈-++⁺ʳ r₁ bp) (here refl)

      inst : instantOf q ≡ instantOf p′
      inst = between-inst {q} {p′} {y} qp (≺→≼ {p′} {y} py) (cong instant iq)

  -- The scan's count of what it sent, read as its counters.
  zero-tot : ∀ rx₀ {q e rx₂} → Met M (rx₀ ++ (q , e) ∷ rx₂) → ∀ {N} → cnt (outRows op init rx₀) ≡ (N , 0)
           → N ≡ Flat.at (proj₁ (past op init rx₀)) × tot (proj₁ (past op init rx₀)) ≡ 0
  zero-tot rx₀ mx c0 =
    trans (sym (cong proj₁ c0)) (inv-at (inv-past op rx₀)) ,
    trans (sym (exact-past op rx₀ (nocb rx₀ mx))) (cong proj₂ c0)

  -- What the source lays out past a row of it, its run on.
  rest-rows : ∀ rx₀ {q x rx₂} → Met M (rx₀ ++ (q , out x) ∷ rx₂)
            → outRows op init (rx₀ ++ (q , out x) ∷ rx₂)
              ≡ outRows op init rx₀ ++ lay q 0 (proj₂ (react op (past op init rx₀) x)) ++ outRows op (react op (past op init rx₀) x) rx₂
  rest-rows rx₀ {q} {x} {rx₂} mx = outRows-++ op init rx₀ ((q , out x) ∷ rx₂) ne
    where
      nonnil : ∀ v → v ++ (q , out x) ∷ rx₂ ≡ [] → ⊥
      nonnil []      ()
      nonnil (_ ∷ _) ()

      ne : ∀ {c} → (c , end) ∈ rx₀ → ⊥
      ne i with ∈-∃++ i
      ... | u , v , refl = nonnil v (end-last I-M u (subst (Met M) (++-assoc u ((_ , end) ∷ v) _) mx))

  -- A value the re-begun source lays out past it is one of its own rows.
  dry : ∀ rx₀ {q b N rx₂} → Met M (rx₀ ++ (q , out (just (inj₁ (b , instEmit (mark begin) N)))) ∷ rx₂)
      → Flat.at (proj₁ (past op init rx₀)) ≡ N → Flat.spent (proj₁ (past op init rx₀)) ≡ false
      → tot (proj₁ (past op init rx₀)) ≡ 0 → ∀ {k} → (k , out (instEmit (mark begin) N)) ∈ outRows op init rx₀
      → ∀ {y a j} → (y , out (instEmit (value a) j)) ∈ outRows op (react op (past op init rx₀) (just (inj₁ (b , instEmit (mark begin) N)))) rx₂
      → nameOf y ≡ N → ⊥
  dry rx₀ {q} {b} {N} {rx₂} mx at sp t0 bk {y} vy ny with laid-in op (react op (past op init rx₀) (just (inj₁ (b , instEmit (mark begin) N)))) rx₂ vy
  ... | laid rxa {q′} {x′} rxb {j′} refl vi′ with react-sent op (past op (react op (past op init rx₀) (just (inj₁ (b , instEmit (mark begin) N)))) rxa) x′ vi′
  ...   | passed refl = rejoin-dry rx₀ mx at sp t0 bk (∈-++⁺ʳ rxa (here refl)) (trans (cong nm (sym (rootOf-ext q′ (ix 1 ∷ ix j′ ∷ [])))) ny)

  -- A RE-BEGIN PAST THE ROUTES' END is the scan's own, sent with its
  -- counters empty and its instant not over: no value of it follows.
  rebegin : ∀ {rx} → Met M rx → ∀ rs₀ {p′ N} ext → rs₀ ++ (p′ , out (instEmit (mark begin) N)) ∷ ext ≡ outRows op init rx
          → cnt rs₀ ≡ (N , 0) → ∀ {k} → (k , out (instEmit (mark begin) N)) ∈ rs₀
          → ∀ {y a j} → (y , out (instEmit (value a) j)) ∈ ext → nameOf y ≡ N → ⊥
  rebegin {rx} mx rs₀ {p′} {N} ext eq c0 bk {y} vy ny with cut-lay op init rx rs₀ ext eq
  ... | inj₁ (_ , _ , _ , _ , ())
  ... | inj₂ (rx₀ , q , x , rx₂ , L₀ , ext′ , refl , e₁ , e₄) with lay-in q 0 _ (subst ((p′ , _) ∈_) e₄ (∈-++⁺ʳ L₀ (here refl)))
  ...   | _ , _ , _ , refl , vi with react-sent op (past op init rx₀) x vi
  ...     | routed {b = b} _ refl with begun-view b N (proj₁ (past op init rx₀))
  ...       | inj₁ e0 = nonempty L₀ (trans e₄ (cong (lay q 0) e0))
  ...       | inj₂ (e1 , h) =
    let L0 = single-lay L₀ (trans e₄ (cong (lay q 0) e1))
        rs≡ = trans e₁ (trans (cong (outRows op init rx₀ ++_) L0) (++-identityʳ _))
        c0′ = subst (λ r → cnt r ≡ (N , 0)) rs≡ c0
        (atN , t0) = zero-tot rx₀ mx c0′
        S = proj₁ (past op init rx₀)
        sp = trans (sym (cong (_∧ Flat.spent S) (dec-true (N ≟ᵖ N) refl))) (trans (cong (λ a → does (N ≟ᵖ a) ∧ Flat.spent S) atN) h)
        ext≡ = ∷-injectiveʳ (++-cancelˡ (outRows op init rx₀) _ _
                 (trans (cong (_++ _) (sym rs≡)) (trans eq (trans (rest-rows rx₀ mx)
                   (cong (λ l → outRows op init rx₀ ++ lay q 0 l ++ outRows op (react op (past op init rx₀) x) rx₂) e1)))))
    in dry rx₀ mx (sym atN) sp t0 (subst (_ ∈_) rs≡ bk) (subst ((y , _) ∈_) ext≡ vy) ny

  -- A VALUE PAST THE ROUTES' END finds the counters empty.
  value-shut : ∀ {rx} → Met M rx → ∀ rs₀ {y a j N} ext → rs₀ ++ (y , out (instEmit (value a) j)) ∷ ext ≡ outRows op init rx
             → cnt rs₀ ≡ (N , 0) → N ≡ nameOf y → ∀ {k} → (k , out (instEmit (mark begin) N)) ∈ rs₀ → ¬ Ex cs′ y → ⊥
  value-shut {rx} mx rs₀ {y} {N = N} ext eq c0 Ny bk nx with cut-lay op init rx rs₀ ext eq
  ... | inj₁ (_ , _ , _ , _ , ())
  ... | inj₂ (rx₀ , q , x , rx₂ , L₀ , ext′ , refl , e₁ , e₄) with lay-in q 0 _ (subst ((y , _) ∈_) e₄ (∈-++⁺ʳ L₀ (here refl)))
  ...   | j′ , _ , refl , refl , vi with react-sent op (past op init rx₀) x vi
  ...     | passed refl =
    let rs≡ = trans e₁ (trans (cong (outRows op init rx₀ ++_) (single-lay L₀ e₄)) (++-identityʳ _))
        c0′ = subst (λ r → cnt r ≡ (N , 0)) rs≡ c0
        Nq = trans Ny (cong nm (rootOf-ext q (ix 1 ∷ ix j′ ∷ [])))
        bk′ = subst (λ n → (_ , out (instEmit (mark begin) n)) ∈ outRows op init rx₀) Nq (subst (_ ∈_) rs≡ bk)
        ne = λ ex → nx (ex-ext (ix 1 ∷ ix j′ ∷ []) ex)
    in 0≢1+n (trans (sym (cong proj₂ c0′)) (proj₂ (value-open rx₀ mx o-value ne)))

  -- A DEAD INSTANT STAYS DEAD: past the point, a value of the instant
  -- finds the counters empty, or they rose again at a re-begin of it.
  comb-shut : ∀ {rx} → Met M rx → ShutRun cs′ (outRows op init rx)
  comb-shut {rx} mx r₁ r₂ eq z {q} bq {y} vy iq nx with ∈-∃++ vy
  ... | r₂a , r₂b , refl with proj₂ (from (proj₁ (cnt r₁) , 0) r₂a) ℕ.≟ 0
  ...   | Nl.yes zz =
    value-shut mx (r₁ ++ r₂a) r₂b (trans (++-assoc r₁ r₂a _) (sym eq))
      (trans (from-++ r₀ r₁ r₂a) (trans (cong (λ c → from c r₂a) (cong (proj₁ (cnt r₁) ,_) z))
        (cong₂ _,_ (name-stays (proj₁ (cnt r₁)) (proj₁ (cnt r₁) , 0) r₂a refl (between-N mx r₁ r₂a eq bq iq)) zz)))
      (trans (out-named mx (subst (_ ∈_) (sym eq) (∈-++⁺ˡ bq))) (cong nm (sym iq))) (∈-++⁺ˡ bq) nx
  ...   | Nl.no nz with first-rise (proj₁ (cnt r₁)) r₂a (between-N mx r₁ r₂a eq bq iq) nz
  ...     | u , p″ , w , refl , fu =
    rebegin mx (r₁ ++ u) (w ++ (y , _) ∷ r₂b)
      (trans (++-assoc r₁ u _) (trans (cong (r₁ ++_) (sym (++-assoc u ((p″ , _) ∷ w) ((y , _) ∷ r₂b)))) (sym eq)))
      (trans (from-++ r₀ r₁ u) (trans (cong (λ c → from c u) (cong (proj₁ (cnt r₁) ,_) z)) fu)) (∈-++⁺ˡ bq)
      (∈-++⁺ʳ w (here refl)) (sym (trans (out-named mx (subst (_ ∈_) (sym eq) (∈-++⁺ˡ bq))) (cong nm (sym iq))))
