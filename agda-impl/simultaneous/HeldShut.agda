{-# OPTIONS --guardedness #-}

-- THE SCAN'S COUNT PAST A POINT (`CombShut`): where its rows' begins
-- all name one instant, the count stays of it and rises from none only at
-- a begin; the begins it sends name their rows. `simultaneous.EndDrop`
-- reads these past a dead point.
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
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Bool using (true; false; _∧_)
open import Data.Empty using (⊥-elim)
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
open import simultaneous.SObs using (lone; module Elaborate; Flat; Branch; outerB; laneB; closeB)
open import simultaneous.InstEmit using (instEmit; mark; value; begin; stop; over; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (Held; Early; Placed; nameOf; nm; cnt)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.HeldComb using (ev; outRows; init; from; past; lay; lay-in; from-++; run-row; laid-in; laid; inv-past; inv-at;
  exact-past)
open import simultaneous.ColdRuns using (run-order; beg-open)
open import simultaneous.FlatSim using (Sent; react-sent; routed; tot; NoCB)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldIdle using (CutLay; comb-in; cut-lay)
open import simultaneous.ScanPast using (nonempty)
open import simultaneous.WaitIdle using (outRows-++)
open import simultaneous.HeldBase using (EnvHeld; Fresh)
open import simultaneous.HeldFirst using (IH)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldSrc using (module CombSrc; between-inst; open-value)
open import simultaneous.CombSent using (closing-value)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import Data.Unit using (tt)
open import simultaneous.HeldReal using (module CombReal)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Input; Routes; count; begun; react)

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

opaque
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
opaque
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
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (g₃; named; cs′; I-M; met-before; end-free; m-rows; close-marks; outer; close)
  open CombReal m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (value-open; nocb)

  full : ∀ {rx} → Met M rx → Met scanned (outRows op init rx)
  full = comb-in m op src env′ P g₃ ok₃

  -- A value the scan reads is a lane's: the outer's open, the closer's close.
  opaque
    value-lane : ∀ {y b′ a j} → M y (out (just (inj₁ (b′ , instEmit (value a) j)))) → b′ ≡ laneB
    value-lane {b′ = laneB} x = refl
    value-lane {b′ = outerB} x with m-rows x tt
    ... | outer _ eq = ⊥-elim (open-value eq)
    value-lane {b′ = closeB} x with m-rows x tt
    ... | close y = ⊥-elim (closing-value (close-marks y))

  -- No closer's begin before a row of the source.
  nc-of : ∀ rx₁ {q e rx₂} → Met M (rx₁ ++ (q , e) ∷ rx₂) → ∀ {q′ x} → (q′ , out x) ∈ rx₁ → NoCB x
  nc-of rx₁ mx i with ∈-∃++ i
  ... | r₁ , r₂ , eq = nocb rx₁ mx r₁ r₂ eq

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
  rest-rows rx₀ {q} {x} {rx₂} mx = outRows-++ op init rx₀ ((q , out x) ∷ rx₂) (end-free rx₀ mx)

  -- What a re-begin's step lays out, read at its lone row: the run before
  -- it, the run after it, and the counters it was sent at.
  begun-at : ∀ rx₀ {q b N rx₂} → Met M (rx₀ ++ (q , out (just (inj₁ (b , instEmit (mark begin) N)))) ∷ rx₂)
           → ∀ rs₀ L₀ {p′ ext ext′}
           → rs₀ ++ (p′ , out (instEmit (mark begin) N)) ∷ ext ≡ outRows op init (rx₀ ++ (q , out (just (inj₁ (b , instEmit (mark begin) N)))) ∷ rx₂)
           → cnt rs₀ ≡ (N , 0) → rs₀ ≡ outRows op init rx₀ ++ L₀
           → L₀ ++ (p′ , out (instEmit (mark begin) N)) ∷ ext′ ≡ lay q 0 (proj₂ (begun b N (proj₁ (past op init rx₀))))
           → proj₂ (begun b N (proj₁ (past op init rx₀))) ≡ instEmit (mark begin) N ∷ []
           → (does (N ≟ᵖ Flat.at (proj₁ (past op init rx₀))) ∧ Flat.spent (proj₁ (past op init rx₀))) ≡ false
           → rs₀ ≡ outRows op init rx₀
             × ext ≡ outRows op (react op (past op init rx₀) (just (inj₁ (b , instEmit (mark begin) N)))) rx₂
             × N ≡ Flat.at (proj₁ (past op init rx₀)) × Flat.spent (proj₁ (past op init rx₀)) ≡ false
             × tot (proj₁ (past op init rx₀)) ≡ 0
  begun-at rx₀ {q} {b} {N} {rx₂} mx rs₀ L₀ eq c0 e₁ e₄ e1 h =
    let L0 = single-lay L₀ (trans e₄ (cong (lay q 0) e1))
        rs≡ = trans e₁ (trans (cong (outRows op init rx₀ ++_) L0) (++-identityʳ _))
        (atN , t0) = zero-tot rx₀ mx (subst (λ r → cnt r ≡ (N , 0)) rs≡ c0)
        S = proj₁ (past op init rx₀)
        sp = trans (sym (cong (_∧ Flat.spent S) (dec-true (N ≟ᵖ N) refl))) (trans (cong (λ a → does (N ≟ᵖ a) ∧ Flat.spent S) atN) h)
        ext≡ = ∷-injectiveʳ (++-cancelˡ (outRows op init rx₀) _ _
                 (trans (cong (_++ _) (sym rs≡)) (trans eq (trans (rest-rows rx₀ mx)
                   (cong (λ l → outRows op init rx₀ ++ lay q 0 l ++ outRows op (react op (past op init rx₀) (just (inj₁ (b , instEmit (mark begin) N)))) rx₂) e1)))))
    in rs≡ , ext≡ , atN , sp , t0

  -- A RE-BEGIN THE SCAN SENDS AT EMPTY COUNTERS is the lone row of its
  -- source row's step, sent with its instant not over.
  Rebegun : List (Pos × Ev (IE B)) → Pos → List (Pos × Ev (IE B)) → Set
  Rebegun rs₀ N ext = Σ (List (Pos × Ev (Maybe (Input B)))) λ rx₀ → Σ Pos λ q → Σ Branch λ b → Σ (List (Pos × Ev (Maybe (Input B)))) λ rx₂ → Met M (rx₀ ++ (q , out (just (inj₁ (b , instEmit (mark begin) N)))) ∷ rx₂)
              × rs₀ ≡ outRows op init rx₀
              × ext ≡ outRows op (react op (past op init rx₀) (just (inj₁ (b , instEmit (mark begin) N)))) rx₂
              × N ≡ Flat.at (proj₁ (past op init rx₀)) × Flat.spent (proj₁ (past op init rx₀)) ≡ false
              × tot (proj₁ (past op init rx₀)) ≡ 0

  opaque
    rebegun-view : ∀ rx₀ {q b N rx₂} → Met M (rx₀ ++ (q , out (just (inj₁ (b , instEmit (mark begin) N)))) ∷ rx₂)
                 → ∀ rs₀ L₀ {p′ ext ext′}
                 → rs₀ ++ (p′ , out (instEmit (mark begin) N)) ∷ ext ≡ outRows op init (rx₀ ++ (q , out (just (inj₁ (b , instEmit (mark begin) N)))) ∷ rx₂)
                 → cnt rs₀ ≡ (N , 0) → rs₀ ≡ outRows op init rx₀ ++ L₀
                 → L₀ ++ (p′ , out (instEmit (mark begin) N)) ∷ ext′ ≡ lay q 0 (proj₂ (begun b N (proj₁ (past op init rx₀))))
                 → (proj₂ (begun {B = B} b N (proj₁ (past op init rx₀))) ≡ [])
                   ⊎ (proj₂ (begun {B = B} b N (proj₁ (past op init rx₀))) ≡ instEmit (mark begin) N ∷ []
                      × (does (N ≟ᵖ Flat.at (proj₁ (past op init rx₀))) ∧ Flat.spent (proj₁ (past op init rx₀))) ≡ false)
                 → Rebegun rs₀ N ext
    rebegun-view rx₀ {q} mx rs₀ L₀ eq c0 e₁ e₄ (inj₁ e0) = ⊥-elim (nonempty L₀ (trans e₄ (cong (lay q 0) e0)))
    rebegun-view rx₀ {q} {b} {rx₂ = rx₂} mx rs₀ L₀ eq c0 e₁ e₄ (inj₂ (e1 , h)) = rx₀ , q , b , rx₂ , mx , begun-at rx₀ mx rs₀ L₀ eq c0 e₁ e₄ e1 h

    rebegun-sent : ∀ rx₀ {q x rx₂} → Met M (rx₀ ++ (q , out x) ∷ rx₂)
                 → ∀ rs₀ L₀ {p′ N ext ext′}
                 → rs₀ ++ (p′ , out (instEmit (mark begin) N)) ∷ ext ≡ outRows op init (rx₀ ++ (q , out x) ∷ rx₂)
                 → cnt rs₀ ≡ (N , 0) → rs₀ ≡ outRows op init rx₀ ++ L₀
                 → L₀ ++ (p′ , out (instEmit (mark begin) N)) ∷ ext′ ≡ lay q 0 (proj₂ (react op (past op init rx₀) x))
                 → Sent x (instEmit (mark begin) N)
                 → Rebegun rs₀ N ext
    rebegun-sent rx₀ mx rs₀ L₀ {N = N} eq c0 e₁ e₄ (routed {b = b} _ refl) =
      rebegun-view rx₀ mx rs₀ L₀ eq c0 e₁ e₄ (begun-view b N (proj₁ (past op init rx₀)))

    rebegun-laid : ∀ rx₀ {q x rx₂} → Met M (rx₀ ++ (q , out x) ∷ rx₂)
                 → ∀ rs₀ L₀ {p′ N ext ext′}
                 → rs₀ ++ (p′ , out (instEmit (mark begin) N)) ∷ ext ≡ outRows op init (rx₀ ++ (q , out x) ∷ rx₂)
                 → cnt rs₀ ≡ (N , 0) → rs₀ ≡ outRows op init rx₀ ++ L₀
                 → L₀ ++ (p′ , out (instEmit (mark begin) N)) ∷ ext′ ≡ lay q 0 (proj₂ (react op (past op init rx₀) x))
                 → (Σ ℕ λ j′ → Σ (IE B) λ v → p′ ≡ q ⊕ (ix 1 ∷ ix j′ ∷ []) × out (instEmit (mark begin) N) ≡ out v
                      × v ∈ proj₂ (react op (past op init rx₀) x))
                 → Rebegun rs₀ N ext
    rebegun-laid rx₀ {x = x} mx rs₀ L₀ eq c0 e₁ e₄ (_ , _ , _ , refl , vi) =
      rebegun-sent rx₀ mx rs₀ L₀ eq c0 e₁ e₄ (react-sent op (past op init rx₀) x vi)

    rebegun-cut : ∀ {rx} → Met M rx → ∀ rs₀ {p′ N} ext → rs₀ ++ (p′ , out (instEmit (mark begin) N)) ∷ ext ≡ outRows op init rx
                → cnt rs₀ ≡ (N , 0) → CutLay op init rx rs₀ p′ (out (instEmit (mark begin) N)) ext
                → Rebegun rs₀ N ext
    rebegun-cut mx rs₀ ext eq c0 (inj₁ (_ , _ , _ , _ , ()))
    rebegun-cut mx rs₀ {p′} ext eq c0 (inj₂ (rx₀ , q , x , rx₂ , L₀ , ext′ , refl , e₁ , e₄)) =
      rebegun-laid rx₀ mx rs₀ L₀ eq c0 e₁ e₄ (lay-in q 0 _ (subst ((p′ , _) ∈_) e₄ (∈-++⁺ʳ L₀ (here refl))))

    rebegun : ∀ {rx} → Met M rx → ∀ rs₀ {p′ N} ext → rs₀ ++ (p′ , out (instEmit (mark begin) N)) ∷ ext ≡ outRows op init rx
            → cnt rs₀ ≡ (N , 0) → Rebegun rs₀ N ext
    rebegun {rx} mx rs₀ ext eq c0 = rebegun-cut mx rs₀ ext eq c0 (cut-lay op init rx rs₀ ext eq)
