{-# OPTIONS --safe --guardedness #-}

-- A BINDER'S ROW OUTSIDE THE EXEMPT INSTANTS CLIMBS TO A TIMER of some
-- binder's own world, the instant's one timer binder; under its first
-- shown row of the instant every binder's row fits that row's kind, and
-- that row begins the instant.

module simultaneous.TimerClimb where

import Data.List as L
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Properties using (suc-injective)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)
open import Relation.Nullary using (¬_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP

open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_; _∙_; cascade; fired; _▸_; instant)
open import denotation.Laws.Instants using (instant-⊕)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (DenEnv; out; end; skip; pin; _≺_; _≼_; Proper)
open import denotation.Read using (Visible)
open import denotation.Laws.Worlds using (ok-step; W; InvAt; ⊑-inside; ⊑-trans; ⊑-refl; ⊑-snoc⁺; _⊑_; ⊕-identityʳ)
open import denotation.Laws.Modulus using (≺-ext; ≼-split)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.Routed using (exI-root; ExI; ex-exI; nameOf)
open import simultaneous.HeldBase using (outer-in; EnvHeld; Bound; Ann; module Binds; Binders; binder; Outside; Outer; Fits; f-skip; f-pin; f-begin; Off; Opened; quiet; begins)
open import simultaneous.HeldFirst using (under-root; echo-of; plain-of)
open import simultaneous.WorldInst using (from; f-root; f-timer; f-hot; w-map)
open import simultaneous.HeldReader using (sub-exI; ∈-exI)
open import simultaneous.AnnHolds using (unflat)
open import simultaneous.HeldBack using (ann-proper; module AnnRun)
open import simultaneous.TrackShows using (pos)
open import simultaneous.TimerFirst using (module TimerFirst)
open import simultaneous.Sends using (w-sub)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE)

data SameIx {Ls : List Set} {X : Set} (j : X ∈ Ls) : ∀ {Y} → Y ∈ Ls → Set where
  same : SameIx j j

opaque
  pos-inj : ∀ {Ls X Y} (j : X ∈ Ls) (k : Y ∈ Ls) → pos j ≡ pos k → SameIx j k
  pos-inj (here refl) (here refl) _ = same
  pos-inj (here _)    (there _)   ()
  pos-inj (there _)   (here _)    ()
  pos-inj (there j)   (there k)   e with pos-inj j k (suc-injective e)
  ... | same = same

-- Of two binders, one is bound outside the other, or they are one.
outer-cmp : ∀ {Ls : List Set} {X Y} (i : X ∈ Ls) (k : Y ∈ Ls) → Outer i k ⊎ Outer k i ⊎ SameIx i k
outer-cmp (here refl) (here refl) = inj₂ (inj₂ same)
outer-cmp (here _)    (there _)   = inj₁ tt
outer-cmp (there _)   (here _)    = inj₂ (inj₁ tt)
outer-cmp (there i)   (there k) with outer-cmp i k
... | inj₁ o          = inj₁ o
... | inj₂ (inj₁ o)   = inj₂ (inj₁ o)
... | inj₂ (inj₂ same) = inj₂ (inj₂ same)

-- A binder bound outside another lies later in scope.
in-binders : ∀ (Γ′ : List Set) (R : ∀ {X} → X ∈ Γ′ → Pos → Set) {h} → Binders Γ′ R h → Σ Set λ Y → Σ (Y ∈ Γ′) λ k → R k h
in-binders (_ ∷ Γ′) R (inj₁ r) = _ , here refl , r
in-binders (_ ∷ Γ′) R (inj₂ b) with in-binders Γ′ (λ i → R (there i)) b
... | Y , k , r = Y , there k , r

outside-at : ∀ (Γ′ : List Set) (R : ∀ {X} → X ∈ Γ′ → Pos → Set) {X} (i : X ∈ Γ′) {h} → Outside Γ′ R i h
           → Σ Set λ Y → Σ (Y ∈ Γ′) λ k → pos i ℕ.< pos k × R k h
outside-at (_ ∷ Γ′) R (here _) o with in-binders Γ′ (λ j → R (there j)) o
... | Y , k , r = Y , there k , ℕ.s≤s ℕ.z≤n , r
outside-at (_ ∷ Γ′) R (there i) o with outside-at Γ′ (λ j → R (there j)) i o
... | Y , k , lt , r = Y , there k , ℕ.s≤s lt , r

pos-< : ∀ {Γ′ : List Set} {X} (i : X ∈ Γ′) → pos i ℕ.< L.length Γ′
pos-< (here _)  = ℕ.s≤s ℕ.z≤n
pos-< (there i) = ℕ.s≤s (pos-< i)

step-le : ∀ f {a b L} → L ℕ.≤ suc f ℕ.+ a → a ℕ.< b → L ℕ.≤ f ℕ.+ b
step-le f {a} {b} le lt = ℕP.≤-trans le (subst (ℕ._≤ f ℕ.+ b) (ℕP.+-suc f a) (ℕP.+-monoʳ-≤ f lt))

-- A binder later in scope is bound outside.
outside-of : ∀ (Γ′ : List Set) (R : ∀ {X} → X ∈ Γ′ → Pos → Set) {X Y} (i : X ∈ Γ′) (k : Y ∈ Γ′) → pos i ℕ.< pos k → ∀ {h} → R k h → Outside Γ′ R i h
outside-of (_ ∷ Γ′) R (here _)  (there k) _            r = binder Γ′ (λ j → R (there j)) k r
outside-of (_ ∷ Γ′) R (there i) (there k) (ℕ.s≤s lt) r = outside-of Γ′ (λ j → R (there j)) i k lt r

module Climb {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) where
  open Binds eh using (BR)

  module AR {X} (j : X ∈ Γ) = AnnRun (EnvHeld.bound eh j)

  -- AN INSTANT'S TIMER, in the own world of a binder with a row of it
  -- that the position lies under.
  data Timed (y : Pos) : Set₁ where
    timed : ∀ {Y} (J : Y ∈ Γ) {y₀} → BR J y₀ → y₀ ⊑ y → instant y₀ ≡ instant y
          → ∀ {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
          → instant y ≡ cascade t e l → Timed y

  -- A BINDER'S ROW OUTSIDE THE EXEMPT INSTANTS HAS ITS INSTANT FROM A TIMER
  -- of some binder's own world: a row of its world comes from its timer, or
  -- a row of a binder bound outside it, later in scope; never from its
  -- subscription, whose instant is exempt.
  climb-go : ∀ fuel {X} (j : X ∈ Γ) → L.length Γ ℕ.≤ fuel ℕ.+ pos j → ∀ {y} → BR j y → ¬ ExI cs y → Timed y
  climb-go zero    j le a nx = ⊥-elim (ℕP.≤⇒≯ le (pos-< j))
  climb-go (suc f) j le {y} a nx with from (EnvHeld.worlds eh j (proj₁ (proj₂ a)))
  ... | f-root _ r = ⊥-elim (nx (∈-exI (Bound.under (EnvHeld.bound eh j) (here refl))
                       (cong (_∙ []) (trans r (instant-⊕ (Bound.at (EnvHeld.bound eh j)) [ ix 1 ])))))
  ... | f-timer w r = timed j a (⊑-refl y) refl w r
  ... | f-hot {h} hh _ _ hy r with outside-at Γ BR j hh
  ...   | _ , k , lt , ph with climb-go f k (step-le f le lt) ph (λ x → nx (exI-root (cong (_∙ []) (sym r)) x))
  ...     | timed J r₀ u₀ i₀ w r′ = timed J r₀ (⊑-trans u₀ (⊑-trans (⊑-snoc⁺ h) hy)) (trans i₀ (sym r)) w (trans r r′)

  climb : ∀ {X} (j : X ∈ Γ) {y} → BR j y → ¬ ExI cs y → Timed y
  climb j = climb-go (L.length Γ) j (ℕP.m≤m+n (L.length Γ) (pos j))

  -- A TIMER OF A BINDER'S OWN WORLD OPENS AN INSTANT NO BINDER BOUND
  -- OUTSIDE IT HAS A ROW OF: that row would lie under the timer, inside
  -- the world, where no row of the hots its source reads lies.
  timer-alone : ∀ {Y Y′} (J : Y ∈ Γ) (J′ : Y′ ∈ Γ) → pos J ℕ.< pos J′
              → ∀ {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
              → ∀ {h′} → BR J′ h′ → instant h′ ≡ cascade t e l → ⊥
  timer-alone J J′ lt w {h′} r ih =
    proj₂ (ok-step (Bound.at (EnvHeld.bound eh J)) (Bound.ok (EnvHeld.bound eh J))) (EnvHeld.outside eh J (outside-of Γ BR J J′ lt r))
      (w-map (EnvHeld.outside eh J) w) (⊑-inside (under-root h′ ih))

  -- ONE INSTANT, ONE TIMER'S BINDER: of two binders with rows of an
  -- instant whose timer lies in each one's own world, neither is bound
  -- outside the other.
  opaque
    timed-one : ∀ {Y Y′} (J : Y ∈ Γ) (J′ : Y′ ∈ Γ) {y₀ y₀′ t e l t′ e′ l′}
              → BR J y₀ → instant y₀ ≡ cascade t e l → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
              → BR J′ y₀′ → instant y₀′ ≡ cascade t′ e′ l′ → W (Outside Γ BR J′) (Bound.at (EnvHeld.bound eh J′) ⊕ [ ix 1 ]) (fired t′ e′ ▸ l′)
              → cascade t e l ≡ cascade t′ e′ l′ → SameIx J J′
    timed-one J J′ r i w r′ i′ w′ c with ℕP.<-cmp (pos J) (pos J′)
    ... | tri< lt _ _ = ⊥-elim (timer-alone J J′ lt w r′ (trans i′ (sym c)))
    ... | tri≈ _ eq _ = pos-inj J J′ eq
    ... | tri> _ _ gt = ⊥-elim (timer-alone J′ J gt w′ r (trans i c))

  -- UNDER A ROW OF THE TIMER BINDER IN ITS INSTANT, EVERY BINDER'S ROW
  -- FITS THAT ROW'S KIND: the timer binder's own row there is that row; a
  -- binder bound outside it has no row of the instant; one bound inside it
  -- echoes the binders bound outside it.
  echo-go : ∀ fuel {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
          → ∀ k {yf ef} → Proper (Ann (EnvHeld.bound eh J)) yf ef → Fits k ef → instant yf ≡ cascade t e l
          → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs y)
          → ∀ {Y} (j : Y ∈ Γ) → L.length Γ ℕ.≤ fuel ℕ.+ pos j → ∀ {y e′} → Ann (EnvHeld.bound eh j) y e′ → yf ⊑ y → Fits k e′
  echo-vis : ∀ fuel {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
           → ∀ k {yf ef} → Proper (Ann (EnvHeld.bound eh J)) yf ef → Fits k ef → instant yf ≡ cascade t e l
           → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs y)
           → ∀ {Y} (j : Y ∈ Γ) → L.length Γ ℕ.≤ fuel ℕ.+ pos j → ∀ {y e′} → Ann (EnvHeld.bound eh j) y e′ → yf ⊑ y → Visible e′
           → Fits k e′
  echo-go fuel J w k fa fk fi ex j le {e′ = skip}  a u = f-skip
  echo-go fuel J w k fa fk fi ex j le {e′ = pin _} a u = f-pin
  echo-go fuel J w k fa fk fi ex j le {e′ = out _} a u = echo-vis fuel J w k fa fk fi ex j le a u tt
  echo-go fuel J w k fa fk fi ex j le {e′ = end}   a u = echo-vis fuel J w k fa fk fi ex j le a u tt

  echo-vis zero    J w k fa fk fi ex j le a u v = ⊥-elim (ℕP.≤⇒≯ le (pos-< j))
  echo-vis (suc f) J w k {yf} {ef} fa fk fi ex j le {e′ = e′} a (zs , refl) v with ℕP.<-cmp (pos j) (pos J)
  ... | tri< lt _ _ = echo-of eh j k {yf} (outside-of Γ BR j J lt (ef , fa)) nh prem a (zs , refl)
    where
      b = EnvHeld.bound eh j
      nh : ¬ (yf ⊑ Bound.at b)
      nh (ws , q) = ex {Bound.at b} (trans (cong instant q) (trans (instant-⊕ yf ws) fi)) (∈-exI (Bound.under b (here refl)) refl)
      prem : ∀ {y′} → Outside Γ (Off (λ j → Ann (EnvHeld.bound eh j)) k yf) j y′ → ⊥
      prem o with outside-at Γ (Off (λ j → Ann (EnvHeld.bound eh j)) k yf) j o
      ... | _ , k′ , lo , (_ , ak , uk , nf) = nf (echo-go f J w k fa fk fi ex k′ (step-le f le lo) ak uk)
  ... | tri> _ _ gt = ⊥-elim (timer-alone J j gt w (e′ , ann-proper (EnvHeld.bound eh j) a v) (trans (instant-⊕ yf zs) fi))
  ... | tri≈ _ q _ with pos-inj J j (sym q)
  ...   | same = own zs a
    where
      own : ∀ ws {e″} → Ann (EnvHeld.bound eh J) (yf ⊕ ws) e″ → Fits k e″
      own [] ay = subst (Fits k) (sym (InvAt.func (AR.IA J) (subst (λ z → Ann (EnvHeld.bound eh J) z _) (⊕-identityʳ yf) ay) (proj₁ fa))) fk
      own (w′ ∷ ws) ay = ⊥-elim (unflat (AR.IA J) (proj₁ fa) ay (≺-ext yf ws) (w′ ∷ ws , refl))

  echo : ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
       → ∀ k {yf ef} → Proper (Ann (EnvHeld.bound eh J)) yf ef → Fits k ef → instant yf ≡ cascade t e l
       → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs y)
       → ∀ {Y} (j : Y ∈ Γ) {y e′} → Ann (EnvHeld.bound eh j) y e′ → yf ⊑ y → Fits k e′
  echo J w k fa fk fi ex j = echo-go (L.length Γ) J w k fa fk fi ex j (ℕP.m≤m+n _ (pos j))

  -- A TIMER OF A BINDER'S OWN WORLD OPENS ITS INSTANT IN THAT BINDER WITH
  -- A BEGIN, before any other shown row of the instant there: the first
  -- shown row of the instant opens it.  A silent row may come first.
  -- REFUTED: 5aaa509e before every row, silent ones too, by `coldˢ`'s subscription
  --   of its render's lane: that skip lies before the begin of the
  --   timer's instant it renders.
  timer-begun : ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
              → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs y)
              → ∀ {y x} → Ann (EnvHeld.bound eh J) y (out x) → instant y ≡ cascade t e l
              → ¬ ¬ (Σ Pos λ yf → Σ (AIE X) λ af → Ann (EnvHeld.bound eh J) yf (out af) × proj₂ af ≡ just (instEmit (mark begin) (nameOf yf))
                     × instant yf ≡ cascade t e l × (∀ {y′ e″} → Ann (EnvHeld.bound eh J) y′ e″ → Visible e″ → instant y′ ≡ cascade t e l → yf ≼ y′))
  timer-begun {X} J {t} {e} {l} w ex {y} ay iy κ =
    TF.first-begin unexempt ay iy λ (y₁ , a₁ , r₁ , op , i₁ , fst) → opens y₁ a₁ r₁ op i₁ fst
    where
      b = EnvHeld.bound eh J
      module TF = TimerFirst b
      I = cascade t e l

      -- The source's subscription and the outer bursts are exempt.
      unexempt : TF.Unexempt I
      unexempt {w} iw (here (_ , r)) = ex {w} iw (∈-exI (Bound.under b (here refl))
        (trans r (cong (_∙ []) (trans (instant-⊕ (Bound.at b ⊕ [ ix 1 ]) [ ix 1 ]) (instant-⊕ (Bound.at b) [ ix 1 ])))))
      unexempt {w} iw (there o) = ex {w} iw (sub-exI (λ i → Bound.under b (there i)) (ex-exI o))

      least : ∀ {y₁} → TF.Earliest I y₁ → ∀ {y′ e″} → Ann b y′ e″ → Visible e″ → instant y′ ≡ I → y₁ ≼ y′
      least fst a v i lt = fst a v lt i

      opens : ∀ y₁ (a₁ : AIE X) → Ann b y₁ (out a₁) → TF.Opens y₁ (proj₂ a₁) → instant y₁ ≡ I → TF.Earliest I y₁ → ⊥
      opens y₁ (r , _) r₁ (TF.o-begin refl) i₁ fst = κ (y₁ , _ , r₁ , refl , i₁ , least fst)
      opens y₁ (r , _) r₁ TF.o-sub          i₁ _   = plain-of eh J r₁ w-sub

  -- A begin row fits its instant's kind.
  begin-fits : ∀ {Y n} (x : AIE Y) → proj₂ x ≡ just (instEmit (mark begin) n) → Fits (begins n) (out x)
  begin-fits (_ , just _) refl = f-begin

  -- A TIMER BINDER'S END OF ITS TIMER'S INSTANT LIES PAST ITS FIRST BEGIN
  -- OF THE INSTANT: an end lies past a row of its instant, which a begin
  -- opens.
  end-begun : ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
            → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs y)
            → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant yE ≡ cascade t e l → ¬ ¬ Opened (EnvHeld.bound eh J) yE
  end-begun J w ex {yE} aE iE κ =
    TF.end-shown aE λ (y₀ , _ , a₀ , _ , i₀) →
      timer-begun J w ex a₀ (trans i₀ iE) λ (yf , af , fa , fb , fi , first) →
        κ (record { ann = aE ; vis = tt ; yf = yf ; first = subst (λ m → Ann b yf (out (proj₁ af , m))) fb fa
                  ; before = strict fa (first aE tt iE) ; same = trans fi (sym iE) })
    where
      b = EnvHeld.bound eh J
      module TF = TimerFirst b

      strict : ∀ {yf af} → Ann b yf (out af) → yf ≼ yE → yf ≺ yE
      strict {yf} fa le with ≼-split {yf} {yE} le
      ... | inj₁ lt = lt
      ... | inj₂ refl with InvAt.func (AR.IA J) fa aE
      ...   | ()

  -- The same, for a stream's exempt instants taking in the environment's,
  -- the end of the instant of a row of the stream not exempt.
  end-opened : ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
             → ∀ {cs′} → (∀ {y} → ExI cs y → ExI cs′ y) → ∀ {b} → ¬ ExI cs′ b
             → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant b ≡ instant yE → instant yE ≡ cascade t e l
             → ¬ ¬ Opened (EnvHeld.bound eh J) yE
  end-opened J w up {b} nx aE ib iE =
    end-begun J w (λ {y} iy x → nx (exI-root {y = y} {b} (cong (_∙ []) (trans iy (sym (trans ib iE)))) (up x))) aE iE

  -- A BINDER'S END OUTSIDE THE EXEMPT INSTANTS LIES UNDER A SHOWN ROW OF
  -- ITS INSTANT'S TIMER BINDER PAST THAT BINDER'S FIRST BEGIN of the
  -- instant: under a silent row, or the begin, a binder's rows fit its
  -- kind, which an end does not.
  under-timer : ∀ {Z} (K : Z ∈ Γ) {h} → Ann (EnvHeld.bound eh K) h end → ¬ ExI cs h
              → ¬ ¬ (Σ Set λ Y → Σ (Y ∈ Γ) λ J → Σ Pos λ r → r ⊑ h × Opened (EnvHeld.bound eh J) r
                     × Σ _ λ t → Σ _ λ e → Σ _ λ l → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
                     × instant r ≡ cascade t e l)
  under-timer K {h} aK nx κ = go (climb K (end , ann-proper (EnvHeld.bound eh K) aK tt) nx)
    where
      go : Timed h → ⊥
      go (timed J {y₀} (e₀ , p₀) u₀ i₀ {t} {e} {l} w r) = at e₀ p₀
        where
          I = cascade t e l
          i₁ : instant y₀ ≡ I
          i₁ = trans i₀ r

          ex : ∀ {y} → instant y ≡ I → ¬ ExI cs y
          ex {y} iy x = nx (exI-root (cong (_∙ []) (trans iy (sym r))) x)

          stop : ∀ k {ef} → Proper (Ann (EnvHeld.bound eh J)) y₀ ef → Fits k ef → ⊥
          stop k pf fk with echo J w k pf fk i₁ ex K aK u₀
          ... | ()

          at : ∀ e₀ → Proper (Ann (EnvHeld.bound eh J)) y₀ e₀ → ⊥
          at skip    pf = stop quiet pf f-skip
          at (pin _) pf = stop quiet pf f-pin
          at end     pf = end-begun J w ex (proj₁ pf) i₁ λ o → κ (_ , J , y₀ , u₀ , o , t , e , l , w , i₁)
          at (out x) pf = timer-begun J w ex (proj₁ pf) i₁ λ (yf , af , fa , fb , fi , first) → past fa fb fi (≼-split {yf} {y₀} (first (proj₁ pf) tt i₁))
            where
              past : ∀ {yf af} → Ann (EnvHeld.bound eh J) yf (out af) → proj₂ af ≡ just (instEmit (mark begin) (nameOf yf)) → instant yf ≡ I
                   → yf ≺ y₀ ⊎ yf ≡ y₀ → ⊥
              past {yf} {af} fa fb fi (inj₁ lt) =
                κ (_ , J , y₀ , u₀ , record { ann = proj₁ pf ; vis = tt ; yf = yf ; first = subst (λ m → Ann (EnvHeld.bound eh J) yf (out (proj₁ af , m))) fb fa
                                            ; before = lt ; same = trans fi (sym i₁) } , t , e , l , w , i₁)
              past {af = af} fa fb fi (inj₂ refl) = stop (begins (nameOf y₀)) (ann-proper (EnvHeld.bound eh J) fa tt) (begin-fits af fb)

  -- A binder has no row strictly under its own end.
  same-flat : ∀ {X Z} (i : X ∈ Γ) (K : Z ∈ Γ) → SameIx i K → ∀ {h} → Ann (EnvHeld.bound eh K) h end
            → ∀ {g₀ l zs} → g₀ ≡ h ⊕ (l ∷ zs) → BR i g₀ → ⊥
  same-flat i _ same aK eq (_ , ag , _) = InvAt.flat (AR.IA i) aK (subst (λ z → Ann (EnvHeld.bound eh i) z _) eq ag)

  -- No row of a binder bound outside another lies strictly under the
  -- other's end, in its world, which no hot its source reads lies under.
  newer-flat : ∀ {X Z} (i : X ∈ Γ) (K : Z ∈ Γ) → Outer K i → ∀ {h} → Ann (EnvHeld.bound eh K) h end
             → ∀ {g₀ l zs} → g₀ ≡ h ⊕ (l ∷ zs) → BR i g₀ → ⊥
  newer-flat i K o {h} aK {l = l} {zs} eq ri =
    proj₂ (ok-step (Bound.at bK) (Bound.ok bK)) (EnvHeld.outside eh K (outer-in Γ BR K i o ri))
      (w-map (EnvHeld.outside eh K) (EnvHeld.worlds eh K aK)) (⊑-inside (l ∷ zs , eq))
    where
      bK = EnvHeld.bound eh K
