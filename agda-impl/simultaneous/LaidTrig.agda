{-# OPTIONS --guardedness #-}

-- WHAT A RUN OF FLATMAP'S SCAN LEAVES OF THE OUTER IN ITS INSTANT, split
-- by what each row lies under in the outer's world: the outer's own
-- subscription or a timer it created, or a hot row it joined.  In its own
-- world the outer is the branch that begins the instant, and the scan's
-- outer counter holds its routes; in a hot's, its rows there lie under
-- the hot's, which the binders' tracking bounds.
module simultaneous.LaidTrig where

open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Unit using (tt)
open import Data.Nat using (ℕ)
open import Data.Empty using (⊥)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans; cong)
open import Data.Bool using (false; true)
open import Data.Nat using (z≤n)
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
import Relation.Nullary as Nl
open import Data.Empty using (⊥-elim)
open import Data.Sum using ([_,_]′)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻; ∈-∃++)
open import Data.List.Relation.Unary.Any using (here; there)
open import denotation.Position using (_≟ⁱ_; _∙_)
open import denotation.EmissionSet using (Ev; skip; pin; _≺_)
open import denotation.Read using (Run) renaming (_∷_ to _∷ᴿ_)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≺-irrefl; ≺-≼-≺)
open import simultaneous.SObs using (Flat; Branch; outerB; laneB; closeB)
open import simultaneous.InstEmit using (value; stop; over; outerOpen; outerClose; laneStart; laneDone; burstEnd; outerDone; subscribed; completed)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Instants using (btw)
open import simultaneous.Routed using (Held; Placed; Early; nameOf; Ex; c-over; nm; Valued; opos; Sync)
open import simultaneous.Shut using (r₀)
open import simultaneous.FlatSim using (tot)
open import simultaneous.FlatLanes using (BProj; end-last)
open import simultaneous.ScanAbove using (Good; Conv; Above; past-above)
open import simultaneous.Project using (run-prefix)
open import simultaneous.Layers using (run-tail; run-after; snoc-view; cursor-snoc) renaming (run-row to run-row∈)
open import simultaneous.CombSent using (src-op)
open import simultaneous.HeldConnect using (rootOf-ext; early-inst)
open import simultaneous.HeldSrc using (module CombSrc; open-mark)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; Label; _⊕_; ix; sub; root; _≟ᵖ_; fired; _▸_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; DenEnv; out; end; EmissionSet)
open import denotation.Read using (After; cursor)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; W; W⁼; step; timer; join; here; inW; _⊑_; ⊑-refl; ⊑-trans; ⊑-cmp; inside-⊑; ⊑-≼)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.Readings using (rootOf)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (cnt)
open import simultaneous.HeldIn using (Upto)
open import simultaneous.HeldComb using (ev; init; outRows; past; zero-trim; zero-tot; laid-begin; cnt-last; NoBegin; from-++)
open import simultaneous.HeldJoin using (nb-zero; is-begin)
open import simultaneous.LaneTot using (bproj-in; bproj-out)
open import simultaneous.Relations using (values)
open import Data.List.Relation.Unary.Any using (any?)
open import Data.Bool.Properties using (T?)
open import Relation.Nullary.Decidable using (_×-dec_)
open import denotation.Position using (inside)
open import simultaneous.HeldBase using (EnvHeld; Fresh; IH; module FlatHots)
open import simultaneous.Routed using (Early)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Input; opening; count)

------------------------------------------------------------------------
-- Where an instant comes from

-- What a row of a world lies under: the world's subscription, a step of
-- a timer created in it, or a hot row it joined.
data Origin (H : Pos → Set) (p : Pos) (y : Pos) : Set where
  o-self  : p ⊑ y → Origin H p y
  o-timer : ∀ {t e l} → W⁼ H p e → (fired t e ▸ l) ⊑ y → Origin H p y
  o-hot   : ∀ {h e} → H h → W⁼ H p e → (h ⊕ [ sub e ]) ⊑ y → Origin H p y

-- An anchor of a row's anchor is the row's.
origin-up : ∀ {H p x y} → x ⊑ y → Origin H p x → Origin H p y
origin-up xy (o-self a)      = o-self (⊑-trans a xy)
origin-up xy (o-timer w a)   = o-timer w (⊑-trans a xy)
origin-up xy (o-hot hh w a)  = o-hot hh w (⊑-trans a xy)

mutual
  origin : ∀ {H p y} → W H p y → Origin H p y
  origin (step {x} {l} w _)            = origin-up ([ l ] , refl) (origin⁼ w)
  origin (timer {e} {l} t w _ _)       = o-timer w (⊑-refl _)
  origin (join {h} {e} (inj₁ hh) w _ ) = o-hot hh w (⊑-refl _)
  origin (join {h} {e} (inj₂ wh) _ _)  = origin-up ([ sub e ] , refl) (origin wh)

  origin⁼ : ∀ {H p y} → W⁼ H p y → Origin H p y
  origin⁼ here    = o-self (⊑-refl _)
  origin⁼ (inW w) = origin w

------------------------------------------------------------------------
-- The outer, read off a run of the scan's source

module LaidTrig (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
                (s : Obs Timeline Γ A)
                (hs : ∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
                (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
                (env : DenEnv Δ) (cs : List Pos) (g : GoodEnv env) (eh : EnvHeld ρ env cs)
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
  open FlatHots m ρ op f s env p using (trig; c; σ₁; env₀; env′; tk; P; M; scanned; Laid)
  open CombSrc m ρ op f s env cs g eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (I₁; I-M; σ₁-run; named; done-closeB; met-before; close-over; module OS; module Inst)

  -- The outer, where the scan's source reads it.
  O : _
  O = enter (ev m trig env₀) (c ⊕ [ ix 1 ])

  -- `Laid`, for the outer's rows of an instant of one origin.
  LaidAt : (Pos → Set) → (Pos → Set) → Set
  LaidAt Or D = ∀ {rx rs ext} → Met M rx → rs ++ ext ≡ outRows op init rx → Met scanned rs → (∀ {k} → (k , end) ∈ rs → ⊥) → Upto D rs
              → proj₂ (cnt rs) ≡ 0 → ∀ {q} → (q , out (instEmit (mark begin) (proj₁ (cnt rs)))) ∈ rs
              → Σ (List Pos) λ ks → ∀ {k e} → O k e → After (cursor nothing rs) k → rootOf k ≡ rootOf q → Or k → k ∈ ks

  -- A row of the outer's own: below its subscription, or below a step of
  -- a timer made in its world.
  Own : Pos → Set
  Own k = (c ⊕ [ ix 1 ]) ⊑ k ⊎ Σ Pos λ e → Σ ℕ λ t → Σ Label λ l → W⁼ (Hots env₀) (c ⊕ [ ix 1 ]) e × (fired t e ▸ l) ⊑ k

  -- A row below a hot row the outer joined.
  Hot : Pos → Set
  Hot k = Σ Pos λ h → Σ Pos λ e → Hots env₀ h × W⁼ (Hots env₀) (c ⊕ [ ix 1 ]) e × (h ⊕ [ sub e ]) ⊑ k

  ----------------------------------------------------------------------
  -- The source run up to a row the scan's zero is read at

  module At (rx₀ : List (Pos × Ev (Maybe (Input B)))) (zz : Pos) (x : Maybe (Input B)) (rx₂ : List (Pos × Ev (Maybe (Input B))))
            (mt : Met M (rx₀ ++ (zz , out x) ∷ rx₂)) where
    open Inst rx₀ mt public using (In; in-name; name-in; in-root)

    rx₁ : List (Pos × Ev (Maybe (Input B)))
    rx₁ = rx₀ ++ (zz , out x) ∷ []

    mx₁ : Met M rx₁
    mx₁ = run-prefix rx₁ (subst (Met M) (sym (++-assoc rx₀ ((zz , out x) ∷ []) rx₂)) mt)

    row₁ : ∀ {k e} → (k , e) ∈ rx₁ → M k e
    row₁ i = proj₁ (run-row∈ mx₁ i)

    -- Every row met is the last or before it.
    upto : ∀ {k e} → (k , e) ∈ rx₁ → k ≡ zz ⊎ k ≺ zz
    upto i with ∈-++⁻ rx₀ i
    ... | inj₁ i₀            = inj₂ (met-before rx₀ mt i₀)
    ... | inj₂ (here refl)   = inj₁ refl
    ... | inj₂ (there ())

    -- What the scan's state past the run leaves of the outer's routes.
    S : Flat Pos
    S = proj₁ (past op init rx₁)

    -- AN OVER OF THE INSTANT MET, and THE CLOSER'S `outerDone` OF IT.
    Ov : Set
    Ov = Σ Pos λ k → Σ Branch λ b → Σ Pos λ n → (k , out (just (inj₁ (b , instEmit (mark over) n)))) ∈ rx₁ × In k

    Left : Set
    Left = Σ Pos λ k → Σ Pos λ n → (k , out (just (inj₁ (closeB , instEmit (mark outerDone) n)))) ∈ rx₁ × In k

    -- The instant begun at the scan, by a row the source met.
    Began : Set
    Began = Σ Pos λ z₀ → Σ Branch λ b → (z₀ , out (just (inj₁ (b , instEmit (mark begin) (nameOf zz))))) ∈ rx₁

    -- The outer's own rows of the instant past the last row met.
    Past : Set
    Past = Σ (List Pos) λ ks → ∀ {k e} → O k e → zz ≺ k → In k → Own k → k ∈ ks

    postulate
      -- PAST ITS OWN OVER IN AN EXEMPT BURST the outer has finitely many
      -- rows of the instant.
      own-over-ex   : tot S ≡ 0 → Began → ∀ {y′ n} → (y′ ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark over) n)))) ∈ rx₁
                    → In (y′ ⊕ [ sub OS.J ]) → Ex cs y′ → Past
      -- PAST A LANE'S OVER OF ITS INSTANT the outer has finitely many rows
      -- of it.
      own-over-lane : tot S ≡ 0 → Began → ∀ {k n} → (k , out (just (inj₁ (laneB , instEmit (mark over) n)))) ∈ rx₁ → In k → Past
      -- PAST THE CLOSER'S `outerDone` OF ITS INSTANT the outer has ended
      -- there, and finitely many rows of it follow.
      own-left    : tot S ≡ 0 → Began → Left → Past
      -- AN INSTANT THE OUTER HAS NOT BEGUN, the scan begun and emptied:
      -- finitely many of the outer's own rows of it follow.
      own-unbegun : tot S ≡ 0 → Began → ∀ {rs′} → BProj outerB (opening {A} {B}) OS.J rx₁ rs′ → Met σ₁ rs′
                  → (∀ {b′ n} → (b′ , out (instEmit (mark begin) n)) ∈ rs′ → In b′ → ⊥) → Past

    private
      data DoneV : Ev (Maybe (Input B)) → Set where
        is-done  : ∀ n → DoneV (out (just (inj₁ (closeB , instEmit (mark outerDone) n))))
        not-done : ∀ {e} → (∀ {n} → e ≡ out (just (inj₁ (closeB , instEmit (mark outerDone) n))) → ⊥) → DoneV e

      done-v : ∀ e → DoneV e
      done-v (out (just (inj₁ (closeB , instEmit (mark outerDone) n))))    = is-done n
      done-v (out (just (inj₁ (closeB , instEmit (mark begin) _))))        = not-done λ ()
      done-v (out (just (inj₁ (closeB , instEmit (mark stop) _))))         = not-done λ ()
      done-v (out (just (inj₁ (closeB , instEmit (mark over) _))))         = not-done λ ()
      done-v (out (just (inj₁ (closeB , instEmit (mark outerOpen) _))))    = not-done λ ()
      done-v (out (just (inj₁ (closeB , instEmit (mark outerClose) _))))   = not-done λ ()
      done-v (out (just (inj₁ (closeB , instEmit (mark laneStart) _))))    = not-done λ ()
      done-v (out (just (inj₁ (closeB , instEmit (mark (laneDone _)) _)))) = not-done λ ()
      done-v (out (just (inj₁ (closeB , instEmit (mark burstEnd) _))))     = not-done λ ()
      done-v (out (just (inj₁ (closeB , instEmit (mark subscribed) _))))   = not-done λ ()
      done-v (out (just (inj₁ (closeB , instEmit (mark completed) _))))    = not-done λ ()
      done-v (out (just (inj₁ (closeB , instEmit (value _) _))))           = not-done λ ()
      done-v (out (just (inj₁ (outerB , _))))                              = not-done λ ()
      done-v (out (just (inj₁ (laneB , _))))                               = not-done λ ()
      done-v (out (just (inj₂ _)))                                         = not-done λ ()
      done-v (out nothing)                                                 = not-done λ ()
      done-v end                                                           = not-done λ ()
      done-v skip                                                          = not-done λ ()
      done-v (pin _)                                                       = not-done λ ()

      NoLeft : List (Pos × Ev (Maybe (Input B))) → Set
      NoLeft r = ∀ {k n} → (k , out (just (inj₁ (closeB , instEmit (mark outerDone) n)))) ∈ r → In k → ⊥

      left? : ∀ r → (Σ Pos λ k → Σ Pos λ n → (k , out (just (inj₁ (closeB , instEmit (mark outerDone) n)))) ∈ r × In k) ⊎ NoLeft r
      left? [] = inj₂ λ ()
      left? ((k , e) ∷ r) with left? r
      ... | inj₁ (k′ , n , i , ik) = inj₁ (k′ , n , there i , ik)
      ... | inj₂ nl with done-v e
      ...   | not-done nd = inj₂ λ { (here refl) _ → nd refl ; (there i) ik → nl i ik }
      ...   | is-done n with instantOf k ≟ⁱ instantOf zz
      ...     | Nl.yes ik = inj₁ (k , n , here refl , ik)
      ...     | Nl.no nk  = inj₂ λ { (here refl) ik → nk ik ; (there i) ik → nl i ik }

      -- Past a row in the instant, only rows in it.
      conv : Conv In rx₁
      conv r₁ {k} {e} r₂ eq ik {k′} {e′} i′ =
        [ (λ e₁ → cong instantOf e₁) , (λ k′z → trans (btw k k′ zz kk′ k′z ik) ik) ]′ (upto (subst ((k′ , e′) ∈_) (sym eq) (∈-++⁺ʳ r₁ (there i′))))
        where
          tail-at : Met M (r₁ ++ (k , e) ∷ r₂) → Run M (just k) r₂
          tail-at mt″ with run-tail r₁ mt″
          ... | _ ∷ᴿ rn = rn

          kk′ : k ≺ k′
          kk′ = run-after (tail-at (subst (Met M) eq mx₁)) i′

      good : NoLeft rx₁ → ∀ {k e} → (k , e) ∈ rx₁ → Good (nameOf zz) In Ov k e
      good nl {k} i = record
        { beg = λ { refl → (λ e → name-in {k} (trans (sym (named (row₁ i))) e)) , (λ ik → trans (named (row₁ i)) (in-name {k} ik)) }
        ; ov  = λ { ik refl → k , _ , _ , i , ik }
        ; nod = λ { ik refl → nod′ i ik } }
        where
          nod′ : ∀ {b n} → (k , out (just (inj₁ (b , instEmit (mark outerDone) n)))) ∈ rx₁ → In k → ⊥
          nod′ i′ ik with done-closeB (row₁ i′)
          ... | refl = nl i′ ik

      start : Above (nameOf zz) In Ov (proj₁ (init {B})) r₀ rx₁
      start = record { live = λ _ → inj₁ refl ; below = λ e → e , inj₂ z≤n ; ahead = ahead }
        where
          ahead : root ≡ nameOf zz → ∀ {k e} → (k , e) ∈ rx₁ → In k
          ahead e i with ∈-++⁻ rx₀ i
          ... | inj₁ i₀          = in-root e i₀
          ... | inj₂ (here refl) = refl
          ... | inj₂ (there ())

      outer≤tot : Flat.outer S ℕ.≤ tot S
      outer≤tot = ℕP.≤-trans (ℕP.m≤m+n _ (Flat.lanes S)) (ℕP.≤-trans (ℕP.m≤m+n _ (Flat.held S)) (ℕP.m≤m+n _ (Flat.parked S)))

      f≢t : false ≡ true → ⊥
      f≢t ()

      -- THE SCAN HOLDS AT LEAST THE OUTER'S ROUTES OF THE INSTANT: empty,
      -- it leaves the outer none, unless an over spent it.
      outer-zero : tot S ≡ 0 → NoLeft rx₁ → ∀ {rs′} → BProj outerB (opening {A} {B}) OS.J rx₁ rs′
                 → proj₁ (cnt rs′) ≡ nameOf zz → proj₂ (cnt rs′) ≡ 0 ⊎ Ov
      outer-zero t0 nl {rs′} pr e with Above.below fin e
        where
          fin : Above (nameOf zz) In Ov S (cnt rs′) []
          fin = past-above OS.J op init r₀ rx₁ rs′ (λ r₁ r₂ eq → end-last I-M r₁ (subst (Met M) eq mx₁)) pr (good nl) conv start
      ... | a , inj₁ sp = inj₂ ([ (λ f → ⊥-elim (f≢t (trans (sym f) sp))) , (λ o → o) ]′ (Above.live fin a))
        where
          fin : Above (nameOf zz) In Ov S (cnt rs′) []
          fin = past-above OS.J op init r₀ rx₁ rs′ (λ r₁ r₂ eq → end-last I-M r₁ (subst (Met M) eq mx₁)) pr (good nl) conv start
      ... | _ , inj₂ le = inj₁ (ℕP.n≤0⇒n≡0 (ℕP.≤-trans le (ℕP.≤-trans outer≤tot (ℕP.≤-reflexive t0))))

      -- A row of a run met lies before every later one.
      run-before : ∀ {X} {t : EmissionSet X} r₁ {z e r₂} → Met t (r₁ ++ (z , e) ∷ r₂) → ∀ {k e′} → (k , e′) ∈ r₁ → k ≺ z
      run-before {t = t} r₁ {z} {e} {r₂} mt i with ∈-∃++ i
      ... | a₁ , b₁ , refl with run-tail a₁ (subst (Met t) (++-assoc a₁ _ ((z , e) ∷ r₂)) mt)
      ...   | _ ∷ᴿ rn = run-after rn (∈-++⁺ʳ b₁ (here refl))

      after-all : ∀ {X} (r : List (Pos × Ev X)) {k} cur → After cur k → (∀ {y′ e′} → (y′ , e′) ∈ r → y′ ≺ k) → After (cursor cur r) k
      after-all []            cur a h = a
      after-all ((y′ , _) ∷ r) cur a h = after-all r (just y′) (h (here refl)) (λ i → h (there i))

      -- Every row of the outer's run lies before the last row met.
      before-zz : ∀ {rs′} → BProj outerB (opening {A} {B}) OS.J rx₁ rs′ → ∀ {y′ e′} → (y′ , e′) ∈ rs′ → y′ ≺ zz
      before-zz pr {y′} i with bproj-out pr i
      ... | _ , _ , j = [ (λ e₁ → subst (y′ ≺_) e₁ (≺-ext y′ [])) , (λ lt → ≺-trans {y′} {y′ ⊕ [ sub OS.J ]} {zz} (≺-ext y′ []) lt) ]′ (upto j)

    private
      -- No begin leaves a count of none at none.
      nb-zero* : ∀ {X} c (r : List (Pos × Ev (IE X))) → proj₂ c ≡ 0 → NoBegin r → proj₂ (L.foldl count c (values r)) ≡ 0
      nb-zero* c []               z _  = z
      nb-zero* c ((_ , out x) ∷ r) z nb = nb-zero* (count c x) r (nb-zero x c z λ { is-begin → nb (here refl) }) (λ i → nb (there i))
      nb-zero* c ((_ , end) ∷ r)   z nb = nb-zero* c r z (λ i → nb (there i))
      nb-zero* c ((_ , skip) ∷ r)  z nb = nb-zero* c r z (λ i → nb (there i))
      nb-zero* c ((_ , pin _) ∷ r) z nb = nb-zero* c r z (λ i → nb (there i))

      0≢s : ∀ {k} → 0 ≡ ℕ.suc k → ⊥
      0≢s ()

      ex? : ∀ cs′ y → Nl.Dec (Ex cs′ y)
      ex? cs′ y = any? (λ c′ → T? (inside c′ y) ×-dec (rootOf y ≟ᵖ rootOf c′)) cs′

      -- An over lies in no burst subscribed before its instant's over.
      no-sync : ∀ {c′ y′} → Early c′ → Valued (rootOf y′) × opos (rootOf y′) ⊑ y′ → Sync c′ y′ → ⊥
      no-sync {c′} {y′} ec (v , oy) (ins , rt) with ec (subst Valued rt v)
      ... | lt , nsub with ⊑-cmp c′ (opos (rootOf c′)) (inside-⊑ c′ y′ ins) (subst (λ r → opos r ⊑ y′) rt oy)
      ...   | inj₁ co = nsub co
      ...   | inj₂ oc = ≺-irrefl {c′} (≺-≼-≺ {c′} {opos (rootOf c′)} {c′} lt (⊑-≼ {opos (rootOf c′)} {c′} oc))

      -- AT ITS OWN OVER THE OUTER'S COUNT EMPTIES: a carried row, the over
      -- finds a route begun, and leaves none.
      over-rest : ∀ r₁ {y′ n} r₂ → Met σ₁ (r₁ ++ (y′ , out (instEmit (mark over) n)) ∷ r₂) → Nl.¬ Ex ((c ⊕ [ ix 1 ]) ∷ p ∷ cs) y′
                → In (y′ ⊕ [ sub OS.J ]) → y′ ≺ zz → Past
      over-rest r₁ {y′} {n} r₂ rσ nx iy yz with Held.covered H₁ (σ₁-run rσ) r₁ r₂ refl c-over nx | cnt-last r₀ r₁
      ... | kk , cov | inj₁ (nb , _) = ⊥-elim (0≢s (trans (sym (nb-zero* r₀ r₁ refl nb)) (cong proj₂ cov)))
      ... | kk , cov | inj₂ (s₁ , b , s₂ , eq , _) =
        let pre  = r₁ ++ (y′ , out (instEmit (mark over) n)) ∷ []
            mp   = run-prefix pre (subst (Met σ₁) (sym (++-assoc r₁ ((y′ , out (instEmit (mark over) n)) ∷ []) r₂)) rσ)
            cpre = from-++ r₀ r₁ ((y′ , out (instEmit (mark over) n)) ∷ [])
            b∈   = subst (_ ∈_) (sym eq) (∈-++⁺ʳ s₁ (here refl))
            bq   = subst (λ n′ → (b , out (instEmit (mark begin) n′)) ∈ pre) (sym (cong proj₁ cpre)) (∈-++⁺ˡ b∈)
            nb′  = trans (sym (Held.named H₁ (proj₁ (run-row∈ (σ₁-run rσ) (∈-++⁺ˡ b∈)))))
                     (trans (cong proj₁ cov) (trans (cong nm (sym (rootOf-ext y′ [ sub OS.J ]))) (in-name {y′ ⊕ [ sub OS.J ]} iy)))
            ib   = name-in {b} nb′
            (ks , h) = Held.rest H₁ (σ₁-run mp) (cong proj₂ cpre) bq
        in ks , λ {k′} r zk ik _ → h r (subst (λ c′ → After c′ k′) (sym (cursor-snoc nothing r₁)) (≺-trans {y′} {zz} {k′} yz zk))
                                     (cong (_∙ []) (trans ik (sym ib)))

    -- AN OVER OF THE OUTER'S OWN EMPTIES ITS COUNT of the instant: past it
    -- the outer's own `rest` bounds its rows.  The closer sends no over.
    own-over : tot S ≡ 0 → Began → Ov → Past
    own-over t0 bg (k , laneB , n , i , ik) = own-over-lane t0 bg i ik
    own-over t0 bg (k , closeB , n , i , ik) with ∈-∃++ i
    ... | a₁ , b₁ , eq = ⊥-elim (close-over a₁ (subst (Met M) eq mx₁))
    own-over t0 bg (k , outerB , n , i , ik)
      with OS.run′ (subst (λ d → Run (enter d P) nothing rx₁) (src-op tk env′ m) mx₁)
    ... | rs′ , pr , rσ , _ with bproj-in pr i
    ...   | y′ , x′ , refl , e₂ , j with open-mark (sym e₂) (λ ())
    ...     | refl with ex? ((c ⊕ [ ix 1 ]) ∷ p ∷ cs) y′
    ...       | Nl.yes (here sy)         = ⊥-elim (no-sync (early-inst [ ix 1 ] (early-inst [ ix 0 ] ep)) (Held.late H₁ (proj₁ (run-row∈ (σ₁-run rσ) j))) sy)
    ...       | Nl.yes (there (here sy)) = ⊥-elim (no-sync ep (Held.late H₁ (proj₁ (run-row∈ (σ₁-run rσ) j))) sy)
    ...       | Nl.yes (there (there ex)) = own-over-ex t0 bg i ik ex
    ...       | Nl.no nx with before-zz pr j | ∈-∃++ j
    ...         | yz | r₁ , r₂ , refl = over-rest r₁ r₂ rσ nx ik yz

    -- THE OUTER'S OWN ROWS PAST THE LAST ROW MET: where its count is of the
    -- instant, begun, the scan's empty count leaves it none, and the
    -- outer's own `rest` bounds them.
    own : tot S ≡ 0 → Began → Past
    own t0 bg with left? rx₁
    ... | inj₁ lf = own-left t0 bg lf
    ... | inj₂ nl with OS.run′ (subst (λ d → Run (enter d P) nothing rx₁) (src-op tk env′ m) mx₁)
    ...   | rs′ , pr , rσ , _ with cnt-last r₀ rs′
    ...     | inj₁ (nb , _) = own-unbegun t0 bg pr rσ (λ i _ → nb i)
    ...     | inj₂ (r₁ , b″ , r₂ , eq , nb₂) with instantOf b″ ≟ⁱ instantOf zz
    ...       | Nl.no nb″ = own-unbegun t0 bg pr rσ later
      where
        later : ∀ {b′ n} → (b′ , out (instEmit (mark begin) n)) ∈ rs′ → In b′ → ⊥
        later {b′} i ib′ with ∈-++⁻ r₁ (subst (_ ∈_) eq i)
        ... | inj₂ (here refl) = nb″ ib′
        ... | inj₂ (there j)   = nb₂ j
        ... | inj₁ j = nb″ (trans (btw b′ b″ zz (run-before r₁ r₁b j) (before-zz pr (subst (_ ∈_) (sym eq) (∈-++⁺ʳ r₁ (here refl)))) ib′) ib′)
          where
            r₁b : Run σ₁ nothing (r₁ ++ (b″ , out (instEmit (mark begin) (proj₁ (cnt rs′)))) ∷ r₂)
            r₁b = subst (Met σ₁) eq rσ
    ...       | Nl.yes ib″ with outer-zero t0 nl pr (trans (Held.named H₁ (proj₁ (run-row∈ (σ₁-run rσ) b∈))) (in-name {b″} ib″))
      where
        b∈ : (b″ , out (instEmit (mark begin) (proj₁ (cnt rs′)))) ∈ rs′
        b∈ = subst (_ ∈_) (sym eq) (∈-++⁺ʳ r₁ (here refl))
    ...         | inj₂ ov = own-over t0 bg ov
    ...         | inj₁ z′ with Held.rest H₁ (σ₁-run rσ) z′ (subst (_ ∈_) (sym eq) (∈-++⁺ʳ r₁ (here refl)))
    ...           | ks , h = ks , λ {k} r zk ik _ → h r (after-all rs′ nothing tt (λ {y′} i → ≺-trans {y′} {zz} {k} (before-zz pr i) zk)) (cong (_∙ []) (trans ik (sym ib″)))

  -- IN ITS OWN WORLD THE OUTER BEGINS THE INSTANT, and the scan's outer
  -- counter holds its routes: the scan empties only once the outer's
  -- count does, or past an over or its end.
  trig-own : ∀ {D} → LaidAt Own D
  trig-own {D} {rx} {rs} {ext} mx eq mt ne up z {q₀} bq with snoc-view rs
  ... | inj₁ refl with bq
  ...   | ()
  trig-own {D} {rx} {rs} {ext} mx eq mt ne up z {q₀} bq | inj₂ (rs₀ , (y , e) , refl)
    with zero-trim op init r₀ rx rs₀ ext (trans (sym (++-assoc rs₀ ((y , e) ∷ []) ext)) eq) (λ { refl → ne (∈-++⁺ʳ rs₀ (here refl)) }) z
  ... | rx₀ , zz , x , rx₂ , refl , (j , refl) , (ext′ , lo) , ce
    with laid-begin op (rx₀ ++ (zz , out x) ∷ []) (subst (_ ∈_) lo (subst (_ ∈_) (++-assoc rs₀ ((y , e) ∷ []) ext′) (∈-++⁺ˡ bq)))
  ... | z₀ , b₀ , j₀ , iz₀ , refl with instantOf z₀ ≟ⁱ instantOf zz
  ...   | Nl.no nz = [] , λ r ak rk _ → ⊥-elim (nz (in-z₀ r ak rk))
    where
      open At rx₀ zz x rx₂ mx using (upto)

      in-z₀ : ∀ {k e′} → O k e′ → After (cursor nothing (rs₀ ++ (zz ⊕ (ix 1 ∷ ix j ∷ []) , e) ∷ [])) k → rootOf k ≡ rootOf (z₀ ⊕ (ix 1 ∷ ix j₀ ∷ []))
            → instantOf z₀ ≡ instantOf zz
      in-z₀ {k} _ ak rk =
        let zk = ≺-trans {zz} {zz ⊕ (ix 1 ∷ ix j ∷ [])} {k} (≺-ext zz {ix 1} (ix j ∷ [])) (subst (λ c′ → After c′ k) (cursor-snoc nothing rs₀) ak)
            ik = trans (cong instantOf rk) (cong instantOf (rootOf-ext z₀ (ix 1 ∷ ix j₀ ∷ [])))
        in [ (λ e₁ → cong instantOf e₁) , (λ lt → sym (btw z₀ zz k lt zk (sym ik))) ]′ (upto iz₀)
  ...   | Nl.yes iz =
    let open At rx₀ zz x rx₂ mx
        t0 = zero-tot op rx₁ (trans (cong proj₂ (sym ce)) z)
        bg = z₀ , b₀ , subst (λ n → (z₀ , out (just (inj₁ (b₀ , instEmit (mark begin) n)))) ∈ rx₁) (trans (named (row₁ iz₀)) (in-name {z₀} iz)) iz₀
        (ks , h) = own t0 bg
    in ks , λ {k} r ak rk ow →
      let zk = ≺-trans {zz} {zz ⊕ (ix 1 ∷ ix j ∷ [])} {k} (≺-ext zz {ix 1} (ix j ∷ [])) (subst (λ c′ → After c′ k) (cursor-snoc nothing rs₀) ak)
          ik = trans (cong instantOf rk) (trans (cong instantOf (rootOf-ext z₀ (ix 1 ∷ ix j₀ ∷ []))) iz)
      in h r zk ik ow

  postulate
    -- IN A HOT'S INSTANT THE OUTER'S ROWS LIE UNDER THE HOT'S: past the
    -- scan's zero finitely many of those, none a value, each answered
    -- with finitely many rows.
    trig-hot : ∀ {D} → LaidAt Hot D

  laid-trig : ∀ {D} → Laid D O
  laid-trig {D} {rx} {rs} {ext} mx eq mt ne up z {q} bq = proj₁ own′ ++ proj₁ hh , λ r a rk → from (origin (InvAt.world I₁ r)) r a rk
    where
      own′ = trig-own {D} {rx} {rs} {ext} mx eq mt ne up z {q} bq
      hh   = trig-hot {D} {rx} {rs} {ext} mx eq mt ne up z {q} bq
      from : ∀ {k e} → Origin (Hots env₀) (c ⊕ [ ix 1 ]) k → O k e → After (cursor nothing rs) k → rootOf k ≡ rootOf q → k ∈ proj₁ own′ ++ proj₁ hh
      from (o-self a′)                r a rk = ∈-++⁺ˡ (proj₂ own′ r a rk (inj₁ a′))
      from (o-timer {t} {e} {l} w a′) r a rk = ∈-++⁺ˡ (proj₂ own′ r a rk (inj₂ (e , t , l , w , a′)))
      from (o-hot {h} {e} hh′ w a′)   r a rk = ∈-++⁺ʳ (proj₁ own′) (proj₂ hh r a rk (h , e , hh′ , w , a′))
