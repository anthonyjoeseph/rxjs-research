{-# OPTIONS --guardedness #-}

-- WHERE A BEGIN THE READER SENDS OF A TIMER BINDER'S INSTANT CAME FROM,
-- outside the exempt instants: a binder's row of that instant the
-- reader's world joined, past where the binder's tracker reads, holding
-- the instant's name, and the begin below it (`begin-read`).
--
-- The begin is the outer's or a lane's (the closer sends none).  Its
-- branch's world reached the instant from its subscription, which is
-- exempt; from a timer of its own, which no binder timer shares
-- (`timer-outer`, `timer-lane`); or from a hot row.  A hot row of the
-- trigger's is exempt; a binder's is the row sought, unless it is
-- silent, under which nothing begins (`begin-quiet`).  A binder's end
-- stands for the annotation's nothing just before it.
module simultaneous.BeginRead where

import Data.List as L
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _<_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Bool using (true; _∨_)
open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥)
open import Function using (Equivalence; case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; Instant; root; _≟ᵖ_; ix; sub; last; _⊕_; _∙_; cascade; fired; _▸_; instant)
open import denotation.Events using (Timeline; fresh; <ᵖ-part)
open import denotation.EmissionSet using (DenEnv; EmissionSet; Ev; out; end; skip; pin; enter; hot; _≺_; Proper; Silent; hush; held)
open import denotation.Laws.Truth using (instant-⊕)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; W; _⊑_; ⊑-refl; ⊑-trans; ⊑-snoc⁺; ⊑-≼; ⊑-inside; ⊕-assoc;
  Real; real-init; real-last; world-after; world-after⁼)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≺-≼-≺; ≼-antisym)
open import denotation.Laws.Modulus using (≺-irrefl)
open import simultaneous.HeldBase using (module OffAt; f-begin)
open import simultaneous.SObs using (lone; module Elaborate; outerB; laneB; closeB)
open import simultaneous.InstEmit using (Mark; instEmit; mark; value; begin; completed; laneDone; outerDone; outerOpen)
open import simultaneous.Routed using (Held; Routing; Early; Placed; ExI; atI; pastI; nm; name-inst)
open import simultaneous.Counts using (s-value; s-done)
open import simultaneous.LaneSplit using (Ln)
open import simultaneous.AnnHolds using (module Holds)
open import simultaneous.HeldBase using (Vis; v-value; v-end)
open import simultaneous.HeldRead using (Rl)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldBase using (EnvHeld; FirstBegun; IH; Fresh; Bound; Ann; module Binds; Outside; under-root; Binders; Off; Kind; FitsI; binder)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.WorldInst using (from; f-root; f-timer; f-hot; w-map)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.Relations using (Met)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.HeldEnd using (module CombEnd)
open import simultaneous.HeldRead using (ann-end; module AnnConn)
open import simultaneous.HeldBack using (ann-proper; src-ann-end)
open import simultaneous.LaneQueued using (module Queued)
open import simultaneous.TrackHeld using (module CombTrack; jt-⊑)
open import simultaneous.TrackShows using (Jt)
open import simultaneous.LaneFirst using (in-binders; module LaneFirst)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.HeldBase using (Fits; f-skip; f-pin; f-mark; plain-of; Outer; outer-ind; echo-of; Rows; root-inst)
open import simultaneous.HeldBack using (ann-proper; module AnnRun)
open import simultaneous.LaneFirst using (outside-of; outside-at; pos-inj; SameIx; same)
open import simultaneous.TrackShows using (pos)
open import simultaneous.Sends using (w-in)
open import denotation.Laws.Worlds using (step; here; inW; plain-ix; W⁼; ⊕-identityʳ; join)
open import simultaneous.CombSent using (c-close; c-done)
open import denotation.Laws.Truth using (instant-⊑)
open import denotation.Read using (Visible)
import Data.List.Relation.Unary.Any as Any
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Data.Unit using (tt)
open import Data.Empty using (⊥-elim)
open import simultaneous.LaneHelp using (empty-at)
open import denotation.Laws.Worlds using (⊑-snoc; ⊑-cmp)
open import simultaneous.HeldBase using (echo-sort)
open import denotation.Laws using (good-cons)
open import simultaneous.FlatBegun using (eh-there; echo-trigger)
open import simultaneous.HeldBase using (FitsS; s-skip; s-pin; s-begin; s-mark; i-skip; i-pin; i-begin; i-mark; fits-or)
open import simultaneous.Sends using (shape; ashape; w-done; en-lane; en-outer; Ender; Sort; NoWrap; d-value; d-end)
open import simultaneous.LaneFrom using (module LaneFrom)
open import simultaneous.HeldBase using (ev-undone; eh-u)
open import simultaneous.HeldConnect using (early-inst)
open import denotation.Laws.Worlds using (ok-step)
open import Data.Nat.Induction using (<-wellFounded)
open import Induction.WellFounded using (Acc; acc)
open import Data.List.Relation.Unary.Any using (there)
open import simultaneous.Sends using (root-⊑; OwnRow)
open import denotation.Laws.Worlds using (Disj; timer)
open import denotation.Laws.Hush using (mono)
open import denotation.Laws.Count using (⊑?)
open import simultaneous.LaneLocal using (inv-ev)
open import Data.Unit using (⊤)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; holds; opening; closing; elab)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using () renaming (past to routes-past)

-- A ROW OF A STREAM'S OWN WORLD WITH A HOT ROW ABOVE IT LIES UNDER THE
-- SUBSCRIPTION, and the hot row above the subscription: the first own row
-- below the hot row would be a world row below a hot row.
mutual
  own-down : ∀ {H p h y} → Disj H p → H h → W (λ _ → ⊥) p y → h ⊑ y → p ⊑ y × h ⊑ p
  own-down {p = p} dj hh (step {x} {l} x′ pl) hy with ⊑-snoc x hy
  ... | inj₁ hx   = let (px , hp) = own-down⁼ dj hh x′ hx in ⊑-trans {p} px (⊑-snoc⁺ x) , hp
  ... | inj₂ refl = ⊥-elim (dj hh (mono (step x′ pl)) (⊑-inside {x ⊕ [ l ]} (⊑-refl (x ⊕ [ l ]))))
  own-down dj hh (timer t x′ lt pl) hy = ⊥-elim (dj hh (mono (timer t x′ lt pl)) (⊑-inside (root-⊑ hy)))
  own-down dj hh (join (inj₁ ()) x′ lt) hy
  own-down {p = p} dj hh (join {h′} {e} (inj₂ w′) x′ lt) hy with ⊑-snoc h′ hy
  ... | inj₁ hx   = let (ph , hp) = own-down dj hh w′ hx in ⊑-trans {p} ph (⊑-snoc⁺ h′) , hp
  ... | inj₂ refl = ⊥-elim (dj hh (mono (join (inj₂ w′) x′ lt)) (⊑-inside {h′ ⊕ [ sub e ]} (⊑-refl (h′ ⊕ [ sub e ]))))

  own-down⁼ : ∀ {H p h y} → Disj H p → H h → W⁼ (λ _ → ⊥) p y → h ⊑ y → p ⊑ y × h ⊑ p
  own-down⁼ {p = p} dj hh here    hy = ⊑-refl p , hy
  own-down⁼ dj hh (inW w) hy = own-down dj hh w hy

module BeginRead (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs) (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a)) (hs : ∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s) (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p) (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs)) (T₁ : FirstBegun eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p)) (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p)) (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p)) (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p)) (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀₀ m ρ op f s env p)) (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p)) (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open Binds eh using (BR; BH; bh-env)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ hiding (lane-named)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open CombEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (⊑-inst)
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Tt; T₀)
  open LaneFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (inst-≺; jt-inst; tt-inst)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (HO; LH; ho-h; ok-o; lane-ok; bh-lh; lane-reads; outer-reads;
    Quiet; q-mark; q-skip; q-pin; LRow; l-shuts; l-end; Opener; o-lane; o-outer; o-done; o-close)
  open Queued m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (module CH)

  -- A WORLD POSITION A ROW OF THE SCAN'S OUTER OR LANES REACHES LIES PAST
  -- EVERY ROW UNDER THE SCAN'S SUBSCRIPTION, so past every tracker.
  P≺o : ∀ zs → (P ⊕ zs) ≺ (c ⊕ [ ix 1 ])
  P≺o zs = subst (_≺ (c ⊕ [ ix 1 ])) (sym (trans (⊕-assoc p₀₀ [ ix 0 ] zs) (trans (⊕-assoc p₀ [ ix 0 ] (ix 0 ∷ zs)) (⊕-assoc c [ ix 0 ] (ix 0 ∷ ix 0 ∷ zs)))))
    (Equivalence.from T-≡ (<ᵖ-part c {ix 0} {ix 1} (ix 0 ∷ ix 0 ∷ zs) [] refl))

  P⊑Jt : ∀ {Y} (Js : Y ∈ Γ) → P ⊑ Jt Js Tt
  P⊑Jt Js = ⊑-trans {P} (⊑-trans {P} (⊑-trans {P} (⊑-trans {P} (⊑-snoc⁺ P) (⊑-snoc⁺ (P ⊕ [ ix 0 ]))) (⊑-snoc⁺ T₀)) (⊑-snoc⁺ (T₀ ⊕ [ ix 0 ]))) (jt-⊑ Js Tt)

  jt-past : ∀ {Y} (Js : Y ∈ Γ) {x} → (∀ zs → (P ⊕ zs) ≺ x) → Jt Js Tt ≺ x
  jt-past Js {x} past = let (zs , eq) = P⊑Jt Js in subst (_≺ x) (sym eq) (past zs)

  -- An RO row lies past the lanes' outer's subscription, and so does a
  -- lane's subscription: its value's, or past a queued value's.
  ro-late : ∀ {Q a} → RO Q (out a) → (p₀₀ ⊕ [ ix 1 ]) ≺ Q
  ro-late r = world-after (InvAt.world I-RO r) (InvAt.real I-RO r)

  sub-late : ∀ {Q a k e₀} (xo : RO Q (out a)) (l : RV.Lane op Q a k e₀) → (p₀₀ ⊕ [ ix 1 ]) ≺ sub-at xo l
  sub-late {Q} xo l = go (sub-at xo l ≟ᵖ (Q ⊕ [ ix 1 ]))
    where
    go : Dec (sub-at xo l ≡ Q ⊕ [ ix 1 ]) → (p₀₀ ⊕ [ ix 1 ]) ≺ sub-at xo l
    go (yes eq) = subst ((p₀₀ ⊕ [ ix 1 ]) ≺_) (sym eq) (≺-trans {p₀₀ ⊕ [ ix 1 ]} {Q} {Q ⊕ [ ix 1 ]} (ro-late xo) (≺-ext Q []))
    go (no ne) =
      let B₀ = CH.base op xo l ne
      in ≺-≼-≺ {p₀₀ ⊕ [ ix 1 ]} {CH.Base.c₀ B₀} {sub-at xo l}
           (≺-trans {p₀₀ ⊕ [ ix 1 ]} {CH.Base.q₁ B₀} {CH.Base.c₀ B₀} (ro-late (CH.Base.x₁ B₀)) (CH.Base.before₁ B₀))
           (⊑-≼ (CH.chain-⊑ (CH.Base.chain B₀)))

  -- A row's sub-labelled prefix is real.
  real-sub : ∀ {h e′ q} → (h ⊕ [ sub e′ ]) ⊑ q → Real q → Real e′
  real-sub {h} {e′} (zs , refl) rq = real-last h (real-init (h ⊕ [ sub e′ ]) zs rq)

  -- Two rows under one row, in the order of their sub-labels.
  sub-≺ : ∀ h {x y} → x ≺ y → (h ⊕ [ sub x ]) ≺ (h ⊕ [ sub y ])
  sub-≺ h xy = Equivalence.from T-≡ (<ᵖ-part h [] [] (Equivalence.to T-≡ xy))

  -- A BINDER'S SHOWN ROW OUTSIDE THE EXEMPT INSTANTS HOLDS ITS NAME:
  -- before it, or past it for a begin (`Holds.row-held`).
  row-holds : ∀ {Y} (Js : Y ∈ Γ) {h a} → Ann (EnvHeld.bound eh Js) h (out a) → ¬ ExI cs h
            → (holds (nm (instant h ∙ [])) (proj₁ a) ∨ holds (nm (instant h ∙ [])) (routes-past a)) ≡ true
  row-holds Js {a = r , me} ah nx = Holds.row-held (EnvHeld.bound eh Js) ah nx


  -- A reader's row that ends it or one of its lanes.
  data Closes {Z : Set} : Ev (IE Z) → Set where
    cl-done  : ∀ {n} → Closes (out (instEmit (mark completed) n))
    cl-lane  : ∀ {kd n} → Closes (out (instEmit (mark (laneDone kd)) n))
    cl-outer : ∀ {n} → Closes (out (instEmit (mark outerDone) n))

  -- A READER ECHOES: under a binder row it did not subscribe under, with
  -- every binder row there of a kind, its rows are of that kind, and none
  -- closes it: an end answers its source's end or a value cutting it,
  -- which no row of a kind is.
  EchoAt : ∀ {Z} → EmissionSet (IE Z) → Pos → Set
  EchoAt t x = ∀ k {h} → BH h → ¬ (h ⊑ x) → (∀ {y} → Binders Γ (Off (λ j → Ann (EnvHeld.bound eh j)) k h) y → ⊥)
             → ∀ {y e′} → t y e′ → h ⊑ y → FitsI k e′ × ¬ Closes e′

  -- The kind under a binder's quiet row: a silent row's, or a mark's.
  kq : ∀ {Z} {e′ : Ev (AIE Z)} → Quiet e′ → Kind
  kq q-mark = Kind.marks
  kq q-skip = Kind.quiet
  kq q-pin  = Kind.quiet

  -- A silent row is quiet, of the quiet kind.
  sq : ∀ {Z} {e′ : Ev (AIE Z)} → Silent e′ → Quiet e′
  sq hush = q-skip
  sq held = q-pin

  -- A row of a kind's shape is of that kind.
  fitsI-of : ∀ {Z k} (e : Ev (IE Z)) → FitsS k (shape e) → FitsI k e
  fitsI-of skip                           s-skip          = i-skip
  fitsI-of (pin _)                        s-pin           = i-pin
  fitsI-of (out (instEmit (mark _) _))    s-begin         = i-begin
  fitsI-of (out (instEmit (mark _) _))    (s-mark nw ne)  = i-mark nw ne
  fitsI-of (out (instEmit (value _) _))   ()
  fitsI-of end                            ()

  -- A row of a kind closes nothing: a kind's mark is no completion and
  -- no ender.
  closes-not : ∀ {Z k} {e : Ev (IE Z)} → FitsI k e → ¬ Closes e
  closes-not (i-mark nw _) cl-done  = nw w-done
  closes-not (i-mark _ ne) cl-lane  = ne en-lane
  closes-not (i-mark _ ne) cl-outer = ne en-outer

  -- A reader echoes where its rows' shapes fit every kind they are under.
  echo-at : ∀ {Z} {t : EmissionSet (IE Z)} {x}
          → (∀ k {h} → BH h → ¬ (h ⊑ x) → (∀ {y} → Binders Γ (Off (λ j → Ann (EnvHeld.bound eh j)) k h) y → ⊥)
             → ∀ {y e′} → t y e′ → h ⊑ y → FitsS k (shape e′))
          → EchoAt t x
  echo-at fs k hh nh off {e′ = e′} r hy = let fi = fitsI-of e′ (fs k hh nh off r hy) in fi , closes-not fi

  -- Under a binder row with every binder row there of a kind, each
  -- binder row's shape fits the kind.
  off-fits : ∀ k {h} → (∀ {y} → Binders Γ (Off (λ j → Ann (EnvHeld.bound eh j)) k h) y → ⊥)
           → ∀ {X} (j : X ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → h ⊑ y → FitsS k (ashape e)
  off-fits k {h} off j {e = e} a hy = fits-or k e λ nf → off (binder Γ (Off (λ j′ → Ann (EnvHeld.bound eh j′)) k h) j (e , a , hy , nf))

  -- THE OUTER ECHOES at its subscription: its source's `IH.sends`,
  -- carried through the trigger (`FlatBegun.echo-trigger`).
  outer-echo : EchoAt σ₁ (c ⊕ [ ix 1 ])
  outer-echo = echo-at λ k hh nh off r →
    echo-trigger m ρ s env cs p gd ok ep eh fr (IH.sends (hs (λ i → there (ρ i))) env₀ cs (good-cons L₀ gd) (eh-there σ₀ eh))
      k hh nh (off-fits k off) (proj₁ r)

  -- A row of the outer the closer answers: a value, or the end.
  data Answered : Ev (IE A) → Set where
    an-value : ∀ {v n} → Answered (out (instEmit (value v) n))
    an-end   : Answered end

  -- An outer row a closer item is read from is answered: a value.
  answered : ∀ (a : IE A) {u} → u ∈ closing {A} {B} a → Answered (out a)
  answered (instEmit (value _) _) _ = an-value
  answered (instEmit (mark _) _) ()

  -- The closer's join with an outer row past its first part's
  -- subscription: a world position of the connect's.
  join-at : ∀ {r e} → σ₁ r e → CD.s₁ ≺ r → W (Hots (hot σ₁ ∷ env₀)) p₀ (r ⊕ [ sub CD.s₁ ])
  join-at {e = e} tr lt = join (inj₁ (inj₁ (e , tr))) (inW (step (inW (step (inW (step here plain-ix)) plain-ix)) plain-ix)) lt

  -- EVERY ROW THE CLOSER SHOWS LIES UNDER ITS JOIN WITH AN OUTER ROW IT
  -- ANSWERS: an `outerClose` under a value's, `outerDone` and the
  -- closer's end under the end's; each join a world position of the
  -- connect's.
  close-under : ∀ {y e′} → σ₂ y e′ → Visible e′
              → Σ Pos λ c′ → Σ Pos λ w → Σ (Ev (IE A)) λ e → σ₁ c′ e × Answered e
                × W (Hots (hot σ₁ ∷ env₀)) p₀ (c′ ⊕ [ sub w ]) × (c′ ⊕ [ sub w ]) ⊑ y
  close-under {e′ = end} r _ with CD.end-under (proj₁ r)
  ... | y₀ , ry , u = y₀ , CD.s₁ , end , ry , an-end , join-at ry (CD.pastS ry) , u
  close-under {e′ = out x} r _ with close-marks r
  ... | c-done {n} with CD.done-at (proj₁ r) (n , refl)
  ...   | y₀ , ry , e = y₀ , CD.s₁ , end , ry , an-end , join-at ry (CD.pastS ry)
                      , ix 1 ∷ ix 0 ∷ [] , trans e (sym (⊕-assoc y₀ [ sub CD.s₁ ] (ix 1 ∷ ix 0 ∷ [])))
  close-under {e′ = out x} r _ | c-close with CD.item-first (proj₁ r)
  ... | inj₁ (r₀ , a , tr , sr , mem , u) = r₀ , CD.s₁ , out a , tr , answered a mem , join-at tr sr , u
  ... | inj₂ ()
  close-under {e′ = skip}  _ ()
  close-under {e′ = pin _} _ ()

  -- THE CLOSER ECHOES at its subscription, showing nothing under the
  -- binder row: what it shows lies under an outer value or end, which the
  -- outer, echoing, does not show there (`outer-echo`).
  close-echo : EchoAt σ₂ (p₀ ⊕ [ ix 1 ])
  close-echo k {h} hh nh off {y} {e′} r hy = go e′ r hy
    where
      hv : Hots env h
      hv = bh-env hh

      nh₀ : ¬ (h ⊑ (c ⊕ [ ix 1 ]))
      nh₀ hc with ⊑-snoc c hc
      ... | inj₂ refl = proj₂ ok hv (step (inW (step here plain-ix)) plain-ix) (⊑-inside (⊑-refl (c ⊕ [ ix 1 ])))
      ... | inj₁ hc′  = nh (⊑-trans {h} hc′ (⊑-trans {c} (⊑-snoc⁺ c) (⊑-snoc⁺ p₀)))

      unfit : ∀ {e} → Answered e → FitsI k e × ¬ Closes e → ⊥
      unfit an-value (() , _)
      unfit an-end   (() , _)

      shown : ∀ {y′ e″} → σ₂ y′ e″ → Visible e″ → h ⊑ y′ → ⊥
      shown r′ v hy′ with close-under r′ v
      ... | c′ , w , e , σc , an , ww , cy with ⊑-cmp h (c′ ⊕ [ sub w ]) hy′ cy
      ...   | inj₂ ch = proj₂ ok₁ (inj₂ (inj₂ hv)) ww (⊑-inside ch)
      ...   | inj₁ hc with ⊑-snoc c′ hc
      ...     | inj₂ refl = proj₂ ok₁ (inj₂ (inj₂ hv)) ww (⊑-inside (⊑-refl (c′ ⊕ [ sub w ])))
      ...     | inj₁ hc′  = unfit an (outer-echo k hh nh₀ off σc hc′)

      go : ∀ e″ → σ₂ y e″ → h ⊑ y → FitsI k e″ × ¬ Closes e″
      go skip    _  _   = i-skip , λ ()
      go (pin _) _  _   = i-pin , λ ()
      go (out _) r′ hy′ = ⊥-elim (shown r′ tt hy′)
      go end     r′ hy′ = ⊥-elim (shown r′ tt hy′)

  ρ₄ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ ⊤ ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ
  ρ₄ i = there (there (there (there (ρ i))))

  module LF = LaneFrom m {Fr = Fresh eh} op f ρ₄ σ₂ σ₁ env₀ g₂ L₁
                (λ r → Held.early H₁ (proj₁ r)) (λ r → Held.ends H₁ (proj₁ r)) tp ad₂ cs
                (λ a {t} L → IH.holds (hf a ρ₄) (hot t ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) cs (good-cons L g₂) (eh₄ {t}))
                (λ a {t} L → IH.placed (hf a ρ₄) (hot t ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) cs (good-cons L g₂) (eh₄ {t}))
                (λ a {t} → ev-undone m ρ₄ (f a) (hot t ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) (eh-u (eh₄ {t})))
  open LF using (ProgRow)

  -- A LANE'S VISIBLE ROW IS ITS OWN, OR DERIVED AT OR UNDER ITS
  -- PROGRAM'S (`LF.lane-from`).
  lane-from : ∀ {Q a} (xo : RO Q (out a)) {y e′} (l : RV.Lane op Q a y e′) → Visible e′
            → (W (λ _ → ⊥) (sub-at xo l) y × NoWrap (shape e′)) ⊎ ProgRow a (sub-at xo l) y e′
  lane-from xo l = LF.lane-from (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ (early-inst [ ix 1 ] (early-inst [ ix 0 ] (early-inst [ ix 0 ] (early-inst [ ix 0 ] ep)))) xo l

  -- A ROW OF A LANE'S OWN WORLD FITS where the lane's subscription does:
  -- under it, no binder's row between; off it, under no binder's row
  -- (`own-down`).
  lane-own : ∀ {Q a} (xo : RO Q (out a)) {y₁ e₁} (l : RV.Lane op Q a y₁ e₁) (S : Sort)
           → (∀ {y} sh → NoWrap sh → (∀ {h} → BH h → h ⊑ y → ⊥) → Sort.Fit S y sh)
           → (∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
           → (∀ sh → NoWrap sh → Sort.Fit S (sub-at xo l) sh)
           → ∀ {y} → W (λ _ → ⊥) (sub-at xo l) y → ∀ sh → NoWrap sh → Sort.Fit S y sh
  lane-own xo l S own cl st {y} w sh nw with ⊑? (sub-at xo l) y
  ... | yes sy = Sort.down S (cl λ hb _ hy → proj₂ (own-down (proj₂ (lane-ok xo l)) (bh-lh hb) w hy)) (st sh nw) sy
  ... | no ny  = own sh nw λ hb hy → ny (proj₁ (own-down (proj₂ (lane-ok xo l)) (bh-lh hb) w hy))

  -- A LANE'S VISIBLE ROW FITS: its own, where its subscription does; or
  -- its program's (`IH.sends`), derived, at or under it, the program's
  -- row lying under no binder's row.
  lane-vis : ∀ {Q a} (xo : RO Q (out a)) (S : Sort)
           → (∀ {X} (j : X ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → Sort.Fit S y (ashape e))
           → (∀ {c′ e} → σ₁ c′ e → Sort.Fit S c′ (shape e))
           → (∀ {y} sh → NoWrap sh → (∀ {h} → BH h → h ⊑ y → ⊥) → Sort.Fit S y sh)
           → (∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
           → ∀ {y e′} (l : RV.Lane op Q a y e′) → (∀ sh → NoWrap sh → Sort.Fit S (sub-at xo l) sh)
           → (W (λ _ → ⊥) (sub-at xo l) y × NoWrap (shape e′)) ⊎ ProgRow a (sub-at xo l) y e′
           → Sort.Fit S y (shape e′)
  lane-vis xo S bo ofit own cl {e′ = e′} l st (inj₁ (w , nw)) = lane-own xo l S own cl st w (shape e′) nw
  lane-vis {a = a} xo S bo ofit own cl l st (inj₂ pr) =
    Sort.down S (cl λ hb kh _ → ⊥-elim (proj₂ okS (inj₂ (inj₂ (inj₂ (inj₂ (bh-env hb))))) (InvAt.world Ip pk) (⊑-inside kh)))
      (Sort.derive S (IH.sends (hf a ρ₄) (hot t ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) cs (good-cons lt g₂) (eh₄ {t}) S s₁ okS fS eS bo own′ cl pk) der) ky
    where
      open ProgRow pr

      Ip : InvAt (Hots (hot t ∷ hot σ₂ ∷ hot σ₁ ∷ env₀)) s₁ (enter (ev m (elab ρ₄ (f a)) (hot t ∷ hot σ₂ ∷ hot σ₁ ∷ env₀)) s₁)
      Ip = inv-ev m (elab ρ₄ (f a)) (hot t ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) (good-cons lt g₂) s₁ okS

      own′ : ∀ {y′} sh → NoWrap sh → OwnRow (Binders Γ (λ j → Rows (EnvHeld.bound eh j))) s₁ y′ → Sort.Fit S y′ sh
      own′ sh nw (inj₁ w′) = lane-own xo l S own cl st (w-in ws w′) sh nw
      own′ sh nw (inj₂ o)  = own sh nw o

  -- A SUBSCRIPTION AT AN OUTER VALUE'S `ix 1` FITS where the value does:
  -- one `sub` below the value the connect's world joins it, so no
  -- binder's row lies between.
  start-value : ∀ {Q a} (xo : RO Q (out a)) (S : Sort)
              → (∀ {c′ e} → σ₁ c′ e → Sort.Fit S c′ (shape e))
              → (∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
              → ∀ sh → NoWrap sh → Sort.Fit S (Q ⊕ [ ix 1 ]) sh
  start-value xo S ofit cl sh nw with ro-row xo
  ... | r , n , σr , refl = Sort.down S (cl go) (Sort.derive S (ofit σr) (d-value nw)) (⊑-trans {r} (⊑-trans {r} (⊑-snoc⁺ r) J⊑) (⊑-snoc⁺ (ro-at r)))
    where
      J : Pos
      J = r ⊕ [ sub (p₀₀ ⊕ [ ix 1 ]) ]

      J⊑ : J ⊑ ro-at r
      J⊑ = ix 1 ∷ ix 0 ∷ [] , sym (⊕-assoc r [ sub (p₀₀ ⊕ [ ix 1 ]) ] (ix 1 ∷ ix 0 ∷ []))

      wJ : W LH (p₀₀ ⊕ [ ix 1 ]) J
      wJ = join (inj₁ (inj₂ (inj₁ (_ , σr)))) here (q₀≺σ₁ σr)

      off : ∀ {h} → BH h → J ⊑ h → ⊥
      off hb jh = proj₂ (ok-step p₀₀ ok₂) (bh-lh hb) wJ (⊑-inside jh)

      go : ∀ {h} → BH h → r ⊑ h → h ⊑ (ro-at r ⊕ [ ix 1 ]) → h ⊑ r
      go {h} hb _ hy with ⊑-cmp h J hy (⊑-trans {J} J⊑ (⊑-snoc⁺ (ro-at r)))
      ... | inj₂ jh = ⊥-elim (off hb jh)
      ... | inj₁ hj with ⊑-snoc r hj
      ...   | inj₁ hr   = hr
      ...   | inj₂ refl = ⊥-elim (off hb (⊑-refl J))

  -- One step below the end of a lane earlier in the queue: the earlier
  -- lane's end fits, and no binder's row lies between.
  lane-down : ∀ (S : Sort)
            → (∀ {X} (j : X ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → Sort.Fit S y (ashape e))
            → (∀ {c′ e} → σ₁ c′ e → Sort.Fit S c′ (shape e))
            → (∀ {y} sh → NoWrap sh → (∀ {h} → BH h → h ⊑ y → ⊥) → Sort.Fit S y sh)
            → (∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
            → ∀ {q′ a′ c′} (x′ : RO q′ (out a′)) (l′ : RV.Lane op q′ a′ c′ end)
            → (∀ sh → NoWrap sh → Sort.Fit S (sub-at x′ l′) sh) → ∀ sh → NoWrap sh → Sort.Fit S (c′ ⊕ [ ix 1 ]) sh
  lane-down S bo ofit own cl {c′ = c′} x′ l′ st sh nw =
    Sort.down S (cl λ {h} hb _ hc → case ⊑-snoc c′ hc of
                                      [ (λ hc′ → hc′)
                                      , (λ e → ⊥-elim (proj₂ (ok-step p₀₀ ok₂) (bh-lh hb) (CH.end-world op x′ l′) (⊑-inside (subst (_⊑ h) e (⊑-refl h))))) ]′)
      (Sort.derive S (lane-vis x′ S bo ofit own cl l′ st (lane-from x′ l′ tt)) (d-end nw))
      (⊑-snoc⁺ c′)

  -- A LANE'S SUBSCRIPTION FITS EVERY SORT ITS OUTER AND BINDERS DO, of
  -- any shape short of a top-level mark: at its value's `ix 1`
  -- (`start-value`); or, queued, one step below the end of a lane earlier
  -- in the queue (`CH.prev`), a world position of the connect's, so no
  -- binder's row lies between.
  lane-start : ∀ {Q a} (xo : RO Q (out a)) (S : Sort)
             → (∀ {X} (j : X ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → Sort.Fit S y (ashape e))
             → (∀ {c′ e} → σ₁ c′ e → Sort.Fit S c′ (shape e))
             → (∀ {y} sh → NoWrap sh → (∀ {h} → BH h → h ⊑ y → ⊥) → Sort.Fit S y sh)
             → (∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
             → ∀ {y e′} (l : RV.Lane op Q a y e′) → Acc _<_ (CH.rank op l) → ∀ sh → NoWrap sh → Sort.Fit S (sub-at xo l) sh
  lane-start {Q} xo S bo ofit own cl l (acc rs) sh nw with sub-at xo l ≟ᵖ (Q ⊕ [ ix 1 ])
  ... | yes eq = subst (λ z → Sort.Fit S z sh) (sym eq) (start-value xo S ofit cl sh nw)
  ... | no ne with CH.prev op xo l ne
  ...   | _ , _ , c′ , x′ , l′ , eq , lt =
    subst (λ z → Sort.Fit S z sh) (sym eq) (lane-down S bo ofit own cl x′ l′ (lane-start x′ S bo ofit own cl l′ (rs lt)) sh nw)

  -- A LANE SENDS EVERY SORT ITS PROGRAM AND THE OUTER DO, at its
  -- subscription.
  lane-sends : ∀ {Q a} (xo : RO Q (out a)) (S : Sort)
             → (∀ {X} (j : X ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → Sort.Fit S y (ashape e))
             → (∀ {c′ e} → σ₁ c′ e → Sort.Fit S c′ (shape e))
             → (∀ {y} sh → NoWrap sh → (∀ {h} → BH h → h ⊑ y → ⊥) → Sort.Fit S y sh)
             → (∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
             → ∀ {y e′} → RV.Lane op Q a y e′ → Sort.Fit S y (shape e′)
  lane-sends xo S bo ofit own cl {e′ = skip}  l = Sort.fit-skip S
  lane-sends xo S bo ofit own cl {e′ = pin _} l = Sort.fit-pin S
  lane-sends xo S bo ofit own cl {e′ = out _} l = lane-vis xo S bo ofit own cl l (lane-start xo S bo ofit own cl l (<-wellFounded _)) (lane-from xo l tt)
  lane-sends xo S bo ofit own cl {e′ = end}   l = lane-vis xo S bo ofit own cl l (lane-start xo S bo ofit own cl l (<-wellFounded _)) (lane-from xo l tt)

  -- A row of a kind has a shape of it.
  fitsS-of : ∀ {Z k} {e : Ev (IE Z)} → FitsI k e → FitsS k (shape e)
  fitsS-of i-skip         = s-skip
  fitsS-of i-pin          = s-pin
  fitsS-of i-begin        = s-begin
  fitsS-of (i-mark nw ne) = s-mark nw ne

  -- A LANE ECHOES at its subscription: it sends the sorts its program and
  -- the outer send, and the outer echoes (`outer-echo`).
  lane-echo : ∀ {Q a} (xo : RO Q (out a)) → ∀ k {h} → BH h
            → ¬ (h ⊑ (c ⊕ [ ix 1 ])) → (∀ {y} → Binders Γ (Off (λ j → Ann (EnvHeld.bound eh j)) k h) y → ⊥)
            → ∀ {y e′} → RV.Lane op Q a y e′ → h ⊑ y → FitsI k e′ × ¬ Closes e′
  lane-echo {Q} {a} xo k {h} hh nh₀ off {e′ = e′} l hy =
    let fi = fitsI-of e′ (lane-sends xo (echo-sort k h) (off-fits k off) outer-fit own-fit (λ k′ → k′ hh) l hy) in fi , closes-not fi
    where
      outer-fit : ∀ {c′ e} → σ₁ c′ e → h ⊑ c′ → FitsS k (shape e)
      outer-fit σc hc = fitsS-of (proj₁ (outer-echo k hh nh₀ off σc hc))

      own-fit : ∀ {y′} sh → NoWrap sh → (∀ {h′} → BH h′ → h′ ⊑ y′ → ⊥) → h ⊑ y′ → FitsS k sh
      own-fit _ _ o hw = ⊥-elim (o hh hw)

  -- A routing mark ends nothing.
  routing-ender : ∀ {mk} → Routing mk → Ender mk → ⊥
  routing-ender () en-lane
  routing-ender () en-outer

  -- A binder's quiet row fits its own kind: a mark is plain (`plain-of`)
  -- and routes (`Holds.ann-routing`).
  quiet-self : ∀ {Y} (Js : Y ∈ Γ) {y e′} → Ann (EnvHeld.bound eh Js) y e′ → (qe : Quiet e′) → Fits (kq qe) e′
  quiet-self Js a q-skip = f-skip
  quiet-self Js a q-pin  = f-pin
  quiet-self Js a q-mark = f-mark (plain-of eh Js a) (routing-ender (Holds.ann-routing (EnvHeld.bound eh Js) a))

  -- A BINDER'S OWN ROWS UNDER ITS OWN QUIET ROW FIT ITS KIND: none lies
  -- strictly under another (`InvAt.flat`), so the only one is the row.
  quiet-own : ∀ {Y} (Js : Y ∈ Γ) {y e′} → Proper (Ann (EnvHeld.bound eh Js)) y e′ → (qe : Quiet e′)
            → ∀ {y′ e₀} → Ann (EnvHeld.bound eh Js) y′ e₀ → y ⊑ y′ → Fits (kq qe) e₀
  quiet-own Js {y} pr qe a₀ ([] , eq) =
    subst (Fits (kq qe)) (InvAt.func (AnnRun.IA (EnvHeld.bound eh Js)) (proj₁ pr)
      (subst (λ z → Ann (EnvHeld.bound eh Js) z _) (trans eq (⊕-identityʳ y)) a₀)) (quiet-self Js (proj₁ pr) qe)
  quiet-own Js pr qe a₀ (_ ∷ _ , eq) =
    ⊥-elim (InvAt.flat (AnnRun.IA (EnvHeld.bound eh Js)) (proj₁ pr) (subst (λ z → Ann (EnvHeld.bound eh Js) z _) eq a₀))

  -- A burst's position in scope exempts its instant.
  mem-exI : ∀ {xs c y} → c ∈ xs → instant y ≡ instant c → ExI xs y
  mem-exI {y = y} (Any.here {x = c} refl) eq = atI (root-inst {y} {c} eq)
  mem-exI (Any.there m) eq = pastI (mem-exI m eq)

  -- A binder later in scope is bound outside.
  lt-outer : ∀ {Ls : List Set} {X Y} (i : X ∈ Ls) (k : Y ∈ Ls) → pos i ℕ.< pos k → Outer i k
  lt-outer (Any.here _)  (Any.there _) _          = tt
  lt-outer (Any.there i) (Any.there k) (ℕ.s≤s lt) = lt-outer i k lt

  -- UNDER A BINDER'S ROW NO BINDER SUBSCRIBED UNDER, WHOSE OWN BINDER'S
  -- ROWS BELOW IT FIT A KIND, EVERY BINDER ROW FITS THAT KIND: a binder
  -- bound inside echoes it (`echo-of`); one bound outside has its rows
  -- outside the row's world.
  under-fits : ∀ (κ : Kind) {Y} (Js : Y ∈ Γ) {y e′} → Proper (Ann (EnvHeld.bound eh Js)) y e′
             → (∀ {Z} (k : Z ∈ Γ) → ¬ (y ⊑ Bound.at (EnvHeld.bound eh k)))
             → (∀ {y′ e₀} → Ann (EnvHeld.bound eh Js) y′ e₀ → y ⊑ y′ → Fits κ e₀)
             → ∀ {y′} → Binders Γ (Off (λ j → Ann (EnvHeld.bound eh j)) κ y) y′ → ⊥
  under-fits κ Js {y} {e′} pr not-at own₀ ob =
    let (_ , k , (e₀ , a₀ , yy , nf)) = in-binders Γ (Off (λ j → Ann (EnvHeld.bound eh j)) κ y) ob
    in nf (fit k a₀ yy)
    where
      bJs = EnvHeld.bound eh Js

      -- No binder bound outside the row's has a row at or below it.
      outer-off : ∀ {Z} (k : Z ∈ Γ) → pos Js ℕ.< pos k → ∀ {y′ e₀} → Ann (EnvHeld.bound eh k) y′ e₀ → Visible e₀ → y ⊑ y′ → ⊥
      outer-off k lt a₀ v yy =
        let hb = outside-of Γ (λ j → Rows (EnvHeld.bound eh j)) Js k lt (_ , ann-proper (EnvHeld.bound eh k) a₀ v)
            wy = w-in (inW (step here plain-ix)) (w-map (EnvHeld.outside eh Js) (EnvHeld.worlds eh Js (proj₁ pr)))
        in proj₂ (Bound.ok bJs) (EnvHeld.outside eh Js hb) wy (⊑-inside yy)

      fit : ∀ {Z} (k : Z ∈ Γ) {y′ e₀} → Ann (EnvHeld.bound eh k) y′ e₀ → y ⊑ y′ → Fits κ e₀
      fit = outer-ind (λ k → ∀ {y′ e₀} → Ann (EnvHeld.bound eh k) y′ e₀ → y ⊑ y′ → Fits κ e₀) step-k
        where
          own : ∀ {Z} {k : Z ∈ Γ} → SameIx k Js → ∀ {y′ e₀} → Ann (EnvHeld.bound eh k) y′ e₀ → y ⊑ y′ → Fits κ e₀
          own same = own₀

          echo : ∀ {Z} (k : Z ∈ Γ) → (∀ {Z′} (k′ : Z′ ∈ Γ) → Outer k k′ → ∀ {y′ e₀} → Ann (EnvHeld.bound eh k′) y′ e₀ → y ⊑ y′ → Fits κ e₀)
               → pos k ℕ.< pos Js → ∀ {y′ e₀} → Ann (EnvHeld.bound eh k) y′ e₀ → y ⊑ y′ → Fits κ e₀
          echo k ih lt a₀ yy = echo-of eh k κ (outside-of Γ (λ j → Rows (EnvHeld.bound eh j)) k Js lt (e′ , pr)) (not-at k)
                                 (λ o → let (_ , k′ , lt′ , (_ , a₁ , h₁ , nf₁)) = outside-at Γ (Off (λ j → Ann (EnvHeld.bound eh j)) κ y) k o
                                        in nf₁ (ih k′ (lt-outer k k′ lt′) a₁ h₁)) a₀ yy

          step-k : ∀ {Z} (k : Z ∈ Γ) → (∀ {Z′} (k′ : Z′ ∈ Γ) → Outer k k′ → ∀ {y′ e₀} → Ann (EnvHeld.bound eh k′) y′ e₀ → y ⊑ y′ → Fits κ e₀)
                 → ∀ {y′ e₀} → Ann (EnvHeld.bound eh k) y′ e₀ → y ⊑ y′ → Fits κ e₀
          step-k k ih {e₀ = skip}  _ _ = f-skip
          step-k k ih {e₀ = pin _} _ _ = f-pin
          step-k k ih {e₀ = out x} a₀ yy with ℕP.<-cmp (pos k) (pos Js)
          ... | tri< lt _ _ = echo k ih lt a₀ yy
          ... | tri≈ _ eq _ = own (pos-inj k Js eq) a₀ yy
          ... | tri> _ _ gt = ⊥-elim (outer-off k gt a₀ tt yy)
          step-k k ih {e₀ = end} a₀ yy with ℕP.<-cmp (pos k) (pos Js)
          ... | tri< lt _ _ = echo k ih lt a₀ yy
          ... | tri≈ _ eq _ = own (pos-inj k Js eq) a₀ yy
          ... | tri> _ _ gt = ⊥-elim (outer-off k gt a₀ tt yy)

  -- UNDER A BINDER'S QUIET ROW OF A TIMER BINDER'S INSTANT EVERY BINDER
  -- ROW FITS ITS KIND: no binder in scope subscribed under it, the row's
  -- instant not being exempt, and the row's own binder keeps its silence
  -- (`quiet-own`).
  quiet-under : ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
               → ∀ {Y} (Js : Y ∈ Γ) {y e′} → Proper (Ann (EnvHeld.bound eh Js)) y e′ → (sl : Quiet e′) → instant y ≡ cascade t e l
               → ∀ {q} → y ⊑ q → ¬ ExI cs′ q → ∀ {y′} → Binders Γ (Off (λ j → Ann (EnvHeld.bound eh j)) (kq sl) y) y′ → ⊥
  quiet-under J w Js {y} {e′} pr sl iy {q} yq nq = under-fits (kq sl) Js pr not-at (quiet-own Js pr sl)
    where
      not-at : ∀ {Z} (k : Z ∈ Γ) → ¬ (y ⊑ Bound.at (EnvHeld.bound eh k))
      not-at k ya = nq (mem-exI {P ∷ p₀₀ ∷ p₀ ∷ c ∷ p ∷ cs} (Any.there (Any.there (Any.there (Any.there (Any.there
                          (Bound.under (EnvHeld.bound eh k) (Any.here refl)))))))
                          (trans (instant-⊑ yq) (sym (instant-⊑ ya))))

  -- A BINDER'S OWN ROWS UNDER ITS OWN BEGIN ARE THAT BEGIN: none lies
  -- strictly under another (`InvAt.flat`).
  begin-own : ∀ {Y} (Js : Y ∈ Γ) {y r n} → Ann (EnvHeld.bound eh Js) y (out (r , just (instEmit (mark begin) n)))
            → ∀ {y′ e₀} → Ann (EnvHeld.bound eh Js) y′ e₀ → y ⊑ y′ → Fits (Kind.begins n) e₀
  begin-own Js {y} a a₀ ([] , eq) =
    subst (Fits (Kind.begins _)) (InvAt.func (AnnRun.IA (EnvHeld.bound eh Js)) a
      (subst (λ z → Ann (EnvHeld.bound eh Js) z _) (trans eq (⊕-identityʳ y)) a₀)) f-begin
  begin-own Js a a₀ (_ ∷ _ , eq) =
    ⊥-elim (InvAt.flat (AnnRun.IA (EnvHeld.bound eh Js)) a (subst (λ z → Ann (EnvHeld.bound eh Js) z _) eq a₀))

  -- UNDER A BINDER'S BEGIN PAST THE FLAT'S SUBSCRIPTION EVERY BINDER ROW
  -- FITS THE BEGIN'S KIND: every binder subscribed before the flat did.
  begin-under : ∀ {Y} (Js : Y ∈ Γ) {y r n} → Proper (Ann (EnvHeld.bound eh Js)) y (out (r , just (instEmit (mark begin) n))) → p ≺ y
              → ∀ {y′} → Binders Γ (Off (λ j → Ann (EnvHeld.bound eh j)) (Kind.begins n) y) y′ → ⊥
  begin-under Js {y} pr py = under-fits (Kind.begins _) Js pr not-at (begin-own Js (proj₁ pr))
    where
      not-at : ∀ {Z} (k : Z ∈ Γ) → ¬ (y ⊑ Bound.at (EnvHeld.bound eh k))
      not-at k ya = ≺-irrefl {p} (≺-trans {p} {Bound.at (EnvHeld.bound eh k)} {p} (≺-≼-≺ {p} {y} {Bound.at (EnvHeld.bound eh k)} py (⊑-≼ ya)) (OffAt.fresh-at eh fr k))

  -- No binder row is a row of the scan.
  m-not-bh : ∀ {q e₀ h} → M q e₀ → BH h → h ≡ q → ⊥
  m-not-bh {q} mq hh refl = proj₂ ok₃ (inj₂ (inj₂ (inj₂ (inj₂ (bh-env hh))))) (InvAt.world I-M mq) (⊑-inside (⊑-refl q))

  -- No row out of a reader fits a silent row's kind.
  no-fit : ∀ {Z V} {e′ : Ev (AIE V)} (sl : Silent e′) {x : IE Z} → FitsI (kq (sq sl)) (out x) → ⊥
  no-fit hush ()
  no-fit held ()

  -- The closer sends no begin.
  close-no : ∀ {q n} → M q (out (just (inj₁ (closeB , instEmit (mark begin) n)))) → ⊥
  close-no x with close-sent x
  ... | _ , _ , σc , _ with close-marks σc
  ... | ()

  -- NO BEGIN THE READER SENDS LIES UNDER A BINDER'S SILENT ROW of a
  -- timer binder's instant: the begin is a row of the outer or a lane, one
  -- `sub` up, and under a silent row every binder row is silent, so the
  -- reader's echo makes its row silent.
  begin-quiet : ∀ {rx} → Met M rx → ∀ {q b n} → (q , out (just (inj₁ (b , instEmit (mark begin) n)))) ∈ rx → ¬ ExI cs′ q
              → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
              → ∀ {Y} (Js : Y ∈ Γ) {y e′} → Proper (Ann (EnvHeld.bound eh Js)) y e′ → Silent e′ → y ⊑ q → instant y ≡ cascade t e l → ⊥
  begin-quiet mx {q} {outerB} qi nq J w Js {y} pr sl yq iy =
    let mq = proj₁ (run-row∈ mx qi)
        (c′ , w′ , x , σc , _ , qeq) = outer-sent mq
        hh = binder Γ BR Js (_ , pr)
        off = quiet-under J w Js pr (sq sl) iy yq nq
        not-sub : ¬ (y ⊑ (c ⊕ [ ix 1 ]))
        not-sub yc = nq (pastI (pastI (pastI (atI (cong (_∙ []) (trans (trans (⊑-inst yq) (sym (⊑-inst yc))) (instant-⊕ c [ ix 1 ])))))))
    in [ (λ yc → no-fit sl (proj₁ (outer-echo (kq (sq sl)) hh not-sub off σc yc)))
       , (λ y≡ → m-not-bh mq hh (trans y≡ (sym qeq))) ]′ (⊑-snoc c′ (subst (y ⊑_) qeq yq))
  begin-quiet mx {q} {laneB} qi nq J w Js {y} pr sl yq iy =
    let mq = proj₁ (run-row∈ mx qi)
        (yl , qeq , _ , σy) = lane-row-lane mx qi
        (_ , _ , xo , _ , l′ , _) = σ₃-lane σy
        hh = binder Γ BR Js (_ , pr)
        not-sub : ¬ (y ⊑ (c ⊕ [ ix 1 ]))
        not-sub yc = nq (pastI (pastI (pastI (atI (cong (_∙ []) (trans (trans (⊑-inst yq) (sym (⊑-inst yc))) (instant-⊕ c [ ix 1 ])))))))
    in [ (λ yy → no-fit sl (proj₁ (lane-echo xo (kq (sq sl)) hh not-sub (quiet-under J w Js pr (sq sl) iy yq nq) l′ yy)))
       , (λ y≡ → m-not-bh mq hh (trans y≡ (sym qeq))) ]′ (⊑-snoc yl (subst (y ⊑_) qeq yq))
  begin-quiet mx {b = closeB} qi _ _ _ _ _ _ _ _ = close-no (proj₁ (run-row∈ mx qi))

  -- An outer's mark a reader opens on: its value's, or its completion.
  data OuterOpen : Mark → Set where
    oo-open : OuterOpen outerOpen
    oo-done : OuterOpen completed

  -- No source routes an opening mark.
  routes-open : Routing outerOpen → ⊥
  routes-open ()

  -- A lane's closing row neither fits a kind nor leaves the lane open.
  lrow-off : ∀ {k} {x : IE B} → LRow x → FitsI k (out x) × ¬ Closes (out x) → ⊥
  lrow-off (l-shuts s-value) (() , _)
  lrow-off (l-shuts s-done)  (_ , nc) = nc cl-done
  lrow-off l-end             (_ , nc) = nc cl-lane

  -- An outer row a reader opens on neither fits a kind nor leaves the
  -- outer open: a value fits none, the trigger routes no opening mark.
  open-off : ∀ {k c′ x mk n′} → OuterOpen mk → opening {B = B} x ≡ instEmit (mark mk) n′ → σ₁ c′ (out x)
           → FitsI k (out x) × ¬ Closes (out x) → ⊥
  open-off {x = instEmit (value _) _} _       _    _  (() , _)
  open-off {x = instEmit (mark _) _}  oo-open refl σc _        = routes-open (Held.routing H₁ (proj₁ σc))
  open-off {x = instEmit (mark _) _}  oo-done refl _  (_ , nc) = nc cl-done

  -- NO READER'S OPENING ROW LIES UNDER A BINDER'S QUIET ROW OF A TIMER
  -- BINDER'S INSTANT: the row is a lane's, the outer's or the closer's,
  -- one `sub` up, and under the quiet row every binder row fits its kind
  -- (`quiet-under`), so the reader echoes it, sending nothing that opens.
  lane-quiet : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z x} → (Z , out (Ln x)) ∈ rest → LRow x → ¬ ExI cs′ Z
             → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
             → ∀ {Y} (Js : Y ∈ Γ) {y e′} → Proper (Ann (EnvHeld.bound eh Js)) y e′ → Quiet e′ → y ⊑ Z → instant y ≡ cascade t e l → ⊥
  lane-quiet rx₀ mx zi lr nx J w Js {y} pr qe yZ iy =
    let qi = ∈-++⁺ʳ rx₀ zi
        mq = proj₁ (run-row∈ mx qi)
        (yl , qeq , _ , σy) = lane-row-lane mx qi
        (_ , _ , xo , _ , l′ , _) = σ₃-lane σy
        hh = binder Γ BR Js (_ , pr)
        not-sub : ¬ (y ⊑ (c ⊕ [ ix 1 ]))
        not-sub yc = nx (pastI (pastI (pastI (atI (cong (_∙ []) (trans (trans (⊑-inst yZ) (sym (⊑-inst yc))) (instant-⊕ c [ ix 1 ])))))))
    in [ (λ yy → lrow-off lr (lane-echo xo (kq qe) hh not-sub (quiet-under J w Js pr qe iy yZ nx) l′ yy))
       , (λ y≡ → m-not-bh mq hh (trans y≡ (sym qeq))) ]′ (⊑-snoc yl (subst (y ⊑_) qeq yZ))

  outer-quiet : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z mk n′} → (Z , out (just (inj₁ (outerB , instEmit (mark mk) n′)))) ∈ rest → OuterOpen mk
              → ¬ ExI cs′ Z
              → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
              → ∀ {Y} (Js : Y ∈ Γ) {y e′} → Proper (Ann (EnvHeld.bound eh Js)) y e′ → Quiet e′ → y ⊑ Z → instant y ≡ cascade t e l → ⊥
  outer-quiet rx₀ mx zi oo nx J w Js {y} pr qe yZ iy =
    let qi = ∈-++⁺ʳ rx₀ zi
        mq = proj₁ (run-row∈ mx qi)
        (c′ , w′ , x , σc , oeq , qeq) = outer-sent mq
        hh = binder Γ BR Js (_ , pr)
        not-sub : ¬ (y ⊑ (c ⊕ [ ix 1 ]))
        not-sub yc = nx (pastI (pastI (pastI (atI (cong (_∙ []) (trans (trans (⊑-inst yZ) (sym (⊑-inst yc))) (instant-⊕ c [ ix 1 ])))))))
    in [ (λ yc → open-off oo oeq σc (outer-echo (kq qe) hh not-sub (quiet-under J w Js pr qe iy yZ nx) σc yc))
       , (λ y≡ → m-not-bh mq hh (trans y≡ (sym qeq))) ]′ (⊑-snoc c′ (subst (y ⊑_) qeq yZ))

  close-quiet : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z n′} → (Z , out (just (inj₁ (closeB , instEmit (mark outerDone) n′)))) ∈ rest → ¬ ExI cs′ Z
              → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
              → ∀ {Y} (Js : Y ∈ Γ) {y e′} → Proper (Ann (EnvHeld.bound eh Js)) y e′ → Quiet e′ → y ⊑ Z → instant y ≡ cascade t e l → ⊥
  close-quiet rx₀ mx zi nx J w Js {y} pr qe yZ iy =
    let qi = ∈-++⁺ʳ rx₀ zi
        mq = proj₁ (run-row∈ mx qi)
        (c′ , w′ , σc , qeq) = close-sent mq
        hh = binder Γ BR Js (_ , pr)
        not-sub : ¬ (y ⊑ (p₀ ⊕ [ ix 1 ]))
        not-sub yc = nx (pastI (pastI (atI (cong (_∙ []) (trans (trans (⊑-inst yZ) (sym (⊑-inst yc))) (instant-⊕ p₀ [ ix 1 ]))))))
    in [ (λ yc → proj₂ (close-echo (kq qe) hh not-sub (quiet-under J w Js pr qe iy yZ nx) σc yc) cl-outer)
       , (λ y≡ → m-not-bh mq hh (trans y≡ (sym qeq))) ]′ (⊑-snoc c′ (subst (y ⊑_) qeq yZ))

  opener-quiet : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → Opener e₀ → ¬ ExI cs′ Z
                → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
                → ∀ {Y} (Js : Y ∈ Γ) {y e′} → Proper (Ann (EnvHeld.bound eh Js)) y e′ → Quiet e′ → y ⊑ Z → instant y ≡ cascade t e l → ⊥
  opener-quiet rx₀ mx zi (o-lane lr) = lane-quiet rx₀ mx zi lr
  opener-quiet rx₀ mx zi o-outer     = outer-quiet rx₀ mx zi oo-open
  opener-quiet rx₀ mx zi o-done      = outer-quiet rx₀ mx zi oo-done
  opener-quiet rx₀ mx zi o-close     = close-quiet rx₀ mx zi

  -- A TIMER BINDER'S ROW A READER'S OPENING ROW LIES UNDER IS SHOWN THERE,
  -- or one of its instant is: a value, the annotation's end, or the end
  -- itself, the opening row below it.
  -- REFUTED: 5aaa509e without the end itself, by `concat` of the binder and a
  --   cold lane: the lane's value lies under the binder's end, below no
  --   shown row of the binder's, the annotation's rows lying flat.
  opener-shown : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → Opener e₀ → ¬ ExI cs′ Z
               → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
               → ∀ {y e′} → Proper (Ann (EnvHeld.bound eh J)) y e′ → y ⊑ Z → instant y ≡ cascade t e l
               → (Σ Pos λ yr → Σ (AIE X) λ ar → Ann (EnvHeld.bound eh J) yr (out ar) × Vis ar × Rl Z yr × instant yr ≡ cascade t e l)
                 ⊎ (Σ Pos λ yE → Ann (EnvHeld.bound eh J) yE end × Rl Z yE × instant yE ≡ cascade t e l)
  opener-shown rx₀ mx zi oz nx J w {y} {out (r , nothing)} (a , _) yZ iy = inj₁ (y , _ , a , v-end , yZ , iy)
  opener-shown rx₀ mx zi oz nx J w {y} {out (r , just (instEmit (value v) n))} (a , _) yZ iy = inj₁ (y , _ , a , v-value , yZ , iy)
  opener-shown rx₀ mx zi oz nx J w {y} {end} (a , _) yZ iy = inj₂ (y , a , yZ , iy)
  opener-shown rx₀ mx zi oz nx J w {y} {out (r , just (instEmit (mark mk) n))} pa yZ iy = ⊥-elim (opener-quiet rx₀ mx zi oz nx J w J pa q-mark yZ iy)
  opener-shown rx₀ mx zi oz nx J w {y} {skip} pa yZ iy = ⊥-elim (opener-quiet rx₀ mx zi oz nx J w J pa q-skip yZ iy)
  opener-shown rx₀ mx zi oz nx J w {y} {pin q} pa yZ iy = ⊥-elim (opener-quiet rx₀ mx zi oz nx J w J pa q-pin yZ iy)


  -- What the reader's begin reads, for a timer binder's instant.
  module At {X} (J : X ∈ Γ) {t e l} (w : W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l))
            (ex : ∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs′ y) {hJ} (bJ : BH hJ) (iJ : instant hJ ≡ cascade t e l) where
    I : Instant
    I = cascade t e l

    -- NO TIMER OF A READER'S WORLD OPENS THE INSTANT: the binder's row
    -- of it would lie in that world.
    timer-off : ∀ {H : Pos → Set} {x t′ e′ l′} → Ok H x → (∀ {h} → BH h → H h) → W H x (fired t′ e′ ▸ l′) → cascade t′ e′ l′ ≡ I → ⊥
    timer-off ok bh w′ k = proj₂ ok (bh bJ) w′ (⊑-inside (under-root hJ (trans iJ (sym k))))

    -- A binder's row of the instant the reader's world joined at a
    -- position past every tracker, the row under `q`.
    record Read (q : Pos) : Set₁ where
      constructor rd
      field
        {r-Y}   : Set
        r-Js    : r-Y ∈ Γ
        {r-h r-e} : Pos
        r-v     : Ev (AIE r-Y)
        r-pr    : Proper (Ann (EnvHeld.bound eh r-Js)) r-h r-v
        r-late  : Jt r-Js Tt ≺ r-e
        r-e≺h   : r-e ≺ r-h
        r-hz    : (r-h ⊕ [ sub r-e ]) ⊑ q
        r-ih    : instant r-h ≡ I

    mk-read : ∀ {q h e′} → BH h → (∀ zs → (P ⊕ zs) ≺ e′) → e′ ≺ h → (h ⊕ [ sub e′ ]) ⊑ q → instant h ≡ I → Read q
    mk-read hh past eh hz ih = let (_ , Js , v , pr) = in-binders Γ BR hh in rd Js v pr (jt-past Js past) eh hz ih

    -- AN OUTER ROW OF THE INSTANT under `q`.
    outer-read : ∀ {r ev q} → σ₁ r ev → r ⊑ q → instant r ≡ I → Real q → ¬ ¬ Read q
    outer-read {r} σr rq ir realq κ with from (outer-reads (proj₁ σr))
    ... | f-root _ iy = ex {r} ir (pastI (pastI (pastI (atI (cong (_∙ []) (trans iy (instant-⊕ c [ ix 1 ])))))))
    ... | f-timer w′ iy = timer-off ok-o (λ hh → inj₂ (bh-env hh)) (w-map ho-h w′) (trans (sym iy) ir)
    ... | f-hot (inj₁ (_ , s₀)) _ _ _ iy =
      ex {r} ir (pastI (pastI (pastI (pastI (atI (trans (cong (_∙ []) iy) (trans (empty-at m env (p ⊕ [ ix 1 ]) (proj₁ s₀)) (rootOf-ext p [ ix 1 ]))))))))
    ... | f-hot {h} {e′} (inj₂ hh) w⁼ eh hz iy =
      let hq = ⊑-trans {h ⊕ [ sub e′ ]} hz rq
      in κ (mk-read hh (λ zs → ≺-≼-≺ {P ⊕ zs} {c ⊕ [ ix 1 ]} {e′} (P≺o zs) (world-after⁼ w⁼ (real-sub hq realq))) eh hq (trans (sym iy) ir))

    -- A LANE'S ROW OF THE INSTANT under `q`.
    module _ {Q a y e₀ q} (xo : RO Q (out a)) (l : RV.Lane op Q a y e₀) (yq : y ⊑ q) (iy : instant y ≡ I) (realq : Real q) where
      sq′ : sub-at xo l ⊑ y → sub-at xo l ⊑ q
      sq′ sy = ⊑-trans {sub-at xo l} sy yq

      -- Under the lane's own subscription: its value's outer row, or the
      -- end of its chain's base lane, outside the base's subscription.
      base-read : CH.Base op (sub-at xo l) → sub-at xo l ⊑ y → ¬ ¬ Read q
      base-read B₀ sy κ with from (lane-reads (CH.Base.x₀ B₀) (CH.Base.l₀ B₀))
      ... | f-root px iy′ = CH.Base.out₀ B₀ (⊑-inside px , cong (_∙ []) iy′)
      ... | f-timer w′ iy′ =
        timer-off (lane-ok (CH.Base.x₀ B₀) (CH.Base.l₀ B₀)) bh-lh (w-map bh-lh w′) (trans (sym iy′) (trans (sym (CH.chain-inst (CH.Base.chain B₀))) (trans (sym (⊑-inst sy)) iy)))
      ... | f-hot {h} {e′} hh w⁼ eh hz ih =
        let hq = ⊑-trans {h ⊕ [ sub e′ ]} hz (⊑-trans {CH.Base.c₀ B₀} (CH.chain-⊑ (CH.Base.chain B₀)) (sq′ sy))
            c₀I = trans (sym (CH.chain-inst (CH.Base.chain B₀))) (trans (sym (⊑-inst sy)) iy)
            x₀ = CH.Base.x₀ B₀
            l₀ = CH.Base.l₀ B₀
        in κ (mk-read hh (λ zs → ≺-≼-≺ {P ⊕ zs} {sub-at x₀ l₀} {e′} (≺-trans {P ⊕ zs} {p₀₀ ⊕ [ ix 1 ]} {sub-at x₀ l₀} (P≺q₀ zs) (sub-late x₀ l₀))
                                    (world-after⁼ w⁼ (real-sub hq realq)))
                      eh hq (trans (sym ih) c₀I))

      root-read : sub-at xo l ⊑ y → ¬ ¬ Read q
      root-read sy = pick (sub-at xo l ≟ᵖ (Q ⊕ [ ix 1 ]))
        where
        pick : Dec (sub-at xo l ≡ Q ⊕ [ ix 1 ]) → ¬ ¬ Read q
        pick (no ne) = base-read (CH.base op xo l ne) sy
        pick (yes eq) =
          let (r , _ , σr , Qr) = ro-row xo
              rQ = subst (r ⊑_) (sym Qr) ((sub (p₀₀ ⊕ [ ix 1 ]) ∷ ix 1 ∷ ix 0 ∷ []) , refl)
              rs = subst (r ⊑_) (sym eq) (⊑-trans {r} rQ (⊑-snoc⁺ Q))
              rq = ⊑-trans {r} rs (sq′ sy)
          in outer-read σr rq (trans (sym (⊑-inst (⊑-trans {r} rs sy))) iy) realq

      lane-read : ¬ ¬ Read q
      lane-read κ with from (lane-reads xo l)
      ... | f-root sy _ = root-read sy κ
      ... | f-timer w′ iy′ = timer-off (lane-ok xo l) bh-lh (w-map bh-lh w′) (trans (sym iy′) iy)
      ... | f-hot {h} {e′} hh w⁼ eh hz ih =
        let hq = ⊑-trans {h ⊕ [ sub e′ ]} hz yq
        in κ (mk-read hh (λ zs → ≺-≼-≺ {P ⊕ zs} {sub-at xo l} {e′} (≺-trans {P ⊕ zs} {p₀₀ ⊕ [ ix 1 ]} {sub-at xo l} (P≺q₀ zs) (sub-late xo l))
                                    (world-after⁼ w⁼ (real-sub hq realq)))
                      eh hq (trans (sym ih) iy))

    Goal : Pos → Pos → Set₁
    Goal q n = Σ Set λ Y → Σ (Y ∈ Γ) λ Js → Σ Pos λ hq → Σ (AIE Y) λ aq → Ann (EnvHeld.bound eh Js) hq (out aq)
             × (holds n (proj₁ aq) ∨ holds n (routes-past aq)) ≡ true × instant hq ≡ I
             × Jt Js Tt ≺ hq × (hq ⊕ [ sub (Jt Js Tt) ]) ≺ q

    -- The row read holds the instant's name.
    held-at : ∀ {Y} (Js : Y ∈ Γ) {hq aq n} → Ann (EnvHeld.bound eh Js) hq (out aq) → instant hq ≡ I → nm (I ∙ []) ≡ n
            → (holds n (proj₁ aq) ∨ holds n (routes-past aq)) ≡ true
    held-at Js {hq} {aq} a ih nn =
      subst (λ k → (holds k (proj₁ aq) ∨ holds k (routes-past aq)) ≡ true) (trans (cong (λ i → nm (i ∙ [])) ih) nn)
        (row-holds Js a (λ x → ex {hq} ih (pastI (pastI (pastI (pastI (pastI x)))))))

    -- THE ROW READ IS THE ONE SOUGHT: shown, or the end, read as the
    -- nothing before it; never silent.
    finish : ∀ {rx} → Met M rx → ∀ {q b n} → (q , out (just (inj₁ (b , instEmit (mark begin) n)))) ∈ rx → instant q ≡ I → nm (I ∙ []) ≡ n
           → Read q → ¬ ¬ Goal q n
    finish mx {q} qi iq nn (rd Js {h} {e′} (out aq) pr late eh′ hz ih) κ =
      κ (_ , Js , h , aq , proj₁ pr , held-at Js (proj₁ pr) ih nn , ih , ≺-trans {Jt Js Tt} {e′} {h} late eh′
        , ≺-≼-≺ {h ⊕ [ sub (Jt Js Tt) ]} {h ⊕ [ sub e′ ]} {q} (sub-≺ h late) (⊑-≼ hz))
    finish mx {q} qi iq nn (rd Js {h} skip pr late eh′ hz ih) _ =
      begin-quiet mx qi (ex {q} iq) J w Js pr hush (⊑-trans {h} (⊑-snoc⁺ h) hz) ih
    finish mx {q} qi iq nn (rd Js {h} (pin _) pr late eh′ hz ih) _ =
      begin-quiet mx qi (ex {q} iq) J w Js pr held (⊑-trans {h} (⊑-snoc⁺ h) hz) ih
    finish mx {q} qi iq nn (rd {Y} Js {h} {e′} end pr late eh′ hz ih) κ =
      let b = EnvHeld.bound eh Js
          (w₀ , _ , se) = ann-end b (proj₁ pr)
          u = (w₀ ⊕ [ sub (AnnConn.sb b) ]) ⊕ [ ix 1 ]
      in src-ann-end b se λ (r , a₀ , aL) →
        let hL : h ≡ u ⊕ [ last ]
            hL = ≼-antisym {h} {u ⊕ [ last ]} (proj₂ pr aL) (proj₂ (ann-proper b aL _) (proj₁ pr))
            hq = u ⊕ [ ix 0 ]
            ih′ : instant hq ≡ instant h
            ih′ = trans (instant-⊕ u [ ix 0 ]) (trans (sym (instant-⊕ u [ last ])) (cong instant (sym hL)))
            jh = ≺-trans {Jt Js Tt} {e′} {h} late eh′
            under : (hq ⊕ [ sub (Jt Js Tt) ]) ≺ h
            under = subst (λ z → (hq ⊕ [ sub (Jt Js Tt) ]) ≺ z) (sym hL)
                      (subst (_≺ (u ⊕ [ last ])) (sym (⊕-assoc u [ ix 0 ] [ sub (Jt Js Tt) ]))
                        (Equivalence.from T-≡ (<ᵖ-part u {ix 0} {last} [ sub (Jt Js Tt) ] [] refl)))
        in κ (Y , Js , hq , (r , nothing) , a₀ , held-at Js a₀ (trans ih′ ih) nn , trans ih′ ih
             , inst-≺ {Jt Js Tt} {h} {Jt Js Tt} {hq} jh refl ih′
                 (λ eq → ex {P} (trans (sym tt-inst) (trans (sym (jt-inst Js Tt)) (trans eq ih))) (atI refl))
             , ≺-≼-≺ {hq ⊕ [ sub (Jt Js Tt) ]} {h} {q} under (⊑-≼ (⊑-trans {h} (⊑-snoc⁺ h) hz)))

  -- WHERE A READER'S BEGIN OF A TIMER BINDER'S INSTANT CAME FROM.
  begin-read : ∀ {rx} → Met M rx → ∀ {q b n} → (q , out (just (inj₁ (b , instEmit (mark begin) n)))) ∈ rx
             → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
             → nm (cascade t e l ∙ []) ≡ n → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs′ y)
             → ∀ {hJ} → BH hJ → instant hJ ≡ cascade t e l
             → ¬ ¬ (Σ Set λ Y → Σ (Y ∈ Γ) λ Js → Σ Pos λ hq → Σ (AIE Y) λ aq → Ann (EnvHeld.bound eh Js) hq (out aq)
                    × (holds n (proj₁ aq) ∨ holds n (routes-past aq)) ≡ true × instant hq ≡ cascade t e l
                    × Jt Js Tt ≺ hq × (hq ⊕ [ sub (Jt Js Tt) ]) ≺ q)
  begin-read mx {q} {outerB} {n} qi J {t} {e} {l} w nn ex bJ iJ κ =
    let mq = proj₁ (run-row∈ mx qi)
        iq = name-inst {q} {cascade t e l ∙ []} (trans (sym (named mq)) (sym nn))
        (c′ , w′ , _ , σc , _ , qeq) = outer-sent mq
    in At.outer-read J w ex bJ iJ σc ([ sub w′ ] , qeq) (trans (sym (instant-⊕ c′ [ sub w′ ])) (trans (cong instant (sym qeq)) iq)) (InvAt.real I-M mq)
         λ r → At.finish J w ex bJ iJ mx qi iq nn r κ
  begin-read mx {q} {laneB} {n} qi J {t} {e} {l} w nn ex bJ iJ κ =
    let mq = proj₁ (run-row∈ mx qi)
        iq = name-inst {q} {cascade t e l ∙ []} (trans (sym (named mq)) (sym nn))
        (y , qeq , _ , σy) = lane-row-lane mx qi
        (_ , _ , xo , _ , l′ , _) = σ₃-lane σy
    in At.lane-read J w ex bJ iJ xo l′ ([ sub LS.J ] , qeq) (trans (sym (instant-⊕ y [ sub LS.J ])) (trans (cong instant (sym qeq)) iq)) (InvAt.real I-M mq)
         λ r → At.finish J w ex bJ iJ mx qi iq nn r κ
  begin-read mx {b = closeB} qi J w nn ex _ _ κ = close-no (proj₁ (run-row∈ mx qi))
