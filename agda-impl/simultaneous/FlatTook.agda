{-# OPTIONS --guardedness #-}

-- A FLATMAP TOOK A HELD BINDER'S INSTANT FROM ITS READER: its rows are
-- its scan's, read past the four connects that share its outer
-- (`took-conn`).  A leaving row of the scan lies under a source row that
-- leaves its branch, which took a begin of the instant from the reader
-- (`m-begun`), and the scan passes that begin on unless it is spent at
-- the instant, which outside the subscription's own instant its shut
-- forbids (`CombDrop.shut`).
module simultaneous.FlatTook where

open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Data.Bool using (true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst; cong)
import Relation.Nullary as Nl
open import Relation.Nullary using (yes; no)

open import Tree using (Obs; FlatOp; flatMap; mergeᶠ; empty; of)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_; instant; frame; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; hot; enter; Proper; DenEnv; out; end; _≺_; _≼_)
open import denotation.Read using (Visible)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; W; world-after; _⊑_; ⊑-inside; ⊑-trans; ⊑-snoc; ⊑-snoc⁺; ⊑-refl; ⊑-≼;
  ⊕-injˡ; ⊕-injʳ; ⊕-assoc; ⊕-identityʳ; inW; step; join; plain-ix; plain-last) renaming (here to here⁼)
open import denotation.Laws.Modulus using (≺→≼; ≺-trans; ≺-≼-≺; ≼-trans; ≺-irrefl)
open import simultaneous.SObs using (lone; module Elaborate; Flat; Branch; outerB; laneB; closeB)
open import simultaneous.Relations using (Met)
open import simultaneous.Reach using (module Reached)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.Project using (run-prefix)
open import simultaneous.ScanPast using (run-catch)
open import simultaneous.HeldIdle using (comb-in)
open import simultaneous.WaitIdle using (outRows-++)
open import simultaneous.CombRun using (comb-run)
open import simultaneous.Routed using (Held; Early; Placed; ExI; exI-ext; nameOf; nm-inst; cnt)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.Instants using (frame-below)
open import simultaneous.Horizon using (past-sub)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.Counts using (Shuts; s-value; s-done)
open import simultaneous.TimerFirst using (name-eq)
open import simultaneous.HeldRead using (nameOf-rl)
open import simultaneous.HeldComb using (ev; init; past; outRows; Laid; laid; ended; laid-in; inv-past; lay)
open import simultaneous.FlatSim using (Inv; live; dead; react-sent)
open import simultaneous.EndDrop using (module CombDrop; sent-opens)
open import simultaneous.FlatKeeps using (module KeepsComb; sr-of)
open import simultaneous.FlatBegun using (module CombBegun; at-sent; eh-there)
open import simultaneous.HeldSrc using (module CombSrc; Opens; o-value; o-done; open-mark; open-value)
open import simultaneous.CombSent using (Closing; closing-mark; closing-value)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.CombFirst using (module CombFirst)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldTrigger using (module Trig; module Cat; module Spots)
open import simultaneous.HeldBase using (EnvHeld; Fresh; FirstBegun; IH; Ann; Took; TookD; Leaves; lv-out; lv-end; ann-hot-end; root-inst; fresh-adm)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; srcLane; react; combined)

sub≢ix : ∀ {e n} → sub e ≡ ix n → ⊥
sub≢ix ()

sub≢last : ∀ {e} → sub e ≡ last → ⊥
sub≢last ()

-- A row below a sub step lies below what the step hangs on, unless the
-- step is the one it ends in.
sub-up : ∀ a b {e l} → (a ⊕ [ sub e ]) ⊑ (b ⊕ [ l ]) → (sub e ≡ l → ⊥) → (a ⊕ [ sub e ]) ⊑ b
sub-up a b hs nl with ⊑-snoc b hs
... | inj₁ h  = h
... | inj₂ eq = ⊥-elim (nl (⊕-injʳ a b eq))

-- A row below a step lies below what the step hangs on, unless it hangs
-- on the step's own row.
drop-sub : ∀ {h e₁} y₀ {l} → Nl.¬ y₀ ⊑ h → (h ⊕ [ sub e₁ ]) ⊑ (y₀ ⊕ [ l ]) → (h ⊕ [ sub e₁ ]) ⊑ y₀
drop-sub {h} y₀ nh hz with ⊑-snoc y₀ hz
... | inj₁ h0 = h0
... | inj₂ eq = ⊥-elim (nh (subst (y₀ ⊑_) (⊕-injˡ y₀ h (sym eq)) (⊑-refl y₀)))

-- What a stream took survives dropping rows past its end.
took-proper : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} (eh : EnvHeld ρ env cs) {A} {t : EmissionSet (IE A)} {s}
            → Took eh t s → Took eh (Proper t) s
took-proper eh T Js aH {y = y} hy np lv (x , px) nx κ =
  T Js aH hy np lv x nx λ (yb , tb , yby , rest) → κ (yb , (tb , λ {c} ce → ≼-trans {yb} {y} {c} (≺→≼ {yb} {y} yby) (px ce)) , yby , rest)

-- A dead count is the instant's, and nothing.
inv-dead : ∀ {c s} → Inv c s → Flat.spent s ≡ true → c ≡ (Flat.at s , 0)
inv-dead (live sp′ _) sp with trans (sym sp) sp′
... | ()
inv-dead (dead _ _) _ = refl

-- A closing row opens nothing.
closing-opens : ∀ {B} {x : IE B} → Closing x → Opens x → ⊥
closing-opens cl o-value = closing-value cl
closing-opens cl o-done  = closing-mark cl (λ ()) (λ ())

shuts-of : ∀ {B} {x : IE B} → Opens x → Shuts x
shuts-of o-value = s-value
shuts-of o-done  = s-done

shuts-lv : ∀ {B} {v : IE B} → Leaves (out v) → Shuts v
shuts-lv (lv-out s) = s

vis-lv : ∀ {B} {e : _} → Leaves {B} e → Visible e
vis-lv (lv-out _) = tt
vis-lv lv-end     = tt

-- THE TRIGGER TOOK WHAT ITS SOURCE TOOK: its visible rows are its second
-- lane's, the source, subscribed at `s₁`, which no binder's end row
-- below a reader's lies above.
module TrigTook (m : Maybe ℕ) {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs p
                (g : GoodEnv env) (ok : Ok (Hots env) p) (ep : Early p) (eh : EnvHeld ρ env cs) (fr : Fresh eh p) where
  open Trig m ρ s env cs p g ok ep (fresh-adm eh) fr
  open Spots p

  module Ct = Cat G P cb Bk sb≺cb q₁≺cb e₁≺cb (λ y → world-after (InvAt.world I₁ y) (InvAt.real I₁ y)) (λ y → proj₂ (InvAt.pinned I₁ y))

  rw : ∀ {y e} → Leaves e → Ct.C y e → Ct.In y e
  rw (lv-out _) x = Ct.row x
  rw lv-end     x = Ct.end-row x

  took : TookD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) env′) → Took eh Ct.C P
  took td Js {h} aH {e₁} hy np lv x nx κ =
    td s₁ ok₁ fr₁ ep₁ Js aH hy np₁ lv (rw lv x) nx λ (yb , xb , yby , rest) → κ (yb , Ct.lift xb , yby , rest)
    where
      hv : Hots env h
      hv = ann-hot-end eh Js aH

      off : ∀ {w} → W (Hots env) p w → Nl.¬ (h ≡ w)
      off w refl = proj₂ ok hv w (⊑-inside (⊑-refl h))

      w₁ : W (Hots env) p (p ⊕ [ ix 1 ])
      w₁ = step here⁼ plain-ix
      wₑ : W (Hots env) p ((p ⊕ [ ix 1 ]) ⊕ [ last ])
      wₑ = step (inW w₁) plain-last
      wb : W (Hots env) p sb
      wb = step (inW (step (inW (step (inW (step here⁼ plain-ix)) plain-ix)) plain-ix)) plain-ix
      wc : W (Hots env) p cb
      wc = join (inj₂ wₑ) (inW wb) sb≺e₀

      np₁ : Nl.¬ ((h ⊕ [ sub e₁ ]) ⊑ s₁)
      np₁ hs with ⊑-snoc cb hs
      ... | inj₂ eq = sub≢ix (⊕-injʳ h cb eq)
      ... | inj₁ hc with ⊑-snoc ((p ⊕ [ ix 1 ]) ⊕ [ last ]) hc
      ...   | inj₂ eq = off wₑ (⊕-injˡ h ((p ⊕ [ ix 1 ]) ⊕ [ last ]) eq)
      ...   | inj₁ he with ⊑-snoc (p ⊕ [ ix 1 ]) he
      ...     | inj₂ eq = sub≢last (⊕-injʳ h (p ⊕ [ ix 1 ]) eq)
      ...     | inj₁ h1 with ⊑-snoc p h1
      ...       | inj₂ eq = sub≢ix (⊕-injʳ h p eq)
      ...       | inj₁ hp = np (⊑-trans {h ⊕ [ sub e₁ ]} hp (⊑-trans {p} (⊑-snoc⁺ p) (⊑-snoc⁺ (p ⊕ [ ix 0 ]))))

took-trigger : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs p
             → (g : GoodEnv env) → Ok (Hots env) p → Early p → (eh : EnvHeld ρ env cs) → Fresh eh p
             → let σ₀ = Proper (enter (ev m empty env) (p ⊕ [ ix 1 ])) in
               TookD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) (hot σ₀ ∷ env))
             → Took eh (enter (ev m (flatMap (mergeᶠ (just 1)) (λ c → srcLane ρ s c) (of (true ∷ false ∷ []))) (hot σ₀ ∷ env))
                              ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ]))
                       ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ])
took-trigger nothing  ρ s env cs p g ok ep eh fr td = TrigTook.took nothing ρ s env cs p g ok ep eh fr td
took-trigger (just n) ρ s env cs p g ok ep eh fr td = TrigTook.took (just n) ρ s env cs p g ok ep eh fr td

module TookComb (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
                 (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs)
                 (hs : ∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
                 (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
                 (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p)
                 (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                            ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs)) (T₁ : FirstBegun eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                 (TT : Took eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                 (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p))
                 (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p))
                 (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p))
                 (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p))
                 (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p))
                           (FlatHots.p₀₀ m ρ op f s env p))
                 (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p))
                 (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (g₃; I-M; mq′; toM; outer-shown; lane-shown; module OS; module LS; close-sent; close-marks; end-free; named)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; σ₃-lane; sub-at; shown-at)
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (σ₃-before)
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-took-shuts; prog-at)
  open CombBegun m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (begin-src; off-σ₁; mono-o; mono-l; tg-inj; begun-out; laid-before; rP)
  open KeepsComb m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (exempt)
  open CombDrop m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (shut)

  -- What a stream owes a row it leaves on: a begin of its name before it,
  -- under a reader's row of an emit of the binder end's instant.
  Got : EmissionSet (IE B) → ∀ {Y} → Y ∈ Γ → Pos → Pos → Pos → Set
  Got t {Y} Js h e₁ y = Σ Pos λ yb → t yb (out (instEmit (mark begin) (nameOf y))) × yb ≺ y
                      × Σ Pos λ h₁ → Σ (AIE Y) λ a₁ → Ann (EnvHeld.bound eh Js) h₁ (out a₁) × instant h₁ ≡ instant h × (h₁ ⊕ [ sub e₁ ]) ⊑ yb

  -- What a source row of the scan owes: a branch's begin of its name
  -- before it, under a reader's row of an emit of the instant.
  Begun : ∀ {Y} → Y ∈ Γ → Pos → Pos → Pos → Set
  Begun {Y} Js h e₁ q = Σ Pos λ qb → Σ Branch λ br → M qb (out (just (inj₁ (br , instEmit (mark begin) (nameOf q))))) × qb ≺ q
                      × Σ Pos λ h₁ → Σ (AIE Y) λ a₁ → Ann (EnvHeld.bound eh Js) h₁ (out a₁) × instant h₁ ≡ instant h × (h₁ ⊕ [ sub e₁ ]) ⊑ qb

  postulate
    -- A LANE QUEUED UNDER A BINDER'S END, ITS LANES' ROW LEAVING UNDER IT,
    -- FOLLOWS A BEGIN THE LANES SENT: the lane subscribed under the
    -- reader's end reads a binder long done, and a lane ahead of it took
    -- the begin of the instant.
    took-queue : ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → Shuts x → Nl.¬ ExI cs (y ⊕ [ sub LS.J ])
                → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → (h ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
                → (h ⊕ [ sub e₁ ]) ⊑ prog-at (sub-at xo l) → Nl.¬ Nl.¬ Begun Js h e₁ (y ⊕ [ sub LS.J ])

    -- THE SCAN'S SOURCE ENDS UNDER A BINDER'S END AFTER A BRANCH'S BEGIN
    -- OF THE INSTANT: its end is the last branch's, which took the begin.
    took-src-end : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ q} → (h ⊕ [ sub e₁ ]) ⊑ q → Nl.¬ (h ⊕ [ sub e₁ ]) ⊑ P
             → M q end → Nl.¬ ExI cs q → Nl.¬ Nl.¬ Begun Js h e₁ q

    -- A BRANCH'S BEGIN UNDER A READER'S EMIT ROW NEVER FINDS THE SCAN
    -- SPENT AT THE SUBSCRIPTION'S OWN INSTANT, a binder's end in it.
    -- `CombDrop.shut` exempts the subscription's instant.
    took-spent : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {h₁ a₁} → Ann (EnvHeld.bound eh Js) h₁ (out a₁)
             → instant h₁ ≡ instant h → ∀ {e₁} r₁ {qb br rest} → (h₁ ⊕ [ sub e₁ ]) ⊑ qb
             → Met M (r₁ ++ (qb , out (just (inj₁ (br , instEmit (mark begin) (Flat.at (proj₁ (past op init r₁))))))) ∷ rest)
             → Flat.spent (proj₁ (past op init r₁)) ≡ true → rootOf qb ≡ rootOf p → ⊥

  c⊑P : c ⊑ P
  c⊑P = ⊑-trans {c} (⊑-snoc⁺ c) (⊑-trans {p₀} (⊑-snoc⁺ p₀) (⊑-snoc⁺ p₀₀))

  -- AN OUTER ROW LEAVING UNDER A BINDER'S END IS THE OUTER'S COMPLETION,
  -- which the trigger took; the source shows the outer's begin.
  outer-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ y₀ x₀ x′} → (h ⊕ [ sub e₁ ]) ⊑ (y₀ ⊕ [ sub OS.J ])
              → Nl.¬ (h ⊕ [ sub e₁ ]) ⊑ P → σ₁ y₀ (out x₀) → M (y₀ ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , x′))))
              → Leaves {A} (out x₀) → Nl.¬ ExI cs (y₀ ⊕ [ sub OS.J ]) → Nl.¬ Nl.¬ Begun Js h e₁ (y₀ ⊕ [ sub OS.J ])
  outer-begun Js {h} aH {e₁} {y₀} hz np σy₀ mq lv nx κ =
    took-proper eh TT Js aH (drop-sub y₀ (off-σ₁ σy₀ Js aH) hz) (λ hs′ → np (⊑-trans {h ⊕ [ sub e₁ ]} (sub-up h c hs′ (λ ())) c⊑P)) lv σy₀
      (λ e → nx (exI-ext [ sub OS.J ] e)) λ (yb , σyb , yby₀ , h₁ , a₁ , A1 , i1 , hb) →
    outer-shown σyb (mq′ mq) (mono-o σyb σy₀ (≺→≼ {yb} {y₀} yby₀)) λ (_ , _ , mo , _ , _ , pn) →
    κ ( yb ⊕ [ sub OS.J ] , outerB
      , subst (λ z → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) z))))) (sym (nameOf-rl (⊑-snoc⁺ y₀))) (shown-at (toM mo) (pn refl))
      , OS.mono σyb σy₀ yby₀ , h₁ , a₁ , A1 , i1 , ⊑-trans {h₁ ⊕ [ sub e₁ ]} hb (⊑-snoc⁺ yb))

  -- A LANE ROW LEAVING UNDER A BINDER'S END FOLLOWS ITS LANE'S BEGIN, which
  -- the source shows, or its lane is queued under the end.
  lane-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ y₀ x} → (h ⊕ [ sub e₁ ]) ⊑ (y₀ ⊕ [ sub LS.J ])
             → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → Shuts x → Nl.¬ ExI cs (y₀ ⊕ [ sub LS.J ])
             → Nl.¬ Nl.¬ Begun Js h e₁ (y₀ ⊕ [ sub LS.J ])
  lane-begun Js {h} aH {e₁} {y₀} hz σy₀ mq sx nx κ =
    let (Q , a , xo , rn , l , nc) = σ₃-lane σy₀ in
    lane-took-shuts xo l Js aH hz sx l (λ e → nx (exI-ext [ sub LS.J ] e)) λ
      { (inj₁ (yb , lb , yby₀ , h₁ , a₁ , A1 , i1 , hb)) →
          let σyb = σ₃-before xo rn lb nc yby₀ σy₀ (λ ()) in
          lane-shown σyb (mq′ mq) (mono-l σyb σy₀ (≺→≼ {yb} {y₀} yby₀)) λ (_ , _ , mo , _ , _ , pn) →
          κ ( yb ⊕ [ sub LS.J ] , laneB
            , subst (λ z → M (yb ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark begin) z))))) (sym (nameOf-rl (⊑-snoc⁺ y₀))) (shown-at (toM mo) (pn refl))
            , LS.mono σyb σy₀ yby₀ , h₁ , a₁ , A1 , i1 , hb)
      ; (inj₂ hq) → took-queue xo l sx nx Js aH hz hq κ }

  -- A SOURCE ROW THE SCAN LEAVES ON, UNDER A BINDER'S END, FOLLOWS A
  -- BRANCH'S BEGIN OF ITS NAME: its branch took one.
  m-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ q b x′} → (h ⊕ [ sub e₁ ]) ⊑ q → Nl.¬ (h ⊕ [ sub e₁ ]) ⊑ P
          → M q (out (just (inj₁ (b , x′)))) → Opens x′ → Nl.¬ ExI cs q → Nl.¬ Nl.¬ Begun Js h e₁ q
  m-begun Js aH {b = outerB} hz np mq o-value nx with OS.split (mq′ mq)
  ... | _ , ex , _ , refl , _ , _ = ⊥-elim (open-value (tg-inj ex))
  m-begun Js aH {b = outerB} hz np mq o-done nx with OS.split (mq′ mq)
  ... | _ , ex , y₀ , refl , σy₀ , _ with open-mark {A} {B} (tg-inj ex) (λ ())
  ...   | refl = outer-begun Js aH hz np σy₀ mq (lv-out s-done) nx
  m-begun Js aH {b = laneB} hz np mq ox nx with LS.split (mq′ mq)
  ... | _ , ex , y₀ , refl , σy₀ , _ with tg-inj ex
  ...   | refl = lane-begun Js aH hz σy₀ mq (shuts-of ox) nx
  m-begun Js aH {b = closeB} hz np mq ox nx with close-sent mq
  ... | _ , _ , σc , _ = ⊥-elim (closing-opens (close-marks σc) ox)

  -- Rows the scan laid out before a source row lie before it.
  prefix-before : ∀ r₁ {qb a rest} → Met M (r₁ ++ (qb , out a) ∷ rest) → ∀ {k e′} → (k , e′) ∈ outRows op init r₁ → k ≺ qb
  prefix-before r₁ {qb} {a} {rest} mt i with laid-in op init r₁ i
  ... | laid _ _ refl _ =
    laid-before (run-prefix (r₁ ++ (qb , out a) ∷ []) (subst (Met M) (sym (++-assoc r₁ [ (qb , out a) ] rest)) mt)) i
                (proj₁ (run-row∈ mt (∈-++⁺ʳ r₁ (here refl))))
  ... | ended r₁′ _ refl = ⊥-elim (end-free r₁ mt (∈-++⁺ʳ r₁′ (here refl)))

  -- A frame-named source row past the scan's subscription shares its instant.
  frame-own : ∀ {q e₀} → M q e₀ → nameOf q ≡ root → rootOf q ≡ rootOf P
  frame-own {q} mq nr =
    let iq  = trans (sym (nm-inst (instant q))) (cong instant nr)
        iP  = frame-below {P} {q} (world-after (InvAt.world I-M mq) (InvAt.real I-M mq)) iq
    in cong (_∙ []) (trans iq (sym iP))

  -- A BRANCH'S BEGIN BEFORE A SOURCE ROW OVER A LEAVING ROW IS PASSED ON:
  -- the scan sends it, or is spent at its instant, which the shut forbids
  -- outside the subscription's own instant.
  scan-took : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ y e} → Leaves e → Nl.¬ ExI cs y
            → ∀ rx₁ {q e₀ rx₂} → Met M (rx₁ ++ (q , e₀) ∷ rx₂) → M q e₀ → q ⊑ y → (y , e) ∈ outRows op init (rx₁ ++ (q , e₀) ∷ rx₂)
            → Begun Js h e₁ q → Nl.¬ Nl.¬ Got scanned Js h e₁ y
  scan-took Js {h} aH {e₁} {y} {e} lv nx rx₁ {q} {e₀} {rx₂} mx mq qy yi (qb , br , mqb , qbq , h₁ , a₁ , A1 , i1 , hb) κ
    with run-catch rx₁ mx mqb tt tt qbq
  ... | r₁ , r₂ , e″ , refl with InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ˡ (∈-++⁺ʳ r₁ (here refl))))) mqb
  ...   | refl = pick (begun-out br n st)
    where
      n  = nameOf q
      st = proj₁ (past op init r₁)
      eb = out (just (inj₁ (br , instEmit (mark begin) n)))
      tl = r₂ ++ (q , e₀) ∷ rx₂

      mx′ : Met M (r₁ ++ (qb , eb) ∷ tl)
      mx′ = subst (Met M) (++-assoc r₁ ((qb , eb) ∷ r₂) ((q , e₀) ∷ rx₂)) mx

      mt₁ : Met M (r₁ ++ (qb , eb) ∷ [])
      mt₁ = run-prefix (r₁ ++ (qb , eb) ∷ []) (subst (Met M) (sym (++-assoc r₁ [ (qb , eb) ] tl)) mx′)

      noend : ∀ {c} → (c , end) ∈ r₁ → ⊥
      noend = end-free r₁ mx′

      rows : outRows op init (r₁ ++ (qb , eb) ∷ []) ≡ outRows op init r₁ ++ lay qb 0 (proj₂ (react op (past op init r₁) (just (inj₁ (br , instEmit (mark begin) n)))))
      rows = trans (outRows-++ op init r₁ ((qb , eb) ∷ []) noend)
                   (cong (outRows op init r₁ ++_) (++-identityʳ (lay qb 0 (proj₂ (react op (past op init r₁) (just (inj₁ (br , instEmit (mark begin) n))))))))

      sh : ∀ {w v} → (w , out v) ∈ outRows op init r₁ ++ lay qb 0 (proj₂ (react op (past op init r₁) (just (inj₁ (br , instEmit (mark begin) n)))))
         → scanned w (out v)
      sh i = proj₁ (run-row∈ (comb-in m op src env′ P g₃ ok₃ mt₁) (subst (_ ∈_) (sym rows) i))

      iqy : rootOf y ≡ rootOf q
      iqy = trans (cong rootOf (proj₂ qy)) (rootOf-ext q (proj₁ qy))

      qb-apart : Nl.¬ qb ⊑ q
      qb-apart ([] , refl)    = ≺-irrefl {qb} (subst (qb ≺_) (⊕-identityʳ qb) qbq)
      qb-apart (_ ∷ _ , refl) = InvAt.flat I-M mqb mq

      pick : (n ≡ Flat.at st × Flat.spent st ≡ true) ⊎ (proj₂ (react op (past op init r₁) (just (inj₁ (br , instEmit (mark begin) n)))) ≡ instEmit (mark begin) n ∷ [])
           → ⊥
      pick (inj₂ eo) =
        κ ( w
          , subst (λ z → scanned w (out (instEmit (mark begin) z))) (sym (nameOf-rl qy))
              (sh (∈-++⁺ʳ (outRows op init r₁) (subst (λ zs → (w , out (instEmit (mark begin) n)) ∈ lay qb 0 zs) (sym eo) (here refl))))
          , ≺-≼-≺ {w} {q} {y} (past-sub {qb} {w} {q} (ix 1 ∷ ix 0 ∷ [] , refl) (≺→≼ {qb} {q} qbq) qb-apart) (⊑-≼ qy)
          , h₁ , a₁ , A1 , i1 , ⊑-trans {h₁ ⊕ [ sub e₁ ]} hb (ix 1 ∷ ix 0 ∷ [] , refl))
        where w = qb ⊕ (ix 1 ∷ ix 0 ∷ [])
      pick (inj₁ (na , sp)) with rootOf y ≟ᵖ rootOf p
      ... | yes ry =
        took-spent Js aH A1 i1 r₁ hb (subst (λ z → Met M (r₁ ++ (qb , out (just (inj₁ (br , instEmit (mark begin) z)))) ∷ tl)) na mx′) sp
          (trans (root-inst {qb} {q} (name-eq {qb} {q} (sym (named mqb)))) (trans (sym iqy) ry))
      ... | no ne with at-sent op init r₁
      ...   | inj₁ fa = ne (trans iqy (trans (frame-own mq (trans na fa)) rP))
      ...   | inj₂ (w , wi) = shut mx′ R₁ R₂ (outRows-++ op init r₁ ((qb , eb) ∷ tl) noend) (cong proj₂ cz) bq vy (sr-of lv) iq (exempt nx ne)
        where
          R₁ = outRows op init r₁
          R₂ = outRows op (past op init r₁) ((qb , eb) ∷ tl)
          cz = inv-dead (inv-past op r₁) sp
          bq : (w , out (instEmit (mark begin) (proj₁ (cnt R₁)))) ∈ R₁
          bq = subst (λ z → (w , out (instEmit (mark begin) z)) ∈ R₁) (sym (cong proj₁ cz)) wi
          yi′ : (y , e) ∈ R₁ ++ R₂
          yi′ = subst ((y , e) ∈_) (outRows-++ op init r₁ ((qb , eb) ∷ tl) noend)
                  (subst (λ z → (y , e) ∈ outRows op init z) (++-assoc r₁ ((qb , eb) ∷ r₂) ((q , e₀) ∷ rx₂)) yi)
          vy : (y , e) ∈ R₂
          vy with ∈-++⁻ R₁ yi′
          ... | inj₂ v  = v
          ... | inj₁ v₁ = ⊥-elim (≺-irrefl {y} (≺-trans {y} {qb} {y} (prefix-before r₁ mx′ v₁) (≺-≼-≺ {qb} {q} {y} qbq (⊑-≼ qy))))
          iq : rootOf y ≡ rootOf w
          iq = let (qw , _ , mw , qww) = begin-src (sh (∈-++⁺ˡ wi))
               in trans iqy (root-inst {q} {w} (name-eq {q} {w} (sym (trans (nameOf-rl qww) (trans (sym (named mw)) (sym na))))))

  -- What the scan leaves on, it left on under a source row.
  took-at : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ y e} → (h ⊕ [ sub e₁ ]) ⊑ y → Nl.¬ (h ⊕ [ sub e₁ ]) ⊑ P
          → Leaves e → Nl.¬ ExI cs y → ∀ {rx} → Met M rx → (y , e) ∈ outRows op init rx → Laid op init rx y e → Nl.¬ Nl.¬ Got scanned Js h e₁ y
  took-at Js {h} aH {e₁} hy np lv nx mx yi (laid rx₁ {q} {x₁} rx₂ {j} refl vi) =
    let (b , x′ , ex₁ , ox) = sent-opens (react-sent op (past op init rx₁) x₁ vi) (shuts-lv lv)
        mq₀ = proj₁ (run-row∈ mx (∈-++⁺ʳ rx₁ (here refl)))
        mq  = subst (λ z → M q (out z)) ex₁ mq₀
        hz  = sub-up h q (sub-up h (q ⊕ [ ix 1 ]) (subst ((h ⊕ [ sub e₁ ]) ⊑_) (sym (⊕-assoc q [ ix 1 ] [ ix j ])) hy) (λ ())) (λ ())
    in λ κ → m-begun Js aH hz np mq ox (λ e → nx (exI-ext (ix 1 ∷ ix j ∷ []) e)) λ bg →
       scan-took Js aH lv nx rx₁ mx mq₀ (ix 1 ∷ ix j ∷ [] , refl) yi bg κ
  took-at Js aH hy np lv nx mx yi (ended rx₁ {q} rx₂ refl) κ =
    let mq = proj₁ (run-row∈ mx (∈-++⁺ʳ rx₁ (here refl))) in
    took-src-end Js aH hy np mq nx λ bg → scan-took Js aH lv nx rx₁ mx mq (⊑-refl q) yi bg κ

  took-comb : Took eh scanned P
  took-comb Js {h} aH {e₁} {y} {e} hy np lv x nx κ =
    Reached.reach (ev m (combined op tk) env′) P (inv-ev m (combined op tk) env′ g₃ P ok₃) x (vis-lv lv) λ (rs , mt) →
      comb-run m op src env′ P g₃ ok₃ mt λ (rx , mx , ext , eq) →
        let yi = subst ((y , e) ∈_) eq (∈-++⁺ˡ (∈-++⁺ʳ rs (here refl))) in
        took-at Js aH hy np lv nx mx yi (laid-in op init rx yi) κ
