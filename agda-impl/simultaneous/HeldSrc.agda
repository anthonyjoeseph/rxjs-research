{-# OPTIONS --guardedness #-}

-- A FLATMAP'S SCAN SOURCE HOLDS (`CombSrc`): the three branches it reads,
-- the scan's counters against them row by row, and the source's end.
module simultaneous.HeldSrc where

open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup; _∷_) renaming ([] to []ᵉ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; z≤n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)

open import Tree using (Obs; FlatOp; empty; of; map; flatMap; mergeᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_; _≟ⁱ_; ix; sub; last; _⊕_; Path; _∙_; instant)
open import denotation.Events using (Timeline; <ᵖ-between; fresh; <ᵖ-part; <ᵖ-down)
open import denotation.EmissionSet using (hot; enter; ⟦_⟧; DenEnv; module Op; Ev; out; end; Few; _≼_; EmissionSet; Proper; _≺_)
open import simultaneous.SObs using (lone; module Elaborate; Flat; outerB; laneB; closeB)
open import simultaneous.Relations using (Met)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (Held; Early; Idle; Ex; nameOf; nm; Valued; opos; cnt; Carried; c-done; c-over; nm-inst)
open import denotation.Laws.Worlds using (Hots; GoodEnv; ⊕-assoc; Ok; Lawful; Shows; ⊑-snoc; ⊕-identityʳ; ⊑-inside; ok-step; ok-in;
  _⊑_; InvAt; InvD; world-after; W; ⊑-≼; pinby-silent; ⊑-trans; ⊑-refl; ⊑-snoc⁺)
open import simultaneous.InvReads using (inv-evʳ; watch-r)
open import simultaneous.LaneLocal using (inv-ev; Fit; proper-fit; held-fit; module LaneReal; late-ext)
open import simultaneous.CombSent using (src-op; own-op; cat-op; tag-op; no-track; no-close; tag-branch; Cat-of; Tag; sent-branch; Closing; closing-mark; closing-value; closer-marks; closer-good; src-where; src-stop; Where; Under; AllEnded) renaming (under to w-under; past to w-past)
open import denotation.EmissionSet using (map-end) renaming (ended to r-ended; late to r-late; shown to r-shown)
open import simultaneous.DenRows using (map-out′; hot-out)
open import simultaneous.HeldConnect using (early-inst; rootOf-ext)
open import denotation.Laws using (good-cons)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Relation.Unary.Any using (here; there)
open import simultaneous.InstEmit using (begin; completed; instEmit; value; mark; over; outerOpen; outerDone; laneDone)
open import Data.Product using (_×_; _,_; proj₁; Σ; proj₂)
open import Data.Unit using (⊤; tt)
open import simultaneous.BranchSplit using (SrcOf; bview)
open import simultaneous.LaneSplit using (Ln; module HotSplit)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.CloseDone using (module CloseDone)
open import simultaneous.CombSent using (Clo)
open import simultaneous.FlatLanes using (Tg)
import denotation.Laws.ShowsJoin as SJ
open import denotation.Laws.ShowsOps using (sk-of; module Take)
open import denotation.Laws.Shows using (Step; k-shows; shows-k; sk-down; sk-trunc)
open import denotation.Laws.Worlds.Leaves using (of-inv)
open import denotation.Laws.Modulus using (≺→≼; ≺-≼-≺; ≼-≺-≺; ≺-irrefl; ≺-ext; ≺-trans; ≺-absurd; ≼-refl; ≼-or-≻; ≼-split; entered-few)
open import simultaneous.CombSent using (fed-op; Fed; sent-track; tag-outer)
open import simultaneous.HeldBase using (EnvHeld; Fresh)
open import simultaneous.HeldFirst using (IH; fresh-adm)
open import simultaneous.HeldConnEv using (shows-ev; module FlatHots; ev-none)
open import simultaneous.Routed using (Placed; Adm; adm-∪; ok-ix)
open import denotation.Laws.Worlds using (plain-ix; widen; Anc; anc-trans; world-anc; up; self; plain; l-root; l-in; l-hot; inW) renaming (lead to w-lead; apart to anc-apart)
open import simultaneous.FlatLanes using (end-last; BProj; past-within; within-of; within₀; co)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-map⁺)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; count; elab; srcLane; laneSrc; annotate; marked; trackers; closer; combined; laneˢ; each; coldˢ;
  Input; react; going; fed; opening; anyHolds; branch; restamp; wrapped; Out; cut; left)
open import simultaneous.HeldComb using (ev; init; from; past)
open import simultaneous.FlatSim using (tot)
open import simultaneous.HeldComb using (ev)
open import Data.Bool.Properties using (T-≡)
open import Relation.Nullary using (¬_)
import Relation.Nullary as Nl
open import Data.Sum using (_⊎_; [_,_]′; inj₁; inj₂)
open import simultaneous.Layers using (run-tail; run-after) renaming (run-row to run-row∈)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.Instants using (_≺ⁱ_; ≺-instant; instant-≺; frame-least; btw)
open import simultaneous.OwnEnds using (module OwnEnds)
open import denotation.Read using (Visible; After; cursor; Run; loud) renaming (_∷_ to _∷ᴿ_)
open import Function using (Equivalence; _|>′_)
open import Data.Bool using (true; false)
open import simultaneous.Project using (run-prefix)
import denotation.Read as Run
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
import denotation.EmissionSet as ES
open import denotation.Laws.HotBelow using (under-hot)
open import simultaneous.OuterSplit using (count-open; module OuterSplit)
open import simultaneous.ScanAbove using (Good; Conv; Above; past-above; bproj-snoc)
open import simultaneous.HeldDefer using (sync-up)
open import simultaneous.HeldTrigger using (≺-part)
open import simultaneous.HeldTake using (sync-ext; ex-ext)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-∃++)
open import simultaneous.ProperIdle using (proper-idle; run-up)

open import Tree using (Obs; FlatOp; empty; of; map; flatMap)


-- A row between two of one instant is of it.
between-inst : ∀ {y q z} → y ≺ q → q ≼ z → instantOf z ≡ instantOf y → instantOf y ≡ instantOf q
between-inst {y} {q} {z} yq qz zy with instantOf y ≟ⁱ instantOf q
... | Nl.yes e = e
... | Nl.no ne = ⊥-elim (qz (instant-≺ z q (subst (_≺ⁱ instantOf q) (sym zy) (≺-instant y q yq ne))))

-- An opened outer row is a mark it was, unless it opens.
opaque
  open-mark : ∀ {A B} {x : IE A} {m n} → opening {B = B} x ≡ instEmit (mark m) n → (m ≡ outerOpen → ⊥) → x ≡ instEmit (mark m) n
  open-mark {x = instEmit (value _) _} refl no = ⊥-elim (no refl)
  open-mark {x = instEmit (mark _) _}  refl _  = refl

open-value : ∀ {A B} {x : IE A} {a n} → opening {B = B} x ≡ instEmit (value a) n → ⊥
open-value {x = instEmit (value _) _} ()
open-value {x = instEmit (mark _) _}  ()

-- A stream's proper rows show their hangs as it does.
proper-shows : ∀ {A} {t : EmissionSet A} → Shows t → Shows (Proper t)
proper-shows {t = t} sh = k-shows λ n → sk-down (λ x ¬e → ¬e (_ , proj₁ x)) dn (shows-k sh)
  where
    dn : ∀ {q e k e′} → Proper t q e → t k e′ → k ≺ q → ¬ ¬ Σ _ (Proper t k)
    dn {q} {k = k} (_ , pr) x kq ¬s = ¬s (_ , x , λ {c} xc → ≺→≼ {k} {c} (≺-≼-≺ {k} {q} {c} kq (pr xc)))

-- A branch's next row is of the source's next row's instant,
named-at : ∀ J {w q} → (w ≡ q ⊎ q ≡ w ⊕ [ sub J ]) → nameOf w ≡ nameOf q
named-at J     (inj₁ refl) = refl
named-at J {w} (inj₂ refl) = cong nm (sym (rootOf-ext w [ sub J ]))

-- and no later than it.
next-≼ : ∀ J {w q} → (w ≡ q ⊎ q ≡ w ⊕ [ sub J ]) → w ≼ q
next-≼ J {w} (inj₁ refl) = ≼-refl {w}
next-≼ J {w} (inj₂ refl) = ≺→≼ {w} {w ⊕ [ sub J ]} (≺-ext w [])

-- What a branch's row opens past the scan unchanged: a value, or a completion.
data Opens {A : Set} : IE A → Set where
  o-value : ∀ {a n} → Opens (instEmit (value a) n)
  o-done  : ∀ {n} → Opens (instEmit (mark completed) n)

-- WHAT THE SCAN'S SOURCE MEETS, read past the three connects: a
-- tracker's report, a branch's row re-keyed where the branch's reader
-- subscribed it, or the end, under the scan's own subscription.
module CombSrc (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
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

  L₀ : Lawful σ₀
  L₀ = src-lawful {A = ⊤} {B = ⊤} {s = ev m empty env} {F = λ h → ev m empty (h ∷ env)} (inv-ev m empty env gd) (λ L → inv-ev m empty (hot _ ∷ env) (good-cons L gd)) p ok

  g₂ : GoodEnv (hot σ₂ ∷ hot σ₁ ∷ env₀)
  g₂ = good-cons L₂ (good-cons L₁ (good-cons L₀ gd))

  -- Admissible under the binders, past the flatMap's three connects.
  ad₂ : Adm (Hots (hot σ₂ ∷ hot σ₁ ∷ env₀)) (Fresh eh)
  ad₂ = adm-∪ {t = σ₂} (adm-∪ {t = σ₁} (adm-∪ {t = σ₀} (fresh-adm eh)))

  fr₀₀ : Fresh eh p₀₀
  fr₀₀ = Adm.bare (fresh-adm eh) (Adm.bare (fresh-adm eh) (Adm.bare (fresh-adm eh) fr λ ()) λ ()) λ ()

  fr₁ : Fresh eh (p₀₀ ⊕ [ ix 1 ])
  fr₁ = Adm.step ad₂ ok₂ fr₀₀ plain-ix

  -- The binders, read under a lane's hot.
  eh₄ : ∀ {t : EmissionSet ⊤} → EnvHeld (λ i → there (there (there (there (ρ i))))) (hot t ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) cs
  eh₄ = record { bound = λ {X} i → EnvHeld.bound eh {X} i ; apart = λ {X} {Y} i j → EnvHeld.apart eh {X} {Y} i j
              ; worlds = λ {X} i → EnvHeld.worlds eh {X} i ; outside = λ {X} i → EnvHeld.outside eh {X} i
              ; src-worlds = λ {X} i → EnvHeld.src-worlds eh {X} i ; above = λ {X} {Y} i j → EnvHeld.above eh {X} {Y} i j
              ; sends = λ {X} i → EnvHeld.sends eh {X} i
              ; first = λ {X} {Y} i j → EnvHeld.first eh {X} {Y} i j ; clear = EnvHeld.clear eh ; unlisted = EnvHeld.unlisted eh ; within = EnvHeld.within eh ; owned = EnvHeld.owned eh }

  g₃ : GoodEnv env′
  g₃ = good-cons L₃ g₂

  I-M : InvAt (Hots env′) P M
  I-M = inv-ev m src env′ g₃ P ok₃

  -- The flatMap's three connects share the instant of its subscription.
  rP : rootOf P ≡ rootOf p
  rP = trans (rootOf-ext p₀₀ [ ix 0 ]) (trans (rootOf-ext p₀ [ ix 0 ]) (trans (rootOf-ext c [ ix 0 ]) (rootOf-ext p [ ix 0 ])))

  -- WHAT EACH BRANCH SENT, row by row: a row of the outer, the closer or
  -- the lanes, one `sub` below where that branch shows it.
  opaque
    outer-sent : ∀ {q y} → M q (out (just (inj₁ (outerB , y))))
               → Σ Pos λ c → Σ Pos λ w → Σ (IE A) λ x → σ₁ c (out x) × opening x ≡ y × q ≡ c ⊕ [ sub w ]
    outer-sent r with sent-branch tk env′ m P r
    ... | w , l with map-out′ opening (hot σ₁) w l
    ...   | x , l′ , refl with hot-out l′
    ...     | c′ , σc , _ , refl = c′ , w , x , σc , refl , refl

  lane-sent : ∀ {q x} → M q (out (just (inj₁ (laneB , x)))) → Σ Pos λ c → Σ Pos λ w → σ₃ c (out x) × q ≡ c ⊕ [ sub w ]
  lane-sent r with sent-branch tk env′ m P r
  ... | w , l with hot-out l
  ...   | c′ , σc , _ , refl = c′ , w , σc , refl

  opaque
    close-sent : ∀ {q x} → M q (out (just (inj₁ (closeB , x)))) → Σ Pos λ c → Σ Pos λ w → σ₂ c (out x) × q ≡ c ⊕ [ sub w ]
    close-sent r with sent-branch tk env′ m P r
    ... | w , l with hot-out l
    ...   | c′ , σc , _ , refl = c′ , w , σc , refl

  -- Where the source reads its watch, which reads only the binders' hots.
  Sw : Pos
  Sw = (P ⊕ [ ix 0 ]) ⊕ [ ix 1 ]

  ok-S : Ok (Hots env) Sw
  ok-S with ok-step (P ⊕ [ ix 0 ]) (ok-ix P ok₃)
  ... | r , dj = r , λ hh w ins → dj (inj₂ (inj₂ (inj₂ (inj₂ hh)))) (widen σ₃ (widen σ₂ (widen σ₁ (widen σ₀ w)))) ins

  I-S : InvAt (Hots env) Sw (enter (ev m tk env′) Sw)
  I-S = inv-evʳ m tk env′ (λ i → InvD (Hots env) (lookup env′ i)) (λ n → watch-r Γ (λ i → there (there (there (there (ρ i))))) λ j → proj₁ (gd (ρ (∈-map⁺ AIE j))))
          (λ i u → u) Sw ok-S

  -- WHAT LEADS A WATCH ROW: a position leading where the source reads the
  -- watch, one in that reading's world, or one leading a binder's row.
  watch-lead : ∀ {q x y} → M q (out (just (inj₂ x))) → y ⊑ q → y ⊑ Sw ⊎ Anc P y ⊎ Σ Pos λ h → Hots env h × y ⊑ h
  watch-lead r le with w-lead (inW (InvAt.world I-S (sent-track tk env′ m P r))) le
  ... | l-root yS   = inj₁ yS
  ... | l-in v      = inj₂ (inj₁ (anc-trans (up (up self (plain plain-ix refl)) (plain plain-ix refl)) (world-anc v)))
  ... | l-hot hh yh = inj₂ (inj₂ (_ , hh , yh))

  -- The lanes' rows, each as it claims, over the programs they share.
  lane-fit : Fit (Fresh eh) σ₃
  lane-fit = proper-fit (LaneReal.realE m {Fr = Fresh eh} op f (λ i → there (there (there (there (ρ i))))) σ₂ σ₁ env₀ g₂ L₁
               (λ r → Held.early H₁ (proj₁ r)) (λ r → Held.ends H₁ (proj₁ r)) tp ad₂
               (λ a {t} L q okq fq eq → held-fit (IH.holds (hf a (λ i → there (there (there (there (ρ i)))))) (hot t ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) cs
                                   (good-cons L g₂) (eh₄ {t}) q okq fq eq)
                                   (IH.placed (hf a (λ i → there (there (there (there (ρ i)))))) (hot t ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) cs
                                   (good-cons L g₂) (eh₄ {t}) q okq fq eq))
               (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ (early-inst [ ix 1 ] (early-inst [ ix 0 ] (early-inst [ ix 0 ] (early-inst [ ix 0 ] ep)))))

  lane-named  : ∀ {q n} → σ₃ q (out (instEmit (mark begin) n)) → n ≡ nameOf q
  lane-named = Fit.fine lane-fit

  lane-early  : ∀ {q a n} → σ₃ q (out (instEmit (value a) n)) → Early q
  lane-early = Fit.fine lane-fit

  lane-late   : ∀ {q n} → σ₃ q (out (instEmit (mark over) n)) → Valued (rootOf q) × opos (rootOf q) ⊑ q
  lane-late = Fit.fine lane-fit

  lane-done   : ∀ {q n} → σ₃ q (out (instEmit (mark completed) n)) → Early q
  lane-done = Fit.fine lane-fit

  -- A lane's end lies before its step's over.
  lane-ends   : ∀ {q} → σ₃ q end → Early q
  lane-ends = Fit.ends lane-fit

  -- The closer ends where it is subscribed or where the outer ends.
  close-ends : ∀ {q} → σ₂ q end → Early q
  close-ends (r , _) =
    closer-good m σ₁ env₀ L₁ Early (λ e zs → early-inst zs e) (λ y → Held.ends H₁ (proj₁ y))
      (p₀ ⊕ [ ix 1 ]) (early-inst [ ix 1 ] (early-inst [ ix 0 ] (early-inst [ ix 0 ] ep))) r

  opaque
    close-marks : ∀ {q x} → σ₂ q (out x) → Closing x
    close-marks (r , _) = closer-marks m (hot σ₁ ∷ env₀) _ r

  cs′ : List Pos
  cs′ = P ∷ p₀₀ ∷ p₀ ∷ c ∷ p ∷ cs

  -- Every exempt burst opens before the flatMap's lanes.
  pP : p ⊑ P
  pP = ⊑-trans (⊑-snoc⁺ p) (⊑-trans (⊑-snoc⁺ c) (⊑-trans (⊑-snoc⁺ p₀) (⊑-snoc⁺ p₀₀)))

  under-P : ∀ {d} → d ∈ cs′ → d ≼ P
  under-P (here refl)                         = ⊑-≼ (⊑-refl P)
  under-P (there (here refl))                 = ⊑-≼ (⊑-snoc⁺ p₀₀)
  under-P (there (there (here refl)))         = ⊑-≼ (⊑-trans (⊑-snoc⁺ p₀) (⊑-snoc⁺ p₀₀))
  under-P (there (there (there (here refl)))) = ⊑-≼ (⊑-trans (⊑-snoc⁺ c) (⊑-trans (⊑-snoc⁺ p₀) (⊑-snoc⁺ p₀₀)))
  under-P (there (there (there (there (here refl))))) = ⊑-≼ pP
  under-P {d} (there (there (there (there (there i))))) = ≺→≼ {d} {P} (≺-≼-≺ {d} {p} {P} (proj₁ (proj₂ fr) i) (⊑-≼ pP))

  -- THE READINGS UNDER THE SCAN'S SOURCE: the outer at its subscription,
  -- the closer over it, the lanes over both.
  ok₀′ : Ok (Hots env₀) c
  ok₀′ = body-ok {A = ⊤} {B = ⊤} {s = ev m empty env} {F = λ h → ev m empty (h ∷ env)} (inv-ev m empty env gd) (λ L → inv-ev m empty (hot _ ∷ env) (good-cons L gd)) p ok

  I₁ : InvAt (Hots env₀) (c ⊕ [ ix 1 ]) (enter (ev m trig env₀) (c ⊕ [ ix 1 ]))
  I₁ = inv-ev m trig env₀ (good-cons L₀ gd) (c ⊕ [ ix 1 ]) (ok-step c ok₀′)

  I₂ : InvAt (Hots (hot σ₁ ∷ env₀)) (p₀ ⊕ [ ix 1 ]) (enter (ev m (closer {B = B}) (hot σ₁ ∷ env₀)) (p₀ ⊕ [ ix 1 ]))
  I₂ = inv-ev m (closer {B = B}) (hot σ₁ ∷ env₀) (good-cons L₁ (good-cons L₀ gd)) (p₀ ⊕ [ ix 1 ]) (ok-step p₀ ok₁)

  I₃ : InvAt (Hots (hot σ₂ ∷ hot σ₁ ∷ env₀)) (p₀₀ ⊕ [ ix 1 ]) (enter (ev m real (hot σ₂ ∷ hot σ₁ ∷ env₀)) (p₀₀ ⊕ [ ix 1 ]))
  I₃ = inv-ev m real (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂ (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂)

  -- Where they subscribe: the source first, then the lanes, the closer,
  -- the outer.
  P≺q₀ : ∀ zs → (P ⊕ zs) ≺ (p₀₀ ⊕ [ ix 1 ])
  P≺q₀ zs = subst (_≺ (p₀₀ ⊕ [ ix 1 ])) (sym (⊕-assoc p₀₀ [ ix 0 ] zs)) (Equivalence.from T-≡ (<ᵖ-part p₀₀ {ix 0} {ix 1} zs [] refl))

  q₀≺s₂ : (p₀₀ ⊕ [ ix 1 ]) ≺ (p₀ ⊕ [ ix 1 ])
  q₀≺s₂ = subst (_≺ (p₀ ⊕ [ ix 1 ])) (sym (⊕-assoc p₀ [ ix 0 ] [ ix 1 ])) (Equivalence.from T-≡ (<ᵖ-part p₀ {ix 0} {ix 1} [ ix 1 ] [] refl))

  s₂≺c₁ : (p₀ ⊕ [ ix 1 ]) ≺ (c ⊕ [ ix 1 ])
  s₂≺c₁ = subst (_≺ (c ⊕ [ ix 1 ])) (sym (⊕-assoc c [ ix 0 ] [ ix 1 ])) (Equivalence.from T-≡ (<ᵖ-part c {ix 0} {ix 1} [ ix 1 ] [] refl))

  σ₁-after : ∀ {y e} → σ₁ y e → (c ⊕ [ ix 1 ]) ≺ y
  σ₁-after (r , _) = world-after (InvAt.world I₁ r) (InvAt.real I₁ r)

  -- The lanes' hot lies wholly past the source's subscription,
  lanes-past : ∀ zs {k e} → σ₃ k e → (P ⊕ zs) ≺ k
  lanes-past zs {k} (r , _) = ≺-trans {P ⊕ zs} {p₀₀ ⊕ [ ix 1 ]} {k} (P≺q₀ zs) (world-after (InvAt.world I₃ r) (InvAt.real I₃ r))

  -- and so does the outer's.
  outer-past : ∀ zs {k e} → σ₁ k e → (P ⊕ zs) ≺ k
  outer-past zs {k} r = ≺-trans {P ⊕ zs} {c ⊕ [ ix 1 ]} {k}
    (subst (_≺ (c ⊕ [ ix 1 ])) (sym (trans (⊕-assoc p₀₀ [ ix 0 ] zs) (trans (⊕-assoc p₀ [ ix 0 ] (ix 0 ∷ zs)) (⊕-assoc c [ ix 0 ] (ix 0 ∷ ix 0 ∷ zs)))))
      (Equivalence.from T-≡ (<ᵖ-part c {ix 0} {ix 1} (ix 0 ∷ ix 0 ∷ zs) [] refl)))
    (σ₁-after r)

  -- and so does the closer's.
  closer-past : ∀ zs {k e} → σ₂ k e → (P ⊕ zs) ≺ k
  closer-past zs {k} (r , _) = ≺-trans {P ⊕ zs} {p₀₀ ⊕ [ ix 1 ]} {k} (P≺q₀ zs)
    (≺-trans {p₀₀ ⊕ [ ix 1 ]} {p₀ ⊕ [ ix 1 ]} {k} q₀≺s₂ (world-after (InvAt.world I₂ r) (InvAt.real I₂ r)))

  -- The outer lies past the closer's subscription.
  outer-past₂ : ∀ zs {k e} → σ₁ k e → ((p₀ ⊕ [ ix 1 ]) ⊕ zs) ≺ k
  outer-past₂ zs {k} r = ≺-trans {(p₀ ⊕ [ ix 1 ]) ⊕ zs} {c ⊕ [ ix 1 ]} {k}
    (subst (_≺ (c ⊕ [ ix 1 ])) (sym (trans (⊕-assoc p₀ [ ix 1 ] zs) (⊕-assoc c [ ix 0 ] (ix 1 ∷ zs))))
      (Equivalence.from T-≡ (<ᵖ-part c {ix 0} {ix 1} (ix 1 ∷ zs) [] refl)))
    (σ₁-after r)

  tag-close : ∀ m′ → ev m′ (Tag tk env′ closeB) env′ ≡ Op.map (Tg closeB) (hot σ₂)
  tag-close nothing  = refl
  tag-close (just _) = refl

  cat-nothing : ∀ m′ → ev m′ (Cat-of tk env′ false) env′ ≡ Op.of (nothing ∷ [])
  cat-nothing nothing  = refl
  cat-nothing (just _) = refl

  -- A row of the source's reading is one the scan's source meets.
  toM : ∀ {q′ e′} → SrcOf (λ b → ev m (fed tk b) env′) P q′ e′ → M q′ e′
  toM {q′} {e′} = subst (λ d → enter d P q′ e′) (sym (src-op tk env′ m))

  src-func : ∀ {y e e′} → SrcOf (λ b → ev m (fed tk b) env′) P y e → SrcOf (λ b → ev m (fed tk b) env′) P y e′ → e ≡ e′
  src-func {y} {e} {e′} a b = InvAt.func (inv-ev m src env′ g₃ P ok₃)
    (subst (λ d → enter d P y e) (sym (src-op tk env′ m)) a) (subst (λ d → enter d P y e′) (sym (src-op tk env′ m)) b)

  module LS = HotSplit laneB σ₃ L₃ P (λ b → ev m (fed tk b) env′) (λ c → ev m (Cat-of tk env′ c) env′) (λ b → ev m (Tag tk env′ b) env′)
    (own-op tk env′ m) (cat-op tk env′ m) (tag-op tk env′ m) (no-track tk env′ m) (no-close tk env′ m) (λ {b} → tag-branch tk env′ m b)
    src-func lanes-past
  module OS = OuterSplit σ₁ L₁ P (λ b → ev m (fed tk b) env′) (λ c′ → ev m (Cat-of tk env′ c′) env′) (λ b → ev m (Tag tk env′ b) env′)
    (own-op tk env′ m) (cat-op tk env′ m) (tag-outer tk env′ m) (no-track tk env′ m) (no-close tk env′ m) (λ {b} → tag-branch tk env′ m b)
    src-func outer-past
  module OE = OwnEnds (λ b → ev m (fed tk b) env′) (λ c′ → ev m (Cat-of tk env′ c′) env′) (λ b → ev m (Tag tk env′ b) env′) P
    (own-op tk env′ m) (cat-op tk env′ m) (cat-nothing m)
  module CS = HotSplit closeB σ₂ L₂ P (λ b → ev m (fed tk b) env′) (λ c′ → ev m (Cat-of tk env′ c′) env′) (λ b → ev m (Tag tk env′ b) env′)
    (own-op tk env′ m) (cat-op tk env′ m) (tag-close m) (no-track tk env′ m) (no-close tk env′ m) (λ {b} → tag-branch tk env′ m b)
    src-func closer-past

  -- The lanes' rows a run of the source met are a run of the lanes.
  opaque
    lane-run : ∀ {rx} → Met M rx → LS.Runs nothing nothing rx
    lane-run {rx} mt = LS.run′ (subst (λ d → Run (enter d P) nothing rx) (src-op tk env′ m) mt)

  -- Each level the source's reader of the lanes passes through shows its hangs.
  S₂ s₃ : Pos
  S₂ = LS.S₂
  s₃ = LS.s₃

  module FM2 (n : ℕ) = SJ.Flat {n = n} (Op.of (true ∷ false ∷ [])) (λ b → ev m (fed tk b) env′) (of-inv _)
    (λ b → inv-ev m (fed tk b) env′ g₃) P ok₃ (sk-of _ P) (λ b s oks → shows-k (shows-ev m (fed tk b) env′ g₃ s oks))
  module FB3 (n : ℕ) = SJ.Flat {n = n} (Op.of (true ∷ false ∷ [])) (λ c → ev m (Cat-of tk env′ c) env′) (of-inv _)
    (λ c → inv-ev m (Cat-of tk env′ c) env′ g₃) S₂ (FM2.val-ok 0 LS.o₁) (sk-of _ S₂)
    (λ c s oks → shows-k (shows-ev m (Cat-of tk env′ c) env′ g₃ s oks))
  module FM4 (n : ℕ) = SJ.Flat {n = n} (Op.of (outerB ∷ laneB ∷ closeB ∷ [])) (λ b → ev m (Tag tk env′ b) env′) (of-inv _)
    (λ b → inv-ev m (Tag tk env′ b) env′ g₃) s₃ (FB3.val-ok 0 LS.o₂) (sk-of _ s₃)
    (λ b s oks → shows-k (shows-ev m (Tag tk env′ b) env′ g₃ s oks))

  I-fed : InvAt (Hots env′) P (enter (Op.flatMap (mergeᶠ nothing) (λ b → ev m (fed tk b) env′) (Op.of (true ∷ false ∷ []))) P)
  I-fed = subst (λ d → InvAt (Hots env′) P (enter d P)) (fed-op tk env′ m) (inv-ev m (Fed tk env′) env′ g₃ P ok₃)

  -- THE SOURCE SHOWS, LEVEL BY LEVEL: the take, the merges of its feeds,
  -- the trackers' bounded feed.
  shM4 : Shows OE.M4.JoinT
  shM4 = k-shows λ n → FM4.sk-merge n

  shB3 : Shows OE.B3.JoinT
  shB3 = k-shows λ n → FB3.Bnd.sk-bounded n 1

  shM2 : Shows OE.M2.JoinT
  shM2 = k-shows λ n → FM2.sk-merge n

  shTW : Shows OE.TW.TakeT
  shTW = k-shows λ n → Take.sk-takeT false going (Op.flatMap (mergeᶠ nothing) (λ b → ev m (fed tk b) env′) (Op.of (true ∷ false ∷ []))) P I-fed (sk-trunc (FM2.sk-merge n))

  sh-σ₃ : Shows σ₃
  sh-σ₃ = proper-shows {t = enter (ev m real (hot σ₂ ∷ hot σ₁ ∷ env₀)) (p₀₀ ⊕ [ ix 1 ])} (shows-ev m real (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂ (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂))

  sh-σ₂ : Shows σ₂
  sh-σ₂ = proper-shows {t = enter (ev m (closer {B = B}) (hot σ₁ ∷ env₀)) (p₀ ⊕ [ ix 1 ])} (shows-ev m (closer {B = B}) (hot σ₁ ∷ env₀) (good-cons L₁ (good-cons L₀ gd)) (p₀ ⊕ [ ix 1 ]) (ok-step p₀ ok₁))

  sh-σ₁ : Shows σ₁
  sh-σ₁ = proper-shows {t = enter (ev m trig env₀) (c ⊕ [ ix 1 ])} (shows-ev m trig env₀ (good-cons L₀ gd) (c ⊕ [ ix 1 ]) (ok-step c ok₀′))

  -- A LANE ROW BEFORE A SOURCE VALUE IS SHOWN, at most a step down.
  lane-shown : ∀ {y e q a} → σ₃ y e → LS.M′ q (out a) → (y ⊕ [ sub LS.J ]) ≼ q
             → ¬ ¬ Σ Pos λ z → Σ (Ev (Maybe (Input B))) λ e″ → LS.M′ z e″ × Step (y ⊕ [ sub LS.J ]) z × z ≼ q
               × (∀ {x} → e ≡ out x → z ≡ y ⊕ [ sub LS.J ] × e″ ≡ out (Ln x))
  lane-shown ry mq = LS.Rows.Shown.shown′ LS.dpast shM4 shB3 shM2 shTW (λ r → proj₂ (InvAt.pinned I-fed r)) mq (LS.dshow sh-σ₃) ry

  -- NO SOURCE VALUE LIES UNDER A LANE'S ROW before where the source's
  -- reader joins it: a lane's value lies one `sub J` below its own row,
  -- and the rest one `sub` below a hot no lane row lies over.
  lane-under : ∀ {y e q a} → σ₃ y e → LS.M′ q (out a) → y ≺ q → (y ⊕ [ sub LS.J ]) ≼ q
  lane-under {y} {e} {q} {a} ry mq yq qJ = lane-go a mq yq qJ
    where
      J = LS.J
      ⊑q : ∀ {q′} → y ≺ q′ → q′ ≺ (y ⊕ [ sub J ]) → y ⊑ q′
      ⊑q {q′} lt lt′ = <ᵖ-between y q′ [ sub J ] (Equivalence.to T-≡ lt) (Equivalence.to T-≡ lt′)
      apart : ∀ {q′ c w} → Hots (hot σ₂ ∷ hot σ₁ ∷ env₀) c → q′ ≡ c ⊕ [ sub w ] → y ≺ q′ → q′ ≺ (y ⊕ [ sub J ]) → ⊥
      apart {c = c} hc refl lt lt′ with ⊑-snoc c (⊑q lt lt′)
      ... | inj₁ yc = proj₂ (ok-step p₀₀ ok₂) hc (InvAt.world I₃ (proj₁ ry)) (⊑-inside yc)
      ... | inj₂ eq = ≺-irrefl {y} (subst (y ≺_) (sym eq) lt)
      -- a lane row's own: its value one `sub J` below the row.
      own : ∀ y′ {q′ x₀} → q′ ≡ y′ ⊕ [ sub J ] → σ₃ y′ (out x₀) → y ≺ q′ → q′ ≺ (y ⊕ [ sub J ]) → ⊥
      own y′ refl ry′ lt lt′ with ⊑-snoc y′ (⊑q lt lt′)
      ... | inj₂ eq = ≺-irrefl {y} (subst (y ≺_) (sym eq) lt)
      ... | inj₁ ([] , refl) = ≺-irrefl {(y ⊕ []) ⊕ [ sub J ]} (subst (λ z → ((y ⊕ []) ⊕ [ sub J ]) ≺ (z ⊕ [ sub J ])) (sym (⊕-identityʳ y)) lt′)
      ... | inj₁ (l ∷ ws , refl) = Lawful.flat L₃ ry ry′
      lane-own : ∀ {q′ x} → LS.M′ q′ (out (just (inj₁ (laneB , x)))) → y ≺ q′ → q′ ≺ (y ⊕ [ sub J ]) → ⊥
      lane-own r lt lt′ = LS.split r |>′ λ (_ , _ , y′ , eq , ry′ , _) → own y′ eq ry′ lt lt′
      lane-go : ∀ {q′} a′ → LS.M′ q′ (out a′) → y ≺ q′ → q′ ≺ (y ⊕ [ sub J ]) → ⊥
      lane-go nothing r _ _ = ev-none m _ env′ P (toM r)
      lane-go (just (inj₂ x)) r lt lt′ =
        [ (λ yS → ⊑-≼ {y} {Sw} yS (subst (_≺ y) (sym (⊕-assoc P [ ix 0 ] [ ix 1 ])) (lanes-past (ix 0 ∷ ix 1 ∷ []) ry)))
        , [ (λ aP → anc-apart (proj₁ ok₂) aP (world-anc (InvAt.world I₃ (proj₁ ry))))
          , (λ (_ , hh , yh) → proj₂ (ok-step p₀₀ ok₂) (inj₂ (inj₂ (inj₂ hh))) (InvAt.world I₃ (proj₁ ry)) (⊑-inside yh)) ]′ ]′
          (watch-lead (toM r) (⊑q lt lt′))
      lane-go (just (inj₁ (outerB , x))) r lt lt′ = let (_ , _ , _ , σc , _ , eq) = outer-sent (toM r) in apart (inj₂ (inj₁ (_ , σc))) eq lt lt′
      lane-go (just (inj₁ (closeB , x))) r lt lt′ = let (_ , _ , σc , eq) = close-sent (toM r) in apart (inj₁ (_ , σc)) eq lt lt′
      lane-go (just (inj₁ (laneB , x))) r lt lt′ = lane-own r lt lt′

  -- THE HOT ROWS UNDER AN OUTER ROW: itself, or the closer's, under one of
  -- its `sub`s naming a position at or past any `Q` at or before the
  -- closer's subscription; the environment's, never.
  module OuterRow {y e} (ry : σ₁ y e) where
    Below : Pos → Pos → Set
    Below Q z = Σ Pos λ e′ → Σ Path λ zs → z ≡ y ⊕ (sub e′ ∷ zs) × Q ≼ e′

    env-apart : ∀ {h} → Hots env₀ h → y ⊑ h → ⊥
    env-apart hc yh = proj₂ (ok-step c ok₀′) hc (InvAt.world I₁ (proj₁ ry)) (⊑-inside yh)

    σ₁-lead : ∀ {h e′} → σ₁ h e′ → y ⊑ h → h ≡ y
    σ₁-lead rh ([] , eq)      = trans eq (⊕-identityʳ y)
    σ₁-lead rh (_ ∷ _ , refl) = ⊥-elim (Lawful.flat L₁ ry rh)

    private
      hy₂ : ∀ {Q h} → Hots (hot σ₁ ∷ env₀) h → y ⊑ h → h ≡ y ⊎ Below Q h
      hy₂ (inj₁ (_ , rh)) yh = inj₁ (σ₁-lead rh yh)
      hy₂ (inj₂ hc)       yh = ⊥-elim (env-apart hc yh)

      dj₂ : ∀ {w} → W (Hots (hot σ₁ ∷ env₀)) (p₀ ⊕ [ ix 1 ]) w → w ≡ y → ⊥
      dj₂ ww refl = proj₂ (ok-step p₀ ok₁) (inj₁ (_ , ry)) ww (⊑-inside ([] , sym (⊕-identityʳ y)))

      sy₂ : y ⊑ (p₀ ⊕ [ ix 1 ]) → ⊥
      sy₂ ys = ⊑-≼ {y} {p₀ ⊕ [ ix 1 ]} ys (≺-trans {p₀ ⊕ [ ix 1 ]} {c ⊕ [ ix 1 ]} {y} s₂≺c₁ (σ₁-after ry))

    in-σ₂ : ∀ Q → Q ≼ (p₀ ⊕ [ ix 1 ]) → ∀ {h e′} → σ₂ h e′ → y ⊑ h → Below Q h
    in-σ₂ Q qs (r , _) = under-hot {H = Hots (hot σ₁ ∷ env₀)} {s = p₀ ⊕ [ ix 1 ]} {q = Q} {y = y} qs (λ {h} → hy₂ {Q} {h}) dj₂ sy₂
                           (InvAt.world I₂ r) (InvAt.real I₂ r)

    hots-under : ∀ Q → Q ≼ (p₀ ⊕ [ ix 1 ]) → ∀ {h} → Hots (hot σ₂ ∷ hot σ₁ ∷ env₀) h → y ⊑ h → h ≡ y ⊎ Below Q h
    hots-under Q qs (inj₁ (_ , r₂))        yh = inj₂ (in-σ₂ Q qs r₂ yh)
    hots-under Q qs (inj₂ (inj₁ (_ , rh))) yh = inj₁ (σ₁-lead rh yh)
    hots-under Q qs (inj₂ (inj₂ hc))       yh = ⊥-elim (env-apart hc yh)

  -- NO SOURCE VALUE LIES UNDER AN OUTER ROW before where the source's
  -- reader joins it: the outer's value lies one `sub J` below its own row;
  -- the closer and the lanes reach inside an outer row only by joining it
  -- past their own subscriptions, so past `J`; a tracker, never.
  outer-under : ∀ {y e q a} → σ₁ y e → OS.M′ q (out a) → y ≺ q → (y ⊕ [ sub OS.J ]) ≼ q
  outer-under {y} {e} {q} {a} ry mq yq qJ = outer-go a mq yq qJ
    where
      J q₀ Y : Pos
      J  = OS.J
      q₀ = p₀₀ ⊕ [ ix 1 ]
      Y  = y ⊕ [ sub J ]

      open OuterRow ry

      U : Pos → Set
      U = Below q₀

      ⊑q : ∀ {q′} → y ≺ q′ → q′ ≺ Y → y ⊑ q′
      ⊑q {q′} lt lt′ = <ᵖ-between y q′ [ sub J ] (Equivalence.to T-≡ lt) (Equivalence.to T-≡ lt′)

      lead : ∀ {c′ w} → y ≺ (c′ ⊕ [ sub w ]) → (c′ ⊕ [ sub w ]) ≺ Y → y ⊑ c′
      lead {c′} {w} lt lt′ with ⊑-snoc c′ (⊑q {c′ ⊕ [ sub w ]} lt lt′)
      ... | inj₁ yc = yc
      ... | inj₂ eq = ⊥-elim (≺-irrefl {y} (subst (y ≺_) (sym eq) lt))

      dj₃ : ∀ {w} → W (Hots (hot σ₂ ∷ hot σ₁ ∷ env₀)) q₀ w → w ≡ y → ⊥
      dj₃ ww refl = proj₂ (ok-step p₀₀ ok₂) (inj₂ (inj₁ (_ , ry))) ww (⊑-inside ([] , sym (⊕-identityʳ y)))

      sy₃ : y ⊑ q₀ → ⊥
      sy₃ ys = ⊑-≼ {y} {q₀} ys (≺-trans {q₀} {p₀ ⊕ [ ix 1 ]} {y} q₀≺s₂ (≺-trans {p₀ ⊕ [ ix 1 ]} {c ⊕ [ ix 1 ]} {y} s₂≺c₁ (σ₁-after ry)))

      q₀≼s₂ : q₀ ≼ (p₀ ⊕ [ ix 1 ])
      q₀≼s₂ = ≺→≼ {q₀} {p₀ ⊕ [ ix 1 ]} q₀≺s₂

      hy₃ : ∀ {h} → Hots (hot σ₂ ∷ hot σ₁ ∷ env₀) h → y ⊑ h → h ≡ y ⊎ U h
      hy₃ = hots-under q₀ q₀≼s₂

      -- and the lanes'.
      in-σ₃ : ∀ {h e′} → σ₃ h e′ → y ⊑ h → U h
      in-σ₃ (r , _) = under-hot {H = Hots (hot σ₂ ∷ hot σ₁ ∷ env₀)} {s = q₀} {q = q₀} {y = y} (≼-refl {q₀}) hy₃ dj₃ sy₃
                        (InvAt.world I₃ r) (InvAt.real I₃ r)

      J≺q₀ : J ≺ q₀
      J≺q₀ = subst (_≺ q₀) (sym (proj₂ OS.J-under)) (P≺q₀ (proj₁ OS.J-under))

      past-Y : ∀ {c′ w} → U c′ → Y ≺ (c′ ⊕ [ sub w ])
      past-Y {w = w} (e′ , zs , refl , qe) =
        subst (Y ≺_) (sym (⊕-assoc y (sub e′ ∷ zs) [ sub w ]))
          (Equivalence.from T-≡ (<ᵖ-part y {sub J} {sub e′} [] (zs ++ [ sub w ]) (Equivalence.to T-≡ (≺-≼-≺ {J} {q₀} {e′} J≺q₀ qe))))

      sent : ∀ {q′ c′ w} → q′ ≡ c′ ⊕ [ sub w ] → (y ⊑ c′ → U c′) → y ≺ q′ → q′ ≺ Y → ⊥
      sent {c′ = c′} {w} refl un lt lt′ = ≺-absurd {c′ ⊕ [ sub w ]} {Y} lt′ (past-Y {c′} {w} (un (lead {c′} {w} lt lt′)))

      apart : ∀ {q′ c′ w} → Hots env₀ c′ → q′ ≡ c′ ⊕ [ sub w ] → y ≺ q′ → q′ ≺ Y → ⊥
      apart {c′ = c′} {w} hc refl lt lt′ = env-apart hc (lead {c′} {w} lt lt′)

      -- an outer row's own: its value one `sub J` below the row.
      own : ∀ y′ {q′ x₀} → q′ ≡ y′ ⊕ [ sub J ] → σ₁ y′ (out x₀) → y ≺ q′ → q′ ≺ Y → ⊥
      own y′ refl ry′ lt lt′ with ⊑-snoc y′ (⊑q lt lt′)
      ... | inj₂ eq = ≺-irrefl {y} (subst (y ≺_) (sym eq) lt)
      ... | inj₁ ([] , refl) = ≺-irrefl {(y ⊕ []) ⊕ [ sub J ]} (subst (λ z → ((y ⊕ []) ⊕ [ sub J ]) ≺ (z ⊕ [ sub J ])) (sym (⊕-identityʳ y)) lt′)
      ... | inj₁ (l ∷ ws , refl) = Lawful.flat L₁ ry ry′

      outer-go : ∀ {q′} a′ → OS.M′ q′ (out a′) → y ≺ q′ → q′ ≺ Y → ⊥
      outer-go nothing r _ _ = ev-none m _ env′ P (toM r)
      outer-go (just (inj₂ x)) r lt lt′ =
        [ (λ yS → ⊑-≼ {y} {Sw} yS (≺-trans {Sw} {q₀} {y} (subst (_≺ q₀) (sym (⊕-assoc P [ ix 0 ] [ ix 1 ])) (P≺q₀ (ix 0 ∷ ix 1 ∷ [])))
                    (≺-trans {q₀} {p₀ ⊕ [ ix 1 ]} {y} q₀≺s₂ (≺-trans {p₀ ⊕ [ ix 1 ]} {c ⊕ [ ix 1 ]} {y} s₂≺c₁ (σ₁-after ry)))))
        , [ (λ aP → anc-apart (proj₁ ok₀′) (anc-trans (up (up self (plain plain-ix refl)) (plain plain-ix refl)) aP) (world-anc (InvAt.world I₁ (proj₁ ry))))
          , (λ (_ , hh , yh) → env-apart (inj₂ hh) yh) ]′ ]′
          (watch-lead (toM r) (⊑q lt lt′))
      outer-go (just (inj₁ (laneB , x))) r lt lt′ = let (_ , _ , σc , eq) = lane-sent (toM r) in sent eq (in-σ₃ σc) lt lt′
      outer-go (just (inj₁ (closeB , x))) r lt lt′ = let (_ , _ , σc , eq) = close-sent (toM r) in sent eq (in-σ₂ q₀ q₀≼s₂ σc) lt lt′
      outer-go (just (inj₁ (outerB , x))) r lt lt′ = OS.split r |>′ λ (_ , _ , y′ , eq , ry′ , _) → own y′ eq ry′ lt lt′

  -- AN OUTER ROW BEFORE A SOURCE VALUE IS SHOWN, at most a step down.
  outer-shown : ∀ {y e q a} → σ₁ y e → OS.M′ q (out a) → (y ⊕ [ sub OS.J ]) ≼ q
              → ¬ ¬ Σ Pos λ z → Σ (Ev (Maybe (Input B))) λ e″ → OS.M′ z e″ × Step (y ⊕ [ sub OS.J ]) z × z ≼ q
                × (∀ {x} → e ≡ out x → z ≡ y ⊕ [ sub OS.J ] × e″ ≡ out (OS.g x))
  outer-shown ry mq = OS.Rows.Shown.shown′ OS.dpast shM4 shB3 shM2 shTW (λ r → proj₂ (InvAt.pinned I-fed r)) mq (OS.dshow sh-σ₁) ry

  module LN = LS.Next lane-shown lane-under
  module ON = OS.Next outer-shown outer-under

  opaque
    lane-next : ∀ rx₁ {q a rx₂} → Met M (rx₁ ++ (q , out a) ∷ rx₂)
              → Σ _ λ rs → BProj laneB (λ x → x) LS.J rx₁ rs × Met σ₃ rs × Σ Pos λ w → (w ≡ q ⊎ q ≡ w ⊕ [ sub LS.J ]) × LN.NextAt (cursor nothing rs) w
    lane-next rx₁ {q} {a} {rx₂} mt = LN.next-at {rx₁} {q} {a} {rx₂} (lane-run (run-prefix rx₁ mt))
      (run-tail rx₁ (subst (λ d → Run (enter d P) nothing (rx₁ ++ (q , out a) ∷ rx₂)) (src-op tk env′ m) mt)) (bview laneB (out a))

  -- The outer's next row past what the source met.
  opaque
    outer-next : ∀ rx₁ {q a rx₂} → Met M (rx₁ ++ (q , out a) ∷ rx₂)
               → Σ _ λ rs → BProj outerB (opening {A} {B}) OS.J rx₁ rs × Met σ₁ rs
                 × Σ Pos λ w → (w ≡ q ⊎ q ≡ w ⊕ [ sub OS.J ]) × ON.NextAt (cursor nothing rs) w
    outer-next rx₁ {q} {a} {rx₂} mt = ON.next-at {rx₁} {q} {a} {rx₂} (OS.run′ (subst (λ d → Run (enter d P) nothing rx₁) (src-op tk env′ m) (run-prefix rx₁ mt)))
      (run-tail rx₁ (subst (λ d → Run (enter d P) nothing (rx₁ ++ (q , out a) ∷ rx₂)) (src-op tk env′ m) mt)) (bview outerB (out a))

  -- The outer's counter is none, or of the name the outer last began,
  -- with a route of it open.
  outer-count : ∀ {rx rs} → Met M rx → BProj outerB (opening {A} {B}) OS.J rx rs
              → Flat.outer (proj₁ (past op init rx)) ≡ 0
              ⊎ Flat.at (proj₁ (past op init rx)) ≡ proj₁ (cnt rs) × Σ ℕ λ k → proj₂ (cnt rs) ≡ suc k
  outer-count {rx} {rs} mt pr =
    within-of (past-within {A} {B} co (opening {A} {B}) count-open OS.J op init r₀ rx rs
      (λ r₁ r₂ eq → end-last (inv-ev m src env′ g₃ P ok₃) r₁ (subst (Met M) eq mt)) pr (within₀ {B} outerB r₀))

  -- The outer's proper rows are idle where the outer is.
  outer-idle : Idle σ₁
  outer-idle = proper-idle {S = enter (ev m trig env₀) (c ⊕ [ ix 1 ])} (λ sc sy cy → pinby-silent (InvAt.quiet I₁ sc sy cy)) (InvAt.func I₁) (Held.idle H₁)

  -- THE CLOSER TELLS THE OUTER'S END IN ITS INSTANT (`simultaneous.CloseDone`):
  -- its `outerDone` lies there, before each of its ends; the source shows
  -- it wherever it shows a later row.
  module CD = CloseDone m {B = B} σ₁ env₀ L₁ (p₀ ⊕ [ ix 1 ]) outer-past₂

  Io₂ : InvAt (Hots (hot σ₁ ∷ env₀)) (p₀ ⊕ [ ix 1 ]) (enter (Op.of (true ∷ false ∷ [])) (p₀ ⊕ [ ix 1 ]))
  Io₂ = of-inv (true ∷ false ∷ []) (p₀ ⊕ [ ix 1 ]) (ok-step p₀ ok₁)

  I-D₀ : InvAt (Hots (hot σ₁ ∷ env₀)) CD.s₁ (enter CD.D₀ CD.s₁)
  I-D₀ = subst (λ d → InvAt (Hots (hot σ₁ ∷ env₀)) CD.s₁ (enter d CD.s₁)) CD.first-op
    (inv-ev m (Clo true) (hot σ₁ ∷ env₀) (good-cons L₁ (good-cons L₀ gd)) CD.s₁
      (ok-step CD.q₀ (ok-in (ok-step p₀ ok₁) (InvAt.world Io₂ CD.o₀) (InvAt.real Io₂ CD.o₀))))

  few-σ₁ : ∀ {y e} → σ₁ y e → Visible e → Few σ₁ y
  few-σ₁ {e = out _} (r , _) _ with entered-few (ev m trig env₀) (c ⊕ [ ix 1 ]) {e = out _} (λ {_} {_} → tt) r
  ... | ks , h = ks , λ x lt → h (proj₁ x) lt
  few-σ₁ {e = end} (r , _) _ with entered-few (ev m trig env₀) (c ⊕ [ ix 1 ]) {e = end} (λ {_} {_} → tt) r
  ... | ks , h = ks , λ x lt → h (proj₁ x) lt

  -- Where a branch's reader ends: past its source's end.
  data BEnd : Pos → Set where
    b-lane  : ∀ {c w} → σ₃ c end → BEnd (c ⊕ [ sub w ])
    b-close : ∀ {c w} → σ₂ c end → BEnd (c ⊕ [ sub w ])

  data MRow : Pos → Ev (Maybe (Input B)) → Set where
    tracker : ∀ {q x} → MRow q (out (just (inj₂ x)))
    outer   : ∀ {q w x y} → σ₁ q (out x) → opening x ≡ y → MRow (q ⊕ [ sub w ]) (out (just (inj₁ (outerB , y))))
    lane    : ∀ {q w x} → σ₃ q (out x) → MRow (q ⊕ [ sub w ]) (out (just (inj₁ (laneB , x))))
    close   : ∀ {q w x} → σ₂ q (out x) → MRow (q ⊕ [ sub w ]) (out (just (inj₁ (closeB , x))))
    under   : ∀ {zs} → MRow (P ⊕ zs) end
    done    : ∀ {c zs} → BEnd c → MRow (c ⊕ zs) end

  -- The source ends under its own subscription, or past a branch's end.
  MEnd : Pos → Set
  MEnd q = (Σ _ λ zs → q ≡ P ⊕ zs) ⊎ (Σ Pos λ c → Σ _ λ zs → BEnd c × q ≡ c ⊕ zs)

  mend-ext : ∀ {q} → MEnd q → ∀ ys → MEnd (q ⊕ ys)
  mend-ext (inj₁ (zs , refl))         ys = inj₁ (zs ++ ys , ⊕-assoc P zs ys)
  mend-ext (inj₂ (c′ , zs , b , refl)) ys = inj₂ (c′ , zs ++ ys , b , ⊕-assoc c′ zs ys)

  -- THE OUTER'S READER NEVER ENDS THE SOURCE: the closer's reader ends
  -- past the closer's `outerDone`, which lies past the outer reader's end.
  outer-first : ∀ {w y} → Under P w → σ₁ y end → AllEnded P (λ b → ⟦ branch {A = A} {B} b ⟧ env′) (y ⊕ [ sub w ]) → ⊥
  outer-first {w} {y} (us , refl) ry a with a closeB
  ... | _ , (vs , refl) , _ , (r-late y₂ es , _) , _ = es (closer-past vs y₂)
  ... | _ , _ , _ , (r-shown _ () _ , _) , _
  ... | w₂ , _ , _ , (r-ended {y₂} y₂e _ , _) , c₀c = c₀c (≺-trans {y ⊕ [ sub (P ⊕ us) ]} {z₀} {y₂ ⊕ [ sub w₂ ]} w≺z (≺-trans {z₀} {y₂} {y₂ ⊕ [ sub w₂ ]} z≺y₂ (≺-ext y₂ [])))
    where
      c₁ z₀ : Pos
      c₁ = y ⊕ [ sub CD.s₁ ]
      z₀ = (c₁ ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

      ps : (P ⊕ us) ≺ CD.s₁
      ps = ≺-trans {P ⊕ us} {p₀₀ ⊕ [ ix 1 ]} {CD.s₁} (P≺q₀ us)
             (≺-trans {p₀₀ ⊕ [ ix 1 ]} {p₀ ⊕ [ ix 1 ]} {CD.s₁} q₀≺s₂ (≺-trans {p₀ ⊕ [ ix 1 ]} {CD.q₀} {CD.s₁} (≺-ext (p₀ ⊕ [ ix 1 ]) []) (≺-ext CD.q₀ [])))

      w≺z : (y ⊕ [ sub (P ⊕ us) ]) ≺ z₀
      w≺z = ≺-trans {y ⊕ [ sub (P ⊕ us) ]} {c₁} {z₀} (≺-part y [] [] (Equivalence.to T-≡ ps))
              (≺-trans {c₁} {c₁ ⊕ [ ix 1 ]} {z₀} (≺-ext c₁ []) (≺-ext (c₁ ⊕ [ ix 1 ]) []))

      z≺y₂ : z₀ ≺ y₂
      z≺y₂ = proj₂ (proj₂ (proj₂ (CD.FirstEnd.item-row ry (few-σ₁ ry tt) (InvAt.flat I-D₀)))) (proj₁ y₂e)

  mend : ∀ {q} → Where P (λ b → ⟦ branch {A = A} {B} b ⟧ env′) q → MEnd q
  mend (w-under zs) = inj₁ (zs , refl)
  mend (w-past {b = outerB} zs u (map-end (r-ended y _ , _) , _) a) = ⊥-elim (outer-first u y a)
  mend (w-past {b = outerB} zs _ (map-end (r-shown _ () _ , _) , _) _)
  mend (w-past {b = outerB} zs u (map-end (r-late _ _ , _) , _) _)  = mend-ext (mend-ext (inj₁ u) [ last ]) zs
  mend (w-past {b = laneB} zs _ (r-ended y _ , _) _)                = inj₂ (_ , zs , b-lane y , refl)
  mend (w-past {b = laneB} zs _ (r-shown _ () _ , _) _)
  mend (w-past {b = laneB} zs u (r-late _ _ , _) _)                 = mend-ext (mend-ext (inj₁ u) [ last ]) zs
  mend (w-past {b = closeB} zs _ (r-ended y _ , _) _)               = inj₂ (_ , zs , b-close y , refl)
  mend (w-past {b = closeB} zs _ (r-shown _ () _ , _) _)
  mend (w-past {b = closeB} zs u (r-late _ _ , _) _)                = mend-ext (mend-ext (inj₁ u) [ last ]) zs

  m-ends : ∀ {q} → M q end → MEnd q
  m-ends x = mend (src-where tk env′ m P x)

  -- Every row the scan's source meets is one of these.
  opaque
    m-rows : ∀ {q e} → M q e → Visible e → MRow q e
    m-rows {e = out (just (inj₂ _))} _ _ = tracker
    m-rows {e = out (just (inj₁ (outerB , _)))} x _ with outer-sent x
    ... | _ , _ , _ , y , o , refl = outer y o
    m-rows {e = out (just (inj₁ (laneB , _)))} x _ with lane-sent x
    ... | _ , _ , y , refl = lane y
    m-rows {e = out (just (inj₁ (closeB , _)))} x _ with close-sent x
    ... | _ , _ , y , refl = close y
    m-rows {e = out nothing} x _ = ⊥-elim (ev-none m _ env′ P x)
    m-rows {e = end} x _ with m-ends x
    ... | inj₁ (_ , refl)     = under
    ... | inj₂ (_ , _ , b , refl) = done b

  mq′ : ∀ {q e} → M q e → CS.M′ q e
  mq′ {q} {e} = subst (λ d → enter d P q e) (src-op tk env′ m)

  -- An end of every branch's reader: the outer's, its source's.
  ended-σ₁ : ∀ {c} → AllEnded P (λ b → ⟦ branch {A = A} {B} b ⟧ env′) c → Σ Pos λ y → σ₁ y end
  ended-σ₁ a with a outerB
  ... | _ , _ , _ , (map-end (r-ended y _ , _) , _) , _ = _ , y
  ... | _ , _ , _ , (map-end (r-late y _ , _) , _) , _  = _ , y
  ... | _ , _ , _ , (map-end (r-shown _ () _ , _) , _) , _

  -- THE CLOSER'S `outerDone` IS MET BEFORE THE SOURCE'S END, unless the
  -- source ends under its subscription: the `nothing` that stops it lies
  -- past every branch reader's end, the closer's past its mark.
  done-before-end : ∀ {Q} → M Q end
                  → (Σ Path λ zs → Q ≡ P ⊕ zs)
                    ⊎ ¬ ¬ Σ Pos λ z → Σ Pos λ n → M z (out (just (inj₁ (closeB , instEmit (mark outerDone) n)))) × z ≺ Q
  done-before-end x with src-stop tk env′ m P x
  ... | _ , refl , _ , w-under zs = inj₁ (zs ++ [ last ] , ⊕-assoc P zs [ last ])
  ... | _ , refl , nf , w-past {c = c} zs _ _ a with ended-σ₁ {c} a | a closeB
  ...   | _ | _ , (vs , refl) , _ , (r-late y₂ es , _) , _ = ⊥-elim (es (closer-past vs y₂))
  ...   | _ | _ , _ , _ , (r-shown _ () _ , _) , _
  ...   | y , ry | w₂ , _ , _ , (r-ended {y₂} y₂e _ , _) , c₀c = inj₂ (go (CD.FirstEnd.item-row ry (few-σ₁ ry tt) (InvAt.flat I-D₀)))
    where
      q : Pos
      q = c ⊕ zs

      few : Few CS.M′ q
      few = let (ks , h) = proj₂ (mq′ x) in ks , λ {k} r lt → h (proj₁ r) (≺-trans {k} {q} {q ⊕ [ last ]} lt (≺-ext q [])) tt

      go : Σ Pos (λ z₁ → instantOf z₁ ≡ instantOf y × enter (ev m (closer {B = B}) (hot σ₁ ∷ env₀)) (p₀ ⊕ [ ix 1 ]) z₁ (out (marked {B} outerDone))
             × (∀ {c} → enter (ev m (closer {B = B}) (hot σ₁ ∷ env₀)) (p₀ ⊕ [ ix 1 ]) c end → z₁ ≺ c))
         → ¬ ¬ Σ Pos λ z → Σ Pos λ n → M z (out (just (inj₁ (closeB , instEmit (mark outerDone) n)))) × z ≺ (q ⊕ [ last ])
      go (z₁ , _ , r₁ , aft) ¬g =
        CS.Rows.Shown₀.shown-before CS.dpast shM4 shB3 shM2 shTW
          (λ r → proj₂ (InvAt.pinned I-fed r)) nf few (CS.dshow sh-σ₂) (r₁ , λ sc → ≺→≼ {z₁} {_} (aft sc)) zq
          λ (z , e″ , m′ , _ , z≼q , pr) → fin m′ z≼q (pr refl)
        where
          z≺y₂ : z₁ ≺ y₂
          z≺y₂ = aft (proj₁ y₂e)

          apart : ∀ l ls → y₂ ≡ z₁ ⊕ (l ∷ ls) → ⊥
          apart l ls eq = InvAt.flat I₂ r₁ (subst (λ k → enter (ev m (closer {B = B}) (hot σ₁ ∷ env₀)) (p₀ ⊕ [ ix 1 ]) k end) eq (proj₁ y₂e))

          zq : (z₁ ⊕ [ sub CS.J ]) ≺ q
          zq = ≺-≼-≺ {z₁ ⊕ [ sub CS.J ]} {c} {q}
                 (≺-≼-≺ {z₁ ⊕ [ sub CS.J ]} {y₂ ⊕ [ sub w₂ ]} {c}
                   (Equivalence.from T-≡ (<ᵖ-down z₁ y₂ (sub CS.J) (sub w₂) (Equivalence.to T-≡ z≺y₂) apart)) c₀c)
                 (⊑-≼ {c} {c ⊕ zs} (zs , refl))

          fin : ∀ {z e″} → CS.M′ z e″ → z ≼ q → z ≡ z₁ ⊕ [ sub CS.J ] × e″ ≡ out (CS.g (marked {B} outerDone)) → ⊥
          fin m′ z≼q (refl , refl) = ¬g (_ , _ , toM m′ , ≼-≺-≺ {z₁ ⊕ [ sub CS.J ]} {q} {q ⊕ [ last ]} z≼q (≺-ext q []))

  close-done : ∀ {y v} → σ₁ y end → ¬ OE.TW.Failed v → Few CS.M′ v
             → ¬ ¬ Σ Pos λ z → instantOf z ≡ instantOf y
               × (v ≼ z ⊎ Σ Pos λ n → M z (out (just (inj₁ (closeB , instEmit (mark outerDone) n)))) × z ≺ v)
  close-done {y} {v} ry nf fv ¬g = go (CD.FirstEnd.item-row ry (few-σ₁ ry tt) (InvAt.flat I-D₀))
    where
      go : Σ Pos (λ z₁ → instantOf z₁ ≡ instantOf y × enter (ev m (closer {B = B}) (hot σ₁ ∷ env₀)) (p₀ ⊕ [ ix 1 ]) z₁ (out (marked {B} outerDone))
             × (∀ {c} → enter (ev m (closer {B = B}) (hot σ₁ ∷ env₀)) (p₀ ⊕ [ ix 1 ]) c end → z₁ ≺ c)) → ⊥
      go (z₁ , zy , r₁ , aft) = [ shown , later ]′ (≼-or-≻ Z v)
        where
          Z : Pos
          Z = z₁ ⊕ [ sub CS.J ]

          zy′ : instantOf Z ≡ instantOf y
          zy′ = trans (inst-⊕ z₁ [ sub CS.J ]) zy

          later : v ≺ Z → ⊥
          later vz = ¬g (Z , zy′ , inj₁ (≺→≼ {v} {Z} vz))

          case : ∀ {z e″} → Z ≺ v → z ≡ Z × e″ ≡ out (CS.g (marked {B} outerDone)) → CS.M′ z e″ → ⊥
          case lt (refl , refl) m′ = ¬g (Z , zy′ , inj₂ (_ , toM m′ , lt))

          shown : Z ≼ v → ⊥
          shown zv with ≼-split {Z} {v} zv
          ... | inj₂ eq = ¬g (Z , zy′ , inj₁ (subst (v ≼_) (sym eq) (≼-refl {v})))
          ... | inj₁ lt = CS.Rows.Shown₀.shown-before CS.dpast shM4 shB3 shM2 shTW
            (λ r → proj₂ (InvAt.pinned I-fed r)) nf fv (CS.dshow sh-σ₂) (r₁ , λ sc → ≺→≼ {z₁} {_} (aft sc)) lt
            λ (_ , _ , m′ , _ , _ , pr) → case lt (pr refl) m′

  -- EVERY OUTER ROW THE SOURCE MEETS LIES BEFORE THE CLOSER'S `outerDone`.
  outer-before-done : ∀ {k v z n} → M k (out (just (inj₁ (outerB , v)))) → M z (out (just (inj₁ (closeB , instEmit (mark outerDone) n))))
                    → k ≺ z
  outer-before-done mk mz with outer-sent mk | close-sent mz
  ... | y₁ , w , _ , σy , _ , refl | y₂ , w′ , σy′ , refl = CD.before-done σy (proj₁ σy′) (_ , refl) w w′

  -- A row the run met lies before its last.
  met-before : ∀ r₁ {z e r₂} → Met M (r₁ ++ (z , e) ∷ r₂) → ∀ {k e′} → (k , e′) ∈ r₁ → k ≺ z
  met-before r₁ {z} {e} {r₂} mt i with ∈-∃++ i
  ... | a₁ , b₁ , refl with run-tail a₁ (subst (Met M) (++-assoc a₁ _ ((z , e) ∷ r₂)) mt)
  ...   | _ ∷ᴿ rn = run-after rn (∈-++⁺ʳ b₁ (here refl))

  -- A row met past another lies past it.
  met-after : ∀ xs {a ys b} → Met M (xs ++ a ∷ ys) → b ∈ ys → proj₁ a ≺ proj₁ b
  met-after xs {a} {ys} {b} mt bi =
    let (u , v , eq) = ∈-∃++ bi in
    met-before (xs ++ a ∷ u) (subst (Met M) (trans (cong (λ w → xs ++ a ∷ w) eq) (sym (++-assoc xs (a ∷ u) (b ∷ v)))) mt)
      (∈-++⁺ʳ xs (here refl))

  -- Rows past a row leave a run nonempty.
  past-nonnil : ∀ {X : Set} v {x : X} {r} → v ++ x ∷ r ≡ [] → ⊥
  past-nonnil []      ()
  past-nonnil (_ ∷ _) ()

  -- No end before a row of the source.
  end-free : ∀ rx₁ {q e rx₂} → Met M (rx₁ ++ (q , e) ∷ rx₂) → ∀ {c} → (c , end) ∈ rx₁ → ⊥
  end-free rx₁ {q} {e} {rx₂} mx {c} i = end-split (∈-∃++ i)
    where
      end-split : (Σ _ λ u → Σ _ λ v → rx₁ ≡ u ++ [ (c , end) ] ++ v) → ⊥
      end-split (u , v , eq) = past-nonnil v (end-last I-M u (subst (Met M) (trans (cong (_++ (q , e) ∷ rx₂) eq) (++-assoc u ((c , end) ∷ v) _)) mx))

  named : ∀ {q b n} → M q (out (just (inj₁ (b , instEmit (mark begin) n)))) → n ≡ nameOf q
  named x with m-rows x tt
  ... | outer {q = c} {w = w} y eq with refl ← open-mark eq (λ ()) =
    trans (Held.named H₁ (proj₁ y)) (cong nm (sym (rootOf-ext c [ sub w ])))
  ... | lane {q = c} {w = w} y  = trans (lane-named y) (cong nm (sym (rootOf-ext c [ sub w ])))
  ... | close y = ⊥-elim (closing-mark (close-marks y) (λ ()) (λ ()))

  late : ∀ {q b n} → M q (out (just (inj₁ (b , instEmit (mark over) n)))) → Valued (rootOf q) × opos (rootOf q) ⊑ q
  late x with m-rows x tt
  ... | outer {w = w} y eq with refl ← open-mark eq (λ ()) = late-ext [ sub w ] (Held.late H₁ (proj₁ y))
  ... | lane {w = w} y = late-ext [ sub w ] (lane-late y)
  ... | close y = ⊥-elim (closing-mark (close-marks y) (λ ()) (λ ()))

  mdone : ∀ {q b n} → M q (out (just (inj₁ (b , instEmit (mark completed) n)))) → Early q
  mdone x with m-rows x tt
  ... | outer {w = w} y eq with refl ← open-mark eq (λ ()) = early-inst [ sub w ] (Held.done H₁ (proj₁ y))
  ... | lane {w = w} y = early-inst [ sub w ] (lane-done y)
  ... | close y = ⊥-elim (closing-mark (close-marks y) (λ ()) (λ ()))

  -- A `laneDone` the run meets is a lane's: the outer routes none, and the
  -- closer sends only its own marks.
  done-laneB : ∀ {q b kd n} → M q (out (just (inj₁ (b , instEmit (mark (laneDone kd)) n)))) → b ≡ laneB
  done-laneB x with m-rows x tt
  ... | outer y eq with () ← Held.routing H₁ (subst (λ z → enter (ev m trig env₀) (c ⊕ [ ix 1 ]) _ (out z)) (open-mark eq (λ ())) (proj₁ y))
  ... | lane _ = refl
  ... | close y = ⊥-elim (closing-mark (close-marks y) (λ ()) (λ ()))

  -- An `outerDone` the run meets is the closer's: the outer routes none,
  -- and a lane sends none.
  done-closeB : ∀ {q b n} → M q (out (just (inj₁ (b , instEmit (mark outerDone) n)))) → b ≡ closeB
  done-closeB x with m-rows x tt
  ... | outer y eq with () ← Held.routing H₁ (subst (λ z → enter (ev m trig env₀) (c ⊕ [ ix 1 ]) _ (out z)) (open-mark eq (λ ())) (proj₁ y))
  ... | lane y = ⊥-elim (Fit.fine lane-fit y)
  ... | close _ = refl

  -- THE ROWS MET BEFORE `z`, READ BY `z`'S INSTANT: a begin is of it just
  -- when it names it, past a row of it every row is, and every row is
  -- where the instant is the frame's.  Any position past every row met
  -- reads them so, not only the row met next.
  module InstAt (rx₁ : List (Pos × Ev (Maybe (Input B)))) {W} (mw : Met M (rx₁ ++ W)) (z : Pos)
                (bz : ∀ {k e′} → (k , e′) ∈ rx₁ → k ≺ z) where
    In : Pos → Set
    In k = instantOf k ≡ instantOf z

    row∈ : ∀ {k e′} → (k , e′) ∈ rx₁ → M k e′
    row∈ i = proj₁ (run-row∈ (run-prefix rx₁ mw) i)

    in-name : ∀ {k} → In k → nameOf k ≡ nameOf z
    in-name ik = cong (λ I → nm (I ∙ [])) ik

    name-in : ∀ {k} → nameOf k ≡ nameOf z → In k
    name-in {k} e′ = trans (sym (nm-inst (instantOf k))) (trans (cong instant e′) (nm-inst (instantOf z)))

    begin-name : ∀ {k b n} → (k , out (just (inj₁ (b , instEmit (mark begin) n)))) ∈ rx₁ → In k → n ≡ nameOf z
    begin-name {k} i ik = trans (named (row∈ i)) (in-name {k} ik)

    name-begin : ∀ {k b} → (k , out (just (inj₁ (b , instEmit (mark begin) (nameOf z))))) ∈ rx₁ → In k
    name-begin {k} i = name-in {k} (sym (named (row∈ i)))

    in-after : ∀ xs {k e′} ys → rx₁ ≡ xs ++ (k , e′) ∷ ys → ∀ {k′ e″} → (k′ , e″) ∈ xs → In k′ → In k
    in-after xs {k} {e′} ys eq {k′} i ik =
      let mt′ = subst (Met M) (trans (cong (_++ W) eq) (++-assoc xs ((k , e′) ∷ ys) W)) mw
          k′k = met-before xs mt′ i
          kz  = bz (subst ((k , e′) ∈_) (sym eq) (∈-++⁺ʳ xs (here refl)))
      in trans (btw k′ k z k′k kz ik) ik

    in-root : root ≡ nameOf z → ∀ {k e′} → (k , e′) ∈ rx₁ → In k
    in-root e′ {k} i with instantOf k ≟ⁱ instantOf z
    ... | Nl.yes ik = ik
    ... | Nl.no ne  = ⊥-elim (frame-least (subst (instantOf k ≺ⁱ_) (sym (trans (cong instant e′) (nm-inst (instantOf z))))
                        (≺-instant k z (bz i) ne)))

  module Inst (rx₁ : List (Pos × Ev (Maybe (Input B)))) {z e rx₂} (mt : Met M (rx₁ ++ (z , e) ∷ rx₂)) =
    InstAt rx₁ mt z (met-before rx₁ mt)

  -- The outer's proper rows are its program's.
  σ₁-run : ∀ {rs} → Met σ₁ rs → Met (enter (ev m trig env₀) (c ⊕ [ ix 1 ])) rs
  σ₁-run = run-up {S = enter (ev m trig env₀) (c ⊕ [ ix 1 ])} (λ sc sy cy → pinby-silent (InvAt.quiet I₁ sc sy cy)) (InvAt.func I₁)

  -- A burst the outer is exempt for is one the source is exempt for, at
  -- any row under the outer's.
  ex-below : ∀ {y} zs → Ex ((c ⊕ [ ix 1 ]) ∷ p ∷ cs) y → Ex cs′ (y ⊕ zs)
  ex-below {y} zs (here sy) = there (there (there (here (sync-up {c} {y ⊕ zs} [ ix 1 ] (sync-ext {c ⊕ [ ix 1 ]} {y} zs sy)))))
  ex-below     zs (there e) = there (there (there (there (ex-ext zs e))))

  -- THE SCAN'S OUTER COUNTER HOLDS THE OUTER'S ROUTES OF AN INSTANT,
  -- read at any position `Z` past the rows met: every row met keeps to
  -- `Z`'s instant as `simultaneous.ScanAbove` needs, so the counter holds
  -- at least as many as the outer's rows `rs` count, unless the scan is
  -- spent.  `Ov` is what an over of that instant met leaves behind.
  outer-held-at : ∀ rx₁ {W} (Ov : Set) → Met M (rx₁ ++ W) → ∀ Z → (∀ {k e′} → (k , e′) ∈ rx₁ → k ≺ Z)
                → (∀ {k b n} → (k , out (just (inj₁ (b , instEmit (mark over) n)))) ∈ rx₁ → instantOf k ≡ instantOf Z → Ov)
                → (Flat.spent (proj₁ (past op init rx₁)) ≡ false ⊎ Ov → Flat.spent (proj₁ (past op init rx₁)) ≡ false)
                → (∀ {k n} → M k (out (just (inj₁ (closeB , instEmit (mark outerDone) n)))) → k ≺ Z → instantOf k ≡ instantOf Z → ⊥)
                → ∀ rs → BProj outerB (opening {A} {B}) OS.J rx₁ rs → ∀ {k} → cnt rs ≡ (nameOf Z , suc k)
                → Flat.at (proj₁ (past op init rx₁)) ≡ nameOf Z × Σ ℕ λ k → Flat.outer (proj₁ (past op init rx₁)) ≡ suc k
  outer-held-at rx₁ {W} Ov mw Z before ovf res nod rs pr cov =
    proj₁ (Above.below fin (cong proj₁ cov)) , pos (subst (ℕ._≤ Flat.outer S) (cong proj₂ cov) held′)
    where
      N = nameOf Z
      S = proj₁ (past op init rx₁)

      open InstAt rx₁ mw Z before using (In; row∈; name-in; begin-name; in-root)

      pos : ∀ {a b} → suc a ℕ.≤ b → Σ ℕ λ k → b ≡ suc k
      pos {b = suc k} _ = k , refl

      mx : Met M rx₁
      mx = run-prefix rx₁ mw

      -- Only the closer sends an `outerDone`.
      nod′ : ∀ {k b n} → M k (out (just (inj₁ (b , instEmit (mark outerDone) n)))) → k ≺ Z → instantOf k ≡ instantOf Z → ⊥
      nod′ r kz ik with done-closeB r
      ... | refl = nod r kz ik

      good : ∀ {k e} → (k , e) ∈ rx₁ → Good N In Ov k e
      good {k} i = record
        { beg = λ { refl → (λ e → name-in {k} (trans (sym (named (row∈ i))) e)) , begin-name i }
        ; ov  = λ { ik refl → ovf i ik }
        ; nod = λ { ik refl → nod′ (row∈ i) (before i) ik } }

      conv : Conv In rx₁
      conv r₁ {k} {e} r₂ refl ik {k′} {e′} i′ =
        let mt′ = subst (Met M) (++-assoc r₁ ((k , e) ∷ r₂) W) mw
            kk′ = run-after (run-tail-at r₁ mt′) (∈-++⁺ˡ i′)
        in trans (btw k k′ Z kk′ (before (∈-++⁺ʳ r₁ (there i′))) ik) ik
        where
          run-tail-at : ∀ r₁ {ys} → Met M (r₁ ++ (k , e) ∷ ys) → Run M (just k) ys
          run-tail-at r₁ {ys} mt″ with run-tail r₁ mt″
          ... | _ ∷ᴿ rn = rn

      start : Above N In Ov (proj₁ (init {B})) r₀ rx₁
      start = record { live = λ _ → inj₁ refl ; below = λ e → e , inj₂ z≤n ; ahead = in-root }

      fin : Above N In Ov S (cnt rs) []
      fin = past-above OS.J op init r₀ rx₁ rs (λ r₁ r₂ eq → end-last I-M r₁ (subst (Met M) eq mx)) pr good conv start

      f≢t : false ≡ true → ⊥
      f≢t ()

      held′ : proj₂ (cnt rs) ℕ.≤ Flat.outer S
      held′ = let (a , o) = Above.below fin (cong proj₁ cov)
              in [ (λ t → ⊥-elim (f≢t (trans (sym (res (Above.live fin a))) t))) , (λ l → l) ]′ o

  -- THE SCAN'S OUTER COUNTER HOLDS THE OUTER'S ROUTES OF THE NEXT ROW'S
  -- INSTANT, read at that row.
  outer-held : ∀ rx₁ {z e rx₂} (Ov : Set) → Met M (rx₁ ++ (z , e) ∷ rx₂)
             → (∀ {k b n} → (k , out (just (inj₁ (b , instEmit (mark over) n)))) ∈ rx₁ → instantOf k ≡ instantOf z → Ov)
             → (Flat.spent (proj₁ (past op init rx₁)) ≡ false ⊎ Ov → Flat.spent (proj₁ (past op init rx₁)) ≡ false)
             → (∀ {k n} → M k (out (just (inj₁ (closeB , instEmit (mark outerDone) n)))) → k ≺ z → instantOf k ≡ instantOf z → ⊥)
             → (∀ {rs′} → BProj outerB (opening {A} {B}) OS.J (rx₁ ++ (z , e) ∷ []) rs′ → Met σ₁ rs′
                → Σ _ λ rs → BProj outerB (opening {A} {B}) OS.J rx₁ rs × Σ ℕ λ k → cnt rs ≡ (nameOf z , suc k))
             → Flat.at (proj₁ (past op init rx₁)) ≡ nameOf z × Σ ℕ λ k → Flat.outer (proj₁ (past op init rx₁)) ≡ suc k
  outer-held rx₁ {z} {e} {rx₂} Ov mt ovf res nod cv =
    let (_ , pr′ , rσ , _) = OS.run′ (subst (λ d → Run (enter d P) nothing (rx₁ ++ (z , e) ∷ [])) (src-op tk env′ m)
                                       (run-prefix (rx₁ ++ (z , e) ∷ []) (subst (Met M) (sym (++-assoc rx₁ ((z , e) ∷ []) rx₂)) mt)))
        (rs , pr , _ , cov) = cv pr′ rσ
    in outer-held-at rx₁ Ov mt z (met-before rx₁ mt) ovf res nod rs pr cov

  outer-hold : ∀ rx₁ {z e rx₂} (Ov : Set) → Met M (rx₁ ++ (z , e) ∷ rx₂)
             → (∀ {k b n} → (k , out (just (inj₁ (b , instEmit (mark over) n)))) ∈ rx₁ → instantOf k ≡ instantOf z → Ov)
             → (Flat.spent (proj₁ (past op init rx₁)) ≡ false ⊎ Ov → Flat.spent (proj₁ (past op init rx₁)) ≡ false)
             → (∀ {k n} → M k (out (just (inj₁ (closeB , instEmit (mark outerDone) n)))) → k ≺ z → instantOf k ≡ instantOf z → ⊥)
             → (∀ {rs′} → BProj outerB (opening {A} {B}) OS.J (rx₁ ++ (z , e) ∷ []) rs′ → Met σ₁ rs′
                → Σ _ λ rs → BProj outerB (opening {A} {B}) OS.J rx₁ rs × Σ ℕ λ k → cnt rs ≡ (nameOf z , suc k))
             → Σ ℕ λ k → tot (proj₁ (past op init rx₁)) ≡ suc k
  outer-hold rx₁ Ov mt ovf res nod cv =
    let S = proj₁ (past op init rx₁)
        (_ , k , o) = outer-held rx₁ Ov mt ovf res nod cv
    in k ℕ.+ Flat.lanes S ℕ.+ Flat.held S ℕ.+ Flat.parked S , cong (λ x → x ℕ.+ Flat.lanes S ℕ.+ Flat.held S ℕ.+ Flat.parked S) o

  outer-cv : ∀ rx₁ {q′ x′} → (∀ x₀ → opening {A} {B} x₀ ≡ x′ → Carried (out x₀)) → ¬ Ex cs′ q′
           → ∀ {rs′} → BProj outerB (opening {A} {B}) OS.J (rx₁ ++ (q′ , out (just (inj₁ (outerB , x′)))) ∷ []) rs′ → Met σ₁ rs′
           → Σ _ λ rs → BProj outerB (opening {A} {B}) OS.J rx₁ rs × Σ ℕ λ k → cnt rs ≡ (nameOf q′ , suc k)
  outer-cv rx₁ carried nx pr′ rσ with bproj-snoc rx₁ pr′
  ... | rs , y , x₀ , pr , refl , refl , refl =
    let (k , cov) = Held.covered H₁ (σ₁-run rσ) rs [] refl (carried x₀ refl) (λ e → nx (ex-below [ sub OS.J ] e))
    in rs , pr , k , trans cov (cong (_, suc k) (cong nm (sym (rootOf-ext y [ sub OS.J ]))))

  -- A CARRIED OUTER ROW FINDS A ROUTE THE SCAN COUNTS.  The outer holds a
  -- route of the row's instant there, and no `outerDone` lies before it.
  outer-floor : ∀ rx₁ {q x rx₂} (Ov : Set) → Met M (rx₁ ++ (q , out (just (inj₁ (outerB , x)))) ∷ rx₂)
              → (∀ x₀ → opening {A} {B} x₀ ≡ x → Carried (out x₀))
              → (∀ {k} → k ≺ q → instantOf k ≡ instantOf q → Valued (rootOf k) × opos (rootOf k) ⊑ k → Ov)
              → (Flat.spent (proj₁ (past op init rx₁)) ≡ false ⊎ Ov → Flat.spent (proj₁ (past op init rx₁)) ≡ false)
              → ¬ Ex cs′ q → Σ ℕ λ k → tot (proj₁ (past op init rx₁)) ≡ suc k
  outer-floor rx₁ {q} {x} {rx₂} Ov mt carried ovf res nx = outer-hold rx₁ Ov mt
    (λ i ik → ovf (met-before rx₁ mt i) ik (late (proj₁ (run-row∈ (run-prefix rx₁ mt) i)))) res
    (λ r kq _ → ≺-absurd {_} {q} kq (outer-before-done (proj₁ (run-row∈ mt (∈-++⁺ʳ rx₁ (here refl)))) r)) (outer-cv rx₁ carried nx)

  -- THE OUTER'S COMPLETION: no over of its instant comes before it, for
  -- an over follows the instant's completion.
  outer-tot : ∀ rx₁ {q x rx₂} → Met M (rx₁ ++ (q , out (just (inj₁ (outerB , x)))) ∷ rx₂) → Opens x → ¬ Ex cs′ q
            → Σ ℕ λ k → tot (proj₁ (past op init rx₁)) ≡ suc k
  outer-tot rx₁ mt o-value _ with m-rows (proj₁ (run-row∈ mt (∈-++⁺ʳ rx₁ (here refl)))) tt
  ... | outer _ eq = ⊥-elim (open-value eq)
  outer-tot rx₁ {q} mt (o-done {n = n}) nx = outer-floor rx₁ ⊥ mt carried ovf [ (λ f → f) , ⊥-elim ]′ nx
    where
      carried : ∀ x₀ → opening {A} {B} x₀ ≡ instEmit (mark completed) n → Carried (out x₀)
      carried x₀ eq rewrite open-mark eq (λ ()) = c-done

      done-Q : Early q
      done-Q = mdone (proj₁ (run-row∈ mt (∈-++⁺ʳ rx₁ (here refl))))

      ovf : ∀ {k} → k ≺ q → instantOf k ≡ instantOf q → Valued (rootOf k) × opos (rootOf k) ⊑ k → ⊥
      ovf {k} kq ik (v , ok′) =
        let rq = cong (_∙ []) ik
            (qo , _) = done-Q (subst Valued rq v)
        in ≺-absurd {k} {q} kq (≺-≼-≺ {q} {opos (rootOf q)} {k} qo (subst (λ r → opos r ≼ k) rq (⊑-≼ ok′)))

  -- AN OUTER OVER: the scan, not spent, counts the over's route.
  outer-over : ∀ rx₁ {q n rx₂} → Met M (rx₁ ++ (q , out (just (inj₁ (outerB , instEmit (mark over) n)))) ∷ rx₂)
             → Flat.spent (proj₁ (past op init rx₁)) ≡ false → ¬ Ex cs′ q
             → Σ ℕ λ k → tot (proj₁ (past op init rx₁)) ≡ suc k
  outer-over rx₁ mt sp = outer-floor rx₁ ⊤ mt carried (λ _ _ _ → tt) (λ _ → sp)
    where
      carried : ∀ {n} x₀ → opening {A} {B} x₀ ≡ instEmit (mark over) n → Carried (out x₀)
      carried x₀ eq rewrite open-mark eq (λ ()) = c-over

  -- The closer sends no over.
  close-over : ∀ rx₁ {q n rx₂} → Met M (rx₁ ++ (q , out (just (inj₁ (closeB , instEmit (mark over) n)))) ∷ rx₂) → ⊥
  close-over rx₁ mt with m-rows (proj₁ (run-row∈ mt (∈-++⁺ʳ rx₁ (here refl)))) tt
  ... | close y = closing-mark (close-marks y) (λ ()) (λ ())

  -- The closer sends only marks it closes with: no value, no completion.
  close-tot : ∀ rx₁ {q x rx₂} → Met M (rx₁ ++ (q , out (just (inj₁ (closeB , x)))) ∷ rx₂) → Opens x → ¬ Ex cs′ q
            → Σ ℕ λ k → tot (proj₁ (past op init rx₁)) ≡ suc k
  close-tot rx₁ {x = x} mt o _ = ⊥-elim (no-open (m-rows (proj₁ (run-row∈ mt (∈-++⁺ʳ rx₁ (here refl)))) tt) o)
    where
      no-open : ∀ {q′} → MRow q′ (out (just (inj₁ (closeB , x)))) → Opens x → ⊥
      no-open (close y) o-value = closing-value (close-marks y)
      no-open (close y) o-done  = closing-mark (close-marks y) (λ ()) (λ ())

