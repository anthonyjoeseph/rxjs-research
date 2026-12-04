{-# OPTIONS --guardedness #-}

-- A CONNECT'S BINDER HELD: its annotated source made a binder at the
-- connect's subscription, kept apart from every binder in scope, and the
-- body subscribed outside every binder's last gap.
module simultaneous.HeldConnBind where

open import Data.List using (List; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (lookup; _∷_) renaming ([] to []ᵉ)
open import Data.Maybe using (Maybe; nothing; just)
open import simultaneous.InstEmit using (instEmit; mark)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

open import Tree using (Obs; map; connect)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; last; _⊕_; sub)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Den; hot; enter; Proper; DenEnv; ⟦_⟧; approx)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.Routed using (Early; Placed; PlacedD; Adm; Shown; s-value; s-end)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.CombSent using (hots-at)
open import simultaneous.Layers using (pinby-vis)
open import denotation.Laws.Worlds using (InvAt; W; step; here; inW; plain-ix; ⊑-snoc⁺; ⊑-trans; ⊕-injˡ; ⊕-injʳ)
open import denotation.EmissionSet using (Ev; _≺_)
open import Data.Sum using (inj₂; _⊎_)
open import simultaneous.HeldIn using (held-in)
open import denotation.Laws.Worlds using (Hots; GoodEnv)
open import simultaneous.CombSent using (src-op; own-op; cat-op; tag-op; no-track; no-close; tag-branch; Cat-of; Tag; sent-branch; Closing; closing-mark; closing-value; closer-marks; closer-good; src-where; Where) renaming (under to w-under; past to w-past)
open import denotation.EmissionSet using (map-end) renaming (ended to r-ended; late to r-late; shown to r-shown)
open import simultaneous.HeldConnect using (early-inst; module ConnRun; rootOf-ext)
open import denotation.Laws using (good-cons; inv-⟦⟧; inv-approx)
open import denotation.Laws.Worlds using (Ok)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import Data.Empty using (⊥)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Unit using (tt)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; count; elab; srcLane; laneSrc; annotate; marked; trackers; closer; combined; laneˢ; each; coldˢ;
  Input; react; going; fed; opening; anyHolds; branch; restamp; wrapped; mapIE; scanIE; passes)
open import simultaneous.HeldComb using (ev)
open import denotation.Laws.Worlds using (⊑-inside)
import Relation.Nullary as Nl
open import Data.Product using (Σ; proj₂)
open import simultaneous.Layers using (run-tail) renaming (run-row to run-row∈)
open import denotation.Read using (Visible)
open import denotation.EmissionSet using (out; end; module Connecting)
open import denotation.Laws.Worlds using (ok-step; _⊑_)
open import denotation.Laws.Worlds using (Anc; anc-lead; anc-view; parent-fun; step-parent; world-anc; real-snoc)
open import denotation.Laws.Modulus using (ticks)
open import denotation.Laws.Worlds using (w-up; shrink⁼)
open import denotation.Read using (Visible)
open import Data.Sum using (inj₁)
open import Data.Unit using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (sym; subst; trans; cong)
open import denotation.Read using (Run)
import denotation.Read as Run

open import simultaneous.HeldBase using (AShown; a-value; a-end; GapIn; Gap; Ann; Bound; EnvHeld; Fresh; IH; ih; fresh-adm; widen; ev-undone; eh-u;
  conn-ev; placed-conn; apart-at; ann-hot; ann-hot-end; under-root)
open import simultaneous.HeldRead using (s₀; Src; ann-row; ann-end; module AnnConn; ann-just; ann-none)
open import simultaneous.HeldBack using (ann-last; src-ann-end)
open import simultaneous.HeldComb using () renaming (run-row to run-row⁺)
open import simultaneous.HeldBase using (Rows; Outside; module Binds; Binders; Off; Fits; Wrap; ACarried; ac-out; ac-end; BegunD; OpensD; shows-ev; carried-vis)
open import simultaneous.Routed using (ExI; atI; pastI; nameOf; nm)
open import simultaneous.Readings using (rootOf)
open import Data.Sum using ([_,_]′)
open import denotation.Position using (fired; _▸_; instant; cascade; Path; _∙_)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.InvReads using (inv-evʳ; ann-reads; elab-reads)
open import simultaneous.WorldInst using (w-map)
open import denotation.Laws.Worlds using (InvD; Lawful; _∪ʰ_)
open import denotation.Laws.Worlds using (⊑-cmp; ⊑-refl; same-lead)
open import denotation.Laws.Modulus using (≼-split; ≺-ext; ≼-or-≻; ≼-≺-≺; ≺-trans)
open import denotation.Laws.Modulus using (≺-≼-≺; ≺-irrefl)
open import denotation.Laws.Worlds using (⊑-≼; ⊕-identityʳ)
open import denotation.Laws.Truth using (instant-⊕; instant-⊑)
open import denotation.Events using (<ᵖ-apart)
open import Data.Bool.Properties using (T-≡)
open import Function using (Equivalence)
open import simultaneous.HeldBack using (src-ann)
open import simultaneous.HeldRead using (nameOf-rl)
open import simultaneous.HeldBase using (Opens; root-inst; exI-at)
open import simultaneous.Routed using (Carried; c-end; exI-ext)

-- A connect's annotated source, read at its own subscription.
AnnAt : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) → Pos → EmissionSet (AIE A)
AnnAt m ρ s env p = enter (ev m (annotate (elab ρ s)) env) (p ⊕ [ ix 1 ])

-- A BINDER'S OWN ROWS LIE OUTSIDE ITS LAST GAP.  The gap's lane is the
-- one its source's end opens, its nothing the annotation's only one: a
-- value lies under a source row, which neither leads the source's end nor
-- lies under it, and the end lies past the gap's lane.
own-apart : ∀ {X} {d : Den (AIE X)} {cs} (b : Bound d cs) → ∀ {y e} → Ann b y e → AShown e → Nl.¬ Gap b y
own-apart b {y} a sh (c , r , an , h , nl) with ann-row b an
... | pre , we , _ , run , _ , _ , ann-none = src-ann-end b swe λ (_ , am′ , ae′) → go a sh (gl am′) ae′
  where
    open Bound b using (m; src; env; good; at; ok)
    IA = inv-ev m (annotate src) env good (at ⊕ [ ix 1 ]) (ok-step at ok)
    IS = inv-ev m src env good (s₀ b) (ok-step (at ⊕ [ ix 1 ]) (ok-step at ok))
    swe = proj₁ (run-row⁺ pre run)
    G = (we ⊕ [ sub (AnnConn.sb b) ]) ⊕ [ ix 1 ]
    gl : ∀ {r′} → Ann b (G ⊕ [ ix 0 ]) (out (r′ , nothing)) → G ≡ c ⊕ [ ix 1 ]
    gl am′ with ≼-split {G ⊕ [ ix 0 ]} {(c ⊕ [ ix 1 ]) ⊕ [ ix 0 ]} (ann-last b an am′)
    ... | inj₁ lt = ⊥-elim (ann-last b am′ an lt)
    ... | inj₂ eq = ⊕-injˡ G (c ⊕ [ ix 1 ]) eq
    clash : ∀ {k k′ x} → Src b k (out x) → Src b k′ end → k ⊑ k′ ⊎ k′ ⊑ k → ⊥
    clash sk sk′ (inj₁ le) with same-lead IS sk sk′ le
    ... | refl with InvAt.func IS sk sk′
    ...   | ()
    clash sk sk′ (inj₂ le) with same-lead IS sk′ sk le
    ... | refl with InvAt.func IS sk sk′
    ...   | ()
    go : ∀ {e} → Ann b y e → AShown e → G ≡ c ⊕ [ ix 1 ] → Ann b (G ⊕ [ last ]) end → ⊥
    go av a-value eg _ with ann-row b av
    ... | pre′ , w , _ , run′ , _ , rl , ann-just = clash (proj₁ (run-row⁺ pre′ run′)) swe lead
      where
        weG : we ⊑ (c ⊕ [ ix 1 ])
        weG = subst (we ⊑_) eg (⊑-trans (⊑-snoc⁺ we) (⊑-snoc⁺ (we ⊕ [ sub (AnnConn.sb b) ])))
        lead : w ⊑ we ⊎ we ⊑ w
        lead with ⊑-cmp w (c ⊕ [ ix 1 ]) rl h
        ... | inj₂ cw = inj₂ (⊑-trans weG cw)
        ... | inj₁ wc = ⊑-cmp w we wc weG
    go ae a-end eg ae′ with ≼-split {y} {G ⊕ [ last ]} (λ lt → pinby-vis tt (InvAt.quiet IA ae′ ae lt))
    ... | inj₁ lt = pinby-vis tt (InvAt.quiet IA ae ae′ lt)
    ... | inj₂ eq = nl (subst (λ z → ((c ⊕ [ ix 1 ]) ⊕ [ last ]) ⊑ z) (sym eq) (subst (λ z → (z ⊕ [ last ]) ⊑ (G ⊕ [ last ])) eg (⊑-refl _)))

-- AN OLDER BINDER'S ROWS ARE HOT, AND NONE IN THE NEW BINDER'S WORLD:
-- a value or end is a hot row, and a gap's lane lies in the world of `p`.
apart-old : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs → GoodEnv env
          → (eh : EnvHeld ρ env cs) → ∀ p → Ok (Hots env) p
          → ∀ {Y} (j : Y ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → AShown e → Nl.¬ GapIn (AnnAt m ρ s env p) y
apart-old m ρ s env cs g eh p ok j {y} a sh (c , r , a′ , h , _) = proj₂ ok hy lane (⊑-inside h)
  where
    b  = EnvHeld.bound eh j
    IB = inv-ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b) (Bound.good b) (Bound.at b ⊕ [ ix 1 ]) (ok-step (Bound.at b) (Bound.ok b))
    IA = inv-ev m (annotate (elab ρ s)) env g (p ⊕ [ ix 1 ]) (ok-step p ok)
    vis : ∀ {X} {e : Ev (AIE X)} → AShown e → Visible e
    vis a-value = tt
    vis a-end   = tt
    hy : Hots env y
    hy = hots-at env (ρ (∈-map⁺ AIE j)) (Bound.is b) (a , λ ce cq → pinby-vis (vis sh) (InvAt.quiet IB ce a cq))
    lane : W (Hots env) p (c ⊕ [ ix 1 ])
    lane with w-up plain-ix (inW (InvAt.world IA a′))
    ... | inj₂ v = shrink⁼ v
    ... | inj₁ eq with ⊕-injʳ p (c ⊕ [ ix 1 ]) eq
    ...   | ()

-- THE BODY IS SUBSCRIBED OUTSIDE ITS SOURCE'S GAPS: a gap's lane descends
-- from the source's subscription at `p ⊕ [ ix 1 ]`, and nothing that does
-- leads `p ⊕ [ ix 0 ]`, reachable before it.
body-fresh : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) → GoodEnv env
           → ∀ p → Ok (Hots env) p → Nl.¬ GapIn (AnnAt m ρ s env p) (p ⊕ [ ix 0 ])
body-fresh m ρ s env g p ok (c , r , a , h , _) =
  anc-lead (lane (world-anc (InvAt.world IA a))) h (real-snoc p plain-ix (proj₁ ok)) (ticks p 0)
  where
    IA = inv-ev m (annotate (elab ρ s)) env g (p ⊕ [ ix 1 ]) (ok-step p ok)
    lane : Anc (p ⊕ [ ix 1 ]) ((c ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) → Anc (p ⊕ [ ix 1 ]) (c ⊕ [ ix 1 ])
    lane x with anc-view x
    ... | inj₁ eq with ⊕-injʳ p (c ⊕ [ ix 1 ]) eq
    ...   | ()
    lane x | inj₂ (_ , y , pb) with parent-fun pb (step-parent (c ⊕ [ ix 1 ]) plain-ix)
    ...   | refl = y

-- AN ELABORATED SOURCE ECHOES ITS BINDERS: under a row it did not
-- subscribe under, its annotated rows fit what the binders in scope send
-- there.  No value or end comes under a mark, so no former subscribes or
-- completes there, and each passes a mark on as a mark.  Under a begin,
-- a scan's tracker report frees no parked stop: parked routes wait only
-- on a connect holding the scan's instant (`FlatPark`), which is then the
-- next position's (`HeldReal.live-at`), the begin's own.
postulate
  echo-elab : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs → GoodEnv env
            → (eh : EnvHeld ρ env cs) → ∀ p → Ok (Hots env) p → Fresh eh p → Early p
            → ∀ k {h} → Nl.¬ (h ⊑ p) → (∀ {y} → Binders Γ (Off (λ j → Ann (EnvHeld.bound eh j)) k h) y → ⊥)
            → ∀ {y e} → AnnAt m ρ s env p y e → h ⊑ y → Fits k e

-- AN ELABORATED SOURCE SENDS NO TOP-LEVEL MARK: only `wrapped` sends a
-- subscription or completion mark, and each former passes its children's
-- marks on, its binders' too, which are elaborated in turn.
postulate
  plain-elab : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs → GoodEnv env
             → (eh : EnvHeld ρ env cs) → ∀ p → Ok (Hots env) p
             → ∀ {y r mk n} → AnnAt m ρ s env p y (out (r , just (instEmit (mark mk) n))) → Nl.¬ Wrap mk

-- A CONNECT'S BINDER, made at `p`: its source held below the annotation,
-- and the binders in scope widened past it.
module ConnBind (m : Maybe ℕ) {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (hs : IH m ρ s)
                (env : DenEnv Δ) (cs : List Pos) (g : GoodEnv env) (eh : EnvHeld ρ env cs)
                (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p) where

  ad = fresh-adm eh

  σ : EmissionSet (AIE A)
  σ = Proper (AnnAt m ρ s env p)

  nb : Bound (hot σ) (p ∷ cs)
  nb = record
    { m = m ; src = elab ρ s ; env = env ; at = p ; outer = cs
    ; held = IH.holds hs env cs g eh ((p ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) (ok-step _ (ok-step p ok))
               (Adm.step ad (ok-step p ok) (Adm.step ad ok fr plain-ix) plain-ix) (early-inst [ ix 1 ] (early-inst [ ix 1 ] ep))
    ; good = g ; undone = ev-undone m ρ s env (eh-u eh) ; ok = ok ; ep = ep ; under = λ i → i ; is = refl }

  bd : ∀ {X} (i : X ∈ A ∷ Γ) → Bound (lookup (hot σ ∷ env) (ext ρ (∈-map⁺ AIE i))) (p ∷ cs)
  bd (here refl) = nb
  bd (there i)   = widen (EnvHeld.bound eh i)

  pl = IH.placed hs env cs g eh

  -- A NEW BINDER'S ROWS LIE OUTSIDE EVERY OLDER BINDER'S GAP: each lies
  -- under a source row, admissible where the source is placed, and an
  -- older gap's nothing is a hot row no source row leads.
  new-apart : ∀ {Y} (j : Y ∈ Γ) {y e} → AnnAt m ρ s env p y e → AShown e → Nl.¬ Gap (EnvHeld.bound eh j) y
  new-apart j {y} a sh (c , r , an , h , nl) = from (src-of sh a)
    where
      ok₂ = ok-step (p ⊕ [ ix 1 ]) (ok-step p ok)
      IS = inv-ev m (elab ρ s) env g (s₀ nb) ok₂
      at₂ : PlacedD (Hots env) (Fresh eh) (ev m (elab ρ s) env) → Placed (Fresh eh) (Src nb)
      at₂ pd = pd (s₀ nb) ok₂ (Adm.step ad (ok-step p ok) (Adm.step ad ok fr plain-ix) plain-ix) (early-inst [ ix 1 ] (early-inst [ ix 1 ] ep))
      Row : Set
      Row = Σ Pos λ w → Σ _ λ e₀ → Src nb w e₀ × Shown e₀ × w ⊑ y
      src-of : ∀ {e} → AShown e → AnnAt m ρ s env p y e → Row
      src-of a-value a′ with ann-row nb a′
      ... | pre , w , _ , run , _ , rl , ann-just = w , _ , proj₁ (run-row⁺ pre run) , s-value , rl
      src-of a-end a′ with ann-end nb a′
      ... | w , rl , se = w , end , se , s-end , rl
      from : Row → ⊥
      from (w , _ , sw , shw , rl) with ⊑-cmp w (c ⊕ [ ix 1 ]) rl h
      ... | inj₁ wc = proj₂ ok₂ (ann-hot eh j an) (InvAt.world IS sw) (⊑-inside (⊑-trans wc (⊑-snoc⁺ (c ⊕ [ ix 1 ]))))
      ... | inj₂ cw = apart-at (proj₁ (at₂ pl sw shw)) j (c , r , an , cw , λ lw → nl (⊑-trans lw rl))

  ap : ∀ {X Y} (i : X ∈ A ∷ Γ) (j : Y ∈ A ∷ Γ) {y e} → Ann (bd i) y e → AShown e → Nl.¬ Gap (bd j) y
  ap (here refl) (here refl) = own-apart nb
  ap (here refl) (there j)   = new-apart j
  ap (there i)   (here refl) = apart-old m ρ s env cs g eh p ok i
  ap (there i)   (there j)   = EnvHeld.apart eh i j

  open Binds eh using (BH; bh-env; bind-inv)

  -- THE NEW BINDER'S ROWS LIE IN ITS OWN WORLD, joined only to the older
  -- binders' rows: its source reads no hot but theirs.
  nb-world : ∀ {y e} → Ann nb y e → W BH (p ⊕ [ ix 1 ]) y
  nb-world = InvAt.world (inv-evʳ m (annotate (elab ρ s)) env U (λ n → ann-reads {n} {s = elab ρ s} (elab-reads n ρ s U (λ {X} j → bind-inv j)))
                            (λ i u → u) (p ⊕ [ ix 1 ]) okB)
    where
      U : ∀ {X} → X ∈ Δ → Set
      U i = InvD BH (lookup env i)
      okB : Ok BH (p ⊕ [ ix 1 ])
      okB = proj₁ (ok-step p ok) , λ hh w i → proj₂ (ok-step p ok) (bh-env hh) (w-map bh-env w) i

  wd : ∀ {X} (i : X ∈ A ∷ Γ) {y e} → Ann (bd i) y e → W (Outside (A ∷ Γ) (λ j → Rows (bd j)) i) (Bound.at (bd i) ⊕ [ ix 1 ]) y
  wd (here refl) = nb-world
  wd (there i)   = EnvHeld.worlds eh i

  od : ∀ {X} (i : X ∈ A ∷ Γ) {h} → Outside (A ∷ Γ) (λ j → Rows (bd j)) i h → Hots (Bound.env (bd i)) h
  od (here refl) = bh-env
  od (there i)   = EnvHeld.outside eh i

  ec : ∀ {X} (i : X ∈ A ∷ Γ) k {h} → Nl.¬ (h ⊑ Bound.at (bd i)) → (∀ {y} → Outside (A ∷ Γ) (Off (λ j → Ann (bd j)) k h) i y → ⊥)
     → ∀ {y e} → Ann (bd i) y e → h ⊑ y → Fits k e
  ec (here refl) = echo-elab m ρ s env cs g eh p ok fr ep
  ec (there i)   = EnvHeld.echo eh i

  eh′ : EnvHeld (ext ρ) (hot σ ∷ env) (p ∷ cs)
  pn : ∀ {X} (i : X ∈ A ∷ Γ) {y r mk n} → Ann (bd i) y (out (r , just (instEmit (mark mk) n))) → Nl.¬ Wrap mk
  pn (here refl) = plain-elab m ρ s env cs g eh p ok
  pn (there i)   = EnvHeld.plain eh i

  -- THE NEW BINDER'S CARRIED ROW IN A BINDER TIMER'S INSTANT FOLLOWS ITS
  -- BEGIN OF THAT INSTANT: its source's does, and the annotation copies it.
  begun-new : ∀ {Y} (J : Y ∈ A ∷ Γ) {y e} → AnnAt m ρ s env p y e → ACarried e → Nl.¬ ExI (p ∷ cs) y
            → ∀ {t ev′ l′} → W (Outside (A ∷ Γ) (λ j → Rows (bd j)) J) (Bound.at (bd J) ⊕ [ ix 1 ]) (fired t ev′ ▸ l′)
            → ∀ {yE} → Ann (bd J) yE end → instant y ≡ instant yE → instant yE ≡ cascade t ev′ l′
            → Nl.¬ Nl.¬ Σ Pos λ w → Σ Routes λ r → AnnAt m ρ s env p w (out (r , just (instEmit (mark begin) (nameOf y)))) × w ≺ y × w ≺ yE × instant w ≡ instant y

  ok₂ = ok-step (p ⊕ [ ix 1 ]) (ok-step p ok)
  fr₂ = Adm.step ad (ok-step p ok) (Adm.step ad ok fr plain-ix) plain-ix
  ep₂ = early-inst [ ix 1 ] (early-inst [ ix 1 ] ep)
  IS = inv-ev m (elab ρ s) env g (s₀ nb) ok₂

  OS : Opens (Src nb) (s₀ nb) cs
  OS = IH.opens hs env cs g eh (s₀ nb) ok₂ fr₂ ep₂

  -- A carried annotated row's source row, at or above it.
  Row : Pos → Set
  Row y = Σ Pos λ w → Σ _ λ e₀ → Src nb w e₀ × Carried e₀ × w ⊑ y

  src-of : ∀ {y e} → AnnAt m ρ s env p y e → ACarried e → Row y
  src-of a (ac-out cx) with ann-row nb a
  ... | pre , w , _ , run , _ , rl , ann-just = w , _ , proj₁ (run-row⁺ pre run) , cx , rl
  src-of a ac-end with ann-end nb a
  ... | w , rl , se = w , end , se , c-end , rl

  nx′ : ∀ {w y} → w ⊑ y → Nl.¬ ExI (p ∷ cs) y → Nl.¬ ExI (s₀ nb ∷ cs) w
  nx′ {w} (zs , refl) nx (atI r) = nx (atI (trans (rootOf-ext w zs) (trans r (trans (rootOf-ext (p ⊕ [ ix 1 ]) [ ix 1 ]) (rootOf-ext p [ ix 1 ])))))
  nx′ (zs , refl) nx (pastI x) = nx (pastI (exI-ext zs x))

  ann-begin : ∀ {w y b r} → w ⊑ y → AnnAt m ρ s env p (b ⊕ [ sub (AnnConn.sb nb) ]) (out (r , just (instEmit (mark begin) (nameOf w))))
            → AnnAt m ρ s env p (b ⊕ [ sub (AnnConn.sb nb) ]) (out (r , just (instEmit (mark begin) (nameOf y))))
  ann-begin {b = b} {r} wy = subst (λ n → AnnAt m ρ s env p (b ⊕ [ sub (AnnConn.sb nb) ]) (out (r , just (instEmit (mark begin) n)))) (sym (nameOf-rl wy))

  -- A source row before another lies apart from it, the source being
  -- flat, so what the annotation puts below it lies before the other.
  down : ∀ {b w y e′ e₀} → Src nb b e′ → Src nb w e₀ → b ≺ w → w ⊑ y → (b ⊕ [ sub (AnnConn.sb nb) ]) ≺ y
  down {b} {w} {y} {e₀ = e₀} sb sw bw wy =
    ≺-≼-≺ {b ⊕ [ sub (AnnConn.sb nb) ]} {w} {y} (Equivalence.from T-≡ (<ᵖ-apart b w [ sub (AnnConn.sb nb) ] (Equivalence.to T-≡ bw) noext)) (⊑-≼ wy)
    where
      noext : ∀ ys → w ≡ b ⊕ ys → ⊥
      noext []       eq = ≺-irrefl {b} (subst (b ≺_) (trans eq (⊕-identityʳ b)) bw)
      noext (l ∷ ls) eq = InvAt.flat IS sb (subst (λ z → Src nb z e₀) eq sw)

  -- THE NEW BINDER'S CARRIED ROW, outside the exempt instants, FOLLOWS
  -- A BEGIN OF ITS INSTANT: its source's row does (`IH.opens`), and the
  -- annotation copies the source's begin below it.
  opens-new : ∀ {y e} → AnnAt m ρ s env p y e → ACarried e → Nl.¬ ExI (p ∷ cs) y
            → Nl.¬ Nl.¬ Σ Pos λ w → Σ Routes λ r → AnnAt m ρ s env p w (out (r , just (instEmit (mark begin) (nameOf y)))) × w ≺ y × instant w ≡ instant y
  opens-new {y} a c nx k = from (src-of a c)
    where
      from : Row y → ⊥
      from (w , e₀ , sw , cw , wy) = OS sw cw (nx′ wy nx) λ (b , sb , bw , ib) →
        src-ann nb sb λ (r , ab) →
        k (b ⊕ [ sub (AnnConn.sb nb) ] , r , ann-begin wy ab , down sb sw bw wy , trans (instant-⊕ b _) (trans ib (sym (instant-⊑ wy))))

  -- IN AN OLDER BINDER'S TIMER INSTANT, the new binder's carried row
  -- follows its begin before that binder's end: the source's row does
  -- (`IH.begun`), and the annotation copies the source's begin below it,
  -- before the end still, the end being a hot row no source row leads.
  begun-read-new : ∀ {Y} (j : Y ∈ Γ) {y e} → AnnAt m ρ s env p y e → ACarried e → Nl.¬ ExI (p ∷ cs) y
                 → ∀ {t ev′ l′} → W (Outside (A ∷ Γ) (λ j′ → Rows (bd j′)) (there j)) (Bound.at (bd (there j)) ⊕ [ ix 1 ]) (fired t ev′ ▸ l′)
                 → ∀ {yE} → Ann (bd (there j)) yE end → instant y ≡ instant yE → instant yE ≡ cascade t ev′ l′
                 → Nl.¬ Nl.¬ Σ Pos λ w → Σ Routes λ r → AnnAt m ρ s env p w (out (r , just (instEmit (mark begin) (nameOf y)))) × w ≺ y × w ≺ yE × instant w ≡ instant y
  begun-read-new j {y} a c nx wt {yE} aE iy iE k = from (src-of a c)
    where
      from : Row y → ⊥
      from (w , e₀ , sw , cw , wy) =
        IH.begun hs env cs g eh (s₀ nb) ok₂ fr₂ ep₂ sw cw (nx′ wy nx) j wt aE (trans (sym (instant-⊑ wy)) iy) iE λ (b , sb , bw , bE , ib) →
        src-ann nb sb λ (r , ab) →
        k ( b ⊕ [ sub (AnnConn.sb nb) ] , r , ann-begin wy ab , down sb sw bw wy
          , Equivalence.from T-≡ (<ᵖ-apart b yE [ sub (AnnConn.sb nb) ] (Equivalence.to T-≡ bE)
              (λ ys eq → proj₂ ok₂ (ann-hot-end eh j aE) (InvAt.world IS sb) (⊑-inside (ys , eq))))
          , trans (instant-⊕ b _) (trans ib (sym (instant-⊑ wy))) )

  -- IN AN INSTANT OF THE NEW BINDER'S OWN TIMER, where it ends, its
  -- carried row follows its begin: the earlier of the begins its row and
  -- its end follow.
  begun-own-new : ∀ {y e} → AnnAt m ρ s env p y e → ACarried e → Nl.¬ ExI (p ∷ cs) y
                → ∀ {t ev′ l′} → W (Outside (A ∷ Γ) (λ j → Rows (bd j)) (here refl)) (Bound.at (bd (here refl)) ⊕ [ ix 1 ]) (fired t ev′ ▸ l′)
                → ∀ {yE} → Ann (bd (here refl)) yE end → instant y ≡ instant yE → instant yE ≡ cascade t ev′ l′
                → Nl.¬ Nl.¬ Σ Pos λ w → Σ Routes λ r → AnnAt m ρ s env p w (out (r , just (instEmit (mark begin) (nameOf y)))) × w ≺ y × w ≺ yE × instant w ≡ instant y
  begun-own-new {y} a c nx _ {yE} aE iy _ k =
    opens-new a c nx λ (w₁ , r₁ , a₁ , w₁y , i₁) →
    opens-new aE ac-end (λ x → nx (exI-at {y = y} {yE} iy x)) λ (w₂ , r₂ , a₂ , w₂E , i₂) →
    [ (λ le → k (w₁ , r₁ , a₁ , w₁y , ≼-≺-≺ {w₁} {w₂} {yE} le w₂E , i₁))
    , (λ lt → k (w₂ , r₂ , subst (λ n → AnnAt m ρ s env p w₂ (out (r₂ , just (instEmit (mark begin) n)))) (sym (cong nm (root-inst {y} {yE} iy))) a₂
               , ≺-trans {w₂} {w₁} {y} lt w₁y , w₂E , trans i₂ (sym iy)))
    ]′ (≼-or-≻ w₁ w₂)

  begun-new (here refl) = begun-own-new
  begun-new (there j)   = begun-read-new j

  -- AN OLDER BINDER HAS NO ROW IN THE NEW ONE'S TIMER INSTANT: it would
  -- lie, a hot row, inside the new binder's world.
  begun-old : ∀ {X} (i : X ∈ Γ) {y e} → Ann (EnvHeld.bound eh i) y e → ACarried e → Nl.¬ ExI (p ∷ cs) y
            → ∀ {t ev′ l′} → W BH (p ⊕ [ ix 1 ]) (fired t ev′ ▸ l′)
            → ∀ {yE} → AnnAt m ρ s env p yE end → instant y ≡ instant yE → instant yE ≡ cascade t ev′ l′
            → Nl.¬ Nl.¬ Σ Pos λ w → Σ Routes λ r → Ann (EnvHeld.bound eh i) w (out (r , just (instEmit (mark begin) (nameOf y)))) × w ≺ y × w ≺ yE × instant w ≡ instant y
  begun-old i {y} a (ac-out _) nx w aE iy iE = ⊥-elim (proj₂ (ok-step p ok) (ann-hot eh i a) (w-map bh-env w) (⊑-inside (under-root y (trans iy iE))))
  begun-old i {y} a ac-end     nx w aE iy iE = ⊥-elim (proj₂ (ok-step p ok) (ann-hot-end eh i a) (w-map bh-env w) (⊑-inside (under-root y (trans iy iE))))

  bg : ∀ {X Y} (i : X ∈ A ∷ Γ) (J : Y ∈ A ∷ Γ) {y e} → Ann (bd i) y e → ACarried e → Nl.¬ ExI (p ∷ cs) y
     → ∀ {t ev′ l′} → W (Outside (A ∷ Γ) (λ j → Rows (bd j)) J) (Bound.at (bd J) ⊕ [ ix 1 ]) (fired t ev′ ▸ l′)
     → ∀ {yE} → Ann (bd J) yE end → instant y ≡ instant yE → instant yE ≡ cascade t ev′ l′
     → Nl.¬ Nl.¬ Σ Pos λ w → Σ Routes λ r → Ann (bd i) w (out (r , just (instEmit (mark begin) (nameOf y)))) × w ≺ y × w ≺ yE × instant w ≡ instant y
  bg (here refl) J         = begun-new J
  bg (there i)   (here refl) = begun-old i
  bg (there i)   (there J) a c nx = EnvHeld.begun eh i J a c (λ x → nx (pastI x))

  op : ∀ {X} (i : X ∈ A ∷ Γ) {y e} → Ann (bd i) y e → ACarried e → Nl.¬ ExI (p ∷ cs) y
     → Nl.¬ Nl.¬ Σ Pos λ w → Σ Routes λ r → Ann (bd i) w (out (r , just (instEmit (mark begin) (nameOf y)))) × w ≺ y × instant w ≡ instant y
  op (here refl) = opens-new
  op (there i) a c nx = EnvHeld.opens eh i a c (λ x → nx (pastI x))

  eh′ = record { bound = bd ; apart = ap ; worlds = wd ; outside = od ; echo = ec ; plain = pn ; begun = bg ; opens = op }

  fr′ : Fresh eh′ (p ⊕ [ ix 0 ])
  fr′ = (body-fresh m ρ s env g p ok , proj₁ (Adm.bare ad fr (λ ())))
      , λ { (here refl) → ≺-ext p L.[] ; (there ci) → proj₂ (Adm.bare ad fr (λ ())) ci }

-- A CONNECT KEEPS ITS BEGINS AHEAD OF A BINDER TIMER'S END: its rows are
-- its body's, held under the binders widened by the new one.
postulate
  begun-connect : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
                → IH m ρ s → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE (A ∷ Γ) → X ∈ Δ′) → IH m ρ′ b)
                → ∀ env cs → GoodEnv env → (eh : EnvHeld ρ env cs) → BegunD eh (ev m (elab ρ (connect s b)) env)

-- A CONNECT KEEPS A BEGIN AHEAD OF ITS CARRIED ROWS: they are its body's,
-- exempt in no instant the connect is not, and a body row before a
-- visible connect row is the connect's.
conn-exI : ∀ p {cs y} → Nl.¬ ExI (p ∷ cs) y → Nl.¬ ExI ((p ⊕ [ ix 0 ]) ∷ p ∷ cs) y
conn-exI p nx (atI r)   = nx (atI (trans r (rootOf-ext p [ ix 0 ])))
conn-exI p nx (pastI e) = nx e

opens-connect : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
              → IH m ρ s → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE (A ∷ Γ) → X ∈ Δ′) → IH m ρ′ b)
              → ∀ env cs → GoodEnv env → (eh : EnvHeld ρ env cs) → OpensD eh (ev m (elab ρ (connect s b)) env)
opens-connect nothing ρ s b hs hb env cs g eh p ok fr ep {y} (Connecting.body xb , rr) c nx k =
  IH.opens (hb _) _ (p ∷ cs) (good-cons L g) eh′ (p ⊕ [ ix 0 ]) ok₀ fr′ (early-inst [ ix 0 ] ep) xb c (conn-exI p nx)
    λ (w , xw , wy , iw) → k (w , ConnRun.lift S F Is IF p ok sh (Connecting.body xb , rr) (carried-vis c) xw wy , wy , iw)
  where
    open ConnBind nothing ρ s hs env cs g eh p ok fr ep
    S = ⟦ annotate (elab ρ s) ⟧ env
    F : _ → _
    F h = ⟦ elab (ext ρ) b ⟧ (h ∷ env)
    Is = inv-⟦⟧ (annotate (elab ρ s)) env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (F (hot t))
    IF L′ = inv-⟦⟧ (elab (ext ρ) b) (hot _ ∷ env) (good-cons L′ g)
    L = src-lawful {s = S} {F = F} Is IF p ok
    ok₀ = body-ok {s = S} {F = F} Is IF p ok
    sh = shows-ev nothing (annotate (elab ρ s)) env g (p ⊕ [ ix 1 ]) (ok-step p ok)
opens-connect (just n) ρ s b hs hb env cs g eh p ok fr ep {y} (Connecting.body xb , rr) c nx k =
  IH.opens (hb _) _ (p ∷ cs) (good-cons L g) eh′ (p ⊕ [ ix 0 ]) ok₀ fr′ (early-inst [ ix 0 ] ep) xb c (conn-exI p nx)
    λ (w , xw , wy , iw) → k (w , ConnRun.lift S F Is IF p ok sh (Connecting.body xb , rr) (carried-vis c) xw wy , wy , iw)
  where
    open ConnBind (just n) ρ s hs env cs g eh p ok fr ep
    S = approx n (annotate (elab ρ s)) env
    F : _ → _
    F h = approx n (elab (ext ρ) b) (h ∷ env)
    Is = inv-approx n (annotate (elab ρ s)) env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (F (hot t))
    IF L′ = inv-approx n (elab (ext ρ) b) (hot _ ∷ env) (good-cons L′ g)
    L = src-lawful {s = S} {F = F} Is IF p ok
    ok₀ = body-ok {s = S} {F = F} Is IF p ok
    sh = shows-ev (just n) (annotate (elab ρ s)) env g (p ⊕ [ ix 1 ]) (ok-step p ok)
opens-connect nothing  ρ s b hs hb env cs g eh p ok fr ep (Connecting.burst _ _ , _) ()
opens-connect nothing  ρ s b hs hb env cs g eh p ok fr ep (Connecting.echo _ _ _ _ , _) ()
opens-connect nothing  ρ s b hs hb env cs g eh p ok fr ep (Connecting.kept _ _ _ _ , _) ()
opens-connect (just n) ρ s b hs hb env cs g eh p ok fr ep (Connecting.burst _ _ , _) ()
opens-connect (just n) ρ s b hs hb env cs g eh p ok fr ep (Connecting.echo _ _ _ _ , _) ()
opens-connect (just n) ρ s b hs hb env cs g eh p ok fr ep (Connecting.kept _ _ _ _ , _) ()

held-connect : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
             → IH m ρ s → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE (A ∷ Γ) → X ∈ Δ′) → IH m ρ′ b) → IH m ρ (connect s b)
held-connect m ρ s b hs hb = ih
  (λ env cs g eh p ok fr ep → let open ConnBind m ρ s hs env cs g eh p ok fr ep in
    conn-ev m (annotate (elab ρ s)) _ env cs g p ok ep λ L ok₀ ep₀ →
      held-in (IH.holds (hb _) _ (p ∷ cs) (good-cons L g) eh′ (p ⊕ [ ix 0 ]) ok₀ fr′ ep₀))
  (λ env cs g eh p ok fr ep → let open ConnBind m ρ s hs env cs g eh p ok fr ep in
    placed-conn m (annotate (elab ρ s)) _ env g (λ { ((_ , a) , b) → a , λ {c} ci → b (there ci) }) p ok λ L ok₀ →
      IH.placed (hb _) _ (p ∷ cs) (good-cons L g) eh′ (p ⊕ [ ix 0 ]) ok₀ fr′ (early-inst [ ix 0 ] ep))
  (begun-connect m ρ s b hs hb)
  (opens-connect m ρ s b hs hb)
