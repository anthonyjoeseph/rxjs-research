{-# OPTIONS --guardedness #-}

-- A CONNECT'S BINDER HELD: its annotated source made a binder at the
-- connect's subscription, kept apart from every binder in scope, and the
-- body subscribed outside every binder's last gap.
module simultaneous.HeldConnBind where

open import Data.List using (List; []; _∷_; [_])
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
open import denotation.EmissionSet using (out; end; skip; pin; module Connecting)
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
  conn-ev; placed-conn; apart-at; ann-hot; ann-hot-end; under-root; FitsI; i-begin; i-mark; i-skip; i-pin; f-begin; f-mark; f-skip; f-pin; EchoD; PlainD)
open import simultaneous.HeldRead using (s₀; Src; ann-row; ann-end; module AnnConn; ann-just; ann-none; AnnEv)
open import denotation.Laws.Worlds using (⊑-snoc)
open import simultaneous.HeldBack using (ann-last; src-ann-end)
open import simultaneous.HeldComb using () renaming (run-row to run-row⁺)
open import simultaneous.HeldBase using (Rows; Outside; module Binds; Binders; Off; Fits; Wrap; ACarried; ac-out; ac-end; FirstD; shows-ev)
open import simultaneous.Routed using (ExI; atI; pastI; nameOf; nm)
open import Data.Sum using ([_,_]′)
open import denotation.Position using (fired; _▸_; instant; cascade)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.InvReads using (inv-evʳ; ann-reads; elab-reads)
open import simultaneous.WorldInst using (w-map)
open import denotation.Laws.Worlds using (InvD; Lawful; _∪ʰ_)
open import denotation.Laws.Worlds using (⊑-cmp; ⊑-refl; same-lead)
open import denotation.Laws.Modulus using (≼-split; ≺-ext; ≼-or-≻; ≺-trans)
open import denotation.Laws.Modulus using (≺-≼-≺; ≺-irrefl)
open import denotation.Laws.Worlds using (⊑-≼; ⊕-identityʳ)
open import denotation.Laws.Truth using (instant-⊕; instant-⊑)
open import denotation.Events using (<ᵖ-apart)
open import Data.Bool.Properties using (T-≡)
open import Function using (Equivalence)
open import simultaneous.HeldBack using (src-ann)
open import simultaneous.HeldRead using (nameOf-rl)
open import simultaneous.HeldBase using (root-inst; exI-at)
open import simultaneous.OpensHeld using (Opens; opens-held)
open import simultaneous.Routed using (Carried; c-end; exI-ext)
open import simultaneous.Routed using (Held)
open import simultaneous.Horizon using (past-sub)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼)
open import denotation.EmissionSet using (_≼_)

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

-- An annotated row fits as the source row it wraps.
fit-ann : ∀ {X} {k r} {me : Maybe (IE X)} {e₀} → FitsI k e₀ → AnnEv me e₀ → Fits k (out (r , me))
fit-ann i-begin ann-just = f-begin
fit-ann i-mark  ann-just = f-mark
fit-ann i-skip  ()
fit-ann i-pin   ()

-- No end fits a kind.
no-end : ∀ {X k} → FitsI {X} k end → ⊥
no-end ()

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

  echo-nb : ∀ k {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → Nl.¬ (h ⊑ p)
          → (∀ {y} → Binders Γ (Off (λ j → Ann (EnvHeld.bound eh j)) k h) y → ⊥)
          → ∀ {y e} → Ann nb y e → h ⊑ y → Fits k e
  plain-nb : ∀ {y r mk n} → Ann nb y (out (r , just (instEmit (mark mk) n))) → Nl.¬ Wrap mk

  ec : ∀ {X} (i : X ∈ A ∷ Γ) k {h} → Outside (A ∷ Γ) (λ j → Rows (bd j)) i h → Nl.¬ (h ⊑ Bound.at (bd i)) → (∀ {y} → Outside (A ∷ Γ) (Off (λ j → Ann (bd j)) k h) i y → ⊥)
     → ∀ {y e} → Ann (bd i) y e → h ⊑ y → Fits k e
  ec (here refl) = echo-nb
  ec (there i)   = EnvHeld.echo eh i

  eh′ : EnvHeld (ext ρ) (hot σ ∷ env) (p ∷ cs)
  pn : ∀ {X} (i : X ∈ A ∷ Γ) {y r mk n} → Ann (bd i) y (out (r , just (instEmit (mark mk) n))) → Nl.¬ Wrap mk
  pn (here refl) = plain-nb
  pn (there i)   = EnvHeld.plain eh i

  ok₂ = ok-step (p ⊕ [ ix 1 ]) (ok-step p ok)
  fr₂ = Adm.step ad (ok-step p ok) (Adm.step ad ok fr plain-ix) plain-ix
  ep₂ = early-inst [ ix 1 ] (early-inst [ ix 1 ] ep)
  IS = inv-ev m (elab ρ s) env g (s₀ nb) ok₂

  -- A BINDER'S ROW ABOVE A SOURCE ROW LIES AT OR ABOVE IT: no hot row lies
  -- below a row of the source's world.
  src-above : ∀ {h y w e₀} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → Src nb w e₀ → h ⊑ y → w ⊑ y → h ⊑ w
  src-above {h} {y} {w} hb sw hy wy with ⊑-cmp h w hy wy
  ... | inj₁ hw = hw
  ... | inj₂ wh = ⊥-elim (proj₂ ok₂ (bh-env hb) (InvAt.world IS sw) (⊑-inside wh))

  -- A binder's row not above the subscription is not above the source's.
  nh₂ : ∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → Nl.¬ (h ⊑ p) → Nl.¬ (h ⊑ s₀ nb)
  nh₂ {h} hb nh hs₀ with ⊑-snoc (p ⊕ [ ix 1 ]) hs₀
  ... | inj₂ refl = proj₂ ok (bh-env hb) (step here plain-ix) (⊑-inside (⊑-snoc⁺ (p ⊕ [ ix 1 ])))
  ... | inj₁ h₁ with ⊑-snoc p h₁
  ...   | inj₁ hp   = nh hp
  ...   | inj₂ refl = proj₂ ok (bh-env hb) (step here plain-ix) (⊑-inside (⊑-refl (p ⊕ [ ix 1 ])))

  -- THE NEW BINDER ECHOES THE OLDER ONES: a row it wraps lies under its
  -- source row, so a binder's row above it lies above the source row, and
  -- the source echoes; the annotation's nothing and end wrap the source's
  -- end, which fits no kind.
  echo-nb k hb nh off {e = skip}  a hy = f-skip
  echo-nb k hb nh off {e = pin _} a hy = f-pin
  echo-nb k hb nh off {e = out (r , me)} a hy with ann-row nb a
  ... | pre , w , e₀ , run , _ , rl , an =
    let sw = proj₁ (run-row⁺ pre run) in
    fit-ann (IH.echo hs env cs g eh (s₀ nb) ok₂ fr₂ ep₂ k hb (nh₂ hb nh) off sw (src-above hb sw hy rl)) an
  echo-nb k hb nh off {e = end} a hy with ann-end nb a
  ... | w , rl , se = ⊥-elim (no-end (IH.echo hs env cs g eh (s₀ nb) ok₂ fr₂ ep₂ k hb (nh₂ hb nh) off se (src-above hb se hy rl)))

  -- The new binder's marks are its source's.
  plain-nb a with ann-row nb a
  ... | pre , w , e₀ , run , _ , rl , ann-just = IH.plain hs env cs g eh (s₀ nb) ok₂ (proj₁ (run-row⁺ pre run))

  OS : Opens (Src nb) (s₀ nb) cs
  OS = opens-held (ev m (elab ρ s) env) (s₀ nb) IS (IH.holds hs env cs g eh (s₀ nb) ok₂ fr₂ ep₂)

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
  -- A BEGIN OF ITS INSTANT: its source's row does (`opens-held`), and the
  -- annotation copies the source's begin below it.
  opens-new : ∀ {y e} → AnnAt m ρ s env p y e → ACarried e → Nl.¬ ExI (p ∷ cs) y
            → Nl.¬ Nl.¬ Σ Pos λ w → Σ Routes λ r → AnnAt m ρ s env p w (out (r , just (instEmit (mark begin) (nameOf y)))) × w ≺ y × instant w ≡ instant y
  opens-new {y} a c nx k = from (src-of a c)
    where
      from : Row y → ⊥
      from (w , e₀ , sw , cw , wy) = OS sw cw (nx′ wy nx) λ (b , sb , bw , ib) →
        src-ann nb sb λ (r , ab) →
        k (b ⊕ [ sub (AnnConn.sb nb) ] , r , ann-begin wy ab , down sb sw bw wy , trans (instant-⊕ b _) (trans ib (sym (instant-⊑ wy))))

  -- A begin of the new binder's: its source's, copied below it.
  begin-of : ∀ {b r n} → AnnAt m ρ s env p b (out (r , just (instEmit (mark begin) n)))
           → Σ Pos λ w → Src nb w (out (instEmit (mark begin) n)) × w ⊑ b
  begin-of a with ann-row nb a
  ... | pre , w , _ , run , _ , rl , ann-just = w , proj₁ (run-row⁺ pre run) , rl

  ann-name : ∀ {b r n} → AnnAt m ρ s env p b (out (r , just (instEmit (mark begin) n))) → n ≡ nameOf b
  ann-name a = let (w , sw , wb) = begin-of a in
    trans (Held.named (IH.holds hs env cs g eh (s₀ nb) ok₂ fr₂ ep₂) sw) (sym (nameOf-rl wb))

  -- IN AN OLDER BINDER'S TIMER INSTANT, the new binder's begin has its
  -- source's first begin, copied below it, at or before it and before
  -- that binder's end, the end being a hot row no source row leads.
  first-read-new : ∀ {Y} (j : Y ∈ Γ) {b r n} → AnnAt m ρ s env p b (out (r , just (instEmit (mark begin) n))) → Nl.¬ ExI (p ∷ cs) b
                 → ∀ {t ev′ l′} → W (Outside (A ∷ Γ) (λ j′ → Rows (bd j′)) (there j)) (Bound.at (bd (there j)) ⊕ [ ix 1 ]) (fired t ev′ ▸ l′)
                 → ∀ {yE} → Ann (bd (there j)) yE end → instant b ≡ instant yE → instant yE ≡ cascade t ev′ l′
                 → Nl.¬ Nl.¬ Σ Pos λ w → Σ Routes λ r′ → AnnAt m ρ s env p w (out (r′ , just (instEmit (mark begin) n))) × w ≼ b × w ≺ yE × instant w ≡ instant b
  first-read-new j {b} {r} {n} a nx wt {yE} aE ib iE k with begin-of a
  ... | w , sw , wb =
    IH.first hs env cs g eh (s₀ nb) ok₂ fr₂ ep₂ sw (nx′ wb nx) j wt aE (trans (sym (instant-⊑ wb)) ib) iE λ (w′ , sw′ , w′w , w′E , iw′) →
    src-ann nb sw′ λ (r′ , ab) → pick w′w w′E sw′ ab iw′
    where
      off : ∀ {q e} → Src nb q e → Nl.¬ q ⊑ yE
      off sq (ys , eq) = proj₂ ok₂ (ann-hot-end eh j aE) (InvAt.world IS sq) (⊑-inside (ys , eq))
      pick : ∀ {w′ r′} → w′ ≼ w → w′ ≺ yE → Src nb w′ (out (instEmit (mark begin) n))
           → AnnAt m ρ s env p (w′ ⊕ [ sub (AnnConn.sb nb) ]) (out (r′ , just (instEmit (mark begin) n))) → instant w′ ≡ instant w → ⊥
      pick {w′} {r′} w′w w′E sw′ ab iw′ with ≼-split {w′} {w} w′w
      ... | inj₂ refl = k (b , r , a , ≼-refl {b} , past-sub wb (≺→≼ {w} {yE} w′E) (off sw) , refl)
      ... | inj₁ lt   =
        k ( w′ ⊕ [ sub (AnnConn.sb nb) ] , r′ , ab , ≺→≼ {w′ ⊕ [ sub (AnnConn.sb nb) ]} {b} (down sw′ sw lt wb)
          , Equivalence.from T-≡ (<ᵖ-apart w′ yE [ sub (AnnConn.sb nb) ] (Equivalence.to T-≡ w′E) (λ ys eq → off sw′ (ys , eq)))
          , trans (instant-⊕ w′ _) (trans iw′ (sym (instant-⊑ wb))) )

  -- IN AN INSTANT OF THE NEW BINDER'S OWN TIMER, where it ends, its begin
  -- has the earlier of itself and the begin its end follows.
  first-own-new : ∀ {b r n} → AnnAt m ρ s env p b (out (r , just (instEmit (mark begin) n))) → Nl.¬ ExI (p ∷ cs) b
                → ∀ {t ev′ l′} → W (Outside (A ∷ Γ) (λ j → Rows (bd j)) (here refl)) (Bound.at (bd (here refl)) ⊕ [ ix 1 ]) (fired t ev′ ▸ l′)
                → ∀ {yE} → Ann (bd (here refl)) yE end → instant b ≡ instant yE → instant yE ≡ cascade t ev′ l′
                → Nl.¬ Nl.¬ Σ Pos λ w → Σ Routes λ r′ → AnnAt m ρ s env p w (out (r′ , just (instEmit (mark begin) n))) × w ≼ b × w ≺ yE × instant w ≡ instant b
  first-own-new {b} {r} {n} a nx _ {yE} aE ib _ k =
    opens-new aE ac-end (λ x → nx (exI-at {y = b} {yE} ib x)) λ (w₂ , r₂ , a₂ , w₂E , i₂) →
    [ (λ le → k (w₂ , r₂ , subst (λ n′ → AnnAt m ρ s env p w₂ (out (r₂ , just (instEmit (mark begin) n′)))) nE a₂ , le , w₂E , trans i₂ (sym ib)))
    , (λ lt → k (b , r , a , ≼-refl {b} , ≺-trans {b} {w₂} {yE} lt w₂E , refl))
    ]′ (≼-or-≻ w₂ b)
    where
      nE : nameOf yE ≡ n
      nE = trans (sym (cong nm (root-inst {b} {yE} ib))) (sym (ann-name a))

  -- AN OLDER BINDER HAS NO ROW IN THE NEW ONE'S TIMER INSTANT: it would
  -- lie, a hot row, inside the new binder's world.
  first-old : ∀ {X} (i : X ∈ Γ) {b r n} → Ann (EnvHeld.bound eh i) b (out (r , just (instEmit (mark begin) n))) → Nl.¬ ExI (p ∷ cs) b
            → ∀ {t ev′ l′} → W BH (p ⊕ [ ix 1 ]) (fired t ev′ ▸ l′)
            → ∀ {yE} → AnnAt m ρ s env p yE end → instant b ≡ instant yE → instant yE ≡ cascade t ev′ l′
            → Nl.¬ Nl.¬ Σ Pos λ w → Σ Routes λ r′ → Ann (EnvHeld.bound eh i) w (out (r′ , just (instEmit (mark begin) n))) × w ≼ b × w ≺ yE × instant w ≡ instant b
  first-old i {b} a nx w aE iy iE = ⊥-elim (proj₂ (ok-step p ok) (ann-hot eh i a) (w-map bh-env w) (⊑-inside (under-root b (trans iy iE))))

  fb : ∀ {X Y} (i : X ∈ A ∷ Γ) (J : Y ∈ A ∷ Γ) {b r n} → Ann (bd i) b (out (r , just (instEmit (mark begin) n))) → Nl.¬ ExI (p ∷ cs) b
     → ∀ {t ev′ l′} → W (Outside (A ∷ Γ) (λ j → Rows (bd j)) J) (Bound.at (bd J) ⊕ [ ix 1 ]) (fired t ev′ ▸ l′)
     → ∀ {yE} → Ann (bd J) yE end → instant b ≡ instant yE → instant yE ≡ cascade t ev′ l′
     → Nl.¬ Nl.¬ Σ Pos λ w → Σ Routes λ r′ → Ann (bd i) w (out (r′ , just (instEmit (mark begin) n))) × w ≼ b × w ≺ yE × instant w ≡ instant b
  fb (here refl) (here refl) = first-own-new
  fb (here refl) (there j)   = first-read-new j
  fb (there i)   (here refl) = first-old i
  fb (there i)   (there J) a nx = EnvHeld.first eh i J a (λ x → nx (pastI x))

  eh′ = record { bound = bd ; apart = ap ; worlds = wd ; outside = od ; echo = ec ; plain = pn ; first = fb }

  fr′ : Fresh eh′ (p ⊕ [ ix 0 ])
  fr′ = (body-fresh m ρ s env g p ok , proj₁ (Adm.bare ad fr (λ ())))
      , λ { (here refl) → ≺-ext p L.[] ; (there ci) → proj₂ (Adm.bare ad fr (λ ())) ci }

-- A connect's body is exempt in no instant the connect is not.
conn-exI : ∀ p {cs y} → Nl.¬ ExI (p ∷ cs) y → Nl.¬ ExI ((p ⊕ [ ix 0 ]) ∷ p ∷ cs) y
conn-exI p nx (atI r)   = nx (atI (trans r (rootOf-ext p [ ix 0 ])))
conn-exI p nx (pastI e) = nx e

-- A CONNECT'S BEGIN HAS ITS BODY'S FIRST BEGIN: its begins are its
-- body's, held under the binders widened by the new one.
first-connect : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
              → IH m ρ s → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE (A ∷ Γ) → X ∈ Δ′) → IH m ρ′ b)
              → ∀ env cs → GoodEnv env → (eh : EnvHeld ρ env cs) → FirstD eh (ev m (elab ρ (connect s b)) env)
first-connect nothing ρ s b hs hb env cs g eh p ok fr ep {y} {n′} (Connecting.body xb , rr) nx J wt aE iy iE k =
  IH.first (hb _) _ (p ∷ cs) (good-cons L g) eh′ (p ⊕ [ ix 0 ]) ok₀ fr′ (early-inst [ ix 0 ] ep) xb (conn-exI p nx) (there J) wt aE iy iE
    λ (w , xw , wy , wE , iw) → k (w , up wy xw , wy , wE , iw)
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
    up : ∀ {w} → w ≼ y → enter (F (hot (Proper (enter S (p ⊕ [ ix 1 ]))))) (p ⊕ [ ix 0 ]) w (out (instEmit (mark begin) n′))
       → enter (ev nothing (elab ρ (connect s b)) env) p w (out (instEmit (mark begin) n′))
    up {w} wy xw with ≼-split {w} {y} wy
    ... | inj₁ lt   = ConnRun.lift S F Is IF p ok sh (Connecting.body xb , rr) tt xw lt
    ... | inj₂ refl = Connecting.body xb , rr
first-connect (just n) ρ s b hs hb env cs g eh p ok fr ep {y} {n′} (Connecting.body xb , rr) nx J wt aE iy iE k =
  IH.first (hb _) _ (p ∷ cs) (good-cons L g) eh′ (p ⊕ [ ix 0 ]) ok₀ fr′ (early-inst [ ix 0 ] ep) xb (conn-exI p nx) (there J) wt aE iy iE
    λ (w , xw , wy , wE , iw) → k (w , up wy xw , wy , wE , iw)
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
    up : ∀ {w} → w ≼ y → enter (F (hot (Proper (enter S (p ⊕ [ ix 1 ]))))) (p ⊕ [ ix 0 ]) w (out (instEmit (mark begin) n′))
       → enter (ev (just n) (elab ρ (connect s b)) env) p w (out (instEmit (mark begin) n′))
    up {w} wy xw with ≼-split {w} {y} wy
    ... | inj₁ lt   = ConnRun.lift S F Is IF p ok sh (Connecting.body xb , rr) tt xw lt
    ... | inj₂ refl = Connecting.body xb , rr

-- A CONNECT ECHOES ITS BINDERS AND SENDS NO TOP-LEVEL MARK when its
-- source and body do, its body under the binders widened by the new one.
postulate
  echo-connect : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
               → IH m ρ s → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE (A ∷ Γ) → X ∈ Δ′) → IH m ρ′ b)
               → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → EchoD eh (ev m (elab ρ (connect s b)) env)
  plain-connect : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
                → IH m ρ s → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE (A ∷ Γ) → X ∈ Δ′) → IH m ρ′ b)
                → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → PlainD eh (ev m (elab ρ (connect s b)) env)

held-connect : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
             → IH m ρ s → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE (A ∷ Γ) → X ∈ Δ′) → IH m ρ′ b) → IH m ρ (connect s b)
held-connect m ρ s b hs hb = ih
  (λ env cs g eh p ok fr ep → let open ConnBind m ρ s hs env cs g eh p ok fr ep in
    conn-ev m (annotate (elab ρ s)) _ env cs g p ok ep λ L ok₀ ep₀ →
      held-in (IH.holds (hb _) _ (p ∷ cs) (good-cons L g) eh′ (p ⊕ [ ix 0 ]) ok₀ fr′ ep₀))
  (λ env cs g eh p ok fr ep → let open ConnBind m ρ s hs env cs g eh p ok fr ep in
    placed-conn m (annotate (elab ρ s)) _ env g (λ { ((_ , a) , b) → a , λ {c} ci → b (there ci) }) p ok λ L ok₀ →
      IH.placed (hb _) _ (p ∷ cs) (good-cons L g) eh′ (p ⊕ [ ix 0 ]) ok₀ fr′ (early-inst [ ix 0 ] ep))
  (first-connect m ρ s b hs hb)
  (echo-connect m ρ s b hs hb)
  (plain-connect m ρ s b hs hb)
