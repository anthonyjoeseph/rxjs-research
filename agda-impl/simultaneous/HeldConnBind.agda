{-# OPTIONS --safe --guardedness #-}

-- A CONNECT'S BINDER HELD: its annotated source made a binder at the
-- connect's subscription, kept apart from every binder in scope, and the
-- body subscribed outside every binder's last gap.
module simultaneous.HeldConnBind where

open import Data.List using ([]; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (lookup; _∷_) renaming ([] to []ᵉ)
open import Data.Maybe using (Maybe; nothing)
open import simultaneous.InstEmit using (instEmit; mark)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

open import Tree using (Obs; map)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; last; _⊕_; sub)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Den; enter; Proper; DenEnv)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.CombSent using (hots-at)
open import simultaneous.Layers using (pinby-vis)
open import denotation.Laws.Worlds using (InvAt; W; here; inW; plain-ix; ⊑-snoc⁺; ⊑-trans; ⊕-injˡ; ⊕-injʳ)
open import denotation.EmissionSet using (Ev; _≺_)
open import Data.Sum using (inj₂; _⊎_)
open import denotation.Laws.Worlds using (Hots; GoodEnv)
open import simultaneous.CombSent using (src-op; own-op; cat-op; tag-op; no-track; no-close; tag-branch; Cat-of; Tag; sent-branch; Closing; closing-mark; closing-value; closer-marks; closer-good; src-where; Where) renaming (under to w-under; past to w-past)
open import denotation.EmissionSet using (map-end) renaming (ended to r-ended; late to r-late; shown to r-shown)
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
open import Relation.Binary.PropositionalEquality using (sym; subst)
open import denotation.Read using (Run)
import denotation.Read as Run

open import simultaneous.HeldBase using (AShown; a-value; a-end; GapIn; Gap; Ann; Bound; EnvHeld)
open import simultaneous.HeldRead using (ann-row; module AnnConn; ann-just; ann-none; AnnEv)
open import simultaneous.HeldBase using (s₀; Src)
open import simultaneous.HeldBase using (SrcAbove; Reads; sbOf)
open import simultaneous.AnnHolds using (module Holds)
open import simultaneous.HeldRead using (Cn; ev-ann; ev-cn)
open import denotation.EmissionSet using (module Scan; map-skip; map-pin)
open import denotation.Laws.Worlds using (world-after)
open import simultaneous.HeldTrigger using (≺-part)
open import denotation.EmissionSet using (Silent; hush; held; Proper)
open import simultaneous.HeldBack using (ann-last; src-ann-end)
open import simultaneous.HeldComb using () renaming (run-row to run-row⁺)
open import simultaneous.Routed using (ExI; nameOf)
open import simultaneous.Sends using (shape; ashape; Derives; d-same; d-end)
open import denotation.Laws.Connect using () renaming (module Apart to CApart)
open import Data.Sum using ([_,_]′)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import denotation.Laws.Worlds using (⊑-cmp; ⊑-refl; same-lead)
open import denotation.Laws.Modulus using (≼-split; ≺-trans)
open import denotation.Laws.Modulus using (≺-irrefl)
open import denotation.Laws.Worlds using (⊑-≼)
open import simultaneous.Routed using (Carried; c-end; root-inj; cl-done; cl-end)
open import simultaneous.Routed using (Held)
open import denotation.Laws.Worlds using (⊑-snoc⁺; ⊕-assoc)
open import denotation.Laws.Modulus using (≼-≺-≺)
open import denotation.Laws.Worlds using (self; world-anc⁼) renaming (apart to w-apart)
open import simultaneous.HeldBase using (Leaves; KeptTo)
open import simultaneous.Counts using (shuts-carried) renaming (s-value to sh-value; s-done to sh-done)
open import simultaneous.HeldBase using (lv-out; lv-end)
open import simultaneous.HeldBase using (Opened)
open import simultaneous.HeldConnEv using (widen)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)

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

-- An annotated row is derived from the source row it wraps.
ann-der : ∀ {X} {r : Routes} {me : Maybe (IE X)} {e₀} → AnnEv me e₀ → Derives (shape e₀) (ashape {R = Routes} (out (r , me)))
ann-der ann-just = d-same
ann-der ann-none = d-end tt

-- A BINDER'S SILENT ROW IS A ROW OF ITS CONNECT: its body's, or the slot
-- the connect echoes or pins a source row at.
module SilentRows {X} {d : Den (AIE X)} {cs} (b : Bound d cs) where
  open Bound b using (m; src; env; good; at; ok)
  open AnnConn b using (module CT; module HR; module MR; to; P₀; r₁; a₁)

  IS = inv-ev m src env good (s₀ b) (ok-step (at ⊕ [ ix 1 ]) (ok-step at ok))

  -- A silent row is the connect's same silent row.
  cn-row : ∀ {h e} → Ann b h e → Silent e → Σ (Ev _) λ e′ → Cn b h e′
  cn-row {h} a hush with subst (λ D → enter D a₁ h skip) (ev-ann m src env) a
  ... | (map-skip (Scan.sstep x , _) , _) = skip , x
  cn-row {h} {pin r} a held with subst (λ D → enter D a₁ h (pin r)) (ev-ann m src env) a
  ... | (map-pin (Scan.spin x , _) , _) = pin r , x

  -- The body lies before every source row.
  off-body : ∀ {h yb e} → P₀ ⊑ h → Src b yb e → yb ⊑ h → ⊥
  off-body {yb = yb} (zs , refl) sy yh =
    ≺-irrefl {r₁} (≺-trans {r₁} {yb} {r₁} (world-after (InvAt.world IS sy) (InvAt.real IS sy))
      (≼-≺-≺ {yb} {P₀ ⊕ zs} {r₁} (⊑-≼ yh) (subst (_≺ r₁) (sym (⊕-assoc a₁ [ ix 0 ] zs)) (≺-part a₁ zs [] refl))))

  base-under : ∀ {h} → h ∈ CT.base → P₀ ⊑ h
  base-under (here refl)                = ⊑-trans (⊑-snoc⁺ P₀) (⊑-snoc⁺ (P₀ ⊕ [ ix 0 ]))
  base-under (there (here refl))        = ⊑-trans (⊑-snoc⁺ P₀) (⊑-snoc⁺ (P₀ ⊕ [ ix 1 ]))
  base-under (there (there (here refl))) = ⊑-snoc⁺ P₀

  -- The reading's rows are source rows, moved.
  read-at : ∀ {c e} → CT.R c e → Σ Pos λ k → Σ _ (Src b k) × c ≡ k ⊕ [ sub (sbOf b) ]
  read-at y with HR.src (proj₁ (to y))
  ... | k , eq , _ , sk with MR.unmap sk
  ...   | _ , s , _ = k , (_ , s) , eq

  u-at : ∀ {h e} → CT.U h e → Σ Pos λ k → Σ _ (Src b k) × (k ⊕ [ sub (sbOf b) ]) ⊑ h
  u-at (CT.src y _) with read-at y
  ... | k , s , refl = k , s , ⊑-refl _
  u-at (CT.hnd y) with read-at y
  ... | k , s , refl = k , s , ⊑-snoc⁺ _
  u-at (CT.mk y) with read-at y
  ... | k , s , refl = k , s , ⊑-trans (⊑-snoc⁺ _) (⊑-snoc⁺ _)
  u-at (CT.fin y) with read-at y
  ... | k , s , refl = k , s , ⊑-trans (⊑-snoc⁺ _) (⊑-snoc⁺ _)

  -- A SOURCE ROW OVER A ROW OF THE BODY IS ONE THE BODY READ THERE: the
  -- body's own rows lie before the source's, the rest under a reading.
  body-reads : ∀ {h e yb x} → CT.C h e → Src b yb (out x) → yb ⊑ h → (yb ⊕ [ sub (sbOf b) ]) ⊑ h
  body-reads y sy yh with CT.classify (proj₁ y)
  ... | inj₁ mem = ⊥-elim (off-body (base-under mem) sy yh)
  ... | inj₂ (_ , u) with u-at u
  ...   | k , (_ , sk) , kh with Holds.src-one b sy sk yh (⊑-trans (⊑-snoc⁺ k) kh)
  ...     | refl = kh

  -- A source row over a slot is the slotted one.
  slot : ∀ {k e e′ yb x} → AnnConn.σ b k e′ → Proper (Ann b) (k ⊕ [ ix 0 ]) e → Silent e → Src b yb (out x) → yb ⊑ (k ⊕ [ ix 0 ]) → Reads b yb (k ⊕ [ ix 0 ])
  slot {k} σk pa sl sy yh with MR.unmap σk
  ... | _ , sk , _ with Holds.src-one b sy sk yh (⊑-snoc⁺ k)
  ...   | refl = inj₂ (_ , pa , sl , ⊑-refl _)

  above : ∀ {h e} → Proper (Ann b) h e → Silent e → SrcAbove b h
  above {h} {e} pa sl sy yh with cn-row (proj₁ pa) sl
  ... | e′ , c with proj₁ (subst (λ D → enter D a₁ h e′) (ev-cn m src env) c)
  ...   | Connecting.body y          = inj₁ (body-reads y sy yh)
  ...   | Connecting.burst σk _      = slot σk pa sl sy yh
  ...   | Connecting.echo σk _ _ _   = slot σk pa sl sy yh
  ...   | Connecting.kept σk _ _ _   = slot σk pa sl sy yh

-- A binder's opened end is opened under more subscriptions, and fewer:
-- `widen` keeps the annotated source.
open-wide : ∀ {X} {d : Den (AIE X)} {c cs} {b : Bound d cs} {yE} → Opened b yE → Opened (widen {c = c} b) yE
open-wide o = record { ann = Opened.ann o ; vis = Opened.vis o ; yf = Opened.yf o ; first = Opened.first o ; before = Opened.before o ; same = Opened.same o }

open-narrow : ∀ {X} {d : Den (AIE X)} {c cs} {b : Bound d cs} {yE} → Opened (widen {c = c} b) yE → Opened b yE
open-narrow o = record { ann = Opened.ann o ; vis = Opened.vis o ; yf = Opened.yf o ; first = Opened.first o ; before = Opened.before o ; same = Opened.same o }

-- A BINDER'S SILENT ROW LIES PAST THE READING OF EVERY SOURCE ROW at or
-- before it, or past that row's silent slot.
silent-above : ∀ {X} {d : Den (AIE X)} {cs} (b : Bound d cs) {h e} → Proper (Ann b) h e → Silent e → SrcAbove b h
silent-above b = SilentRows.above b

-- A row a lane leaves on is one a route carries.
lv-carried : ∀ {A} {e : Ev (IE A)} → Leaves e → Carried e
lv-carried (lv-out sh) = shuts-carried sh
lv-carried lv-end      = c-end

-- A HELD STREAM KEEPS A BEGIN OF A ROW'S NAME UP TO THE ROW it leaves on,
-- outside its exempt instants: a count falling to nothing past the begin
-- would shut the row's instant.
shut-kept : ∀ {A} {t : EmissionSet (IE A)} {cs w y e} → Held t cs → t w (out (instEmit (mark begin) (nameOf y))) → Leaves e
          → Nl.¬ ExI cs y → KeptTo t w y e
shut-kept {w = w} {y = y} H tw (lv-out sh-value) nx rs₁ rs₂ m z mem =
  Held.shut H m rs₁ (rs₂ L.++ [ _ ]) (++-assoc rs₁ rs₂ _) z mem (∈-++⁺ʳ rs₂ (here refl)) (root-inj {y} {w} (Held.named H tw)) nx
shut-kept {w = w} {y = y} H tw (lv-out sh-done) nx rs₁ rs₂ m z mem =
  Held.shut-end H m rs₁ (rs₂ L.++ [ _ ]) (++-assoc rs₁ rs₂ _) z mem (∈-++⁺ʳ rs₂ (here refl)) cl-done (root-inj {y} {w} (Held.named H tw)) nx
shut-kept {w = w} {y = y} H tw lv-end nx rs₁ rs₂ m z mem =
  Held.shut-end H m rs₁ (rs₂ L.++ [ _ ]) (++-assoc rs₁ rs₂ _) z mem (∈-++⁺ʳ rs₂ (here refl)) cl-end (root-inj {y} {w} (Held.named H tw)) nx
