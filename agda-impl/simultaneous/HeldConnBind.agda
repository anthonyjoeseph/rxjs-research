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
open import Relation.Binary.PropositionalEquality using (sym; subst; trans)
open import denotation.Read using (Run)
import denotation.Read as Run

open import simultaneous.ElabUnsub using (ev-unsub)
open import simultaneous.HeldBase using (AShown; a-value; a-end; GapIn; Gap; Ann; Bound; EnvHeld; Fresh; OffSrc; module OffAt; IH; ih; fresh-adm; ev-undone; eh-u; eh-s; apart-at; ann-hot; ann-hot-end; under-root; SendsD)
open import simultaneous.HeldConnEv using (widen; conn-ev; placed-conn)
open import simultaneous.HeldRead using (ann-row; ann-end; module AnnConn; ann-just; ann-none; AnnEv)
open import simultaneous.HeldBase using (s₀; Src)
open import simultaneous.HeldBase using (SrcAbove; SrcOver; each-all; Reads; sbOf)
open import simultaneous.AnnHolds using (module Holds)
open import simultaneous.HeldRead using (Cn; ev-ann; ev-cn)
open import denotation.EmissionSet using (module Scan; map-skip; map-pin)
open import denotation.Laws.Worlds using (world-after)
open import simultaneous.HeldTrigger using (≺-part)
open import simultaneous.HeldRead using (ann-row-sb)
open import denotation.EmissionSet using (Silent; hush; held; Proper)
open import simultaneous.InvReads using (inv-evʳ; elab-reads)
open import denotation.Laws.Worlds using (InvD)
open import simultaneous.HeldBack using (ann-last; src-ann-end)
open import simultaneous.HeldComb using () renaming (run-row to run-row⁺)
open import simultaneous.HeldBase using (Rows; Outside; module Binds; Binders; FirstD)
open import simultaneous.HeldConnEv using (shows-ev)
open import simultaneous.Routed using (ExI; atI; pastI; nameOf)
open import simultaneous.Sends using (Sort; NoWrap; shape; ashape; Derives; d-same; d-end; w-in; OwnRow; own-in)
open import simultaneous.ConnSends using (sends-conn)
open import simultaneous.HeldBase using (Outer; OwnD; BEx; Clear; each-at; rt; End; end-hot)
open import simultaneous.Routed using (Sync; ex-exI)
open import Data.List.Membership.Propositional using (lose)
open import simultaneous.HeldBase using (Listed; UnlistedD; ann-after; ⊑-between; world-under)
open import denotation.Laws.Worlds using (nest-in)
open import denotation.Laws.Connect using () renaming (module Apart to CApart)
open import denotation.Laws.Worlds using (inside-⊑)
open import denotation.Position using (inside)
open import Data.Bool using (T)
open import Data.Unit using (⊤)
open import denotation.Laws.Worlds using (W⁼)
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
open import simultaneous.HeldBase using (root-inst)
open import simultaneous.Routed using (Carried; c-end; exI-ext; root-inj; cl-done; cl-end; cnt)
open import simultaneous.Routed using (Held)
open import simultaneous.ConnOwn using (own-conn; own-conn-h)
open import simultaneous.ReaderMoves using (off-world; sub≢ix; sub-up; reader-moves; reader-hop; Above; a-root; a-in; a-hot)
open import simultaneous.HeldBase using (HeldRow; OwnHD; Prior; row-sub)
open import Relation.Binary.PropositionalEquality using (subst₂)
open import denotation.Events using (<ᵖ-part)
open import simultaneous.Routed using (exI-root)
open import denotation.Laws.Worlds using (Real; real-last; real-init; world-after⁼; ⊑-snoc; ⊑-snoc⁺; ⊕-assoc)
open import denotation.Laws.Modulus using (≼-≺-≺)
open import denotation.Laws.Worlds using (join)
open import denotation.Laws.Worlds using (self; world-anc⁼) renaming (apart to w-apart)
open import simultaneous.HeldBase using (Leaves; Begins; KeptTo; Before; ShownBy; LateRow; binders; binder; before-up; late-up)
open import denotation.Laws.Modulus using (≼-trans)
open import simultaneous.Readings using (rootOf)
open import simultaneous.Horizon using (past-sub)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼)
open import denotation.EmissionSet using (_≼_)
open import Relation.Nullary.Decidable.Core using (¬¬-excluded-middle)
open import simultaneous.TimerClimb using (in-binders; outer-cmp; module Climb)
open import simultaneous.TimerFirst using (inst-name)
open import simultaneous.HeldReader using (sub-exI)
open import simultaneous.LastBegin using (kept-last)
open import simultaneous.ColdRuns using (run-order)
open import simultaneous.Counts using (shuts-carried) renaming (s-value to sh-value; s-done to sh-done)
open import simultaneous.Relations using (Met)
open import simultaneous.HeldBase using (lv-out; lv-end; sandwich; before-grow; BeforeB; ShownByB; LateRowB; Opened; ann-hot-vis)
open import simultaneous.OwnKit using (inst-root)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.Nat using (suc)
open import simultaneous.WorldInst using (w-map⁼)
open import simultaneous.ReaderMoves using (hop; Hop; h-root; h-in; h-hot)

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
shut-kept H tw (lv-out sh-value) nx rs₁ rs₂ m z mem =
  Held.shut H m rs₁ (rs₂ L.++ [ _ ]) (++-assoc rs₁ rs₂ _) z mem (∈-++⁺ʳ rs₂ (here refl)) (root-inj (Held.named H tw)) nx
shut-kept H tw (lv-out sh-done) nx rs₁ rs₂ m z mem =
  Held.shut-end H m rs₁ (rs₂ L.++ [ _ ]) (++-assoc rs₁ rs₂ _) z mem (∈-++⁺ʳ rs₂ (here refl)) cl-done (root-inj (Held.named H tw)) nx
shut-kept H tw lv-end nx rs₁ rs₂ m z mem =
  Held.shut-end H m rs₁ (rs₂ L.++ [ _ ]) (++-assoc rs₁ rs₂ _) z mem (∈-++⁺ʳ rs₂ (here refl)) cl-end (root-inj (Held.named H tw)) nx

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
    ; good = g ; undone = ev-undone m ρ s env (eh-u eh) ; unsub = ev-unsub m ρ s env (eh-s eh) ; ok = ok ; ep = ep ; under = λ i → i ; is = refl }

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

  open Binds eh using (BH; BR; bh-env; bind-inv)

  -- THE NEW BINDER'S ROWS LIE IN ITS OWN WORLD, joined only to the older
  -- binders' rows: its source reads no hot but theirs.
  nb-inv = inv-evʳ m (annotate (elab ρ s)) env U (λ n → ann-reads {n} {s = elab ρ s} (elab-reads n ρ s U (λ {X} j → bind-inv j)))
             (λ i u → u) (p ⊕ [ ix 1 ]) okB
    where
      U : ∀ {X} → X ∈ Δ → Set
      U i = InvD BH (lookup env i)
      okB : Ok BH (p ⊕ [ ix 1 ])
      okB = proj₁ (ok-step p ok) , λ hh w i → proj₂ (ok-step p ok) (bh-env hh) (w-map bh-env w) i

  nb-world : ∀ {y e} → Ann nb y e → W BH (p ⊕ [ ix 1 ]) y
  nb-world = InvAt.world nb-inv

  -- The new binder's rows lie past the body's subscription and all below it.
  ann-prior : ∀ {y e} → Ann nb y e → Prior (p ⊕ [ ix 0 ]) y
  ann-prior {y} a zs = ≺-≼-≺ {(p ⊕ [ ix 0 ]) ⊕ zs} {p ⊕ [ ix 1 ]} {y} lt (world-after⁼ (inW (nb-world a)) (InvAt.real nb-inv a))
    where
      lt : ((p ⊕ [ ix 0 ]) ⊕ zs) ≺ (p ⊕ [ ix 1 ])
      lt = subst (_≺ (p ⊕ [ ix 1 ])) (sym (⊕-assoc p [ ix 0 ] zs)) (Equivalence.from T-≡ (<ᵖ-part p zs [] refl))

  wd : ∀ {X} (i : X ∈ A ∷ Γ) {y e} → Ann (bd i) y e → W (Outside (A ∷ Γ) (λ j → Rows (bd j)) i) (Bound.at (bd i) ⊕ [ ix 1 ]) y
  wd (here refl) = nb-world
  wd (there i)   = EnvHeld.worlds eh i

  od : ∀ {X} (i : X ∈ A ∷ Γ) {h} → Outside (A ∷ Γ) (λ j → Rows (bd j)) i h → Hots (Bound.env (bd i)) h
  od (here refl) = bh-env
  od (there i)   = EnvHeld.outside eh i

  sends-nb : ∀ (S : Sort) → (∀ {Y} (j : Y ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → Sort.Fit S y (ashape e))
           → (∀ {y} s → NoWrap s → OwnRow (Binders Γ (λ j → Rows (EnvHeld.bound eh j))) p y → Sort.Fit S y s)
           → (∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
           → ∀ {y e} → Ann nb y e → Sort.Fit S y (ashape e)

  sn : ∀ {X} (i : X ∈ A ∷ Γ) (S : Sort)
     → (∀ {Y} (j : Y ∈ A ∷ Γ) → Outer i j → ∀ {y e} → Ann (bd j) y e → Sort.Fit S y (ashape e))
     → (∀ {y} s → NoWrap s → OwnRow (Outside (A ∷ Γ) (λ j → Rows (bd j)) i) (Bound.at (bd i)) y → Sort.Fit S y s)
     → (∀ {w y} → (∀ {h} → Outside (A ∷ Γ) (λ j → Rows (bd j)) i h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
     → ∀ {y e} → Ann (bd i) y e → Sort.Fit S y (ashape e)
  sn (here refl) S bo own cl = sends-nb S (λ j → bo (there j) tt) own cl
  sn (there i)   S bo own cl = EnvHeld.sends eh i S (λ j o → bo (there j) o) own cl

  eh′ : EnvHeld (ext ρ) (hot σ ∷ env) (p ∷ cs)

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

  -- THE NEW BINDER'S ROWS ARE OF EVERY SORT ITS SOURCE'S ARE: a row it
  -- wraps lies under its source row, derived from it, and no older
  -- binder's row lies strictly below a source row.
  src-fit : ∀ S → (∀ {Y} (j : Y ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → Sort.Fit S y (ashape e))
          → (∀ {y} s → NoWrap s → OwnRow (Binders Γ (λ j → Rows (EnvHeld.bound eh j))) p y → Sort.Fit S y s)
          → (∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
          → ∀ {y w e₀} → Src nb w e₀ → w ⊑ y → Sort.Fit S y (shape e₀)
  src-fit S bo own cl sw wy =
    Sort.down S (cl λ hb wh _ → src-above hb sw (⊑-refl _) wh)
      (IH.sends hs env cs g eh S (s₀ nb) ok₂ fr₂ ep₂ bo (λ s nw w′ → own s nw (own-in ps₀ w′)) cl sw) wy
    where
      ps₀ : W⁼ (λ _ → ⊥) p (s₀ nb)
      ps₀ = inW (step (inW (step here plain-ix)) plain-ix)

  sends-nb S bo own cl {e = skip}  a = Sort.fit-skip S
  sends-nb S bo own cl {e = pin _} a = Sort.fit-pin S
  sends-nb S bo own cl {e = out (r , me)} a with ann-row nb a
  ... | pre , w , e₀ , run , _ , rl , an = Sort.derive S (src-fit S bo own cl (proj₁ (run-row⁺ pre run)) rl) (ann-der an)
  sends-nb S bo own cl {e = end} a with ann-end nb a
  ... | w , rl , se = src-fit S bo own cl se rl

  nx′ : ∀ {w y} → w ⊑ y → Nl.¬ ExI (p ∷ cs) y → Nl.¬ ExI (s₀ nb ∷ cs) w
  nx′ {w} (zs , refl) nx (atI r) = nx (atI (trans (rootOf-ext w zs) (trans r (trans (rootOf-ext (p ⊕ [ ix 1 ]) [ ix 1 ]) (rootOf-ext p [ ix 1 ])))))
  nx′ (zs , refl) nx (pastI x) = nx (pastI (exI-ext zs x))

  -- A source row before another lies apart from it, the source being
  -- flat, so what the annotation puts below it lies before the other.
  down : ∀ {b w y e′ e₀} → Src nb b e′ → Src nb w e₀ → b ≺ w → w ⊑ y → (b ⊕ [ sub (AnnConn.sb nb) ]) ≺ y
  down {b} {w} {y} {e₀ = e₀} sb sw bw wy =
    ≺-≼-≺ {b ⊕ [ sub (AnnConn.sb nb) ]} {w} {y} (Equivalence.from T-≡ (<ᵖ-apart b w [ sub (AnnConn.sb nb) ] (Equivalence.to T-≡ bw) noext)) (⊑-≼ wy)
    where
      noext : ∀ ys → w ≡ b ⊕ ys → ⊥
      noext []       eq = ≺-irrefl {b} (subst (b ≺_) (trans eq (⊕-identityʳ b)) bw)
      noext (l ∷ ls) eq = InvAt.flat IS sb (subst (λ z → Src nb z e₀) eq sw)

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
                 → ∀ {yE} → Opened (bd (there j)) yE → instant b ≡ instant yE → instant yE ≡ cascade t ev′ l′
                 → Nl.¬ Nl.¬ Σ Pos λ w → Σ Routes λ r′ → AnnAt m ρ s env p w (out (r′ , just (instEmit (mark begin) n))) × w ≼ b × w ≺ yE × instant w ≡ instant b
  first-read-new j {b} {r} {n} a nx wt {yE} aE ib iE k with begin-of a
  ... | w , sw , wb =
    IH.first hs env cs g eh (s₀ nb) ok₂ fr₂ ep₂ sw (nx′ wb nx) j wt aE (trans (sym (instant-⊑ wb)) ib) iE λ (w′ , sw′ , w′w , w′E , iw′) →
    src-ann nb sw′ λ (r′ , ab) → pick w′w w′E sw′ ab iw′
    where
      off : ∀ {q e} → Src nb q e → Nl.¬ q ⊑ yE
      off sq (ys , eq) = proj₂ ok₂ (ann-hot-vis eh j (Opened.ann aE) (Opened.vis aE)) (InvAt.world IS sq) (⊑-inside (ys , eq))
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
                → ∀ {yE} → Opened (bd (here refl)) yE → instant b ≡ instant yE → instant yE ≡ cascade t ev′ l′
                → Nl.¬ Nl.¬ Σ Pos λ w → Σ Routes λ r′ → AnnAt m ρ s env p w (out (r′ , just (instEmit (mark begin) n))) × w ≼ b × w ≺ yE × instant w ≡ instant b
  first-own-new {b} {r} {n} a nx _ {yE} o ib _ k =
    [ (λ le → k (yf , Opened.rf o , subst (λ n′ → AnnAt m ρ s env p yf (out (Opened.rf o , just (instEmit (mark begin) n′)))) nE (Opened.first o)
                , le , Opened.before o , trans (Opened.same o) (sym ib)))
    , (λ lt → k (b , r , a , ≼-refl {b} , ≺-trans {b} {yf} {yE} lt (Opened.before o) , refl))
    ]′ (≼-or-≻ yf b)
    where
      yf = Opened.yf o
      nE : Opened.nf o ≡ n
      nE = trans (ann-name (Opened.first o)) (trans (inst-name {yf} {b} (trans (Opened.same o) (sym ib))) (sym (ann-name a)))

  -- AN OLDER BINDER HAS NO ROW IN THE NEW ONE'S TIMER INSTANT: it would
  -- lie, a hot row, inside the new binder's world.
  first-old : ∀ {X} (i : X ∈ Γ) {b r n} → Ann (EnvHeld.bound eh i) b (out (r , just (instEmit (mark begin) n))) → Nl.¬ ExI (p ∷ cs) b
            → ∀ {t ev′ l′} → W BH (p ⊕ [ ix 1 ]) (fired t ev′ ▸ l′)
            → ∀ {yE} → Opened nb yE → instant b ≡ instant yE → instant yE ≡ cascade t ev′ l′
            → Nl.¬ Nl.¬ Σ Pos λ w → Σ Routes λ r′ → Ann (EnvHeld.bound eh i) w (out (r′ , just (instEmit (mark begin) n))) × w ≼ b × w ≺ yE × instant w ≡ instant b
  first-old i {b} a nx w aE iy iE = ⊥-elim (proj₂ (ok-step p ok) (ann-hot eh i a) (w-map bh-env w) (⊑-inside (under-root b (trans iy iE))))

  fb : ∀ {X Y} (i : X ∈ A ∷ Γ) (J : Y ∈ A ∷ Γ) {b r n} → Ann (bd i) b (out (r , just (instEmit (mark begin) n))) → Nl.¬ ExI (p ∷ cs) b
     → ∀ {t ev′ l′} → W (Outside (A ∷ Γ) (λ j → Rows (bd j)) J) (Bound.at (bd J) ⊕ [ ix 1 ]) (fired t ev′ ▸ l′)
     → ∀ {yE} → Opened (bd J) yE → instant b ≡ instant yE → instant yE ≡ cascade t ev′ l′
     → Nl.¬ Nl.¬ Σ Pos λ w → Σ Routes λ r′ → Ann (bd i) w (out (r′ , just (instEmit (mark begin) n))) × w ≼ b × w ≺ yE × instant w ≡ instant b
  fb (here refl) (here refl) = first-own-new
  fb (here refl) (there j)   = first-read-new j
  fb (there i)   (here refl) = first-old i
  fb (there i)   (there J) a nx = EnvHeld.first eh i J a (λ x → nx (pastI x))

  -- NO LISTED SUBSCRIPTION LIES OVER A BINDER'S END outside its exempt
  -- instants: the new binder is exempt for all of them, and the connect's
  -- own subscription is clear of the older binders.
  clr : ∀ {c} → c ∈ p ∷ cs → ∀ {X} (i : X ∈ A ∷ Γ) {y} → Ann (bd i) y end → Sync c y → ExI (BEx (bd i)) y
  clr ci          (here refl) a sy = ex-exI (lose ci sy)
  clr (here refl) (there i)   a sy = ⊥-elim (each-at (proj₁ (proj₂ (proj₂ fr))) i a sy)
  clr (there ci)  (there i)   a sy = EnvHeld.clear eh ci i a sy

  -- A source row lies past the body's subscription and all below it.
  src-prior : ∀ {y e} → Src nb y e → Prior (p ⊕ [ ix 0 ]) y
  src-prior {y} sy zs = ≺-≼-≺ {(p ⊕ [ ix 0 ]) ⊕ zs} {s₀ nb} {y} lt (world-after⁼ (inW (InvAt.world IS sy)) (InvAt.real IS sy))
    where
      lt : ((p ⊕ [ ix 0 ]) ⊕ zs) ≺ s₀ nb
      lt = subst₂ _≺_ (sym (⊕-assoc p [ ix 0 ] zs)) (sym (⊕-assoc p [ ix 1 ] [ ix 1 ])) (Equivalence.from T-≡ (<ᵖ-part p zs [ ix 1 ] refl))

  -- THE NEW SOURCE'S ROWS LIE IN ITS WORLD, joined only to the older
  -- binders' rows.
  src-inv : InvAt BH (s₀ nb) (Src nb)
  src-inv = inv-evʳ m (elab ρ s) env U (λ n → elab-reads n ρ s U (λ {X} j → bind-inv j)) (λ i u → u) (s₀ nb) okS
    where
      U : ∀ {X} → X ∈ Δ → Set
      U i = InvD BH (lookup env i)
      okS : Ok BH (s₀ nb)
      okS = proj₁ ok₂ , λ hh w i → proj₂ ok₂ (bh-env hh) (w-map bh-env w) i

  swd : ∀ {X} (i : X ∈ A ∷ Γ) {y e} → Src (bd i) y e → W (Outside (A ∷ Γ) (λ j → Rows (bd j)) i) (s₀ (bd i)) y
  swd (here refl) = InvAt.world src-inv
  swd (there i)   = EnvHeld.src-worlds eh i

  -- Two source rows over one position are one: the source is flat.
  src-one : ∀ {a b h e e′} → Src nb a e → Src nb b e′ → a ⊑ h → b ⊑ h → a ≡ b
  src-one {a} {b} sa sb ah bh with ⊑-cmp a b ah bh
  ... | inj₁ ([] , eq)         = sym (trans eq (⊕-identityʳ a))
  ... | inj₁ ((_ ∷ _) , refl)  = ⊥-elim (InvAt.flat IS sa sb)
  ... | inj₂ ([] , eq)         = trans eq (⊕-identityʳ b)
  ... | inj₂ ((_ ∷ _) , refl)  = ⊥-elim (InvAt.flat IS sb sa)

  -- THE NEW BINDER'S ROW LIES PAST THE READING OF ITS SOURCE'S ROW over
  -- it: a shown row is that reading or below it, an end lies under the
  -- source's end, which is no shown row.
  own-above : ∀ {h e} → Proper (Ann nb) h e → SrcAbove nb h
  own-above {e = out _} pa {yb} sy yh with ann-row-sb nb (proj₁ pa)
  ... | pre , w , _ , run , _ , rl , _ with src-one sy (proj₁ (run-row⁺ pre run)) yh (⊑-trans ([ sub (AnnConn.sb nb) ] , refl) rl)
  ...   | refl = inj₁ rl
  own-above {e = end} pa {yb} sy yh with ann-end nb (proj₁ pa)
  ... | w , rl , se with src-one sy se yh rl
  ...   | refl with InvAt.func IS sy se
  ...     | ()
  own-above {e = skip}  pa = silent-above nb pa hush
  own-above {e = pin _} pa = silent-above nb pa held

  abv : ∀ {X Y} (i : X ∈ A ∷ Γ) (j : Y ∈ A ∷ Γ) {h} → Rows (bd j) h → SrcAbove (bd i) h
  abv (here refl) (here refl) (_ , pa) = own-above pa
  abv (here refl) (there j)   r sy yh  = ⊥-elim (proj₂ ok₂ (bh-env (binder Γ BR j r)) (InvAt.world IS sy) (⊑-inside yh))
  abv (there i)   (here refl) (_ , pa) =
    each-at (OffAt.above-world⁼ eh (OffAt.fresh-ext eh fr [ ix 1 ]) (λ k → ≺-trans {Bound.at (EnvHeld.bound eh k)} {p} {p ⊕ [ ix 1 ]} (OffAt.fresh-at eh fr k) (≺-ext p []))
              old-above (inW (nb-world (proj₁ pa)))) i
    where
      old-above : ∀ {h} → BH h → SrcOver eh h
      old-above = binders {P = SrcOver eh} Γ BR λ j r → each-all λ i′ {yb} {x} → EnvHeld.above eh i′ j r {yb} {x}
  abv (there i)   (there j)   = EnvHeld.above eh i j

  c≼p : ∀ {c} → c ∈ p ∷ cs → c ≼ p
  c≼p (here refl) = ≼-refl {p}
  c≼p {c} (there ci) = ≺→≼ {c} {p} (proj₁ (proj₂ fr) ci)

  -- A subscription the source sees as listed: an older one, or the
  -- connect's, under which no older binder's row lies.
  lst : ∀ {c} → c ∈ p ∷ cs → Listed eh (s₀ nb) c
  lst (here refl) = inj₂ (⊑-trans (⊑-snoc⁺ p) (⊑-snoc⁺ (p ⊕ [ ix 1 ])) , λ i a pc → OffAt.fresh-row eh fr i a pc)
  lst (there ci)  = inj₁ ci

  -- NO BINDER BEGINS UNDER A LISTED SUBSCRIPTION: the new binder's begin
  -- is its source's, which lies past every listed subscription or under
  -- one the source sees as listed.
  unl : ∀ {c} → c ∈ p ∷ cs → ∀ {X} (i : X ∈ A ∷ Γ) {y r n} → Ann (bd i) y (out (r , just (instEmit (mark begin) n))) → c ⊑ y → ⊥
  unl {c} ci (here refl) a cy with begin-of a
  ... | w , sw , wy with ⊑-cmp c w cy wy
  ...   | inj₁ cw = IH.unlisted hs env cs g eh (s₀ nb) ok₂ fr₂ ep₂ sw (lst ci) cw
  ...   | inj₂ wc = ≺-irrefl {p} (≺-≼-≺ {p} {w} {p}
                      (≺-trans {p} {p ⊕ [ ix 0 ]} {w} (≺-ext p []) (subst (_≺ w) (⊕-identityʳ (p ⊕ [ ix 0 ])) (src-prior sw [])))
                      (≼-trans {w} {c} {p} (⊑-≼ wc) (c≼p ci)))
  unl (here refl) (there i) a cy = OffAt.fresh-row eh fr i a cy
  unl (there ci)  (there i) a cy = EnvHeld.unlisted eh ci i a cy

  ins : ∀ {c} → c ∈ p ∷ cs → ∀ {X} (i : X ∈ A ∷ Γ) {y e} → Ann (bd i) y e → c ⊑ y → c ⊑ Bound.at (bd i)
  ins (here refl) (here refl) a cy = ⊑-refl p
  ins (here refl) (there i)   a cy = ⊥-elim (OffAt.fresh-row eh fr i a cy)
  ins (there ci)  (here refl) a cy = ⊑-between (proj₁ (proj₂ fr) ci) (ann-after nb a) cy
  ins (there ci)  (there i)   a cy = EnvHeld.within eh ci i a cy

  -- JOINED LATE BY THE CONNECT, JOINED LATE BY THE BODY, under the binders
  -- widened by the new one.
  shown-body : ∀ {s′ s″ w} → s′ ≼ s″ → ShownBy eh s′ w → ShownByB bd s″ w
  shown-body {s′} {s″} le (x , bx , xw) =
    x , inj₂ (binders Γ (LateRow eh s′) (λ j (a , ax , yb , r , ab , l , va , th) → binder Γ (λ i → LateRowB bd s″ (there i)) j (a , ax , yb , r , ab , ≼-trans {yb} {s′} {s″} l le , va , th)) bx) , xw

  before-body : ∀ {s′ s″ h w} → s′ ≼ s″ → Before eh s′ h w → BeforeB bd s″ h w
  before-body le (inj₁ lt) = inj₁ lt
  before-body {s′} {s″} {w = w} le (inj₂ sb) = inj₂ (shown-body {s′} {s″} {w} le sb)

  -- An older binder's exempt instants are the connect's.
  old-ex : ∀ {X} (K : X ∈ Γ) {y} → ExI (BEx (EnvHeld.bound eh K)) y → ExI (p ∷ cs) y
  old-ex K x = pastI (sub-exI (Bound.under (EnvHeld.bound eh K)) x)

  rsp : rootOf (s₀ nb) ≡ rootOf p
  rsp = trans (rootOf-ext (p ⊕ [ ix 1 ]) [ ix 1 ]) (rootOf-ext p [ ix 1 ])

  p-s₀ : p ⊑ s₀ nb
  p-s₀ = ⊑-trans {p} (⊑-snoc⁺ p) (⊑-snoc⁺ (p ⊕ [ ix 1 ]))

  -- AN OLDER BINDER'S END JOINED BELOW A SOURCE ROW LIES AT OR ABOVE IT:
  -- the end is hot, and no hot lies at or below a row of the source's world.
  end-under : ∀ {Z} (K : Z ∈ Γ) {h l y g₀ e} → Ann (EnvHeld.bound eh K) h end → (h ⊕ [ l ]) ⊑ y → g₀ ⊑ y → Src nb g₀ e → h ⊑ g₀
  end-under K {h} {l} {g₀ = g₀} aK hy gy sg =
    [ ⊑-trans {h} (⊑-snoc⁺ h)
    , (λ gl → [ (λ gh → ⊥-elim (proj₂ ok₂ (ann-hot-end eh K aK) (InvAt.world IS sg) (⊑-inside gh)))
              , (λ eq → subst (h ⊑_) (sym eq) (⊑-snoc⁺ h)) ]′ (⊑-snoc h gl)) ]′
    (⊑-cmp (h ⊕ [ l ]) g₀ hy gy)

  -- A SOURCE ROW IN AN EXEMPT INSTANT IS IN THE CONNECT'S: a listed
  -- subscription lies before the connect's, and the row past it.
  near-root : ∀ {g₀ e} → Src nb g₀ e → ExI (s₀ nb ∷ cs) g₀ → rootOf g₀ ≡ rootOf (s₀ nb)
  near-root sg (atI r) = r
  near-root {g₀} sg (pastI x) = trans (go (proj₁ (proj₂ fr)) x) (sym rsp)
    where
      pg : p ≺ g₀
      pg = ≺-trans {p} {p ⊕ [ ix 0 ]} {g₀} (≺-ext p []) (subst (_≺ g₀) (⊕-identityʳ (p ⊕ [ ix 0 ])) (src-prior sg []))
      go : ∀ {cs′} → (∀ {c} → c ∈ cs′ → c ≺ p) → ExI cs′ g₀ → rootOf g₀ ≡ rootOf p
      go f (atI {c} r) = trans r (sym (root-inst {p} {c} (sandwich {c} {p} {g₀} (f (here refl)) pg (inst-root {g₀} {c} r))))
      go f (pastI x′)  = go (λ ci → f (there ci)) x′

  -- IN ANOTHER INSTANT THAN ITS SOURCE'S EXEMPT ONES, the source's leaving
  -- row follows the begin its count reads, whose instant's first begin
  -- the timer under the end gave it ahead of the end.
  owned-far : ∀ {Z} (K : Z ∈ Γ) {h l y g₀ e} → Ann (EnvHeld.bound eh K) h end → (h ⊕ [ l ]) ⊑ y → g₀ ⊑ y → Src nb g₀ e → Leaves e
            → Nl.¬ ExI (s₀ nb ∷ cs) g₀
            → Nl.¬ Nl.¬ Σ Pos λ yb → Src nb yb (out (instEmit (mark begin) (nameOf g₀))) × yb ≺ g₀
                × BeforeB bd p h yb × KeptTo (Src nb) yb g₀ e
  owned-far K {h} {g₀ = g₀} {e} aK hy gy sg lv nx₀ κ =
    Holds.leaf-run nb sg lv λ (pr , run) → at pr run (Held.covered H run pr [] refl (lv-carried lv) (λ x → nx₀ (ex-exI x)))
    where
      H = Bound.held nb
      hg = end-under K aK hy gy sg
      from : ∀ {b} → Src nb b (out (instEmit (mark begin) (nameOf g₀))) → b ≺ g₀ → ⊥
      from {b} sb bg =
        Climb.under-timer eh K aK (λ x → nx₀ (pastI (exI-root (sym (rt hg)) x))) λ (_ , J , r , rh , o , _ , _ , _ , wt , ir) →
        IH.first hs env cs g eh (s₀ nb) ok₂ fr₂ ep₂ sb (λ x → nx₀ (exI-root rb x)) J wt o
          (inst-root (trans rb (trans (rt hg) (rt rh)))) ir λ (w , sw , wb , wr , _) →
        κ (w , sw , ≼-≺-≺ {w} {b} {g₀} wb bg , inj₁ (≺-≼-≺ {w} {r} {h} wr (⊑-≼ rh)) , shut-kept H sw lv nx₀)
        where
          rb : rootOf b ≡ rootOf g₀
          rb = sym (root-inj (Held.named H sb))
      at : ∀ pr → Met (Src nb) (pr L.++ [ (g₀ , e) ]) → Σ ℕ (λ k → cnt pr ≡ (nameOf g₀ , suc k)) → ⊥
      at pr run (_ , c) with kept-last (λ x _ x′ _ → InvAt.func IS x x′) run c
      ... | _ , mem , _ = from (proj₁ (run-row∈ run (∈-++⁺ˡ mem))) (run-order pr run mem (here refl))

  -- THE NEW BINDER'S SOURCE OWNS ITS LEAVING ROWS UNDER A ROW OF IT JOINED
  -- TO AN OLDER BINDER'S END.  Outside the connect's instant, as above;
  -- in it, the new binder is exempt, and for an older one the source's
  -- reader hops from the end to a hot it joins: the end itself, owned as
  -- the source owns its instant, or a row of a binder bound inside the
  -- end's, owned by that binder's source.
  owned-new : ∀ {Y Z} (Js : Y ∈ A ∷ Γ) (K : Z ∈ Γ) {h} → Ann (EnvHeld.bound eh K) h end
            → (∀ {c} → c ∈ p ∷ cs → c ⊑ h → ExI (BEx (bd Js)) h)
            → ((∀ {y} → ExI (BEx (EnvHeld.bound eh K)) y → ExI (BEx (bd Js)) y)
               ⊎ (∀ {w} → w ⊑ h → Src (EnvHeld.bound eh K) w end
                  → Nl.¬ Nl.¬ Σ Pos λ yb → Src (EnvHeld.bound eh K) yb (out (instEmit (mark begin) (nameOf w))) × yb ≺ w
                      × KeptTo (Src (EnvHeld.bound eh K)) yb w end))
            → ∀ {y ey l} → Ann nb y ey → (h ⊕ [ l ]) ⊑ y → Nl.¬ ExI (BEx (bd Js)) y → (∀ {c} → c ∈ p ∷ cs → c ⊑ y → c ⊑ h)
            → ∀ {g e} → g ⊑ y → Src nb g e → Leaves e
            → Nl.¬ Nl.¬ Σ Pos λ yb → Src nb yb (out (instEmit (mark begin) (nameOf g))) × yb ≺ g
                × BeforeB bd p h yb × KeptTo (Src nb) yb g e
  owned-new (here refl) K aK cl alt a hy nx ch {g = g₀} gy sg lv κ =
    ¬¬-excluded-middle {A = ExI (s₀ nb ∷ cs) g₀} λ where
      (Nl.no nx₀) → owned-far K aK hy gy sg lv nx₀ κ
      (Nl.yes x)  → nx (atI (trans (rt gy) (trans (near-root sg x) rsp)))
  owned-new (there Js) K {h} aK cl alt {y} a hy nx ch {g = g₀} {e} gy sg lv κ =
    ¬¬-excluded-middle {A = ExI (s₀ nb ∷ cs) g₀} λ where
      (Nl.no nx₀) → owned-far K aK hy gy sg lv nx₀ κ
      (Nl.yes x)  → go (near-root sg x) (hop (inW (InvAt.world src-inv sg)) (end-under K aK hy gy sg))
    where
      E : End eh Js h
      E = record { K = K ; ends = aK ; clear = λ ci c⊑ → cl (there ci) c⊑ ; via = alt }
      nx₀ : Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) g₀
      nx₀ x = nx (exI-root (sym (rt gy)) x)
      done : Begins eh (s₀ nb) (Src nb) g₀ e h → ⊥
      done (yb , sb , lb , bf , kt) =
        κ (yb , sb , lb , before-body {p} {p} {h} {yb} (≼-refl {p}) (before-up eh {Hots env} {p} {s₀ nb} 1 (λ q → q) (proj₂ ok) (⊑-snoc⁺ (p ⊕ [ ix 1 ])) bf) , kt)
      go : rootOf g₀ ≡ rootOf (s₀ nb) → Hop BH (s₀ nb) h g₀ → ⊥
      go _ (h-root _ sg₀) = OffAt.fresh-row eh fr K aK (ch (here refl) (⊑-trans {p} (⊑-trans {p} p-s₀ sg₀) gy))
      go _ (h-in v) = proj₂ ok₂ (ann-hot-end eh K aK) (w-map bh-env v) (⊑-inside (⊑-refl h))
      go rgs (h-hot {e = e₁} bg v lt ([] , eq) jx) =
        IH.own hs env cs g eh (s₀ nb) ok₂ fr₂ ep₂ Js E (w-map⁼ bh-env v) (subst (e₁ ≺_) g≡ lt) (subst (λ z → (z ⊕ [ sub e₁ ]) ⊑ g₀) g≡ jx) rgs lv sg nx₀ done
        where g≡ = trans eq (⊕-identityʳ h)
      go rgs (h-hot {g′} bg v lt (l′ ∷ zs , eq) jx) with in-binders Γ BR bg
      ... | _ , i , ri with outer-cmp i K
      ...   | inj₂ (inj₂ sm) = Climb.same-flat eh i K sm aK eq ri
      ...   | inj₂ (inj₁ o)  = Climb.newer-flat eh i K o aK eq ri
      ...   | inj₁ o         = IH.own-held hs env cs g eh (s₀ nb) ok₂ fr₂ ep₂ Js E hr (w-map⁼ bh-env v) lt jx rgs lv sg nx₀ done
        where
          g′y : g′ ⊑ y
          g′y = ⊑-trans {g′} (⊑-snoc⁺ g′) (⊑-trans jx gy)
          under : (h ⊕ [ l′ ]) ⊑ g′
          under = zs , trans eq (sym (⊕-assoc h [ l′ ] zs))
          ch′ : ∀ {c} → c ∈ cs → c ⊑ g′ → c ⊑ h
          ch′ ci cg = ch (there ci) (⊑-trans cg g′y)
          ati = Bound.at (EnvHeld.bound eh i)
          hr : HeldRow eh (s₀ nb) h
          hr = record
            { k = i ; g = g′ ; row = proj₂ ri ; g-hot = bh-env bg ; l₀ = l′ ; under = under ; clear = ch′
            ; owns = λ gl sg′ lv′ κ′ →
                EnvHeld.owned eh i Js K o aK (λ ci c⊑ → cl (there ci) c⊑) alt (proj₁ (proj₂ ri)) under
                  (λ x → nx (exI-root (sym (rt g′y)) x)) ch′ gl sg′ lv′ λ (yb , sb , lb , bf , kt) →
                κ′ (yb , sb , lb , before-grow eh {s₀ nb} {ati} (≼-trans {ati} {p} {s₀ nb} (≺→≼ {ati} {p} (OffAt.fresh-at eh fr i)) (⊑-≼ {p} {s₀ nb} p-s₀)) bf , kt) }

  -- AN OLDER BINDER'S SOURCE OWNS AS IT DID, an end of the new binder
  -- standing for none: an older binder's end is exempt for that binder
  -- wherever the connect's outer bursts lie over it.
  ow : ∀ {X Y Z} (i : X ∈ A ∷ Γ) (Js : Y ∈ A ∷ Γ) (K : Z ∈ A ∷ Γ) → Outer i K → ∀ {h} → Ann (bd K) h end
     → (∀ {c} → c ∈ p ∷ cs → c ⊑ h → ExI (BEx (bd Js)) h)
     → ((∀ {y} → ExI (BEx (bd K)) y → ExI (BEx (bd Js)) y)
        ⊎ (∀ {w} → w ⊑ h → Src (bd K) w end
           → Nl.¬ Nl.¬ Σ Pos λ yb → Src (bd K) yb (out (instEmit (mark begin) (nameOf w))) × yb ≺ w × KeptTo (Src (bd K)) yb w end))
     → ∀ {y ey l} → Ann (bd i) y ey → (h ⊕ [ l ]) ⊑ y → Nl.¬ ExI (BEx (bd Js)) y → (∀ {c} → c ∈ p ∷ cs → c ⊑ y → c ⊑ h)
     → ∀ {g e} → g ⊑ y → Src (bd i) g e → Leaves e
     → Nl.¬ Nl.¬ Σ Pos λ yb → Src (bd i) yb (out (instEmit (mark begin) (nameOf g))) × yb ≺ g
         × BeforeB bd (Bound.at (bd i)) h yb × KeptTo (Src (bd i)) yb g e
  ow (here refl) _ (here refl) ()
  ow (there _) _ (here refl) ()
  ow (here refl) Js (there K) _ = owned-new Js K
  ow (there i) (there Js) (there K) o aK cl alt a hy nx ch gy sg lv κ =
    EnvHeld.owned eh i Js K o aK (λ ci → cl (there ci)) alt a hy nx (λ ci → ch (there ci)) gy sg lv λ (yb , sb , lt , bf , kt) →
      κ (yb , sb , lt , before-body {Bound.at (EnvHeld.bound eh i)} {Bound.at (EnvHeld.bound eh i)} (≼-refl {Bound.at (EnvHeld.bound eh i)}) bf , kt)
  ow (there i) (here refl) (there K) o aK cl alt a hy nx ch gy sg lv κ =
    EnvHeld.owned eh i K K o aK (λ ci ck → EnvHeld.clear eh ci K aK (⊑-inside ck , rt ck)) (inj₁ (λ x → x)) a hy (λ x → nx (old-ex K x))
      (λ ci → ch (there ci)) gy sg lv λ (yb , sb , lt , bf , kt) →
      κ (yb , sb , lt , before-body {Bound.at (EnvHeld.bound eh i)} {Bound.at (EnvHeld.bound eh i)} (≼-refl {Bound.at (EnvHeld.bound eh i)}) bf , kt)

  eh′ = record { bound = bd ; apart = ap ; worlds = wd ; outside = od ; src-worlds = swd ; above = abv ; sends = sn ; first = fb ; clear = clr
               ; unlisted = unl ; within = ins ; owned = ow }

  frb : Fresh eh (p ⊕ [ ix 0 ])
  frb = Adm.bare ad fr (λ ())

  -- The body's subscription lies over no row of the source's world.
  body-src : ∀ {y} → Ann nb y end → T (inside (p ⊕ [ ix 0 ]) y) → ⊥
  body-src a iy = CApart.body-leads {⊤} {Hots env} (λ _ _ → ⊥) p ok (λ ()) here (inW (w-map bh-env (nb-world a))) (inside-⊑ _ _ iy)

  cl₀ : Clear eh′ (p ⊕ [ ix 0 ])
  cl₀ = (λ {_} a (iy , _) → ⊥-elim (body-src a iy)) , proj₁ (proj₂ (proj₂ frb))

  -- The body lies off every source's world: the new source's world
  -- descends from its subscription, the body's sibling, and the older
  -- ones' from subscriptions before the connect's.
  off₀ : OffSrc eh′ (p ⊕ [ ix 0 ])
  off₀ = ((λ w → w-apart (proj₁ ok) self (world-anc⁼ w)) , proj₁ (proj₂ (proj₂ (proj₂ frb))))
       , (src-body , proj₂ (proj₂ (proj₂ (proj₂ frb))))
    where
      src-body : SrcAbove nb (p ⊕ [ ix 0 ])
      src-body sy yh = ⊥-elim (≺-irrefl {p ⊕ [ ix 0 ]} (≺-≼-≺ {p ⊕ [ ix 0 ]} {_} {p ⊕ [ ix 0 ]}
                         (subst (_≺ _) (⊕-identityʳ (p ⊕ [ ix 0 ])) (src-prior sy [])) (⊑-≼ yh)))

  fr′ : Fresh eh′ (p ⊕ [ ix 0 ])
  fr′ = (body-fresh m ρ s env g p ok , proj₁ frb)
      , (λ { (here refl) → ≺-ext p L.[] ; (there ci) → proj₁ (proj₂ frb) ci })
      , cl₀ , off₀

  -- JOINED LATE BY THE BODY, JOINED LATE BY THE CONNECT: never the new
  -- binder, begun past the body's subscription; an older one begun at or
  -- before the body's subscription, at or before the connect's.
  body-before : ∀ {h w} → Before eh′ (p ⊕ [ ix 0 ]) h w → Before eh p h w
  body-before (inj₁ lt) = inj₁ lt
  body-before (inj₂ (x , inj₁ (a , ax , yb , r , ab , l , va , _) , xw)) = ⊥-elim (l (subst (_≺ yb) (⊕-identityʳ (p ⊕ [ ix 0 ])) (ann-prior ab [])))
  body-before (inj₂ (x , inj₂ bx , xw)) =
    inj₂ (x , binders Γ (λ i → LateRow eh′ (p ⊕ [ ix 0 ]) (there i))
                (λ j (a , ax , yb , r , ab , l , va , th) → binder Γ (LateRow eh p) j (a , ax , yb , r , ab , late-up 0 (⊑-refl _) (proj₂ ok) (ann-hot eh j ab) l , va , th)) bx , xw)

  -- A held row, an older binder's under the body's binders.
  row-body : ∀ {h} → HeldRow eh p h → HeldRow eh′ (p ⊕ [ ix 0 ]) h
  row-body {h} hr = record
    { k = there (HeldRow.k r) ; g = HeldRow.g r ; row = HeldRow.row r ; g-hot = inj₂ (HeldRow.g-hot r) ; l₀ = HeldRow.l₀ r
    ; under = HeldRow.under r ; clear = cl
    ; owns = λ {g₀} {e} gl sg lv k → HeldRow.owns r {g₀} {e} gl sg lv λ (yb , a , c , d , t) → k (yb , a , c , before-body {p ⊕ [ ix 0 ]} {p ⊕ [ ix 0 ]} {h} {yb} (≼-refl {p ⊕ [ ix 0 ]}) d , t) }
    where
      r = row-sub [ ix 0 ] hr
      -- The connect's own subscription lies over no binder row.
      cl : ∀ {c} → c ∈ p ∷ cs → c ⊑ HeldRow.g r → c ⊑ h
      cl (here refl) pg = ⊥-elim (OffAt.fresh-row eh fr (HeldRow.k hr) (proj₁ (HeldRow.row hr)) pg)
      cl (there ci)  cg = HeldRow.clear hr ci cg

  -- An older binder's end under the body's binders: the connect's own
  -- subscription lies over no binder's end.
  end-body : ∀ {Y} {Js : Y ∈ Γ} {h} → End eh Js h → End eh′ (there Js) h
  end-body {Js = Js} {h} E = record { K = there (End.K E) ; ends = End.ends E ; clear = cl ; via = End.via E }
    where
      cl : ∀ {c} → c ∈ p ∷ cs → c ⊑ h → ExI (BEx (EnvHeld.bound eh′ (there Js))) h
      cl (here refl) ch = ⊥-elim (each-at (proj₁ (proj₂ (proj₂ fr))) (End.K E) (End.ends E) (⊑-inside ch , rt ch))
      cl (there ci)  ch = End.clear E ci ch

  -- THE BODY OWNS A JOIN ABOVE ITS ROW of a hot row `top` an older
  -- binder's end `h` lies under: its reader holds the join in its own
  -- world (`IN`), or hops to a row of the new binder at or above it.  Then
  -- that row, held below the end, is owned by the source (`SO`), each of
  -- whose rows below it lies at or above the join.
  module Join {B} (b : Obs Timeline (A ∷ Γ) B) (hb : ∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE (A ∷ Γ) → X ∈ Δ′) → IH m ρ′ b)
              (Lw : Lawful σ) (ok₀ : Ok (Hots env ∪ʰ σ) (p ⊕ [ ix 0 ])) (ep₀ : Early (p ⊕ [ ix 0 ])) where

    Body : EmissionSet (IE B)
    Body = enter (ev m (elab (ext ρ) b) (hot σ ∷ env)) (p ⊕ [ ix 0 ])

    I = inv-ev m (elab (ext ρ) b) (hot σ ∷ env) (good-cons Lw g) (p ⊕ [ ix 0 ]) ok₀

    join-own : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h
             → ∀ {top e₁} → Hots env top → W⁼ (Hots env) p e₁ → e₁ ≺ top
             → ∀ {l₀} → (h ⊕ [ l₀ ]) ⊑ (top ⊕ [ sub e₁ ]) → (∀ {c} → c ∈ cs → c ⊑ top → c ⊑ h) → Nl.¬ p ⊑ top
             → ∀ {y e} → (top ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf p → Leaves e → Body y e → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
             → (∀ {g₀ e′} → (top ⊕ [ sub e₁ ]) ⊑ g₀ → W⁼ (Hots env) (s₀ nb) e₁ → rootOf g₀ ≡ rootOf (s₀ nb) → Leaves e′ → Src nb g₀ e′
                 → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) g₀ → Nl.¬ Nl.¬ Begins eh (s₀ nb) (Src nb) g₀ e′ h)
             → (W⁼ (Hots (hot σ ∷ env)) (p ⊕ [ ix 0 ]) e₁ → Nl.¬ Nl.¬ Begins eh′ (p ⊕ [ ix 0 ]) Body y e h)
             → Nl.¬ Nl.¬ Begins eh p Body y e h
    join-own Js {h} E {top} {e₁} th w lt {l₀} an ct npt {y} {e} hy ry lv xy nx SO IN κ =
      go (reader-hop (inW (InvAt.world I xy)) hy) λ (yb , a , c , d , t) → κ (yb , a , c , body-before d , t)
      where
        nh : ∀ {h′} → Hots env h′ → (top ⊕ [ sub e₁ ]) ⊑ h′ → ⊥
        nh hv le = proj₂ ok hv (join (inj₁ th) w lt) (⊑-inside le)
        go : Above (Hots (hot σ ∷ env)) (p ⊕ [ ix 0 ]) top e₁ y → Nl.¬ Nl.¬ Begins eh′ (p ⊕ [ ix 0 ]) Body y e h
        go (a-root r) _ = off-world (proj₁ ok) w lt (sub-up top p r sub≢ix)
        go (a-in w′) = IN w′
        go (a-hot (inj₂ hv) _ _ r _) _ = nh hv r
        go (a-hot {g′} {e₂} (inj₁ (e′ , σr)) v lt′ r jx) =
          IH.own-held (hb _) _ (p ∷ cs) (good-cons Lw g) eh′ (p ⊕ [ ix 0 ]) ok₀ fr′ ep₀ (there Js) (end-body E) hr v lt′ jx
            (trans ry (sym (rootOf-ext p [ ix 0 ]))) lv xy nx
          where
            owns : ∀ {g₀ e″} → g₀ ⊑ g′ → Src nb g₀ e″ → Leaves e″
                 → Nl.¬ Nl.¬ ((Σ Pos λ yb → Src nb yb (out (instEmit (mark begin) (nameOf g₀))) × yb ≺ g₀ × Before eh′ (p ⊕ [ ix 0 ]) h yb
                               × KeptTo (Src nb) yb g₀ e″))
            owns {g₀} gl sg lv₀ k = SO jg w₁ r₀ lv₀ sg nx₀ λ (yb , a , c , d , f) →
              k (yb , a , c , before-body {p} {p ⊕ [ ix 0 ]} {h} {yb} (⊑-≼ {p} ([ ix 0 ] , refl)) (before-up eh {Hots env} {p} {s₀ nb} 1 (λ q → q) (proj₂ ok) (⊑-snoc⁺ (p ⊕ [ ix 1 ])) d) , f)
              where
                jg : (top ⊕ [ sub e₁ ]) ⊑ g₀
                jg = [ (λ le → le)
                     , (λ ge → [ (λ gt → ⊥-elim (proj₂ ok₂ th (InvAt.world IS sg) (⊑-inside gt)))
                               , (λ eq → subst ((top ⊕ [ sub e₁ ]) ⊑_) (sym eq) (⊑-refl _)) ]′ (⊑-snoc top ge)) ]′
                     (⊑-cmp (top ⊕ [ sub e₁ ]) g₀ r gl)
                w₁ : W⁼ (Hots env) (s₀ nb) e₁
                w₁ = [ (λ r′ → ⊥-elim (off-world (proj₁ ok) w lt (sub-up top p (sub-up top (p ⊕ [ ix 1 ]) r′ sub≢ix) sub≢ix))) , (λ w″ → w″) ]′
                       (reader-moves (inW (InvAt.world IS sg)) jg nh)
                r₀ : rootOf g₀ ≡ rootOf (s₀ nb)
                r₀ = trans (rt jg) (trans (sym (rt hy)) (trans ry (sym (trans (rootOf-ext (p ⊕ [ ix 1 ]) [ ix 1 ]) (rootOf-ext p [ ix 1 ])))))
                nx₀ : Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) g₀
                nx₀ x = nx (exI-root (trans (rt jg) (sym (rt hy))) x)
            Z : Pos
            Z = top ⊕ [ sub e₁ ]
            re : Real e₁
            re = real-last top (real-init Z (proj₁ hy) (subst Real (proj₂ hy) (InvAt.real I xy)))
            -- A listed subscription, before the connect's, lies off the join.
            past : ∀ {c} → c ∈ cs → Z ⊑ c → ⊥
            past {c} ci Zc = ≺-irrefl {c} (≺-trans {c} {p} {c} (proj₁ (proj₂ fr) ci)
              (≼-≺-≺ {p} {e₁} {c} (world-after⁼ w re) (≺-trans {e₁} {top} {c} lt (≺-≼-≺ {top} {Z} {c} (≺-ext top []) (⊑-≼ Zc)))))
            -- The connect's subscription lies over no row of the join; an
            -- older listed one over the join's row lies over the hot.
            cl′ : ∀ {c} → c ∈ p ∷ cs → c ⊑ g′ → c ⊑ h
            cl′ (here refl) pg = ⊥-elim ([ (λ pZ → [ npt , (λ eq → off-world (proj₁ ok) w lt (subst (Z ⊑_) (sym eq) (⊑-refl Z))) ]′ (⊑-snoc top pZ))
                                         , off-world (proj₁ ok) w lt ]′ (⊑-cmp p Z pg r))
            cl′ (there ci) cg = [ (λ cZ → [ ct ci , (λ eq → ⊥-elim (past ci (subst (Z ⊑_) (sym eq) (⊑-refl Z)))) ]′ (⊑-snoc top cZ))
                                , (λ Zc → ⊥-elim (past ci Zc)) ]′ (⊑-cmp _ Z cg r)
            hr : HeldRow eh′ (p ⊕ [ ix 0 ]) h
            hr = record
              { k = here refl ; g = g′ ; row = σr ; g-hot = inj₁ (e′ , σr) ; l₀ = l₀ ; under = ⊑-trans an r
              ; clear = cl′ ; owns = owns }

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
    up {w} wy xw = [ (λ lt → ConnRun.lift S F Is IF p ok sh (Connecting.body xb , rr) tt xw lt) , (λ { refl → Connecting.body xb , rr }) ]′ (≼-split {w} {y} wy)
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
    up {w} wy xw = [ (λ lt → ConnRun.lift S F Is IF p ok sh (Connecting.body xb , rr) tt xw lt) , (λ { refl → Connecting.body xb , rr }) ]′ (≼-split {w} {y} wy)

-- A CONNECT'S BEGIN IS ITS BODY'S, under the binders widened by the new
-- one: a listed subscription stays listed, and one under the connect's
-- with no older binder row under it lies over the body's world only
-- through the connect's own, which the body lists.
module UnlConn (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
               (hs : IH m ρ s) (hb : ∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE (A ∷ Γ) → X ∈ Δ′) → IH m ρ′ b)
               (env : DenEnv Δ) (cs : List Pos) (g : GoodEnv env) (eh : EnvHeld ρ env cs)
               (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p) where
  open ConnBind m ρ s hs env cs g eh p ok fr ep
  open Binds eh using (BR)
  open Binds eh′ using () renaming (BH to BH′; bh-env to bh-env′; bind-inv to bind-inv′)

  unl-body : (Lw : Lawful σ) (ok₀ : Ok (Hots (hot σ ∷ env)) (p ⊕ [ ix 0 ])) (ep₀ : Early (p ⊕ [ ix 0 ]))
           → ∀ {y n} → enter (ev m (elab (ext ρ) b) (hot σ ∷ env)) (p ⊕ [ ix 0 ]) y (out (instEmit (mark begin) n))
           → ∀ {c} → Listed eh p c → c ⊑ y → ⊥
  unl-body Lw ok₀ ep₀ xb (inj₁ ci) cy = IH.unlisted (hb _) _ (p ∷ cs) (good-cons Lw g) eh′ (p ⊕ [ ix 0 ]) ok₀ fr′ ep₀ xb (inj₁ (there ci)) cy
  unl-body Lw ok₀ ep₀ {y} xb {c} (inj₂ (cp , none)) cy =
    IH.unlisted (hb _) _ (p ∷ cs) (good-cons Lw g) eh′ (p ⊕ [ ix 0 ]) ok₀ fr′ ep₀ xb (inj₁ (here refl))
      (world-under (proj₁ ok) cp under-p (nest-in (step here plain-ix) (inW (InvAt.world binv xb))) cy)
    where
      okB : Ok BH′ (p ⊕ [ ix 0 ])
      okB = proj₁ ok₀ , λ hh w i → proj₂ ok₀ (bh-env′ hh) (w-map bh-env′ w) i
      U : ∀ {X} → X ∈ AIE A ∷ Δ → Set
      U i = InvD BH′ (lookup (hot σ ∷ env) i)
      binv = inv-evʳ m (elab (ext ρ) b) (hot σ ∷ env) U (λ n → elab-reads n (ext ρ) b U (λ {X} j → bind-inv′ j)) (λ i u → u) (p ⊕ [ ix 0 ]) okB
      off : ∀ {h} → Binders Γ BR h → Nl.¬ c ⊑ h
      off = binders {P = λ h → Nl.¬ c ⊑ h} Γ BR (λ j r → none j (proj₁ (proj₂ r)))
      under-p : ∀ {h} → BH′ h → c ⊑ h → p ⊑ h
      under-p (inj₁ (_ , pa)) ch = ⊑-trans (⊑-snoc⁺ p)
        (world-under (proj₁ (ok-step p ok)) (⊑-trans cp (⊑-snoc⁺ p)) (λ r ch′ → ⊥-elim (off r ch′)) (nb-world (proj₁ pa)) ch)
      under-p (inj₂ r) ch = ⊥-elim (off r ch)

unlisted-connect : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
                 → IH m ρ s → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE (A ∷ Γ) → X ∈ Δ′) → IH m ρ′ b)
                 → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → UnlistedD eh (ev m (elab ρ (connect s b)) env)
unlisted-connect nothing ρ s b hs hb env cs g eh p ok fr ep (Connecting.body xb , _) =
  UnlConn.unl-body nothing ρ s b hs hb env cs g eh p ok fr ep L ok₀ (early-inst [ ix 0 ] ep) xb
  where
    S = ⟦ annotate (elab ρ s) ⟧ env
    F : _ → _
    F h = ⟦ elab (ext ρ) b ⟧ (h ∷ env)
    Is = inv-⟦⟧ (annotate (elab ρ s)) env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (F (hot t))
    IF L′ = inv-⟦⟧ (elab (ext ρ) b) (hot _ ∷ env) (good-cons L′ g)
    L = src-lawful {s = S} {F = F} Is IF p ok
    ok₀ = body-ok {s = S} {F = F} Is IF p ok
unlisted-connect (just n) ρ s b hs hb env cs g eh p ok fr ep (Connecting.body xb , _) =
  UnlConn.unl-body (just n) ρ s b hs hb env cs g eh p ok fr ep L ok₀ (early-inst [ ix 0 ] ep) xb
  where
    S = approx n (annotate (elab ρ s)) env
    F : _ → _
    F h = approx n (elab (ext ρ) b) (h ∷ env)
    Is = inv-approx n (annotate (elab ρ s)) env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (F (hot t))
    IF L′ = inv-approx n (elab (ext ρ) b) (hot _ ∷ env) (good-cons L′ g)
    L = src-lawful {s = S} {F = F} Is IF p ok
    ok₀ = body-ok {s = S} {F = F} Is IF p ok

-- A CONNECT SENDS ROWS OF EVERY SORT its source and body send, its body
-- under the binders widened by the new one, whose rows are its source's:
-- the body's own world lies in the connect's, and a binder row the body
-- must clear is the new binder's, no clearer than the older ones.
sends-connect : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
              → IH m ρ s → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE (A ∷ Γ) → X ∈ Δ′) → IH m ρ′ b)
              → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → SendsD eh (ev m (elab ρ (connect s b)) env)
sends-connect m {Γ} {A = A} ρ s b hs hb env cs g eh S p ok fr ep bo own cl =
  sends-conn m (annotate (elab ρ s)) (elab (ext ρ) b) env g p ok ep S λ L ok₀ ep₀ →
    IH.sends (hb _) _ (p ∷ cs) (good-cons L g) eh′ S (p ⊕ [ ix 0 ]) ok₀ fr′ ep₀ bo′ own′ cl′
  where
    open ConnBind m ρ s hs env cs g eh p ok fr ep
    bo′ : ∀ {X} (j : X ∈ A ∷ Γ) {y e} → Ann (bd j) y e → Sort.Fit S y (ashape e)
    bo′ (here refl) = sends-nb S bo own cl
    bo′ (there j)   = bo j
    own′ : ∀ {y} sh → NoWrap sh → OwnRow (Binders (A ∷ Γ) (λ j → Rows (bd j))) (p ⊕ [ ix 0 ]) y → Sort.Fit S y sh
    own′ sh nw (inj₁ w) = own sh nw (inj₁ (w-in (inW (step here plain-ix)) w))
    own′ sh nw (inj₂ o) = own sh nw (inj₂ λ hb → o (inj₂ hb))
    cl′ : ∀ {w y} → (∀ {h} → Binders (A ∷ Γ) (λ j → Rows (bd j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y
    cl′ H = cl λ hb → H (inj₂ hb)

-- WHAT A CONNECT OWNS of a held binder's instant: its body's, under a
-- binder added for its source, for a reader the body's row moves into its
-- own world; a join above a source row, from its source; never a join
-- leading the connect.
own-connect : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
            → IH m ρ s → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE (A ∷ Γ) → X ∈ Δ′) → IH m ρ′ b)
            → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → OwnD eh (ev m (elab ρ (connect s b)) env)
own-connect m ρ s b hs hb env cs g eh p ok fr ep =
  own-conn m eh (annotate (elab ρ s)) (elab (ext ρ) b) env g p ok ep p
    λ Lw ok₀ ep₀ Js {h} E {e₁} w lt {y} hy ry lv xy nx →
      let open Join b hb Lw ok₀ ep₀ in
      join-own Js E (end-hot eh E) w lt (⊑-refl _) (λ _ ch → ch) (OffAt.fresh-row eh fr (End.K E) (End.ends E)) hy ry lv xy nx
        (λ jg w₁ r₀ lv₀ sg nx₀ → IH.own hs env cs g eh (s₀ nb) ok₂ fr₂ ep₂ Js E w₁ lt jg r₀ lv₀ sg nx₀)
        (λ w′ → IH.own (hb _) _ (p ∷ cs) (good-cons Lw g) eh′ (p ⊕ [ ix 0 ]) ok₀ fr′ ep₀ (there Js) (end-body E) w′ lt hy
                  (trans ry (sym (rootOf-ext p [ ix 0 ]))) lv xy nx)
  where open ConnBind m ρ s hs env cs g eh p ok fr ep

-- WHAT A CONNECT OWNS of a held row's instant: as of an end's, the row
-- taking the end's place as the join's foot.
own-held-connect : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
                 → IH m ρ s → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE (A ∷ Γ) → X ∈ Δ′) → IH m ρ′ b)
                 → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → OwnHD eh (ev m (elab ρ (connect s b)) env)
own-held-connect m ρ s b hs hb env cs g eh p ok fr ep =
  own-conn-h m eh (annotate (elab ρ s)) (elab (ext ρ) b) env g p ok ep p
    λ Lw ok₀ ep₀ Js {h} E hr {e₁} w lt {y} hy ry lv xy nx →
      let open Join b hb Lw ok₀ ep₀ in
      join-own Js E (HeldRow.g-hot hr) w lt (⊑-trans (HeldRow.under hr) (⊑-snoc⁺ _)) (HeldRow.clear hr)
        (OffAt.fresh-row eh fr (HeldRow.k hr) (proj₁ (HeldRow.row hr))) hy ry lv xy nx
        (λ jg w₁ r₀ lv₀ sg nx₀ → IH.own-held hs env cs g eh (s₀ nb) ok₂ fr₂ ep₂ Js E (row-sub [ ix 1 ] (row-sub [ ix 1 ] hr)) w₁ lt jg r₀ lv₀ sg nx₀)
        (λ w′ → IH.own-held (hb _) _ (p ∷ cs) (good-cons Lw g) eh′ (p ⊕ [ ix 0 ]) ok₀ fr′ ep₀ (there Js) (end-body E) (row-body hr) w′ lt hy
                  (trans ry (sym (rootOf-ext p [ ix 0 ]))) lv xy nx)
  where open ConnBind m ρ s hs env cs g eh p ok fr ep

held-connect : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
             → IH m ρ s → (∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE (A ∷ Γ) → X ∈ Δ′) → IH m ρ′ b) → IH m ρ (connect s b)
held-connect m ρ s b hs hb = ih
  (λ env cs g eh p ok fr ep → let open ConnBind m ρ s hs env cs g eh p ok fr ep in
    conn-ev m (annotate (elab ρ s)) _ env cs g p ok ep λ L ok₀ ep₀ →
      held-in (IH.holds (hb _) _ (p ∷ cs) (good-cons L g) eh′ (p ⊕ [ ix 0 ]) ok₀ fr′ ep₀))
  (λ env cs g eh p ok fr ep → let open ConnBind m ρ s hs env cs g eh p ok fr ep in
    placed-conn m (annotate (elab ρ s)) _ env g (λ { ((_ , a) , b , (_ , cl) , ((_ , o) , (_ , ab))) → a , (λ {c} ci → b (there ci)) , cl , o , ab }) p ok λ L ok₀ →
      IH.placed (hb _) _ (p ∷ cs) (good-cons L g) eh′ (p ⊕ [ ix 0 ]) ok₀ fr′ (early-inst [ ix 0 ] ep))
  (first-connect m ρ s b hs hb)
  (sends-connect m ρ s b hs hb)
  (own-connect m ρ s b hs hb)
  (own-held-connect m ρ s b hs hb)
  (unlisted-connect m ρ s b hs hb)
