{-# OPTIONS --guardedness #-}

-- A FLATMAP SENDS ROWS OF EVERY SORT its source and lanes send: its rows
-- are its scan's, read past the four connects (`sends-conn`), and a scan
-- row is one a source row sent, one lane below it (`ScanSent.sent-in`).
-- A branch's row sends what it shows, a begin only itself
-- (`branch-der`); a tracker's row sends the stops of binders it parks.
module simultaneous.FlatSends where

open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-∃++)
open import Data.Unit using (tt)
open import Data.Product using (Σ; _×_)
open import Data.Sum using ([_,_]′; _⊎_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (trans; sym; cong; subst)
open import denotation.Laws.Worlds using (InvAt; ⊕-injˡ; ok-step)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (cnt)
open import simultaneous.Reach using (module Reached)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.CombRun using (comb-run)
open import simultaneous.HeldComb using (past; init; Laid; laid; laid-in)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldRead using (Src; ann-row; AnnEv; ann-just; ev-ann; CnO; z₀; ann-snd)
open import simultaneous.IdleAt using (module SrcLaws)
open import simultaneous.Counts using (idle-row)
open import simultaneous.Layers using (run-row; run-has)
open import simultaneous.TrackShows using (Jt; pos)
open import simultaneous.ScanLive using (holds-at)
open import simultaneous.LaneFirst using (begin-holds; pos-inj; SameIx; same; module LaneFirst)
open import simultaneous.ScanPark using (Row; Parked; past-park; init-park; unpark-free; entry; setAt-holds; setAt-keeps; NoI; live-last)
open import denotation.Laws.Worlds.Leaves using (out-inj)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool using (true; false; _∧_)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Read using (Visible)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; DenEnv; out; end; skip; pin; Den; _≺_; _≼_; EmissionSet; module Scan; Truncate; MapT; map-out; Ev)
open import denotation.Laws.Count using (reach-down)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-≼-≺; ≼-or-≻; ≼-split; ≺-absurd; ≺-trans; ≺-ext; ≺→≼)
open import simultaneous.Horizon using (past-sub)
open import simultaneous.AnnHolds using (unflat)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; W; _⊑_; ⊕-assoc; ⊑-trans; ⊑-snoc⁺; ⊑-cmp; ⊑-inside; ⊕-cancelˡ; ⊕-identityʳ;
  W⁼; inW; step; plain-ix; plain-last; w-up; ⊑-snoc; ⊕-injʳ; ⊑-refl) renaming (here to here⁼)
open import simultaneous.CombSent using (assoc³)
open import denotation.Laws.JoinInv using (ix01)
open import simultaneous.SObs using (lone; module Elaborate; Flat)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; stop)
open import simultaneous.Routed using (Held; Early; Placed)
open import simultaneous.HeldComb using (ev)
open import simultaneous.FlatSim using (Sent; react-sent; passed; routed; minted)
open import simultaneous.TrackHeld using (module CombTrack)
open import simultaneous.FlatPlaced using (module ScanSent; comb-view; module FlatPlaced)
open import simultaneous.HeldBase using (EnvHeld; Fresh; IH; Ann; Binders; Rows; Bound; module Binds; FirstBegun)
open import simultaneous.BeginRead using (module BeginRead)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.FlatBegun using (sends-trigger; eh-there)
open import simultaneous.CombSent using (Closing; c-close; c-done)
open import simultaneous.SObs using (outerB; closeB; laneB)
open import denotation.Laws using (good-cons)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.Sends using (Sort; NoWrap; shape; ashape; sh-end; sh-mark; Derives; d-same; d-value; d-none; d-mark; d-end; w⁼-in;
  begin?; OwnRow)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Input; Out; react; begun; holds; setAt; combined; Routes; annStep; annotate; opening) renaming (past to routes-past)

------------------------------------------------------------------------
-- What a branch's row sends

-- A begin sends only itself.
begun-sends : ∀ {B} b n s {v} → v ∈ proj₂ (begun {B} b n s) → v ≡ instEmit (mark begin) n
begun-sends b n s i with does (n ≟ᵖ Flat.at s) ∧ Flat.spent s | i
... | false | here refl = refl

-- A BRANCH'S ROW SENDS WHAT IT SHOWS: a value itself; a begin itself; a
-- mark other than a begin itself or a stop.
branch-der : ∀ {B} op (st : Out B) b u {v} → v ∈ proj₂ (react op st (just (inj₁ (b , u)))) → Derives (shape (out u)) (shape (out v))
branch-der op st b (instEmit (value w) n) (here refl) = d-same
branch-der op st b (instEmit (mark mk) n) {v} iv with begin? mk
... | inj₁ refl with begun-sends b n (proj₁ st) iv
...   | refl = d-same
branch-der op st b (instEmit (mark mk) n) {v} iv | inj₂ nb with react-sent op st (just (inj₁ (b , instEmit (mark mk) n))) iv
...   | routed _ refl = d-same
...   | minted        = d-mark nb (λ ()) (λ ())

------------------------------------------------------------------------
-- An annotation's rows in turn

-- AN ANNOTATED ROW READS THE ROUTES ITS PREDECESSOR TELLS: the
-- annotation is a scan, each row the count past the one before.
module AnnNext {X} {d : Den (AIE X)} {cs′} (b : Bound d cs′) where
  private
    p₁ : Pos
    p₁ = Bound.at b ⊕ [ ix 1 ]

    C : EmissionSet (Maybe (IE X))
    C = enter (ev (Bound.m b) (CnO (Bound.src b)) (Bound.env b)) p₁

    module Sc = Scan annStep z₀ C

    A′ : EmissionSet (AIE X)
    A′ = Truncate (MapT proj₂ (Truncate Sc.ScanT))

    from : ∀ {y e} → A′ y e → Ann b y e
    from {y} {e} r = subst (λ D → enter D p₁ y e) (sym (ev-ann (Bound.m b) (Bound.src b) (Bound.env b))) r

    to : ∀ {y e} → Ann b y e → A′ y e
    to {y} {e} r = subst (λ D → enter D p₁ y e) (ev-ann (Bound.m b) (Bound.src b) (Bound.env b)) r

    IA : InvAt (Hots (Bound.env b)) p₁ (Ann b)
    IA = inv-ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b) (Bound.good b) p₁ (ok-step (Bound.at b) (Bound.ok b))

    step-past : ∀ (st : Routes × AIE X) x → proj₁ (annStep st x) ≡ routes-past (proj₂ (annStep st x))
    step-past (r , _) (just _) = refl
    step-past (r , _) nothing  = refl

    acc-past : ∀ {q st} → Sc.Acc q st → proj₁ st ≡ routes-past (proj₂ st)
    acc-past (Sc.acc₀ {a = x} _ _)             = step-past z₀ x
    acc-past (Sc.acc {b = st} {a′ = x} _ _ _ _) = step-past st x

    val-src : ∀ {y a} → A′ y (out a) → Σ (Maybe (IE X)) λ x → C y (out x)
    val-src (map-out (Sc.sval (Sc.acc₀ t _) , _) , _)     = _ , t
    val-src (map-out (Sc.sval (Sc.acc _ t _ _) , _) , _)  = _ , t

    next : ∀ {y′ a′ y a} → A′ y′ (out a′) → A′ y (out a) → y′ ≺ y
         → (∀ {y″ a″} → A′ y″ (out a″) → y′ ≺ y″ → y″ ≺ y → ⊥) → proj₁ a ≡ routes-past a′
    next {y′} {y = y} ay′ (map-out (Sc.sval (Sc.acc₀ _ mn) , _) , _) yy _ =
      ⊥-elim (≺-irrefl {y′} (≺-≼-≺ {y′} {y} {y′} yy (mn (proj₂ (val-src ay′)))))
    next {y′} {a′} {y} {a} ay′ (map-out (Sc.sval (Sc.acc {q = y₀} {b = st₀} {a′ = x} ac _ y₀y nx) , rS) , rM) yy none =
      trans (cong proj₁ (ann-snd st₀ x)) (trans (acc-past ac) (cong routes-past (sym (pick (≼-or-≻ y′ y₀)))))
      where
        r₀ : A′ y₀ (out (proj₂ st₀))
        r₀ = map-out (Sc.sval ac , reach-down {q = y} {w = y₀} {e = out (annStep st₀ x)} {e₁ = out st₀} rS y₀y tt)
           , reach-down {q = y} {w = y₀} {e = out a} {e₁ = out (proj₂ st₀)} rM y₀y tt

        pick : y′ ≼ y₀ ⊎ y₀ ≺ y′ → a′ ≡ proj₂ st₀
        pick (inj₂ y₀y′) = ⊥-elim (≺-irrefl {y′} (≺-≼-≺ {y′} {y} {y′} yy (nx (proj₂ (val-src ay′)) y₀y′)))
        pick (inj₁ y′y₀) with ≼-split {y′} {y₀} y′y₀
        ... | inj₁ lt = ⊥-elim (none r₀ lt y₀y)
        ... | inj₂ eq = out-inj (InvAt.func IA (from (subst (λ z → A′ z (out a′)) eq ay′)) (from r₀))

  ann-next : ∀ {y′ a′ y a} → Ann b y′ (out a′) → Ann b y (out a) → y′ ≺ y
           → (∀ {y″ a″} → Ann b y″ (out a″) → y′ ≺ y″ → y″ ≺ y → ⊥) → proj₁ a ≡ routes-past a′
  ann-next ay′ ay yy none = next (to ay′) (to ay) yy (λ r → none (from r))

------------------------------------------------------------------------
-- The flatMap's own scan

module CombSends (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
                 (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs)
                 (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
                 (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p)
                 (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                            ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs))
                 (T₁ : FirstBegun eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                                  (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                 (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p))
                 (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p))
                 (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p))
                 (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p))
                 (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p))
                           (FlatHots.p₀₀ m ρ op f s env p))
                 (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p))
                 (ep₃ : Early (FlatHots.P m ρ op f s env p))
                 (hs : ∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
                 (S : Sort)
                 (bo : ∀ {X} (j : X ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → Sort.Fit S y (ashape e))
                 (own : ∀ {y} sh → NoWrap sh → OwnRow (Binders Γ (λ j → Rows (EnvHeld.bound eh j))) p y → Sort.Fit S y sh)
                 (cl : ∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y) where
  open FlatHots m ρ op f s env p
  open Binds eh using (BH; bh-env)
  open LaneFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (begin-shown)
  open FlatPlaced m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (fl)
  open ScanSent op (ev m src env′) P using (sent-in; end-from)
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Report; Dropped; track-row; IAn; Tt; Td)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (g₃; I-M; end-free; met-before; L₀; outer-sent; close-sent; lane-sent; close-marks;
    m-ends; b-lane; b-close; I₂; I₃)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (σ₃-lane; σ₃-end; RO; I-RO; ro-ended)
  open BeginRead m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (close-under; Answered; an-value; an-end; lane-sends)

  -- One index, one binder: a row of the one is a row of the other.
  same-bind : ∀ {X X′} {j : X ∈ Γ} {j′ : X′ ∈ Γ} → SameIx j′ j → ∀ {y′} {a′ : AIE X′} → Ann (EnvHeld.bound eh j′) y′ (out a′)
            → Σ (AIE X) λ a → Ann (EnvHeld.bound eh j) y′ (out a) × routes-past a′ ≡ routes-past a
  same-bind same an = _ , an , refl

  -- A source row lies under no binder's row: binders' rows are hot.
  off-bh : ∀ {q e₀} → M q e₀ → ∀ {h} → BH h → q ⊑ h → ⊥
  off-bh mq bh qh = proj₂ ok₃ (inj₂ (inj₂ (inj₂ (inj₂ (bh-env bh))))) (InvAt.world I-M mq) (⊑-inside qh)

  -- THE OUTER'S ROWS FIT: they are the trigger's, its source's rows
  -- (`FlatBegun.sends-trigger`).
  trig-sends : ∀ {y e} → σ₁ y e → Sort.Fit S y (shape e)
  trig-sends r = sends-trigger m ρ s env cs p gd ok ep eh fr
    (IH.sends (hs (λ i → there (ρ i))) env₀ cs (good-cons L₀ gd) (eh-there σ₀ eh)) S bo own cl (proj₁ r)

  -- The scan opens on an outer row as it shows it.
  open-der : ∀ {Z} (x : IE A) → Derives (shape (out x)) (shape (out (opening {B = Z} x)))
  open-der (instEmit (value _) _) = d-value (λ ())
  open-der (instEmit (mark _) _)  = d-same

  -- The closer answers an outer value or end with a mark.
  ans-der : ∀ {e : Ev (IE A)} {s′} → Answered e → NoWrap s′ → Derives (shape e) s′
  ans-der an-value nw = d-value nw
  ans-der an-end   nw = d-end nw

  closing-nw : ∀ {Z} {x : IE Z} → Closing x → NoWrap (shape (out x))
  closing-nw c-close = λ ()
  closing-nw c-done  = λ ()

  -- THE CLOSER'S ROWS FIT: each lies under its join with an outer row it
  -- answers (`close-under`), no binder's row between, the join being a
  -- world position of the closer's connect.
  close-row : ∀ {y e′} → σ₂ y e′ → Visible e′ → NoWrap (shape e′) → Sort.Fit S y (shape e′)
  close-row {y} r v nw with close-under r v
  ... | c″ , w″ , e , σc , an , ww , cy =
    Sort.down S (cl go) (Sort.derive S (trig-sends σc) (ans-der an nw)) (⊑-trans {c″} (⊑-snoc⁺ c″) cy)
    where
      go : ∀ {h} → BH h → c″ ⊑ h → h ⊑ y → h ⊑ c″
      go {h} hb _ hy with ⊑-cmp h (c″ ⊕ [ sub w″ ]) hy cy
      ... | inj₂ ch = ⊥-elim (proj₂ ok₁ (inj₂ (inj₂ (bh-env hb))) ww (⊑-inside ch))
      ... | inj₁ hc with ⊑-snoc c″ hc
      ...   | inj₁ hc′ = hc′
      ...   | inj₂ refl = ⊥-elim (proj₂ ok₁ (inj₂ (inj₂ (bh-env hb))) ww (⊑-inside (⊑-refl (c″ ⊕ [ sub w″ ]))))

  close-fit : ∀ {y x} → σ₂ y (out x) → Sort.Fit S y (shape (out x))
  close-fit r = close-row r tt (closing-nw (close-marks r))

  -- A LANE'S ROWS FIT: they are its program's and its own, under the
  -- outer's (`lane-sends`).
  lane-fit : ∀ {y x} → σ₃ y (out x) → Sort.Fit S y (shape (out x))
  lane-fit σy with σ₃-lane σy
  ... | _ , _ , xo , _ , l , _ = lane-sends xo S bo trig-sends (λ sh nw o → own sh nw (inj₂ o)) cl l

  -- WHERE THE OUTER'S READING ENDS, the outer's end fits: one `sub` below
  -- it, no binder's row between, the reading's end being a world position
  -- of the real flatMap's connect; or at once, in the flatMap's own world.
  ro-fit : ∀ {c} → RO c end → Sort.Fit S c sh-end
  ro-fit oe with ro-ended oe
  ... | inj₂ refl = own sh-end tt (inj₁ (step (inW (step (inW (step (inW (step (inW (step here⁼ plain-ix)) plain-ix)) plain-ix)) plain-ix)) plain-last))
  ... | inj₁ (y , σy , refl) = Sort.down S (cl go) (trig-sends σy) (⊑-snoc⁺ y)
    where
      go : ∀ {h} → BH h → y ⊑ h → h ⊑ (y ⊕ [ sub (p₀₀ ⊕ [ ix 1 ]) ]) → h ⊑ y
      go {h} hb _ hc = [ (λ hy → hy)
                       , (λ e → ⊥-elim (proj₂ (ok-step p₀₀ ok₂) (inj₂ (inj₂ (inj₂ (bh-env hb)))) (InvAt.world I-RO oe) (⊑-inside (subst (_⊑ h) e (⊑-refl h))))) ]′
                       (⊑-snoc y hc)

  -- WHERE THE REAL FLATMAP ENDS, its end fits: its outer reading's, or a
  -- lane's (`lane-sends`).
  real-end-fit : ∀ {c} → σ₃ c end → Sort.Fit S c sh-end
  real-end-fit σc with σ₃-end σc
  ... | inj₁ oe = ro-fit oe
  ... | inj₂ (_ , _ , xo , _ , l , _) = lane-sends xo S bo trig-sends (λ sh nw o → own sh nw (inj₂ o)) cl l

  -- The source's subscription, in the flatMap's own world.
  wP : ∀ {H} → W H p P
  wP = step (inW (step (inW (step (inW (step here⁼ plain-ix)) plain-ix)) plain-ix)) plain-ix

  -- THE SOURCE'S END FITS: under its subscription, in the flatMap's own
  -- world, past which no binder's row lies; or past a branch's end, a
  -- world position of that branch's connect, past which none lies either.
  source-end : ∀ {k} → M k end → Sort.Fit S k sh-end
  source-end mk with m-ends mk
  ... | inj₁ (zs , refl) =
    Sort.down S (cl λ hb Ph _ → ⊥-elim (proj₂ ok (bh-env hb) wP (⊑-inside Ph))) (own sh-end tt (inj₁ wP)) (zs , refl)
  ... | inj₂ (_ , zs , b-close {c} σc , refl) =
    Sort.down S (cl λ hb ch _ → ⊥-elim (proj₂ (ok-step p₀ ok₁) (inj₂ (inj₂ (bh-env hb))) (InvAt.world I₂ (proj₁ σc)) (⊑-inside ch)))
      (close-row σc tt tt) (⊑-trans {c} (⊑-snoc⁺ c) (zs , refl))
  ... | inj₂ (_ , zs , b-lane {c} σc , refl) =
    Sort.down S (cl λ hb ch _ → ⊥-elim (proj₂ (ok-step p₀₀ ok₂) (inj₂ (inj₂ (inj₂ (bh-env hb)))) (InvAt.world I₃ (proj₁ σc)) (⊑-inside ch)))
      (real-end-fit σc) (⊑-trans {c} (⊑-snoc⁺ c) (zs , refl))

  -- NOTHING STOPS A ROW between a branch's row and the source row one
  -- `sub` below it: that is a source row, no binder's (`off-bh`).
  sub-clear : ∀ {c′ w e₀} → M (c′ ⊕ [ sub w ]) e₀ → Sort.Clear S c′ (c′ ⊕ [ sub w ])
  sub-clear {c′} mq = cl λ {h} hb _ hq → [ (λ hc → hc) , (λ e → ⊥-elim (off-bh mq hb (subst (_⊑ h) e (⊑-refl h)))) ]′ (⊑-snoc c′ hq)

  -- A BRANCH'S ROW FITS: the outer's, a lane's or the closer's, at its
  -- row of the source.
  branch-fit : ∀ {q b u} → M q (out (just (inj₁ (b , u)))) → Sort.Fit S q (shape (out u))
  branch-fit {b = outerB} dq with outer-sent dq
  ... | c′ , _ , x , σc , refl , refl = Sort.down S (sub-clear dq) (Sort.derive S (trig-sends σc) (open-der x)) (⊑-snoc⁺ c′)
  branch-fit {b = closeB} dq with close-sent dq
  ... | c′ , _ , σc , refl = Sort.down S (sub-clear dq) (close-fit σc) (⊑-snoc⁺ c′)
  branch-fit {b = laneB} dq with lane-sent dq
  ... | c′ , _ , σc , refl = Sort.down S (sub-clear dq) (lane-fit σc) (⊑-snoc⁺ c′)

  -- NOTHING STOPS A ROW between a source row and the lane below it: no
  -- binder's row lies under the source row (`off-bh`).
  branch-clear : ∀ {q x} j → M q (out x) → Sort.Clear S q ((q ⊕ [ ix 1 ]) ⊕ [ ix j ])
  branch-clear j mq = cl λ bh qh _ → ⊥-elim (off-bh mq bh qh)

  -- NOTHING STOPS A ROW between a reported binder row and the lane below
  -- its report: between the row and its report lies no position, and
  -- under the report, a source row, no binder's row (`off-bh`).
  report-clear : ∀ {q i r e₀} (R : Report q i r) → M q e₀ → ∀ j → Sort.Clear S (Report.ya R) ((q ⊕ [ ix 1 ]) ⊕ [ ix j ])
  report-clear {q} R mq j = cl go
    where
      qt : q ⊑ ((q ⊕ [ ix 1 ]) ⊕ [ ix j ])
      qt = ix 1 ∷ ix j ∷ [] , ⊕-assoc q [ ix 1 ] [ ix j ]

      mid : ∀ as bs → q ≡ (Report.ya R ⊕ as) ⊕ bs → as ++ bs ≡ [ sub (Report.J R) ] → BH (Report.ya R ⊕ as) → (Report.ya R ⊕ as) ⊑ Report.ya R
      mid []            _       _ _  _  = [] , sym (trans (⊕-identityʳ (Report.ya R ⊕ [])) (⊕-identityʳ (Report.ya R)))
      mid (x ∷ [])      []      e _  bh = ⊥-elim (off-bh mq bh ([] , trans (sym (⊕-identityʳ (Report.ya R ⊕ [ x ]))) (trans (sym e) (sym (⊕-identityʳ q)))))
      mid (_ ∷ [])      (_ ∷ _) _ () _
      mid (_ ∷ _ ∷ _)   _       _ () _

      go : ∀ {h} → BH h → Report.ya R ⊑ h → h ⊑ ((q ⊕ [ ix 1 ]) ⊕ [ ix j ]) → h ⊑ Report.ya R
      go bh (zs₁ , refl) ht with ⊑-cmp q _ qt ht
      ... | inj₁ qh        = ⊥-elim (off-bh mq bh qh)
      ... | inj₂ (zs₂ , e) =
        mid zs₁ zs₂ e (⊕-cancelˡ (Report.ya R) (zs₁ ++ zs₂) [ sub (Report.J R) ]
          (trans (sym (⊕-assoc (Report.ya R) zs₁ zs₂)) (trans (sym e) (Report.sits R)))) bh

  -- TWO REPORTS OF ONE INDEX READ THEIR BINDER'S ROWS IN THE ORDER THE
  -- SCAN MET THEM: both sit one `sub` below their row, at the tracker's
  -- one read point, and a binder's rows are flat (`unflat`).
  report-order : ∀ ra {q′ r′} rb {q i r rc} → Met M (ra ++ (q′ , out (just (inj₂ (i , r′)))) ∷ rb ++ (q , out (just (inj₂ (i , r)))) ∷ rc)
               → (R′ : Report q′ i r′) (R : Report q i r) → Report.ya R′ ≺ Report.ya R
  report-order ra {q′} {r′} rb {q} {i} {r} {rc} mt
    record { j = j′ ; idx = i′ ; ya = ya′ ; ann = an′ ; J = J′ ; sits = st′ ; spot = sp′ }
    record { j = j ; idx = i₀ ; ya = ya ; ann = an ; J = J ; sits = st ; spot = sp }
    with pos-inj j′ j (trans i′ (sym i₀))
  ... | same with ≼-or-≻ ya ya′
  ...   | inj₂ lt = lt
  ...   | inj₁ le with ≼-split {ya} {ya′} le
  ...     | inj₂ refl = ⊥-elim (≺-irrefl {q} (subst (_≺ q) (trans st′ (trans (cong (λ K → ya ⊕ [ sub K ]) (trans sp′ (sym sp))) (sym st))) qq))
    where
      qq : q′ ≺ q
      qq = met-before (ra ++ (q′ , _) ∷ rb) (subst (Met M) (sym (++-assoc ra ((q′ , _) ∷ rb) ((q , _) ∷ rc))) mt) (∈-++⁺ʳ ra (here refl))
  ...     | inj₁ lt = ⊥-elim (≺-absurd {q′} {q} qq (≺-trans {q} {ya′} {q′} qy′ y′q′))
    where
      qq : q′ ≺ q
      qq = met-before (ra ++ (q′ , _) ∷ rb) (subst (Met M) (sym (++-assoc ra ((q′ , _) ∷ rb) ((q , _) ∷ rc))) mt) (∈-++⁺ʳ ra (here refl))
      qy′ : q ≺ ya′
      qy′ = past-sub {ya} {q} {ya′} ([ sub J ] , st) le (unflat (IAn j) an an′ lt)
      y′q′ : ya′ ≺ q′
      y′q′ = subst (ya′ ≺_) (sym st′) (≺-ext ya′ [])

  -- A row met past another lies past it.
  met-after : ∀ xs {a ys b} → Met M (xs ++ a ∷ ys) → b ∈ ys → proj₁ a ≺ proj₁ b
  met-after xs {a} {ys} {b} mt bi =
    let (u , v , eq) = ∈-∃++ bi in
    met-before (xs ++ a ∷ u) (subst (Met M) (trans (cong (λ w → xs ++ a ∷ w) eq) (sym (++-assoc xs (a ∷ u) (b ∷ v)))) mt)
      (∈-++⁺ʳ xs (here refl))

  -- NO ROW OF A REPORTED BINDER LIES BETWEEN TWO REPORTS OF ITS INDEX
  -- with none between them: the tracker shows it (`begin-shown`) past
  -- the earlier report and before the later, where the scan met it.
  report-gap : ∀ ra {q′ r′} rb {q i r rc} → Met M (ra ++ (q′ , out (just (inj₂ (i , r′)))) ∷ rb ++ (q , out (just (inj₂ (i , r)))) ∷ rc)
             → NoI i rb → (R′ : Report q′ i r′) (R : Report q i r)
             → ∀ {y″ a″} → Ann (EnvHeld.bound eh (Report.j R)) y″ (out a″) → Report.ya R′ ≺ y″ → y″ ≺ Report.ya R → ⊥
  report-gap ra {q′} {r′} rb {q} {i} {r} {rc} mx nb
    record { j = j′ ; idx = i′ ; ya = ya′ ; ann = an′ ; J = J′ ; sits = st′ ; spot = sp′ ; jy = jy′ }
    record { j = j ; idx = i₀ ; ya = ya ; ann = an ; J = J ; sits = st ; spot = sp }
    {y″} {a″} an″ ly hy
    with pos-inj j′ j (trans i′ (sym i₀))
  ... | same = begin-shown j an″ jy″ dq zq λ mz → place (run-has (InvAt.func I-M) mx mz tt tt (≺→≼ {Z} {q} zq) q∈)
    where
      Z : Pos
      Z = y″ ⊕ [ sub (Jt j Tt) ]

      q∈ : (q , out (just (inj₂ (i , r)))) ∈ (ra ++ (q′ , out (just (inj₂ (i , r′)))) ∷ rb ++ (q , out (just (inj₂ (i , r)))) ∷ rc)
      q∈ = ∈-++⁺ʳ ra (there (∈-++⁺ʳ rb (here refl)))

      dq : M q (out (just (inj₂ (i , r))))
      dq = proj₁ (run-row mx q∈)

      jy″ : Jt j Tt ≺ y″
      jy″ = subst (_≺ y″) sp′ (≺-trans {J′} {ya′} {y″} jy′ ly)

      zq : Z ≺ q
      zq = ≺-trans {Z} {ya} {q} (past-sub {y″} {Z} {ya} ([ sub (Jt j Tt) ] , refl) (≺→≼ {y″} {ya} hy) (unflat (IAn j) an″ an hy))
                               (subst (ya ≺_) (sym st) (≺-ext ya []))

      q′z : q′ ≺ Z
      q′z = ≺-trans {q′} {y″} {Z} (past-sub {ya′} {q′} {y″} ([ sub J′ ] , st′) (≺→≼ {ya′} {y″} ly) (unflat (IAn j) an′ an″ ly)) (≺-ext y″ [])

      mx′ : Met M ((ra ++ (q′ , out (just (inj₂ (i , r′)))) ∷ rb) ++ (q , out (just (inj₂ (i , r)))) ∷ rc)
      mx′ = subst (Met M) (sym (++-assoc ra ((q′ , out (just (inj₂ (i , r′)))) ∷ rb) ((q , out (just (inj₂ (i , r)))) ∷ rc))) mx

      place : (Z , out (just (inj₂ (pos j , routes-past a″)))) ∈ (ra ++ (q′ , out (just (inj₂ (i , r′)))) ∷ rb ++ (q , out (just (inj₂ (i , r)))) ∷ rc) → ⊥
      place zi with ∈-++⁻ ra zi
      ... | inj₁ za          = ≺-irrefl {q′} (≺-trans {q′} {Z} {q′} q′z (met-before ra mx za))
      ... | inj₂ (here e)    = ≺-irrefl {q′} (subst (q′ ≺_) (cong proj₁ e) q′z)
      ... | inj₂ (there zb) with ∈-++⁻ rb zb
      ...   | inj₁ inb        = nb (subst (λ n → (Z , out (just (inj₂ (n , routes-past a″)))) ∈ rb) i₀ inb)
      ...   | inj₂ (here e)   = ≺-irrefl {q} (subst (_≺ q) (cong proj₁ e) zq)
      ...   | inj₂ (there zc) = ≺-irrefl {q} (≺-trans {q} {Z} {q} (met-after (ra ++ (q′ , out (just (inj₂ (i , r′)))) ∷ rb) mx′ zc) zq)

  -- AN EARLIER REPORT OF THE INDEX, holding a route, is of the binder's
  -- row just before the reported one: a held route is no drop's, so the
  -- earlier row is a report, of the one binder the index names.
  report-prev : ∀ ra {q′ r′} rb {q i r rc} → Met M (ra ++ (q′ , out (just (inj₂ (i , r′)))) ∷ rb ++ (q , out (just (inj₂ (i , r)))) ∷ rc)
              → NoI i rb → (R : Report q i r) → (proj₂ r′ ≡ 0 → ⊥)
              → Σ Pos λ y′ → Σ (AIE (Report.X R)) λ a′ → Ann (EnvHeld.bound eh (Report.j R)) y′ (out a′) × r′ ≡ routes-past a′
                × y′ ≺ Report.ya R × (∀ {y″ a″} → Ann (EnvHeld.bound eh (Report.j R)) y″ (out a″) → y′ ≺ y″ → y″ ≺ Report.ya R → ⊥)
  report-prev ra rb mx nb R nz with track-row (proj₁ (run-row mx (∈-++⁺ʳ ra (here refl))))
  ... | inj₂ (z , _) = ⊥-elim (nz z)
  ... | inj₁ R′ =
    let (a , an , eq) = same-bind (pos-inj (Report.j R′) (Report.j R) (trans (Report.idx R′) (sym (Report.idx R)))) (Report.ann R′)
    in Report.ya R′ , a , an , trans (Report.held R′) eq , report-order ra rb mx R′ R , report-gap ra rb mx nb R′ R

  St : List (Row B) → Flat Pos
  St rx = proj₁ (past op init rx)

  -- CONSECUTIVE REPORTS OF ONE INDEX READ CONSECUTIVE ROWS of its
  -- binder: a route the earlier tells held, the later's row read held.
  report-consec : ∀ ra {q′ r′} rb {q i r rc} → Met M (ra ++ (q′ , out (just (inj₂ (i , r′)))) ∷ rb ++ (q , out (just (inj₂ (i , r)))) ∷ rc)
                → NoI i rb → (R : Report q i r) → ∀ {m} → holds m r′ ≡ true → holds m (proj₁ (Report.a R)) ≡ true
  report-consec ra {r′ = r′} rb mx nb R {m} hr =
    let (y′ , a′ , ann′ , r≡ , yy , none) = report-prev ra rb mx nb R (proj₂ (holds-at {m} {r′} hr))
    in subst (λ c → holds m c ≡ true) (trans r≡ (sym (AnnNext.ann-next (EnvHeld.bound eh (Report.j R)) ann′ (Report.ann R) yy none))) hr

  -- A route the reported begin's binder held before it is of the begin's
  -- instant: its source idles between instants.
  binder-at : ∀ {q i r rt n′} (R : Report q i r) → Report.a R ≡ (rt , just (instEmit (mark begin) n′))
            → ∀ {m} → holds m (proj₁ (Report.a R)) ≡ true → m ≡ n′
  binder-at {n′ = n′} R e {m} h with ann-row (EnvHeld.bound eh (Report.j R)) (Report.ann R)
  ... | pre , w , ev′ , mt , r≡ , _ , ae = go ev′ (subst (λ me → AnnEv me ev′) (cong proj₂ e) ae) mt
    where
      b = EnvHeld.bound eh (Report.j R)
      go : ∀ ev′ → AnnEv (just (instEmit (mark begin) n′)) ev′ → Met (Src b) (pre ++ [ (w , ev′) ]) → m ≡ n′
      go _ ann-just mt′ with holds-at {m} {cnt pre} (subst (λ c → holds m c ≡ true) r≡ h)
      ... | pm , nz = [ (λ z → ⊥-elim (nz z))
                      , (λ nw → trans (sym pm) (trans nw (sym (Held.named (SrcLaws.HS b) (proj₁ (run-row mt′ (∈-++⁺ʳ pre (here refl))))))))
                      ]′ (idle-row (Held.idle (SrcLaws.HS b)) pre mt′)

  -- What the reported binder's index held before its report is of the
  -- begin's instant.
  prior : ∀ {q i r rt n′} (R : Report q i r) → Report.a R ≡ (rt , just (instEmit (mark begin) n′))
        → ∀ rx₁ {rx₂} → Met M (rx₁ ++ (q , out (just (inj₂ (i , r)))) ∷ rx₂)
        → ∀ {m} → holds m (entry i (Flat.live (St rx₁))) ≡ true → m ≡ n′
  prior {i = i} R e rx₁ mx {m} h with live-last op init rx₁ i (end-free rx₁ mx) h
  ... | inj₁ (h₀ , _) = ⊥-elim (proj₂ (holds-at {m} {entry i (Flat.live (proj₁ (init {B})))} h₀) refl)
  ... | inj₂ (ra , q′ , r′ , rb , refl , nb , hr) =
        binder-at R e (report-consec ra rb (subst (Met M) (++-assoc ra _ _) mx) nb R hr)

  -- A REPORTED BEGIN LEAVES THE PARK HELD: nothing parked, or its instant
  -- held still, by the begin or by another.
  parks : ∀ {q i r rt n′} (R : Report q i r) → Report.a R ≡ (rt , just (instEmit (mark begin) n′))
        → ∀ rx₁ {rx₂} → Met M (rx₁ ++ (q , out (just (inj₂ (i , r)))) ∷ rx₂)
        → Parked (record (St rx₁) { live = setAt i r (Flat.live (St rx₁)) })
  parks {i = i} {r} {n′ = n′} R e rx₁ mx = go (past-park {B} op init rx₁ (init-park {B})) (Flat.at (St rx₁) ≟ᵖ n′)
    where
      hb : holds n′ r ≡ true
      hb = subst (λ c → holds n′ c ≡ true) (sym (Report.held R)) (begin-holds (Report.a R) (cong proj₂ e))
      go : Parked (St rx₁) → Dec (Flat.at (St rx₁) ≡ n′) → Parked (record (St rx₁) { live = setAt i r (Flat.live (St rx₁)) })
      go (inj₁ z) _        = inj₁ z
      go (inj₂ h) (yes eq) = inj₂ (setAt-holds i r _ (subst (λ c → holds c r ≡ true) (sym eq) hb))
      go (inj₂ h) (no ne)  = inj₂ (setAt-keeps i r _ h λ hi → ne (prior R e rx₁ mx hi))

  -- The stop a reported begin's row would send, laid out by a run.
  at-laid : ∀ {q i r rx y′ n rt n′} (R : Report q i r) → Report.a R ≡ (rt , just (instEmit (mark begin) n′)) → M q (out (just (inj₂ (i , r))))
          → Met M rx → Laid op init rx y′ (out (instEmit (mark stop) n)) → ∀ {j} → y′ ≡ (q ⊕ [ ix 1 ]) ⊕ [ ix j ] → ⊥
  at-laid {q} {i} {r} R e dq mx (laid rx₁ {q′} rx₂ {j′} refl vi) ey with ⊕-injˡ q′ q (⊕-injˡ (q′ ⊕ [ ix 1 ]) (q ⊕ [ ix 1 ]) (trans (⊕-assoc q′ [ ix 1 ] [ ix j′ ]) ey))
  ... | refl with InvAt.func I-M (proj₁ (run-row mx (∈-++⁺ʳ rx₁ (here refl)))) dq
  ...   | refl = unpark-free {B} (record (St rx₁) { live = setAt i r (Flat.live (St rx₁)) }) (parks R e rx₁ mx) vi

  -- A BINDER'S BEGIN, REPORTED, RELEASES NO PARKED LANE: the scan parks
  -- only while a route of its instant is held, and the begin holds its
  -- own instant, its binder before it no other.
  report-begin : ∀ {q i r y n rt n′} (R : Report q i r) → Report.a R ≡ (rt , just (instEmit (mark begin) n′))
               → scanned y (out (instEmit (mark stop) n)) → M q (out (just (inj₂ (i , r)))) → ∀ j → y ≡ (q ⊕ [ ix 1 ]) ⊕ [ ix j ] → ⊥
  report-begin {y = y} {n} R e sy dq j ey =
    Reached.reach (ev m (combined op tk) env′) P (inv-ev m (combined op tk) env′ g₃ P ok₃) sy tt λ (rs , mt) →
      comb-run m op src env′ P g₃ ok₃ mt λ (rx , mx , ext , eq) →
        at-laid R e dq mx (laid-in op init rx (subst ((y , out (instEmit (mark stop) n)) ∈_) eq (∈-++⁺ˡ (∈-++⁺ʳ rs (here refl))))) ey

  -- A REPORTED ROW SENDS A STOP derived from the binder's row, below it.
  report-der : ∀ {q i r y n} (R : Report q i r) → scanned y (out (instEmit (mark stop) n)) → M q (out (just (inj₂ (i , r))))
             → ∀ j → y ≡ (q ⊕ [ ix 1 ]) ⊕ [ ix j ] → Derives (ashape (out (Report.a R))) (sh-mark stop n)
  report-der R r dq j eq = der (Report.a R) λ e → report-begin R e r dq j eq
    where
      der : ∀ (a : AIE (Report.X R)) → (∀ {rt n′} → a ≡ (rt , just (instEmit (mark begin) n′)) → ⊥) → Derives (ashape (out a)) (sh-mark stop _)
      der (_ , nothing)                      _  = d-none λ ()
      der (_ , just (instEmit (value _) _))  _  = d-value λ ()
      der (_ , just (instEmit (mark mk) _))  nb with begin? mk
      ... | inj₁ refl = ⊥-elim (nb refl)
      ... | inj₂ b    = d-mark b (λ ()) (λ ())

  ix-sub : ∀ {w} → ix 0 ≡ sub w → ⊥
  ix-sub ()

  strict : ∀ {H s₀ z} → W⁼ H s₀ z → (s₀ ≡ z → ⊥) → W H s₀ z
  strict here⁼   ne = ⊥-elim (ne refl)
  strict (inW v) _  = v

  -- A WORLD POSITION AT A `sub` BELOW A SOURCE ROW: two plain steps up.
  sub-world : ∀ {q e₀ yE w} → M q e₀ → q ≡ yE ⊕ (sub w ∷ ix 1 ∷ ix 0 ∷ []) → W (Hots env′) P (yE ⊕ [ sub w ])
  sub-world {q} {yE = yE} {w} mq refl with w-up plain-ix (subst (W⁼ (Hots env′) P) (sym (assoc³ yE (sub w) (ix 1) (ix 0))) (inW (InvAt.world I-M mq)))
  ... | inj₁ e = ⊥-elim (ix01 (⊕-injʳ p₀ (yE ⊕ [ sub w ]) (⊕-injˡ p₀₀ ((yE ⊕ [ sub w ]) ⊕ [ ix 1 ]) e)))
  ... | inj₂ v with w-up plain-ix v
  ...   | inj₁ e  = ⊥-elim (ix01 (⊕-injʳ p₀₀ (yE ⊕ [ sub w ]) e))
  ...   | inj₂ v′ = strict v′ λ e → ix-sub (⊕-injʳ p₀₀ yE e)

  -- A DROP UNDER ITS BINDER'S END lies under no other binder row: one
  -- would lie under the world position the source joined the end at.
  drop-clear : ∀ {q e₀ yE w} → M q e₀ → q ≡ yE ⊕ (sub w ∷ ix 1 ∷ ix 0 ∷ []) → ∀ j → Sort.Clear S yE ((q ⊕ [ ix 1 ]) ⊕ [ ix j ])
  drop-clear {q} {yE = yE} {w} mq eq j = cl go
    where
      no-sub : ∀ {h} → BH h → (yE ⊕ [ sub w ]) ⊑ h → ⊥
      no-sub bh Yh = proj₂ ok₃ (inj₂ (inj₂ (inj₂ (inj₂ (bh-env bh))))) (sub-world mq eq) (⊑-inside Yh)

      Yq : (yE ⊕ [ sub w ]) ⊑ q
      Yq = ix 1 ∷ ix 0 ∷ [] , trans eq (sym (⊕-assoc yE [ sub w ] (ix 1 ∷ ix 0 ∷ [])))

      under : ∀ {h} → BH h → h ⊑ (yE ⊕ [ sub w ]) → h ⊑ yE
      under bh hY = [ (λ hE → hE) , (λ e → ⊥-elim (no-sub bh (subst ((yE ⊕ [ sub w ]) ⊑_) (sym e) ([] , sym (⊕-identityʳ _))))) ]′ (⊑-snoc yE hY)

      go : ∀ {h} → BH h → yE ⊑ h → h ⊑ ((q ⊕ [ ix 1 ]) ⊕ [ ix j ]) → h ⊑ yE
      go {h} bh _ hy =
        [ (λ hq → [ under bh , (λ Yh → ⊥-elim (no-sub bh Yh)) ]′ (⊑-cmp h (yE ⊕ [ sub w ]) hq Yq))
        , (λ qh → ⊥-elim (off-bh mq bh qh)) ]′ (⊑-cmp h q hy (ix 1 ∷ ix j ∷ [] , ⊕-assoc q [ ix 1 ] [ ix j ]))

  -- WHERE THE DROPS READ, in the stream's own world.
  td-own : W⁼ (λ _ → ⊥) p Td
  td-own = st (st (st (st (st (st (st (st here⁼)))))))
    where st : ∀ {x i} → W⁼ (λ _ → ⊥) p x → W⁼ (λ _ → ⊥) p (x ⊕ [ ix i ])
          st v = inW (step v plain-ix)

  -- A DROP'S STOPS FIT: under its binder's end, where that end fits; or,
  -- for a binder ended before the drops read it, in the own world.
  drop-sends : ∀ {q i r y n} → Dropped q i → proj₂ r ≡ 0 → scanned y (out (instEmit (mark stop) n)) → M q (out (just (inj₂ (i , r))))
             → ∀ j → y ≡ (q ⊕ [ ix 1 ]) ⊕ [ ix j ] → Sort.Fit S y (sh-mark stop n)
  drop-sends (_ , _ , _ , _ , _ , inj₂ o) _ _ _ j refl = own (sh-mark stop _) (λ ()) (inj₁ (step (inW (step (w⁼-in td-own o) plain-ix)) plain-ix))
  drop-sends {q} (_ , jb , _ , _ , _ , inj₁ (w , yE , pE , eq)) _ _ dq j refl =
    Sort.down S (drop-clear dq eq j) (Sort.derive S (bo jb (proj₁ pE)) (d-end (λ ())))
      (⊑-trans {yE} (sub w ∷ ix 1 ∷ ix 0 ∷ [] , eq) (ix 1 ∷ ix j ∷ [] , ⊕-assoc q [ ix 1 ] [ ix j ]))

  report-sends : ∀ {q i r y n} (R : Report q i r) → scanned y (out (instEmit (mark stop) n)) → M q (out (just (inj₂ (i , r))))
               → ∀ j → y ≡ (q ⊕ [ ix 1 ]) ⊕ [ ix j ] → Sort.Fit S y (sh-mark stop n)
  report-sends R r dq j refl =
    Sort.down S (report-clear R dq j) (Sort.derive S (bo (Report.j R) (Report.ann R)) (report-der R r dq j refl)) (below (Report.sits R))
    where
      below : ∀ {q} → q ≡ Report.ya R ⊕ [ sub (Report.J R) ] → Report.ya R ⊑ ((q ⊕ [ ix 1 ]) ⊕ [ ix j ])
      below refl = ⊑-trans (⊑-snoc⁺ _) (⊑-trans (⊑-snoc⁺ _) (⊑-snoc⁺ _))

  -- A TRACKER'S ROW SENDS STOPS: its binder's report's, or its drop's.
  tracker : ∀ {y v q i r} → scanned y (out v) → M q (out (just (inj₂ (i , r)))) → Sent (just (inj₂ (i , r))) v
          → ∀ j → y ≡ (q ⊕ [ ix 1 ]) ⊕ [ ix j ] → Sort.Fit S y (shape (out v))
  tracker r dq (passed ())   j eq
  tracker r dq (routed _ ()) j eq
  tracker r dq minted j eq with track-row dq
  ... | inj₁ R       = report-sends R r dq j eq
  ... | inj₂ (z , d) = drop-sends d z r dq j eq

  sends : ∀ {y e} → scanned y e → Sort.Fit S y (shape e)
  sends {e = skip}  _ = Sort.fit-skip S
  sends {e = pin _} _ = Sort.fit-pin S
  sends {e = end}   r = source-end (end-from fl (comb-view m op tk env′ P r))
  sends {e = out v} r with sent-in (comb-view m op tk env′ P r)
  ... | q , just (inj₁ (b , u)) , st , dq , iv , j , refl =
    Sort.down S (branch-clear j dq) (Sort.derive S (branch-fit dq) (branch-der op st b u iv)) (ix 1 ∷ ix j ∷ [] , ⊕-assoc q [ ix 1 ] [ ix j ])
  ... | q , just (inj₂ (i , r′)) , st , dq , iv , j , eq = tracker r dq (react-sent op st _ iv) j eq
  ... | q , nothing , st , dq , () , _
