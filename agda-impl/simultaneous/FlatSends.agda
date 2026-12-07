{-# OPTIONS --guardedness #-}

-- A FLATMAP SENDS ROWS OF EVERY SORT its source and lanes send: its rows
-- are its scan's, read past the four connects (`sends-conn`), and a scan
-- row is one a source row sent, one lane below it (`ScanSent.sent-in`).
-- A branch's row sends what it shows, a begin only itself
-- (`branch-der`); a tracker's row sends the stops of binders it parks.
module simultaneous.FlatSends where

open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool using (false; _∧_)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (Obs; FlatOp; connect)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; hot; enter; Proper; DenEnv; ⟦_⟧; approx; module Connecting; out; end; skip; pin)
open import denotation.Laws using (good-cons; inv-⟦⟧; inv-approx)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvD; _∪ʰ_; W; _⊑_; ⊕-assoc; ⊑-trans; ⊑-snoc⁺)
open import simultaneous.SObs using (lone; module Elaborate; Flat)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; stop)
open import simultaneous.Routed using (Held; Early; Placed)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnect using (early-inst)
open import simultaneous.FlatSim using (Sent; react-sent; passed; routed; minted)
open import simultaneous.TrackHeld using (module CombTrack)
open import simultaneous.FlatPlaced using (module ScanSent; comb-view; module FlatPlaced)
open import simultaneous.HeldBase using (EnvHeld; Fresh; IH; module FlatHots; Ann; Binders; Rows)
open import simultaneous.Sends using (Sort; NoWrap; shape; ashape; sh-end; sh-mark; Derives; d-same; d-value; d-none; d-mark;
  begin?)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Input; Out; react; begun)

------------------------------------------------------------------------
-- The connects

-- A connect's row is its body's, or a pin or a skip of its own.
conn-row : ∀ {X B} {p} {σ : EmissionSet X} {β : EmissionSet (IE B)} (S : Sort) → (∀ {y e} → β y e → Sort.Fit S y (shape e))
         → ∀ {y e} → Connecting.ConnT p σ β y e → Sort.Fit S y (shape e)
conn-row S k (Connecting.body x)       = k x
conn-row S k (Connecting.burst _ _)    = Sort.fit-pin S
conn-row S k (Connecting.echo _ _ _ _) = Sort.fit-skip S
conn-row S k (Connecting.kept _ _ _ _) = Sort.fit-pin S

-- A CONNECT SENDS ROWS OF A SORT its body sends.
sends-conn : ∀ m {Δ X B} (A′ : Obs Timeline Δ X) (B′ : Obs Timeline (X ∷ Δ) (IE B)) (env : DenEnv Δ) → GoodEnv env
           → ∀ p → Ok (Hots env) p → Early p → (S : Sort)
           → (Lawful (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ])))
              → Ok (Hots env ∪ʰ Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) (p ⊕ [ ix 0 ]) → Early (p ⊕ [ ix 0 ])
              → ∀ {y e} → enter (ev m B′ (hot (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) ∷ env)) (p ⊕ [ ix 0 ]) y e → Sort.Fit S y (shape e))
           → ∀ {y e} → enter (ev m (connect A′ B′) env) p y e → Sort.Fit S y (shape e)
sends-conn nothing A′ B′ env g p ok ep S k (r , _) = conn-row S (k L ok′ (early-inst [ ix 0 ] ep)) r
  where
    Is = inv-⟦⟧ A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (⟦ B′ ⟧ (hot t ∷ env))
    IF L′ = inv-⟦⟧ B′ (hot _ ∷ env) (good-cons L′ g)
    L = src-lawful {s = ⟦ A′ ⟧ env} {F = λ h → ⟦ B′ ⟧ (h ∷ env)} Is IF p ok
    ok′ = body-ok {s = ⟦ A′ ⟧ env} {F = λ h → ⟦ B′ ⟧ (h ∷ env)} Is IF p ok
sends-conn (just n) A′ B′ env g p ok ep S k (r , _) = conn-row S (k L ok′ (early-inst [ ix 0 ] ep)) r
  where
    Is = inv-approx n A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (approx n B′ (hot t ∷ env))
    IF L′ = inv-approx n B′ (hot _ ∷ env) (good-cons L′ g)
    L = src-lawful {s = approx n A′ env} {F = λ h → approx n B′ (h ∷ env)} Is IF p ok
    ok′ = body-ok {s = approx n A′ env} {F = λ h → approx n B′ (h ∷ env)} Is IF p ok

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
...   | minted        = d-mark nb λ ()

------------------------------------------------------------------------
-- The flatMap's own scan

module CombSends (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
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
                 (ep₃ : Early (FlatHots.P m ρ op f s env p))
                 (hs : ∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
                 (S : Sort)
                 (bo : ∀ {X} (j : X ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → Sort.Fit S y (ashape e))
                 (own : ∀ {y} sh → NoWrap sh → W (λ _ → ⊥) p y → Sort.Fit S y sh)
                 (cl : ∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y) where
  open FlatHots m ρ op f s env p
  open FlatPlaced m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (fl)
  open ScanSent op (ev m src env′) P using (sent-in; end-from)
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Report; Dropped; track-row)

  postulate
    -- A BRANCH'S ROW FITS: the outer's, a lane's or the closer's, at its
    -- row of the source.
    branch-fit : ∀ {q b u} → M q (out (just (inj₁ (b , u)))) → Sort.Fit S q (shape (out u))

    -- NOTHING STOPS A ROW between a source row and the lane below it.
    branch-clear : ∀ {q x} j → M q (out x) → Sort.Clear S q ((q ⊕ [ ix 1 ]) ⊕ [ ix j ])

    -- A BINDER'S BEGIN, REPORTED, RELEASES NO PARKED LANE: a step's begin
    -- holds its instant until an over or a stop of it, or its binder's
    -- drop, so the instant's lanes still have a holder.
    report-begin : ∀ {q i r y n rt n′} (R : Report q i r) → Report.a R ≡ (rt , just (instEmit (mark begin) n′))
                 → scanned y (out (instEmit (mark stop) n)) → M q (out (just (inj₂ (i , r)))) → ∀ j → y ≡ (q ⊕ [ ix 1 ]) ⊕ [ ix j ] → ⊥

    -- NOTHING STOPS A ROW between a reported binder row and the lane below
    -- its report.
    report-clear : ∀ {q i r} (R : Report q i r) j → Sort.Clear S (Report.ya R) ((q ⊕ [ ix 1 ]) ⊕ [ ix j ])

    -- A DROP'S STOPS FIT: each closes a binder's routes at its end.
    drop-sends : ∀ {q i r y n} → Dropped q i → proj₂ r ≡ 0 → scanned y (out (instEmit (mark stop) n)) → M q (out (just (inj₂ (i , r))))
               → ∀ j → y ≡ (q ⊕ [ ix 1 ]) ⊕ [ ix j ] → Sort.Fit S y (sh-mark stop n)

    -- THE SOURCE'S END FITS: under its subscription, or past a branch's end.
    source-end : ∀ {k} → M k end → Sort.Fit S k sh-end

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
      ... | inj₂ b    = d-mark b λ ()

  report-sends : ∀ {q i r y n} (R : Report q i r) → scanned y (out (instEmit (mark stop) n)) → M q (out (just (inj₂ (i , r))))
               → ∀ j → y ≡ (q ⊕ [ ix 1 ]) ⊕ [ ix j ] → Sort.Fit S y (sh-mark stop n)
  report-sends R r dq j refl =
    Sort.down S (report-clear R j) (Sort.derive S (bo (Report.j R) (Report.ann R)) (report-der R r dq j refl)) (below (Report.sits R))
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
