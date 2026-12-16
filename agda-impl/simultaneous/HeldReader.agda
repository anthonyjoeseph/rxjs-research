{-# OPTIONS --guardedness #-}

-- A BOUND BINDER'S READER HOLDS, from the rows `HeldRead` places: every
-- row lies under a source row, is the reader's own end, or lies under
-- the annotation's connect body, before the source; so the reader's
-- marks route and its counts are the source's (`HeldJoin`).
module simultaneous.HeldReader where

open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import Data.Bool using (true; false; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong)
open import Tree using (mergeᶠ)
open import denotation.Position using (sub)
open import denotation.EmissionSet using (Ev; hot; Proper; module Op)
open import denotation.Laws.Worlds using (⊕-assoc)
open import denotation.Read using (_∷_; [])
open import simultaneous.Routed using (cnt)
open import simultaneous.DenRows using (hot-out; scan-out)
open import simultaneous.Layers using (run-row)
open import simultaneous.HeldJoin using (jl; zero-suc)
open import simultaneous.HeldJoin using (begins-held; js-begins; out-in; is-begin; head-eq)
open import simultaneous.HeldIn using (++-split)
open import simultaneous.Relabel using (splitAt; memAt; rowAt; EvSame; []ᵃ; RowsAt)
open import denotation.Read using (Run)
open import denotation.Laws.Worlds using (⊑-≼)
open import denotation.Laws.Modulus using (≺-trans; ≼-≺-≺)
open import simultaneous.Project using (run-prefix)
open import simultaneous.HeldRead using (nameOf-rl)
open import denotation.Laws.Worlds using (⊑-cmp)
open import Data.List.Membership.Propositional.Properties using (∈-∃++; ∈-++⁻; ∈-++⁺ˡ)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Relation.Binary.PropositionalEquality using (cong₂)
open import Data.Sum using ([_,_]′)
open import Tree using (map)
open import simultaneous.Relations using (values)
open import denotation.Position using (last)
open import denotation.EmissionSet using (module Merge; module Scan; Ended; _≺_; _≼_) renaming (ended to r-ended; late to r-late; shown to r-shown)
open import denotation.Laws.Worlds using (InvAt; Hots; ⊕-identityʳ)
open import denotation.Laws.Modulus using (≼-split; ≺-irrefl; ≺-≼-≺; ≼-trans)
open import simultaneous.Layers using (from≺)
open import simultaneous.LaneLocal using (inv-ev)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup) renaming ([] to []ᵉ; _∷_ to _∷ᵉ_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Data.List using (List; []; _∷_; [_])
open import Data.Bool using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.Maybe using (nothing)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (refl)
import Relation.Nullary as Nl
open import Tree using (mergeᶠ)
open import denotation.Position using (Pos; ix; _⊕_; sub)
open import denotation.EmissionSet using (EmissionSet; Den; enter; hot; Proper; module Op; module Merge; module Scan; heard; out; LaneOf) renaming (shown to r-shown; ended to r-ended; late to r-late)
open import denotation.Read using (Visible)
open import simultaneous.HeldBase using (Bound; BEx)
open import simultaneous.HeldRead using (JS; Fl; lane-in)
open import simultaneous.DenRows using (scan-out; hot-out)
open import denotation.EmissionSet using (Ended; _≺_; end)
open import denotation.Position using (last)
open import denotation.Laws.Modulus using (≼-refl; ≺-irrefl; ≺-≼-≺; ≼-trans)

open import Tree using (connected)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.EmissionSet using (EmissionSet; Den; enter; out; end)
open import denotation.Laws.Worlds using (ok-step; ⊑-inside; inside-⊑; ⊑-trans; _⊑_)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; over; completed)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (Held; Early; Ex; ExI; atI; pastI; exI-ext; Sync; nameOf; r-begin; Routing; Valued; opos)
open import simultaneous.Readings using (rootOf)
open import simultaneous.Relabel using (same-mark; same-value)
open import simultaneous.HeldConnect using (rootOf-ext; early-inst)
open import simultaneous.HeldTake using (name-ext; ex-ext)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldBase using (Bound; Ann; Gap; EnvHeld; Fresh; module OffAt; apart-all; AShown; a-value; a-end; ann-ev)
open import simultaneous.HeldFirst using (ann-hot; fresh-adm)
open import simultaneous.HeldRead using (read-at; read-end-at; Joined)
open import simultaneous.Routed using (Adm)
import simultaneous.Routed as Rt
open import simultaneous.InstEmit using (laneDone)
open import simultaneous.CombSent using (hots-at)
open import simultaneous.Layers using (pinby-vis)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import denotation.Laws.Worlds using (W; join; here; ⊑-cmp; ⊑-snoc; ⊑-snoc⁺; ⊕-injʳ; Ok)
open import denotation.Laws.Modulus using (≺-ext)
open import simultaneous.Routed using (PlacedD)
import Relation.Nullary as Nl
open import simultaneous.HeldJoin using (module Join)

open import Data.Unit using (tt)
open import denotation.EmissionSet using (DenEnv; skip; pin)
open import denotation.Laws.Worlds using (GoodEnv)
open import denotation.Read using (Visible; After; cursor)
open import denotation.Laws.Modulus using (≺-trans)
open import denotation.Laws.Worlds using (⊑-≼)
open import simultaneous.Layers using (cursor-++)
open import simultaneous.Relabel using (RowsAt; []ᵃ; _∷ᵃ_)
open import simultaneous.HeldJoin using (j-late; j-part; j-read; module Past; Sim)
open import Data.List.Properties using (++-identityʳ)
open import denotation.EmissionSet using (heard; LaneOf; Ended)
open import denotation.Laws.Modulus using (≼-refl)
open import simultaneous.HeldRead using (RD; Rl; Under; body; read-end; read-row; z₀)
open import simultaneous.HeldBase using (Src; s₀)
open import simultaneous.HeldBase using (Off₁; each-all)
open import denotation.EmissionSet using (Proper)
open import simultaneous.LiveRuns using (pre-noend)
open import simultaneous.HeldShow using (read-shows)
open import simultaneous.HeldFirst using (root-inst) renaming (sandwich to inst-sandwich)
open import simultaneous.IdleAt using (module SrcLaws; module IdleAt; Goal)
open import simultaneous.HeldReadBack using (read-back; read-part; Part; Further; further)
open import simultaneous.HeldJoin using (begin-name; cnt-++; mem-of; jl-in; Begins)
open import simultaneous.Layers using (pinby-vis; snoc-view; run-tail; cursor-snoc; cursor-in; pre-∈)
open import simultaneous.Project using (run-prefix)
open import simultaneous.Routed using (Idle)
open import denotation.Read using (Run; Least)
open import denotation.EmissionSet using (Few; Silent)
open import denotation.Position using (Path)
open import denotation.Events using (<ᵖ-between)
open import denotation.Laws.Modulus using (≺-ext)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)
open import Data.List.Relation.Unary.Any using (any?) renaming (map to any-map)
open import Data.Sum using ([_,_]′)
open import simultaneous.Relabel using (endAt)
open import simultaneous.HeldRead using (Rl-trans; under-ext; rd-mg; module AnnConn; ev-ann; ev-cn; CnO; Cn; Fm)
open import simultaneous.HeldMap using (module MapRun)
open import denotation.EmissionSet using (module Connecting)
open import denotation.Events using (Timeline; fresh)
open import denotation.Events using (<ᵖ-apart)
open import simultaneous.ColdRuns using (run-has-ex; run-order)
open import denotation.Laws.Modulus using (≼-or-≻)
open import Data.Bool.Properties using (T-≡)
open import Function using (Equivalence)
open import denotation.Position using (_≟ᵖ_; root)
open import simultaneous.SObs using (lone; module Elaborate)

open import denotation.Laws.Worlds using (Ok)
open import denotation.Laws.Worlds.Leaves using (ine-pin)
open import denotation.EmissionSet using (coldAt)
open import simultaneous.CombSent using (hots-at)
open import simultaneous.HeldReadBack using (read-joined)
open import simultaneous.HeldBase using (Leaves; lv-out; lv-end; clear-pre)
open import simultaneous.HeldFirst using (clear-world)
open import denotation.Laws.Worlds using (inW)
open import simultaneous.Counts using (s-value; s-done)
open import simultaneous.Routed using (cl-end; cl-done)
open import simultaneous.HeldJoin using () renaming (Joined to JoinedRun)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.Bool using (if_then_else_)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; count; reader; annotate; annStep; joinStep; concatˢ; elab; undone)

-- A position past one below a row is past the row.
below-≺ : ∀ y xs {w} → (y ⊕ xs) ≺ w → y ≺ w
below-≺ y []       {w} h = subst (_≺ w) (⊕-identityʳ y) h
below-≺ y (l ∷ xs) {w} h = ≺-trans {y} {y ⊕ (l ∷ xs)} {w} (≺-ext y xs) h

-- Past one position below a row and not past another, a position lies below the row.
sandwich : ∀ y zs zs′ {w} → (y ⊕ zs) ≺ w → w ≼ (y ⊕ zs′) → Σ Path λ ys → w ≡ y ⊕ ys
sandwich y zs zs′ {w} a b =
  [ (λ lt → <ᵖ-between y w zs′ (from≺ y w (below-≺ y zs a)) (from≺ w (y ⊕ zs′) lt)) , (λ eq → zs′ , eq) ]′ (≼-split {w} {y ⊕ zs′} b)

-- The first row of a run has few rows before it and is the least past its cursor.
run-head : ∀ {A} {t : EmissionSet A} {c q e rs} → Run t c ((q , e) ∷ rs) → Few t q × Least t c q
run-head ((((_ , _) , fk) , _ , lst) ∷ _) = fk , lst

-- EVERY ROW OF THE ANNOTATION LIES UNDER A SOURCE ROW, or under its
-- connect body: the body's own steps, the concat's, lie under no source
-- row.  Its scan and map keep their source's positions; the connect's
-- subject rows lie under the source's, its body's under the concat's
-- outer, or under the hot reading of the source and that reading's ends.
module AnnUnder {X} {d : Den (AIE X)} {cs} (b : Bound d cs) where
  module A = AnnConn b

  rl0 : ∀ {k} → Rl k k
  rl0 {k} = [] , sym (⊕-identityʳ k)

  σ-u : ∀ {k e} → A.σ k e → Under b k
  σ-u {k} x with A.MR.unmap x
  ... | e₀ , sk , _ = inj₁ (k , e₀ , rl0 , sk)

  hr-u : ∀ {k e} → A.HR.Rd k e → Under b k
  hr-u (r-shown (x , _) _ _ , _) = under-ext b ([ sub A.sb ] , refl) (σ-u x)
  hr-u (heard (x , _) _ , _)    = under-ext b ([ sub A.sb ] , refl) (σ-u x)
  hr-u (r-ended (x , _) _ , _)  = under-ext b ([ sub A.sb ] , refl) (σ-u x)
  hr-u (r-late _ _ , _)         = inj₂ (Rl-trans ([ last ] , refl) (Rl-trans ([ ix 1 ] , refl) ([ ix 0 ] , refl)))

  u-u : ∀ {k e} → A.CT.U k e → Under b k
  u-u (A.CT.src y _) = hr-u (A.to y)
  u-u (A.CT.hnd y)   = under-ext b ([ ix 0 ] , refl) (hr-u (A.to y))
  u-u (A.CT.mk y)    = under-ext b (Rl-trans ([ ix 0 ] , refl) ([ ix 1 ] , refl)) (hr-u (A.to y))
  u-u (A.CT.fin y)   = under-ext b (Rl-trans ([ last ] , refl) ([ ix 1 ] , refl)) (hr-u (A.to y))

  base-u : ∀ {k} → k ∈ A.CT.base → Rl k (body b)
  base-u (here refl)                 = Rl-trans ([ ix 0 ] , refl) ([ ix 0 ] , refl)
  base-u (there (here refl))         = Rl-trans ([ ix 0 ] , refl) ([ ix 1 ] , refl)
  base-u (there (there (here refl))) = [ last ] , refl

  c-u : ∀ {k e} → A.CT.C k e → Under b k
  c-u y with A.CT.classify (proj₁ y)
  ... | inj₁ i      = inj₂ (base-u i)
  ... | inj₂ (_ , u) = u-u u

  module Cc = Connecting A.a₁ A.σ (enter (Fm (Bound.m b) (Bound.env b) (hot (Proper A.σ))) A.P₀)

  cc-u : ∀ {k e} → enter (Op.connect (Op.map just A.D) (Fm (Bound.m b) (Bound.env b))) A.a₁ k e → Under b k
  cc-u (Cc.body y , _)         = c-u y
  cc-u (Cc.burst y _ , _)      = under-ext b ([ ix 0 ] , refl) (σ-u y)
  cc-u (Cc.echo y _ _ _ , _)   = under-ext b ([ ix 0 ] , refl) (σ-u y)
  cc-u (Cc.kept y _ _ _ , _)   = under-ext b ([ ix 0 ] , refl) (σ-u y)

  cn-u : ∀ {k e} → Cn b k e → Under b k
  cn-u {k} {e} x = cc-u (subst (λ D′ → enter D′ A.a₁ k e) (ev-cn (Bound.m b) (Bound.src b) (Bound.env b)) x)

  Sa : Den (Routes × AIE X)
  Sa = Op.scan annStep z₀ (ev (Bound.m b) (CnO (Bound.src b)) (Bound.env b))

  sc-u : ∀ {k e} → enter Sa A.a₁ k e → Under b k
  sc-u (Scan.sval (Scan.acc₀ t _) , _)   = cn-u t
  sc-u (Scan.sval (Scan.acc _ t _ _) , _) = cn-u t
  sc-u (Scan.sstep t , _)                = cn-u t
  sc-u (Scan.spin t , _)                 = cn-u t
  sc-u (Scan.send t , _)                 = cn-u t

  module MA = MapRun proj₂ Sa A.a₁

  ann-u : ∀ {y e} → Ann b y e → Under b y
  ann-u {y} {e} aq with MA.unmap (subst (λ D′ → enter D′ A.a₁ y e) (ev-ann (Bound.m b) (Bound.src b) (Bound.env b)) aq)
  ... | _ , s , _ = sc-u s

ann-under : ∀ {X} {d : Den (AIE X)} {cs} (b : Bound d cs) {y e} → Ann b y e → Under b y
ann-under b = AnnUnder.ann-u b

-- A READER SHOWS NO PIN: its scan's pins are the hot's, and a hot joined
-- shows none; its lanes are `of`s.
module NoPin {X} (A : EmissionSet (AIE X)) (p : Pos) where
  D : Den (AIE X)
  D = hot (Proper A)

  Sc : Den (JS X)
  Sc = Op.scan joinStep (true , ([] , [])) D

  hot-nopin : ∀ {k r} → enter D p k (pin r) → ⊥
  hot-nopin (r-shown _ () _ , _)

  sc-nopin : ∀ {k r} → enter Sc p k (pin r) → ⊥
  sc-nopin (Scan.spin h , _) = hot-nopin h

  fl-nopin : ∀ (st : JS X) s {k r} → enter (Fl st) s k (pin r) → ⊥
  fl-nopin st s x = go x
    where
      module Mg = Merge (λ c → Op.of (if c then proj₁ (proj₂ st) else proj₂ (proj₂ st))) (enter (Op.of (true ∷ false ∷ [])) s)
      go : ∀ {k r} → enter (Fl st) s k (pin r) → ⊥
      go (Mg.opin (o , _) , _)                = ine-pin o
      go (Mg.lane _ _ ((l , _) , _) _ _ , _)  = ine-pin l
      go (Mg.left _ _ ((l , _) , _) _ _ , _)  = ine-pin l
      go (Mg.run () _ , _)

  module Mg = Merge Fl (enter Sc p)

  rd-nopin : ∀ {k r} → enter (RD D) p k (pin r) → ⊥
  rd-nopin x with rd-mg D p x
  ... | (Mg.opin y , _)               = sc-nopin y
  ... | (Mg.lane {q = q} {a = a} _ _ (l , _) _ _ , _) = fl-nopin a (q ⊕ [ ix 1 ]) l
  ... | (Mg.left {q = q} {a = a} _ _ (l , _) _ _ , _) = fl-nopin a (q ⊕ [ ix 1 ]) l
  ... | (Mg.run () _ , _)

-- A binder's hot rows are the scope's.
hots-one : ∀ {Δ X} (env : DenEnv Δ) (j : X ∈ Δ) {c} → Hots (lookup env j ∷ᵉ []ᵉ) c → Hots env c
hots-one env j {c} h with lookup env j in eq
... | hot t    = [ (λ { (_ , x) → hots-at env j eq x }) , (λ ()) ]′ h
... | coldAt _ = ⊥-elim h

-- A silent row of a reader of a hot whose rows lie under the source.
module Quiet {X} {d : Den (AIE X)} {cs} (b : Bound d cs) (t : EmissionSet (AIE X)) (u : ∀ {y e} → t y e → Under b y) (p : Pos) where
  D : Den (AIE X)
  D = hot (Proper t)

  hot-q : ∀ {k e′} → enter D p k e′ → Nl.¬ Visible e′ → Under b k
  hot-q (r-shown (aq , _) _ _ , _) _ = under-ext b ([ sub p ] , refl) (u aq)
  hot-q (heard (aq , _) _ , _)    _ = under-ext b ([ sub p ] , refl) (u aq)
  hot-q (r-ended _ _ , _)        nv′ = ⊥-elim (nv′ tt)
  hot-q (r-late _ _ , _)         nv′ = ⊥-elim (nv′ tt)

  Sc : Den (JS X)
  Sc = Op.scan joinStep (true , ([] , [])) D

  F : JS X → Den (IE X)
  F = Fl

  module Mg = Merge F (enter Sc p)

  sc-q : ∀ {k e′} → enter Sc p k e′ → Nl.¬ Visible e′ → Under b k
  sc-q (Scan.sstep h , _) nv′ = hot-q h nv′
  sc-q (Scan.spin h , _)  nv′ = hot-q h nv′
  sc-q (Scan.sval _ , _)  nv′ = ⊥-elim (nv′ tt)
  sc-q (Scan.send _ , _)  nv′ = ⊥-elim (nv′ tt)

  sc-v : ∀ {k st} → enter Sc p k (out st) → Under b k
  sc-v x with scan-out joinStep (true , ([] , [])) D p x
  ... | _ , _ , hq , _ with hot-out hq
  ...   | q₁ , (aq , _) , _ , refl = under-ext b ([ sub p ] , refl) (u aq)

  viaL : ∀ {q st k e′} → enter Sc p q (out st) → LaneOf F q st k e′ → Under b k
  viaL {q} {st} x (l , _) = under-ext b (Rl-trans (lane-in st (q ⊕ [ ix 1 ]) l) ([ ix 1 ] , refl)) (sc-v x)

  -- The reader's own end passes silent only with a lane running: none
  -- runs past a late join.
  sc-end : ∀ {c} → enter Sc p c end → Nl.¬ Mg.Done c → Under b c
  sc-end (Scan.send (r-ended (ce , _) _ , _) , _) nd = under-ext b ([ sub p ] , refl) (u ce)
  sc-end x@(Scan.send (r-late {c₀} (ce , _) cp , _) , _) nd = ⊥-elim (nd ((_ , x , ≼-refl {p ⊕ [ last ]}) , none))
    where
      none : ∀ {q a} → enter Sc p q (out a) → _ → q ≺ (p ⊕ [ last ]) → _ → Ended (LaneOf F q a) (p ⊕ [ last ])
      none xq _ _ _ with scan-out joinStep (true , ([] , [])) D p xq
      ... | _ , _ , hq , _ with hot-out hq
      ...   | q₁ , (_ , prop) , pq , refl = ⊥-elim (≺-irrefl {p} (≺-≼-≺ {p} {q₁} {p} pq (≼-trans {q₁} {c₀} {p} (prop ce) cp)))

  quiet : ∀ {k e′} → enter (Op.flatMap (mergeᶠ nothing) F Sc) p k e′ → Nl.¬ Visible e′ → Under b k
  quiet (Mg.val x , _)               _   = under-ext b ([ ix 0 ] , refl) (sc-v x)
  quiet (Mg.step x , _)              nv′ = sc-q x nv′
  quiet (Mg.opin x , _)              nv′ = sc-q x nv′
  quiet (Mg.oend _ _ , _)            nv′ = ⊥-elim (nv′ tt)
  quiet (Mg.opass x nd , _)          _   = sc-end x nd
  quiet (Mg.lane x _ L _ _ , _)      _   = viaL x L
  quiet (Mg.lend _ _ _ _ _ _ , _)    nv′ = ⊥-elim (nv′ tt)
  quiet (Mg.lpass x _ L _ _ _ , _)   _   = viaL x L
  quiet (Mg.hand _ _ _ _ () , _)
  quiet (Mg.left x _ L _ _ , _)      _   = viaL x L
  quiet (Mg.run () _ , _)
  quiet (Mg.rend () _ _ , _)
  quiet (Mg.rpass () _ _ , _)
  quiet (Mg.rhand () _ , _)

-- A SILENT ROW OF THE READER lies under a source row, or under the
-- annotation's connect body: the hot shows the body's own steps.
read-quiet : ∀ {X} {d : Den (AIE X)} {cs} (b : Bound d cs) p {y e} → enter (RD d) p y e → Nl.¬ Visible e → Under b y
read-quiet {X} b p {y} {e} r nv = Quiet.quiet b (Ann b) (ann-under b) p (rd-mg (hot (Proper (Ann b))) p (subst (λ D′ → enter (RD D′) p y e) (Bound.is b) r)) nv


sync-up : ∀ {c y} zs → Sync (c ⊕ zs) y → Sync c y
sync-up {c} {y} zs (ins , rt) =
  ⊑-inside {c} {y} (⊑-trans {c} {c ⊕ zs} {y} (zs , refl) (inside-⊑ (c ⊕ zs) y ins)) , trans rt (rootOf-ext c zs)

∈-ex : ∀ {cs c y} → c ∈ cs → Sync c y → Ex cs y
∈-ex (here refl) s = here s
∈-ex (there i)   s = there (∈-ex i s)

sub-ex : ∀ {os cs y} → (∀ {c} → c ∈ os → c ∈ cs) → Ex os y → Ex cs y
sub-ex f (here s)  = ∈-ex (f (here refl)) s
sub-ex f (there e) = sub-ex (λ i → f (there i)) e

∈-exI : ∀ {cs c y} → c ∈ cs → rootOf y ≡ rootOf c → ExI cs y
∈-exI (here refl) s = atI s
∈-exI (there i)   s = pastI (∈-exI i s)

sub-exI : ∀ {os cs y} → (∀ {c} → c ∈ os → c ∈ cs) → ExI os y → ExI cs y
sub-exI f (atI s)   = ∈-exI (f (here refl)) s
sub-exI f (pastI e) = sub-exI (λ i → f (there i)) e

-- A binder's exempt instants are its scope's.
bex-cs : ∀ {X} {d : Den (AIE X)} {cs} (b : Bound d cs) {y} → ExI (BEx b) y → ExI cs y
bex-cs b = sub-exI (λ i → Bound.under b i)

-- Two runs a row apart move their cursors alike, onto a row met.
cur-just : ∀ {A B} {R : Pos → Pos → Set} {y′ y} {e : Ev (IE A)} {rs′ : List (Pos × Ev (IE B))} {rs} → R y′ y → RowsAt R rs′ rs
         → Σ Pos λ c′ → Σ Pos λ c → cursor (just y′) rs′ ≡ just c′ × cursor (just y) rs ≡ just c × R c′ c
           × Σ (Ev (IE A)) λ e₁ → (c , e₁) ∈ (y , e) ∷ rs
cur-just {e = e} r []ᵃ = _ , _ , refl , refl , r , e , here refl
cur-just r ((r′ , _) ∷ᵃ ra) with cur-just r′ ra
... | c′ , c , e₁ , e₂ , rc , ev , i = c′ , c , e₁ , e₂ , rc , ev , there i

cur-run : ∀ {A B} {R : Pos → Pos → Set} (js : List (Pos × Ev (IE B))) (pre : List (Pos × Ev (IE A))) {y e rs rs′}
        → RowsAt R rs′ ((y , e) ∷ rs)
        → Σ Pos λ c′ → Σ Pos λ c → cursor nothing (js ++ rs′) ≡ just c′ × cursor nothing (pre ++ (y , e) ∷ rs) ≡ just c × R c′ c
          × Σ (Ev (IE A)) λ e₁ → (c , e₁) ∈ (y , e) ∷ rs
cur-run js pre {y} {e} {rs} {(y′ , e′) ∷ rsᵗ′} ((r , _) ∷ᵃ ra) with cur-just {e = e} r ra
... | c′ , c , e₁ , e₂ , rc , ev , i =
  c′ , c , trans (cursor-++ nothing js ((y′ , e′) ∷ rsᵗ′)) e₁ , trans (cursor-++ nothing pre ((y , e) ∷ rs)) e₂ , rc , ev , i

-- A row and its wrapping share a root.
rl-root : ∀ {y′ y} → Rl y′ y → rootOf y′ ≡ rootOf y
rl-root {y = y} (zs , refl) = rootOf-ext y zs

module Reader {X} {d : Den (AIE X)} {cs} (b : Bound d cs) (p : Pos) (ng : Nl.¬ Gap b p) (ep : Early p) (okr : Ok (Hots (d ∷ᵉ []ᵉ)) p) where

  open SrcLaws b using (HS; IS; past; few-vis; live; shS)

  T′ : EmissionSet (IE X)
  T′ = enter (RD d) p

  lift : ∀ {y} → Ex (s₀ b ∷ Bound.outer b) y → Ex (p ∷ cs) y
  lift {y} (here s) = there (∈-ex (Bound.under b (here refl))
    (sync-up {Bound.at b} {y} [ ix 1 ] (sync-up {Bound.at b ⊕ [ ix 1 ]} {y} [ ix 1 ] s)))
  lift (there e) = there (sub-ex (λ i → Bound.under b (there i)) e)

  exR : ∀ {y′ y} → Rl y′ y → Ex (s₀ b ∷ Bound.outer b) y → Ex (p ∷ cs) y′
  exR (zs , refl) e = lift (ex-ext zs e)

  -- The source's exempt instants are the binder's, never the reader's
  -- own subscription.
  liftI-cs : ∀ {y} → ExI (s₀ b ∷ Bound.outer b) y → ExI cs y
  liftI-cs (atI s) = ∈-exI (Bound.under b (here refl))
    (trans s (trans (rootOf-ext (Bound.at b ⊕ [ ix 1 ]) [ ix 1 ]) (rootOf-ext (Bound.at b) [ ix 1 ])))
  liftI-cs (pastI e) = sub-exI (λ i → Bound.under b (there i)) e

  -- The source's exempt instants are its binder's own.
  toB : ∀ {y} → ExI (s₀ b ∷ Bound.outer b) y → ExI (BEx b) y
  toB (atI s) = atI (trans s (trans (rootOf-ext (Bound.at b ⊕ [ ix 1 ]) [ ix 1 ]) (rootOf-ext (Bound.at b) [ ix 1 ])))
  toB (pastI e) = pastI e

  liftI : ∀ {y} → ExI (s₀ b ∷ Bound.outer b) y → ExI (p ∷ cs) y
  liftI e = pastI (liftI-cs e)

  exRI : ∀ {y′ y} → Rl y′ y → ExI (s₀ b ∷ Bound.outer b) y → ExI (p ∷ cs) y′
  exRI (zs , refl) e = liftI (exI-ext zs e)

  named : ∀ {y n} → T′ y (out (instEmit (mark begin) n)) → n ≡ nameOf y
  named x with read-row b p x
  ... | inj₁ (y₀ , _ , (zs , refl) , s , same-mark e) = trans (e refl) (trans (Held.named HS s) (sym (name-ext y₀ zs)))
  ... | inj₂ (refl , _) = refl

  ends : ∀ {y} → T′ y end → Early y
  ends x with read-end b p x
  ... | inj₁ (_ , (zs , refl) , s) = early-inst zs (Held.ends HS s)
  ... | inj₂ refl                  = early-inst [ last ] ep

  module J = Join Rl rl-root exR exRI named (read-joined b p ng) HS

  begin-end : ∀ {n : Pos} → out (instEmit {A = X} (mark begin) n) ≡ end → ⊥
  begin-end ()

  leaves-begin : ∀ {e′} {n : Pos} → Leaves e′ → e′ ≡ out (instEmit {A = X} (mark begin) n) → ⊥
  leaves-begin (lv-out s-value) ()
  leaves-begin (lv-out s-done)  ()
  leaves-begin lv-end           ()

  -- A READER KEEPS ITS SOURCE'S DEAD INSTANTS DEAD up to a row it leaves
  -- on, exempt only where its source is: the subscription's own burst
  -- exempts only rows of the joins, each a begin or an end, and past the
  -- joins a dead instant of the reader's is dead in the source.
  keeps-read : ∀ rs₁ rs₂ {y e} → Met T′ ((rs₁ ++ rs₂) ++ [ (y , e) ]) → Leaves e → proj₂ (cnt rs₁) ≡ 0
             → ∀ {yb} → (yb , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → rootOf y ≡ rootOf yb → Nl.¬ ExI (BEx b) y → ⊥
  keeps-read rs₁ rs₂ {y} {e} m lv z {yb} bi iq nx = read-joined b p ng m (go m (++-assoc rs₁ rs₂ _) lv)
    where
      nxs : ∀ {y₂} → Rl y y₂ → Nl.¬ ExI (s₀ b ∷ Bound.outer b) y₂
      nxs (zs , refl) ex = nx (toB (exI-ext zs ex))

      vy : (y , e) ∈ rs₂ ++ [ (y , e) ]
      vy = ∈-++⁺ʳ rs₂ (here refl)

      go : ∀ {rs′} → Met T′ rs′ → rs′ ≡ rs₁ ++ (rs₂ ++ [ (y , e) ]) → Leaves e → JoinedRun (Src b) Rl (p ∷ cs) rs′ → ⊥
      go m′ eq _ (j-late h) = begin-end (proj₁ (h (subst (_ ∈_) (sym eq) (∈-++⁺ˡ bi))))
      go m′ eq l (j-part h) = leaves-begin l (proj₂ (h (subst (_ ∈_) (sym eq) (∈-++⁺ʳ rs₁ vy))))
      go m′ eq (lv-out s-value) (j-read run jeq _ ra) = J.shut-read m′ run jeq ra rs₁ (rs₂ ++ [ (y , e) ]) eq z bi vy iq nxs
      go m′ eq (lv-out s-done)  (j-read run jeq _ ra) = J.shut-end-read m′ run jeq ra rs₁ (rs₂ ++ [ (y , e) ]) eq z bi vy cl-done iq nxs
      go m′ eq lv-end           (j-read run jeq _ ra) = J.shut-end-read m′ run jeq ra rs₁ (rs₂ ++ [ (y , e) ]) eq z bi vy cl-end iq nxs

  -- Rows of the source are flat: two of them below one position are one.
  src-above : ∀ {q₁ q₂ e₁ e₂} → Src b q₁ e₁ → Src b q₂ e₂ → q₁ ⊑ q₂ → q₁ ≡ q₂
  src-above {q₁} _  _  ([] , eq)     = sym (trans eq (⊕-identityʳ q₁))
  src-above      s₁ s₂ (_ ∷ _ , refl) = ⊥-elim (InvAt.flat IS s₁ s₂)

  src-one : ∀ {y q₁ q₂ e₁ e₂} → Src b q₁ e₁ → Src b q₂ e₂ → Rl y q₁ → Rl y q₂ → q₁ ≡ q₂
  src-one {q₁ = q₁} {q₂} s₁ s₂ r₁ r₂ = [ src-above s₁ s₂ , (λ h → sym (src-above s₂ s₁ h)) ]′ (⊑-cmp q₁ q₂ r₁ r₂)

  -- WHERE THE SOURCE'S BEGIN STANDS for a reader's begin `yb`: in every
  -- cut of the source holding a row `yb` lies below.
  BeganBy : Pos → Pos → Pos → Set
  BeganBy w ys yb = ∀ {X₀ r₂ q₀ e′} → Met (Src b) (X₀ ++ r₂) → (q₀ , e′) ∈ X₀ → Rl yb q₀ → (ys , out (instEmit (mark begin) (nameOf w))) ∈ X₀

  -- The source's begin itself, for a begin below it.
  by-src : ∀ {w ys yb} → Src b ys (out (instEmit (mark begin) (nameOf w))) → Rl yb ys → BeganBy w ys yb
  by-src sy rb {X₀} {e′ = e′} run iq rq = subst (_∈ X₀) (cong₂ _,_ q≡ (InvAt.func IS (subst (λ v → Src b v e′) q≡ sq) sy)) iq
    where
      sq : Src b _ e′
      sq = proj₁ (run-row run (∈-++⁺ˡ iq))

      q≡ = src-one sq sy rq rb

  -- A begin at or before the subscription, for any begin of the reader:
  -- that lies past the subscription, so below a source row past the begin.
  by-late : ∀ {w ys yb} → Src b ys (out (instEmit (mark begin) (nameOf w))) → Nl.¬ (p ≺ ys) → p ≺ yb → BeganBy w ys yb
  by-late {w} {ys} {yb} sy np pyb {X₀} {r₂} {q₀} {e′} run iq (zs , refl) = in-X (run-has-ex run sy tt tt ysq (∈-++⁺ˡ iq))
    where
      sq : Src b q₀ e′
      sq = proj₁ (run-row run (∈-++⁺ˡ iq))

      ysb : ys ≺ (q₀ ⊕ zs)
      ysb = ≼-≺-≺ {ys} {p} {q₀ ⊕ zs} ([ (λ l → l) , (λ pl → ⊥-elim (np pl)) ]′ (≼-or-≻ ys p)) pyb

      ysq : ys ≼ q₀
      ysq qy = ≺-irrefl {ys} (≺-trans {ys} {q₀ ⊕ zs} {ys} ysb (Equivalence.from T-≡ (<ᵖ-apart q₀ ys zs (Equivalence.to T-≡ qy) noext)))
        where
          noext : ∀ ks → ys ≡ q₀ ⊕ ks → ⊥
          noext []       eq = ≺-irrefl {q₀} (subst (q₀ ≺_) (trans eq (⊕-identityʳ q₀)) qy)
          noext (_ ∷ _)  eq = InvAt.flat IS sq (subst (λ v → Src b v _) eq sy)

      in-X : (Σ (Ev (IE X)) λ e″ → (ys , e″) ∈ X₀ ++ r₂) → (ys , out (instEmit (mark begin) (nameOf w))) ∈ X₀
      in-X (e″ , i) = [ (λ i₀ → subst (λ v → (ys , v) ∈ X₀) (InvAt.func IS (proj₁ (run-row run (∈-++⁺ˡ i₀))) sy) i₀)
                      , (λ i₂ → ⊥-elim (ysq (run-order X₀ run iq i₂))) ]′ (∈-++⁻ X₀ i)

  -- A SOURCE RUN CUT WHERE IT HOLDS NOTHING, past a row the reader's begin
  -- lies below and before the row its leaving row lies below, has the
  -- source's begin before the cut.
  keep-cut : ∀ {w e₁ ys} → Src b w e₁
           → (∀ rs₁ rs₂ → Met (Src b) ((rs₁ ++ rs₂) ++ [ (w , e₁) ]) → proj₂ (cnt rs₁) ≡ 0
               → (ys , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥)
           → ∀ {y} {e : Ev (IE X)} {yb} → Rl y w → nameOf w ≡ nameOf yb → BeganBy w ys yb → ∀ X₀ r₂ → Met (Src b) (X₀ ++ r₂)
           → (Σ Pos λ q₀ → Σ (Ev (IE X)) λ e′ → (q₀ , e′) ∈ X₀ × Rl yb q₀) → nameOf yb ≡ proj₁ (cnt X₀) → proj₂ (cnt X₀) ≡ 0
           → (Σ Pos λ y₂ → Σ (Ev (IE X)) λ e₂ → (y₂ , e₂) ∈ r₂ × Rl y y₂ × EvSame e e₂) → ⊥
  keep-cut {w} {e₁} {ys} sw ks {y} {e} {yb} yw nw by X₀ r₂ run (q₀ , e′ , iq , rq) nx z (y₂ , e₂ , i₂ , ry , _) =
    cut (∈-∃++ (subst (_∈ r₂) (cong₂ _,_ y₂≡ e₂≡) i₂))
    where
      s₂ : Src b y₂ e₂
      s₂ = proj₁ (run-row run (∈-++⁺ʳ X₀ i₂))

      y₂≡ : y₂ ≡ w
      y₂≡ = src-one s₂ sw ry yw

      e₂≡ : e₂ ≡ e₁
      e₂≡ = InvAt.func IS (subst (λ v → Src b v e₂) y₂≡ s₂) sw

      bq : (ys , out (instEmit (mark begin) (proj₁ (cnt X₀)))) ∈ X₀
      bq = subst (λ n → (ys , out (instEmit (mark begin) n)) ∈ X₀) (trans nw nx) (by run iq rq)

      cut : (Σ _ λ a → Σ _ λ c → r₂ ≡ a ++ [ (w , e₁) ] ++ c) → ⊥
      cut (a , c , refl) =
        ks X₀ a (run-prefix ((X₀ ++ a) ++ [ (w , e₁) ])
                  (subst (Met (Src b)) (sym (trans (++-assoc (X₀ ++ a) [ (w , e₁) ] c) (++-assoc X₀ a ((w , e₁) ∷ c)))) run)) z bq

  -- Past the joins, the reader's begin is the source's: a join lies below
  -- the source's first row met, and a row past them below a source row.
  keep-past : ∀ {w e₁ ys} → Src b w e₁
            → (∀ rs₁ rs₂ → Met (Src b) ((rs₁ ++ rs₂) ++ [ (w , e₁) ]) → proj₂ (cnt rs₁) ≡ 0
                → (ys , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥)
            → ∀ {y e yb} → Rl y w → nameOf w ≡ nameOf yb → BeganBy w ys yb
            → ∀ {pre y₀ e₀ rs js rs₁′} → Met (Src b) (pre ++ (y₀ , e₀) ∷ rs) → L.map proj₂ js ≡ L.map out (jl (cnt pre) e₀)
            → (∀ {q e′} → (q , e′) ∈ js → Rl q y₀) → RowsAt Rl rs₁′ ((y₀ , e₀) ∷ rs)
            → ∀ r₁′ r₂′ → js ++ rs₁′ ≡ r₁′ ++ r₂′ → proj₂ (cnt r₁′) ≡ 0 → proj₁ (cnt r₁′) ≡ nameOf yb
            → (yb , out (instEmit (mark begin) (proj₁ (cnt r₁′)))) ∈ r₁′ → (y , e) ∈ r₂′ → ⊥
  keep-past sw ks {y} {e} {yb} yw nw by {pre} {y₀} {e₀} {rs} {js} {rs₁′} run jeq jr ra r₁′ r₂′ eq z nyb bi vy
    with ++-split js rs₁′ r₁′ r₂′ eq
  ... | inj₂ (_ , js≡ , _) =
    zero-suc (trans (sym z) (proj₂ (begins-held (λ i → js-begins {r = cnt pre} {e₀} jeq (subst (_ ∈_) (sym js≡) (∈-++⁺ˡ i))) bi)))
  ... | inj₁ (r₁″ , refl , e₂) with splitAt ra r₁″ r₂′ e₂
  ...   | [] , _ , _ , []ᵃ , _ =
    zero-suc (trans (sym z) (proj₂ (begins-held {rs = js ++ []} (λ i → js-begins {r = cnt pre} {e₀} jeq (subst (_ ∈_) (++-identityʳ js) i)) bi)))
  ...   | (y₁ , e₁′) ∷ r₁ᵗ , r₂ , eq₂ , ra₁ , ra₂ with Past.sim-split Rl (Src b) {pre} jeq eq₂ ra₁ (λ ())
  ...     | inj₂ (_ , _ , nb) = lookup nb (out-in bi) is-begin
  ...     | inj₁ ceq =
    keep-cut sw ks yw nw by (pre ++ (y₁ , e₁′) ∷ r₁ᵗ) r₂
      (subst (Met (Src b)) (trans (cong (pre ++_) eq₂) (sym (++-assoc pre ((y₁ , e₁′) ∷ r₁ᵗ) r₂))) run)
      (located (∈-++⁻ js bi)) (trans (sym nyb) (cong proj₁ ceq)) (trans (sym (cong proj₂ ceq)) z) (rowAt ra₂ vy)
    where
      located : (yb , out (instEmit (mark begin) (proj₁ (cnt (js ++ r₁″))))) ∈ js ⊎ (yb , out (instEmit (mark begin) (proj₁ (cnt (js ++ r₁″))))) ∈ r₁″
              → Σ Pos λ q₀ → Σ (Ev (IE X)) λ e′ → (q₀ , e′) ∈ pre ++ (y₁ , e₁′) ∷ r₁ᵗ × Rl yb q₀
      located (inj₁ i) = y₁ , e₁′ , ∈-++⁺ʳ pre (here refl) , subst (Rl yb) (sym (proj₁ (head-eq {rr = r₁ᵗ} eq₂))) (jr i)
      located (inj₂ i) = let (q , x , iq , rq , _) = memAt ra₁ i in q , out x , ∈-++⁺ʳ pre iq , rq

  -- A READER KEEPS ITS SOURCE'S KEPT BEGIN: below a source row it leaves
  -- on, a begin below the source's begin has a count that never falls to
  -- nothing, when the source's begin has one up to that row.
  keep-read : ∀ {w e₁ ys} → Src b w e₁ → Src b ys (out (instEmit (mark begin) (nameOf w)))
            → (∀ rs₁ rs₂ → Met (Src b) ((rs₁ ++ rs₂) ++ [ (w , e₁) ]) → proj₂ (cnt rs₁) ≡ 0
                → (ys , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥)
            → ∀ {y e} → Rl y w → Leaves e → ∀ {yb} → Rl yb ys
            → ∀ rs₁ rs₂ → Met T′ ((rs₁ ++ rs₂) ++ [ (y , e) ]) → proj₂ (cnt rs₁) ≡ 0
            → (yb , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥
  keep-read {w} sw sy ks {y} {e} yw lv {yb} rb rs₁ rs₂ m z bi = read-joined b p ng m (go (++-assoc rs₁ rs₂ _) lv)
    where
      vy : (y , e) ∈ rs₂ ++ [ (y , e) ]
      vy = ∈-++⁺ʳ rs₂ (here refl)

      nyb : proj₁ (cnt rs₁) ≡ nameOf yb
      nyb = named (proj₁ (run-row m (∈-++⁺ˡ (∈-++⁺ˡ bi))))

      go : ∀ {rs′} → rs′ ≡ rs₁ ++ (rs₂ ++ [ (y , e) ]) → Leaves e → JoinedRun (Src b) Rl (p ∷ cs) rs′ → ⊥
      go eq _ (j-late h) = begin-end (proj₁ (h (subst (_ ∈_) (sym eq) (∈-++⁺ˡ bi))))
      go eq l (j-part h) = leaves-begin l (proj₂ (h (subst (_ ∈_) (sym eq) (∈-++⁺ʳ rs₁ vy))))
      go eq _ (j-read run jeq jr ra) =
        keep-past sw ks yw (trans (Held.named HS sy) (sym (nameOf-rl rb))) (by-src {w = w} sy rb) run jeq jr ra rs₁ (rs₂ ++ [ (y , e) ]) eq z nyb bi vy

  -- A READER KEEPS A BEGIN OF ITS OWN PAST ITS SOURCE'S KEPT BEGIN, that
  -- begin at or before the subscription: below a source row it leaves
  -- on, a begin of that row's name has a count that never falls to
  -- nothing, when the source's begin has one up to that row.
  keep-late : ∀ {w e₁ ys} → Src b w e₁ → Src b ys (out (instEmit (mark begin) (nameOf w)))
            → (∀ rs₁ rs₂ → Met (Src b) ((rs₁ ++ rs₂) ++ [ (w , e₁) ]) → proj₂ (cnt rs₁) ≡ 0
                → (ys , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥)
            → Nl.¬ (p ≺ ys) → ∀ {y e} → Rl y w → Leaves e → ∀ {yb} → nameOf w ≡ nameOf yb
            → ∀ rs₁ rs₂ → Met T′ ((rs₁ ++ rs₂) ++ [ (y , e) ]) → proj₂ (cnt rs₁) ≡ 0
            → (yb , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥
  keep-late {w} sw sy ks np {y} {e} yw lv {yb} nw rs₁ rs₂ m z bi = read-joined b p ng m (go (++-assoc rs₁ rs₂ _) lv)
    where
      vy : (y , e) ∈ rs₂ ++ [ (y , e) ]
      vy = ∈-++⁺ʳ rs₂ (here refl)

      tb : T′ yb (out (instEmit (mark begin) (proj₁ (cnt rs₁))))
      tb = proj₁ (run-row m (∈-++⁺ˡ (∈-++⁺ˡ bi)))

      nyb : proj₁ (cnt rs₁) ≡ nameOf yb
      nyb = named tb

      pyb : p ≺ yb
      pyb = let (q₁ , _ , _ , _ , pq , (zs , eq) , _) = read-at b p tb
            in subst (p ≺_) (sym eq) (≺-≼-≺ {p} {q₁} {(q₁ ⊕ [ sub p ]) ⊕ zs} pq (⊑-≼ (⊑-trans {q₁} {q₁ ⊕ [ sub p ]} {(q₁ ⊕ [ sub p ]) ⊕ zs} (⊑-snoc⁺ q₁) (zs , refl))))

      go : ∀ {rs′} → rs′ ≡ rs₁ ++ (rs₂ ++ [ (y , e) ]) → Leaves e → JoinedRun (Src b) Rl (p ∷ cs) rs′ → ⊥
      go eq _ (j-late h) = begin-end (proj₁ (h (subst (_ ∈_) (sym eq) (∈-++⁺ˡ bi))))
      go eq l (j-part h) = leaves-begin l (proj₂ (h (subst (_ ∈_) (sym eq) (∈-++⁺ʳ rs₁ vy))))
      go eq _ (j-read run jeq jr ra) = keep-past sw ks yw nw (by-late {w = w} sy np pyb) run jeq jr ra rs₁ (rs₂ ++ [ (y , e) ]) eq z nyb bi vy

  quiet : ∀ {y} → Under b y
        → (Σ Pos λ y₀ → Σ (Ev (IE X)) λ e₀ → Rl y y₀ × Src b y₀ e₀) ⊎ y ≡ p ⊕ [ last ] ⊎ Rl y (body b)
  quiet (inj₁ s) = inj₁ s
  quiet (inj₂ r) = inj₂ (inj₂ r)

  -- Every row of the reader lies under a row of the source, is its own
  -- end, or lies under the annotation's connect body.
  under : ∀ {y e} → T′ y e → (Σ Pos λ y₀ → Σ (Ev (IE X)) λ e₀ → Rl y y₀ × Src b y₀ e₀) ⊎ y ≡ p ⊕ [ last ] ⊎ Rl y (body b)
  under {e = out x} r with read-row b p r
  ... | inj₁ (y₀ , x₀ , ry , s , _)  = inj₁ (y₀ , out x₀ , ry , s)
  ... | inj₂ (_ , y₀ , e₀ , ry , s) = inj₁ (y₀ , e₀ , ry , s)
  under {e = end} r with read-end b p r
  ... | inj₁ (y₀ , ry , s) = inj₁ (y₀ , end , ry , s)
  ... | inj₂ eq            = inj₂ (inj₁ eq)
  under {e = skip}  r = quiet (read-quiet b p r (λ ()))
  under {e = pin _} r = quiet (read-quiet b p r (λ ()))

  ----------------------------------------------------------------------
  -- Idle

  -- PAST THE JOINS THE READER IDLES WHERE ITS SOURCE DOES: a position
  -- below a source row past the cursor takes that row's route; one below
  -- none has few source rows before it, each shown below itself, and is
  -- past none of the source's rows the reader is not past.
  module IdleRead {pre y₀ e₀ rs js rs₁′} (run : Met (Src b) (pre ++ (y₀ , e₀) ∷ rs)) (ra : RowsAt Rl rs₁′ ((y₀ , e₀) ∷ rs))
                  (m : Met T′ (js ++ rs₁′)) (ne′ : ∀ {c} → (c , end) ∈ js ++ rs₁′ → ⊥) {w} (F : Few T′ w)
                  (aw : After (cursor nothing (js ++ rs₁′)) w)
                  (lw : ∀ {y e} → T′ y e → Visible e → After (cursor nothing (js ++ rs₁′)) y → w ≼ y) where

    S : List (Pos × Ev (IE X))
    S = pre ++ (y₀ , e₀) ∷ rs

    ne : ∀ {c} → (c , end) ∈ S → ⊥
    ne i = [ pre-noend pre (run-prefix (pre ++ [ (y₀ , e₀) ]) (subst (Met (Src b)) (sym (++-assoc pre [ (y₀ , e₀) ] rs)) run))
           , (λ j → ne′ (∈-++⁺ʳ js (proj₁ (proj₂ (endAt ra j))))) ]′ (∈-++⁻ pre i)

    I : Idle (Src b)
    I = Held.idle HS

    module At {c ws e₁} (ec′ : cursor nothing (js ++ rs₁′) ≡ just (c ⊕ ws)) (ec : cursor nothing S ≡ just c)
              (i₁ : (c , e₁) ∈ (y₀ , e₀) ∷ rs) where

      sc : Src b c e₁
      sc = proj₁ (run-row run (∈-++⁺ʳ pre i₁))

      vc : Visible e₁
      vc = proj₂ (run-row run (∈-++⁺ʳ pre i₁))

      -- The reader's row at its cursor.
      rc-of : nothing ≡ just (c ⊕ ws) ⊎ Σ (Ev (IE X)) (λ e → (c ⊕ ws , e) ∈ js ++ rs₁′) → Σ (Ev (IE X)) λ e → T′ (c ⊕ ws) e
      rc-of (inj₁ ())
      rc-of (inj₂ (e , i)) = e , proj₁ (run-row m i)

      rc : Σ (Ev (IE X)) λ e → T′ (c ⊕ ws) e
      rc = rc-of (cursor-in nothing (js ++ rs₁′) ec′)

      cw : c ≺ w
      cw = below-≺ c ws (subst (λ x → After x w) ec′ aw)

      -- Past the cursor, a source row and every row below it are past the reader's.
      aft : ∀ {k e} zs → Src b k e → c ≺ k → After (cursor nothing (js ++ rs₁′)) (k ⊕ zs)
      aft {k} zs sk ck = subst (λ x → After x (k ⊕ zs)) (sym ec′)
        (≺-≼-≺ {c ⊕ ws} {k} {k ⊕ zs} (past ws sc sk ck) (⊑-≼ {k} {k ⊕ zs} (zs , refl)))

      shown : ∀ {k e} → Src b k e → c ≺ k → Few (Src b) k → (∀ {c₁} → Src b c₁ end → k ≼ c₁) → k ≺ w
            → (Σ Path (λ ys → w ≡ k ⊕ ys) → ⊥) → (Silent e → ∀ {y} → Rl y k → Few T′ y)
            → Nl.¬ Nl.¬ (Σ Path λ zs → Σ (Ev (IE X)) λ e′ → T′ (k ⊕ zs) e′ × (Visible e → Visible e′) × After (cursor nothing (js ++ rs₁′)) (k ⊕ zs))
      shown {k} {e} sk ck fk lv _ _ fz h = read-shows b p ng (proj₂ rc) (past ws sc sk ck) sk fk lv fz λ x → h (with-aft x)
        where
          with-aft : Σ Path (λ zs → Σ (Ev (IE X)) λ e′ → T′ (k ⊕ zs) e′ × (Visible e → Visible e′))
                   → Σ Path λ zs → Σ (Ev (IE X)) λ e′ → T′ (k ⊕ zs) e′ × (Visible e → Visible e′) × After (cursor nothing (js ++ rs₁′)) (k ⊕ zs)
          with-aft (zs , e′ , r , v) = zs , e′ , r , v , aft zs sk ck

      open IdleAt b run ne ec (∈-++⁺ʳ pre i₁) T′ (λ y _ → After (cursor nothing (js ++ rs₁′)) y) F cw lw shown using (goal) public

    goal : Goal S w
    goal = at (cur-run js pre ra)
      where
        at : Σ Pos (λ c′ → Σ Pos λ c → cursor nothing (js ++ rs₁′) ≡ just c′ × cursor nothing S ≡ just c × Rl c′ c
                    × Σ (Ev (IE X)) λ e₁ → (c , e₁) ∈ (y₀ , e₀) ∷ rs) → Goal S w
        at (_ , c , ec′ , ec , (ws , refl) , e₁ , i₁) = At.goal {c} {ws} {e₁} ec′ ec i₁

  -- PAST THE JOINS, the source's route; holding nothing, a count of none.
  read-goal : ∀ {rs′ pre y₀ e₀ rs js rs₁′ w} → rs′ ≡ js ++ rs₁′ → Met (Src b) (pre ++ (y₀ , e₀) ∷ rs)
            → L.map proj₂ js ≡ L.map out (jl (cnt pre) e₀) → RowsAt Rl rs₁′ ((y₀ , e₀) ∷ rs)
            → Met T′ rs′ → (∀ {c} → (c , end) ∈ rs′ → ⊥) → Few T′ w → After (cursor nothing rs′) w
            → (∀ {y e} → T′ y e → Visible e → After (cursor nothing rs′) y → w ≼ y) → Goal rs′ w
  read-goal {pre = pre} {y₀} {e₀} {rs} {js} {rs₁′} {w} refl run jeq ra m ne′ F aw lw =
    sim-case (Past.sim-split Rl (Src b) {pre} jeq {r₂ = []} (sym (++-identityʳ _)) ra (λ ()))
    where
      sim-case : Sim (cnt (js ++ rs₁′)) (cnt (pre ++ (y₀ , e₀) ∷ rs)) (values (js ++ rs₁′)) → Goal (js ++ rs₁′) w
      sim-case (inj₁ ceq)         = subst (λ r → proj₂ r ≡ 0 ⊎ proj₁ r ≡ nameOf w) (sym ceq) (IdleRead.goal run ra m ne′ F aw lw)
      sim-case (inj₂ (z , _ , _)) = inj₁ z

  -- A run of joins alone names the source's route at the row they join,
  -- which the source's idle names: the position lies below that row.
  name-of : ∀ (ys : List (Pos × Ev (IE X))) q {e} x n → e ≡ out x → x ≡ instEmit (mark begin) n → proj₁ (cnt (ys ++ [ (q , e) ])) ≡ n
  name-of ys q _ n refl refl = trans (cong proj₁ (cnt-++ ys [ (q , out (instEmit (mark begin) n)) ])) (begin-name {A = X} (cnt ys) n)

  part-goal : ∀ {rs′ ys q e w} → rs′ ≡ ys ++ [ (q , e) ] → Met T′ rs′ → Begins rs′ → (∀ {c} → (c , end) ∈ rs′ → ⊥) → Few T′ w
            → After (cursor nothing rs′) w → (∀ {y e′} → T′ y e′ → Visible e′ → After (cursor nothing rs′) y → w ≼ y) → Goal rs′ w
  part-goal {rs′} {ys} {q} {e} {w} eq m bs ne′ F aw lw = [ from-part , from-further ]′ (read-part b p ng m bs qi)
    where
      qi : (q , e) ∈ rs′
      qi = subst ((q , e) ∈_) (sym eq) (∈-++⁺ʳ ys (here refl))

      from-further : Further b rs′ → Goal rs′ w
      from-further (further eq′ run jeq _ ra) = read-goal eq′ run jeq ra m ne′ F aw lw

      from-part : Part b p rs′ → Goal rs′ w
      from-part (sc₁ , w₁ , e₁ , S₀ , js , mS , jeq , pr , rl , u , e′ , ru , vu , au , rlu) =
        [ (λ z → ⊥-elim (zero-suc (trans (sym z) (proj₂ (proj₂ ji)))))
        , (λ nq → inj₂ (trans nm (trans nq (sym nw)))) ]′
          (Held.idle HS (run-prefix sc₁ mS) ne₁ (proj₁ hd) (proj₁ (proj₂ hd)) (proj₂ (proj₂ hd)))
        where
          hd = run-head (run-tail sc₁ mS)

          ne₁ : ∀ {c} → (c , end) ∈ sc₁ → ⊥
          ne₁ = pre-noend sc₁ (run-prefix (sc₁ ++ [ (w₁ , e₁) ]) (subst (Met (Src b)) (sym (++-assoc sc₁ [ (w₁ , e₁) ] S₀)) mS))

          mo = mem-of jeq (pre-∈ pr qi)
          ji = jl-in (cnt sc₁) e₁ (proj₂ (proj₂ mo))

          nm : proj₁ (cnt rs′) ≡ proj₁ (cnt sc₁)
          nm = subst (λ r → proj₁ (cnt r) ≡ proj₁ (cnt sc₁)) (sym eq) (name-of ys q (proj₁ mo) (proj₁ (cnt sc₁)) (proj₁ (proj₂ mo)) (proj₁ ji))

          rq = rl qi
          sw = sandwich w₁ (proj₁ rq) (proj₁ rlu)
                 (subst (_≺ w) (proj₂ rq) (subst (λ x → After x w) (trans (cong (cursor nothing) eq) (cursor-snoc nothing ys)) aw))
                 (subst (w ≼_) (proj₂ rlu) (lw ru vu au))

          nw : nameOf w ≡ nameOf w₁
          nw = trans (cong nameOf (proj₂ sw)) (name-ext w₁ (proj₁ sw))

  part-any : ∀ {rs′ w} → (rs′ ≡ [] ⊎ Σ _ λ ys → Σ _ λ y → rs′ ≡ ys ++ [ y ]) → Met T′ rs′ → Begins rs′ → (∀ {c} → (c , end) ∈ rs′ → ⊥)
           → Few T′ w → After (cursor nothing rs′) w → (∀ {y e} → T′ y e → Visible e → After (cursor nothing rs′) y → w ≼ y) → Goal rs′ w
  part-any {w = w} (inj₁ eq)                  _ _ _   _ _  _  = subst (λ r → Goal r w) (sym eq) (inj₁ refl)
  part-any         (inj₂ (ys , (q , e) , eq)) m h ne′ F aw lw = part-goal eq m h ne′ F aw lw

  late-goal : ∀ {rs′ : List (Pos × Ev (IE X))} {w} → (∀ {y e} → (y , e) ∈ rs′ → e ≡ end × Ex (p ∷ cs) y) → (∀ {c} → (c , end) ∈ rs′ → ⊥) → Goal rs′ w
  late-goal {[]}           _ _  = inj₁ refl
  late-goal {(y , e) ∷ _} h ne′ = ⊥-elim (ne′ (here (cong (y ,_) (sym (proj₁ (h (here refl)))))))

  -- THE READER IDLES AS ITS SOURCE DOES: past its joins on the source's
  -- route, and on joins alone on the route the source idles at the row
  -- they join.
  idle : Idle T′
  idle {rs′} m ne′ {w} F aw lw with read-back b p ng m
  ... | inj₂ ((_ , ei) , _)     = ⊥-elim (ne′ ei)
  ... | inj₁ (j-late h)          = late-goal {rs′} {w} h ne′
  ... | inj₁ (j-part h)          = part-any (snoc-view rs′) m h ne′ F aw lw
  ... | inj₁ (j-read run jeq _ ra) = read-goal refl run jeq ra m ne′ F aw lw

  held : Held T′ (p ∷ cs)
  held = record
    { named   = named
    ; covered = J.covered′
    ; exact   = J.exact′
    ; routing = routing
    ; shut    = J.shut′
    ; shut-end = J.shut-end′
    ; early   = early
    ; ends    = ends
    ; done    = done
    ; late    = late
    ; idle    = idle }
    where
      routing : ∀ {y m n} → T′ y (out (instEmit (mark m) n)) → Routing m
      routing x with read-row b p x
      ... | inj₁ (_ , _ , _ , s , same-mark _) = Held.routing HS s
      ... | inj₂ (refl , _) = r-begin
      early : ∀ {y a n} → T′ y (out (instEmit (value a) n)) → Early y
      early x with read-row b p x
      ... | inj₁ (_ , _ , (zs , refl) , s , same-value) = early-inst zs (Held.early HS s)
      ... | inj₂ (() , _)
      done : ∀ {y n} → T′ y (out (instEmit (mark completed) n)) → Early y
      done x with read-row b p x
      ... | inj₁ (_ , _ , (zs , refl) , s , same-mark _) = early-inst zs (Held.done HS s)
      ... | inj₂ (() , _)
      late : ∀ {y n} → T′ y (out (instEmit (mark over) n)) → Valued (rootOf y) × opos (rootOf y) ⊑ y
      late x with read-row b p x
      ... | inj₁ (y₀ , _ , (zs , refl) , s , same-mark _) =
        let (v , o) = Held.late HS s
        in subst (λ r → Valued r × opos r ⊑ (y₀ ⊕ zs)) (sym (rootOf-ext y₀ zs)) (v , ⊑-trans o (zs , refl))
      ... | inj₂ (() , _)

-- A READER'S ROWS A LANE CAN HANG ON ARE ADMISSIBLE: each lies below the
-- reader's join on a binder's annotated row past its subscription.  That
-- row lies outside every gap, and the join is in the reader's world, so
-- a gap below it would hang its `nothing`, a hot row, in the world.
module ReadPlaced {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs)
                  {A} (i : A ∈ Γ) {p} (ok : Ok (Hots env) p) (fr : Fresh eh p) where

  b = EnvHeld.bound eh i

  vis : ∀ {X} {e : Ev (AIE X)} → AShown e → Visible e
  vis a-value = tt
  vis a-end   = tt

  pr : ∀ {q e} → Ann b q e → AShown e → Proper (Ann b) q e
  pr a sh = a , λ ce cq → pinby-vis (vis sh) (InvAt.quiet IB ce a cq)
    where
      IB = inv-ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b) (Bound.good b) (Bound.at b ⊕ [ ix 1 ]) (ok-step (Bound.at b) (Bound.ok b))

  hy : ∀ {q e} → Ann b q e → AShown e → Hots env q
  hy a sh = hots-at env (ρ (∈-map⁺ AIE i)) (Bound.is b) (pr a sh)

  joined : ∀ {q₁ e} → Ann b q₁ e → AShown e → p ≺ q₁ → ∀ ws → Fresh eh ((q₁ ⊕ [ sub p ]) ⊕ ws)
  joined {q₁} a sh pq ws = apart-all (λ j → off j) , (λ {c} ci → ≺-trans {c} {p} {(q₁ ⊕ [ sub p ]) ⊕ ws} (proj₁ (proj₂ fr) ci) (≺-trans {p} {q₁} {(q₁ ⊕ [ sub p ]) ⊕ ws} pq lt))
                        , clear-pre eh (q₁ ⊕ [ sub p ]) ws (clear-world eh ok (proj₁ (proj₂ (proj₂ fr))) (inW w))
                        , OffAt.off-ext eh (o₁ , OffAt.above-snoc eh (each-all λ k {yb} {x} → EnvHeld.above eh k i (_ , pr a sh) {yb} {x}) o₁)
                            (λ k → ≺-trans {Bound.at (EnvHeld.bound eh k)} {p} {q₁ ⊕ [ sub p ]} (OffAt.fresh-at eh fr k) (≺-trans {p} {q₁} {q₁ ⊕ [ sub p ]} pq (≺-ext q₁ []))) ws
    where
      o₁ : Off₁ eh (q₁ ⊕ [ sub p ])
      o₁ = OffAt.src-by eh (proj₁ (proj₂ (proj₂ (proj₂ fr))))
      lt : q₁ ≺ ((q₁ ⊕ [ sub p ]) ⊕ ws)
      lt = subst (q₁ ≺_) (sym (⊕-assoc q₁ [ sub p ] ws)) (≺-ext q₁ ws)
      w : W (Hots env) p (q₁ ⊕ [ sub p ])
      w = join (inj₁ (hy a sh)) here pq
      off : ∀ {Y} (j : Y ∈ Γ) → Nl.¬ Gap (EnvHeld.bound eh j) ((q₁ ⊕ [ sub p ]) ⊕ ws)
      off j (c , r , an , h , nl) with ⊑-cmp (c ⊕ [ ix 1 ]) (q₁ ⊕ [ sub p ]) h (ws , refl)
      ... | inj₂ qc = proj₂ ok (ann-hot eh j an) w (⊑-inside (⊑-trans qc (⊑-snoc⁺ _)))
      ... | inj₁ cq with ⊑-snoc q₁ cq
      ...   | inj₁ cq′ = EnvHeld.apart eh i j a sh (c , r , an , cq′ , λ l → nl (⊑-trans l (⊑-trans (⊑-snoc⁺ q₁) (ws , refl))))
      ...   | inj₂ eq with ⊕-injʳ c q₁ eq
      ...     | ()

  no-done : ∀ {q r k n} → Ann b q (out (r , just (instEmit (mark (laneDone k)) n))) → ⊥
  no-done {k = k} {n = n} a = not-undone {k} {n} (ann-ev (Bound.m b) (Bound.src b) (Bound.env b) (Bound.undone b) (Bound.at b ⊕ [ ix 1 ]) a)
    where
      not-undone : ∀ {k n} → T (undone {A} (instEmit (mark (laneDone k)) n)) → ⊥
      not-undone ()

  Read : Pos → IE A → Set
  Read y x = Σ Pos λ q₁ → Σ Routes λ r → Σ (Maybe (IE A)) λ me → Ann b q₁ (out (r , me)) × p ≺ q₁ × Rl y (q₁ ⊕ [ sub p ])
             × (me ≡ just x ⊎ (x ≡ instEmit (mark begin) (nameOf y) × Joined b p q₁ y))

  read-val : ∀ {y a n} → Read y (instEmit (value a) n) → Fresh eh y
  read-val (q₁ , r , _ , aq , pq , (ws , refl) , inj₁ refl) = joined aq a-value pq ws
  read-val (_ , _ , _ , _ , _ , _ , inj₂ (() , _))

  read-done : ∀ {y k n} → Read y (instEmit (mark (laneDone k)) n) → ⊥
  read-done (_ , _ , _ , aq , _ , _ , inj₁ refl) = no-done aq
  read-done (_ , _ , _ , _ , _ , _ , inj₂ (() , _))

  read-fin : ∀ {y} → (Σ Pos λ c → Ann b c end × p ≺ c × y ≡ c ⊕ [ sub p ]) ⊎ y ≡ p ⊕ [ last ] → Fresh eh y
  read-fin (inj₁ (c , ce , pc , refl)) = subst (Fresh eh) (⊕-identityʳ (c ⊕ [ sub p ])) (joined ce a-end pc [])
  read-fin (inj₂ refl)                 = Adm.bare (fresh-adm eh) fr (λ ())

  placed : ∀ {y e} → enter (RD (lookup env (ρ (∈-map⁺ AIE i)))) p y e → Rt.Shown e → Fresh eh y
  placed x Rt.s-value = read-val (read-at b p x)
  placed x Rt.s-done  = ⊥-elim (read-done (read-at b p x))
  placed x Rt.s-end   = read-fin (read-end-at b p x)

placed-connected : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (i : A ∈ Γ) (env : DenEnv Δ) cs → GoodEnv env
                 → (eh : EnvHeld ρ env cs) → PlacedD (Hots env) (Fresh eh) (ev m (elab ρ (connected i)) env)
placed-connected nothing  ρ i env cs g eh p ok fr ep x sh = ReadPlaced.placed eh i ok fr x sh
placed-connected (just n) ρ i env cs g eh p ok fr ep x sh = ReadPlaced.placed eh i ok fr x sh
