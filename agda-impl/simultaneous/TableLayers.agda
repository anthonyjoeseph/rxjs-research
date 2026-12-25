{-# OPTIONS --guardedness #-}

-- WHAT THE FLATMAP'S OUTER LAYERS CARRY OUT: the lanes' flatMap's record
-- (through the combined scan, the closer and the share) to the flatMap's
-- elaboration: that record sealed, the closer as listed, and the
-- flatMap's parts, its source's and lanes' records.
module simultaneous.TableLayers where

open import Data.Bool using (T; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Nat using (ℕ; _+_)
open import Data.Unit using (tt; ⊤)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; flatMap; of; connect)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; _<ᵖ_; ix; sub; last; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Ev; Unpinned; pin; end; _≺_; _≼_; module TakeWhile)
open import Data.Empty using (⊥-elim)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-refl; InvAt)
open import denotation.Laws.Truth using (past-sub; instant-⊕)
open import simultaneous.HorizonConn using (Mark; mark)
open import denotation.Laws.Modulus using (≼-trans; ≺→≼; ≺-ext; ≺-trans; ≼-≺-≺)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf; rows; ends)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; listC-ok; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Same; Rel; off*-mark; nl-ev; Corr; Across; Stable; across-of; module Across; Steady; steady-of)
open import simultaneous.TableKit using (TR; Got)
open import simultaneous.Horizon using (Tag; free; held; hold; module Cuts; module ConnBd)
open import simultaneous.HorizonCorr using (module Inter; module Wrap; Own; OwnPut; Btw; PB; PA)
open import denotation.Up using (up; up-⊕)
open import simultaneous.TablePos using (Ren; wk; got-ok; pin-ok; after-ok; pin-after-ok; Tab; Tab*; _⊕ˡ_; ⊑-⊕ˡ; asRoot; hang)
open import simultaneous.PosDown using (bh-btw)
open import simultaneous.TableDen using (Aligned; aligned-r*; Admits; DenOf; den-cons; dbd; tab-func; tab-flat; tab-at; dsettles; drow; w-mono⁼)
open import simultaneous.TableFair using (EnvCut; LinkedOn; linked-on; BdFair; Fair; wcut; seat-of; lv-of) renaming (watch to watch-at)
open import simultaneous.TableEnv using (Heard; heard-in; RestAt; Out; EnvR; maps; lw; lw*; hot-coh; env-wk; env-wk-eq; EnvEq; Full; Coh; SameBd; sameBd; cut-to; cut-from; World; hot-at; HangTo; HangFrom; plain-free; elab-free; both-held; hangs→; hangs←)
open import simultaneous.TreeBounded using (listHot; tree-bounded; flat-bounded; env-elim; env-in; env-lead)
open import simultaneous.HorizonTree using (bd; BdEnv; EnvB; module FlatW; bodyρ; bodyU; Cut)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; each; laneˢ; closer; combined; trackers; fed; watch; going; Input)

open import simultaneous.TableFlat using (module Flat; in-if; max-ge; ≼-ˡ; any-≟)
open import simultaneous.LayerGrow using (corr-grow; conn-in; conn-out; borrow; Borrow; PlacedRow; MarkEv)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Attribution using (Live)
open import simultaneous.CombCorr using (module CombCorr)
open import simultaneous.CombImage using (module Path; PutC)
open import simultaneous.TableJoin using (module Joiners)
open import simultaneous.SrcSeen using (SrcSeen)
open import simultaneous.TableCoh using (module Two)

-- A tree's hangs under a scope whose environment is a `DenOf`.  A table
-- states its hangs through this, so the environment is a variable
-- substituted at a use: spelled, `dbd` of a definition is η-expanded, and
-- two hangs that differ only so are compared by unfolding the whole tree.
tbd : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) (q : Pos) → ℕ → Pos → Tag → Set
tbd n o {ρ} uρ D q = bd n o ρ uρ (dbd D) q

-- A connect's body's hangs are the connect's, the body met at any scope
-- equal to the one the connect lists it under.  The trees are read off the
-- connect, never spelled, so they are the connect's own terms.
close-bd : ∀ {Γ X Y} n {s : Obs Timeline Γ X} {b : Obs Timeline (X ∷ Γ) Y} {o : Obs Timeline Γ Y} → o ≡ connect s b
         → {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) (q : Pos) (a : Admits D q)
         → {ρc : ℕ → All Tb.Listed (X ∷ Γ)} {uρc : ∀ N → UncutEnv (ρc N)} {Dc : DenOf ρc} {qc : Pos}
         → _≡_ {A = Σ (ℕ → All Tb.Listed (X ∷ Γ)) λ ρ → (∀ N → UncutEnv (ρ N)) × BdEnv (X ∷ Γ) × Pos}
             (ρc , uρc , dbd Dc , qc) (bodyρ n s uρ q , bodyU n s uρ q , dbd (den-cons (listHot false n s uρ D q a)) , q ⊕ [ ix 0 ])
         → ∀ {N b′ g} → tbd n b uρc Dc qc N b′ g → tbd n o uρ D q N b′ g
close-bd n refl uρ D q a refl x = ConnBd.bodyB x

module Layers {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (flat-core; flat-order; flat-src; flat-core-pin; flat-core-pin*; flat-core-hears)

  -- THE LANES' FLATMAP'S RECORD, sealed: the layers read it through its
  -- facts alone, so no conversion ever unfolds the joiners' bodies.
  opaque
    core-rel : ∀ op → Core op
    core-rel = flat-core

  -- THE LANES' FLATMAP'S ORDER FACTS, anchored at the flatMap's
  -- subscription, and its boundaries, the joiner's tree's.
  opaque
    unfolding core-rel

    core-order : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) → RestAt (maps env) ρ p p* (core-rel op Os Ls Lc al lk)
    core-order op = flat-order op

    core-src : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
             → SrcSeen (maps env) ρ p* (core-rel op Os Ls Lc al lk) (Out.rel Os)
    core-src op = flat-src op

    core-pin : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) → SameBd (Rel.Bd (core-rel op Os Ls Lc al lk)) (jbd op)
    core-pin op = flat-core-pin op

    core-pin* : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) → SameBd (Rel.Bd* (core-rel op Os Ls Lc al lk)) (jbd* op)
    core-pin* op = flat-core-pin* op

    core-hears : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) {N m}
               → Rel.Hd (core-rel op Os Ls Lc al lk) N m → Heard ρι ρ* N m
    core-hears op = flat-core-hears op

    core-rel-≡ : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) → core-rel op Os Ls Lc al lk ≡ flat-core op Os Ls Lc al lk
    core-rel-≡ op Os Ls Lc al lk = refl

  -- The closer, listed: the combined run reads it as its hot.
  opaque
    unfolding cl-tab
    cl-σ : ∀ N → Σ (Tb.Listed (IE B)) λ σ → listC (3 + N) n (closer {B = B}) (ρ*h N) (c₃ ⊕ [ ix 1 ]) ≡ M.just σ × cl-tab N ≡ hotOf σ
    cl-σ N = proj₁ (listC-ok (3 + N) n (closer {B = B}) {ρ*h N} (uρ*h N) (c₃ ⊕ [ ix 1 ]))
           , proj₁ (proj₂ (listC-ok (3 + N) n (closer {B = B}) {ρ*h N} (uρ*h N) (c₃ ⊕ [ ix 1 ]))) , refl

-- THE FLATMAP'S PARTS: its source's record, under the trigger's hot, and
-- each lane's, under the hots the lane's elaboration subscribes.
module FlatRel {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (Fs : Full n s) (Ff : ∀ a → Full n (f a)) (Ffc : ∀ a → Coh n (f a) (Ff a))
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) {Sp} (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
  module F = Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  module G = Layers n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  path : List Label
  path = ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []

  Os : F.Src Sp
  Os = Fs ρ uρ (wk ρι) F.ρ*s F.uρ*s (env-wk env F.ttD) p F.sp* ad F.adS
         (aligned-r* {Ψ = maps env} {ρ = ρ} al path) (linked-on {Ψ = maps env} {y = p} {y* = p*} [] path lk)

  Ls : F.Lanes
  Ls a t₁ t₂ t₃ t₄ u h₄ h₃ h₂ h₁ = Ff a ρ uρ F.ρι⁴ (λ N → t₁ N ∷ t₂ N ∷ t₃ N ∷ t₄ N ∷ ρ* N) u (env-wk (env-wk (env-wk (env-wk env h₄) h₃) h₂) h₁)

  Lc : F.LanesCoh Ls
  Lc a t₁ t₂ t₃ t₄ u h₄ h₃ h₂ h₁ h₁′ =
    Ffc a ρ uρ F.ρι⁴ (λ N → t₁ N ∷ t₂ N ∷ t₃ N ∷ t₄ N ∷ ρ* N) u (env-wk E₄ h₁) (env-wk E₄ h₁′) (env-wk-eq {E = E₄} {E′ = E₄} h₁ h₁′ (hot-coh E₄))
    where E₄ = env-wk (env-wk (env-wk env h₄) h₃) h₂

  -- The lanes' flatMap's record.
  Rc : Rel Sp (F.Pd op) (λ N → listC (3 + N) n (F.core op) (F.ρ*c N) F.c₁) p F.c₁
  Rc = G.core-rel op Os Ls Lc al lk

-- Watching alike, over boundaries alike.
fbd-same : ∀ {Γ A} {c : ℕ → EmissionSet A} {β : BdEnv Γ} {J J′ : ℕ → Pos → Tag → Set} → SameBd J J′ → SameBd (FlatW.FBd c β J) (FlatW.FBd c β J′)
fbd-same S = sameBd (λ { (FlatW.ownB x) → FlatW.ownB (SameBd.to S x) ; (FlatW.watchB e ne) → FlatW.watchB e ne })
                    (λ { (FlatW.ownB x) → FlatW.ownB (SameBd.from S x) ; (FlatW.watchB e ne) → FlatW.watchB e ne })

-- THE FLATMAP UNDER TWO ENVIRONMENTS whose hots map alike.  Its
-- parameters are a module's, handed on by module application: a function
-- wraps each whose type opens with a hidden argument, and every reading
-- of its result is then compared in full.
module FlatTwo {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (Fs : Full n s) (Ff : ∀ a → Full n (f a)) (Ffc : ∀ a → Coh n (f a) (Ff a)) (cs : Coh n s Fs)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (E E′ : EnvR ρ ρι ρ*) (ee : EnvEq E E′) (p p* : Pos)
  (a : Admits (lw E) p) (a′ : Admits (lw E′) p) (a* : Admits (lw* E) p*) (a*′ : Admits (lw* E′) p*)
  {Sp Sp′} (al : Aligned (maps E) ρ Sp p p*) (al′ : Aligned (maps E′) ρ Sp′ p p*) (lk : LinkedOn (maps E) ρ Sp p p*) (lk′ : LinkedOn (maps E′) ρ Sp′ p p*) where
  module X  = FlatRel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E  p p* a  a*  al  lk
  module X′ = FlatRel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′

  -- The source's map is alike, by the source's coherence.
  source : ∀ N y → Same (Out.rel X.Os) (Out.rel X′.Os) N y
  source = cs ρ uρ (wk ρι) X.F.ρ*s X.F.uρ*s (env-wk E X.F.ttD) (env-wk E′ X′.F.ttD) (env-wk-eq {E = E} {E′ = E′} X.F.ttD X′.F.ttD ee) p X.F.sp* a a′
     X.F.adS X′.F.adS
     (aligned-r* {Ψ = maps E} {ρ = ρ} al X.path) (aligned-r* {Ψ = maps E′} {ρ = ρ} al′ X.path) (linked-on {Ψ = maps E} {y = p} {y* = p*} [] X.path lk) (linked-on {Ψ = maps E′} {y = p} {y* = p*} [] X.path lk′)

  -- Each lane's, by the lane's.
  ls≡ : Two.LanesX n f s ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ X.Ls X′.Ls
  ls≡ b t₁ t₂ t₃ t₄ u h₄ h₄′ h₃ h₃′ h₂ h₂′ h₁ h₁′ =
    Ffc b ρ uρ X.F.ρι⁴ (λ N → t₁ N ∷ t₂ N ∷ t₃ N ∷ t₄ N ∷ ρ* N) u (env-wk E₂ h₁) (env-wk E₂′ h₁′)
        (env-wk-eq {E = E₂} {E′ = E₂′} h₁ h₁′ (env-wk-eq {E = E₃} {E′ = E₃′} h₂ h₂′ (env-wk-eq {E = E₄} {E′ = E₄′} h₃ h₃′ (env-wk-eq {E = E} {E′ = E′} h₄ h₄′ ee))))
    where
      E₄  = env-wk E h₄
      E₄′ = env-wk E′ h₄′
      E₃  = env-wk E₄ h₃
      E₃′ = env-wk E₄′ h₃′
      E₂  = env-wk E₃ h₂
      E₂′ = env-wk E₃′ h₂′

  -- So the lanes' flatMap's is one map, with one set of late rows.
  lanes : ∀ N y → Same X.Rc X′.Rc N y
  lanes N y =
    subst₂ (λ R R′ → Same R R′ N y) (sym (X.G.core-rel-≡ op X.Os X.Ls X.Lc al lk)) (sym (X′.G.core-rel-≡ op X′.Os X′.Ls X′.Lc al′ lk′))
      (Two.joiners-coh n f s ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ X.Os X′.Os X.Ls X′.Ls X.Lc X′.Lc source ls≡ op al al′ lk lk′ N y)
