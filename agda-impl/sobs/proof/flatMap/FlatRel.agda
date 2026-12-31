{-# OPTIONS --safe --guardedness #-}

-- THE FLATMAP'S CASE OF THE RECORD, at the elaboration: its source's
-- record and its lanes', handed to the general facts of a flatMap's
-- layers (`flat-rel`), and coherent where theirs are (`flat-coh`), its
-- record reading as the lanes' flatMap's with the source's pins put.
module sobs.proof.flatMap.FlatRel where

open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Nat using (ℕ; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst₂)
open import Data.Bool using (false)
open import Data.Product using (Σ; _×_)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)

import quickcheck.Tabled as Tb
open import library.TableFair using (EnvCut; LinkedOn; linked-on; BdFair; Fair; wcut; seat-of; lv-of) renaming (watch to watch-at)
open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Position using (Pos; Label; ix; sub; last)
open import denotation.Events using (Timeline; ending)
open import library.Listing using (listC; UncutEnv)
open import sobs.proof.common.RelRecord using (Same; Rel)
open import library.TablePos using (_⊕ˡ_; Tab)
open import sobs.proof.common.ElabTab using (Ren; wk; FlatE; TabE; Elabs)
open import library.TableDen using (Aligned; aligned-r*; Admits)
open import sobs.proof.common.TableEnv using (Out; EnvR; maps; lw; lw*; hot-coh; env-wk; env-wk-eq; EnvEq)
open import sobs.proof.common.Full using (Full; Coh)
open import sobs.proof.flatMap.TableFlat using (module Flat)
open import sobs.proof.flatMap.TableCoh using (module Two)
open import denotation.EmissionSet using (Ev; pin)
open import sobs.proof.flatMap.LayerRest using (module LayerRest)
open import library.TableKit using (TR)
open import sobs.proof.flatMap.TableLayers using (module Layers)
open import sobs.implementation.SObs using (module Elaborate)
open import sobs.proof.flatMap.LayerCoh using (Frame; PutAt; Over; over-same)

open Elaborate {C = Timeline} ending using (elab; srcLane; outLane)

-- The elaboration of a program, in every scope.
elabs : ∀ {Γ A} → Obs Timeline Γ A → Elabs Γ A
elabs o ρι = elab ρι o

-- A flatMap's elaborated parts, as the elaboration has them.
flatE : ∀ {Γ Δ A B} → Ren Γ Δ → (A → Obs Timeline Γ B) → Obs Timeline Γ A → FlatE Δ A B
flatE ρι f s = record
  { srcᵉ = λ c → srcLane ρι s c ; laneᵉ = λ a → elab (wk (wk ρι)) (f a) ; outᵉ = λ op c → outLane ρι op f c
  ; src-block = refl ; out-begins = λ _ → refl ; out-flat = λ _ → refl }

-- THE FLATMAP'S PARTS: its source's record, under the trigger's hot, and
-- each lane's, under the hots the lane's elaboration subscribes.
module FlatRel {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (Fs : Full n s (elabs s)) (Ff : ∀ a → Full n (f a) (elabs (f a))) (Ffc : ∀ a → Coh n (f a) (Ff a))
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) {Sp} (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
  module F = Flat n f s ρ uρ ρι (flatE ρι f s) ρ* uρ* env p p* ad ad*
  module G = Layers n f s ρ uρ ρι (flatE ρι f s) ρ* uρ* env p p* ad ad*

  path : List Label
  path = ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []

  Os : F.Src Sp
  Os = Fs ρ uρ (wk ρι) F.ρ*s F.uρ*s (env-wk env F.ttD) p F.sp* ad F.adS
         (aligned-r* {Ψ = maps env} {ρ = ρ} al path) (linked-on {Ψ = maps env} {y = p} {y* = p*} [] path lk)

  Ls : F.Lanes
  Ls a t₃ t₄ u h₄ h₃ = Ff a ρ uρ F.ρι² (λ N → t₃ N ∷ t₄ N ∷ ρ* N) u (env-wk (env-wk env h₄) h₃)

  Lc : F.LanesCoh Ls
  Lc a t₃ t₄ u h₄ h₃ = Ffc a ρ uρ F.ρι² (λ N → t₃ N ∷ t₄ N ∷ ρ* N) u E₃ E₃ (hot-coh E₃)
    where E₃ = env-wk (env-wk env h₄) h₃

  -- The lanes' flatMap's record.
  Rc : Rel Sp (F.Pd op) (λ N → listC (3 + N) n (F.core op) (F.ρ*h N) F.c₁) (F.jbd op) (F.jbd* op) p F.c₁
  Rc = G.core-rel op Os Ls Lc al lk

-- THE FLATMAP UNDER TWO ENVIRONMENTS whose hots map alike.  Its
-- parameters are a module's, handed on by module application: a function
-- wraps each whose type opens with a hidden argument, and every reading
-- of its result is then compared in full.
module FlatTwo {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (Fs : Full n s (elabs s)) (Ff : ∀ a → Full n (f a) (elabs (f a))) (Ffc : ∀ a → Coh n (f a) (Ff a)) (cs : Coh n s Fs)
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
  ls≡ : Two.LanesX n f s ρ uρ ρι (flatE ρι f s) ρ* uρ* E E′ p p* a a′ a* a*′ X.Ls X′.Ls
  ls≡ b t₃ t₄ u h₄ h₄′ h₃ h₃′ =
    Ffc b ρ uρ X.F.ρι² (λ N → t₃ N ∷ t₄ N ∷ ρ* N) u (env-wk E₄ h₃) (env-wk E₄′ h₃′)
        (env-wk-eq {E = E₄} {E′ = E₄′} h₃ h₃′ (env-wk-eq {E = E} {E′ = E′} h₄ h₄′ ee))
    where
      E₄  = env-wk E h₄
      E₄′ = env-wk E′ h₄′

  -- So the lanes' flatMap's is one map, with one set of late rows.
  lanes : ∀ N y → Same X.Rc X′.Rc N y
  lanes N y =
    subst₂ (λ R R′ → Same R R′ N y) (sym (X.G.core-rel-≡ op X.Os X.Ls X.Lc al lk)) (sym (X′.G.core-rel-≡ op X′.Os X′.Ls X′.Lc al′ lk′))
      (Two.joiners-coh n f s ρ uρ ρι (flatE ρι f s) ρ* uρ* E E′ p p* a a′ a* a*′ X.Os X′.Os X.Ls X′.Ls X.Lc X′.Lc source ls≡ op al al′ lk lk′ N y)

-- THE FLATMAP'S RECORD, closed over its children's.
flat-rel : ∀ {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
         → Full n s (elabs s) → (Ff : ∀ a → Full n (f a) (elabs (f a))) → (∀ a → Coh n (f a) (Ff a)) → Full n (flatMap op f s) (elabs (flatMap op f s))
flat-rel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* env p p* ad ad* al lk =
  LayerRest.flatmap-out n f s ρ uρ ρι (flatE ρι f s) ρ* uρ* env p p* ad ad* op Os Ls Lc al lk
  where open FlatRel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* env p p* ad ad* al lk

-- THE FLATMAP'S RECORD READ OVER ITS LANES' AND ITS SOURCE'S.
module Read {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (Fs : Full n s (elabs s)) (Ff : ∀ a → Full n (f a) (elabs (f a))) (Ffc : ∀ a → Coh n (f a) (Ff a))
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) {Sp} (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
  open FlatRel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* env p p* ad ad* al lk using (Os; Ls; Lc; Rc) public
  open Flat n f s ρ uρ ρι (flatE ρι f s) ρ* uρ* env p p* ad ad* using (srcᵉ; Pd; core; ρ*h; c₁; ρ*s; sp*)

  frame : Frame
  frame = record
    { Shown  = λ N l → Σ _ (TR (listC (3 + N) n (core op) (ρ*h N) c₁) l)
    ; Listed = λ N k → Σ (Ev B) λ e → TR (Pd op N) k e
    ; Pinned = λ N k → Σ Pos λ r → TR (Tab n s ρ p N) k (pin r)
    ; Sourced = λ N l → Σ _ (TR (TabE n (srcᵉ false) ρ*s sp* N) l) }

  RR = Out.rel (flat-rel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* env p p* ad ad* al lk)
  Ro = Out.rel Os

  -- Field by field, each at a type of its own: compared as one record, the
  -- two maps would compare their proofs too.
  φ-read : ∀ N k → Rel.φ RR N k ≡ Rel.φ Rc N k
  φ-read _ _ = refl

  late-read : ∀ {N k} → Rel.Late RR N k → Frame.Listed frame N k × Rel.Late Rc N k
  late-read x = x

  late-back : ∀ {N k} → Frame.Listed frame N k × Rel.Late Rc N k → Rel.Late RR N k
  late-back x = x

  put-read : ∀ {N k l} → Rel.Put RR N k l → PutAt frame Rc Ro N k l
  put-read x = x

  put-back : ∀ {N k l} → PutAt frame Rc Ro N k l → Rel.Put RR N k l
  put-back x = x

  read : Over frame RR Rc Ro
  read = record { φ-at = φ-read ; late⇒ = late-read ; late⇐ = late-back ; put⇒ = put-read ; put⇐ = put-back }

-- A flatMap's map is its lanes' flatMap's: coherent where that is.
flat-coh : ∀ {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
           (Fs : Full n s (elabs s)) (Ff : ∀ a → Full n (f a) (elabs (f a))) (Ffc : ∀ a → Coh n (f a) (Ff a))
         → Coh n s Fs → Coh n (flatMap op f s) (flat-rel n op f s Fs Ff Ffc)
flat-coh n op f s Fs Ff Ffc cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ {Sp} {Sp′} al al′ lk lk′ N y =
  over-same X.read across (K.lanes N y) (K.source N y)
  where
    module X  = Read n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E  p p* a  a*  al  lk
    module X′ = Read n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′
    module K  = FlatTwo n op f s Fs Ff Ffc cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ {Sp} {Sp′} al al′ lk lk′
    -- The layers add the same under either environment.
    across : Over X.frame X′.RR X′.Rc X′.Ro
    across = X′.read
