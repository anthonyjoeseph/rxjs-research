{-# OPTIONS --safe --guardedness #-}

-- THE FLATMAP'S CORE (`flat-core`): the plain flatMap's record against
-- its elaboration's innermost layer, the lanes' flatMap (`core`).  The
-- plain side is the flatMap's own table without its source's pins
-- (`Pd`); `sobs.proof.flatMap.TableLayers` carries the elaborated side out
-- through the merge with the source's begins and the share, where they
-- return.
--
-- The source is related once, at the share's subscription, in the
-- environment the share's trigger extends; its hot is the shared table
-- the lanes' flatMap reads.  The lanes are related wherever they are
-- subscribed alike, each in the environment the flatMap's two binders
-- extend, which no lane reads.
--
-- A lane is subscribed past its creator, so its pair is aligned from its
-- creator's.  `flat-core` owes that alignment, one story per operator:
-- merge, switch and exhaust subscribe each lane under its value's row, so
-- the source's `cuts` and `linked` at the row align it; only the bounded
-- merge queues a lane under an earlier lane's end, a run-dependent row.
module sobs.proof.flatMap.TableFlat where

open import Data.Bool using (true; false; T; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there; any?) renaming (map to any-map)
open import Data.Maybe using (Maybe; just; nothing; maybe)
import Data.Maybe as M
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function using (_|>′_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; empty; of; flatMap; connect; connected)
open import denotation.Position using (Pos; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Unpinned; out; skip; end; pin; _≺_; module Joining)
open import denotation.Laws.Modulus using (⟨_⟩; upto; ≺-trans)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact.Base using (bind⁻; values⁺; complete)
open import Data.Maybe.Properties using (just-injective)
open import library.TableRows using (merge-lane-out; lane-of; proper-in; rejoin-in; of-past; part-≺)
open import denotation.Laws.Worlds using (InvAt; PinBy; world-after)
open import quickcheck.Tabled using (hotOf; rows; values; afterL; bind; lanes; rejoin; mergeRows)
open import sobs.implementation.Operators using (module Operators)
open import library.Listing using (listC; listC-is; listC-ok; listC-exact; UncutEnv; connected-is)
open import sobs.implementation.InstEmit using (valuesOf; IE)
open import sobs.proof.common.TableCorr using (Corr; nl-ev)
open import library.OkAt using (OkAt; okAt)
open import sobs.proof.common.RelRecord using (Same; Rel; Side)
open import library.TableKit using (TR; got-bind)
open import library.Horizon using (Tag; module Cuts)
open import library.HorizonTree using (bd; join-bd; Cut)
open import library.HorizonJoin using (module JoinBd)
open import library.CutParts using (merge-tr←; cc-tr←; sw-tr←; ex-tr←)
open import sobs.proof.common.TableSide using (tab-side)
open import library.TreeBounded using (tree-bounded; own-bounded; listHot; admits-body; admits-trig)
open import denotation.Up using (up; up-⊕)
open import library.TablePos using (got-ok; pin-ok; after-ok; pin-after-ok; Tab; _⊕ˡ_; Linked; linked-l; linked-r; linked-r*)
open import sobs.proof.common.ElabTab using (Ren; wk; TabE; FlatE)
open import library.TableDen using (HotsLive; Aligned; AlignedAt; at-only; aligned-⊕; aligned-r*; den-ex; dbd; Admits;
  admits-step; admits-ix; admits-row; den-cons; HotD; DenOf; tab-func; tab-flat; tab-at)
open import library.TableFair using (LinkedOn; Seated)
open import sobs.proof.common.TableEnv using (RestAt; Out; EnvR; maps; lw; lw*; env-wk)
open import sobs.proof.common.Full using (Holds)

open import library.RawRows using (tr-in)
open import sobs.proof.flatMap.share.ShareSched using (module Share)
open import library.TabRows using (lastWith; pinKeys; pk→; pk←; unpinAt; unpin-sub; unpin-keep; unpin-pin; unpin-pin←;
  module TabRows; module Vals)

open Operators {C = Timeline} ending using (each; both)

-- A plain end's image, an end.
corr-end : ∀ {A s s* φ Put Late Hd L L*} → Corr {A} s s* φ Put Late Hd L L* → ∀ {k} → L k end → L* (φ k) end
corr-end C x with Corr.row→ C x tt
... | inj₂ (() , _)
... | inj₁ ((_ , y , m) , _) with proj₁ m tt
...   | refl = y

-- THE ELABORATED PARTS, their subscriptions and hots: everything a
-- flatMap's elaboration lists that no environment's record reaches.
module Elab {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  {Δ} (ρι : Ren Γ Δ) (ℓ : FlatE Δ A B) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N)) (p* : Pos) where

  ----------------------------------------------------------------------
  -- The elaborated parts

  open FlatE ℓ public

  ρι² : Ren Γ (IE A ∷ ⊤ ∷ Δ)
  ρι² = wk (wk ρι)

  s* : Obs Timeline (⊤ ∷ Δ) (IE A)
  s* = srcᵉ false

  core : FlatOp → Obs Timeline (IE A ∷ ⊤ ∷ Δ) (IE B)
  core op = flatMap op laneᵉ (each valuesOf (connected (here refl)))

  body : FlatOp → Obs Timeline (IE A ∷ ⊤ ∷ Δ) (IE B)
  body op = flatMap (mergeᶠ nothing) (outᵉ op) (of both)

  shared : Obs Timeline (⊤ ∷ Δ) (IE A)
  shared = flatMap (mergeᶠ (just 1)) srcᵉ (of both)

  -- The whole: the shared source, read by the body.
  flatᵉ : FlatOp → Obs Timeline Δ (IE B)
  flatᵉ op = connect empty (connect shared (body op))

  ----------------------------------------------------------------------
  -- Their subscriptions and hots

  -- The share's body, a merge; its second lane, the lanes' flatMap; and
  -- its first, the source's begins.
  c₃ c₂ c₁ : Pos
  c₃ = p* ⊕ [ ix 0 ] ⊕ [ ix 0 ]
  c₂ = c₃ ⊕ [ ix 0 ] ⊕ [ ix 1 ]
  c₁ = c₃ ⊕ [ ix 1 ] ⊕ [ ix 1 ]

  -- The source's elaborated subscription: queued behind the blocker,
  -- which ends on the trigger's end.
  sp* : Pos
  sp* = p* ⊕ˡ (ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ [])

  -- Each hot is opaque: two applications of this
  -- module then meet at its name, never at its listing.
  opaque
    tt-tab : ℕ → Tb.Listed ⊤
    tt-tab N = hotOf (proj₁ (listC-ok (3 + N) n (empty {A = ⊤}) (uρ* N) (p* ⊕ [ ix 1 ])))

  ρ*s : ℕ → All Tb.Listed (⊤ ∷ Δ)
  ρ*s N = tt-tab N ∷ ρ* N

  opaque
    unfolding tt-tab
    uρ*s : ∀ N → UncutEnv (ρ*s N)
    uρ*s N = proj₂ (proj₂ (listC-ok (3 + N) n (empty {A = ⊤}) (uρ* N) (p* ⊕ [ ix 1 ]))) , uρ* N

  opaque
    sh-tab : ℕ → Tb.Listed (IE A)
    sh-tab N = hotOf (proj₁ (listC-ok (3 + N) n shared {ρ*s N} (uρ*s N) (p* ⊕ [ ix 0 ] ⊕ [ ix 1 ])))

  ρ*h : ℕ → All Tb.Listed (IE A ∷ ⊤ ∷ Δ)
  ρ*h N = sh-tab N ∷ ρ*s N

  opaque
    unfolding sh-tab
    uρ*h : ∀ N → UncutEnv (ρ*h N)
    uρ*h N = proj₂ (proj₂ (listC-ok (3 + N) n shared {ρ*s N} (uρ*s N) (p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]))) , uρ*s N

module Flat {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ℓ : FlatE Δ A B) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Elab n f s ρι ℓ ρ* uρ* p* public

  -- Each hot listed off its lawful source, each body admissible.
  opaque
    unfolding tt-tab
    ttD : HotD (lw* env) tt-tab
    ttD = listHot n (empty {A = ⊤}) uρ* (lw* env) p* ad*

  Ds : DenOf ρ*s
  Ds = den-cons ttD

  opaque
    unfolding tt-tab uρ*s ttD
    ad₄ : Admits Ds (p* ⊕ [ ix 0 ])
    ad₄ = admits-body n (empty {A = ⊤}) uρ* (lw* env) p* ad*

  opaque
    unfolding sh-tab
    shD : HotD Ds sh-tab
    shD = listHot n shared uρ*s Ds (p* ⊕ [ ix 0 ]) ad₄

  Dh : DenOf ρ*h
  Dh = den-cons shD

  -- The elaborated source admissible under the trigger.
  opaque
    unfolding tt-tab uρ*s ttD
    adS : Admits Ds sp*
    adS = admits-trig n uρ* (lw* env) p* ad*

  opaque
    unfolding sh-tab uρ*h shD
    ad₃ : Admits Dh c₃
    ad₃ = admits-body n shared uρ*s Ds (p* ⊕ [ ix 0 ]) ad₄

  ad₁ : Admits Dh c₁
  ad₁ = admits-step Dh (admits-ix Dh 1 ad₃)

  open TabRows public
  open Vals n s ρ p public

  ----------------------------------------------------------------------
  -- The children's records

  -- The source, at the share's subscription, aligned at the cuts `Sp`.
  Src : (ℕ → Set) → Set₁
  Src Sp = Out n s (srcᵉ false) ρ uρ (wk ρι) ρ*s uρ*s (maps env) Sp (lw env) Ds p sp*

  -- Each lane, wherever subscribed alike, whatever the two binders hold.
  Lanes : Set₁
  Lanes = ∀ a (t₃ : ℕ → Tb.Listed (IE A)) (t₄ : ℕ → Tb.Listed ⊤) (u : ∀ N → UncutEnv (t₃ N ∷ t₄ N ∷ ρ* N))
        → (h₄ : HotD (lw* env) t₄) (h₃ : HotD (den-cons h₄) t₃)
        → Holds n (f a) (laneᵉ a) ρ uρ ρι² (λ N → t₃ N ∷ t₄ N ∷ ρ* N) u (env-wk (env-wk env h₄) h₃)

  -- Two records of one lane: they map alike and are late alike
  -- (`sobs.proof.common.TableEnv.Coh`).
  LanesCoh : Lanes → Set₁
  LanesCoh Ls = ∀ a t₃ t₄ u h₄ h₃ q q* (ad ad′ : Admits (lw env) q) (ad* ad*′ : Admits (den-cons h₃) q*)
                  {Sp Sp′} (al : Aligned (maps env) ρ Sp q q*) (al′ : Aligned (maps env) ρ Sp′ q q*) (lk : LinkedOn (maps env) ρ Sp q q*) (lk′ : LinkedOn (maps env) ρ Sp′ q q*) N y
              → Same (Out.rel (Ls a t₃ t₄ u h₄ h₃ q q* ad ad* al lk)) (Out.rel (Ls a t₃ t₄ u h₄ h₃ q q* ad′ ad*′ al′ lk′)) N y

  -- The plain flatMap's tables.
  P : FlatOp → ℕ → _
  P op = Tab n (flatMap op f s) ρ p

  -- THE SOURCE'S PINS are not the lanes' flatMap's to show: it reads the
  -- source off a hot, which shows a pin as a skip.  The share shows them,
  -- so the layers inside it relate the plain flatMap without them.
  srcPins : ℕ → List Pos
  srcPins N = M.maybe (λ Lo → pinKeys (rows Lo)) [] (Tab n s ρ p N)

  Pd : FlatOp → ℕ → Maybe (Tb.Listed B)
  Pd op N = Tb.bind (P op N) λ Lp → just (unpinAt (srcPins N) Lp)

  -- THE FLATMAP'S OWN HANGS are its join's, and the unpinned flatMap's with them.
  jbd : FlatOp → ℕ → Pos → Tag → Set
  jbd op = join-bd op p (Cut n s ρ p) (bd n s ρ uρ (dbd (lw env)) p) (λ v q → Cut n (f v) ρ q) (λ v q → bd n (f v) ρ uρ (dbd (lw env)) q)

  jtree : ∀ op → Cuts.Bounded (λ N → TR (P op N)) (jbd op)
  jtree op = own-bounded n op f s ρ uρ (lw env) p ad

  -- The source's boundaries are the flatMap's.
  src-jbd : ∀ op {N b g} → bd n s ρ uρ (dbd (lw env)) p N b g → jbd op N b g
  src-jbd (mergeᶠ nothing)  x = JoinBd.outerB x
  src-jbd (mergeᶠ (just k)) x = JoinBd.outerB x
  src-jbd switchᶠ           x = JoinBd.outerB x
  src-jbd exhaustᶠ          x = JoinBd.outerB x

  -- THE LANES' FLATMAP'S HANGS are its tree's, in the share's scope.
  jbd* : FlatOp → ℕ → Pos → Tag → Set
  jbd* op = bd n (core op) ρ*h uρ*h (dbd Dh) c₁

  pd-sub : ∀ {op N k e} → TR (Pd op N) k e → TR (P op N) k e
  pd-sub {op} {N} = unpin-sub (srcPins N) (P op N)

  pd-keep : ∀ {op N k e} → TR (P op N) k e → Unpinned e → TR (Pd op N) k e
  pd-keep {op} {N} = unpin-keep (srcPins N) (P op N)

  -- One event at a position, none under another: each table is listed
  -- off its lawful emission set.
  pd-func : ∀ {op N y e e′} → TR (Pd op N) y e → TR (Pd op N) y e′ → e ≡ e′
  pd-func {op} {N} x x′ = tab-func n (flatMap op f s) uρ (lw env) ad (pd-sub {op} {N} x) (pd-sub {op} {N} x′)

  pd-flat : ∀ {op N y e l ys e′} → TR (Pd op N) y e → TR (Pd op N) (y ⊕ (l ∷ ys)) e′ → ⊥
  pd-flat {op} {N} x x′ = tab-flat n (flatMap op f s) uρ (lw env) ad (pd-sub {op} {N} x) (pd-sub {op} {N} x′)

  -- THE SOURCE'S PINS, each shown by the flatMap at its position.
  src-pk→ : ∀ {N y} → y ∈ srcPins N → Σ Pos λ r → Cut n s ρ p N y (pin r)
  src-pk→ {N} m with Tab n s ρ p N
  src-pk→ {N} m  | just Lo = proj₁ (pk→ (rows Lo) m) , Lo , refl , proj₂ (pk→ (rows Lo) m)
  src-pk→ {N} () | nothing

  src-pk← : ∀ {N y r} → Cut n s ρ p N y (pin r) → y ∈ srcPins N
  src-pk← {N} {y} (Lo , eq , x) = subst (λ m → y ∈ M.maybe (λ Lo′ → pinKeys (rows Lo′)) [] m) (sym eq) (pk← (rows Lo) x)

  src-show : ∀ op {N y r} → Cut n s ρ p N y (pin r) → TR (P op N) y (pin r)
  src-show (mergeᶠ nothing)  x = merge-tr← n f s uρ p (Joining.opin x)
  src-show (mergeᶠ (just k)) x = cc-tr← n f s uρ p k (Joining.opin x)
  src-show switchᶠ           x = sw-tr← n f s uρ p (Joining.opin x)
  src-show exhaustᶠ          x = ex-tr← n f s uρ p (Joining.opin x)

  -- THE UNPINNED FLATMAP HANGS WHERE THE FLATMAP DOES: a row moves with
  -- the flatMap's, and a pin is unpinned in both cuts or neither, the
  -- source's pins settled under the source's boundaries, which are the
  -- flatMap's.
  module PdB (op : FlatOp) where
    private
      module B  = Cuts.Bounded (jtree op)
      module SB = Cuts.Bounded (tree-bounded n s ρ uρ (lw env) p ad)
      module PC = Cuts (λ N → TR (Pd op N)) (jbd op)
      module SC = Cuts (Cut n s ρ p) (bd n s ρ uρ (dbd (lw env)) p)

    move : ∀ {N₁ N₂ y e} → (TR (P op N₁) y e → TR (P op N₂) y e)
         → (∀ {r} → Cut n s ρ p N₂ y (pin r) → Cut n s ρ p N₁ y (pin r))
         → TR (Pd op N₁) y e → TR (Pd op N₂) y e
    move {N₁} {N₂} {e = pin r} to back x =
      unpin-pin← (srcPins N₂) (P op N₂) (to (pd-sub {op} {N₁} x))
        (λ m → unpin-pin (srcPins N₁) (P op N₁) x (src-pk← (back (proj₂ (src-pk→ m)))))
    move {N₁} {N₂} {e = out _} to back x = pd-keep {op} {N₂} (to (pd-sub {op} {N₁} x)) tt
    move {N₁} {N₂} {e = skip}  to back x = pd-keep {op} {N₂} (to (pd-sub {op} {N₁} x)) tt
    move {N₁} {N₂} {e = end}   to back x = pd-keep {op} {N₂} (to (pd-sub {op} {N₁} x)) tt

    -- A pin's: the flatMap holds it in the second cut, so a source's pin
    -- there is it.
    movep : ∀ {N₁ N₂ y q} → (TR (P op N₁) y (pin q) → TR (P op N₂) y (pin q))
          → (Cut n s ρ p N₂ y (pin q) → Cut n s ρ p N₁ y (pin q))
          → TR (Pd op N₁) y (pin q) → TR (Pd op N₂) y (pin q)
    movep {N₁} {N₂} {y} {q} to back x = move to back′ x
      where
        x₂ : TR (P op N₂) y (pin q)
        x₂ = to (pd-sub {op} {N₁} x)

        back′ : ∀ {r} → Cut n s ρ p N₂ y (pin r) → Cut n s ρ p N₁ y (pin r)
        back′ z with tab-func n (flatMap op f s) uρ (lw env) ad (src-show op z) x₂
        ... | refl = back z

    fwd : ∀ {N k} → PC.Clear N k → PC.Settled N k
    fwd {N} {k} cl {N′} le = ⟨ (λ {y} {e} yk →
        move (proj₁ (upto (B.fwd {N} {k} cl le) {y} {e} yk)) (λ {r} → proj₂ (upto (SB.fwd {N} {k} scl le) {y} {pin r} yk))
      , move (proj₂ (upto (B.fwd {N} {k} cl le) {y} {e} yk)) (λ {r} → proj₁ (upto (SB.fwd {N} {k} scl le) {y} {pin r} yk))) ⟩
      where
        scl : SC.Clear N k
        scl b = cl (src-jbd op b)

    fwd-pin : ∀ {N q k} → PC.Clear N q → PC.HeldClear N q k → PC.PinSettled N q k
    fwd-pin {N} {q} {k} cl hc {N′} le {y} yk =
        movep (proj₁ (B.fwd-pin {N} {q} {k} cl hc le yk)) (proj₂ (SB.fwd-pin {N} {q} {k} scl shc le yk))
      , movep (proj₂ (B.fwd-pin {N} {q} {k} cl hc le yk)) (proj₁ (SB.fwd-pin {N} {q} {k} scl shc le yk))
      where
        scl : SC.Clear N q
        scl b = cl (src-jbd op b)

        shc : SC.HeldClear N q k
        shc b = hc (src-jbd op b)

    bounded : Cuts.Bounded (λ N → TR (Pd op N)) (jbd op)
    bounded = record
      { gap = λ b x → B.gap b (pd-sub {op} x) ; held-in = B.held-in ; held-under = B.held-under
      ; fwd = λ {N} {k} → fwd {N} {k} ; fwd-pin = λ {N} {q} {k} → fwd-pin {N} {q} {k} }

  -- Each family's own facts: the unpinned flatMap's off the flatMap's.
  pd-side : ∀ op → Side (Pd op) (jbd op) p
  pd-side op = record
    { bounded   = PdB.bounded op
    ; func      = λ {N} → pd-func {op} {N}
    ; flat      = λ {N} → pd-flat {op} {N}
    ; pin-in    = λ {N} x → pin-ok (3 + N) n (flatMap op f s) (uρ N) p (pd-sub {op} {N} x)
    ; got       = λ N → got-bind (unpinAt (srcPins N)) (got-ok (3 + N) n (flatMap op f s) {ρ N} (uρ N) p)
    ; after     = λ {N} x → after-ok (3 + N) n (flatMap op f s) (uρ N) p (pd-sub {op} {N} x)
    ; pin-after = λ {N} x → pin-after-ok (3 + N) n (flatMap op f s) (uρ N) p (pd-sub {op} {N} x) }

  core-side : ∀ op → Side (λ N → listC (3 + N) n (core op) (ρ*h N) c₁) (jbd* op) c₁
  core-side op = tab-side n (core op) ρ*h uρ*h Dh c₁ ad₁

  -- The source's values read by `each` at the share's reader.
  eachS : Obs Timeline (IE A ∷ ⊤ ∷ Δ) A
  eachS = each valuesOf (connected (here refl))

  EachT : ℕ → Maybe (Tb.Listed A)
  EachT = Tab n eachS ρ*h c₁

  -- THE ELABORATED LANE'S SUBSCRIPTION is read off `each`'s value at the
  -- value's image, which `each` lists wherever the source is related: a
  -- lane is subscribed at every cut, its pair aligned only where the
  -- source's is.
  pickV : ℕ → Pos → Σ Pos (Admits Dh)
  pickV N l = pickAt (EachT N) l (outAt (EachT N) l) (λ h → _ , proj₂ (outAt-E (EachT N) h)) (admits-row n eachS uρ*h Dh ad₁) (c₁ , ad₁)

  -- The lanes' flatMap related to the plain flatMap.
  Core : FlatOp → Set₁
  Core op = ∀ {Sp} → Src Sp → (Ls : Lanes) → LanesCoh Ls → Aligned (maps env) ρ Sp p p* → LinkedOn (maps env) ρ Sp p p*
          → Rel Sp (Pd op) (λ N → listC (3 + N) n (core op) (ρ*h N) c₁) (jbd op) (jbd* op) p c₁

  ----------------------------------------------------------------------
  -- The layers

  -- THE LANES' FLATMAP: the shared hot is the source's elaborated rows,
  -- each value read off by `each valuesOf` under its image; each value's
  -- elaborated lane is the plain lane's.  Its rows
  -- are the plain flatMap's values and ends, along the source's map for
  -- the source's rows and each lane's for its own.
  --
  -- A lane's record is had only from a cut: `Lanes` wants the lane's
  -- value and its pair's alignment, and both are read off the source's
  -- row `TR (Ps N) q (out a)` and `RestAt.cuts` at it.  So `φ` and
  -- `Put` are written per cut, each lane row through its own
  -- lane's record at that cut; `back` is what lets the erasure read them
  -- at the cut settling the image.

  ----------------------------------------------------------------------
  -- The lanes

  -- What the source's and lanes' records give, for every operator.
  module Parts {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (lv : ∀ N ⦃ _ : OkAt Sp N ⦄ → HotsLive (maps env) N) where

    -- A value's elaborated row: the shared hot's row of its image, read by
    -- the lanes' flatMap, and the value `each` lists from it.
    val* : ℕ → Pos → Pos
    val* N q = Rel.φ (Out.rel Os) N q ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])

    -- And its lane's subscription.
    st* : ℕ → Pos → Pos
    st* N q = proj₁ (pickV N (val* N q))

    stAd* : ∀ N q → Admits Dh (st* N q)
    stAd* N q = proj₂ (pickV N (val* N q))

    -- The share's subscription, and the shared flatMap's table there.
    shp : Pos
    shp = p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]

    shL : ℕ → Tb.Listed (IE A)
    shL N = proj₁ (listC-ok (3 + N) n shared {ρ*s N} (uρ*s N) shp)

    shL-eq : ∀ N → listC (3 + N) n shared (ρ*s N) shp ≡ just (shL N)
    shL-eq N = proj₁ (proj₂ (listC-ok (3 + N) n shared {ρ*s N} (uρ*s N) shp))

    -- `each`'s table under the lanes' flatMap.
    okE : ∀ N → _
    okE N = listC-ok (3 + N) n eachS {ρ*h N} (uρ*h N) c₁

    -- An elaborated source value is the child's, which the share shows,
    -- and, quiet past its end, keeps.
    opaque
      unfolding sh-tab tt-tab uρ*s ttD
      shared-row : ∀ {N k x′} → TR (Tab n s* ρ*s sp* N) k (out x′) → sp* ≺ k → (k , out x′) ∈ rows (sh-tab N)
      shared-row {N} {k} {x′} y sk = proper-in (rows (shL N)) r λ cm lt → noPin (InvAt.quiet (tab-at n shared uρ*s Ds (admits-step Ds ad₄) N) (shL N , shL-eq N , cm) (shL N , shL-eq N , r) lt)
        where
          module SS = Share n srcᵉ src-block uρ* (lw* env) p* ad* N
          r : (k , out x′) ∈ rows (shL N)
          r = complete (listC-exact (3 + N) n shared (den-ex Ds N) shp (shL-eq N) (proj₂ (proj₂ (listC-ok (3 + N) n shared {ρ*s N} (uρ*s N) shp))))
                (SS.share-out (tr-in (3 + N) n s* {ρ*s N} (den-ex Ds N) (uρ*s N) sp* y) sk)
          noPin : ∀ {c} → PinBy c (out x′) → ⊥
          noPin (_ , () , _)

    -- A value the shared hot keeps past the lanes' flatMap's subscription
    -- is listed by `each` one lane down.
    opaque
      each-at : ∀ {N k x′ a} → (k , out x′) ∈ rows (sh-tab N) → c₁ ≺ k → valuesOf x′ ≡ a ∷ []
              → TR (Tab n eachS ρ*h c₁ N) (k ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) (out a)
      each-at {N} {k} {x′} {a} r ck rd =
        let outer = bind⁻ {m = listC (3 + N) n (connected (here refl)) (ρ*h N) c₁} (trans (sym (listC-is (3 + N) n eachS (ρ*h N) c₁)) (proj₁ (proj₂ (okE N))))
        in go (just-injective (trans (sym (connected-is (3 + N) n (here refl) c₁)) (proj₁ (proj₂ outer)))) (proj₂ (proj₂ outer))
       where
        go : ∀ {o} → rejoin c₁ (sh-tab N) ≡ o
           → bind (lanes (afterL (λ x → listC (3 + N) n (of (valuesOf x)) (ρ*h N))) (values (rows o))) (λ ls → just (mergeRows o ls)) ≡ just (proj₁ (okE N))
           → TR (Tab n eachS ρ*h c₁ N) (k ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) (out a)
        go refl e₁ =
         let ls , els , e₂ = bind⁻ {m = lanes (afterL (λ x → listC (3 + N) n (of (valuesOf x)) (ρ*h N))) (values (rows (rejoin c₁ (sh-tab N))))} e₁
         in proj₁ (okE N) , proj₁ (proj₂ (okE N)) , subst (λ L → _ ∈ rows L) (just-injective e₂)
              (merge-lane-out (rejoin c₁ (sh-tab N)) ls (lane-of {ln = afterL (λ x → listC (3 + N) n (of (valuesOf x)) (ρ*h N))} els (values⁺ (rejoin-in c₁ (sh-tab N) r ck)) (cong (λ m → bind m (λ l → just (Tb.past (k ⊕ [ sub c₁ ] ⊕ [ ix 1 ]) l))) (listC-is (3 + N) n (of (valuesOf x′)) (ρ*h N) (k ⊕ [ sub c₁ ] ⊕ [ ix 1 ])))) (of-past (k ⊕ [ sub c₁ ] ⊕ [ ix 1 ]) (valuesOf x′) rd))

    -- The elaborated source's rows lie past its subscription.
    each-inv = λ N → tab-at n s* uρ*s Ds adS N

    -- THE READER'S ROWS: each value of the source is the elaborated
    -- source's value at its image, which the shared flatMap keeps; the
    -- lanes' flatMap reads it under its subscription.
    each-row : ∀ {N q a} ⦃ _ : OkAt Sp N ⦄ → TR (S N) q (out a) → TR (Tab n eachS ρ*h c₁ N) (val* N q) (out a)
    each-row {N} {q} {a} x =
      [ (λ ((e′ , y , mt) , _) → proj₁ mt tt |>′ λ (x′ , eq , rd) →
           each-at (shared-row (subst (TR (Tab n s* ρ*s sp* N) (Rel.φ (Out.rel Os) N q)) eq y) (sk y))
             (≺-trans {c₁} {sp*} (part-≺ p* (ix 0 ∷ ix 1 ∷ ix 1 ∷ []) (last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []) refl) (sk y)) rd)
      , (λ sp → ⊥-elim (skip-out (proj₁ sp))) ]′ (Corr.row→ (Rel.corr (Out.rel Os) N) x tt)
      where
        skip-out : out a ≡ skip → ⊥
        skip-out ()
        sk : ∀ {e} → TR (Tab n s* ρ*s sp* N) (Rel.φ (Out.rel Os) N q) e → sp* ≺ Rel.φ (Out.rel Os) N q
        sk y = world-after (InvAt.world (each-inv N) y) (InvAt.real (each-inv N) y)

    -- Where the source is related, a value's lane is subscribed under its
    -- elaborated value.
    st*-val : ∀ {N q a} ⦃ _ : OkAt Sp N ⦄ → TR (S N) q (out a) → st* N q ≡ val* N q ⊕ [ ix 1 ]
    st*-val {N} {q} x = pickAt-t (EachT N) (val* N q) (outAt-t (each-row x))

    -- A value's elaborated lane's tables.
    tabE : A → Pos → ℕ → Maybe (Tb.Listed (IE B))
    tabE a stE = TabE n (laneᵉ a) ρ*h stE

    -- A lane related at a cut: its value, its two subscriptions, its
    -- record.
    record LaneRec (N : ℕ) : Set₁ where
      constructor laneRec
      field
        a   : A
        -- The row the lane is seated at: its value's, or the end that
        -- frees it, queued.
        seat : Pos
        stE : Pos
        -- The cuts the lane's pair is aligned at, among them this one
        -- wherever the source is related.
        Sl  : ℕ → Set
        ok  : ⦃ _ : OkAt Sp N ⦄ → OkAt Sl N
        alX : Aligned (maps env) ρ Sl (seat ⊕ [ ix 1 ]) stE
        lkX : LinkedOn (maps env) ρ Sl (seat ⊕ [ ix 1 ]) stE
        adm : Admits (lw env) (seat ⊕ [ ix 1 ])
        adm* : Admits Dh stE
        lane : Out n (f a) (laneᵉ a) ρ uρ ρι² ρ*h uρ*h (maps env) Sl (lw env) Dh (seat ⊕ [ ix 1 ]) stE

      -- Its subscription, its seat's second child.
      st : Pos
      st = seat ⊕ [ ix 1 ]

      -- The lane's plain tables.
      tab : Maybe (Tb.Listed B)
      tab = Tab n (f a) ρ st N

      -- Its elaborated tables.
      tab* : Maybe (Tb.Listed (IE B))
      tab* = tabE a stE N

    -- A LANE'S MAP: its record's.
    lφ : ∀ {N} → LaneRec N → Pos → Pos
    lφ {N} R y = Rel.φ (Out.rel (LaneRec.lane R)) N y

    -- And its puts: on rows of the elaborated lane, a pin's on a pin,
    -- and no end put.
    lPut : ∀ {N} → LaneRec N → Pos → Pos → Set
    lPut {N} R y l = Rel.Put (Out.rel (LaneRec.lane R)) N y l
                     × (Σ _ λ e* → TR (LaneRec.tab* R) l e* × (∀ {r} → TR (LaneRec.tab R) y (pin r) → Σ Pos λ p′ → e* ≡ pin p′))
                     × endAt (LaneRec.tab R) y ≡ false
                     × (∀ {e} → TR (LaneRec.tab R) y e → e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r)

    -- A lane's elaborated tables, at any cut.
    ETab : ∀ {N} → LaneRec N → ℕ → Maybe (Tb.Listed (IE B))
    ETab R M = tabE (LaneRec.a R) (LaneRec.stE R) M

    -- THE ELABORATED LANE'S END is the lane's end's image.
    lane-end-at : ∀ {N} (R : LaneRec N) M ⦃ _ : OkAt (LaneRec.Sl R) M ⦄ {c} → TR (Tab n (f (LaneRec.a R)) ρ (LaneRec.st R) M) c end
                → TR (ETab R M) (Rel.φ (Out.rel (LaneRec.lane R)) M c) end
    lane-end-at R M cx = corr-end (Rel.corr (Out.rel (LaneRec.lane R)) M) cx

    lane-end-image : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {c} → TR (LaneRec.tab R) c end → TR (LaneRec.tab* R) (lφ R c) end
    lane-end-image {N} R = lane-end-at R N

    -- A value's lane's facts, under its row: the source's facts at the
    -- row align the lane's pair, at every cut the source shows the same
    -- value's lane there.  Named, so two records of one lane compare by
    -- name.
    valAd : ∀ N {q a} → TR (S N) q (out a) → Admits (lw env) (q ⊕ [ ix 1 ])
    valAd N x = admits-row n s uρ (lw env) ad x

    OkL : ℕ → Pos → ℕ → Set
    OkL N q M = OkAt Sp M × (Σ A λ a′ → TR (S M) q (out a′)) × st* M q ≡ st* N q

    valAlX : ∀ N q → Aligned (maps env) ρ (OkL N q) (q ⊕ [ ix 1 ]) (st* N q)
    valAlX N q i M ⦃ okAt (ok , (_ , x) , eq) ⦄ =
      subst (AlignedAt (maps env) ρ M (q ⊕ [ ix 1 ])) (trans (sym (st*-val ⦃ ok ⦄ x)) eq)
        (λ j → aligned-r* {Ψ = maps env} {ρ = ρ} (aligned-⊕ {Ψ = maps env} {ρ = ρ} (at-only {Ψ = maps env} {ρ = ρ} (RestAt.cuts (Out.rest Os) M ⦃ ok ⦄ x tt)) (ix 1) (sub c₁) (λ ()))
           (ix 1 ∷ ix 0 ∷ ix 1 ∷ []) j M ⦃ okAt refl ⦄) i

    -- A LANE SEATED, as whatever subscribes under its value's row is.
    val-seat : ∀ N q M ⦃ _ : OkAt (OkL N q) M ⦄ → Seated (maps env) ρ M (q ⊕ [ ix 1 ]) (st* N q)
    val-seat N q M ⦃ okAt (ok , (a′ , x) , eq) ⦄ =
      subst (Seated (maps env) ρ M (q ⊕ [ ix 1 ])) (trans (sym (st*-val ⦃ ok ⦄ x)) eq)
        (RestAt.own-seat (Out.rest Os) M ⦃ ok ⦄ x tt (nl-ev (Rel.corr (Out.rel Os) M ⦃ ok ⦄) x (λ ())) (ix 1) [] (sub c₁) (ix 1 ∷ ix 0 ∷ ix 1 ∷ []))

    valLkX : ∀ N q → LinkedOn (maps env) ρ (OkL N q) (q ⊕ [ ix 1 ]) (st* N q)
    valLkX N q M ⦃ okAt (ok , (a′ , x) , eq) ⦄ =
      subst (Linked (q ⊕ [ ix 1 ])) (trans (sym (st*-val ⦃ ok ⦄ x)) eq)
        (linked-r* (linked-r (linked-l (RestAt.linked (Out.rest Os) M ⦃ ok ⦄ x tt (nl-ev (Rel.corr (Out.rel Os) M ⦃ ok ⦄) x (λ ()))) (ix 1)) (sub c₁))
           (ix 1 ∷ ix 0 ∷ ix 1 ∷ []))
      , lv M ⦃ ok ⦄ , val-seat N q M ⦃ okAt (ok , (a′ , x) , eq) ⦄

    -- A value's lane, subscribed under its row.
    valRec : ∀ N → ValAt N → LaneRec N
    valRec N (valAt q a x) = laneRec a q (st* N q) (OkL N q) (λ ⦃ i ⦄ → okAt (i , (a , x) , refl))
      (valAlX N q) (valLkX N q) (valAd N x) (stAd* N q)
      (Ls a sh-tab tt-tab uρ*h ttD shD (q ⊕ [ ix 1 ]) (st* N q) (valAd N x) (stAd* N q) (valAlX N q) (valLkX N q))

    -- A queued lane's facts, under the end of the lane it waited on:
    -- that lane's facts at its end align the pair, the elaborated lane
    -- queued under the end's image, read off the elaborated lane's end.
    qStAt : ∀ {N} (R : LaneRec N) → ℕ → Pos → Σ Pos (Admits Dh)
    qStAt R M c = pickAt (ETab R M) l (endAt (ETab R M) l) (λ h → end , endAt-E (ETab R M) h) (admits-row n (laneᵉ ((LaneRec.a R))) uρ*h Dh (LaneRec.adm* R)) (c₁ , ad₁)
      where l = Rel.φ (Out.rel (LaneRec.lane R)) M c

    qSt : ∀ {N} (R : LaneRec N) → Pos → Pos
    qSt {N} R c = proj₁ (qStAt R N c)

    qAd* : ∀ {N} (R : LaneRec N) c → Admits Dh (qSt R c)
    qAd* {N} R c = proj₂ (qStAt R N c)

    qSt-end : ∀ {N} (R : LaneRec N) M ⦃ _ : OkAt (LaneRec.Sl R) M ⦄ {c} → TR (Tab n (f (LaneRec.a R)) ρ (LaneRec.st R) M) c end
            → proj₁ (qStAt R M c) ≡ Rel.φ (Out.rel (LaneRec.lane R)) M c ⊕ [ ix 1 ]
    qSt-end R M {c} cx = pickAt-t (ETab R M) (Rel.φ (Out.rel (LaneRec.lane R)) M c) (endAt-I (ETab R M) (lane-end-at R M cx))

    qAd : ∀ {N} (R : LaneRec N) {c} → TR (LaneRec.tab R) c end → Admits (lw env) (c ⊕ [ ix 1 ])
    qAd R cx = admits-row n (f (LaneRec.a R)) uρ (lw env) (LaneRec.adm R) cx

    OkQ : ∀ {N} → LaneRec N → Pos → ℕ → Set
    OkQ {N} R c M = OkAt (LaneRec.Sl R) M × TR (Tab n (f (LaneRec.a R)) ρ (LaneRec.st R) M) c end × proj₁ (qStAt R M c) ≡ qSt R c

    qAlX : ∀ {N} (R : LaneRec N) c → Aligned (maps env) ρ (OkQ R c) (c ⊕ [ ix 1 ]) (qSt R c)
    qAlX R c i M ⦃ okAt (ok , cx , eq) ⦄ =
      subst (AlignedAt (maps env) ρ M (c ⊕ [ ix 1 ])) (trans (sym (qSt-end R M ⦃ ok ⦄ cx)) eq)
        (λ j → aligned-⊕ {Ψ = maps env} {ρ = ρ} (at-only {Ψ = maps env} {ρ = ρ} (RestAt.cuts (Out.rest (LaneRec.lane R)) M ⦃ ok ⦄ cx tt)) (ix 1) (ix 1) (λ ()) j M ⦃ okAt refl ⦄) i

    -- A queued lane, as whatever subscribes under the end it waited on is.
    q-seat : ∀ {N} (R : LaneRec N) c M ⦃ _ : OkAt (OkQ R c) M ⦄ → Seated (maps env) ρ M (c ⊕ [ ix 1 ]) (qSt R c)
    q-seat R c M ⦃ okAt (ok , cx , eq) ⦄ =
      subst (Seated (maps env) ρ M (c ⊕ [ ix 1 ])) (trans (sym (qSt-end R M ⦃ ok ⦄ cx)) eq)
        (RestAt.own-seat (Out.rest (LaneRec.lane R)) M ⦃ ok ⦄ cx tt (nl-ev (Rel.corr (Out.rel (LaneRec.lane R)) M ⦃ ok ⦄) cx (λ ())) (ix 1) [] (ix 1) [])

    qLkX : ∀ {N} (R : LaneRec N) c → LinkedOn (maps env) ρ (OkQ R c) (c ⊕ [ ix 1 ]) (qSt R c)
    qLkX R c M ⦃ okAt (ok , cx , eq) ⦄ =
      subst (Linked (c ⊕ [ ix 1 ])) (trans (sym (qSt-end R M ⦃ ok ⦄ cx)) eq)
        (linked-r (linked-l (RestAt.linked (Out.rest (LaneRec.lane R)) M ⦃ ok ⦄ cx tt (nl-ev (Rel.corr (Out.rel (LaneRec.lane R)) M ⦃ ok ⦄) cx (λ ()))) (ix 1)) (ix 1))
      , proj₁ (proj₂ (LaneRec.lkX R M ⦃ ok ⦄)) , q-seat R c M ⦃ okAt (ok , cx , eq) ⦄

    -- A value's lane, queued under the end of the lane it waited on.
    queuedRec : ∀ N (R : LaneRec N) {c} → TR (LaneRec.tab R) c end → A → LaneRec N
    queuedRec N R {c} cx a = laneRec a c (qSt R c) (OkQ R c) (λ ⦃ i ⦄ → okAt (LaneRec.ok R ⦃ i ⦄ , cx , refl))
      (qAlX R c) (qLkX R c) (qAd R cx) (qAd* R c)
      (Ls a sh-tab tt-tab uρ*h ttD shD (c ⊕ [ ix 1 ]) (qSt R c) (qAd R cx) (qAd* R c) (qAlX R c) (qLkX R c))

    -- The lane whose table holds a row at `y`: a lane's row need not lie
    -- under its subscription, read off a hot or in a cascade its timer
    -- made.
    holder : ∀ {N} → List (LaneRec N) → Pos → Maybe (LaneRec N)
    holder Rs y = lastWith (λ R → rowAt (LaneRec.tab R) y) Rs

    -- The lane among some that ends at `c`.
    waitedOn : ∀ {N} → List (LaneRec N) → ∀ c → Maybe (Σ (LaneRec N) λ R → TR (LaneRec.tab R) c end)
    waitedOn []       c = nothing
    waitedOn (R ∷ Rs) c with endsAt (LaneRec.tab R) c
    ... | just x  = just (R , x)
    ... | nothing = waitedOn Rs c

    -- Where `each` shows the shared hot's row at `l`: a value (a mark,
    -- the image of a plain skip) by its lane's outer skip, any other
    -- row where the share's reader does.
    srcAt : ℕ → Pos → Pos
    srcAt N l = if outAt (Tab n s* ρ*s sp* N) l then (l ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else l ⊕ [ sub c₁ ]

    -- A source row's image, read through the shared hot.
    srcφ : ℕ → Pos → Pos
    srcφ N k = srcAt N (Rel.φ (Out.rel Os) N k)

    -- Two labels stripped or one, the shared hot's row again.
    src-up : ∀ N l → up (srcAt N l) ≡ l ⊎ ups 2 (srcAt N l) ≡ l
    src-up N l = go (outAt (Tab n s* ρ*s sp* N) l)
      where
        go : ∀ b → up (if b then (l ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else l ⊕ [ sub c₁ ]) ≡ l
                 ⊎ ups 2 (if b then (l ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else l ⊕ [ sub c₁ ]) ≡ l
        go true  = inj₂ (trans (cong up (up-⊕ (l ⊕ [ sub c₁ ]) (ix 0))) (up-⊕ l (sub c₁)))
        go false = inj₁ (up-⊕ l (sub c₁))

    -- THE MERGES' MAP, given each cut's lanes.  A lane row is imaged
    -- through its lane's record at the cut; the skip a queue leaves past
    -- a lane's end at its end image's; a value's marker at the marker of
    -- its elaborated value; any source row through the shared hot, which
    -- ends where the source does.
    module Tabs (op : FlatOp) (lanes : ∀ N → List (LaneRec N)) where
      -- A row's image, given the lane holding it and the lane ending just
      -- above it.
      rowφ : ∀ N → Pos → Maybe (LaneRec N) → Maybe (LaneRec N) → Pos
      rowφ N y (just R) _        = lφ R y
      rowφ N y nothing  (just R) = lφ R (up y) ⊕ [ ix 0 ]
      rowφ N y nothing  nothing  = if isMarker N y then val* N (up y) ⊕ [ ix 0 ]
                                   else srcφ N y

      ends-above : ∀ {N} → Pos → List (LaneRec N) → Maybe (LaneRec N)
      ends-above y = lastWith (λ R → endAt (LaneRec.tab R) (up y))

      φ′ : ℕ → Pos → Pos
      φ′ N y = rowφ N y (holder (lanes N) y) (ends-above y (lanes N))

      -- A row is late as the lane holding it says, or else a source row
      -- as the source says.
      lateAt : ∀ N → Pos → Maybe (LaneRec N) → Set
      lateAt N y (just R) = Rel.Late (Out.rel (LaneRec.lane R)) N y
      lateAt N y nothing  = (Σ _ λ e → TR (S N) y e) × Rel.Late (Out.rel Os) N y

      Late′ : ℕ → Pos → Set
      Late′ N y = lateAt N y (holder (lanes N) y)

      -- A row is put as the lane holding it says, or else as the source
      -- says of its skip, or a queue's skip past a lane's end on its own
      -- image.
      putAt : ∀ N → Pos → Pos → Maybe (LaneRec N) → Set
      putAt N y l (just R) = lPut R y l
      putAt N y l nothing  = (Σ Pos λ l′ → TR (S N) y skip × Rel.Put (Out.rel Os) N y l′ × l ≡ srcAt N l′ × Σ _ (Cut n s* ρ*s sp* N l′))
                           ⊎ (T (M.is-just (ends-above y (lanes N))) × (Σ _ λ e → TR (P op N) y e) × l ≡ φ′ N y)

      Put′ : ℕ → Pos → Pos → Set
      Put′ N y l = putAt N y l (holder (lanes N) y)
