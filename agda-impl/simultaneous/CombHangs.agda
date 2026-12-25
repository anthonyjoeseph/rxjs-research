{-# OPTIONS --guardedness #-}

-- WHERE THE FLATMAP'S COMBINED RUN HANGS (`view`): at a hang of the
-- lanes' flatMap's or of a hot in scope the scan has not stopped before,
-- or at one of the lanes' flatMap's held before the scan's end; each of
-- the lanes' flatMap's is one (`keeps`), and each of a hot's the scan has
-- not stopped before (`watched`).  And where the scan stops against them:
-- past the lanes' flatMap's end (`stop-end`), and before whatever that
-- end and the outer's precede without leading (`stop-past`).
module simultaneous.CombHangs where

open import Data.Bool using (T; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (nothing; just)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; end; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺-trans; ≼-trans; ≼-≺-≺; ≺→≼; ≺-ext)
open import denotation.Laws.Truth using (past-sub)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-refl; Hots; W⁼; here; inW; step; w-up; InvAt; plain-ix; plain-last; ⊑-inside; inside-⊑; ⊕-injʳ)
import quickcheck.Tabled as Tb
open import simultaneous.CombCorr using (module CombCorr)
open import simultaneous.HangOff using (flat-hang-off)
open import simultaneous.Horizon using (Tag; free; held; hold; sub-between; module Cuts; module ConnBd)
open import simultaneous.HorizonJoin using (module JoinBd)
open import simultaneous.HorizonTree using (bd; BdEnv; EnvB; Cut; bodyρ; bodyU)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.LaneEndSched using (tr-in)
open import simultaneous.LayerHots using (module LayerHots)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.RowOff using (each-off-at)
open import simultaneous.SObs using (lone; laneB; closeB; module Elaborate)
open import simultaneous.TableDen using (DenOf; den; den-ex; den-ok; den-cons; dbd; dsettles; hlaw; hlist; hev; Admits; admits-at; admits-step; tab-at)
open import simultaneous.TableEnv using (EnvR; lw; lw*)
open import simultaneous.TableFlat using (module Flat; ≼-ˡ)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren; wk; _⊕ˡ_; ⊑-⊕ˡ)
open import simultaneous.TableRows using (part-≺)
open import simultaneous.TreeBounded using (listHot; admits-body; env-elim; env-in; env-lead; tree-ends; tree-bounded)
open import simultaneous.WatchBd using (concat-bd; j-view; watch-bd→; watch-bd←; Stop; Named; Hot3; fed-bd→; fed-watch; fed-lane; comb-bd→; comb-bd←)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; each; closer; combined; watch)

private
  below : ∀ l x {c} → (l ⊕ [ x ]) ≼ c → l ≼ c
  below l x {c} le = ≼-trans {l} {l ⊕ [ x ]} {c} (≼-ˡ l (x ∷ [])) le

module CombHangs {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) (op : FlatOp) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open LayerHots n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (CoreQ; sh-past; sh-w)
  open CombCorr n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op using (tk; Rd; module Last)

  -- The hots in scope's elaborated hangs, through the renaming.
  ιβ* : BdEnv Γ
  ιβ* i = dbd (lw* env) (ρι (∈-map⁺ AIE i))

  -- The scope the scan reads: the lanes' flatMap's hot past the layers'.
  ρᵇ : ℕ → All Tb.Listed (IE B ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ)
  ρᵇ = bodyρ n (core op) {ρ*c} uρ*c c₂

  uρᵇ : ∀ N → UncutEnv (ρᵇ N)
  uρᵇ = bodyU n (core op) {ρ*c} uρ*c c₂

  Dᵇ : DenOf ρᵇ
  Dᵇ = den-cons (listHot false n (core op) {ρ*c} uρ*c Dc c₂ ad₂)

  ad₀ : Admits Dᵇ c₀
  ad₀ = admits-body false n (core op) {ρ*c} uρ*c Dc c₂ ad₂

  -- The combined run's hangs, the scan's end among its rows, and a
  -- `nothing` before a position: the scan has stopped there.
  InBd : ℕ → Pos → Tag → Set
  InBd = bd n (inner op) ρ*c uρ*c (dbd Dc) c₂

  Comb : ℕ → Pos → Ev (IE B) → Set
  Comb = Cut n (combined op tk) ρᵇ c₀

  Stopped : ℕ → Pos → Set
  Stopped = Stop tk n ρᵇ c₀

  ----------------------------------------------------------------------
  -- A hot in scope's, under each layer

  private
    env-s : ∀ {N b g} → EnvB ιβ* N b g → EnvB (dbd Ds) N b g
    env-s = env-elim ιβ* (λ i x → env-in (dbd Ds) (there (ρι (∈-map⁺ AIE i))) x)

    env-c : ∀ {N b g} → EnvB ιβ* N b g → EnvB (dbd Dc) N b g
    env-c = env-elim ιβ* (λ i x → env-in (dbd Dc) (there (there (there (ρι (∈-map⁺ AIE i))))) x)

    env-b : ∀ {N b g} → EnvB ιβ* N b g → EnvB (dbd Dᵇ) N b g
    env-b = env-elim ιβ* (λ i x → env-in (dbd Dᵇ) (there (there (there (there (ρι (∈-map⁺ AIE i)))))) x)

  -- No row of the lanes' flatMap's leads one, nor of the outer's.
  env-core : ∀ {N l e b g} → TR (CoreQ op N) l e → EnvB ιβ* N b g → ¬ l ⊑ b
  env-core {N} y e = env-lead Dc ad₁ (env-c e) (inW (InvAt.world (tab-at n (core op) uρ*c Dc ad₁ N) y))

  env-outer : ∀ {N es b g} → (es , end) ∈ Tb.rows (sh-tab N) → EnvB ιβ* N b g → ¬ es ⊑ b
  env-outer {N} ms e = env-lead Ds (admits-step Ds ad₄) (env-s e) (inW (sh-w N ms))

  -- One holds under itself.
  hold-under : ∀ {N b} g → EnvB ιβ* N b g → hold g b ⊑ b
  hold-under {b = b} free     _ = ⊑-refl b
  hold-under         (held q) e = env-elim ιβ* (λ i bi → Cuts.Settles.held-under (denotes i) bi) e
    where
      denotes : ∀ {X : Set} (i : X ∈ Γ) → _
      denotes i = dsettles (lw* env) (ρι (∈-map⁺ AIE i))

  ----------------------------------------------------------------------
  -- The layers' hots'

  -- The outer's hangs are the lanes' flatMap's, the closer's the outer's.
  outer-core : ∀ op′ {N b g} → dbd Dc (there (here refl)) N b g → jbd* op′ N b g
  outer-core (mergeᶠ nothing)  x = JoinBd.outerB (JoinBd.outerB x)
  outer-core (mergeᶠ (just k)) x = JoinBd.outerB (JoinBd.outerB x)
  outer-core switchᶠ           x = JoinBd.outerB (JoinBd.outerB x)
  outer-core exhaustᶠ          x = JoinBd.outerB (JoinBd.outerB x)

  opaque
    unfolding clD
    closer-outer : ∀ {N b g} → dbd Dc (here refl) N b g → dbd Dc (there (here refl)) N b g
    closer-outer x with concat-bd n uρ*h (dbd Dh) _ _ {c₃ ⊕ [ ix 1 ]} x
    ... | inj₂ (_ , ())
    ... | inj₁ (_ , y) with j-view y
    ...   | inj₁ z = z
    ...   | inj₂ (_ , _ , _ , _ , ())

  ----------------------------------------------------------------------
  -- No hang of the lanes' flatMap's lies under its subscription

  private
    hot-off : ∀ {N h} → Hots (den Dc N) h → ¬ c₁ ⊑ h
    hot-off {N} hh le = proj₂ (proj₁ ad₂) (N , hh) (step here plain-ix) (⊑-inside le)

    each-past : ∀ {N q e} → TR (listC (3 + N) n eachS (ρ*c N) c₁) q e → c₁ ≺ q × ¬ c₁ ⊑ q
    each-past {N} y =
      each-off-at (Hots (den Dc N)) c₁ (admits-at Dc ad₁ N) hot-off (3 + N) n {there (here refl)} valuesOf (den Dc N) (hev shD N) refl
        (λ y′ → inj₂ (inj₁ (_ , y′))) (λ y′ → sh-past N (ix 0 ∷ ix 1 ∷ []) (hlist shD N y′)) (proj₁ (den-ok Dc N (there (here refl))))
        (tr-in (3 + N) n eachS {ρ*c N} (den-ex Dc N) (uρ*c N) c₁ y)

    each-hang : ∀ {N b g} → bd n eachS ρ*c uρ*c (dbd Dc) c₁ N b g → dbd Dc (there (here refl)) N b g
    each-hang x with j-view x
    ... | inj₁ z = z
    ... | inj₂ (_ , _ , _ , _ , ())

  core-hang-off : ∀ {N b g} → jbd* op N b g → ¬ c₁ ⊑ b
  core-hang-off {N} = flat-hang-off n _ eachS uρ*c Dc ad₁ hot-off each-past
    (λ x → env-lead Dc ad₁ (env-in (dbd Dc) (there (here refl)) (each-hang x)) here) op

  ----------------------------------------------------------------------
  -- The scan's stop

  -- IT STOPS PAST THE LANES' FLATMAP'S END.
  stop-end : ∀ {N z} → Stopped N z → Σ Pos λ l → TR (CoreQ op N) l end × l ≺ z
  stop-end {N} {z} st = go (La.S.stopped-to st)
    where
      module La = Last N
      go : (Σ Pos λ c → La.S.Bend c × (c ⊕ [ ix 1 ] ⊕ [ ix 0 ]) ≺ z) → Σ Pos λ l → TR (CoreQ op N) l end × l ≺ z
      go (c , be , lt) = let (l , h , le) = La.S.Bend.allEnd be laneB in
        l , La.S.Fa.row h , ≼-≺-≺ {l} {c} {z} (below l (sub (La.S.rb laneB)) {c} le) (≼-≺-≺ {c} {c ⊕ [ ix 1 ] ⊕ [ ix 0 ]} {z} (≼-ˡ c (ix 1 ∷ ix 0 ∷ [])) lt)

  -- That end lies at or before the last of the branches'.
  before-last : ∀ {N l} → TR (CoreQ op N) l end → l ≼ Last.aEnd N
  before-last {N} {l} y = let (_ , _ , le) = Last.S.Bend.allEnd (Last.a-bend N y) laneB in below l (sub (Last.S.rb N laneB)) {Last.aEnd N} le

  -- What the lanes' flatMap's end precedes, that end leading it no more
  -- than an outer's end it reads, everything at the branches' last end
  -- precedes.
  past-last : ∀ {N l z} → TR (CoreQ op N) l end → l ≺ z → ¬ l ⊑ z → (∀ {es} → (es , end) ∈ Tb.rows (sh-tab N) → l ≡ es ⊕ [ sub c₁ ] → ¬ es ⊑ z)
            → ∀ zs → (Last.aEnd N ⊕ˡ zs) ≺ z
  past-last {N} {l} {z} y lt nl ne zs = go (Last.a-at N y)
    where
      a : Pos
      a = Last.aEnd N

      by : ∀ r → r ≺ z → ¬ r ⊑ z → r ⊑ a → (a ⊕ˡ zs) ≺ z
      by r rz nr ra = past-sub {r} {r} {z} {a ⊕ˡ zs} (⊑-refl r) rz nr (⊑-trans ra (⊑-⊕ˡ a zs))

      go : _ → (a ⊕ˡ zs) ≺ z
      go (inj₁ eq)                   = by l lt nl (subst (l ⊑_) (sym eq) (_ , refl))
      go (inj₂ (es , ms , leq , eq)) = by es (≺-trans {es} {l} {z} (subst (es ≺_) (sym leq) (≺-ext es [])) lt) (ne ms leq) (subst (es ⊑_) (sym eq) (⊑-⊕ˡ es (sub Rd ∷ ix 1 ∷ last ∷ sub (Last.S.rb N closeB) ∷ [])))

  -- SO THE SCAN HAS STOPPED THERE.
  stop-past : ∀ {N l z} → TR (CoreQ op N) l end → l ≺ z → ¬ l ⊑ z → (∀ {es} → (es , end) ∈ Tb.rows (sh-tab N) → l ≡ es ⊕ [ sub c₁ ] → ¬ es ⊑ z) → Stopped N z
  stop-past {N} y lt nl ne = Last.S.stopped-fr N (Last.a-bend N y) (past-last y lt nl ne (ix 1 ∷ ix 0 ∷ []))

  -- And before every hot's hang its end precedes.
  stop-env : ∀ {N l b g} → TR (CoreQ op N) l end → EnvB ιβ* N b g → l ≺ hold g b → Stopped N (hold g b)
  stop-env {g = g} y e lt = stop-past y lt (λ le → env-core y e (⊑-trans le (hold-under g e))) (λ ms _ le → env-outer ms e (⊑-trans le (hold-under g e)))

  -- What the scan's end stands on leads no hot's hang.
  stop-lead : ∀ {N k b g} → Comb N (k ⊕ [ last ]) end → EnvB ιβ* N b g → ¬ k ⊑ b
  stop-lead {N} {k} y e = env-lead Dᵇ ad₀ (env-b e) (at (w-up plain-last (inW (InvAt.world (tab-at n (combined op tk) uρᵇ Dᵇ ad₀ N) y))))
    where
      at : c₀ ≡ k ⊕ [ last ] ⊎ W⁼ (Hots (den Dᵇ N)) c₀ k → W⁼ (Hots (den Dᵇ N)) c₀ k
      at (inj₂ w)  = w
      at (inj₁ eq) with ⊕-injʳ c₂ k eq
      ... | ()

  -- No stop lies between a hot's hold and the scan's end.
  end-unstopped : ∀ {N b g} → EnvB ιβ* N b g → (∀ {c} → Comb N c end → hold g b ≺ c) → ¬ Stopped N (hold g b)
  end-unstopped {N} {b} {g} e al st = go (Last.S.stopped-to N st)
    where
      go : (Σ Pos λ c → Last.S.Bend N c × (c ⊕ [ ix 1 ] ⊕ [ ix 0 ]) ≺ hold g b) → ⊥
      go (c , be , lt) = at (c ⊕ [ ix 1 ] ⊕ [ ix 0 ]) lt (Last.S.end-cb N be)
        where
          at : ∀ k → k ≺ hold g b → Comb N (k ⊕ [ last ]) end → ⊥
          at k kh y = stop-lead y e (⊑-trans (sub-between {k} {k ⊕ [ last ]} {hold g b} (_ , refl) (≺→≼ {k} {hold g b} kh) (≺→≼ {hold g b} {k ⊕ [ last ]} (al y))) (hold-under g e))

  ----------------------------------------------------------------------
  -- The hangs

  data Hang (N : ℕ) (b : Pos) (g : Tag) : Set where
    running : jbd* op N b g ⊎ EnvB ιβ* N b g → ¬ Stopped N (hold g b) → Hang N b g
    after   : jbd* op N b g → (∀ {c} → Comb N c end → hold g b ≺ c) → Hang N b g

  private
    read : ∀ {N b g} → (Σ Pos λ q → bd n tk ρᵇ uρᵇ (dbd Dᵇ) q N b g) ⊎ Hot3 (dbd Dᵇ) N b g → jbd* op N b g ⊎ EnvB ιβ* N b g
    read (inj₁ (q , x))        = inj₂ (env-elim (Named (dbd Dᵇ) Γ (wk (wk (wk (wk ρι))))) (λ i y → env-in ιβ* i y) (watch-bd→ n uρᵇ (dbd Dᵇ) Γ (wk (wk (wk (wk ρι)))) {q} x))
    read (inj₂ (inj₁ x))        = inj₁ (outer-core op x)
    read (inj₂ (inj₂ (inj₁ x))) = inj₁ x
    read (inj₂ (inj₂ (inj₂ x))) = inj₁ (outer-core op (closer-outer x))

  view : ∀ {N b g} → InBd N b g → Hang N b g
  view {N} {b} {g} (ConnBd.bodyB x) = let (y , ns) = comb-bd→ n op tk uρᵇ (dbd Dᵇ) {c₀} x in running (read (fed-bd→ n op tk uρᵇ (dbd Dᵇ) {c₀} y)) ns
  view {b = b} (ConnBd.burstB x ins) = ⊥-elim (core-hang-off x (inside-⊑ c₁ b ins))
  view (ConnBd.echoB x _ al)         = after x al
  view (ConnBd.keptB x _ al)         = after x al

  -- EVERY HANG OF THE LANES' FLATMAP'S is one: it holds before the lanes'
  -- flatMap's end, which the scan stops past.
  keeps : ∀ {N b g} → jbd* op N b g → InBd N b g
  keeps {N} {b} {g} x = ConnBd.bodyB (comb-bd← n op tk uρᵇ (dbd Dᵇ) {c₀} g (fed-lane n op tk uρᵇ (dbd Dᵇ) {c₀} x) unstopped)
    where
      unstopped : ¬ Stopped N (hold g b)
      unstopped st = let (l , y , lt) = stop-end st in tree-ends false n (core op) ρ*c uρ*c Dc c₁ ad₁ x y lt

  -- And every one of a hot in scope's the scan has not stopped before.
  watched : ∀ {N b g} → EnvB ιβ* N b g → ¬ Stopped N (hold g b) → InBd N b g
  watched {N} {b} {g} e ns = ConnBd.bodyB (comb-bd← n op tk uρᵇ (dbd Dᵇ) {c₀} g (fed-watch n op tk uρᵇ (dbd Dᵇ) {c₀}
    (watch-bd← n uρᵇ (dbd Dᵇ) Γ (wk (wk (wk (wk ρι)))) {c₀ ⊕ [ ix 0 ] ⊕ [ ix 1 ]} (env-elim ιβ* (λ i y → env-in _ i y) e))) ns)

  -- Which are the only hot's.
  live : ∀ {N b g} → InBd N b g → EnvB ιβ* N b g → ¬ Stopped N (hold g b)
  live x e with view x
  ... | running _ ns = ns
  ... | after _ al   = end-unstopped e al
