{-# OPTIONS --safe --guardedness #-}

-- A BINDER'S TRACKER SHOWS ITS ANNOTATED ROWS through the trackers'
-- merges: a row of the annotation past where its tracker reads, below a
-- position the trackers have few rows before, is the tracker's own row
-- one `sub` below it, a value as its routes and a silent row silent.
module simultaneous.TrackShows where

open import simultaneous.CutEnv using (Finite; fin-each; of-ok; full; fin-rejoin; fin-sub)
open import denotation.Laws.Worlds using (ok-step; ok-in)
open import Tree using (of)
open import simultaneous.HeldMap using (module MapRun)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (lookup)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Bool.Properties using (T-≡)
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; map; connected; mergeᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh; <ᵖ-down)
open import denotation.EmissionSet using (EmissionSet; Den; Proper; module Op; hot; enter; DenEnv; Ev; out; skip; pin; end; Few;
  Truncate; Rejoin; shown; heard; ended; Bare; Work; LaneOf; MapT; map-out; map-skip; map-pin;
  map-end; module Merge; at-out; on-out; _≺_; _≼_)
open import denotation.Read using (Visible)
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-≺-≺; ≺→≼; ≼-or-≻)
open import simultaneous.CutEnv using (GoodEnv; inv-ev; upto; Cutoff; ev)
open import denotation.Laws.Worlds using (Hots; Ok; Lawful; InvAt; InvD; world-after)
open import denotation.Laws.Worlds.Leaves using (of-inv; of-reach)
open import denotation.Laws.Shows using (k-shows; shows-k)
open import denotation.Laws.ShowsOps using (sk-of; sk-mapT)
open import denotation.Laws.Lift using (few-lift; few-below)
open import denotation.Laws.Rejoined using (row-reach)
open import denotation.Laws.Count using (em)
open import denotation.Up using (up; up-⊕)
import denotation.Laws.ShowsJoin as SJ
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.HeldConnEv using (shows-ev)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; Routes; trackers) renaming (past to routes-past)

-- Where a binder stands among the binders: the index its tracker reports.
pos : ∀ {X : Set} {Γ : List Set} → X ∈ Γ → ℕ
pos (here _)  = zero
pos (there j) = suc (pos j)

-- Where the trackers merged at `s` read a binder's tracker: down the
-- merge's `false` side once per binder before it, then its `true` side.
Jt : ∀ {X : Set} {Γ : List Set} → X ∈ Γ → Pos → Pos
Jt (here _)  s = (s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]
Jt (there j) s = Jt j ((s ⊕ [ ix 1 ]) ⊕ [ ix 1 ])

-- A map, under every approximant as under the meaning.
map-ev : ∀ m {Δ A B} (g : A → B) (o : Obs Timeline Δ A) (env : DenEnv Δ) → ev m (map g o) env ≡ Op.map g (ev m o env)
map-ev (upto K n) g o env = refl

-- A binder read, likewise.
conn-ev : ∀ m {Δ X} (x : X ∈ Δ) (env : DenEnv Δ) → ev m (connected x) env ≡ lookup env x
conn-ev (upto K n) x env = refl

-- A TWO-WAY MERGE of programs at `s`: each side read at its value's
-- second child, each of its rows the merge's.
module Two (m : Cutoff) {Δ B} (f : Bool → Obs Timeline Δ B) (env : DenEnv Δ) (g : GoodEnv env) (s : Pos) (oks : Ok (Hots env) s) where
  F : Bool → Den B
  F b = ev m (f b) env

  o : EmissionSet Bool
  o = enter (Op.of (true ∷ false ∷ [])) s

  module MJ = Merge F o

  finJ : Finite MJ.JoinT
  finJ = fin-each m (mergeᶠ nothing) f (true ∷ false ∷ []) env (proj₂ g) s

  Oq : Bool → Pos
  Oq true  = s ⊕ [ ix 0 ]
  Oq false = s ⊕ [ ix 1 ]

  orow : ∀ b → o (Oq b) (out b)
  orow true  = at-out , of-reach s 0 (true ∷ false ∷ []) {s ⊕ [ ix 0 ]} {out true}
  orow false = on-out at-out , of-reach s 0 (true ∷ false ∷ []) {s ⊕ [ ix 1 ]} {out false}

  okL : ∀ b → Ok (Hots env) (Oq b ⊕ [ ix 1 ])
  okL b = of-ok (true ∷ false ∷ []) oks (orow b)

  lift : ∀ b {k e} → enter (F b) (Oq b ⊕ [ ix 1 ]) k e → Work e → Truncate MJ.JoinT k e
  lift b y w = full finJ (MJ.lane (orow b) tt (y , world-after (InvAt.world I y) (InvAt.real I y)) (λ ()) w)
    where I = inv-ev m (f b) env g (Oq b ⊕ [ ix 1 ]) (okL b)

-- The trackers at `X ∷ Γ`, as a merge, under every approximant as under
-- the meaning.
trk-ev : ∀ m {Δ X} Γ i (ρ : ∀ {Y} → Y ∈ L.map AIE (X ∷ Γ) → Y ∈ Δ) (env : DenEnv Δ)
       → ev m (trackers (X ∷ Γ) i ρ) env
       ≡ Op.flatMap (mergeᶠ nothing) (λ b → ev m (if b then map (λ a → i , routes-past a) (connected (ρ (here refl))) else trackers Γ (suc i) (λ j → ρ (there j))) env)
                    (Op.of (true ∷ false ∷ []))
trk-ev (upto K n) Γ i ρ env = refl

module Trk (m : Cutoff) {Δ} (env : DenEnv Δ) (g : GoodEnv env) where

  -- The trackers at `X ∷ Γ`: the binder's own, and the rest's.
  Side : ∀ {X} Γ → ℕ → (∀ {Y} → Y ∈ L.map AIE (X ∷ Γ) → Y ∈ Δ) → Bool → Obs Timeline Δ (ℕ × Routes)
  Side Γ i ρ b = if b then map (λ a → i , routes-past a) (connected (ρ (here refl))) else trackers Γ (suc i) (λ j → ρ (there j))

  trk-op : ∀ {X} Γ i (ρ : ∀ {Y} → Y ∈ L.map AIE (X ∷ Γ) → Y ∈ Δ)
         → ev m (trackers (X ∷ Γ) i ρ) env ≡ Op.flatMap (mergeᶠ nothing) (λ b → ev m (Side Γ i ρ b) env) (Op.of (true ∷ false ∷ []))
  trk-op Γ i ρ = trk-ev m Γ i ρ env

  -- A VALUE OF THE BINDER'S ANNOTATION past where its tracker reads is
  -- the tracker's report.
  shown-trk : ∀ Γ i (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (T : ∀ {X} → X ∈ Γ → EmissionSet (AIE X))
            → (∀ {X} (j : X ∈ Γ) → lookup env (ρ (∈-map⁺ AIE j)) ≡ hot (Proper (T j))) → (∀ {X} (j : X ∈ Γ) → Finite (T j))
            → ∀ {X} (j : X ∈ Γ) s → Ok (Hots env) s → ∀ {Y a} → Proper (T j) Y (out a) → Jt j s ≺ Y
            → enter (ev m (trackers Γ i ρ) env) s (Y ⊕ [ sub (Jt j s) ]) (out (pos j + i , routes-past a))
  shown-trk [] i ρ T hs FT () s oks py jy
  shown-trk (X ∷ Γ) i ρ T hs FT (there j) s oks {a = a} py jy =
    subst (λ d → enter d s _ (out (suc (pos j) + i , routes-past a))) (sym (trk-op Γ i ρ))
      (MG.lift false (subst (λ n → enter (ev m (trackers Γ (suc i) (λ j′ → ρ (there j′))) env) (MG.Oq false ⊕ [ ix 1 ]) _ (out (n , routes-past a))) (+-suc (pos j) i)
        (shown-trk Γ (suc i) (λ j′ → ρ (there j′)) (λ j′ → T (there j′)) (λ j′ → hs (there j′)) (λ j′ → FT (there j′)) j _ (MG.okL false) py jy)) tt)
    where module MG = Two m (Side Γ i ρ) env g s oks
  shown-trk (X ∷ Γ) i ρ T hs FT (here refl) s oks {Y} {a} py jy =
    subst (λ d → enter d s _ (out (i , routes-past a))) (sym (trk-op Γ i ρ))
      (MG.lift true (subst (λ d → enter d J _ (out (i , routes-past a))) (sym side) (MapRun.lift gr (hot PT) J hr)) tt)
    where
      module MG = Two m (Side Γ i ρ) env g s oks

      J : Pos
      J = (s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]

      PT = Proper (T (here refl))

      gr : AIE X → ℕ × Routes
      gr a = i , routes-past a

      side : ev m (Side Γ i ρ true) env ≡ Op.map gr (hot PT)
      side = trans (map-ev m gr (connected (ρ (here refl))) env) (cong (Op.map gr) (trans (conn-ev m (ρ (here refl)) env) (hs (here refl))))

      hr : enter (hot PT) J (Y ⊕ [ sub J ]) (out a)
      hr = full (fin-rejoin J (fin-sub (λ x → _ , proj₁ x) (FT (here refl)))) (shown py tt jy)
