{-# OPTIONS --guardedness #-}

-- WHERE A LANE'S VISIBLE ROW COMES FROM (`lane-from`): its own world, or
-- its program's row at or above it.  The lane is a take of its two parts'
-- merge: the take passes the merge's rows before its `laneDone`, shows
-- that one step under it, and ends one step past it.  The merge shows its
-- frames' marks, in the lane's own world, and its lane part's reading of
-- the share one `sub` under the share's row, which is the program's.  The
-- `laneDone` lies under the reading of the share's end, which is the
-- program's, or the lane's own.
module simultaneous.LaneFrom where

open import Data.Bool using (T; not; true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (refl; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; DenEnv; Ev; hot; enter; out; end; module TakeWhile)
open import denotation.Read using (Visible)
open import denotation.Laws.Worlds using (Ok; Lawful; Hots; GoodEnv; W; W⁼; step; join; here; inW; plain-ix; plain-last; _⊑_; ⊑-trans; ⊑-snoc⁺)
open import denotation.Laws.Modulus using (≺-trans)
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.InstEmit using (instEmit; value; mark; laneDone)
open import simultaneous.Routed using (Early; HeldD; Placed; PlacedD; Adm)
open import simultaneous.HeldComb using (ev)
open import simultaneous.LaneLocal using (EndsEarly)
open import simultaneous.LaneOnce using (module LaneOnce)
open import simultaneous.LaneIdle using (module LaneIdle; ev-take)
open import simultaneous.LaneVis using (lane-vis; lane-ld)
open import simultaneous.LaneInnerEnd using (inner-ends)
open import simultaneous.ElabUndone using (Undone)
open import simultaneous.DenRows using (hot-out)
open import simultaneous.RealView using (module View; lane-at)
open import simultaneous.Sends using (Derives; d-same; d-end; NoWrap; shape)
open import denotation.Position using (root; _≟ᵖ_)
open import denotation.Events using (fresh)
open import simultaneous.SObs using (lone)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; undone)

-- What the take ends on is a `laneDone`, which wraps nothing.
done-nw : ∀ {B} {v : IE B} → T (not (undone v)) → NoWrap (shape (out v))
done-nw {v = instEmit (mark (laneDone _)) _} _ ()

module LaneFrom (m : Maybe ℕ) {Γ Θ A B} {Fr : Pos → Set} (op : FlatOp) (f : A → Obs Timeline Γ B)
                (ρ₄ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ ⊤ ∷ IE B ∷ IE A ∷ Θ)
                (t₂ : EmissionSet (IE B)) (t₁ : EmissionSet (IE A)) (env₀ : DenEnv Θ)
                (g₂ : GoodEnv (hot t₂ ∷ hot t₁ ∷ env₀)) (L₁ : Lawful t₁)
                (tv : ∀ {r b n} → t₁ r (out (instEmit (value b) n)) → Early r) (te : EndsEarly t₁) (tp : Placed Fr t₁)
                (ad : Adm (Hots (hot t₂ ∷ hot t₁ ∷ env₀)) Fr) (cs : List Pos)
                (held : ∀ a {t} → Lawful t → HeldD (Hots (hot t ∷ hot t₂ ∷ hot t₁ ∷ env₀)) Fr (ev m (elab ρ₄ (f a)) (hot t ∷ hot t₂ ∷ hot t₁ ∷ env₀)) cs)
                (placed : ∀ a {t} → Lawful t → PlacedD (Hots (hot t ∷ hot t₂ ∷ hot t₁ ∷ env₀)) Fr (ev m (elab ρ₄ (f a)) (hot t ∷ hot t₂ ∷ hot t₁ ∷ env₀)))
                (pu : ∀ a {t} → Undone (ev m (elab ρ₄ (f a)) (hot t ∷ hot t₂ ∷ hot t₁ ∷ env₀))) where

  open LaneOnce m {Fr = Fr} op f ρ₄ t₂ t₁ env₀ g₂ L₁ tv te tp ad cs held placed using (dR; fL; Id; Il; module Share)
  open LaneIdle m {Fr = Fr} op f ρ₄ t₂ t₁ env₀ g₂ L₁ tv te tp ad cs held placed pu using (module Rows; merged; lane-sub; sub-is)

  -- A ROW OF A LANE'S PROGRAM, subscribed in the lane's own world, that a
  -- lane's row derives from, at or above it.
  record ProgRow (a : A) (s′ y : Pos) (e′ : Ev (IE B)) : Set₁ where
    field
      t    : EmissionSet ⊤
      lt   : Lawful t
      s₁ k : Pos
      e₀   : Ev (IE B)
      okS  : Ok (Hots (hot t ∷ hot t₂ ∷ hot t₁ ∷ env₀)) s₁
      fS   : Fr s₁
      eS   : Early s₁
      ws   : W⁼ (λ _ → ⊥) s′ s₁
      pk   : enter (ev m (elab ρ₄ (f a)) (hot t ∷ hot t₂ ∷ hot t₁ ∷ env₀)) s₁ k e₀
      ky   : k ⊑ y
      der  : Derives (shape e₀) (shape e′)

  -- A lane's row's source: its own world, or its program's row.
  Src : A → Pos → Pos → Ev (IE B) → Set₁
  Src a s y e = (W (λ _ → ⊥) s y × NoWrap (shape e)) ⊎ ProgRow a s y e

  module From (a : A) (s : Pos) (ok : Ok (Hots (hot t₂ ∷ hot t₁ ∷ env₀)) s) (fs : Fr s) (es : Early s) where
    open Rows a s ok fs es using (Mg; Sh; Prog; z; z≺Q; sh-aft; module C0; module SP; prog-runs; runs-at; sh-vis; sh-prog-at)
    open Share a s ok fs es using (P; Q; tS; Lt)

    -- THE MERGE ENDS PAST ITS `laneDone` (`inner-ends`).
    mg-end : ∀ {y} → Mg y end → ¬ ¬ TakeWhile.Failed true undone Mg y
    mg-end = inner-ends ρ₄ (f a) (hot t₂ ∷ hot t₁ ∷ env₀) m s

    -- THE LANE'S OWN WORLD: its parts' subscription `P`, the share's `Q`,
    -- and the frame's reading of the share at `z`, all steps below it.
    wP : W⁼ (λ _ → ⊥) s P
    wP = inW (step (inW (step here plain-ix)) plain-ix)

    wQ : W⁼ (λ _ → ⊥) s Q
    wQ = inW (step (inW (step wP plain-ix)) plain-ix)

    z-own : W⁼ (λ _ → ⊥) s z
    z-own = inW (step (inW (step (inW (step (inW (step wP plain-ix)) plain-ix)) plain-ix)) plain-ix)

    -- THE PROGRAM SUBSCRIBES IN THE LANE'S OWN WORLD: one step past the
    -- blocker's end, its reading of the lane's own empty's end.
    prog-own : W⁼ (λ _ → ⊥) s C0.s₁
    prog-own = inW (step (inW (join (inj₂ wE) wsb SP.sb≺e₀)) plain-ix)
      where
        wE : W (λ _ → ⊥) s ((P ⊕ [ ix 1 ]) ⊕ [ last ])
        wE = step (inW (step wP plain-ix)) plain-last

        wsb : W⁼ (λ _ → ⊥) s SP.sb
        wsb = inW (step (inW (step wQ plain-ix)) plain-ix)

    -- THE SHARE ENDS WHERE ITS PROGRAM DOES, or at its outer's end, in the
    -- lane's own world (`sh-prog-at`).
    share-end : ∀ {E} → Sh E end → Prog C0.s₁ E end ⊎ W (λ _ → ⊥) s E
    share-end se with sh-prog-at se
    ... | _ , pc , _ , inj₁ refl = inj₁ pc
    ... | _ , _  , _ , inj₂ refl = inj₂ (step wQ plain-last)

    -- A row of the program at or above a row of the lane.
    prog : ∀ {y e′ k e₀} → Prog C0.s₁ k e₀ → k ⊑ y → Derives (shape e₀) (shape e′) → ProgRow a s y e′
    prog pk ky der = record
      { t = tS ; lt = Lt ; s₁ = C0.s₁ ; k = _ ; e₀ = _
      ; okS = proj₁ (proj₂ (runs-at (proj₂ prog-runs))) ; fS = proj₂ (proj₂ (runs-at (proj₂ prog-runs))) ; eS = proj₁ (runs-at (proj₂ prog-runs))
      ; ws = prog-own ; pk = pk ; ky = ky ; der = der }

    -- A VALUE OF THE MERGE BEFORE ITS `laneDone`: a frame's mark, or the
    -- reading of a share's value, the program's.
    mg-val : ∀ {y v} → Mg y (out v) → T (undone v) → Src a s y (out v)
    mg-val r u with lane-vis ρ₄ (f a) (hot t₂ ∷ hot t₁ ∷ env₀) m (λ {t} → pu a {t}) s r
    ... | inj₂ (_ , _ , ow) = inj₁ (ow u)
    ... | inj₁ h with hot-out h
    ...   | k , shk , _ , refl = inj₂ (prog (sh-vis (proj₂ prog-runs) (proj₁ shk)) ([ sub z ] , refl) d-same)

    -- THE `laneDone` LIES UNDER THE READING OF THE SHARE'S END: at or
    -- under the program's end, or in the lane's own world.
    done-at : ∀ {q v} → Mg q (out v) → T (not (undone v))
            → (Σ Pos λ E → Prog C0.s₁ E end × E ⊑ q) ⊎ W (λ _ → ⊥) s q
    done-at r nu with lane-ld ρ₄ (f a) (hot t₂ ∷ hot t₁ ∷ env₀) m (λ {t} → pu a {t}) s r nu
    ... | E , se , refl with share-end se
    ...   | inj₁ pe = inj₁ (E , pe , ⊑-trans {E} (⊑-trans {E} (⊑-snoc⁺ E) (⊑-snoc⁺ (E ⊕ [ sub z ]))) (⊑-snoc⁺ ((E ⊕ [ sub z ]) ⊕ [ ix 1 ])))
    ...   | inj₂ wE = inj₂ (step (inW (step (inW (join (inj₂ wE) z-own (≺-trans {z} {_} {E} z≺Q (sh-aft se)))) plain-ix)) plain-ix)

    -- A VISIBLE ROW OF THE TAKE: a value of the merge before its
    -- `laneDone`; that `laneDone`, one step under it; or the end, one step
    -- past it.
    src : ∀ {y e} → enter (fL a) s y e → Visible e → Src a s y e
    src {y} {e} r v = go (proj₁ (subst (λ d → enter d s y e) (ev-take m undone (merged a) (hot t₂ ∷ hot t₁ ∷ env₀)) r)) v
      where
        open TakeWhile true undone Mg using (TakeT; pass; fail; stop; tend; left) renaming (step to t-step)

        go : ∀ {y e} → TakeT y e → Visible e → Src a s y e
        go (pass x u _) _ = mg-val x u
        go (fail {q} x nu _ _) _ with done-at x nu
        ... | inj₁ (E , pe , Eq) = inj₂ (prog pe (⊑-trans {E} Eq (⊑-snoc⁺ q)) (d-end (done-nw nu)))
        ... | inj₂ wq            = inj₁ (step (inW wq) plain-ix , done-nw nu)
        go (stop {q} x nu _) _ with done-at x nu
        ... | inj₁ (E , pe , Eq) = inj₂ (prog pe (⊑-trans {E} Eq (⊑-snoc⁺ q)) d-same)
        ... | inj₂ wq            = inj₁ (step (inW wq) plain-last , tt)
        go (tend x nf) _ = ⊥-elim (mg-end x nf)
        go (t-step _ _) ()
        go (left _ _ _) ()

  -- A LANE'S VISIBLE ROW: its own world's, past its subscription, or its
  -- program's row at or above it.
  lane-from : ∀ p (ok : Ok (Hots (hot t₂ ∷ hot t₁ ∷ env₀)) p) (fp : Fr p) (ep : Early p) {q a y e}
              (xo : enter dR p q (out a)) (l : View.Lane fL (enter dR p) op q a y e) → Visible e
            → Src a (proj₁ (lane-at op dR fL Id Il p ok xo l)) y e
  lane-from p ok fp ep {a = a} {y} {e} xo l v =
    subst (λ s′ → Src a s′ y e) (sub-is op p ok fp ep xo l)
      (From.src a (proj₁ S) (proj₁ (proj₂ S)) (proj₁ (proj₂ (proj₂ S))) (proj₁ (proj₂ (proj₂ (proj₂ S)))) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ S)))) l) v)
    where S = lane-sub op p ok fp ep xo l
