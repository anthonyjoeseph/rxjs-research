{-# OPTIONS --safe --guardedness #-}

-- WHERE `laneˢ`'S ROWS LIE IN TIME: in the lane's subscription's instant,
-- or a row's of the elaborated lane.  `laneˢ` reads the elaborated lane
-- only through its lane part's share; every other row it adds lies under
-- its subscription, its parts' shares, or a row it reads.  The burst
-- part's share has an empty child, so every row of it lies in the
-- subscription's instant.
module simultaneous.LanePlace where

open import Data.Bool using (true; false)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Maybe using (nothing)
open import Data.Nat using (_+_)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

open import Tree using (Obs; scan; connect)
import Tree
open import simultaneous.InstEmit using (laneStart; burstEnd; laneDone)
open import denotation.Position using (Pos; Instant; ix; sub; last; root; _≟ᵖ_; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; end; enter; Proper; at-out; on-out; at-end; _≺_; module Op)
import denotation.EmissionSet as ES
open import denotation.Laws.Cut using (capprox; Step; capprox-is)
open import denotation.Laws.Reads using (Reads; row-is; capprox-reads)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; Part; lanePart; burstPart; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Listing using (listC)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (_⊕ˡ_; inst-ˡ)
open import simultaneous.TableDen using (DenOf; den; den-ex; Admits; admits-ix)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.ElabUndone using (Undone)
open import simultaneous.LaneEndSched using (laneX; pairs-is; module Ending; module Share)
open import simultaneous.ListTR using (tr-in; tr-out)
open import simultaneous.LaneEnd using (module Lane)
open import denotation.Laws.Worlds using (InvAt; PinBy)
open import simultaneous.RowInst using (Within; under; of-in; empty-in; hot-in; proper-in; map-in; scan-in; take-in; merge-in; bounded-in)
open import simultaneous.Budget using (Tab; defers; leaves)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; laneˢ; shareˢ; elab; counted; framed; piece; laneStep; undone; marked)

module Place {Θ : List Set} {B : Set} n {Γ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ′ → X ∈ ⊤ ∷ Θ) (o : Obs Timeline Γ′ B)
             {ρ : All Table Θ} (D : DenOf ρ) (st : Pos) (ad : Admits D st)
             (ux : ∀ h → Undone (capprox (3 + leaves n) (defers n) (elab ρ′ o) (h ∷ den D))) where
  open Ending n ρ′ o {ρ} D st ad ux
  open Lane n ρ′ o {ρ} D st ad ux using (Ix)

  -- The elaborated lane's rows.
  X : ES.EmissionSet (IE B)
  X = enter (capprox K (defers n) (x lanePart false) ρ₁) (laneX st)

  -- The subscription's instant, or an elaborated lane row's.
  Inst : Instant → Set
  Inst i = i ≡ instantOf st ⊎ Σ Pos λ z → Σ (Ev (IE B)) λ e → X z e × instantOf z ≡ i

  -- Under the subscription.
  at-st : ∀ ls → Inst (instantOf (st ⊕ˡ ls))
  at-st ls = inj₁ (inst-ˡ st ls)

  module PL = Peel lanePart L

  -- The trigger hot as listed, at the denotation's own spelling.
  opaque
    ρ₁-eq : PL.ρ₁P ≡ ρ₁
    ρ₁-eq = refl

  -- The lane part's share: in its connect's instant, or the child's.
  lane-σ′ : ∀ {k e} → instantOf k ≡ instantOf L ⊎ ChildAt k e → Inst (instantOf k)
  lane-σ′ (inj₁ ic)                     = inj₁ (trans ic (inst-ˡ st (ix 0 ∷ ix 1 ∷ [])))
  lane-σ′ (inj₂ (c₀ , e₀ , r₀ , _ , ie , _)) = inj₂ (c₀ , e₀ , r₀ , ie)

  lane-σ : Within Inst PL.σ₂P
  lane-σ {k} {e} r = lane-σ′ (share-inst⁻ (subst (λ ρ″ → enter (capprox K (defers n) (Sh lanePart) ρ″) ((L ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) k e) ρ₁-eq r))

  -- The burst part's share, one value past the lane part's.
  BL : Pos
  BL = st ⊕ˡ (ix 1 ∷ ix 1 ∷ [])

  module SB = Share n (x burstPart) refl D BL (admits-ix D 1 (admits-ix D 1 ad))
  module PB = Peel burstPart BL

  opaque
    ρB-eq : PB.ρ₁P ≡ SB.ρ₁
    ρB-eq = refl

  -- The burst part's child is empty: its end lies in the share's instant.
  opaque
    burst-σ′ : ∀ {k e} → instantOf k ≡ instantOf BL ⊎ SB.ChildAt k e → Inst (instantOf k)
    burst-σ′ (inj₁ ic) = inj₁ (trans ic (inst-ˡ st (ix 1 ∷ ix 1 ∷ [])))
    burst-σ′ (inj₂ (_ , _ , r , _ , ie , _)) with row-is (capprox-is K (defers n) (Tree.empty {A = IE B}) SB.ρ₁) r
    ... | (at-end , _) =
      inj₁ (trans (sym ie) (trans (inst-⊕ SB.Xp [ last ]) (trans (inst-⊕ SB.T′ [ ix 1 ])
        (trans (inst-ˡ BL (ix 1 ∷ last ∷ sub SB.bq ∷ [])) (inst-ˡ st (ix 1 ∷ ix 1 ∷ []))))))

  burst-σ : Within Inst PB.σ₂P
  burst-σ {k} {e} r = burst-σ′ (SB.share-inst⁻ (subst (λ ρ″ → enter (capprox K (defers n) (Sh burstPart) ρ″) ((BL ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) k e) ρB-eq r))

  -- Inside a part's share at `P`: its frame's pieces, and its source.
  module At (k : Part) (P : Pos) (iP : Inst (instantOf P)) where

    module _ (hσ : Within Inst (Peel.σ₂P k P)) where
      opaque
        at-piece : ∀ k′ j {s} → Within Inst (enter (Step K (defers n) (piece k′ j) (Peel.ρ₂P k P)) s) → Within Inst (enter (capprox K (defers n) (piece k′ j) (Peel.ρ₂P k P)) s)
        at-piece k′ j h r = h (row-is (capprox-is K (defers n) (piece k′ j) (Peel.ρ₂P k P)) r)

        piece-in : ∀ k′ {q j s} → enter (Op.of (0 ∷ 1 ∷ 2 ∷ [])) (Peel.BP k P) q (ES.out j) → Inst (instantOf s)
                 → Within Inst (enter (capprox K (defers n) (piece k′ j) (Peel.ρ₂P k P)) s)
        piece-in lanePart  {s = s} (at-out , _)                 is = at-piece lanePart 0 (of-in Inst (marked {B} laneStart ∷ []) s is)
        piece-in burstPart {s = s} (at-out , _)                 is = at-piece burstPart 0 (of-in Inst (marked {B} burstEnd ∷ []) s is)
        piece-in lanePart  {s = s} (on-out at-out , _)          is = at-piece lanePart 1 (hot-in Inst {t = Proper (Peel.σ₂P k P)} s (proper-in Inst {t = (Peel.σ₂P k P)} hσ) is)
        piece-in burstPart {s = s} (on-out at-out , _)          is = at-piece burstPart 1 (hot-in Inst {t = Proper (Peel.σ₂P k P)} s (proper-in Inst {t = (Peel.σ₂P k P)} hσ) is)
        piece-in lanePart  {s = s} (on-out (on-out at-out) , _) is = at-piece lanePart 2 (of-in Inst (marked {B} (laneDone 0) ∷ []) s is)
        piece-in burstPart {s = s} (on-out (on-out at-out) , _) is = at-piece burstPart 2 (empty-in Inst {A = IE B} s is)
        piece-in _ (on-out (on-out (on-out ())) , _) _

      iB : Inst (instantOf (Peel.BP k P))
      iB = under Inst (P ⊕ [ ix 0 ]) (ix 0) (under Inst P (ix 0) iP)

      opaque
        frame-in : Within Inst (enter (capprox K (defers n) (counted (framed k)) (Peel.ρ₂P k P)) (Peel.BP k P))
        frame-in r = map-in Inst proj₂ (capprox K (defers n) (scan laneStep z₀ (framed k)) ρ₂P) BP scans (row-is (capprox-is K (defers n) (counted (framed k)) ρ₂P) r)
          where
            open Peel k P using (ρ₂P; BP)

            frames : Within Inst (enter (capprox K (defers n) (framed k) ρ₂P) BP)
            frames r = bounded-in Inst 1 (λ j → capprox K (defers n) (piece k j) ρ₂P) (Op.of (0 ∷ 1 ∷ 2 ∷ [])) BP
              (of-in Inst (0 ∷ 1 ∷ 2 ∷ []) BP iB) (piece-in k) (row-is (pairs-is K (defers n) (piece k) (0 ∷ 1 ∷ 2 ∷ []) ρ₂P) r)

            scans : Within Inst (enter (capprox K (defers n) (scan laneStep z₀ (framed k)) ρ₂P) BP)
            scans r = scan-in Inst laneStep z₀ (capprox K (defers n) (framed k) ρ₂P) BP frames (row-is (capprox-is K (defers n) (scan laneStep z₀ (framed k)) ρ₂P) r)

      opaque
        e-in : Within Inst (enter (capprox K (defers n) (Tree.empty {A = ⊤}) ρ₀) (P ⊕ [ ix 1 ]))
        e-in r = empty-in Inst {A = ⊤} (P ⊕ [ ix 1 ]) (under Inst P (ix 1) iP) (row-is (capprox-is K (defers n) Tree.empty ρ₀) r)

  L-eq : L ≡ (st ⊕ [ ix 0 ]) ⊕ [ ix 1 ]
  L-eq = refl

  BL-eq : BL ≡ (st ⊕ [ ix 1 ]) ⊕ [ ix 1 ]
  BL-eq = refl

  -- Each part's trigger and share, where the parts' merge subscribes it.
  iP-at : ∀ {q k} → enter (Op.of (lanePart ∷ burstPart ∷ [])) st q (ES.out k) → Inst (instantOf (q ⊕ [ ix 1 ]))
  iP-at (at-out , _)        = at-st (ix 0 ∷ ix 1 ∷ [])
  iP-at (on-out at-out , _) = at-st (ix 1 ∷ ix 1 ∷ [])
  iP-at (on-out (on-out ()) , _)

  hσ-at : ∀ {q k} → enter (Op.of (lanePart ∷ burstPart ∷ [])) st q (ES.out k) → Within Inst (Peel.σ₂P k (q ⊕ [ ix 1 ]))
  hσ-at (at-out , _)        = subst (λ p → Within Inst (Peel.σ₂P lanePart p)) L-eq lane-σ
  hσ-at (on-out at-out , _) = subst (λ p → Within Inst (Peel.σ₂P burstPart p)) BL-eq burst-σ
  hσ-at (on-out (on-out ()) , _)

  -- A part's share at `P`: its frame's rows, and its trigger's and
  -- source's one label down.
  opaque
    unfolding Sh′
    sh-in : ∀ k P → Inst (instantOf P) → Within Inst (Peel.σ₂P k P) → Within Inst (enter (capprox K (defers n) (Sh′ k) ρ₀) P)
    sh-in k P iP hσ r = outer (row-is (capprox-is K (defers n) (Sh′ k) ρ₀) r)
      where
        inner : Within Inst (enter (Step K (defers n) (connect (Sh k) (counted (framed k))) (Peel.ρ₁P k P)) (P ⊕ [ ix 0 ]))
        inner (ES.Connecting.body r , _)            = At.frame-in k P iP hσ r
        inner (ES.Connecting.burst {c} r _ , _)     = under Inst c (ix 0) (hσ r)
        inner (ES.Connecting.echo {c} r _ _ _ , _)  = under Inst c (ix 0) (hσ r)
        inner (ES.Connecting.kept {c} r _ _ _ , _)  = under Inst c (ix 0) (hσ r)

        outer : Within Inst (enter (Step K (defers n) (Sh′ k) ρ₀) P)
        outer (ES.Connecting.body r , _)            = inner (row-is (capprox-is K (defers n) (connect (Sh k) (counted (framed k))) (Peel.ρ₁P k P)) r)
        outer (ES.Connecting.burst {c} r _ , _)     = under Inst c (ix 0) (At.e-in k P iP hσ r)
        outer (ES.Connecting.echo {c} r _ _ _ , _)  = under Inst c (ix 0) (At.e-in k P iP hσ r)
        outer (ES.Connecting.kept {c} r _ _ _ , _)  = under Inst c (ix 0) (At.e-in k P iP hσ r)

  lane-eq : laneˢ x ≡ Tree.takeWhile true undone M
  lane-eq = refl

  -- The parts' merge, at the lane's subscription.
  part-in : ∀ {q k} → enter (Op.of (lanePart ∷ burstPart ∷ [])) st q (ES.out k)
          → Within Inst (enter (capprox K (defers n) (Sh′ k) ρ₀) (q ⊕ [ ix 1 ]))
  part-in {q} {k} r = sh-in k (q ⊕ [ ix 1 ]) (iP-at r) (hσ-at r)

  -- The lane's take over its parts' merge, for any parts.
  opaque
    lane-gen : ∀ (g : Part → Obs Timeline Θ (IE B))
             → (∀ {q k} → enter (Op.of (lanePart ∷ burstPart ∷ [])) st q (ES.out k) → Within Inst (enter (capprox K (defers n) (g k) ρ₀) (q ⊕ [ ix 1 ])))
             → Within Inst (enter (capprox K (defers n) (Tree.takeWhile true undone (Tree.flatMap (Tree.mergeᶠ nothing) g (Tree.of (lanePart ∷ burstPart ∷ [])))) ρ₀) st)
    lane-gen g h r = take-in Inst true undone (capprox K (defers n) merged ρ₀) st lanes (row-is (capprox-is K (defers n) (Tree.takeWhile true undone merged) ρ₀) r)
      where
        merged : Obs Timeline Θ (IE B)
        merged = Tree.flatMap (Tree.mergeᶠ nothing) g (Tree.of (lanePart ∷ burstPart ∷ []))

        lanes : Within Inst (enter (capprox K (defers n) merged ρ₀) st)
        lanes r = merge-in Inst (λ a → capprox K (defers n) (g a) ρ₀) (Op.of (lanePart ∷ burstPart ∷ [])) st (of-in Inst (lanePart ∷ burstPart ∷ []) st (inj₁ refl)) h
          (row-is (Reads.pair-is (capprox-reads K (defers n)) (Tree.mergeᶠ nothing) g (lanePart ∷ burstPart ∷ []) ρ₀) r)

  lane-full : Within Inst (enter (capprox K (defers n) (Tree.takeWhile true undone (Tree.flatMap (Tree.mergeᶠ nothing) Sh′ (Tree.of (lanePart ∷ burstPart ∷ [])))) ρ₀) st)
  lane-full = lane-gen Sh′ part-in

  lane-tr : ∀ {l} → Inst (instantOf l)
            → instantOf l ≡ instantOf st ⊎ Σ Pos λ z → Σ (Ev (IE B)) λ e → TR (listC K (defers n) (elab ρ′ o) (trig ∷ ρ) (laneX st)) z e × instantOf z ≡ instantOf l
  lane-tr (inj₁ i)                 = inj₁ i
  lane-tr (inj₂ (z , e , r , iz)) = inj₂ (z , e , tr-out K (defers n) (elab ρ′ o) {ℓ₁} (den-ex D₁) (laneX st) r , iz)

  -- At the caller's own spelling of the trigger and the lane.
  lane-at : ∀ {t o′ l e′} → t ≡ trig → o′ ≡ laneˢ x → TR (Tab n o′ ρ st) l e′
            → instantOf l ≡ instantOf st ⊎ Σ Pos λ z → Σ (Ev (IE B)) λ e → TR (listC K (defers n) (elab ρ′ o) (t ∷ ρ) (laneX st)) z e × instantOf z ≡ instantOf l
  lane-at {o′ = o′} {l} {e′} refl eo y =
    lane-tr {l} (lane-full (subst (λ m → ES.enter (capprox K (defers n) (Tree.takeWhile true undone m) ρ₀) st l e′) M-eq
      (subst (λ o″ → ES.enter (capprox K (defers n) o″ ρ₀) st l e′) (trans eo lane-eq) (tr-in K (defers n) o′ (den-ex D) st y))))

  -- Past the elaborated lane's end, only a pin it carries.
  x-quiet : ∀ {t c z e} → t ≡ trig → TR (listC K (defers n) (elab ρ′ o) (t ∷ ρ) (laneX st)) c end
          → TR (listC K (defers n) (elab ρ′ o) (t ∷ ρ) (laneX st)) z e → c ≺ z → PinBy c e
  x-quiet refl yc yz cz =
    InvAt.quiet Ix (tr-in K (defers n) (elab ρ′ o) {ℓ₁} (den-ex D₁) (laneX st) yc) (tr-in K (defers n) (elab ρ′ o) {ℓ₁} (den-ex D₁) (laneX st) yz) cz
