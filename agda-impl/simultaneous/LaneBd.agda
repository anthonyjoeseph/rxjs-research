{-# OPTIONS --safe --guardedness #-}

-- A LANE'S BOUNDARIES ARE `laneˢ`'S.  The elaborated lane hangs inside
-- `laneˢ`'s lane part, read by the inner connect's source, so `laneˢ`
-- keeps an elaborated boundary while its frame is alive there and no
-- `laneDone` precedes it.  A `laneDone` is the lane's end's: one follows
-- the elaborated lane's end only (`done-end`), and the frame ends only
-- past one (`body-done`); every boundary holds before every end
-- (`elab-ends`), so `laneˢ` keeps them all (`lane-bd←`).  And it hangs
-- nowhere else: the burst part holds nothing, the blocker hangs on the
-- empty trigger, and the frame shows the share's own (`lane-bd→`).
module simultaneous.LaneBd where

open import Data.Bool using (Bool; true; false; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (nothing; just)
open import Data.Nat using (ℕ; suc; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Tree using (Obs; mergeᶠ; empty; of; flatMap)
open import denotation.Position using (Pos; root; _≟ᵖ_; inside; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; enter; out; end; at-out; on-out; _≺_; _≼_; module TakeWhile)
open import denotation.Laws.Modulus using (≺-trans; ≺-absurd; ≼-≺-≺)
open import denotation.Laws.Worlds using (_⊑_; W⁼; Hots; here; inW; step; plain-ix; world-after; inside-⊑)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; Part; lanePart; burstPart; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableTake using (failed?)
open import simultaneous.Horizon using (Tag; free; held; hold; module ConnBd)
open import simultaneous.HorizonJoin using (module JoinBd)
open JoinBd using (outerB; laneB; laneH)
open import simultaneous.HorizonTree using (BdEnv; _∷ᵇ_; bd; Cut; bodyρ; bodyU)
open import simultaneous.Placed using (module Placing)
open import simultaneous.TreeBounded using (tree-placed; tree-ends; env-lead)
open import simultaneous.TableCorr using (OkAt)
open import simultaneous.TablePos using (⊕ˡ-⊕; Ren; Tab; Tab*; _⊕ˡ_)
open import simultaneous.TableDen using (HotsLive; Admits; DenOf; den; den-ex; den-cons; admits-ix; dbd)
open import simultaneous.TableEnv using (maps; EnvR; lw; lw*; unended; SameBd; sameBd)
open import simultaneous.TableRows using (part-≺)
open import simultaneous.LaneEndSched using (laneL; laneX; of-ent; tr-in; tr-out)
open import simultaneous.LaneEnd using (toRow; fromRow; module Lane)
open import simultaneous.ElabUndone using (Undone; elab-undone)
open import denotation.Laws.Cut using (capprox; capprox-is)
open import denotation.Laws.Reads using (row-is)
open import simultaneous.ShareCut using (module ShareCut)
open import simultaneous.TableFlat using (module Flat)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; laneˢ; laneSrc; shareˢ; counted; framed; piece; blockˢ; undone)

module LaneBd {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (Src; Lanes; LanesCoh; module Parts; ρ*c; uρ*c; Dc; ρι⁴)

  module Over {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (lv : ∀ N ⦃ _ : OkAt Sp N ⦄ → HotsLive (maps env) N) where
    open Parts Os Ls Lc lv using (trig; utrig; laneDen; laneDen-pin; trigD; trigD-≡; trigD-nobd; listHotOf; laneAdm)

    -- The lane of a value `a`, subscribed by `laneˢ` at `st`.
    module At (a : A) (st : Pos) (adm* : Admits Dc st) where

      x : Part → Bool → Obs Timeline (⊤ ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ) (IE B)
      x = λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′

      -- The take's source: both parts' shares, merged.
      M : Obs Timeline (IE B ∷ IE A ∷ ⊤ ∷ Δ) (IE B)
      M = flatMap (mergeᶠ nothing) (λ k → shareˢ (x k) (counted (framed k))) (of (lanePart ∷ burstPart ∷ []))

      Fl : ℕ → Pos → Set
      Fl N = TakeWhile.Failed true undone (Cut n M ρ*c st N)

      -- The elaborated lane, in the trigger's scope.
      ElabTab : ℕ → EmissionSet (IE B)
      ElabTab N = TR (Tab* n ρι⁴ (f a) (λ N″ → trig st N″ ∷ ρ*c N″) (laneX st) N)

      ElabBd : ℕ → Pos → Tag → Set
      ElabBd = bd n (elab ρι⁴ (f a)) (λ N″ → trig st N″ ∷ ρ*c N″) (utrig st) (dbd (laneDen st adm*)) (laneX st)

      -- The lane part's frame, the inner connect's body.
      c₀ : Pos
      c₀ = laneL st

      Sh : Obs Timeline (⊤ ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ) (IE B)
      Sh = flatMap (mergeᶠ (just 1)) (x lanePart) (of (true ∷ false ∷ []))

      ρ₁ : ℕ → All Tb.Listed (⊤ ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ)
      ρ₁ = bodyρ n (empty {A = ⊤}) {ρ*c} uρ*c c₀

      u₁ : ∀ N → UncutEnv (ρ₁ N)
      u₁ = bodyU n (empty {A = ⊤}) {ρ*c} uρ*c c₀

      Body : ℕ → EmissionSet (IE B)
      Body = Cut n (counted (framed lanePart)) (bodyρ n Sh {ρ₁} u₁ (c₀ ⊕ [ ix 0 ])) ((c₀ ⊕ [ ix 0 ]) ⊕ [ ix 0 ])

      Al : ℕ → Pos → Set
      Al N w = ∀ {c′} → Body N c′ end → w ≺ c′

      -- The elaborated lane sends no `laneDone`.
      ux : ∀ N h → Undone (capprox (3 + N) n (elab ρι⁴ (f a)) (h ∷ den Dc N))
      ux N h = elab-undone (3 + N) n ρι⁴ (f a) (h ∷ den Dc N) (λ i → unended env N i)

      module LN (N : ℕ) = Lane n ρι⁴ (f a) uρ*c Dc st adm* N (ux N)

      -- A `laneDone` follows the elaborated lane's end.
      done-end : ∀ {N w v} → Cut n M ρ*c st N w (out v) → T (not (undone v)) → Σ Pos λ e → ElabTab N e end × e ≺ w
      done-end {N} {w} {v} xw nu =
        proj₁ r , tr-out (3 + N) n (elab ρι⁴ (f a)) (den-ex (den-cons (trigD st adm*)) N) (utrig st N) (laneX st)
                    (subst (λ D → enter (capprox (3 + N) n (elab ρι⁴ (f a)) (den (den-cons D) N)) (laneX st) (proj₁ r) end)
                           (sym (trigD-≡ st adm*)) (proj₁ (proj₂ r)))
                  , proj₂ (proj₂ r)
        where
          r = LN.done-back N (toRow (3 + N) n M (den Dc N) st w (out v) (tr-in (3 + N) n M (den-ex Dc N) (uρ*c N) st xw)) nu

      -- The frame ends past a `laneDone`.
      body-done : ∀ {N c′} → Body N c′ end → Fl N c′
      body-done {N} {c′} x = dec (failed? true undone (Tab n M ρ*c st N) c′)
        where
          dec : Dec (Fl N c′) → Fl N c′
          dec (yes fl) = fl
          dec (no nf)  = ⊥-elim (LN.body-done N x λ { (V , a′ , r , nu , Vc) →
                           nf (V , a′ , tr-out (3 + N) n M (den-ex Dc N) (uρ*c N) st (fromRow (3 + N) n M (den Dc N) st V (out a′) r) , nu , Vc) })

      -- The elaborated lane's boundaries, its trigger's named outright.
      Fe : BdEnv (⊤ ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ) → ℕ → Pos → Tag → Set
      Fe β = bd n (elab ρι⁴ (f a)) (λ N″ → trig st N″ ∷ ρ*c N″) (utrig st) β (laneX st)

      D′ : DenOf (λ N″ → trig st N″ ∷ ρ*c N″)
      D′ = den-cons (trigD st adm*)

      pinE : SameBd (Fe (dbd D′)) ElabBd
      pinE = laneDen-pin st adm* {Bx = Fe (dbd D′)} Fe (sameBd (λ z → z) (λ z → z))

      unpin : ∀ {N b g} → ElabBd N b g → Fe (dbd D′) N b g
      unpin y = SameBd.from pinE y

      -- The same, read against the trigger's listing.
      unpinL : ∀ {N b g} → ElabBd N b g → Fe (dbd (den-cons (listHotOf st adm*))) N b g
      unpinL {N} {b} {g} y = subst (λ D → Fe (dbd (den-cons D)) N b g) (trigD-≡ st adm*) (unpin y)

      aL : Admits Dc c₀
      aL = admits-ix Dc 1 (admits-ix Dc 0 adm*)

      -- The share's source, under the frame's connect.
      S′ : Pos
      S′ = (c₀ ⊕ [ ix 0 ]) ⊕ [ ix 1 ]

      -- Everything under the share's source precedes the elaborated lane.
      in-S : ∀ {b} → S′ ⊑ b → b ≺ laneX st
      in-S (ys , refl) =
        subst (_≺ laneX st) (⊕ˡ-⊕ S′ ys)
          (part-≺ c₀ {ix 0} {ix 1} (ix 1 ∷ ys) (last ∷ sub (st ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []) refl)

      vS : ∀ {N} → W⁼ (Hots (den Dc N)) st S′
      vS = inW (step (inW (step (inW (step (inW (step here plain-ix)) plain-ix)) plain-ix)) plain-ix)

      -- No elaborated boundary lies under the share's source: its own
      -- follow the lane, its scope's are led by no reader of `laneˢ`.
      out-S : ∀ {N b g} → ElabBd N b g → S′ ⊑ b → ⊥
      out-S {N} y le =
        [ (λ own → ≺-absurd {laneX st} {_} (world-after (Placing.Own.world own) (Placing.Own.real own)) (in-S le))
        , [ trigD-nobd st adm* , (λ env → env-lead Dc adm* env vS le) ]′ ]′
        (tree-placed false n (elab ρι⁴ (f a)) (λ N″ → trig st N″ ∷ ρ*c N″) (utrig st) D′ (laneX st) (laneAdm st adm*) (unpin y))

      -- The elaborated lane's boundaries hold before its ends.
      elab-ends : ∀ {N b g e} → ElabBd N b g → ElabTab N e end → hold g b ≼ e
      elab-ends y = tree-ends false n (elab ρι⁴ (f a)) (λ N″ → trig st N″ ∷ ρ*c N″) (utrig st) D′ (laneX st) (laneAdm st adm*) (unpin y)

      nT : ∀ {v} → (T v → ⊥) → T (not v)
      nT {true}  h = h tt
      nT {false} _ = tt

      -- The frame's connects: kept past the share's burst while the
      -- frame lives.
      conn : ∀ {N b g} → bd n Sh ρ₁ u₁ (bd n (empty {A = ⊤}) ρ*c uρ*c (dbd Dc) (c₀ ⊕ [ ix 1 ]) ∷ᵇ dbd Dc) S′ N b g
           → T (not (inside S′ b)) → Al N (hold g b)
           → bd n (shareˢ (x lanePart) (counted (framed lanePart))) ρ*c uρ*c (dbd Dc) c₀ N b g
      conn {g = free}   y nin al = ConnBd.bodyB (ConnBd.echoB y nin al)
      conn {g = held q} y nin al = ConnBd.bodyB (ConnBd.keptB y nin al)

      -- The lane part, the merge's first value.
      opaque
        oq : ∀ N → Cut n (of (lanePart ∷ burstPart ∷ [])) ρ*c st N (st ⊕ [ ix 0 ]) (out lanePart)
        oq N = tr-out (3 + N) n (of (lanePart ∷ burstPart ∷ [])) (den-ex Dc N) (uρ*c N) st
                 (row-is (sym (capprox-is (3 + N) n (of (lanePart ∷ burstPart ∷ [])) (den Dc N))) (of-ent (lanePart ∷ burstPart ∷ []) st at-out))

      merge : ∀ {N b g} → bd n (shareˢ (x lanePart) (counted (framed lanePart))) ρ*c uρ*c (dbd Dc) c₀ N b g
            → bd n M ρ*c uρ*c (dbd Dc) st N b g
      merge {N} {g = free}   y = JoinBd.laneB (oq N) tt y (λ ())
      merge {N} {g = held r} y = JoinBd.laneH (oq N) tt y (λ ())

      -- No `laneDone` precedes an elaborated boundary's hold: it would
      -- put an elaborated end before the hold.
      kept-nF : ∀ {N b g} → ElabBd N b g → ¬ Fl N (hold g b)
      kept-nF {N} {b} {g} y (w , v , xw , nk , wh) =
        let (e , xe , ew) = done-end xw nk in elab-ends y xe (≺-trans {e} {w} {hold g b} ew wh)

      -- The frame lives past every hold: it ends only past a `laneDone`.
      kept-al : ∀ {N b g} → ElabBd N b g → Al N (hold g b)
      kept-al {N} {b} {g} y {c′} bc with body-done bc
      ... | (w , v , xw , nk , wc) =
        let (e , xe , ew) = done-end xw nk in ≼-≺-≺ {hold g b} {e} {c′} (elab-ends y xe) (≺-trans {e} {w} {c′} ew wc)

      -- AN ELABORATED BOUNDARY IS KEPT.
      lane-bd← : ∀ {N b g} → ElabBd N b g → bd n (laneˢ x) ρ*c uρ*c (dbd Dc) st N b g
      lane-bd← {N} {b} {free}   y = merge (conn (ShareCut.share-bd← n (x lanePart) refl uρ*c Dc c₀ aL N (unpinL y)) (nT (λ ins → out-S y (inside-⊑ S′ b ins))) (kept-al y)) , kept-nF y
      lane-bd← {N} {b} {held q} y = merge (conn (ShareCut.share-bd← n (x lanePart) refl uρ*c Dc c₀ aL N (unpinL y)) (nT (λ ins → out-S y (inside-⊑ S′ b ins))) (kept-al y)) , kept-nF y

      -- The blocker hangs where its trigger does.
      blk-bd : ∀ ρ′ u′ (β′ : BdEnv (⊤ ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ)) q {N b g} → (∀ {N′ b′ g′} → β′ (here refl) N′ b′ g′ → ⊥)
             → bd n (blockˢ {Γ = IE B ∷ IE A ∷ ⊤ ∷ Δ} {X = IE B}) ρ′ u′ β′ q N b g → ⊥
      blk-bd _ _ _ _ nh (outerB y)       = nh y
      blk-bd _ _ _ _ nh (laneB _ _ () _)
      blk-bd _ _ _ _ nh (laneH _ _ () _)

      -- The env under a share's trigger at `c`.
      βc : Pos → BdEnv (⊤ ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ)
      βc c = bd n (empty {A = ⊤}) ρ*c uρ*c (dbd Dc) (c ⊕ [ ix 1 ]) ∷ᵇ dbd Dc

      -- The burst part's concat hangs nowhere.
      burst-sh : ∀ ρ′ u′ (β′ : BdEnv (⊤ ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ)) q {N b g} → (∀ {N′ b′ g′} → β′ (here refl) N′ b′ g′ → ⊥)
               → bd n (flatMap (mergeᶠ (just 1)) (x burstPart) (of (true ∷ false ∷ []))) ρ′ u′ β′ q N b g → ⊥
      burst-sh _  _  _  _ nh (outerB ())
      burst-sh ρ′ u′ β′ _ nh (laneB {a = true} _ _ (_ , s , _ , y) _)  = blk-bd ρ′ u′ β′ s nh y
      burst-sh ρ′ u′ β′ _ nh (laneH {a = true} _ _ (_ , s , _ , y) _)  = blk-bd ρ′ u′ β′ s nh y
      burst-sh _  _  _  _ nh (laneB {a = false} _ _ (_ , _ , _ , ()) _)
      burst-sh _  _  _  _ nh (laneH {a = false} _ _ (_ , _ , _ , ()) _)

      -- A frame hangs where the share it shows does.
      piece-bd : ∀ k i {ρ′ u′} {β′ : BdEnv _} {s N b g} → bd n (piece {Θ = ⊤ ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ} {B = B} k i) ρ′ u′ β′ s N b g → β′ (here refl) N b g
      piece-bd lanePart  0                   ()
      piece-bd burstPart 0                   ()
      piece-bd lanePart  1                   y = y
      piece-bd burstPart 1                   y = y
      piece-bd lanePart  2                   ()
      piece-bd burstPart 2                   ()
      piece-bd lanePart  (suc (suc (suc _))) ()
      piece-bd burstPart (suc (suc (suc _))) ()

      frame-bd : ∀ k {ρ′ u′} {β′ : BdEnv _} {s N b g} → bd n (counted (framed {Θ = ⊤ ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ} {B = B} k)) ρ′ u′ β′ s N b g → β′ (here refl) N b g
      frame-bd k (outerB ())
      frame-bd k (laneB {a = i} _ _ (_ , _ , _ , y) _) = piece-bd k i y
      frame-bd k (laneH {a = i} _ _ (_ , _ , _ , y) _) = piece-bd k i y

      -- The lane part's concat hangs where the elaborated lane does.
      sh-bd : ∀ {N b g} → bd n Sh ρ₁ u₁ (bd n (empty {A = ⊤}) ρ*c uρ*c (dbd Dc) (c₀ ⊕ [ ix 1 ]) ∷ᵇ dbd Dc) S′ N b g → ElabBd N b g
      sh-bd {N} {b} {g} y = SameBd.to pinE (subst (λ D → Fe (dbd (den-cons D)) N b g) (sym (trigD-≡ st adm*))
                               (ShareCut.share-bd→ n (x lanePart) refl uρ*c Dc c₀ aL N (λ {q} {b′} {g′} → blk-bd ρ₁ u₁ (βc c₀) q {N} {b′} {g′} (λ ())) y))

      share-bd : ∀ {N b g} → bd n (shareˢ (x lanePart) (counted (framed lanePart))) ρ*c uρ*c (dbd Dc) c₀ N b g → ElabBd N b g
      share-bd (ConnBd.bodyB (ConnBd.bodyB y))      = sh-bd (frame-bd lanePart y)
      share-bd (ConnBd.bodyB (ConnBd.burstB y ins)) = ⊥-elim (out-S (sh-bd y) (inside-⊑ S′ _ ins))
      share-bd (ConnBd.bodyB (ConnBd.echoB y _ _))  = sh-bd y
      share-bd (ConnBd.bodyB (ConnBd.keptB y _ _))  = sh-bd y
      share-bd (ConnBd.burstB () _)
      share-bd (ConnBd.echoB () _ _)
      share-bd (ConnBd.keptB () _ _)

      burst-bd : ∀ {c N b g} → bd n (shareˢ (x burstPart) (counted (framed burstPart))) ρ*c uρ*c (dbd Dc) c N b g → ⊥
      burst-bd {c} (ConnBd.bodyB (ConnBd.bodyB y))     = burst-sh (bodyρ n (empty {A = ⊤}) {ρ*c} uρ*c c) (bodyU n (empty {A = ⊤}) {ρ*c} uρ*c c) (βc c) ((c ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) (λ ()) (frame-bd burstPart y)
      burst-bd {c} (ConnBd.bodyB (ConnBd.burstB y _))  = burst-sh (bodyρ n (empty {A = ⊤}) {ρ*c} uρ*c c) (bodyU n (empty {A = ⊤}) {ρ*c} uρ*c c) (βc c) ((c ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) (λ ()) y
      burst-bd {c} (ConnBd.bodyB (ConnBd.echoB y _ _)) = burst-sh (bodyρ n (empty {A = ⊤}) {ρ*c} uρ*c c) (bodyU n (empty {A = ⊤}) {ρ*c} uρ*c c) (βc c) ((c ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) (λ ()) y
      burst-bd {c} (ConnBd.bodyB (ConnBd.keptB y _ _)) = burst-sh (bodyρ n (empty {A = ⊤}) {ρ*c} uρ*c c) (bodyU n (empty {A = ⊤}) {ρ*c} uρ*c c) (βc c) ((c ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) (λ ()) y
      burst-bd (ConnBd.burstB () _)
      burst-bd (ConnBd.echoB () _ _)
      burst-bd (ConnBd.keptB () _ _)

      -- `laneˢ`'s parts: the lane part first.
      opaque
        part-val : ∀ {N q k} → Cut n (of (lanePart ∷ burstPart ∷ [])) ρ*c st N q (out k) → (q ≡ st ⊕ [ ix 0 ] × k ≡ lanePart) ⊎ k ≡ burstPart
        part-val {N} xq with row-is (capprox-is (3 + N) n (of (lanePart ∷ burstPart ∷ [])) (den Dc N)) (tr-in (3 + N) n (of (lanePart ∷ burstPart ∷ [])) (den-ex Dc N) (uρ*c N) st xq)
        ... | at-out , _            = inj₁ (refl , refl)
        ... | on-out at-out , _     = inj₂ refl
        ... | on-out (on-out ()) , _

      c₀-eq : (st ⊕ [ ix 0 ]) ⊕ [ ix 1 ] ≡ c₀
      c₀-eq = refl

      part-at : ∀ {N q k b g} → (q ≡ st ⊕ [ ix 0 ] × k ≡ lanePart) ⊎ k ≡ burstPart
              → bd n (shareˢ (x k) (counted (framed k))) ρ*c uρ*c (dbd Dc) (q ⊕ [ ix 1 ]) N b g → ElabBd N b g
      part-at {N} {b = b} {g} (inj₁ (refl , refl)) y =
        share-bd (subst (λ c → bd n (shareˢ (x lanePart) (counted (framed lanePart))) ρ*c uρ*c (dbd Dc) c N b g) c₀-eq y)
      part-at (inj₂ refl) y = ⊥-elim (burst-bd y)

      part-bd : ∀ {N q k b g} → Cut n (of (lanePart ∷ burstPart ∷ [])) ρ*c st N q (out k)
              → bd n (shareˢ (x k) (counted (framed k))) ρ*c uρ*c (dbd Dc) (q ⊕ [ ix 1 ]) N b g → ElabBd N b g
      part-bd {N} {q} {k} xq y = part-at (part-val {N} {q} {k} xq) y

      -- A BOUNDARY OF `laneˢ` IS AN ELABORATED ONE.
      lane-bd→ : ∀ {N b g} → bd n (laneˢ x) ρ*c uρ*c (dbd Dc) st N b g → ElabBd N b g
      lane-bd→ (outerB () , _)
      lane-bd→ (laneB xq _ y _ , _) = part-bd xq y
      lane-bd→ (laneH xq _ y _ , _) = part-bd xq y
