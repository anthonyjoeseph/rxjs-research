{-# OPTIONS --guardedness #-}

-- A LANE'S BOUNDARIES, AS `laneˢ` KEEPS THEM.  The elaborated lane hangs
-- inside `laneˢ`'s lane part, read by the inner connect's source, so
-- `laneˢ` keeps an elaborated boundary while its frame is alive there and
-- no `laneDone` precedes it (`lane-bd←`).
--
-- A `laneDone` is the lane's end's: one follows the elaborated lane's end
-- only (`done-end`), and the frame ends only past one (`body-done`).  So
-- a failure before a point where `laneˢ` is clear is, in any deeper cut,
-- past an elaborated end (`fail-end`).
module simultaneous.LaneBd where

open import Data.Bool using (Bool; true; false; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Maybe using (nothing; just)
open import Data.Nat using (ℕ; _+_; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using ([_,_]′)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (refl; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Tree using (Obs; mergeᶠ; empty; of; flatMap)
open import denotation.Position using (Pos; root; _≟ᵖ_; inside; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; out; end; at-out; _≺_; _≼_; module TakeWhile)
open import denotation.Laws.Modulus using (≺-trans; ≺-absurd; ≼-refl; ≼-≺-≺; ≺-≼-≺; upto)
open import denotation.Laws.Worlds using (_⊑_; W⁼; Hots; here; inW; step; plain-ix; world-after; inside-⊑)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; Part; lanePart; burstPart; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (keys; in-keys)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableTake using (failed?)
open import simultaneous.TakeKit using (Run; module Take)
open import simultaneous.Horizon using (Tag; free; held; hold; module Cuts; module TakeClear; module ConnBd)
open import simultaneous.HorizonJoin using (module JoinBd)
open import simultaneous.HorizonTree using (BdEnv; _∷ᵇ_; bd; Cut; bodyρ; bodyU)
open import simultaneous.Placed using (module Placing)
open import simultaneous.TreeBounded using (tree-bounded; tree-placed; tree-ends; env-lead)
open import simultaneous.TableEnv using (Ren; Tab; Tab*; EnvR; lw; lw*; Admits; DenOf; den; den-ex; unended; den-cons; admits-ix; dbd; SameBd; sameBd; _⊕ˡ_; tab-func; tab-flat; pin-ok)
open import simultaneous.TableRows using (⊕ˡ-⊕; part-≺)
open import simultaneous.LaneEndSched using (laneL; laneX; raw-in; tr-in)
open import simultaneous.LaneEnd using (toRow; fromRow; module Lane)
open import simultaneous.ElabUndone using (Undone; elab-undone)
open import denotation.Laws.Cut using (capprox)
open import simultaneous.ShareCut using (tr-out; module ShareCut)
open import simultaneous.TableFlat using (module Flat)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; laneˢ; laneSrc; shareˢ; counted; framed; undone)

module LaneBd {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (Src; Lanes; LanesCoh; module Parts; ρ*c; uρ*c; Dc; ρι⁴)

  module Over (Os : Src) (Ls : Lanes) (Lc : LanesCoh Ls) where
    open Parts Os Ls Lc using (trig; utrig; laneDen; laneDen-pin; trigD; laneAdm)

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

      module TB = Cuts.Bounded (tree-bounded n M ρ*c uρ*c Dc st adm*)
      module TC = TakeClear true undone (Cut n M ρ*c st) (bd n M ρ*c uρ*c (dbd Dc) st) TB.held-in
      module TK = Take {IE B} true undone

      run : ∀ N → Run (Cut n M ρ*c st N)
      run N = record { func = tab-func n M uρ*c Dc adm* {N} ; flat = tab-flat n M uρ*c Dc adm* {N} ; pin-in = pin-ok (3 + N) n M st }

      -- A `laneDone` follows the elaborated lane's end.
      done-end : ∀ {N w v} → Cut n M ρ*c st N w (out v) → T (not (undone v)) → Σ Pos λ e → ElabTab N e end × e ≺ w
      done-end {N} {w} {v} xw nu =
        proj₁ r , tr-out (3 + N) n (elab ρι⁴ (f a)) (den-ex (den-cons (trigD st adm*)) N) (utrig st N) (laneX st) (proj₁ (proj₂ r)) , proj₂ (proj₂ r)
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

      unpin : ∀ {N b g} → ElabBd N b g → Fe (dbd D′) N b g
      unpin y = SameBd.from (laneDen-pin st adm* {Bx = Fe (dbd D′)} Fe (sameBd (λ z → z) (λ z → z))) y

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
        , [ (λ ()) , (λ env → env-lead ρ*c uρ*c Dc adm* env vS le) ]′ ]′
        (tree-placed n (elab ρι⁴ (f a)) (λ N″ → trig st N″ ∷ ρ*c N″) (utrig st) D′ (laneX st) (laneAdm st adm*) (unpin y))

      -- The elaborated lane's boundaries hold before its ends.
      elab-ends : ∀ {N b g e} → ElabBd N b g → ElabTab N e end → hold g b ≼ e
      elab-ends y = tree-ends n (elab ρι⁴ (f a)) (λ N″ → trig st N″ ∷ ρ*c N″) (utrig st) D′ (laneX st) (laneAdm st adm*) (unpin y)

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
      oq : ∀ N → Cut n (of (lanePart ∷ burstPart ∷ [])) ρ*c st N (st ⊕ [ ix 0 ]) (out lanePart)
      oq N = tr-out (3 + N) n (of (lanePart ∷ burstPart ∷ [])) (den-ex Dc N) (uρ*c N) st
               (raw-in (3 + N) n (of (lanePart ∷ burstPart ∷ [])) tt (den-ex Dc N) (uρ*c N) st at-out)

      merge : ∀ {N b g} → bd n (shareˢ (x lanePart) (counted (framed lanePart))) ρ*c uρ*c (dbd Dc) c₀ N b g
            → bd n M ρ*c uρ*c (dbd Dc) st N b g
      merge {N} {g = free}   y = JoinBd.laneB (oq N) tt y (λ ())
      merge {N} {g = held r} y = JoinBd.laneH (oq N) tt y (λ ())

      -- AN ELABORATED BOUNDARY, KEPT where the frame is alive and no
      -- `laneDone` precedes its hold.
      lane-bd← : ∀ {N b g} → ElabBd N b g → ¬ Fl N (hold g b) → Al N (hold g b) → bd n (laneˢ x) ρ*c uρ*c (dbd Dc) st N b g
      lane-bd← {N} {b} {free}   y nf al = merge (conn (ShareCut.share-bd← n (x lanePart) refl uρ*c Dc c₀ aL N (unpin y)) (nT (λ ins → out-S y (inside-⊑ S′ b ins))) al) , nf
      lane-bd← {N} {b} {held q} y nf al = merge (conn (ShareCut.share-bd← n (x lanePart) refl uρ*c Dc c₀ aL N (unpin y)) (nT (λ ins → out-S y (inside-⊑ S′ b ins))) al) , nf

      -- A failure before a point where the take is clear: after an
      -- elaborated end in any deeper cut.  The first failure is clear in
      -- the source (`TakeClear.clear-first`), so settled, so a deeper
      -- cut's failure too.
      fail-end : ∀ {N N′ u z} → N ≤ N′ → TC.Clear′ N z → Fl N u → u ≼ z → Σ Pos λ e → ElabTab N′ e end × e ≺ u
      fail-end {N} {N′} {u} {z} le cl (w , v , xw , nk , wu) uz =
        proj₁ de , proj₁ (proj₂ de) , ≺-trans {proj₁ de} {f′} {u} (proj₂ (proj₂ de)) (≼-≺-≺ {f′} {w} {u} (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ fr))))) wu)
        where
          fr = TK.One.first (run N) (failed? true undone (Tab n M ρ*c st N)) (λ _ → keys (Tab n M ρ*c st N) , λ y _ → in-keys y) {w} {v} xw nk
          f′ : Pos
          f′ = proj₁ fr
          fz : f′ ≺ z
          fz = ≼-≺-≺ {f′} {w} {z} (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ fr))))) (≺-≼-≺ {w} {u} {z} wu uz)
          ag = TB.fwd {N} {f′} (TC.clear-first {N} {z} {f′} cl (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ fr))))) fz) le
          de = done-end {N′} (proj₁ (upto ag {f′} {out (proj₁ (proj₂ fr))} (≼-refl {f′})) (proj₁ (proj₂ (proj₂ fr)))) (proj₁ (proj₂ (proj₂ (proj₂ fr))))
