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
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (nothing; just)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; mergeᶠ; empty; of; flatMap)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; out; end; _≺_; _≼_; module TakeWhile)
open import denotation.Laws.Modulus using (≺-trans; ≼-refl; ≼-≺-≺; ≺-≼-≺; upto)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; Part; lanePart; burstPart; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (keys; in-keys)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableTake using (failed?)
open import simultaneous.TakeKit using (Run; module Take)
open import simultaneous.Horizon using (Tag; free; held; module Cuts; module TakeClear)
open import simultaneous.HorizonTree using (bd; Cut; bodyρ; bodyU)
open import simultaneous.TreeBounded using (tree-bounded)
open import simultaneous.TableEnv using (Ren; Tab; Tab*; EnvR; lw; lw*; Admits; dbd; tab-func; tab-flat; pin-ok)
open import simultaneous.LaneEndSched using (laneL; laneX)
open import simultaneous.TableFlat using (module Flat)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; laneˢ; laneSrc; shareˢ; counted; framed; undone)

module LaneBd {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (Src; Lanes; LanesCoh; module Parts; ρ*c; uρ*c; Dc; ρι⁴)

  module Over (Os : Src) (Ls : Lanes) (Lc : LanesCoh Ls) where
    open Parts Os Ls Lc using (trig; utrig; laneDen)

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

      -- Where a boundary holds the take: itself, or its connect.
      tp : Tag → Pos → Pos
      tp free     b = b
      tp (held r) b = r

      -- The lane part's frame, the inner connect's body.
      c₀ : Pos
      c₀ = laneL st

      Sh : Obs Timeline (⊤ ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ) (IE B)
      Sh = flatMap (mergeᶠ (just 1)) (x lanePart) (of (true ∷ false ∷ []))

      ρ₁ : ℕ → All Tb.Listed (⊤ ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ)
      ρ₁ = bodyρ n (empty {A = ⊤}) uρ*c c₀

      u₁ : ∀ N → UncutEnv (ρ₁ N)
      u₁ = bodyU n (empty {A = ⊤}) uρ*c c₀

      Body : ℕ → EmissionSet (IE B)
      Body = Cut n (counted (framed lanePart)) (bodyρ n Sh u₁ (c₀ ⊕ [ ix 0 ])) ((c₀ ⊕ [ ix 0 ]) ⊕ [ ix 0 ])

      Al : ℕ → Pos → Set
      Al N w = ∀ {c′} → Body N c′ end → w ≺ c′

      module TB = Cuts.Bounded (tree-bounded n M ρ*c uρ*c Dc st adm*)
      module TC = TakeClear true undone (Cut n M ρ*c st) (bd n M ρ*c uρ*c (dbd Dc) st) TB.held-in
      module TK = Take {IE B} true undone

      run : ∀ N → Run (Cut n M ρ*c st N)
      run N = record { func = tab-func n M uρ*c Dc adm* {N} ; flat = tab-flat n M uρ*c Dc adm* {N} ; pin-in = pin-ok (3 + N) n M st }

      postulate
        -- a `laneDone` follows the elaborated lane's end
        done-end : ∀ {N w v} → Cut n M ρ*c st N w (out v) → T (not (undone v)) → Σ Pos λ e → ElabTab N e end × e ≺ w
        -- the frame ends past a `laneDone`
        body-done : ∀ {N c′} → Body N c′ end → Fl N c′
        -- an elaborated boundary, kept where the frame is alive and no
        -- `laneDone` precedes its hold
        lane-bd← : ∀ {N b g} → ElabBd N b g → ¬ Fl N (tp g b) → Al N (tp g b) → bd n (laneˢ x) ρ*c uρ*c (dbd Dc) st N b g

      -- A failure before a point where the take is clear: past an
      -- elaborated end in any deeper cut.  The first failure is clear in
      -- the source (`TakeClear.clear-first`), so settled, so a deeper
      -- cut's failure too.
      fail-end : ∀ {N N′ u z} → N ≤ N′ → TC.Clear′ N z → Fl N u → u ≼ z → Σ Pos λ e → ElabTab N′ e end × e ≺ z
      fail-end {N} {N′} {u} {z} le cl (w , v , xw , nk , wu) uz =
        proj₁ de , proj₁ (proj₂ de) , ≺-trans {proj₁ de} {f′} {z} (proj₂ (proj₂ de)) fz
        where
          fr = TK.One.first (run N) (failed? true undone (Tab n M ρ*c st N)) (λ _ → keys (Tab n M ρ*c st N) , λ y _ → in-keys y) {w} {v} xw nk
          f′ : Pos
          f′ = proj₁ fr
          fz : f′ ≺ z
          fz = ≼-≺-≺ {f′} {w} {z} (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ fr))))) (≺-≼-≺ {w} {u} {z} wu uz)
          ag = TB.fwd {N} {f′} (TC.clear-first {N} {z} {f′} cl (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ fr))))) fz) le
          de = done-end {N′} (proj₁ (upto ag {f′} {out (proj₁ (proj₂ fr))} (≼-refl {f′})) (proj₁ (proj₂ (proj₂ fr)))) (proj₁ (proj₂ (proj₂ (proj₂ fr))))
