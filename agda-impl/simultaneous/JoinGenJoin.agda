{-# OPTIONS --safe --guardedness #-}

-- A SEATED JOINER'S CORE WITH ITS ORDER FACTS (`GenJoin.joined`): the
-- correspondence of the joiner's rows and its overruns, as one `Rel`, and
-- the facts beside it as its record.  Every joiner is one of these: its
-- seating and order, how it closes (`Closes`), and what its lanes see.
--
-- THE CORE OVERRUNS WHERE THE FLATMAP DOES: it reads its source off a hot,
-- which never overruns, so an overrun is a lane's; the lane is a value's,
-- seated as the value's own (`Closes.seats`), and overruns where its
-- child does (`LaneOver`), so where the value's own lane does.
--
-- Over abstract pieces, so a joiner names the result once, applied: a
-- module application at a concrete seating copies the seated joiner's
-- modules and exhausts the heap.
module simultaneous.JoinGenJoin where

open import Data.List.Relation.Unary.All using (All)
open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; _+_; s≤s; z≤n)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Unit using (tt)
open import Function using (_⇔_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; end; _≺_)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; Overs)
open import simultaneous.TableKit using (TR)
open import simultaneous.ListTR using (laneD)
open import simultaneous.Overrun using (Seat; outer; lane)
open import simultaneous.OverStill using (still)
open import simultaneous.LaneOver using (lane-over)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TablePos using (Ren; Run)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn; lv-of)
open import simultaneous.TableEnv using (EnvR; Heard; maps; lw; lw*; RestAt; PutPast; module Out)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.MergeOrd using (module MergeOrd)
open import simultaneous.JoinGenRest using (module JoinGenRest)
open import simultaneous.JoinGenFair using (module JoinGenFair)
open import simultaneous.JoinGenTwin using (module JoinGenTwin)
open import simultaneous.JoinGenPast using (module JoinGenPast)
open import simultaneous.JoinGenSrc using (module JoinGenSrc)
open import simultaneous.SrcSeen using (SrcSeen)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (laneˢ; laneSrc)

module JoinGenJoin {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  -- A joiner's core carried with its order facts, built where the two
  -- name one Rel: a consumer then compares only the joiner's operator.
  -- And with it what it tells of its source's rows past its own (`src`).
  record Joined (op : FlatOp) {Sp} (Os : Src Sp) : Set₁ where
    field
      rel     : Rel Sp (Pd op) (λ N → listC (3 + N) n (core op) (ρ*c N) c₁) (Run n (flatMap op f s) ρ p) (Run n (core op) ρ*c c₁) p c₁
      rest    : RestAt (maps env) ρ p p* rel
      src     : SrcSeen (maps env) ρ p* rel (Out.rel Os)
      hears   : ∀ {N m} → Rel.Hd rel N m → Heard ρι ρ* N m

  -- WHAT A SEATED JOINER CLOSES ON, its own two facts: each of its ends
  -- is done exactly where its image is, and where the core seats a lane
  -- some value's lane is seated, the core's at that value's image.
  module Closing {Sp} (Os : Src Sp) (Ls : Lanes) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                 (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk Sg) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk using (oM; oM*; srcφ; lφ; module Seating)
    open MergeCorr.Joiners.Seated n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk Sg using (RS; RS*)
    open MergeCorr.Joiners.Seated.Joins n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk Sg J using (op; module MJ; module MJ*)
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk Sg J using (RT; RC)
    open Parts Os Ls (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (module LaneRec)

    record Closes : Set₁ where
      field
        done-src  : ∀ N ⦃ _ : OkAt Sp N ⦄ {c} → oM N c end → MJ.J.Done N c ⇔ MJ*.J.Done N (srcφ N c)
        done-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c
                  → MJ.J.Done N c ⇔ MJ*.J.Done N (lφ (RC N xo) c)
        seats     : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a* s*} → Seat op (laneD (3 + N) n (λ a → laneˢ (λ k c → laneSrc ρι⁴ (f a) k c)) (ρ*c N)) (oM* N) q* a* s*
                  → Σ Pos λ q → Σ A λ a → Σ (oM N q (out a)) λ xo → LaneRec.a (RC N xo) ≡ a* × RS* N xo ≡ s*
                      × Seat op (laneD (3 + N) n f (ρ N)) (oM N) q (LaneRec.a (RC N xo)) (RS N xo)

  module GenJoin {Sp} (Os : Src Sp) (Ls : Lanes) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                 (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk Sg)
                 (SO : MergeParts.SeatOrdOf.SeatOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk Sg J)
                 (Cl : Closing.Closes Os Ls al lk Sg J)
                 (Rs : JoinGenRest.GenRest.Rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk Sg J SO) where
    open MergeCorr.Joiners.Seated.Joins n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk Sg J using (op; φ′; Put′; Late′; Q′)
    open MergeParts.SeatParts n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk Sg J SO using (mg-after-φ)
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk Sg J using (RC)
    open Parts Os Ls (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (module LaneRec)
    module Cl = Closing.Closes Cl
    module GR = JoinGenRest.GenRest.Ordered n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk Sg J SO Rs
    module GF = JoinGenFair.GenFair.By n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk Sg J SO Rs
    module GS = JoinGenSrc.GenSrc.By n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk Sg J SO Rs

    j-corr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p c₁ (φ′ N) (Put′ N) (Late′ N) (Heard ρι ρ* N) (TR (Pd op N)) (TR (Q′ N))
    j-corr = MergeOrd.SeatOrdBy.Fields.j-corr n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk Sg J SO
               (λ N {c} → Cl.done-src N {c}) (λ N {q} {a} {c} → Cl.done-lane N {q} {a} {c})

    -- A lane's overrun, carried to the value's own.
    j-over : ∀ N ⦃ _ : OkAt Sp N ⦄ → Overs (Run n (flatMap op f s) ρ p N) (Run n (core op) ρ*c c₁ N)
    j-over N (outer v) = ⊥-elim (still (3 + N) n eachS (ρ*c N) c₁ (s≤s (s≤s (s≤s z≤n))) (tt , λ _ → tt) v)
    j-over N {b*} (lane st v) with Cl.seats N st
    ... | q , a , xo , refl , refl , st′ =
      let R = RC N xo
          (b , w , le) = Rel.over (Out.rel (LaneRec.lane R)) N ⦃ LaneRec.ok R ⦄
                           (lane-over n ρι⁴ (f (LaneRec.a R)) uρ*c Dc (LaneRec.stE R) (LaneRec.adm* R) N v)
      in b , lane st′ w , le

    rel : Rel Sp (Pd op) Q′ (Run n (flatMap op f s) ρ p) (Run n (core op) ρ*c c₁) p c₁
    rel = record
      { φ = φ′ ; Put = Put′ ; Late = Late′ ; Hd = Heard ρι ρ* ; corr = j-corr ; side = pd-side op ; side* = core-side op
      ; over = j-over ; after-φ = mg-after-φ }

    j-put-past : ∀ N ⦃ _ : OkAt Sp N ⦄ → PutPast rel N
    j-put-past N x sh nl x′ (pl , _) lt = JoinGenPast.GenPast.By.j-put-past n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk Sg J SO Rs N x sh nl x′ pl lt

    rest : RestAt (maps env) ρ p p* rel
    rest = record
      { linked = GR.j-linked ; cuts = GR.j-cuts ; seen = GR.j-seen
      ; apart = GR.j-apart ; put-apart = GR.j-put-apart ; put-past = j-put-past ; twin = GR.j-twin ; put-ahead = GR.j-put-ahead
      ; put-twin = λ N → JoinGenTwin.GenTwin.By.j-put-twin n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk Sg J SO Rs N
      ; pin-fair = GR.j-pin-fair ; pin-own = GF.j-pin-own
      ; fair-below = GF.j-fair-below ; fair-apart = GF.j-fair-apart ; own-seat = GF.j-own-seat ; put-roots = GF.j-put-roots }

    src : SrcSeen (maps env) ρ p* rel (Out.rel Os)
    src = record
      { src-end = GS.s-src-end ; end-noput = GS.s-end-noput ; end-below = GS.s-end-below ; below-end = GS.s-below-end
      ; below-pin = GS.s-below-pin ; pin-past = GS.s-pin-past }

    joined : Joined op Os
    joined = record { rel = rel ; rest = rest ; src = src  ; hears = λ h → h }
