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
open import Data.Nat using (_+_)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Unit using (tt)
open import Function using (_⇔_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; end; _≺_)
open import quickcheck.Tabled using (Table)
open import simultaneous.TableCorr using (Rel; Corr; Overs)
open import simultaneous.TableKit using (TR)
open import simultaneous.ListTR using (laneD)
open import simultaneous.Overrun using (Seat; outer; lane)
open import simultaneous.OverStill using (still)
open import simultaneous.LaneOver using (lane-over)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TablePos using (Ren)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn)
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
open import simultaneous.Budget using (Run; Tab; defers; leaves)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (laneˢ; laneSrc)

module JoinGenJoin {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*

  -- A joiner's core carried with its order facts, built where the two
  -- name one Rel: a consumer then compares only the joiner's operator.
  -- And with it what it tells of its source's rows past its own (`src`).
  record Joined (op : FlatOp) (Os : Src) : Set₁ where
    field
      rel     : Rel (Pd op) (Tab n (core op) ρ*c c₁) (Run n (flatMap op f s) ρ p) (Run n (core op) ρ*c c₁) p c₁
      rest    : RestAt (maps env) ρ p p* rel
      src     : SrcSeen (maps env) ρ p* rel (Out.rel Os)
      hears   : ∀ {m} → Rel.Hd rel m → Heard ρι ρ* m

  -- WHAT A SEATED JOINER CLOSES ON, its own two facts: each of its ends
  -- is done exactly where its image is, and where the core seats a lane
  -- some value's lane is seated, the core's at that value's image.
  module Closing (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
                 (Sg : MergeCorr.Joiners.Seating n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk using (oM; oM*; srcφ; lφ; module Seating)
    open MergeCorr.Joiners.Seated n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg using (RS; RS*)
    open MergeCorr.Joiners.Seated.Joins n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J using (op; module MJ; module MJ*)
    open MergeParts.SeatOrdOf n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J using (RT; RC)
    open Parts Os Ls using (module LaneRec)

    record Closes : Set₁ where
      field
        done-src  : ∀ {c} → oM c end → MJ.J.Done c ⇔ MJ*.J.Done (srcφ c)
        done-lane : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c
                  → MJ.J.Done c ⇔ MJ*.J.Done (lφ (RC xo) c)
        seats     : ∀ {q* a* s*} → Seat op (laneD (3 + leaves n) (defers n) (λ a → laneˢ (λ k c → laneSrc ρι⁴ (f a) k c)) ρ*c) oM* q* a* s*
                  → Σ Pos λ q → Σ A λ a → Σ (oM q (out a)) λ xo → LaneRec.a (RC xo) ≡ a* × RS* xo ≡ s*
                      × Seat op (laneD (3 + leaves n) (defers n) f ρ) oM q (LaneRec.a (RC xo)) (RS xo)

  module GenJoin (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
                 (Sg : MergeCorr.Joiners.Seating n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg)
                 (SO : MergeParts.SeatOrdOf.SeatOrd n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J)
                 (Cl : Closing.Closes Os Ls al lk Sg J)
                 (Rs : JoinGenRest.GenRest.Rests n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO) where
    open MergeCorr.Joiners.Seated.Joins n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J using (op; φ′; Put′; Late′; Q′)
    open MergeParts.SeatParts n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO using (mg-after-φ)
    open MergeParts.SeatOrdOf n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J using (RC)
    open Parts Os Ls using (module LaneRec)
    module Cl = Closing.Closes Cl
    module GR = JoinGenRest.GenRest.Ordered n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO Rs
    module GF = JoinGenFair.GenFair.By n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO Rs
    module GS = JoinGenSrc.GenSrc.By n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO Rs

    j-corr : Corr p c₁ φ′ Put′ Late′ (Heard ρι ρ*) (TR (Pd op)) (TR Q′)
    j-corr = MergeOrd.SeatOrdBy.Fields.j-corr n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO
               (λ {c} → Cl.done-src {c}) (λ {q} {a} {c} → Cl.done-lane {q} {a} {c})

    -- A lane's overrun, carried to the value's own.
    j-over : Overs (Run n (flatMap op f s) ρ p) (Run n (core op) ρ*c c₁)
    j-over (outer v) = ⊥-elim (still (3 + leaves n) (defers n) eachS ρ*c c₁ (tt , λ _ → tt) v)
    j-over {b*} (lane st v) with Cl.seats st
    ... | q , a , xo , refl , refl , st′ =
      let R = RC xo
          (b , w , le) = Rel.over (Out.rel (LaneRec.lane R))
                           (lane-over n ρι⁴ (f (LaneRec.a R)) Dc (LaneRec.stE R) (LaneRec.adm* R) v)
      in b , lane st′ w , le

    rel : Rel (Pd op) Q′ (Run n (flatMap op f s) ρ p) (Run n (core op) ρ*c c₁) p c₁
    rel = record
      { φ = φ′ ; Put = Put′ ; Late = Late′ ; Hd = Heard ρι ρ* ; corr = j-corr ; side = pd-side op ; side* = core-side op
      ; over = j-over ; after-φ = mg-after-φ }

    j-put-past : PutPast rel
    j-put-past x sh nl x′ (pl , _) lt = JoinGenPast.GenPast.By.j-put-past n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO Rs x sh nl x′ pl lt

    rest : RestAt (maps env) ρ p p* rel
    rest = record
      { linked = GR.j-linked ; cuts = GR.j-cuts ; seen = GR.j-seen
      ; apart = GR.j-apart ; put-apart = GR.j-put-apart ; put-past = j-put-past ; twin = GR.j-twin ; put-ahead = GR.j-put-ahead
      ; put-twin = JoinGenTwin.GenTwin.By.j-put-twin n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO Rs
      ; pin-fair = GR.j-pin-fair ; pin-own = GF.j-pin-own
      ; fair-below = GF.j-fair-below ; fair-apart = GF.j-fair-apart ; own-seat = GF.j-own-seat ; put-roots = GF.j-put-roots }

    src : SrcSeen (maps env) ρ p* rel (Out.rel Os)
    src = record
      { src-end = GS.s-src-end ; end-noput = GS.s-end-noput ; end-below = GS.s-end-below ; below-end = GS.s-below-end
      ; below-pin = GS.s-below-pin ; pin-past = GS.s-pin-past }

    joined : Joined op Os
    joined = record { rel = rel ; rest = rest ; src = src  ; hears = λ h → h }
