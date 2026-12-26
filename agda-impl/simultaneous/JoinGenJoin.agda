{-# OPTIONS --safe --guardedness #-}

-- A SEATED JOINER'S CORE WITH ITS ORDER FACTS (`GenJoin.joined`): the
-- correspondence of the joiner's rows, its boundaries' pairs and its
-- settling, as one `Rel`, and the facts beside it as its record.  Every
-- joiner is one of these: its seating and order, how its boundaries hang,
-- what settles across cuts, and what its lanes see.
--
-- Over abstract pieces, so a joiner names the result once, applied: a
-- module application at a concrete seating copies the seated joiner's
-- modules and exhausts the heap.
module simultaneous.JoinGenJoin where

open import Data.Bool using (T)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (_,_)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; inside)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (pin; _≼_)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; Stable; across-of; steady-of)
open import simultaneous.TableKit using (TR; Got)
open import simultaneous.TablePos using (Ren; got-ok; pin-ok; after-ok; pin-after-ok)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (EnvR; Heard; maps; lw; lw*; SameBd; same-bd; RestAt; PutPast; module Out)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.MergeOrd using (module MergeOrd)
open import simultaneous.JoinGen using (module JoinGen)
open import simultaneous.JoinGenHang using (module JoinGenHang)
open import simultaneous.JoinGenCut using (module JoinGenCut)
open import simultaneous.JoinGenRest using (module JoinGenRest)
open import simultaneous.JoinGenFair using (module JoinGenFair)
open import simultaneous.JoinGenTwin using (module JoinGenTwin)
open import simultaneous.JoinGenPast using (module JoinGenPast)
open import simultaneous.JoinGenSrc using (module JoinGenSrc)
open import simultaneous.SrcSeen using (SrcSeen)

module JoinGenJoin {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  -- A joiner's core carried with its order facts, built where the two
  -- name one Rel: a consumer then compares only the joiner's operator.
  -- And with it what it tells of its source's rows past its own (`src`).
  record Joined (op : FlatOp) {Sp} (Os : Src Sp) : Set₁ where
    field
      rel     : Rel Sp (Pd op) (λ N → listC (3 + N) n (core op) (ρ*c N) c₁) p c₁
      rest    : RestAt (maps env) ρ p p* rel
      src     : SrcSeen (maps env) ρ p* rel (Out.rel Os)
      bd-same : SameBd (Rel.Bd rel) (jbd op)
      bd-same* : SameBd (Rel.Bd* rel) (jbd* op)
      hears   : ∀ {N m} → Rel.Hd rel N m → Heard ρι ρ* N m

  module GenJoin {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                 (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg)
                 (SO : MergeParts.SeatOrdOf.SeatOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J)
                 (Hd : JoinGen.GenBase.Hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO) (H : JoinGen.GenBase.Pairs.Hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd)
                 (St : JoinGenCut.GenCut.Settles n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J)
                 (Rs : JoinGenRest.GenRest.Rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd H) where
    open MergeCorr.Joiners.Seated.Joins n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J using (op; φ′; Put′; Late′; Q′; bk′; pb-few′)
    open MergeParts.SeatParts n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO using (mg-in-bk; mg-after-φ)
    module GP = JoinGen.GenBase.Pairs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd
    module GR = JoinGenRest.GenRest.Ordered n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd H Rs
    module GF = JoinGenFair.GenFair.By n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd H Rs
    module GS = JoinGenSrc.GenSrc.By n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd H Rs

    j-corr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p c₁ (φ′ N) (Put′ N) (Late′ N) (Heard ρι ρ* N) (TR (Pd op N)) (TR (Q′ N))
    j-corr = MergeOrd.SeatOrdBy.Fields.j-corr n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO
               (λ N {c} → GP.Hangs.done-src H N {c}) (λ N {q} {a} {c} → GP.Hangs.done-lane H N {q} {a} {c})

    j-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N)) (jbd op N) (jbd* op N)
    j-bcorr = GP.PairBy.bcorr H

    j-stable : Stable Sp (λ N → TR (Pd op N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ (jbd op) (jbd* op)
    j-stable = JoinGenHang.GenHang.Settled.stable n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd H St

    j-got : ∀ N → Got (Pd op N)
    j-got N = pd-got op N

    j-pin-in : ∀ {N l r} → TR (Pd op N) l (pin r) → T (inside r l)
    j-pin-in {N} = pd-pin-in {op} {N}

    j-after : ∀ {N k e} → TR (Pd op N) k e → p ≼ k
    j-after {N} = pd-after {op} {N}

    j-got* : ∀ N → Got (Q′ N)
    j-got* N = got-ok (3 + N) n (core op) {ρ*c N} (uρ*c N) c₁

    j-pin-in* : ∀ {N l r} → TR (Q′ N) l (pin r) → T (inside r l)
    j-pin-in* {N} = pin-ok (3 + N) n (core op) {ρ*c N} c₁

    j-after* : ∀ {N l e} → TR (Q′ N) l e → c₁ ≼ l
    j-after* {N} = after-ok (3 + N) n (core op) {ρ*c N} c₁

    j-pin-after* : ∀ {N l r} → TR (Q′ N) l (pin r) → c₁ ≼ r
    j-pin-after* {N} = pin-after-ok (3 + N) n (core op) {ρ*c N} c₁

    rel : Rel Sp (Pd op) Q′ p c₁
    rel = record
      { φ = φ′ ; Put = Put′ ; Late = Late′ ; Hd = Heard ρι ρ* ; corr = j-corr ; bk = bk′ ; in-bk = mg-in-bk ; pb-few = pb-few′
      ; func = pd-func {op} ; func* = core-func {op} ; flat = pd-flat {op} ; flat* = core-flat {op}
      ; pin-in = j-pin-in ; pin-in* = j-pin-in* ; got = j-got ; got* = j-got*
      ; after = j-after ; after* = j-after* ; after-φ = mg-after-φ ; pin-after* = j-pin-after*
      ; Bd = jbd op ; Bd* = jbd* op ; bounded = jbounded op ; bounded* = jbounded* op ; bcorr = j-bcorr ; across = across-of (λ N → j-bcorr N) j-stable ; steady = steady-of j-stable }

    j-put-past : ∀ N ⦃ _ : OkAt Sp N ⦄ → PutPast rel N
    j-put-past N x sh nl x′ (pl , _) lt = JoinGenPast.GenPast.By.j-put-past n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd H Rs N x sh nl x′ pl lt

    rest : RestAt (maps env) ρ p p* rel
    rest = record
      { linked = GR.j-linked ; cuts = GR.j-cuts ; seen = GR.j-seen ; bcorr-env = GF.j-bcorr-env
      ; apart = GR.j-apart ; put-apart = GR.j-put-apart ; put-past = j-put-past ; twin = GR.j-twin ; put-ahead = GR.j-put-ahead
      ; put-twin = λ N → JoinGenTwin.GenTwin.By.j-put-twin n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd H Rs N
      ; put-to = GF.j-put-to ; put-from = GF.j-put-from ; pin-fair = GR.j-pin-fair ; pin-own = GF.j-pin-own
      ; fair-below = GF.j-fair-below ; fair-apart = GF.j-fair-apart ; own-seat = GF.j-own-seat ; put-roots = GF.j-put-roots }

    src : SrcSeen (maps env) ρ p* rel (Out.rel Os)
    src = record
      { src-end = GS.s-src-end ; end-noput = GS.s-end-noput ; end-below = GS.s-end-below ; below-end = GS.s-below-end
      ; below-pin = GS.s-below-pin ; pin-past = GS.s-pin-past ; bcorr-end = GS.s-bcorr-end }

    joined : Joined op Os
    joined = record { rel = rel ; rest = rest ; src = src ; bd-same = same-bd ; bd-same* = same-bd ; hears = λ h → h }
