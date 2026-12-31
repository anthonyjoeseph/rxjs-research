{-# OPTIONS --safe --guardedness #-}

-- A SEATED JOINER'S SOURCE, SEEN PAST THE JOINER (`GenSrc`): each field of
-- `SrcSeen`, over any seating.  The joiner's own order facts hold of a
-- source row whatever is read under its image, so they carry over with
-- the source's image for the joiner's; a source pin's put is seen from
-- each lane as every other source row's is, and its connect leads nothing
-- in a lane's world (`Rests.pin-off`).
module sobs.proof.flatMap.JoinGenSrc where

open import Data.Bool using (true; false; if_then_else_)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; sub; shut; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Unpinned; Ev; pin; _≺_; _≼_; out; skip; end; module Joining)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-≼; ⊕-injˡ; ⊕-injʳ; ⊕-identityʳ; inside-⊑; W⁼; Hots; inW; module InvAt;
  shape; sh-root; sh-plain; sh-sub; sh-timer; sh-told; same-sub; plain-sub; step≢root; top; world-after; world-after⁼)
open import denotation.Laws.Modulus using (≼-≺-≺; ≺-≼-≺; ≺-absurd; ≺-irrefl; ≺→≼; ≼-split; ≼-or-≻)
import quickcheck.Tabled as Tb
open import library.Horizon using (sub-between)
open import library.Listing using (UncutEnv)
open import sobs.proof.common.TableCorr using (nl-ev)
open import library.OkAt using (OkAt)
open import sobs.proof.common.RelRecord using (Rel)
open import library.TableKit using (TR)
open import library.HorizonCorr using (module Inter; Own; OwnPut; _∪²_)
open import library.TablePos using (Mode; asRow; asPut; _⊕ˡ_; ⊑-⊕ˡ; ord-ext; Ahead)
open import sobs.proof.common.ElabTab using (Ren; TabE; FlatE)
open import library.PosDown using (walk₂)
open import library.TableDen using (Admits; Aligned; admits-at; den; dlist; tab-at; w-mono⁼)
open import library.TableFair using (LinkedOn; Fair; BdFair)
open import sobs.proof.common.TableEnv using (RestAt; EnvR; maps; lw; lw*; Out; World; at-hot)
open import sobs.proof.flatMap.MergeCorr using (module MergeCorr)
open import sobs.proof.flatMap.MergeParts using (module MergeParts)
open import sobs.proof.flatMap.TableFlat using (corr-end; module Flat)
open import sobs.proof.flatMap.JoinGen using (module JoinGen)
open import sobs.proof.flatMap.JoinGenRest using (module JoinGenRest)
open import sobs.proof.flatMap.JoinGenFair using (module JoinGenFair)
open import sobs.proof.flatMap.SrcSeen using (EndSees; SrcShown)

-- A read under a source's image ends at the read where the image is no
-- value's.
src-read : ∀ b w {m c} → w ⊕ˡ (if b then sub c ∷ ix 0 ∷ [] else sub c ∷ []) ≡ m ⊕ [ sub c ] → m ≡ w
src-read true  w {m} {c} eq = ⊥-elim (no (⊕-injʳ (w ⊕ [ sub c ]) m eq))
  where
    no : ix 0 ≡ sub c → ⊥
    no ()
src-read false w {m} eq = sym (⊕-injˡ w m eq)

-- A read of `c` in a world has `c` in it.
sub-in : ∀ {H : Pos → Set} {a m c} → W⁼ H a (m ⊕ [ sub c ]) → a ≡ m ⊕ [ sub c ] ⊎ W⁼ H a c
sub-in {H} {a} {m} {c} v with shape v
... | sh-root eq         = inj₁ (sym eq)
... | sh-plain {x} _ pl eq = ⊥-elim (plain-sub pl (sym (⊕-injʳ m x eq)))
... | sh-sub {x} u eq    = inj₂ (subst (W⁼ H a) (sym (same-sub {m} {x} eq)) u)
... | sh-timer _ eq      = ⊥-elim (step≢root m _ eq)
... | sh-told {e} _ eq   = ⊥-elim (no (⊕-injʳ m (top e) eq))
  where
    no : ∀ {n x} → sub c ≡ shut n x → ⊥
    no ()

module JoinGenSrc {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ℓ : FlatE Δ A B) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad*

  module GenSrc {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg)
                (SO : MergeParts.SeatOrdOf.SeatOrd n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J)
                (Hd : JoinGen.GenBase.Hold n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO) (H : JoinGen.GenBase.Pairs.Hangs n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd) where
    open MergeCorr.Joiners n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; module By; RC; rc-ok)
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J
    open MergeParts.SeatParts n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO using (module SrcClear; SFair; end-nl; lput-end; srcZs; src-put)
    open JoinGen.GenBase n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO using (module Pairs)
    open Pairs Hd using (OX; mkOX; LX; mkLX; module PairBy)
    open JoinGenRest.GenRest n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd H using (Ψ; JParts; Rests; module Rests; module Ordered)

    module By (Rs : Rests) where
      open Rests Rs using (pin-off)
      open Ordered Rs using (φL; nlv; lane-img; hand-img)
      open JoinGenFair.GenFair.By n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd H Rs using (mark-img; src-img; row-see; hand-see; src-good; fb-src-at; JXj; jx-outer; jx-lane)
      module SO = MergeParts.SeatOrdOf.SeatOrd SO
      module SR = RestAt (Out.rest Os)
      module RL′ {N} (L : LaneRec N) = RestAt (Out.rest (LaneRec.lane L))

      nl-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {k} → oM N k end → ¬ RO.Late N k
      nl-end N x = nl-ev (RO.corr N) x (λ ())

      ----------------------------------------------------------------------
      -- THE JOINER'S END.

      -- A lane's end's image is no read of the joiner's subscription: a
      -- lane reads what lies in its own world, past the joiner's.
      lane-end-read : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k m} (xo : oM N q (out a)) → TR (LaneRec.tab (RC N xo)) k end → φL (RC N xo) k ≡ m ⊕ [ sub c₁ ] → ⊥
      lane-end-read N {k = k} {m} xo y eq =
        [ (λ e → ≺-irrefl {φL R k} (subst (_≺ φL R k) (trans e (sym eq)) (world-after w₀ (InvAt.real I y*))))
        , (λ v → world-after⁼ v (proj₁ (admits-at Dh ad₁ N)) (proj₂ (SO.sub-after N xo))) ]′
        (sub-in {m = m} (subst (W⁼ (Hots (den Dh N)) (RS* N xo)) eq (inW w₀)))
        where
          R = RC N xo
          I = tab-at n (laneᵉ ((LaneRec.a R))) {ρ*h} uρ*h Dh (LaneRec.adm* R) N
          y* : TR (LaneRec.tab* R) (φL R k) end
          y* = corr-end (Rel.corr (Out.rel (LaneRec.lane R)) N ⦃ rc-ok N xo ⦄) y
          w₀ = InvAt.world I y*

      s-src-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {k m} → TR (Pd op N) k end → φ′ N k ≡ m ⊕ [ sub c₁ ] → oM N k end × m ≡ RO.φ N k
      s-src-end N {k} {m} x eq = go (j→ x)
        where
          go : MJ.Jc N k end → oM N k end × m ≡ RO.φ N k
          go (Joining.oend x₀ _) = x₀ , src-read (outAt (TabE n (srcᵉ false) ρ*s sp* N) (RO.φ N k)) (RO.φ N k) (trans (sym (src-img N x₀ (λ ()) tt)) eq)
          go (Joining.lane _ _ _ _ ())
          go (Joining.lend xo _ y _ _ _) = let (y₀ , ly) = lane→ N xo y in
            ⊥-elim (lane-end-read N xo (rt-tab N xo y₀) (trans (sym (lane-img N xo y₀ ly)) eq))
          go (Joining.run () _)
          go (Joining.rend () _ _)

      s-end-noput : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l} → TR (Pd op N) k end → ¬ Put′ N k l
      s-end-noput N {k} {l} x pl = go (j→ x)
        where
          go : MJ.Jc N k end → ⊥
          go (Joining.oend x₀ _) = let (_ , x₁ , _) = src-put N x₀ pl in no (RO.func x₀ x₁)
            where
              no : ∀ {X : Set} → _≡_ {A = Ev X} end skip → ⊥
              no ()
          go (Joining.lane _ _ _ _ ())
          go (Joining.lend xo _ y _ _ _) = let (y₀ , ly) = lane→ N xo y in lput-end (RC N xo) (lane-put→ xo y₀ ly pl) (rt-tab N xo y₀)
          go (Joining.run () _)
          go (Joining.rend () _ _)

      s-end-below : ∀ N ⦃ _ : OkAt Sp N ⦄ {k} → oM N k end → ∀ l ls h t → JParts N (k ⊕ˡ (l ∷ ls)) (RO.φ N k ⊕ˡ (h ∷ t)) (λ y → ¬ y ≡ k)
      s-end-below N xk = fb-src-at N xk (λ ()) tt (nl-end N xk)

      ----------------------------------------------------------------------
      -- A PAIR OF THE SOURCE'S SEEN FROM UNDER A ROW: as the source's
      -- record sees it from under its rows, and as each lane does.
      src-seen : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e₁} (m : Mode) (u u* : Pos) → oM N k e₁ → (∀ {a} → ¬ e₁ ≡ out a)
               → (∀ {b e₀} → oM N b e₀ → Unpinned e₀ → ¬ RO.Late N b → ¬ k ≡ b → ∀ l ls l* ls* → Fair Ψ ρ N (b ⊕ˡ (l ∷ ls)) (RO.φ N b ⊕ˡ (l* ∷ ls*)) m u u*)
               → (∀ {q a} (xo : oM N q (out a)) → SFair N xo m u u*)
               → ∀ {y e} → TR (Pd op N) y e → Unpinned e → ¬ Late′ N y → ¬ k ≡ y → ∀ l ls l* ls* → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) m u u*
      src-seen N {k} m u u* xk nv S L {y} x un nl ne = by (part (j→ x))
        where
          F : Pos → Pos → Set₁
          F w w* = Fair Ψ ρ N w w* m u u*
          by : Part N y _ → ∀ l ls l* ls* → F (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*))
          by (pmark xb)              = walk₂ F (ix 0 ∷ []) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []) refl (mark-img N xb) (S xb tt (nlv N xb) (λ { refl → nv (RO.func xk xb) }))
          by (psrc x₀ ne₀ u₀)        = walk₂ F [] (srcZs N (RO.φ N y)) refl (src-img N x₀ ne₀ (u₀ un)) (S x₀ (u₀ un) (λ l → nl (src-late← x₀ l)) ne)
          by (plane xo z lz ee _)    = row-see N xo z lz (unp₀ ee un) nl (L xo)
          by (phand xo z lz _ _ h)   = hand-see N xo z lz h (L xo)

      s-below-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {k y e} → oM N k end → TR (Pd op N) y e → Unpinned e → ¬ Late′ N y → ¬ k ≡ y → ∀ l ls l* ls* zs zs*
                  → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) asRow (k ⊕ˡ zs) (RO.φ N k ⊕ˡ zs*)
      s-below-end N {k} xk x un nl ne l ls l* ls* zs zs* =
        src-seen N asRow (k ⊕ˡ zs) (RO.φ N k ⊕ˡ zs*) xk (λ ())
          (λ x₀ u₀ nl₀ ne₀ l₀ ls₀ l₀* ls₀* → proj₁ (SR.fair-below N x₀ u₀ nl₀ l₀ ls₀ l₀* ls₀*) zs zs* xk tt (nl-end N xk) ne₀)
          (λ xo → SrcClear.rows (SO.src-clear N xo) zs zs* xk tt (λ ()) (nl-end N xk)) x un nl ne l ls l* ls*

      s-below-pin : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r l′ y e} → oM N k (pin r) → RO.Put N k l′ → TR (Pd op N) y e → Unpinned e → ¬ Late′ N y → ¬ k ≡ y → ∀ l ls l* ls* zs zs*
                  → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) asPut (k ⊕ˡ zs) (l′ ⊕ˡ zs*)
      s-below-pin N {k} {l′ = l′} xk pu x un nl ne l ls l* ls* zs zs* =
        src-seen N asPut (k ⊕ˡ zs) (l′ ⊕ˡ zs*) xk (λ ())
          (λ x₀ u₀ nl₀ ne₀ l₀ ls₀ l₀* ls₀* → proj₂ (SR.fair-below N x₀ u₀ nl₀ l₀ ls₀ l₀* ls₀*) zs zs* xk pu ne₀)
          (λ xo → SrcClear.puts (SO.src-clear N xo) zs zs* xk (λ ()) pu) x un nl ne l ls l* ls*

      ----------------------------------------------------------------------
      -- A SOURCE PIN'S CONNECT past a row's image.

      -- Past a lane's row: the row lies before the pin, as its image does
      -- before the pin's put, and its connect leads nothing in the lane.
      pin-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k r l′ p′ y e} (xo : oM N q (out a)) → oM N k (pin r) → RO.Put N k l′ → TR (TabE n (srcᵉ false) ρ*s sp* N) l′ (pin p′)
               → RT N xo y e → Unpinned e → ¬ RL (RC N xo) y → φL (RC N xo) y ≺ p′ → y ≺ r × ¬ y ⊑ r
      pin-lane N {k = k} {r} {l′} {p′} {y} xo xk pu yl z un nl lt = before (≼-or-≻ r y) , λ h → proj₂ (proj₂ (proj₂ T)) (⊑-trans h rk)
        where
          L = RC N xo
          T : Ahead k l′ y (φL L y)
          T = RL′.twin L N ⦃ rc-ok N xo ⦄ (SrcClear.puts (SO.src-clear N xo) [] [] xk (λ ()) pu) (rt-tab N xo z) un nl
          rk : r ⊑ k
          rk = inside-⊑ r k (RO.pin-in xk)
          img : φL L y ≺ l′
          img = ≺-≼-≺ {φL L y} {p′} {l′} lt (⊑-≼ (inside-⊑ p′ l′ (RO.pin-in* yl)))
          yk : k ≼ y ⊎ y ≺ k → y ≺ k
          yk (inj₂ h) = h
          yk (inj₁ h) with ≼-split {k} {y} h
          ... | inj₁ h′   = ⊥-elim (≺-absurd {φL L y} {l′} img (Equivalence.to (proj₁ T) h′))
          ... | inj₂ refl = ⊥-elim (proj₂ (proj₂ (proj₂ T)) (⊑-refl k))
          w : World ρ N (RS N xo) y
          w = w-mono⁼ (λ hh → let (_ , i , _ , r₀) = dlist (lw env) {N} hh in at-hot ρ i r₀)
                (inW (InvAt.world (tab-at n (f (LaneRec.a L)) uρ (lw env) (LaneRec.adm L) N) (rt-tab N xo z)))
          before : r ≼ y ⊎ y ≺ r → y ≺ r
          before (inj₂ h) = h
          before (inj₁ h) = ⊥-elim (pin-off N xo xk pu yl
            (≼-≺-≺ {(RS* N xo)} {φL L y} {p′} (Rel.after-φ (Out.rel (LaneRec.lane L)) ⦃ rc-ok N xo ⦄ (rt-tab N xo z) un nl) lt)
            w (sub-between {r} {k} {y} rk h (≺→≼ {y} {k} (yk (≼-or-≻ k y)))))

      s-pin-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r l′ p′ y e} → oM N k (pin r) → RO.Put N k l′ → TR (TabE n (srcᵉ false) ρ*s sp* N) l′ (pin p′)
                 → TR (Pd op N) y e → Unpinned e → ¬ Late′ N y → φ′ N y ≺ p′ → y ≺ r
      s-pin-past N {k} {r} {l′} {p′} {y} xk pu yl x un nl lt = by (part (j→ x))
        where
          under : ∀ {b} zs → φ′ N y ≡ b ⊕ˡ zs → b ≺ p′
          under {b} zs e = ≼-≺-≺ {b} {b ⊕ˡ zs} {p′} (⊑-≼ (⊑-⊕ˡ b zs)) (subst (_≺ p′) e lt)
          by : Part N y _ → y ≺ r
          by (pmark {b} xb) = ord-ext (ix 0 ∷ []) [] off (SR.pin-own N xb tt (nlv N xb) xk pu yl (under (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []) (mark-img N xb)))
            where
              rk : r ⊑ k
              rk = inside-⊑ r k (RO.pin-in xk)
              off : ¬ b ⊑ r
              off h with ⊑-trans h rk
              ... | [] , eq       = no (RO.func (subst (λ z → oM N z (pin r)) (trans eq (⊕-identityʳ b)) xk) xb)
                where
                  no : ∀ {X : Set} {v : X} → pin r ≡ out v → ⊥
                  no ()
              ... | (_ ∷ _) , refl = RO.flat xb xk
          by (psrc x₀ ne u₀) = SR.pin-own N x₀ (u₀ un) (λ l → nl (src-late← x₀ l)) xk pu yl (under (srcZs N (RO.φ N y)) (src-img N x₀ ne (u₀ un)))
          by (plane xo z lz ee _) = proj₁ (pin-lane N xo xk pu yl z (unp₀ ee un) (lane-nl xo z lz nl) (under ([]) (lane-img N xo z lz)))
          by (phand {c = c} xo z lz _ _ h) =
            let (lc , off) = pin-lane N xo xk pu yl z tt (end-nl N xo z lz) (under (ix 0 ∷ []) (hand-img N xo z h)) in
            ord-ext (ix 0 ∷ []) [] off lc

      ----------------------------------------------------------------------
      -- THE JOINER'S PAIRS SEEN AS CREATORS under a source end too, and
      -- ordering the source's pins.
      s-bcorr-end : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N) ∪² SrcShown (oM N) (TR (TabE n (srcᵉ false) ρ*s sp* N)) (RO.Put N)) (jbd op N) (jbd* op N)
                      (λ z z* → JXj N z z* × EndSees Ψ ρ N (oM N) (RO.φ N) z z*)
      s-bcorr-end N = PairBy.bcorrX H N _
        (λ { {z} {z*} o@(mkOX _ bf) → jx-outer N {z} {z*} o , λ xk → BdFair.below bf (_ , xk , tt , nl-end N xk) })
        (λ { {q} {a} {z} {z*} xo l@(mkLX _ bf) → jx-lane N {q} {a} {z} {z*} xo l , λ xk l₀ ls h t → BdFair.apart bf (src-good N xo xk (λ ()) tt (nl-end N xk) l₀ ls h t) })
