{-# OPTIONS --safe --guardedness #-}

-- A SEATED JOINER'S SOURCE, SEEN PAST THE JOINER (`GenSrc`): each field of
-- `SrcSeen`, over any seating.  The joiner's own order facts hold of a
-- source row whatever is read under its image, so they carry over with
-- the source's image for the joiner's; a source pin's put is seen from
-- each lane as every other source row's is, and its connect leads nothing
-- in a lane's world (`Rests.pin-off`).
module simultaneous.JoinGenSrc where

open import Data.Bool using (true; false; if_then_else_)
open import Data.List using ([]; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Unpinned; Ev; pin; _≺_; _≼_; out; skip; end; module Joining)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-≼; ⊕-injˡ; ⊕-injʳ; ⊕-identityʳ; inside-⊑; inW; module InvAt)
open import denotation.Laws.Modulus using (≼-≺-≺; ≺-≼-≺; ≺-absurd; ≺→≼; ≼-split; ≼-or-≻)
open import quickcheck.Tabled using (Table)
open import simultaneous.PosUnder using (sub-between)
open import simultaneous.TableCorr using (Rel; nl-ev)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Mode; asRow; asPut; Ren; Tab*; wk; _⊕ˡ_; ⊑-⊕ˡ; ord-ext; Ahead)
open import simultaneous.PosDown using (walk₂)
open import simultaneous.TableDen using (Admits; Aligned; dlist; tab-at)
open import denotation.Laws.Ticks using (w-mono⁼)
open import simultaneous.TableFair using (LinkedOn; Fair)
open import simultaneous.TableEnv using (RestAt; EnvR; maps; lw; lw*; Out; World; at-hot)
open import simultaneous.LaneEndSched using (laneX)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.JoinGenRest using (module JoinGenRest)
open import simultaneous.JoinGenFair using (module JoinGenFair)

-- A read under a source's image, and a lane's end's: the first ends at
-- the read where the image is no value's, the second never does.
src-read : ∀ b w {m c} → w ⊕ˡ (if b then sub c ∷ ix 0 ∷ [] else sub c ∷ []) ≡ m ⊕ [ sub c ] → m ≡ w
src-read true  w {m} {c} eq = ⊥-elim (no (⊕-injʳ (w ⊕ [ sub c ]) m eq))
  where
    no : ix 0 ≡ sub c → ⊥
    no ()
src-read false w {m} eq = sym (⊕-injˡ w m eq)

end-read : ∀ b w {m c r} → b ≡ true → w ⊕ˡ (if b then sub r ∷ ix 1 ∷ ix 0 ∷ last ∷ [] else sub r ∷ []) ≡ m ⊕ [ sub c ] → ⊥
end-read true w {m} {c} {r} _ eq = no (⊕-injʳ (w ⊕ˡ (sub r ∷ ix 1 ∷ ix 0 ∷ [])) m eq)
  where
    no : last ≡ sub c → ⊥
    no ()

module JoinGenSrc {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*

  module GenSrc (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
                (Sg : MergeCorr.Joiners.Seating n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg)
                (SO : MergeParts.SeatOrdOf.SeatOrd n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; module By; RC)
    open MergeParts.SeatOrdOf n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J hiding (lput-xr; lput-x)
    open MergeParts.SeatParts n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO using (module SrcClear; SFair; end-nl; lZs; lput-end; srcZs; src-put)
    open JoinGenRest.GenRest n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO using (Ψ; JParts; Rests; module Rests; module Ordered)

    module By (Rs : Rests) where
      open Rests Rs using (pin-off)
      open Ordered Rs using (φL; nlv; lane-img; hand-img)
      open JoinGenFair.GenFair.By n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO Rs using (mark-img; src-img; row-see; hand-see; src-good; fb-src-at)
      module SO = MergeParts.SeatOrdOf.SeatOrd SO
      module SR = RestAt (Out.rest Os)
      module RL′ (L : LaneRec) = RestAt (Out.rest (LaneRec.lane L))

      nl-end : ∀ {k} → oM k end → ¬ RO.Late k
      nl-end x = nl-ev RO.corr x (λ ())

      ----------------------------------------------------------------------
      -- THE JOINER'S END.

      s-src-end : ∀ {k m} → TR (Pd op) k end → φ′ k ≡ m ⊕ [ sub c₁ ] → oM k end × m ≡ RO.φ k
      s-src-end {k} {m} x eq = go (j→ x)
        where
          go : MJ.Jc k end → oM k end × m ≡ RO.φ k
          go (Joining.oend x₀ _) = x₀ , src-read (outAt (Tab* n (wk ρι) s ρ*s sp*) (RO.φ k)) (RO.φ k) (trans (sym (src-img x₀ (λ ()) tt)) eq)
          go (Joining.lane _ _ _ _ ())
          go (Joining.lend xo _ y _ _ _) = let (y₀ , ly) = lane→ xo y in
            ⊥-elim (end-read (endAt (LaneRec.tab (RC xo)) k) (φL (RC xo) k) (endAt-I (LaneRec.tab (RC xo)) (rt-tab xo y₀)) (trans (sym (lane-img xo y₀ ly)) eq))
          go (Joining.run () _)
          go (Joining.rend () _ _)

      s-end-noput : ∀ {k l} → TR (Pd op) k end → ¬ Put′ k l
      s-end-noput {k} {l} x pl = go (j→ x)
        where
          go : MJ.Jc k end → ⊥
          go (Joining.oend x₀ _) = let (_ , x₁ , _) = src-put x₀ pl in no (RO.func x₀ x₁)
            where
              no : ∀ {X : Set} → _≡_ {A = Ev X} end skip → ⊥
              no ()
          go (Joining.lane _ _ _ _ ())
          go (Joining.lend xo _ y _ _ _) = let (y₀ , ly) = lane→ xo y in lput-end (RC xo) (lane-put→ xo y₀ ly pl) (rt-tab xo y₀)
          go (Joining.run () _)
          go (Joining.rend () _ _)

      s-end-below : ∀ {k} → oM k end → ∀ l ls h t → JParts (k ⊕ˡ (l ∷ ls)) (RO.φ k ⊕ˡ (h ∷ t)) (λ y → ¬ y ≡ k)
      s-end-below xk = fb-src-at xk (λ ()) tt (nl-end xk)

      ----------------------------------------------------------------------
      -- A PAIR OF THE SOURCE'S SEEN FROM UNDER A ROW: as the source's
      -- record sees it from under its rows, and as each lane does.
      src-seen : ∀ {k e₁} (m : Mode) (u u* : Pos) → oM k e₁ → (∀ {a} → ¬ e₁ ≡ out a)
               → (∀ {b e₀} → oM b e₀ → Unpinned e₀ → ¬ RO.Late b → ¬ k ≡ b → ∀ l ls l* ls* → Fair Ψ ρ (b ⊕ˡ (l ∷ ls)) (RO.φ b ⊕ˡ (l* ∷ ls*)) m u u*)
               → (∀ {q a} (xo : oM q (out a)) → SFair xo m u u*)
               → ∀ {y e} → TR (Pd op) y e → Unpinned e → ¬ Late′ y → ¬ k ≡ y → ∀ l ls l* ls* → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*)) m u u*
      src-seen {k} m u u* xk nv S L {y} x un nl ne = by (part (j→ x))
        where
          F : Pos → Pos → Set₁
          F w w* = Fair Ψ ρ w w* m u u*
          by : Part y _ → ∀ l ls l* ls* → F (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*))
          by (pmark xb)              = walk₂ F (ix 0 ∷ []) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []) refl (mark-img xb) (S xb tt (nlv xb) (λ { refl → nv (RO.func xk xb) }))
          by (psrc x₀ ne₀ u₀)        = walk₂ F [] (srcZs (RO.φ y)) refl (src-img x₀ ne₀ (u₀ un)) (S x₀ (u₀ un) (λ l → nl (src-late← x₀ l)) ne)
          by (plane xo z lz ee _)    = row-see xo z lz (unp₀ ee un) nl (L xo)
          by (phand xo z lz _ _ h)   = hand-see xo z lz h (L xo)

      s-below-end : ∀ {k y e} → oM k end → TR (Pd op) y e → Unpinned e → ¬ Late′ y → ¬ k ≡ y → ∀ l ls l* ls* zs zs*
                  → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*)) asRow (k ⊕ˡ zs) (RO.φ k ⊕ˡ zs*)
      s-below-end {k} xk x un nl ne l ls l* ls* zs zs* =
        src-seen asRow (k ⊕ˡ zs) (RO.φ k ⊕ˡ zs*) xk (λ ())
          (λ x₀ u₀ nl₀ ne₀ l₀ ls₀ l₀* ls₀* → proj₁ (SR.fair-below x₀ u₀ nl₀ l₀ ls₀ l₀* ls₀*) zs zs* xk tt (nl-end xk) ne₀)
          (λ xo → SrcClear.rows (SO.src-clear xo) zs zs* xk tt (λ ()) (nl-end xk)) x un nl ne l ls l* ls*

      s-below-pin : ∀ {k r l′ y e} → oM k (pin r) → RO.Put k l′ → TR (Pd op) y e → Unpinned e → ¬ Late′ y → ¬ k ≡ y → ∀ l ls l* ls* zs zs*
                  → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*)) asPut (k ⊕ˡ zs) (l′ ⊕ˡ zs*)
      s-below-pin {k} {l′ = l′} xk pu x un nl ne l ls l* ls* zs zs* =
        src-seen asPut (k ⊕ˡ zs) (l′ ⊕ˡ zs*) xk (λ ())
          (λ x₀ u₀ nl₀ ne₀ l₀ ls₀ l₀* ls₀* → proj₂ (SR.fair-below x₀ u₀ nl₀ l₀ ls₀ l₀* ls₀*) zs zs* xk pu ne₀)
          (λ xo → SrcClear.puts (SO.src-clear xo) zs zs* xk (λ ()) pu) x un nl ne l ls l* ls*

      ----------------------------------------------------------------------
      -- A SOURCE PIN'S CONNECT past a row's image.

      -- Past a lane's row: the row lies before the pin, as its image does
      -- before the pin's put, and its connect leads nothing in the lane.
      pin-lane : ∀ {q a k r l′ p′ y e} (xo : oM q (out a)) → oM k (pin r) → RO.Put k l′ → TR (Tab* n (wk ρι) s ρ*s sp*) l′ (pin p′)
               → RT xo y e → Unpinned e → ¬ RL (RC xo) y → φL (RC xo) y ≺ p′ → y ≺ r × ¬ y ⊑ r
      pin-lane {k = k} {r} {l′} {p′} {y} xo xk pu yl z un nl lt = before (≼-or-≻ r y) , λ h → proj₂ (proj₂ (proj₂ T)) (⊑-trans h rk)
        where
          L = RC xo
          T : Ahead k l′ y (φL L y)
          T = RL′.twin L (SrcClear.puts (SO.src-clear xo) [] [] xk (λ ()) pu) (rt-tab xo z) un nl
          rk : r ⊑ k
          rk = inside-⊑ r k (RO.pin-in xk)
          img : φL L y ≺ l′
          img = ≺-≼-≺ {φL L y} {p′} {l′} lt (⊑-≼ (inside-⊑ p′ l′ (RO.pin-in* yl)))
          yk : k ≼ y ⊎ y ≺ k → y ≺ k
          yk (inj₂ h) = h
          yk (inj₁ h) with ≼-split {k} {y} h
          ... | inj₁ h′   = ⊥-elim (≺-absurd {φL L y} {l′} img (Equivalence.to (proj₁ T) h′))
          ... | inj₂ refl = ⊥-elim (proj₂ (proj₂ (proj₂ T)) (⊑-refl k))
          w : World ρ (RS xo) y
          w = w-mono⁼ (λ hh → let (_ , i , _ , r₀) = dlist (lw env) hh in at-hot ρ i r₀)
                (inW (InvAt.world (tab-at n (f (LaneRec.a L)) (lw env) (LaneRec.adm L)) (rt-tab xo z)))
          before : r ≼ y ⊎ y ≺ r → y ≺ r
          before (inj₂ h) = h
          before (inj₁ h) = ⊥-elim (pin-off xo xk pu yl
            (≼-≺-≺ {laneX (RS* xo)} {φL L y} {p′} (Rel.after-φ (Out.rel (LaneRec.lane L)) (rt-tab xo z) un nl) lt)
            w (sub-between {r} {k} {y} rk h (≺→≼ {y} {k} (yk (≼-or-≻ k y)))))

      s-pin-past : ∀ {k r l′ p′ y e} → oM k (pin r) → RO.Put k l′ → TR (Tab* n (wk ρι) s ρ*s sp*) l′ (pin p′)
                 → TR (Pd op) y e → Unpinned e → ¬ Late′ y → φ′ y ≺ p′ → y ≺ r
      s-pin-past {k} {r} {l′} {p′} {y} xk pu yl x un nl lt = by (part (j→ x))
        where
          under : ∀ {b} zs → φ′ y ≡ b ⊕ˡ zs → b ≺ p′
          under {b} zs e = ≼-≺-≺ {b} {b ⊕ˡ zs} {p′} (⊑-≼ (⊑-⊕ˡ b zs)) (subst (_≺ p′) e lt)
          by : Part y _ → y ≺ r
          by (pmark {b} xb) = ord-ext (ix 0 ∷ []) [] off (SR.pin-own xb tt (nlv xb) xk pu yl (under (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []) (mark-img xb)))
            where
              rk : r ⊑ k
              rk = inside-⊑ r k (RO.pin-in xk)
              off : ¬ b ⊑ r
              off h with ⊑-trans h rk
              ... | [] , eq       = no (RO.func (subst (λ z → oM z (pin r)) (trans eq (⊕-identityʳ b)) xk) xb)
                where
                  no : ∀ {X : Set} {v : X} → pin r ≡ out v → ⊥
                  no ()
              ... | (_ ∷ _) , refl = RO.flat xb xk
          by (psrc x₀ ne u₀) = SR.pin-own x₀ (u₀ un) (λ l → nl (src-late← x₀ l)) xk pu yl (under (srcZs (RO.φ y)) (src-img x₀ ne (u₀ un)))
          by (plane xo z lz ee _) = proj₁ (pin-lane xo xk pu yl z (unp₀ ee un) (lane-nl xo z lz nl) (under (lZs (RC xo) y) (lane-img xo z lz)))
          by (phand {c = c} xo z lz _ _ h) =
            let (lc , off) = pin-lane xo xk pu yl z tt (end-nl xo z lz) (under (lZs (RC xo) c ++ ix 0 ∷ []) (hand-img xo z h)) in
            ord-ext (ix 0 ∷ []) [] off lc
