{-# OPTIONS --safe --guardedness #-}

-- WHAT IS FAIR TO A SEATED LANE (`Clear`, `SrcClear`), and a lane queued
-- under another's end (`Behind`, `Under`): seen from under one of a
-- lane's rows, and so from a lane queued under its end, is whatever the
-- lane sees.  Read off the seating's plain half and its lanes' records.
module sobs.proof.flatMap.SeatUnder where

open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using ([_,_]′)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst₂)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Unpinned; _≺_; out; end)
open import denotation.Laws.Worlds using (⊑-≼; module InvAt; world-after)
open import denotation.Laws.Modulus using (ticks; ≺-≼-≺)
open import denotation.Laws.Truth.Connect.Cuts using (sib-row)
open import denotation.Laws.JoinInv using (ix01)
import quickcheck.Tabled as Tb
open import library.Listing using (UncutEnv)
open import sobs.proof.common.TableCorr using (nl-ev)
open import library.OkAt using (OkAt)
open import sobs.proof.common.RelRecord using (Rel)
open import library.TableKit using (TR)
open import library.TablePos using (asRow; asPut; Mode; ord-down; _⊕ˡ_; ⊑-⊕ˡ; twin-ext; ord-ext)
open import sobs.proof.common.ElabTab using (Ren; FlatE)
open import library.TableDen using (Admits; Aligned; tab-at)
open import library.TableFair using (Good; good; there′; LinkedOn; Fair; fair-to; fair-ext; Sees; beyond)
open import sobs.proof.common.RelParts using (Parts)
open import library.SibFair using (sib-twin)
open import sobs.proof.common.OwnSib using (own-sib)
open import sobs.proof.common.TableEnv using (EnvR; lw; lw*; maps; Out; RestAt)

open import sobs.proof.flatMap.MergeHeld using (module MergeHeld)
open import sobs.proof.flatMap.MergeCorr using (dec; module MergeCorr)

module SeatUnder {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ℓ : FlatE Δ A B) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* hiding (∧-l; ∧-r; outᵇ-t; outAt-t; outAt-E)

  module _ {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    open MergeCorr.Joiners n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)

    module Over (Ps : PlainSeating) where
      open PlainSeating Ps

      -- A value's lane.
      RC : ∀ N {q a} → oM N q (out a) → LaneRec N
      RC = RC′

      rc-ok : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → OkAt (LaneRec.Sl (RC N xo)) N
      rc-ok N xo = LaneRec.ok (RC′ N xo)

      -- A value's lane's subscription, plain and elaborated.
      RS : ∀ N {q a} → oM N q (out a) → Pos
      RS N xo = LaneRec.st (RC′ N xo)

      RS* : ∀ N {q a} → oM N q (out a) → Pos
      RS* N xo = LaneRec.stE (RC′ N xo)

      -- A pair fair to a value's lane.
      SFair : ∀ N {q a} → oM N q (out a) → Mode → Pos → Pos → Set₁
      SFair N xo = Fair (maps env) ρ N (RS N xo) (RS* N xo)

      -- A lane's rows and puts fair to a pair, those kept, as its own record
      -- holds them.
      LParts : ∀ N {q a} → oM N q (out a) → Pos → Pos → (Pos → Set) → Set₁
      LParts N xo w w* K = Parts (maps env) ρ (Out.rel (LaneRec.lane (RC N xo))) N w w* K

      -- The source seen from a pair: its rows but values, its puts,
      -- and its values' markers.
      record SrcClear (N : ℕ) (w w* : Pos) : Set₁ where
        no-eta-equality
        constructor mkSrcClear
        field
          rows  : ∀ {k e} zs zs* → oM N k e → Unpinned e → (∀ {a} → ¬ e ≡ out a) → ¬ RO.Late N k → Fair (maps env) ρ N w w* asRow (k ⊕ˡ zs) (RO.φ N k ⊕ˡ zs*)
          puts  : ∀ {k e l} zs zs* → oM N k e → (∀ {a} → ¬ e ≡ out a) → RO.Put N k l → Fair (maps env) ρ N w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*)
          marks : ∀ {b a} zs zs* → oM N b (out a) → Fair (maps env) ρ N w w* asRow ((b ⊕ [ ix 0 ]) ⊕ˡ zs) ((val* N b ⊕ [ ix 0 ]) ⊕ˡ zs*)

      -- A lane's rows kept against another part: all but an end it hands off.
      LKeep : ∀ N {q a} → oM N q (out a) → Pos → Set
      LKeep N xo k = ¬ (TR (LaneRec.tab (RC N xo)) k end × Hand N k)

      -- A lane seen from a pair: its rows kept, and its hand-offs' rows.
      record Clear (N : ℕ) {q a} (xo : oM N q (out a)) (w w* : Pos) : Set₁ where
        no-eta-equality
        pattern
        constructor mkClear
        field
          lane  : LParts N xo w w* (LKeep N xo)
          hands : ∀ {c} zs zs* → RT N xo c end → RS N xo ≺ c → Hand N c → Fair (maps env) ρ N w w* asRow ((c ⊕ [ ix 0 ]) ⊕ˡ zs) ((lφ (RC N xo) c ⊕ [ ix 0 ]) ⊕ˡ zs*)

      -- A lane subscribed where another's end hands off, as its image is
      -- where the end's image does.
      record Behind (N : ℕ) {q a q₁ a₁} (xo : oM N q (out a)) (xo₁ : oM N q₁ (out a₁)) : Set where
        no-eta-equality
        pattern
        constructor mkBehind
        field
          c    : Pos
          endc : RT N xo₁ c end
          past : RS N xo₁ ≺ c
          hand : Hand N c
          sub≡ : RS N xo ≡ c ⊕ [ ix 1 ]
          ls*  : List Label
          img≡ : (RS* N xo) ≡ lφ (RC N xo₁) c ⊕ˡ (ix 1 ∷ ls*)

      -- A lane queued under another's end, through however many others.
      data Under (N : ℕ) : ∀ {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → Set where
        under₁ : ∀ {q a q′ a′} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} → Behind N xo xo′ → Under N xo xo′
        under⁺ : ∀ {q a q₁ a₁ q′ a′} {xo : oM N q (out a)} {xo₁ : oM N q₁ (out a₁)} {xo′ : oM N q′ (out a′)} → Behind N xo xo₁ → Under N xo₁ xo′ → Under N xo xo′

      -- `each` subscribes before the source's elaborated subscription, and
      -- every image lies under a source row's image.
      c₁-sp* : c₁ ≺ sp*
      c₁-sp* = ord-ext (ix 0 ∷ ix 1 ∷ ix 1 ∷ []) (last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ [])
                       (sib-row p* ix01) (ticks p* 0)

      src-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {b e₀} → oM N b e₀ → Unpinned e₀ → ¬ RO.Late N b → ∀ zs → c₁ ≺ (RO.φ N b ⊕ˡ zs)
      src-after N {b} x u nl zs =
        ≺-≼-≺ {c₁} {RO.φ N b} {RO.φ N b ⊕ˡ zs} (≺-≼-≺ {c₁} {sp*} {RO.φ N b} c₁-sp* (RO.after-φ x u nl)) (⊑-≼ (⊑-⊕ˡ (RO.φ N b) zs))

      ----------------------------------------------------------------------
      -- Seen from under one of a lane's rows.
      private module RL′ {N} (L : LaneRec N) = RestAt (Out.rest (LaneRec.lane L))

      -- A lane's end is not late.
      end-nl : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → ¬ RL (RC N xo) c
      end-nl N xo y _ = nl-ev (Rel.corr (Out.rel (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄) (rt-tab N xo y) (λ ())

      lane-see : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a y e} (xo : oM N q (out a)) → RT N xo y e → Unpinned e → ¬ RL (RC N xo) y → ∀ {b u u*} → SFair N xo b u u*
               → ∀ l ls l* ls* → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N y ⊕ˡ (l* ∷ ls*)) b u u*
      lane-see N {y = y} xo z un nl F l ls l* ls* = fair-to (λ {m} {x} {x*} F′ → cw {m} {x} {x*} F′) (cw F) F
        where
          φy = Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N y
          cw : Sees (maps env) ρ N (RS N xo) (RS* N xo) (y ⊕ˡ (l ∷ ls)) (φy ⊕ˡ (l* ∷ ls*))
          cw {m} {x} {x*} F′ = ord-down {m} {x} {x*} {y} {φy} (l ∷ ls) (l* ∷ ls*) (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ F′ (rt-tab N xo z) un nl)

      behind-see : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q₁ a₁} {xo : oM N q (out a)} {xo₁ : oM N q₁ (out a₁)} → Behind N xo xo₁
                 → ∀ {b u u*} → SFair N xo₁ b u u* → SFair N xo b u u*
      behind-see N {xo₁ = xo₁} (mkBehind c yc lc _ e ls* e*) {b} {u} {u*} F =
        subst₂ (λ w w* → Fair (maps env) ρ N w w* b u u*) (sym e) (sym e*)
          (lane-see N xo₁ yc tt (end-nl N xo₁ yc lc) F (ix 1) [] (ix 1) ls*)

      -- An end's children, one seen from under another.
      end-sib : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → ∀ {i j} → ¬ i ≡ j → ∀ ls ls* zs zs*
              → Fair (maps env) ρ N (c ⊕ˡ (ix i ∷ ls)) (lφ (RC N xo) c ⊕ˡ (ix i ∷ ls*)) asRow ((c ⊕ [ ix j ]) ⊕ˡ zs) ((lφ (RC N xo) c ⊕ [ ix j ]) ⊕ˡ zs*)
      end-sib N {c = c} xo y ly {i} {j} ne ls ls* zs zs* =
        fair-ext {u = c ⊕ [ ix j ]} zs zs*
          (own-sib (Out.rest (LaneRec.lane R)) N ⦃ rc-ok N xo ⦄ (rt-tab N xo y) tt (end-nl N xo y ly) j (ix j) [] (ix i) ls (ix i) ls*
            (twin-ext [] [] ls ls* (sib-twin c (lφ R c) {j} {i} (λ e → ne (sym e)))))
        where R = RC N xo

      clear-map : ∀ N {q a w w* v v*} (xo : oM N q (out a)) → (∀ {b u u*} → Fair (maps env) ρ N w w* b u u* → Fair (maps env) ρ N v v* b u u*)
                → Clear N xo w w* → Clear N xo v v*
      clear-map N xo to (mkClear L H) =
        mkClear ((λ zs zs* x u nl kk → to (proj₁ L zs zs* x u nl kk)) , (λ zs zs* x pu kk → to (proj₂ L zs zs* x pu kk)))
                (λ zs zs* y ly h → to (H zs zs* y ly h))

      -- A lane's rows and hand-offs, seen from under its handed-off end.
      behind-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} → Behind N xo xo′
                  → Clear N xo′ (RS N xo) (RS* N xo)
      behind-fair N {xo′ = xo′} (mkBehind c yc lc hc e ls* e*) =
        subst₂ (Clear N xo′) (sym e) (sym e*) (mkClear
          ( (λ zs zs* x u nl kk → proj₁ FL zs zs* x u nl (nc kk)) , (λ zs zs* x pu kk → proj₂ FL zs zs* x pu (nc kk)) ) hs)
        where
          R′ = RC N xo′
          FL = RL′.fair-below R′ N ⦃ rc-ok N xo′ ⦄ (rt-tab N xo′ yc) tt (end-nl N xo′ yc lc) (ix 1) [] (ix 1) ls*
          nc : ∀ {k} → LKeep N xo′ k → ¬ k ≡ c
          nc kk refl = kk (rt-tab N xo′ yc , hc)
          hs : ∀ {c′} zs zs* → RT N xo′ c′ end → RS N xo′ ≺ c′ → Hand N c′
             → Fair (maps env) ρ N (c ⊕ [ ix 1 ]) (lφ R′ c ⊕ˡ (ix 1 ∷ ls*)) asRow ((c′ ⊕ [ ix 0 ]) ⊕ˡ zs) ((lφ R′ c′ ⊕ [ ix 0 ]) ⊕ˡ zs*)
          hs {c′} zs zs* y ly h = dec (c′ ≟ᵖ c)
            (λ { refl → end-sib N xo′ y ly {1} {0} (λ ()) [] ls* zs zs* })
            (λ ne → proj₁ FL (ix 0 ∷ zs) (ix 0 ∷ zs*) (rt-tab N xo′ y) tt (end-nl N xo′ y ly) ne)

      under-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} → Under N xo xo′
                 → Clear N xo′ (RS N xo) (RS* N xo)
      under-fair N (under₁ B) = behind-fair N B
      under-fair N {xo′ = xo′} (under⁺ B U) = clear-map N xo′ (λ F → behind-see N B F) (under-fair N U)

      -- A lane's rows lie past its subscription.
      past₀ : ∀ N {q a k e} (xo : oM N q (out a)) → RT N xo k e → RS N xo ≺ k
      past₀ N xo y = world-after (InvAt.world I y′) (InvAt.real I y′)
        where
          I = tab-at n (f (LaneRec.a (RC N xo))) uρ (lw env) (LaneRec.adm (RC N xo)) N
          y′ = rt-tab N xo y

      -- A row's lane is a value's of the same source row.
      same-lane : ∀ N {q a q′ a′ k e} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → q′ ≡ q → RT N xo′ k e → RT N xo k e × RS N xo ≺ k
      same-lane N {q} {a} {k = k} {e} xo xo′ refl y = at-a (o-func xo′ xo) xo′ y
        where
          at-a : ∀ {a₁} → a₁ ≡ a → (xo₁ : oM N q (out a₁)) → RT N xo₁ k e → RT N xo k e × RS N xo ≺ k
          at-a refl xo₁ y₁ = let z = rt-irr N xo₁ xo y₁ in z , past₀ N xo z

      -- What is another part's to the lane one is queued behind is to it.
      step-good : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q₁ a₁ w w*} {xo : oM N q (out a)} {xo₁ : oM N q₁ (out a₁)} → Behind N xo xo₁
                → Good (maps env) ρ N (RS N xo₁) (RS* N xo₁) w w* → Good (maps env) ρ N (RS N xo) (RS* N xo) w w*
      step-good N {w = w} {w*} {xo₁ = xo₁} B@(mkBehind c yc lc _ e ls* e*) G =
        good (behind-see N B (there′ G))
          (subst₂ (Fair (maps env) ρ N w w* asRow) (sym e) (sym e*)
            (proj₁ (RL′.fair-apart (RC N xo₁) N ⦃ rc-ok N xo₁ ⦄ G) (ix 1 ∷ []) (ix 1 ∷ ls*)
              (rt-tab N xo₁ yc) tt (end-nl N xo₁ yc lc) tt)) (beyond G)
