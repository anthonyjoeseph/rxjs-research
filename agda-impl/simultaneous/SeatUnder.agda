{-# OPTIONS --safe --guardedness #-}

-- WHAT IS FAIR TO A SEATED LANE (`Clear`, `SrcClear`), and a lane queued
-- under another's end (`Behind`, `Under`): seen from under one of a
-- lane's rows, and so from a lane queued under its end, is whatever the
-- lane sees.  Read off the seating's plain half and its lanes' records.
module simultaneous.SeatUnder where

open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using ([_,_]′)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; _≺_; out; end)
open import denotation.Laws.Worlds using (⊑-≼; module InvAt; world-after)
open import denotation.Laws.Modulus using (ticks; ≺-≼-≺)
open import denotation.Laws.Instants using (sib-row)
open import denotation.Laws.JoinInv using (ix01)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; nl-ev)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (asRow; asPut; Mode; ord-down; Ren; _⊕ˡ_; ⊕ˡ-++; ⊑-⊕ˡ; Twin; twin-ext; ord-ext)
open import simultaneous.TableDen using (Admits; Aligned; tab-at)
open import simultaneous.TableFair using (Good; good; there′; LinkedOn; Parts; Fair; fair-to; fair-ext; Sees; beyond)
open import simultaneous.SibFair using (sib-twin)
open import simultaneous.OwnSib using (own-sib)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps; Out; RestAt)
open import simultaneous.LaneEndSched using (laneX; readerR)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.MergeCorr using (dec; module MergeCorr)

module SeatUnder {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ ρι ρ* env p p* ad ad* hiding (∧-l; ∧-r; outᵇ-t; outAt-t; outAt-E)

  module _ (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC)

    module Over (Ps : PlainSeating) where
      open PlainSeating Ps
      open LaneCorr.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls using (lφ-ˡ; lzs-sub)

      -- A value's lane.
      RC : ∀ {q a} → oM q (out a) → LaneRec
      RC = RC′

      -- A value's lane's subscription, plain and elaborated.
      RS : ∀ {q a} → oM q (out a) → Pos
      RS xo = LaneRec.st (RC′ xo)

      RS* : ∀ {q a} → oM q (out a) → Pos
      RS* xo = LaneRec.stE (RC′ xo)

      -- A pair fair to a value's lane.
      SFair : ∀ {q a} → oM q (out a) → Mode → Pos → Pos → Set₁
      SFair xo = Fair (maps env) ρ (RS xo) (laneX (RS* xo))

      -- A lane's rows and puts fair to a pair, those kept, as its own record
      -- holds them.
      LParts : ∀ {q a} → oM q (out a) → Pos → Pos → (Pos → Set) → Set₁
      LParts xo w w* K = Parts (maps env) ρ (Out.rel (LaneRec.lane (RC xo))) w w* K

      -- The source seen from a pair: its rows but values, its puts,
      -- and its values' markers.
      record SrcClear (w w* : Pos) : Set₁ where
        no-eta-equality
        constructor mkSrcClear
        field
          rows  : ∀ {k e} zs zs* → oM k e → Unpinned e → (∀ {a} → ¬ e ≡ out a) → ¬ RO.Late k → Fair (maps env) ρ w w* asRow (k ⊕ˡ zs) (RO.φ k ⊕ˡ zs*)
          puts  : ∀ {k e l} zs zs* → oM k e → (∀ {a} → ¬ e ≡ out a) → RO.Put k l → Fair (maps env) ρ w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*)
          marks : ∀ {b a} zs zs* → oM b (out a) → Fair (maps env) ρ w w* asRow ((b ⊕ [ ix 0 ]) ⊕ˡ zs) ((val* b ⊕ [ ix 0 ]) ⊕ˡ zs*)

      -- A lane's rows kept against another part: all but an end it hands off.
      LKeep : ∀ {q a} → oM q (out a) → Pos → Set
      LKeep xo k = ¬ (TR (LaneRec.tab (RC xo)) k end × Hand k)

      -- A lane seen from a pair: its rows kept, and its hand-offs' rows.
      record Clear {q a} (xo : oM q (out a)) (w w* : Pos) : Set₁ where
        no-eta-equality
        pattern
        constructor mkClear
        field
          lane  : LParts xo w w* (LKeep xo)
          hands : ∀ {c} zs zs* → RT xo c end → RS xo ≺ c → Hand c → Fair (maps env) ρ w w* asRow ((c ⊕ [ ix 0 ]) ⊕ˡ zs) ((lφ (RC xo) c ⊕ [ ix 0 ]) ⊕ˡ zs*)

      -- A lane subscribed where another's end hands off, as its image is
      -- where the end's image does.
      record Behind {q a q₁ a₁} (xo : oM q (out a)) (xo₁ : oM q₁ (out a₁)) : Set where
        no-eta-equality
        pattern
        constructor mkBehind
        field
          c    : Pos
          endc : RT xo₁ c end
          past : RS xo₁ ≺ c
          hand : Hand c
          sub≡ : RS xo ≡ c ⊕ [ ix 1 ]
          ls*  : List Label
          img≡ : laneX (RS* xo) ≡ lφ (RC xo₁) c ⊕ˡ (ix 1 ∷ ls*)

      -- A lane queued under another's end, through however many others.
      data Under : ∀ {q a q′ a′} → oM q (out a) → oM q′ (out a′) → Set where
        under₁ : ∀ {q a q′ a′} {xo : oM q (out a)} {xo′ : oM q′ (out a′)} → Behind xo xo′ → Under xo xo′
        under⁺ : ∀ {q a q₁ a₁ q′ a′} {xo : oM q (out a)} {xo₁ : oM q₁ (out a₁)} {xo′ : oM q′ (out a′)} → Behind xo xo₁ → Under xo₁ xo′ → Under xo xo′

      -- `each` subscribes before the source's elaborated subscription, and
      -- every image lies under a source row's image.
      c₁-sp* : c₁ ≺ sp*
      c₁-sp* = ord-ext (ix 0 ∷ ix 0 ∷ ix 1 ∷ []) (last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ [])
                       (sib-row p* ix01) (ticks p* 0)

      src-after : ∀ {b e₀} → oM b e₀ → Unpinned e₀ → ¬ RO.Late b → ∀ zs → c₁ ≺ (RO.φ b ⊕ˡ zs)
      src-after {b} x u nl zs =
        ≺-≼-≺ {c₁} {RO.φ b} {RO.φ b ⊕ˡ zs} (≺-≼-≺ {c₁} {sp*} {RO.φ b} c₁-sp* (RO.after-φ x u nl)) (⊑-≼ (⊑-⊕ˡ (RO.φ b) zs))

      ----------------------------------------------------------------------
      -- Seen from under one of a lane's rows.
      private module RL′ (L : LaneRec) = RestAt (Out.rest (LaneRec.lane L))

      -- A lane's end is not late.
      end-nl : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → ¬ RL (RC xo) c
      end-nl xo y _ = nl-ev (Rel.corr (Out.rel (LaneRec.lane (RC xo)))) (rt-tab xo y) (λ ())

      lane-see : ∀ {q a y e} (xo : oM q (out a)) → RT xo y e → Unpinned e → ¬ RL (RC xo) y → ∀ {b u u*} → SFair xo b u u*
               → ∀ l ls l* ls* → Fair (maps env) ρ (y ⊕ˡ (l ∷ ls)) (Rel.φ (Out.rel (LaneRec.lane (RC xo))) y ⊕ˡ (l* ∷ ls*)) b u u*
      lane-see {y = y} xo z un nl F l ls l* ls* = fair-to (λ {m} {x} {x*} F′ → cw {m} {x} {x*} F′) (cw F) F
        where
          φy = Rel.φ (Out.rel (LaneRec.lane (RC xo))) y
          cw : Sees (maps env) ρ (RS xo) (laneX (RS* xo)) (y ⊕ˡ (l ∷ ls)) (φy ⊕ˡ (l* ∷ ls*))
          cw {m} {x} {x*} F′ = ord-down {m} {x} {x*} {y} {φy} (l ∷ ls) (l* ∷ ls*) (RL′.twin (RC xo) F′ (rt-tab xo z) un nl)

      -- Under a lane's image, as under its record's.
      lφ-ext : ∀ (R : LaneRec) y ws
             → lφ R y ⊕ˡ ws ≡ Rel.φ (Out.rel (LaneRec.lane R)) y ⊕ˡ (sub (readerR (LaneRec.stE R)) ∷ (proj₁ (lzs-sub R y) ++ ws))
      lφ-ext R y ws =
        trans (cong (_⊕ˡ ws) (trans (lφ-ˡ R y) (cong (φy ⊕ˡ_) (proj₂ (lzs-sub R y)))))
              (sym (⊕ˡ-++ φy (sub (readerR (LaneRec.stE R)) ∷ proj₁ (lzs-sub R y)) ws))
        where φy = Rel.φ (Out.rel (LaneRec.lane R)) y

      behind-see : ∀ {q a q₁ a₁} {xo : oM q (out a)} {xo₁ : oM q₁ (out a₁)} → Behind xo xo₁
                 → ∀ {b u u*} → SFair xo₁ b u u* → SFair xo b u u*
      behind-see {xo₁ = xo₁} (mkBehind c yc lc _ e ls* e*) {b} {u} {u*} F =
        subst₂ (λ w w* → Fair (maps env) ρ w w* b u u*) (sym e) (sym (trans e* (lφ-ext (RC xo₁) c (ix 1 ∷ ls*))))
          (lane-see xo₁ yc tt (end-nl xo₁ yc lc) F (ix 1) [] (sub (readerR (RS* xo₁))) (proj₁ (lzs-sub (RC xo₁) c) ++ (ix 1 ∷ ls*)))

      -- An end's children, one seen from under another.
      end-sib : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → ∀ {i j} → ¬ i ≡ j → ∀ ls ls* zs zs*
              → Fair (maps env) ρ (c ⊕ˡ (ix i ∷ ls)) (lφ (RC xo) c ⊕ˡ (ix i ∷ ls*)) asRow ((c ⊕ [ ix j ]) ⊕ˡ zs) ((lφ (RC xo) c ⊕ [ ix j ]) ⊕ˡ zs*)
      end-sib {c = c} xo y ly {i} {j} ne ls ls* zs zs* =
        fair-ext {u = c ⊕ [ ix j ]} zs zs* (subst₂ (λ w v → Fair (maps env) ρ (c ⊕ˡ (ix i ∷ ls)) w asRow (c ⊕ [ ix j ]) v) (sym ei) (sym ej)
          (own-sib (Out.rest (LaneRec.lane R)) (rt-tab xo y) tt (end-nl xo y ly) j (sub r) (ws ++ (ix j ∷ [])) (ix i) ls (sub r) (ws ++ (ix i ∷ ls*))
            (subst₂ (λ v w → Twin (c ⊕ [ ix j ]) v (c ⊕ˡ (ix i ∷ ls)) w) ej ei
              (twin-ext [] [] ls ls* (sib-twin c (lφ R c) {j} {i} (λ e → ne (sym e)))))))
        where
          R = RC xo
          r = readerR (LaneRec.stE R)
          ws = proj₁ (lzs-sub R c)
          ei = lφ-ext R c (ix i ∷ ls*)
          ej = lφ-ext R c (ix j ∷ [])

      clear-map : ∀ {q a w w* v v*} (xo : oM q (out a)) → (∀ {b u u*} → Fair (maps env) ρ w w* b u u* → Fair (maps env) ρ v v* b u u*)
                → Clear xo w w* → Clear xo v v*
      clear-map xo to (mkClear L H) =
        mkClear ((λ zs zs* x u nl kk → to (proj₁ L zs zs* x u nl kk)) , (λ zs zs* x pu kk → to (proj₂ L zs zs* x pu kk)))
                (λ zs zs* y ly h → to (H zs zs* y ly h))

      -- A lane's rows and hand-offs, seen from under its handed-off end.
      behind-fair : ∀ {q a q′ a′} {xo : oM q (out a)} {xo′ : oM q′ (out a′)} → Behind xo xo′
                  → Clear xo′ (RS xo) (laneX (RS* xo))
      behind-fair {xo′ = xo′} (mkBehind c yc lc hc e ls* e*) =
        subst₂ (Clear xo′) (sym e) (sym e*) (mkClear
          ( (λ zs zs* x u nl kk → at₁ (proj₁ FL zs zs* x u nl (nc kk))) , (λ zs zs* x pu kk → at₁ (proj₂ FL zs zs* x pu (nc kk))) ) hs)
        where
          R′ = RC xo′
          W = lφ-ext R′ c (ix 1 ∷ ls*)
          at₁ : ∀ {b u u*} → Fair (maps env) ρ (c ⊕ [ ix 1 ]) (Rel.φ (Out.rel (LaneRec.lane R′)) c ⊕ˡ (sub (readerR (LaneRec.stE R′)) ∷ (proj₁ (lzs-sub R′ c) ++ (ix 1 ∷ ls*)))) b u u*
              → Fair (maps env) ρ (c ⊕ [ ix 1 ]) (lφ R′ c ⊕ˡ (ix 1 ∷ ls*)) b u u*
          at₁ {b} {u} {u*} = subst (λ w → Fair (maps env) ρ (c ⊕ [ ix 1 ]) w b u u*) (sym W)
          FL = RL′.fair-below R′ (rt-tab xo′ yc) tt (end-nl xo′ yc lc) (ix 1) [] (sub (readerR (LaneRec.stE R′))) (proj₁ (lzs-sub R′ c) ++ (ix 1 ∷ ls*))
          nc : ∀ {k} → LKeep xo′ k → ¬ k ≡ c
          nc kk refl = kk (rt-tab xo′ yc , hc)
          hs : ∀ {c′} zs zs* → RT xo′ c′ end → RS xo′ ≺ c′ → Hand c′
             → Fair (maps env) ρ (c ⊕ [ ix 1 ]) (lφ R′ c ⊕ˡ (ix 1 ∷ ls*)) asRow ((c′ ⊕ [ ix 0 ]) ⊕ˡ zs) ((lφ R′ c′ ⊕ [ ix 0 ]) ⊕ˡ zs*)
          hs {c′} zs zs* y ly h = dec (c′ ≟ᵖ c)
            (λ { refl → end-sib xo′ y ly {1} {0} (λ ()) [] ls* zs zs*})
            (λ ne → at₁ (subst (Fair (maps env) ρ _ _ asRow ((c′ ⊕ [ ix 0 ]) ⊕ˡ zs)) (sym (lφ-ext R′ c′ (ix 0 ∷ zs*)))
                      (proj₁ FL (ix 0 ∷ zs) (sub (readerR (LaneRec.stE R′)) ∷ (proj₁ (lzs-sub R′ c′) ++ (ix 0 ∷ zs*))) (rt-tab xo′ y) tt (end-nl xo′ y ly) ne)))

      under-fair : ∀ {q a q′ a′} {xo : oM q (out a)} {xo′ : oM q′ (out a′)} → Under xo xo′
                 → Clear xo′ (RS xo) (laneX (RS* xo))
      under-fair (under₁ B) = behind-fair B
      under-fair {xo′ = xo′} (under⁺ B U) = clear-map xo′ (λ F → behind-see B F) (under-fair U)

      -- A lane's rows lie past its subscription.
      past₀ : ∀ {q a k e} (xo : oM q (out a)) → RT xo k e → RS xo ≺ k
      past₀ xo y = world-after (InvAt.world I y′) (InvAt.real I y′)
        where
          I = tab-at n (f (LaneRec.a (RC xo))) (lw env) (LaneRec.adm (RC xo))
          y′ = rt-tab xo y

      -- A row's lane is a value's of the same source row.
      same-lane : ∀ {q a q′ a′ k e} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → q′ ≡ q → RT xo′ k e → RT xo k e × RS xo ≺ k
      same-lane {q} {a} {k = k} {e} xo xo′ refl y = at-a (o-func xo′ xo) xo′ y
        where
          at-a : ∀ {a₁} → a₁ ≡ a → (xo₁ : oM q (out a₁)) → RT xo₁ k e → RT xo k e × RS xo ≺ k
          at-a refl xo₁ y₁ = let z = rt-irr xo₁ xo y₁ in z , past₀ xo z

      -- What is another part's to the lane one is queued behind is to it.
      step-good : ∀ {q a q₁ a₁ w w*} {xo : oM q (out a)} {xo₁ : oM q₁ (out a₁)} → Behind xo xo₁
                → Good (maps env) ρ (RS xo₁) (laneX (RS* xo₁)) w w* → Good (maps env) ρ (RS xo) (laneX (RS* xo)) w w*
      step-good {w = w} {w*} {xo₁ = xo₁} B@(mkBehind c yc lc _ e ls* e*) G =
        good (behind-see B (there′ G))
          (subst₂ (Fair (maps env) ρ w w* asRow) (sym e) (sym (trans e* (lφ-ext (RC xo₁) c (ix 1 ∷ ls*))))
            (proj₁ (RL′.fair-apart (RC xo₁) G) (ix 1 ∷ []) (sub (readerR (RS* xo₁)) ∷ (proj₁ (lzs-sub (RC xo₁) c) ++ (ix 1 ∷ ls*)))
              (rt-tab xo₁ yc) tt (end-nl xo₁ yc lc) tt)) (beyond G)
