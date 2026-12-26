{-# OPTIONS --safe --guardedness #-}

-- WHERE A CHAINED SEATING'S ENDS LIE, AND THEIR IMAGES: an end against a
-- value as its image against the value's (`mark-end`, `end-mark`), and two
-- lanes' ends as their images (`end-end`).  A value is read at its
-- marker, which every lane sees as another part's row; two lanes are one
-- queued under the other, its whole lane past that other's end, or each
-- another part's to the other.
module simultaneous.SeatPoints where

open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Sum using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (_≺_; out; end)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼)
open import denotation.Laws.Modulus using (≺-trans; ≺-≼-≺; ≼-≺-≺; ≺-ext; ≺-irrefl; ≺-absurd; ≼-split; ≼-or-≻)
open import denotation.Laws.BoundedInv using (first-child)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel)
open import simultaneous.TableDen using (Admits; Aligned)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps; Out; RestAt)
open import simultaneous.TableFair using (LinkedOn; lv-of)
open import simultaneous.TablePos using (asRow; Ren; _⊕ˡ_; Twin; twin-ext; twin-sym; ⊑-⊕ˡ)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.LaneEndSched using (laneX; readerR)
open import simultaneous.MergeCorr using (dec; module MergeCorr)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.MergeParts using (below-mark)
open import simultaneous.SeatUnder using (module SeatUnder)
open import simultaneous.SeatChain using (module SeatChain)

-- A row against a position off its first child: as the child.
child-lo : ∀ {b c} → ¬ c ⊑ (b ⊕ [ ix 0 ]) → b ≺ c → (b ⊕ [ ix 0 ]) ≺ c
child-lo {b} {c} n lt with ≼-or-≻ (b ⊕ [ ix 0 ]) c
... | inj₂ gt = ⊥-elim (first-child b {c} lt gt)
... | inj₁ le with ≼-split {b ⊕ [ ix 0 ]} {c} le
...   | inj₁ l    = l
...   | inj₂ refl = ⊥-elim (n (⊑-refl c))

child-hi : ∀ {b c} → ¬ c ⊑ (b ⊕ [ ix 0 ]) → c ≺ (b ⊕ [ ix 0 ]) → c ≺ b
child-hi {b} {c} n lt with below-mark {c} {b} lt
... | inj₁ l    = l
... | inj₂ refl = ⊥-elim (n ([ ix 0 ] , refl))

-- So a marker's place against a pair is its row's.
row-lo : ∀ {b b* c c*} → Twin (b ⊕ [ ix 0 ]) (b* ⊕ [ ix 0 ]) c c* → (b ≺ c ⇔ b* ≺ c*)
row-lo {b} {b*} {c} {c*} (o , _ , _ , n , _ , n*) =
  mk⇔ (λ h → ≺-trans {b*} {b* ⊕ [ ix 0 ]} {c*} (≺-ext b* []) (Equivalence.to o (child-lo {b} {c} n h)))
      (λ h → ≺-trans {b} {b ⊕ [ ix 0 ]} {c} (≺-ext b []) (Equivalence.from o (child-lo {b*} {c*} n* h)))

row-hi : ∀ {b b* c c*} → Twin (b ⊕ [ ix 0 ]) (b* ⊕ [ ix 0 ]) c c* → (c ≺ b ⇔ c* ≺ b*)
row-hi {b} {b*} {c} {c*} t@(_ , _ , _ , n , _ , n*) =
  mk⇔ (λ h → child-hi {b*} {c*} n* (Equivalence.to o (≺-trans {c} {b} {b ⊕ [ ix 0 ]} h (≺-ext b []))))
      (λ h → child-hi {b} {c} n (Equivalence.from o (≺-trans {c*} {b*} {b* ⊕ [ ix 0 ]} h (≺-ext b* []))))
  where o = proj₁ (twin-sym {b ⊕ [ ix 0 ]} {b* ⊕ [ ix 0 ]} {c} {c*} t)

-- A position before what lies under it.
past-ˡ : ∀ x {l ls} → x ≺ (x ⊕ˡ (l ∷ ls))
past-ˡ x {l} {ls} = ≺-≼-≺ {x} {x ⊕ [ l ]} {(x ⊕ [ l ]) ⊕ˡ ls} (≺-ext x []) (⊑-≼ (⊑-⊕ˡ (x ⊕ [ l ]) ls))

module SeatPoints {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module _ {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)

    module Over (Ps : PlainSeating) where
      open PlainSeating Ps
      open SeatUnder.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Ps
      open SeatChain.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Ps
      open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lzs-sub)
      private module RL′ {N} (L : LaneRec N) = RestAt (Out.rest (LaneRec.lane L))

      -- What a lane's image adds to its record's: its reader's labels.
      tail* : ∀ {N} → LaneRec N → Pos → List Label
      tail* R c = proj₁ (lzs-sub R c) ++ []

      img-ˡ : ∀ {N} (R : LaneRec N) c → lφ R c ≡ Rel.φ (Out.rel (LaneRec.lane R)) N c ⊕ˡ (sub (readerR (LaneRec.stE R)) ∷ tail* R c)
      img-ˡ R c = lφ-ext R c []

      -- A pair another part's to a lane, against the lane's end.
      end-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c u u*} (xo : oM N q (out a)) → SFair N xo asRow u u* → RT N xo c end → Twin u u* c (lφ (RC N xo) c)
      end-twin N {c = c} {u} {u*} xo F y =
        subst (Twin u u* c) (sym (img-ˡ (RC N xo) c))
          (twin-ext {u} {u*} {c} {Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N c} [] [] [] (sub (readerR (LaneRec.stE (RC N xo))) ∷ tail* (RC N xo) c)
            (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ F (rt-tab N xo y) tt (end-nl N xo y (past₀ N xo y))))

      -- A lane's end's image lies past its elaborated subscription.
      past-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → laneX (RS* N xo) ≺ lφ (RC N xo) c
      past-img N {c = c} xo y =
        subst (laneX (RS* N xo) ≺_) (sym (img-ˡ (RC N xo) c))
          (≼-≺-≺ {laneX (RS* N xo)} {φc} {φc ⊕ˡ (sub (readerR (LaneRec.stE (RC N xo))) ∷ tail* (RC N xo) c)}
            (Rel.after-φ (Out.rel (LaneRec.lane (RC N xo))) ⦃ rc-ok N xo ⦄ (rt-tab N xo y) tt (end-nl N xo y (past₀ N xo y)))
            (past-ˡ φc {sub (readerR (LaneRec.stE (RC N xo)))} {tail* (RC N xo) c}))
        where φc = Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N c

      -- A lane queued under another's lies whole past that other's end.
      under-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ d} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} → Under N xo xo′ → RT N xo′ d end
                → d ≺ RS N xo × lφ (RC N xo′) d ≺ laneX (RS* N xo)
      under-end N {d = d} {xo} {xo′} (under₁ (mkBehind c y _ _ e ls* e*)) yd = at (end-one N xo′ y yd)
        where
          at : c ≡ d → d ≺ RS N xo × lφ (RC N xo′) d ≺ laneX (RS* N xo)
          at refl = subst (c ≺_) (sym e) (≺-ext c []) , subst (lφ (RC N xo′) c ≺_) (sym e*) (past-ˡ (lφ (RC N xo′) c) {ix 1} {ls*})
      under-end N {d = d} {xo} {xo′} (under⁺ {xo₁ = xo₁} B U) yd =
        let (l , l*) = under-end N U yd ; (m , m*) = behind-past N B in
        ≺-trans {d} {RS N xo₁} {RS N xo} l m , ≺-trans {lφ (RC N xo′) d} {laneX (RS* N xo₁)} {laneX (RS* N xo)} l* m*

      -- So its ends lie past that end.
      under-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ c d} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} → Under N xo xo′ → RT N xo c end → RT N xo′ d end
                 → d ≺ c × lφ (RC N xo′) d ≺ lφ (RC N xo) c
      under-past N {c = c} {d} {xo} {xo′} U yc yd =
        let (l , l*) = under-end N U yd in
        ≺-trans {d} {RS N xo} {c} l (past₀ N xo yc) , ≺-trans {lφ (RC N xo′) d} {laneX (RS* N xo)} {lφ (RC N xo) c} l* (past-img N xo yc)

      -- Two proofs of one value, one image.
      img-same : ∀ N {q a a′ c e} (xo : oM N q (out a)) (xo′ : oM N q (out a′)) → RT N xo c e → RT N xo′ c e → lφ (RC N xo) c ≡ lφ (RC N xo′) c
      img-same N {c = c} xo xo′ y y′ =
        cong (λ R → lφ R c) (just-injective (trans (sym (lns-holder N xo y (past₀ N xo y))) (lns-holder N xo′ y′ (past₀ N xo′ y′))))

      module Points (chain : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → Chain N xo)
                    (hand-one : ∀ N {q a q′ a′ q₁ a₁ c} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} {xo₁ : oM N q₁ (out a₁)}
                              → RT N xo₁ c end → Hand N c → RS N xo ≡ c ⊕ [ ix 1 ] → RS N xo′ ≡ c ⊕ [ ix 1 ] → q ≡ q′) where

        -- A value's marker against a lane's end.
        mark-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {b a₀ q a c} → oM N b (out a₀) → (xo : oM N q (out a)) → RT N xo c end
                  → Twin (b ⊕ [ ix 0 ]) (val* N b ⊕ [ ix 0 ]) c (lφ (RC N xo) c)
        mark-twin N x xo y = end-twin N xo (SrcClear.marks (chain-src N (chain N xo)) [] [] x) y

        mark-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {b a₀ q a c} → oM N b (out a₀) → (xo : oM N q (out a)) → RT N xo c end → (b ≺ c ⇔ val* N b ≺ lφ (RC N xo) c)
        mark-end N {b} {c = c} x xo y = row-lo {b} {val* N b} {c} {lφ (RC N xo) c} (mark-twin N x xo y)

        end-mark : ∀ N ⦃ _ : OkAt Sp N ⦄ {b a₀ q a c} → oM N b (out a₀) → (xo : oM N q (out a)) → RT N xo c end → (c ≺ b ⇔ lφ (RC N xo) c ≺ val* N b)
        end-mark N {b} {c = c} x xo y = row-hi {b} {val* N b} {c} {lφ (RC N xo) c} (mark-twin N x xo y)

        -- Two lanes' ends.
        end-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c q′ a′ d} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → RT N xo c end → RT N xo′ d end
                → (c ≺ d ⇔ lφ (RC N xo) c ≺ lφ (RC N xo′) d)
        end-end N {q} {c = c} {q′} {d = d} xo xo′ y y′ = dec (q ≟ᵖ q′) one (λ ne → two (tri N (chain N xo) (chain N xo′) ne))
          where
            open Chained chain (λ N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁} → hand-one N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁})
            c* = lφ (RC N xo) c
            d* = lφ (RC N xo′) d
            one : q ≡ q′ → (c ≺ d ⇔ c* ≺ d*)
            one refl = at (end-one N xo y y₀)
              where
                y₀ = proj₁ (same-row N xo′ xo y′ (past₀ N xo′ y′))
                at : c ≡ d → (c ≺ d ⇔ c* ≺ d*)
                at refl = mk⇔ (λ l → ⊥-elim (≺-irrefl {c} l)) (λ l → ⊥-elim (≺-irrefl {d*} (subst (_≺ d*) (img-same N xo xo′ y y′) l)))
            two : Tri N xo xo′ → (c ≺ d ⇔ c* ≺ d*)
            two (inj₁ U) = let (l , l*) = under-past N U y y′ in mk⇔ (λ h → ⊥-elim (≺-absurd {c} {d} h l)) (λ h → ⊥-elim (≺-absurd {c*} {d*} h l*))
            two (inj₂ (inj₁ U)) = let (l , l*) = under-past N U y′ y in mk⇔ (λ _ → l*) (λ _ → l)
            two (inj₂ (inj₂ G)) = proj₁ (end-twin N {u = c} {c*} xo′ F y′)
              where
                F : SFair N xo′ asRow c c*
                F = subst (SFair N xo′ asRow c) (sym (img-ˡ (RC N xo) c))
                      (proj₁ (RL′.fair-apart (RC N xo) N ⦃ rc-ok N xo ⦄ G) [] (sub (readerR (LaneRec.stE (RC N xo))) ∷ tail* (RC N xo) c)
                        (rt-tab N xo y) tt (end-nl N xo y (past₀ N xo y)) tt)
