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
open import quickcheck.Tabled using (Table)
open import simultaneous.TableCorr using (Rel)
open import simultaneous.TableDen using (Admits; Aligned)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps; Out; RestAt)
open import simultaneous.TableFair using (LinkedOn)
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
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ ρι ρ* env p p* ad ad*

  module _ (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC)

    module Over (Ps : PlainSeating) where
      open PlainSeating Ps
      open SeatUnder.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Ps
      open SeatChain.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Ps
      open LaneCorr.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls using (lzs-sub)
      private module RL′ (L : LaneRec) = RestAt (Out.rest (LaneRec.lane L))

      -- What a lane's image adds to its record's: its reader's labels.
      tail* : LaneRec → Pos → List Label
      tail* R c = proj₁ (lzs-sub R c) ++ []

      img-ˡ : ∀ (R : LaneRec) c → lφ R c ≡ Rel.φ (Out.rel (LaneRec.lane R)) c ⊕ˡ (sub (readerR (LaneRec.stE R)) ∷ tail* R c)
      img-ˡ R c = lφ-ext R c []

      -- A pair another part's to a lane, against the lane's end.
      end-twin : ∀ {q a c u u*} (xo : oM q (out a)) → SFair xo asRow u u* → RT xo c end → Twin u u* c (lφ (RC xo) c)
      end-twin {c = c} {u} {u*} xo F y =
        subst (Twin u u* c) (sym (img-ˡ (RC xo) c))
          (twin-ext {u} {u*} {c} {Rel.φ (Out.rel (LaneRec.lane (RC xo))) c} [] [] [] (sub (readerR (LaneRec.stE (RC xo))) ∷ tail* (RC xo) c)
            (RL′.twin (RC xo) F (rt-tab xo y) tt (end-nl xo y (past₀ xo y))))

      -- A lane's end's image lies past its elaborated subscription.
      past-img : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → laneX (RS* xo) ≺ lφ (RC xo) c
      past-img {c = c} xo y =
        subst (laneX (RS* xo) ≺_) (sym (img-ˡ (RC xo) c))
          (≼-≺-≺ {laneX (RS* xo)} {φc} {φc ⊕ˡ (sub (readerR (LaneRec.stE (RC xo))) ∷ tail* (RC xo) c)}
            (Rel.after-φ (Out.rel (LaneRec.lane (RC xo))) (rt-tab xo y) tt (end-nl xo y (past₀ xo y)))
            (past-ˡ φc {sub (readerR (LaneRec.stE (RC xo)))} {tail* (RC xo) c}))
        where φc = Rel.φ (Out.rel (LaneRec.lane (RC xo))) c

      -- A lane queued under another's lies whole past that other's end.
      under-end : ∀ {q a q′ a′ d} {xo : oM q (out a)} {xo′ : oM q′ (out a′)} → Under xo xo′ → RT xo′ d end
                → d ≺ RS xo × lφ (RC xo′) d ≺ laneX (RS* xo)
      under-end {d = d} {xo} {xo′} (under₁ (mkBehind c y _ _ e ls* e*)) yd = at (end-one xo′ y yd)
        where
          at : c ≡ d → d ≺ RS xo × lφ (RC xo′) d ≺ laneX (RS* xo)
          at refl = subst (c ≺_) (sym e) (≺-ext c []) , subst (lφ (RC xo′) c ≺_) (sym e*) (past-ˡ (lφ (RC xo′) c) {ix 1} {ls*})
      under-end {d = d} {xo} {xo′} (under⁺ {xo₁ = xo₁} B U) yd =
        let (l , l*) = under-end U yd ; (m , m*) = behind-past B in
        ≺-trans {d} {RS xo₁} {RS xo} l m , ≺-trans {lφ (RC xo′) d} {laneX (RS* xo₁)} {laneX (RS* xo)} l* m*

      -- So its ends lie past that end.
      under-past : ∀ {q a q′ a′ c d} {xo : oM q (out a)} {xo′ : oM q′ (out a′)} → Under xo xo′ → RT xo c end → RT xo′ d end
                 → d ≺ c × lφ (RC xo′) d ≺ lφ (RC xo) c
      under-past {c = c} {d} {xo} {xo′} U yc yd =
        let (l , l*) = under-end U yd in
        ≺-trans {d} {RS xo} {c} l (past₀ xo yc) , ≺-trans {lφ (RC xo′) d} {laneX (RS* xo)} {lφ (RC xo) c} l* (past-img xo yc)

      -- Two proofs of one value, one image.
      img-same : ∀ {q a a′ c e} (xo : oM q (out a)) (xo′ : oM q (out a′)) → RT xo c e → RT xo′ c e → lφ (RC xo) c ≡ lφ (RC xo′) c
      img-same {c = c} xo xo′ y y′ =
        cong (λ R → lφ R c) (just-injective (trans (sym (lns-holder xo y (past₀ xo y))) (lns-holder xo′ y′ (past₀ xo′ y′))))

      module Points (chain : ∀ {q a} (xo : oM q (out a)) → Chain xo)
                    (hand-one : ∀ {q a q′ a′ q₁ a₁ c} {xo : oM q (out a)} {xo′ : oM q′ (out a′)} {xo₁ : oM q₁ (out a₁)}
                              → RT xo₁ c end → Hand c → RS xo ≡ c ⊕ [ ix 1 ] → RS xo′ ≡ c ⊕ [ ix 1 ] → q ≡ q′) where

        -- A value's marker against a lane's end.
        mark-twin : ∀ {b a₀ q a c} → oM b (out a₀) → (xo : oM q (out a)) → RT xo c end
                  → Twin (b ⊕ [ ix 0 ]) (val* b ⊕ [ ix 0 ]) c (lφ (RC xo) c)
        mark-twin x xo y = end-twin xo (SrcClear.marks (chain-src (chain xo)) [] [] x) y

        mark-end : ∀ {b a₀ q a c} → oM b (out a₀) → (xo : oM q (out a)) → RT xo c end → (b ≺ c ⇔ val* b ≺ lφ (RC xo) c)
        mark-end {b} {c = c} x xo y = row-lo {b} {val* b} {c} {lφ (RC xo) c} (mark-twin x xo y)

        end-mark : ∀ {b a₀ q a c} → oM b (out a₀) → (xo : oM q (out a)) → RT xo c end → (c ≺ b ⇔ lφ (RC xo) c ≺ val* b)
        end-mark {b} {c = c} x xo y = row-hi {b} {val* b} {c} {lφ (RC xo) c} (mark-twin x xo y)

        -- Two lanes' ends.
        end-end : ∀ {q a c q′ a′ d} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → RT xo c end → RT xo′ d end
                → (c ≺ d ⇔ lφ (RC xo) c ≺ lφ (RC xo′) d)
        end-end {q} {c = c} {q′} {d = d} xo xo′ y y′ = dec (q ≟ᵖ q′) one (λ ne → two (tri (chain xo) (chain xo′) ne))
          where
            open Chained chain (λ {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁} → hand-one {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁})
            c* = lφ (RC xo) c
            d* = lφ (RC xo′) d
            one : q ≡ q′ → (c ≺ d ⇔ c* ≺ d*)
            one refl = at (end-one xo y y₀)
              where
                y₀ = proj₁ (same-row xo′ xo y′ (past₀ xo′ y′))
                at : c ≡ d → (c ≺ d ⇔ c* ≺ d*)
                at refl = mk⇔ (λ l → ⊥-elim (≺-irrefl {c} l)) (λ l → ⊥-elim (≺-irrefl {d*} (subst (_≺ d*) (img-same xo xo′ y y′) l)))
            two : Tri xo xo′ → (c ≺ d ⇔ c* ≺ d*)
            two (inj₁ U) = let (l , l*) = under-past U y y′ in mk⇔ (λ h → ⊥-elim (≺-absurd {c} {d} h l)) (λ h → ⊥-elim (≺-absurd {c*} {d*} h l*))
            two (inj₂ (inj₁ U)) = let (l , l*) = under-past U y′ y in mk⇔ (λ _ → l*) (λ _ → l)
            two (inj₂ (inj₂ G)) = proj₁ (end-twin {u = c} {c*} xo′ F y′)
              where
                F : SFair xo′ asRow c c*
                F = subst (SFair xo′ asRow c) (sym (img-ˡ (RC xo) c))
                      (proj₁ (RL′.fair-apart (RC xo) G) [] (sub (readerR (LaneRec.stE (RC xo))) ∷ tail* (RC xo) c)
                        (rt-tab xo y) tt (end-nl xo y (past₀ xo y)) tt)
