{-# OPTIONS --guardedness #-}

-- A JOINER'S HANGS, GIVEN WHAT IT OWES (`JoinHang.Base.Hangs`): its
-- parts' pairs joined, its rows settling as its parts' do, and the
-- relation the two give.
module simultaneous.JoinHangBy where

open import Data.Bool using (T; true; false; if_then_else_)
open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Nat using (ℕ; _+_; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong; cong₂)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; pin; _≼_; _≺_; Ev; out; skip; end; module Joining)
open import simultaneous.LaneEndSched using (laneX; readerR)
open import simultaneous.MergeEach using (out-agree; end-agree)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-≼; InvAt; inside-⊑)
open import denotation.Laws.Modulus using (≼-trans; ≼-refl; ≺→≼; AgreeTo; upto)
open import denotation.Laws.Count using (⊑?)
open import simultaneous.Horizon using (module Cuts)
open import simultaneous.HorizonTree using (Cut; bd)
open import simultaneous.HorizonJoin using (module JoinBd)
open JoinBd using (outerB; laneB; laneH)
open import simultaneous.TreeBounded using (tree-bounded)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; nl-ev; Across; off*-mark; Stable; steady-of; across-of; rel-pull; rel-put-pull;
  Same)
open import simultaneous.TableKit using (TR; Got; ends) renaming (M to Matches)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut; module SubX)
open import simultaneous.TableEnv using (LinkedOn; Ren; Tab; got-ok; pin-ok; after-ok; pin-after-ok; Aligned; EnvR; maps; lw; lw*;
  Admits; tab-at; admits-row; SameBd; Out; _⊕ˡ_; RestAt; ⊑-⊕ˡ)
open import Function using (Equivalence; _⇔_)
open import simultaneous.MergeCorr using (dec)
open JoinBd using (outerB; laneB; laneH)


open import Relation.Nullary using (¬_; Dec) renaming (yes to yesᵈ; no to noᵈ)
import denotation.EmissionSet as ES
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.TableFlat using (module Flat; unpin-pin←)
open import simultaneous.ShareBd using (module ShareBd)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; each; laneˢ; laneSrc; closer; combined; trackers)
open import simultaneous.JoinHang using (ord-off; module JoinHang)

module JoinHangBy {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open ShareBd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (share-bd→; share-bd←)

  ----------------------------------------------------------------------
  -- A JOINER'S HANGS, given what it owes.
  module HangBy {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                (J : MergeCorr.Joiners.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) where
    open JoinHang.Base n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J

    -- Its debts are typed by the names just opened: typed by the module they
    -- come from, every field is compared with its own copy.
    module _ (H : Hangs) where
      open Hangs H
      open Fields (λ N {c} → done-src N {c}) (λ N {q} {a} {c} → done-lane N {q} {a} {c}) using (j-corr)

      -- THE JOINER'S PAIR, its pairs carrying whatever its parts' carry
      -- to: the merge's pair, over its own rows, at the tree's boundaries.
      mg-bcorrX : ∀ N ⦃ _ : OkAt Sp N ⦄ {ℓ} (JX : Pos → Pos → Set ℓ) → (∀ {z z*} → OX N z z* → JX z z*)
                → (∀ {q a z z*} → oM N q (out a) → LX N q a z z* → JX z z*)
                → Inter.BCorrX (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N)) (jbd op N) (jbd* op N) JX
      mg-bcorrX N JX xO xL =
        SubX.restrict {Row = Own (TR (Pd op N)) (Late′ N)} {Row′ = JP.JRow N} {φ = φ′ N} {Puts = OwnPut (TR (Pd op N)) (Put′ N)} {Puts′ = JP.JPut N}
                     {Bd = JP.JBd N} {Bd* = JP.JBd* N} row put (bd→ N) (bd← N) (bd*→ N) (bd*← N)
        (MP.CX.corrX JX xO xL)
        where
          module MP = JP.Pair N (OX N) (λ {q} {a} _ → LX N q a) (mg-outer-bcorr N) (mg-val→ N) (mg-val← N)
              (λ x r → subst (Runs* N) (sym (φo-val N x)) (runs→ N x r)) (λ x r* → runs← N x (subst (Runs* N) (φo-val N x) r*))
              (mg-o-func N) (mg-lane-bcorr N)
              (mg-φ-outer N) (mg-φ-val N) (λ _ _ → refl) (λ ()) (λ ()) (mg-nl-out N) (λ l → l) (λ _ _ l → l)
              (λ j pl → [ inj₁ , (λ s → inj₂ (inj₁ s)) ]′ (mg-put-split N j pl)) (mg-img-val N) (λ _ _ ()) (λ _ _ _ _ ()) (λ _ _ ())
              (λ b₀ → mg-gap (outerB b₀)) (λ b₀ → mg-gap* (outerB b₀)) (λ b₀ → mg-held (outerB b₀)) (λ b₀ → mg-held* (outerB b₀))
              (λ x b₀ → mg-gap (mg-laneB x b₀)) (λ x b₀ → mg-gap* (mg-laneB* x b₀))
              (λ x b₀ → mg-held (laneH x tt b₀ (λ ()))) (λ x b₀ → mg-held* (laneH x tt b₀ (λ ())))
              (λ {q} {a} x b₀ → Cuts.Bounded.held-in (tree-bounded true n (f a) ρ uρ (lw env) (q ⊕ [ ix 1 ]) (admits-row n s uρ (lw env) ad x)) b₀)
              (λ {q} {a} x b₀ → Cuts.Bounded.held-in (tree-bounded false n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c uρ*c Dc (q ⊕ [ ix 1 ]) (admits-row n eachS uρ*c Dc ad₁ x)) b₀)
              (cut→ N) (cut← N) (λ {q} {k} {k′} c lt → off-up N c (≺→≼ {k} {k′} lt)) (off*-up N)
              (mg-outer-lane N) (mg-outer-lane-put N) (mg-outer-lane-put← N) (mg-lane-outer N) (mg-lane-outer-put N) (mg-lane-outer-put← N)
              (mg-lane-lane N) (mg-lane-lane-put N) (mg-lane-lane-put← N)
          row : ∀ {k} → Own (TR (Pd op N)) (Late′ N) k → JP.JRow N k
          row (e , x , un , nl) = inj₁ (e , j→ x , un , nl)

          put : ∀ {k l} → OwnPut (TR (Pd op N)) (Put′ N) k l → JP.JPut N k l
          put ((e , x) , pl) = inj₁ ((e , j→ x) , pl)

      mg-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N)) (jbd op N) (jbd* op N)
      mg-bcorr N = Inter.forget (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N)) (jbd op N) (jbd* op N)
                     (mg-bcorrX N (λ _ _ → ⊤) (λ _ → tt) (λ _ _ → tt))

      -- THE MERGE'S ROWS SETTLE AS ITS PARTS' DO.  A row whose image lies
      -- before a shallower cut's elaborated hangs is the shallower cut's,
      -- alike: a marker or an outer row by the source's record
      -- (`rel-pull`), its image through the shared hot settled with it
      -- (`src-at-same`); a lane's row by its value's, then by its lane's
      -- (`lane-row-pull`); a completion as every part's completion
      -- (`done*-agree`).  A placed row likewise.  With one cut's
      -- pair that gives the merge's hangs across cuts (`across-of`).
      src-cl : ∀ {N z} ⦃ _ : OkAt Sp N ⦄ → CQ N z → Cuts.Clear (λ M → Cut n s* ρ*s sp* M) (Rel.Bd* (Out.rel Os)) N z
      src-cl {N} cl bd = cl (bd*→ N (outerB (mg-each-bd← N (SameBd.to (Out.bd-pin* Os) bd))))

      src-at-same : ∀ {N N′ l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → Cuts.Clear (λ M → Cut n s* ρ*s sp* M) (Rel.Bd* (Out.rel Os)) N l → srcAt N l ≡ srcAt N′ l
      src-at-same {N} {N′} {l} le cl =
        cong (λ c → if c then (l ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else l ⊕ [ sub c₁ ])
          (out-agree (Tab n s* ρ*s sp* N) (Tab n s* ρ*s sp* N′) (λ {e} y → proj₁ (upto ag {l} {e} (≼-refl {l})) y)
                     (λ {e} y → proj₂ (upto ag {l} {e} (≼-refl {l})) y))
        where ag = Cuts.Bounded.fwd (Rel.bounded* (Out.rel Os)) {N} {l} cl le

      src-⊑-val : ∀ N q → RS.φ N q ⊑ val* N q
      src-⊑-val N q = ⊑-⊕ˡ (RS.φ N q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])

      mark-⊑ : ∀ N {q a} → oM N q (out a) → RS.φ N q ⊑ φ′ N (q ⊕ [ ix 0 ])
      mark-⊑ N {q} xo = subst (RS.φ N q ⊑_) (sym (mg-φ-mark N xo)) (⊑-trans (src-⊑-val N q) (⊑-snoc⁺ (val* N q)))

      src-⊑ : ∀ N {k e} → oM N k e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → RS.φ N k ⊑ φ′ N k
      src-⊑ N {k} x ne u = subst (RS.φ N k ⊑_) (sym (trans (mg-φ-src N x ne u) (srcAt-ˡ N (RS.φ N k)))) (⊑-⊕ˡ (RS.φ N k) (srcZs N (RS.φ N k)))

      val-⊑-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → RS.φ N q ⊑ laneX (st* N q)
      val-⊑-lane N {q} xo = ⊑-trans (src-⊑-val N q) (val*-⊑-lane N xo)

      lane-⊑ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ Late′ N k
             → RS.φ N q ≼ φ′ N k
      lane-⊑ N {q} {k = k} xo y ly un nl =
        ≼-trans {RS.φ N q} {laneX (st* N q)} {φ′ N k}
          (⊑-≼ (val-⊑-lane N xo))
          (subst (laneX (st* N q) ≼_) (sym (trans (lane-φ xo y ly) (lφ-ˡ (RC N xo) k)))
             (≼-trans {laneX (st* N q)} {φL k} {φL k ⊕ˡ lZs (RC N xo) k} (Rel.after-φ RL′ ⦃ rc-ok N xo ⦄ y un (lane-nl xo y ly nl)) (⊑-≼ (⊑-⊕ˡ (φL k) (lZs (RC N xo) k)))))
        where
          RL′ = Out.rel (LaneRec.lane (RC N xo))
          φL = Rel.φ RL′ N

      src-φ-same : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → oM N k e → oM N′ k e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → RS.φ N k ≡ RS.φ N′ k
                 → CQ N (φ′ N′ k) → φ′ N k ≡ φ′ N′ k
      src-φ-same {N} {N′} {k} le x x′ ne u eq cl* =
        trans (mg-φ-src N x ne u) (trans (cong (srcAt N) eq)
          (trans (src-at-same {l = RS.φ N′ k} le (src-cl {z = RS.φ N′ k} (clear-≼ (RS.φ N′ k) (φ′ N′ k) (⊑-≼ (src-⊑ N′ x′ ne u)) cl*))) (sym (mg-φ-src N′ x′ ne u))))

      src-pull : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → oM N′ k e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → ¬ Late′ N′ k → CQ N (φ′ N′ k)
               → oM N k e × ¬ Late′ N k × φ′ N k ≡ φ′ N′ k
      src-pull {N′ = N′} {k} le x′ ne u nl cl* =
        let (x , nlo , eq , _) = rel-pull (Out.rel Os) le x′ u (λ l → nl (src-late← x′ l)) (src-cl {z = RS.φ N′ k} (clear-≼ (RS.φ N′ k) (φ′ N′ k) (⊑-≼ (src-⊑ N′ x′ ne u)) cl*))
        in x , (λ l → nlo (src-late→ x l)) , src-φ-same le x x′ ne u eq cl*

      -- A lane's end is tested alike in a shallower cut its lane's row
      -- settles in.
      end-same : ∀ {N N′ q a k} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo′ : oM N′ q (out a))
               → Cuts.Clear (λ M → TR (Tab n (f a) ρ (q ⊕ [ ix 1 ]) M)) (Rel.Bd (Out.rel (LaneRec.lane (RC N′ xo′)))) N k
               → endAt (Tab n (f a) ρ (q ⊕ [ ix 1 ]) N) k ≡ endAt (Tab n (f a) ρ (q ⊕ [ ix 1 ]) N′) k
      end-same {N} {N′} {q} {a} {k} le xo′ clk =
        end-agree (Tab n (f a) ρ (q ⊕ [ ix 1 ]) N) (Tab n (f a) ρ (q ⊕ [ ix 1 ]) N′)
          (proj₁ (upto ag {k} {end} (≼-refl {k}))) (proj₂ (upto ag {k} {end} (≼-refl {k})))
        where
          ag : AgreeTo k (LM a (q ⊕ [ ix 1 ]) N) (LM a (q ⊕ [ ix 1 ]) N′)
          ag = Cuts.Bounded.fwd (Rel.bounded (Out.rel (LaneRec.lane (RC N′ xo′)))) {N} {k} clk le

      -- A lane's placed row settles where its placement does: its value
      -- before the placement, which lies in its elaborated lane, settles
      -- (`rel-pull`); the lane's row settles by its lane's record
      -- (`rel-put-pull`), placed alike in the shallower cut's lane
      -- (`mg-lane-same`).
      lane-put-pull : ∀ {N N′ q a k e₀ l m} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo′ : oM N′ q (out a)) → LM a (q ⊕ [ ix 1 ]) N′ k e₀ → (q ⊕ [ ix 1 ]) ≺ k
                    → Runs N′ q → ¬ Off N′ q m → m ≼ k → ¬ Off N′ q k → Put′ N′ k l → CQ N l
                    → Σ (oM N q (out a)) λ xo → LM a (q ⊕ [ ix 1 ]) N k e₀ × Put′ N k l × Runs N q × ¬ Off N q m
      lane-put-pull {N} {N′} {q} {a} {k} {e₀} {l} {m} le xo′ y′ ly rn′ nc′ mk nck pl cl* = xo , y , lane-put← xo y ly lp , proj₁ ls , proj₁ (proj₂ ls)
        where
          lp′ = lane-put→ xo′ y′ ly pl
          l′ : Pos
          l′ = proj₁ (proj₁ lp′)
          P′ = proj₁ (proj₂ (proj₁ lp′))
          bnd : laneX (st* N′ q) ≼ l′
          bnd = proj₁ (proj₂ (proj₂ (proj₁ lp′)))
          fm = proj₁ (proj₂ (proj₂ (proj₂ (proj₁ lp′))))
          rw = proj₂ (proj₂ (proj₂ (proj₂ (proj₁ lp′))))
          step : ∀ {x} → l ≡ l′ ⊕ [ x ] → l′ ≼ l
          step e = subst (l′ ≼_) (sym e) (⊑-≼ (⊑-snoc⁺ l′))
          up≼ : ∀ {u} → (l ≡ l′ ⊕ [ sub (readerR u) ] ⊎ l ≡ l′ ⊕ [ ix 0 ]) → l′ ≼ l
          up≼ (inj₁ e) = step e
          up≼ (inj₂ e) = step e
          cl′ : CQ N l′
          cl′ = clear-≼ l′ l (up≼ fm) cl*
          hq : RS.φ N′ q ≼ l′
          hq = ≼-trans {RS.φ N′ q} {laneX (st* N′ q)} {l′} (⊑-≼ (val-⊑-lane N′ xo′)) bnd
          pr = rel-pull (Out.rel Os) le xo′ tt (nl-ev (RS.corr N′) xo′ (λ ())) (src-cl {z = RS.φ N′ q} (clear-≼ (RS.φ N′ q) l′ hq cl′))
          xo : oM N q (out a)
          xo = proj₁ pr
          st≡ : st* N q ≡ st* N′ q
          st≡ = trans (bdl*-sv N xo) (trans (cong (λ w → (w ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ ix 1 ]) (proj₁ (proj₂ (proj₂ pr)))) (sym (bdl*-sv N′ xo′)))
          ne′ = proj₁ (proj₂ lp′)
          sp′ = proj₂ (proj₂ lp′)
          ls = lane-clear le xo xo′ st≡ y′ ly rn′ nc′ mk nck (inj₂ P′) bnd cl′
          lc = proj₂ (proj₂ ls)
          pp = rel-put-pull (Out.rel (LaneRec.lane (RC N′ xo′))) ⦃ rc-ok< xo′ xo st≡ ⦄ ⦃ rc-ok N′ xo′ ⦄ le y′ P′ lc
          y : LM a (q ⊕ [ ix 1 ]) N k e₀
          y = proj₁ pp
          up : ∀ {e} → LM a (q ⊕ [ ix 1 ]) N k e → LM a (q ⊕ [ ix 1 ]) N′ k e
          up x = subst (LM a (q ⊕ [ ix 1 ]) N′ k) (sym (InvAt.func (tab-at n (f a) uρ (lw env) (LaneRec.adm (RC N xo)) N) x y)) y′
          lp : lPut (RC N xo) k l
          lp = (l′ , Same.put→ (mg-lane-same xo xo′ st≡ N k) (proj₁ (proj₂ pp))
                   , subst (λ u → laneX u ≼ l′ × (l ≡ l′ ⊕ [ sub (readerR u) ] ⊎ l ≡ l′ ⊕ [ ix 0 ]) × Σ _ λ e* → TR (tabE a u N) l′ e* × (l ≡ l′ ⊕ [ sub (readerR u) ] → ¬ e* ≡ end)
                                × (∀ {r} → LM a (q ⊕ [ ix 1 ]) N k (pin r) → Σ Pos λ p′ → e* ≡ pin p′ × l ≡ l′ ⊕ [ ix 0 ])) (sym st≡)
                       (bnd , fm , proj₁ rw , proj₂ (upto (Cuts.Bounded.fwd (Rel.bounded* (Out.rel (LaneRec.lane (RC N′ xo′)))) {N} {l′} lc le)
                                                     {l′} {proj₁ rw} (≼-refl {l′})) (proj₁ (proj₂ rw)) , proj₁ (proj₂ (proj₂ rw))
                       , λ x → proj₂ (proj₂ (proj₂ rw)) (up x)))
             , trans (end-same le xo′ (proj₂ (proj₂ pp))) ne′
             , λ x → sp′ (up x)

      -- No lane's end is placed.
      end-put : ∀ {N q a c l} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N c end → (q ⊕ [ ix 1 ]) ≺ c → Put′ N c l → ⊥
      end-put {N} xo y ly pl = subst T (trans (sym (endAt-I (LaneRec.tab (RC N xo)) y)) (proj₁ (proj₂ (lane-put→ xo y ly pl)))) tt

      -- A lane's row settles where its value has: by its lane's record
      -- (`rel-pull`), the shallower cut's lane being the same lane's
      -- (`mg-lane-same`), its end tested alike.
      lane-row-pull : ∀ {N N′ q a k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a)) → RS.φ N q ≡ RS.φ N′ q
                    → LM a (q ⊕ [ ix 1 ]) N′ k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ RL (RC N′ xo′) k → Runs N′ q → ¬ Off N′ q k
                    → CQ N (lφ (RC N′ xo′) k)
                    → LM a (q ⊕ [ ix 1 ]) N k e × ¬ RL (RC N xo) k × lφ (RC N xo) k ≡ lφ (RC N′ xo′) k × Runs N q × ¬ Off N q k
      lane-row-pull {N} {N′} {q} {a} {k} {e} le xo xo′ eq y′ ly un nl′ rn′ nc′ cl* =
        proj₁ pr , Same.nl→ sm (proj₁ (proj₂ pr)) ,
        trans (lφ-ˡ (RC N xo) k) (trans (cong₂ _⊕ˡ_ (trans (sym (Same.φ≡ sm)) (proj₁ (proj₂ (proj₂ pr)))) zs≡) (sym (lφ-ˡ (RC N′ xo′) k)))
        , proj₁ ls , proj₁ (proj₂ ls)
        where
          R′ = Out.rel (LaneRec.lane (RC N′ xo′))
          st≡ : st* N q ≡ st* N′ q
          st≡ = trans (bdl*-sv N xo) (trans (cong (λ w → (w ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ ix 1 ]) eq) (sym (bdl*-sv N′ xo′)))
          φ⊑ : Rel.φ R′ N′ k ⊑ lφ (RC N′ xo′) k
          φ⊑ = subst (Rel.φ R′ N′ k ⊑_) (sym (lφ-ˡ (RC N′ xo′) k)) (⊑-⊕ˡ (Rel.φ R′ N′ k) (lZs (RC N′ xo′) k))
          ls = lane-clear le xo xo′ st≡ y′ ly rn′ nc′ (≼-refl {k}) nc′ (inj₁ (refl , un , nl′)) (Rel.after-φ R′ ⦃ rc-ok N′ xo′ ⦄ y′ un nl′)
                 (clear-≼ (Rel.φ R′ N′ k) (lφ (RC N′ xo′) k) (⊑-≼ φ⊑) cl*)
          pr = rel-pull R′ ⦃ rc-ok< xo′ xo st≡ ⦄ ⦃ rc-ok N′ xo′ ⦄ le y′ un nl′ (proj₂ (proj₂ ls))
          sm = mg-lane-same xo xo′ st≡ N k
          zs≡ : lZs (RC N xo) k ≡ lZs (RC N′ xo′) k
          zs≡ = cong₂ (λ b r → if b then sub (readerR r) ∷ ix 1 ∷ ix 0 ∷ last ∷ [] else sub (readerR r) ∷ []) (end-same le xo′ (proj₂ (proj₂ (proj₂ pr)))) st≡

      -- A completion settles as its image's does.
      done-via : ∀ {N N′ c z z′} → N ≤ N′ → (MJ.J.Done N c ⇔ MJ*.J.Done N z) → (MJ.J.Done N′ c ⇔ MJ*.J.Done N′ z′) → z ≡ z′ → CQ N z′
               → (MJ.J.Done N′ c → MJ.J.Done N c) × (MJ.J.Done N c → MJ.J.Done N′ c)
      done-via le e e′ refl cl =
        (λ d′ → Equivalence.from e (proj₂ (done*-agree le cl) (Equivalence.to e′ d′)))
        , (λ d → Equivalence.from e′ (proj₁ (done*-agree le cl) (Equivalence.to e d)))

      done-o : ∀ {N N′ c} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → oM N c end → oM N′ c end → φ′ N c ≡ φ′ N′ c → CQ N (φ′ N′ c)
             → (MJ.J.Done N′ c → MJ.J.Done N c) × (MJ.J.Done N c → MJ.J.Done N′ c)
      done-o {N} {N′} le x x′ eq cl* =
        done-via le (done-src N x) (done-src N′ x′)
          (trans (sym (mg-φ-src N x (λ ()) tt)) (trans eq (mg-φ-src N′ x′ (λ ()) tt)))
          (subst (CQ N) (mg-φ-src N′ x′ (λ ()) tt) cl*)

      done-l : ∀ {N N′ q a c} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a)) (y : LM a (q ⊕ [ ix 1 ]) N c end) (y′ : LM a (q ⊕ [ ix 1 ]) N′ c end)
             → (ly : (q ⊕ [ ix 1 ]) ≺ c) → φ′ N c ≡ φ′ N′ c → CQ N (φ′ N′ c)
             → (MJ.J.Done N′ c → MJ.J.Done N c) × (MJ.J.Done N c → MJ.J.Done N′ c)
      done-l {N} {N′} le xo xo′ y y′ ly eq cl* =
        done-via le (done-lane N xo y ly) (done-lane N′ xo′ y′ ly)
          (trans (sym (lane-φ xo y ly)) (trans eq (lane-φ xo′ y′ ly)))
          (subst (CQ N) (lane-φ xo′ y′ ly) cl*)

      lane-pull : ∀ {N N′ q a k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo′ : oM N′ q (out a)) → LM a (q ⊕ [ ix 1 ]) N′ k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e
                → ¬ Late′ N′ k → Runs N′ q → ¬ Off N′ q k → CQ N (φ′ N′ k)
                → Σ (oM N q (out a)) λ xo → LM a (q ⊕ [ ix 1 ]) N k e × ¬ Late′ N k × φ′ N k ≡ φ′ N′ k × Runs N q × ¬ Off N q k
      lane-pull {N} {N′} {q} {a} {k} {e} le xo′ y′ ly un nl rn′ nc′ cl* =
        xo , y , (λ l → nlL (lane-late→ xo y ly l)) , trans (lane-φ xo y ly) (trans eqL (sym (lane-φ xo′ y′ ly))) , proj₁ rn-nc , proj₂ rn-nc
        where
          pr = rel-pull (Out.rel Os) le xo′ tt (nl-ev (RS.corr N′) xo′ (λ ())) (src-cl {z = RS.φ N′ q} (clear-≼ (RS.φ N′ q) (φ′ N′ k) (lane-⊑ N′ xo′ y′ ly un nl) cl*))
          xo : oM N q (out a)
          xo = proj₁ pr
          eq : RS.φ N q ≡ RS.φ N′ q
          eq = proj₁ (proj₂ (proj₂ pr))
          lr = lane-row-pull le xo xo′ eq y′ ly un (lane-nl xo′ y′ ly nl) rn′ nc′ (subst (CQ N) (lane-φ xo′ y′ ly) cl*)
          y : LM a (q ⊕ [ ix 1 ]) N k e
          y = proj₁ lr
          nlL : ¬ RL (RC N xo) k
          nlL = proj₁ (proj₂ lr)
          eqL : lφ (RC N xo) k ≡ lφ (RC N′ xo′) k
          eqL = proj₁ (proj₂ (proj₂ lr))
          rn-nc : Runs N q × ¬ Off N q k
          rn-nc = proj₂ (proj₂ (proj₂ lr))

      pull-j : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → MJ.Jc N′ k e → Unpinned e → ¬ Late′ N′ k → CQ N (φ′ N′ k)
             → TR ((Pd op) N) k e × ¬ Late′ N k × φ′ N k ≡ φ′ N′ k
      pull-j {N} {N′} le (Joining.val {q} xo′) _ nl cl* =
        let (xo , _ , eq , _) = rel-pull (Out.rel Os) le xo′ tt (nl-ev (RS.corr N′) xo′ (λ ())) (src-cl {z = RS.φ N′ q} (clear-≼ (RS.φ N′ q) (φ′ N′ (q ⊕ [ ix 0 ])) (⊑-≼ (mark-⊑ N′ xo′)) cl*))
        in j← (Joining.val xo) tt , mark-late xo
         , trans (mg-φ-mark N xo) (trans (cong (λ z → (z ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ ix 0 ]) eq) (sym (mg-φ-mark N′ xo′)))
      pull-j le (Joining.step x′) un nl cl* =
        let (x , nl₀ , eq) = src-pull le x′ (λ ()) un nl cl* in j← (Joining.step x) un , nl₀ , eq
      pull-j le (Joining.opin _) () _ _
      pull-j le (Joining.oend x′ d′) un nl cl* =
        let (x , nl₀ , eq) = src-pull le x′ (λ ()) un nl cl*
        in j← (Joining.oend x (proj₁ (done-o le x x′ eq cl*) d′)) un , nl₀ , eq
      pull-j le (Joining.opass x′ nd′) un nl cl* =
        let (x , nl₀ , eq) = src-pull le x′ (λ ()) tt nl cl*
        in j← (Joining.opass x (λ d → nd′ (proj₂ (done-o le x x′ eq cl*) d))) un , nl₀ , eq
      pull-j le (Joining.lane xo′ rn′ (y′ , ly) nc′ w) un nl cl* =
        let (xo , y , nl₀ , eq , rn , nc) = lane-pull le xo′ y′ ly un nl rn′ nc′ cl* in j← (Joining.lane xo rn (y , ly) nc w) un , nl₀ , eq
      pull-j le (Joining.lend xo′ rn′ (y′ , ly) nc′ _ d′) un nl cl* =
        let (xo , y , nl₀ , eq , rn , nc) = lane-pull le xo′ y′ ly un nl rn′ nc′ cl*
        in j← (Joining.lend xo rn (y , ly) nc (λ ()) (proj₁ (done-l le xo xo′ y y′ ly eq cl*) d′)) un , nl₀ , eq
      pull-j le (Joining.lpass xo′ rn′ (y′ , ly) nc′ _ nd′) un nl cl* =
        let (xo , y , nl₀ , eq , rn , nc) = lane-pull le xo′ y′ ly tt nl rn′ nc′ cl*
        in j← (Joining.lpass xo rn (y , ly) nc (λ ()) (λ d → nd′ (proj₂ (done-l le xo xo′ y y′ ly eq cl*) d))) un , nl₀ , eq
      pull-j le (Joining.left _ _ _ _ _) () _ _
      pull-j le (Joining.hand _ _ _ _ ()) _ _ _
      pull-j le (Joining.run () _) _ _ _
      pull-j le (Joining.rend () _ _) _ _ _
      pull-j le (Joining.rpass () _ _) _ _ _
      pull-j le (Joining.rhand () _) _ _ _

      end-skip : ∀ {X : Set} → _≡_ {A = Ev X} end skip → ⊥
      end-skip ()

      -- A cut lane's pinned row before its cut is the joiner's.
      left-row : ∀ {N q a k r} (xo : oM N q (out a)) → Runs N q → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k → ¬ Off N q r
               → T (inside r k) → TR ((Pd op) N) k (pin r)
      left-row {N} xo rn y ly nc ins =
        unpin-pin← (srcPins N) (P op N) (tr← (Joining.left xo rn (y , ly) nc ins))
          (λ m → held-apart xo y ly (inj₁ (_ , proj₂ (src-pk→ m) , (λ ()))))

      put-j : ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → MJ.Jc N′ k e → TR ((Pd op) N′) k e → Put′ N′ k l → CQ N l
            → Σ (Ev B) (λ e′ → TR ((Pd op) N) k e′) × Put′ N k l
      put-j {N′ = N′} le (Joining.val xo′) _ pl _ = ⊥-elim (RS.flat xo′ (proj₁ (proj₂ (outer-put N′ (inj₂ (_ , _ , xo′ , refl)) pl))))
      put-j {N} {N′} {k} {l = l} le (Joining.step x′) _ pl cl* =
        let (l′ , x₁ , pu , eq , (e′ , r′)) = src-put N′ x′ pl
            clr = src-cl {z = l′} (clear-≼ l′ l (⊑-≼ (subst (l′ ⊑_) (sym (trans eq (srcAt-ˡ N′ l′))) (⊑-⊕ˡ l′ (srcZs N′ l′)))) cl*)
            (x , pu₀ , _) = rel-put-pull (Out.rel Os) le x₁ pu clr
            r = proj₂ (upto (Cuts.Bounded.fwd (Rel.bounded* (Out.rel Os)) {N} {l′} clr le) {l′} {e′} (≼-refl {l′})) r′
        in (skip , j← (Joining.step x) tt) , subst (Put′ N k) (trans (src-at-same {l = l′} le clr) (sym eq)) (src-put← x pu₀ r)
      put-j le (Joining.opin x′) x _ _ = ⊥-elim (no-opin x x′)
      put-j {N′ = N′} le (Joining.oend x′ _) _ pl _ = ⊥-elim (end-skip (RS.func x′ (proj₁ (proj₂ (src-put N′ x′ pl)))))
      put-j {N′ = N′} le (Joining.opass x′ _) _ pl _ = ⊥-elim (end-skip (RS.func x′ (proj₁ (proj₂ (src-put N′ x′ pl)))))
      put-j {k = k} le (Joining.lane xo′ rn′ (y′ , ly) nc′ w) _ pl cl* =
        let (xo , y , pu , rn , nc) = lane-put-pull le xo′ y′ ly rn′ nc′ (≼-refl {k}) nc′ pl cl* in (_ , lane-row xo rn y ly nc w) , pu
      put-j le (Joining.lend xo′ _ (y′ , ly) _ _ _) _ pl _ = ⊥-elim (end-put xo′ y′ ly pl)
      put-j le (Joining.lpass xo′ _ (y′ , ly) _ _ _) _ pl _ = ⊥-elim (end-put xo′ y′ ly pl)
      put-j {N} {N′} {k} {l = l} le (Joining.left {q = q} {r = r} xo′ rn′ (y′ , ly) nc′ ins) _ pl cl* = row (off? N′ q k)
        where
          row : Dec (Off N′ q k) → Σ (Ev B) (λ e′ → TR ((Pd op) N) k e′) × Put′ N k l
          row (noᵈ nck) = let (xo , y , pu , rn , nc) = lane-put-pull le xo′ y′ ly rn′ nc′ (⊑-≼ (inside-⊑ r k ins)) nck pl cl* in (_ , left-row xo rn y ly nc ins) , pu
          row (yesᵈ ck) = let (xo , y , pu , rn , nc) = left-cut le xo′ y′ ly rn′ nc′ ins ck pl cl* in (_ , left-row xo rn y ly nc ins) , pu
      put-j le (Joining.hand _ _ _ _ ()) _ _ _
      put-j le (Joining.run () _) _ _ _
      put-j le (Joining.rend () _ _) _ _ _
      put-j le (Joining.rpass () _ _) _ _ _
      put-j le (Joining.rhand () _) _ _ _

      stable : Stable Sp (λ N → TR ((Pd op) N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ (jbd op) (jbd* op)
      stable = record
        { pull     = λ le x un nl cl* → pull-j le (j→ x) un nl cl*
        ; put-pull = λ le x pl cl* → put-j le (j→ x) x pl cl* }

      mg-across : Across Sp (λ N → TR ((Pd op) N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ (jbd op) (jbd* op)
      mg-across = across-of mg-bcorr stable

      mg-got : ∀ N → Got ((Pd op) N)
      mg-got N = pd-got op N

      mg-pin-in : ∀ {N l r} → TR ((Pd op) N) l (pin r) → T (inside r l)
      mg-pin-in {N} = pd-pin-in {op} {N}

      mg-after : ∀ {N k e} → TR ((Pd op) N) k e → p ≼ k
      mg-after {N} = pd-after {op} {N}

      mg-got* : ∀ N → Got (Q′ N)
      mg-got* N = got-ok (3 + N) n (core op) {ρ*c N} (uρ*c N) c₁

      mg-pin-in* : ∀ {N l r} → TR (Q′ N) l (pin r) → T (inside r l)
      mg-pin-in* {N} = pin-ok (3 + N) n (core op) {ρ*c N} c₁

      mg-after* : ∀ {N l e} → TR (Q′ N) l e → c₁ ≼ l
      mg-after* {N} = after-ok (3 + N) n (core op) {ρ*c N} c₁

      mg-pin-after* : ∀ {N l r} → TR (Q′ N) l (pin r) → c₁ ≼ r
      mg-pin-after* {N} = pin-after-ok (3 + N) n (core op) {ρ*c N} c₁

      -- A PUT SKIP'S IMAGE lies over no boundary of the elaborated merge:
      -- an outer row's is the source's, below it; past that, a boundary's
      -- partner pair is ordered apart from every pair fair to its lane,
      -- which another part's rows are, and a lane's own pair keeps its
      -- rows' images off its mark (`LOrd`).
      mg-put-off* : ∀ {N y l b g} ⦃ _ : OkAt Sp N ⦄ → TR ((Pd op) N) y skip → ¬ Late′ N y → Put′ N y l → jbd* op N b g → ¬ φ′ N y ⊑ b
      mg-put-off* {N} {y} x nl pl b₀ = go (part (j→ x)) (bd*← N b₀)
        where
          lane-pair : ∀ {q* a* b g} → oM* N q* (out a*) → BdLM* N q* a* b g
                    → (∀ {q a} → oM N q (out a) → ∀ {b′} → LOrd N q a b′ b → ⊥) → ⊥
          lane-pair {q*} {a*} {b} {g} x* bl k = pick (mg-val← N x*)
            where
              pick : (Σ Pos λ q → Σ A λ a → oM N q (out a) × q* ≡ φo N q) → ⊥
              pick (q , a , xo , e) =
                k xo (LX.l-ord (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (Inter.BCorrX.from (mg-lane-bcorr N xo (subst (λ v → oM* N v (out a*)) e x*))
                                                                                    (subst (λ v → BdLM* N v a* b g) e bl)))))))))

          outer : ∀ {e₀ b g} → oM N y e₀ → (∀ {a} → ¬ e₀ ≡ out a) → Unpinned e₀ → JP.JBd* N b g → ¬ φ′ N y ⊑ b
          outer {e₀} {b} {g} x₀ ne u₀ bd h = on bd
            where
              nlo = λ l → nl (src-late← x₀ l)
              zs = φo-ˡ N x₀ u₀
              φ≡ : φ′ N y ≡ Rel.φ (Out.rel Os) N y ⊕ˡ proj₁ zs
              φ≡ = trans (mg-φ-outer N x₀ ne) (proj₂ zs)
              lane : ∀ {q* a*} → oM* N q* (out a*) → BdLM* N q* a* b g → ⊥
              lane x* bl = lane-pair x* bl λ {q} {a} xo lo →
                ord-off {true} (proj₁ lo {true} (proj₁ (below N xo) [] (proj₁ zs) x₀ u₀ nlo (λ e → ne (Rel.func (Out.rel Os) x₀ (subst (λ w → oM N w (out a)) (sym e) xo)))))
                  (subst (_⊑ _) φ≡ h)
              on : JP.JBd* N b g → ⊥
              on (outerB b₁)      = off*-mark (Out.rel Os) (e₀ , x₀ , u₀ , nlo) (_ , _ , SameBd.from (Out.bd-pin* Os) (mg-each-bd→ N b₁) , inj₁ refl)
                                      (⊑-trans (src-⊑ N x₀ ne u₀) h)
              on (laneB x* _ bl _) = lane x* bl
              on (laneH x* _ bl _) = lane x* bl

          inlane : ∀ {q a e₀ b g} → oM N q (out a) → LM a (q ⊕ [ ix 1 ]) N y e₀ → (q ⊕ [ ix 1 ]) ≺ y → (¬ e₀ ≡ end → e₀ ≡ skip)
                 → JP.JBd* N b g → ¬ φ′ N y ⊑ b
          inlane {q} {a} {b = b} {g} xo ly lq ee bd h = on bd
            where
              un = unp₀ ee tt
              nlL = lane-nl xo ly lq nl
              lane : ∀ {q* a*} → oM* N q* (out a*) → BdLM* N q* a* b g → ⊥
              lane x* bl = lane-pair x* bl λ {q′} {a′} xo′ lo → dec (q′ ≟ᵖ q)
                (λ { refl → proj₂ (proj₂ lo) (subst (λ v → LM v (q ⊕ [ ix 1 ]) N y _) (mg-o-func N xo xo′) ly) lq un nl h })
                (λ ne → ord-off {true} (proj₁ lo {true} (lane-fair N xo′ xo (λ e → ne (sym e)) ly lq un nlL)) h)
              on : JP.JBd* N b g → ⊥
              on (outerB b₁) =
                let fb = Inter.BCorrX.from (mg-outer-bcorr N) b₁
                    ofx = OX.o-fair (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ fb)))))) xo
                in dec (⊑? (proj₁ fb) (q ⊕ [ ix 1 ]))
                     (λ u → ⊑-≼ h (proj₁ (proj₂ ofx u) ly lq un nl))
                     (λ nu → proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (twin-lane N xo ly lq (RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄
                        (proj₁ ofx nu) ly un nlL)))))) h)
              on (laneB x* _ bl _) = lane x* bl
              on (laneH x* _ bl _) = lane x* bl

          go : ∀ {b g} → Part N y skip → JP.JBd* N b g → ¬ φ′ N y ⊑ b
          go (pmark xo)          _  = ⊥-elim (RO.flat xo (proj₁ (proj₂ (outer-put N (inj₂ (_ , _ , xo , refl)) pl))))
            where module RO = Rel (Out.rel Os)
          go (psrc x₀ ne up)     bd = outer x₀ ne (up tt) bd
          go (plane xo ly lq ee _) bd = inlane xo ly lq ee bd
          go (phand _ _ _ _ _ ()) bd

      rel : Rel Sp (Pd op) Q′ p c₁
      rel = record
        { φ = φ′ ; Put = Put′ ; Late = Late′ ; corr = j-corr ; bk = bk′ ; in-bk = mg-in-bk ; pb-few = pb-few′
        ; func = pd-func {op} ; func* = core-func {op} ; flat = pd-flat {op} ; flat* = core-flat {op}
        ; pin-in = mg-pin-in ; pin-in* = mg-pin-in* ; got = mg-got ; got* = mg-got*
        ; after = mg-after ; after* = mg-after* ; after-φ = mg-after-φ ; pin-after* = mg-pin-after*
        ; Bd = jbd op ; Bd* = jbd* op ; bounded = jbounded op ; bounded* = jbounded* op ; bcorr = mg-bcorr ; across = mg-across ; steady = steady-of stable ; skip-off* = mg-put-off* }

