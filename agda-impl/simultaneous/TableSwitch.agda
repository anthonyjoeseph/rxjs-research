{-# OPTIONS --guardedness #-}

-- THE SWITCH'S CORE: its joiner and hangs, for `simultaneous.TableJoin`.
module simultaneous.TableSwitch where

open import Data.Bool using (T)
open import Data.List using ([_]; _∷_)
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Function using (_⇔_; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (Dec; yes)

open import Tree using (Obs; switchᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (pin; _≼_; _≺_; out; Superseded; Unpinned; EmissionSet)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl)
open import adequacy.SubOne using (below-or-under)
open import simultaneous.HorizonJoin using (module JoinJ)
open import simultaneous.CutParts using (sw-tr→; sw-tr←)
open import simultaneous.LaneEndSched using (laneX)
open import denotation.Laws.Modulus using (≺-≼-≺; ≺-trans; ≺-irrefl; ≺→≼; ≼-split; AgreeTo; upto)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.Readings using (instantOf)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.MergeCorr using (dec; done-dec; sup?)
open import simultaneous.InsideInst using (sw-inst-in; left-inst)
open import simultaneous.TableCorr using (OkAt; Corr)
open import simultaneous.TableKit using (TR; Got) renaming (M to Matches)
open import simultaneous.TablePos using (asRow; Ren; Ahead)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn; lv-of; Fair)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*)

open import Relation.Nullary using (¬_)
import denotation.EmissionSet as ES
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeSeats using (module MergeSeats)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.JoinMerge using (module JoinMerge)
open import simultaneous.JoinSettle using (module JoinSettle)
open import simultaneous.JoinGenJoin using (module JoinGenJoin)
open import simultaneous.JoinPlain using (module JoinPlain)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; each; laneˢ; laneSrc; closer; combined; trackers)

module Switching {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  ----------------------------------------------------------------------
  -- THE SWITCH: every value's lane subscribed under its row, its rows
  -- shown only before the next value's row; its correspondence is the
  -- merge's assembly over every lane, a lane cut off where the next
  -- value arrives (`MergeCorr.Joiners.Joiner`).
  module SwitchTab {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    open Parts Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)
    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lane-corr)

    module B = MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk

    SOff SOff* : ℕ → Pos → Pos → Set
    SOff  N = Superseded (B.oM N)
    SOff* N = Superseded (B.oM* N)

    module SJ  = JoinJ B.oM B.LM (λ _ _ → ⊤) SOff
    module SJ* = JoinJ B.oM* B.LM* (λ _ _ → ⊤) SOff*

    -- The switch's end decided on both sides: which values are
    -- superseded before a row is.
    sw-done? : ∀ N c → Dec (SJ.J.Done N c)
    sw-done? N c = done-dec (λ _ → ⊤) (λ q → SOff N q c) (λ _ → yes tt) (λ q → sup? (listC (3 + N) n s (ρ N) p) q c)
                     (listC (3 + N) n s (ρ N) p) (λ a q → listC (3 + N) n (f a) (ρ N) q) c

    sw-done*? : ∀ N c → Dec (SJ*.J.Done N c)
    sw-done*? N c = done-dec (λ _ → ⊤) (λ q → SOff* N q c) (λ _ → yes tt) (λ q → sup? (listC (3 + N) n eachS (ρ*c N) c₁) q c)
                      (listC (3 + N) n eachS (ρ*c N) c₁) (λ a q → listC (3 + N) n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) (ρ*c N) q) c

    module PO = MergeSeats.PartsOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk

    -- A value superseded before a row is so in the elaboration before the
    -- row's image, or any row every value orders against as its image
    -- does: the superseding value's image supersedes it there.
    sw-off→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c m} → (∀ {q′ a′} → B.oM N q′ (out a′) → (q′ ≺ c ⇔ B.val* N q′ ≺ m))
            → B.oM N q (out a) → SOff N q c → SOff* N (B.val* N q) m
    sw-off→ N vo xo (q′ , a′ , x′ , lt , lt′) =
      B.val* N q′ , a′ , B.each-row x′ , Equivalence.to (PO.val≺ N xo x′) lt , Equivalence.to (vo x′) lt′

    sw-off← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c m} → (∀ {q′ a′} → B.oM N q′ (out a′) → (q′ ≺ c ⇔ B.val* N q′ ≺ m))
            → B.oM N q (out a) → SOff* N (B.val* N q) m → SOff N q c
    sw-off← N {q} {c = c} {m} vo xo (_ , _ , x* , lt , lt′) = sb (B.mg-val← N x*) lt lt′
      where
        sb : ∀ {q*} → (Σ Pos λ q′ → Σ A λ a′ → B.oM N q′ (out a′) × q* ≡ B.val* N q′) → B.val* N q ≺ q* → q* ≺ m → SOff N q c
        sb (q′ , a′ , x′ , refl) lt₁ lt₂ = q′ , a′ , x′ , Equivalence.from (PO.val≺ N xo x′) lt₁ , Equivalence.from (vo x′) lt₂

    -- A lane's shown row uncut exactly where its image is: a later value
    -- lies before the row exactly where its image lies before the row's
    -- (`row>`).
    sw-img-on : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : B.oM N q (out a)) → B.LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ B.RL (B.RC N xo) k
              → ¬ SOff N q k → ¬ SOff* N (B.val* N q) (B.lφ (B.RC N xo) k)
    sw-img-on N {q} {k = k} xo y _ un nl nc (_ , _ , x* , l₁ , l₂) = sb (B.mg-val← N x*) l₁ l₂
      where
        sb : ∀ {q*} → (Σ Pos λ q′ → Σ A λ a′ → B.oM N q′ (out a′) × q* ≡ B.val* N q′) → B.val* N q ≺ q* → q* ≺ B.lφ (B.RC N xo) k → ⊥
        sb (q′ , a′ , x′ , refl) m₁ m₂ = nc (q′ , a′ , x′ , sql , Equivalence.from (PO.row> N xo y un nl x′ sne) m₂)
          where
            sql = Equivalence.from (PO.val≺ N xo x′) m₁
            sne : ¬ q′ ≡ q
            sne refl = ≺-irrefl {q} sql

    sw-on← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e m} (xo : B.oM N q (out a)) → B.LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ B.RL (B.RC N xo) k
           → B.lφ (B.RC N xo) k ≼ m → ¬ SOff* N (B.val* N q) m → ¬ SOff N q k
    sw-on← N {q} {k = k} {m = m} xo y _ un nl le nc* (q′ , a′ , x′ , sql , sqk) =
      nc* (B.val* N q′ , a′ , B.each-row x′ , Equivalence.to (PO.val≺ N xo x′) sql
          , ≺-≼-≺ {B.val* N q′} {B.lφ (B.RC N xo) k} {m} (Equivalence.to (PO.row> N xo y un nl x′ sne) sqk) le)
      where
        sne : ¬ q′ ≡ q
        sne refl = ≺-irrefl {q} sql

    -- A lane's put uncut where its row is: a later value's image before
    -- the put lies at or before the lane's own put, so the value before
    -- the row (`val-ahead`).
    sw-put-on : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e l} (xo : B.oM N q (out a)) → B.LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k
              → ¬ SOff N q k → B.lPut (B.RC N xo) k l → ¬ SOff* N (B.val* N q) l
    sw-put-on N {q} {k = k} {l = l} xo y _ nc ((l′ , P′ , _ , fm , _) , _) (_ , _ , x* , l₁ , l₂) = sb (B.mg-val← N x*) l₁ l₂
      where
        sa′ : ∀ {z x} → ¬ l′ ⊑ z → z ≺ (l′ ⊕ [ x ]) → z ≼ l′
        sa′ {z} {x} nu h = [ (λ le → le) , (λ { (l″ , ls , eq) → ⊥-elim (nu (l″ ∷ ls , eq)) }) ]′ (below-or-under z l′ x h)

        su : ∀ {z} → ¬ l′ ⊑ z → z ≺ l → z ≼ l′
        su {z} nu lt = [ (λ e → sa′ nu (subst (z ≺_) e lt)) , (λ e → sa′ nu (subst (z ≺_) e lt)) ]′ fm

        sb : ∀ {q*} → (Σ Pos λ q′ → Σ A λ a′ → B.oM N q′ (out a′) × q* ≡ B.val* N q′) → B.val* N q ≺ q* → q* ≺ l → ⊥
        sb (q′ , a′ , x′ , refl) m₁ m₂ = nc (q′ , a′ , x′ , sql , sqk)
          where
            sql = Equivalence.from (PO.val≺ N xo x′) m₁
            sne : ¬ q′ ≡ q
            sne refl = ≺-irrefl {q} sql
            sah : Ahead k l′ q′ (B.val* N q′)
            sah = PO.val-ahead N xo y P′ x′ sne
            snk : ¬ k ≺ q′
            snk kq = su (proj₁ (proj₂ sah)) m₂ (Equivalence.to (proj₁ sah) kq)
            sqk : q′ ≺ k
            sqk = [ (λ lt → lt) , (λ { refl → ⊥-elim (proj₂ (proj₂ (proj₂ sah)) (⊑-refl q′)) }) ]′ (≼-split {q′} {k} snk)

    -- A PIN KEPT INSIDE ITS CONNECT (`Joining.left`): its lane uncut, or
    -- cut by a value past the connect and before the pin, so of the pin's
    -- instant; alike in the elaboration, by the value's image.
    sw-left-on : ∀ N {q a k r} → B.oM N q (out a) → B.LM a (q ⊕ [ ix 1 ]) N k (pin r) → T (inside r k) → ¬ SOff N q r
               → ¬ SOff N q k ⊎ (Σ Pos λ q′ → Σ A λ a′ → B.oM N q′ (out a′) × q′ ≺ k × instantOf q′ ≡ instantOf k)
    sw-left-on N {q} {k = k} {r} _ _ ins nr = dec (sup? (listC (3 + N) n s (ρ N) p) q k) sl inj₁
      where
        sl : SOff N q k → ¬ SOff N q k ⊎ (Σ Pos λ q′ → Σ A λ a′ → B.oM N q′ (out a′) × q′ ≺ k × instantOf q′ ≡ instantOf k)
        sl (q′ , a′ , x′ , l₁ , l₂) = inj₂ (q′ , a′ , x′ , l₂ , left-inst {r} {q′} {k} ins (λ l → nr (q′ , a′ , x′ , l₁ , l)) l₂)

    sw-left-on* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a* m r} → B.oM* N q* (out a*) → B.LnM* N q* a* m (pin r) → T (inside r m) → ¬ SOff* N q* r
                → ¬ SOff* N q* m ⊎ (Σ Pos λ q′ → Σ A λ a′ → B.oM N q′ (out a′) × instantOf (B.val* N q′) ≡ instantOf m)
    sw-left-on* N {q*} {m = m} {r} _ _ ins nr = dec (sup? (listC (3 + N) n eachS (ρ*c N) c₁) q* m) sl* inj₁
      where
        sv : ∀ {v} → (Σ Pos λ q′ → Σ A λ a′ → B.oM N q′ (out a′) × v ≡ B.val* N q′) → instantOf v ≡ instantOf m
           → Σ Pos λ q′ → Σ A λ a′ → B.oM N q′ (out a′) × instantOf (B.val* N q′) ≡ instantOf m
        sv (q′ , a′ , x′ , refl) ie = q′ , a′ , x′ , ie

        sl* : SOff* N q* m → ¬ SOff* N q* m ⊎ (Σ Pos λ q′ → Σ A λ a′ → B.oM N q′ (out a′) × instantOf (B.val* N q′) ≡ instantOf m)
        sl* (v , a′ , x′ , l₁ , l₂) = inj₂ (sv (B.mg-val← N x′) (left-inst {r} {v} {m} ins (λ l → nr (v , a′ , x′ , l₁ , l)) l₂))

    -- A PIN KEPT INSIDE ITS CONNECT, ITS ELABORATED CONNECT UNCUT: a later
    -- value is fair to the lane (`PO.val-fair-lane`), so the lane's pin
    -- bounds it: imaged before the elaborated connect, it lies before the
    -- connect, where the lane is uncut.
    sw-left-pin* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a r p′} (xo : B.oM N q (out a)) → ¬ SOff N q r
                 → (∀ {u u*} → Fair (maps env) ρ N (LaneRec.st (B.RC N xo)) (laneX (LaneRec.stE (B.RC N xo))) asRow u u* → u* ≺ p′ → u ≺ r)
                 → ¬ SOff* N (B.val* N q) p′
    sw-left-pin* N {q} {a} {r} {p′} xo nr fc (v , _ , x* , l₁ , l₂) = sv (B.mg-val← N x*) l₁ l₂
      where
        sv : (Σ Pos λ q′ → Σ A λ a′ → B.oM N q′ (out a′) × v ≡ B.val* N q′) → B.val* N q ≺ v → v ≺ p′ → ⊥
        sv (q′ , a′ , x′ , refl) m₁ m₂ = nr (q′ , a′ , x′ , sql , fc (PO.val-fair-lane N xo x′ (λ { refl → ≺-irrefl {q} sql })) m₂)
          where
            sql : q ≺ q′
            sql = Equivalence.from (PO.val≺ N xo x′) m₁

    -- A LANE'S LEADING ROW, ITS INSTANT'S ROW UNCUT IN THE ELABORATION:
    -- uncut, or cut by a value whose image the elaborated row lies at or
    -- before, so of its instant.
    sw-lead-on : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e m} (xo : B.oM N q (out a)) → B.LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ B.RL (B.RC N xo) k
               → Corr.Leads (lane-corr (B.RC N xo) ⦃ LaneRec.ok (B.RC N xo) ⦄) k → instantOf (B.lφ (B.RC N xo) k) ≡ instantOf m → ¬ SOff* N (B.val* N q) m
               → ¬ SOff N q k ⊎ (Σ Pos λ q′ → Σ A λ a′ → B.oM N q′ (out a′) × instantOf (B.val* N q′) ≡ instantOf m)
    sw-lead-on N {q} {k = k} {m = m} xo y _ un nl _ ie nc* = dec (sup? (listC (3 + N) n s (ρ N) p) q k) (λ o → inj₂ (sw-sup-in o)) inj₁
      where
        sw-sup-in : SOff N q k → Σ Pos λ q′ → Σ A λ a′ → B.oM N q′ (out a′) × instantOf (B.val* N q′) ≡ instantOf m
        sw-sup-in (q′ , a′ , x′ , sql , sqk) =
          q′ , a′ , x′ , sw-inst-in {m} {B.val* N q′} {B.lφ (B.RC N xo) k} (sym ie)
                           (λ vm → nc* (B.val* N q′ , a′ , B.each-row x′ , Equivalence.to (PO.val≺ N xo x′) sql , vm))
                           (Equivalence.to (PO.row> N xo y un nl x′ (λ { refl → ≺-irrefl {q} sql })) sqk)

    swJ : B.Joiner
    swJ = record
      { op = switchᶠ ; Runs = λ _ _ → ⊤ ; Off = SOff ; Runs* = λ _ _ → ⊤ ; Off* = SOff*
      ; tr→ = λ {N} x → sw-tr→ n f s uρ p {N} x
      ; tr← = λ {N} j → sw-tr← n f s uρ p {N} j
      ; tr*→ = λ {N} y → sw-tr→ n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} y
      ; tr*← = λ {N} j → sw-tr← n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} j
      ; done? = sw-done? ; done*? = sw-done*? ; runs→ = λ _ _ _ → tt ; runs← = λ _ _ _ → tt
      ; off-up = λ { _ {_} {k} {k′} (q′ , a′ , x , l₁ , l₂) le → q′ , a′ , x , l₁ , ≺-≼-≺ {q′} {k} {k′} l₂ le }
      ; left-on = sw-left-on ; left-on* = sw-left-on* ; left-pin* = λ N xo _ _ _ _ nr fc → sw-left-pin* N xo nr fc
      ; img-on = λ N xo _ → sw-img-on N xo ; put-on = λ N xo _ → sw-put-on N xo
      ; on← = λ N xo _ → sw-on← N xo ; seat-runs = λ { _ _ _ _ _ () } ; lead-on = λ N xo _ → sw-lead-on N xo }

    -- The switch's end, at its outer's end and at a lane's, the image's.
    module SD = MergeSeats.PartsOrd.DoneBy n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk swJ (λ N {q} {a} {c} vo → sw-off→ N {q} {a} {c} vo) (λ N {q} {a} {c} vo → sw-off← N {q} {a} {c} vo)

    -- Two cuts agreeing up to a row supersede a value before it alike.
    sup-agree : ∀ {X : Set} {o o′ : EmissionSet X} {z q} → AgreeTo z o o′ → (Superseded o q z → Superseded o′ q z) × (Superseded o′ q z → Superseded o q z)
    sup-agree oa = (λ { (q′ , a′ , x , l₁ , l₂) → q′ , a′ , proj₁ (upto oa {q′} {out a′} (≺→≼ {q′} l₂)) x , l₁ , l₂ })
                 , (λ { (q′ , a′ , x , l₁ , l₂) → q′ , a′ , proj₂ (upto oa {q′} {out a′} (≺→≼ {q′} l₂)) x , l₁ , l₂ })

    swH : JoinMerge.Base.Hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk swJ
    swH = record
      { bd→ = λ N b → b ; bd← = λ N b → b ; bd*→ = λ N b → b ; bd*← = λ N b → b
      ; off*-up = λ { _ {_} {k} {k′} (q′ , a′ , x , l₁ , l₂) lt → q′ , a′ , x , l₁ , ≺-trans {q′} {k} {k′} l₂ lt }
      ; cut→ = λ N xo bt nj nj* → JoinMerge.Base.sup→ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk swJ N xo bt nj nj*
      ; cut← = λ N xo bt nj nj* → JoinMerge.Base.sup← n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk swJ N xo bt nj nj*
      ; done-src = λ N {c} → SD.done-src N {c}
      ; done-lane = λ N {q} {a} {c} → MergeSeats.PartsOrd.DoneBy.done-lane n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk swJ (λ N {q} {a} {c} vo → sw-off→ N {q} {a} {c} vo) (λ N {q} {a} {c} vo → sw-off← N {q} {a} {c} vo) N {q} {a} {c} }

    -- WHAT THE SWITCH OWES ACROSS CUTS, whatever its hangs: every lane
    -- runs, cut off where the next value arrives (`Superseding`).
    owes : ∀ (H : JoinMerge.Base.Hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk swJ) → JoinSettle.Plain.Owes n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk swJ
    owes H = record
      { runs-agree* = λ _ _ _ → (λ _ → tt) , (λ _ → tt)
      ; cuts-agree* = λ oa _ → sup-agree oa
      ; cuts-agree = λ oa _ → proj₁ (sup-agree oa)
      ; off? = λ N q k → sup? (listC (3 + N) n s (ρ N) p) q k
      ; kept-pull = λ le xo′ y′ ly _ nr _ ck pl cl →
          JoinSettle.Plain.On.Superseding.kept-pull n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk swJ H (λ _ _ → tt) (λ _ _ → tt) (λ c → c) (λ c → c) (λ c → c) le xo′ y′ ly nr ck pl cl }

    -- Over abstract hangs: the concrete ones exhaust the heap.
    switch-by = λ (H : JoinMerge.Base.Hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk swJ) → JoinPlain.PlainBy.joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk swJ H (owes H)
      (λ N xo y ly h nc → JoinSettle.Plain.On.Superseding.off-back n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk swJ H (λ _ _ → tt) (λ _ _ → tt) (λ c → c) (λ c → c) (λ c → c) N xo y h nc)

  switch-joined : ∀ {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
               → JoinGenJoin.Joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad* switchᶠ Sp
  switch-joined Os Ls Lc al lk = SwitchTab.switch-by Os Ls Lc al lk (SwitchTab.swH Os Ls Lc al lk)
