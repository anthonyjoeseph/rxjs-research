{-# OPTIONS --guardedness #-}

-- THE SWITCH'S CORE: its joiner and hangs, for `simultaneous.TableJoin`.
module simultaneous.TableSwitch where

open import Data.Bool using (T; true)
open import Data.List using ([]; [_]; _∷_)
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Nat using (ℕ; _≤_; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Function using (_⇔_; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (Dec; yes)
open import Relation.Nullary.Decidable.Core using (T?)
open import simultaneous.Instants using (_≺ⁱ_; ≺-instant; instant-≺)
open import denotation.Position using (_≟ⁱ_)

open import Tree using (Obs; switchᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; inside; _⊕_; _<ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (pin; skip; _≼_; _≺_; out; Superseded; Unpinned; module Joining)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊕-injˡ)
open import adequacy.SubOne using (below-or-under)
open import simultaneous.HorizonJoin using (module JoinBd; module JoinJ)
open import simultaneous.CutParts using (sw-tr→; sw-tr←)
open import simultaneous.LaneEndSched using (laneX)
open import denotation.Laws.Modulus using (≺-≼-≺; ≺-trans; ≺-irrefl; ≺-absurd; ≺→≼; ≼-split; ≺-ext; upto)
open import simultaneous.HorizonCorr using (ix0-first)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.Readings using (instantOf)
open JoinBd using (outerB; laneB; laneH)
open import simultaneous.Horizon using (free; held)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.MergeCorr using (dec; done-dec; sup?)
open import simultaneous.MergeOrd using (inside-inst)
open import simultaneous.TableMerge using (module MergeTab)
open import simultaneous.TableCorr using (OkAt; Corr)
open import simultaneous.TableKit using (TR; Got) renaming (M to Matches)
open import simultaneous.TableEnv using (Ren; LinkedOn; lv-of; Aligned; EnvR; maps; lw; lw*; Admits; Ahead; Fair)

open import Relation.Nullary using (¬_)
import denotation.EmissionSet as ES
open import simultaneous.JoinHang using (module JoinHang)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.JoinRest using (module JoinRest)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; each; laneˢ; laneSrc; closer; combined; trackers)

-- A row between two of one instant lies in it.
sw-inst-in : ∀ {m v l} → instantOf m ≡ instantOf l → m ≼ v → v ≺ l → instantOf v ≡ instantOf m
sw-inst-in {m} {v} {l} ml mv vl =
  dec (instantOf v ≟ⁱ instantOf m) (λ eq → eq)
    (λ ne → [ (λ lt → ⊥-elim (≺-absurd {v} {l} vl (instant-≺ l v (subst (_≺ⁱ instantOf v) ml (≺-instant m v lt (λ e → ne (sym e)))))))
            , (λ { refl → ⊥-elim (ne refl) }) ]′ (≼-split {m} {v} mv))

-- A row past a connect and before a row inside it: of the row's instant.
left-inst : ∀ {r v k} → T (inside r k) → r ≼ v → v ≺ k → instantOf v ≡ instantOf k
left-inst {r} {v} {k} ins rv vk = trans (sw-inst-in {r} {v} {k} (sym (inside-inst r k ins)) rv vk) (sym (inside-inst r k ins))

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

    module PO = MergeParts.PartsOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk
    module MV = MergeCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk

    -- A value superseded before a row is so in the elaboration before the
    -- row's image, where every value orders against the row as its image
    -- does: the superseding value's image supersedes it there.
    sw-off→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} → (∀ {q′ a′} → B.oM N q′ (out a′) → (q′ ≺ c ⇔ B.val* N q′ ≺ MV.φ′ N c))
            → B.oM N q (out a) → SOff N q c → SOff* N (B.val* N q) (MV.φ′ N c)
    sw-off→ N vo xo (q′ , a′ , x′ , lt , lt′) =
      B.val* N q′ , a′ , B.each-row x′ , Equivalence.to (PO.val≺ N xo x′) lt , Equivalence.to (vo x′) lt′

    sw-off← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} → (∀ {q′ a′} → B.oM N q′ (out a′) → (q′ ≺ c ⇔ B.val* N q′ ≺ MV.φ′ N c))
            → B.oM N q (out a) → SOff* N (B.val* N q) (MV.φ′ N c) → SOff N q c
    sw-off← N {q} {c = c} vo xo (_ , _ , x* , lt , lt′) = sb (B.mg-val← N x*) lt lt′
      where
        sb : ∀ {q*} → (Σ Pos λ q′ → Σ A λ a′ → B.oM N q′ (out a′) × q* ≡ B.val* N q′) → B.val* N q ≺ q* → q* ≺ MV.φ′ N c → SOff N q c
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
                 → (∀ {u u*} → Fair (maps env) ρ N (LaneRec.st (B.RC N xo)) (laneX (LaneRec.stE (B.RC N xo))) true u u* → u* ≺ p′ → u ≺ r)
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

    module HS = JoinHang.Base n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk swJ

    -- The switch's end, at its outer's end and at a lane's, the image's.
    module SD = MergeParts.PartsOrd.DoneBy n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk swJ sw-off→ sw-off←

    -- Two cuts agreeing up to a row supersede a value before it alike.
    module SA = MergeTab.AgreeBy n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk swJ
    module SV = MergeTab.AgreeBy.AgreeVia n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk swJ (λ N b → b)

    -- A value superseded before a row is superseded before any later one.
    sw-sup-up : ∀ {N q m z} → SOff* N q m → m ≼ z → SOff* N q z
    sw-sup-up {m = m} {z} (q′ , a′ , x , l₁ , l₂) mz = q′ , a′ , x , l₁ , ≺-≼-≺ {q′} {m} {z} l₂ mz

    -- An uncut lane is clear where the switch is: a boundary at or before
    -- the hang point, or what holds it, would supersede the lane there.
    sw-lb : ∀ {N z q* a* b g} → B.oM* N q* (out a*) → ¬ SOff* N q* z → HS.BdLM* N q* a* b g → b ≼ z → jbd* switchᶠ N b g
    sw-lb {N} {z} {q*} {b = b} {free} x* nc y bz = laneB x* tt y (λ o → nc (sw-sup-up {N} {q*} {b} {z} o bz))
    sw-lb {N} {z} {q*} {b = b} {held r} x* nc y bz = laneH x* tt y (λ o → nc (sw-sup-up {N} {q*} {r} {z} o (≺→≼ {r} {z} (≺-≼-≺ {r} {b} {z} (SA.lane-held-in x* y) bz))))

    sw-lc : SA.LaneCl
    sw-lc {N} {z} cl x* _ nc {b} y = dec (T? (z <ᵖ b)) (λ zb → zb) (λ bz → cl (sw-lb x* nc y bz))

    sw-ca : SA.CutsAgree
    sw-ca oa qz = (λ { (q′ , a′ , x , l₁ , l₂) → q′ , a′ , proj₁ (upto oa {q′} {out a′} (≺→≼ {q′} l₂)) x , l₁ , l₂ })
                , (λ { (q′ , a′ , x , l₁ , l₂) → q′ , a′ , proj₂ (upto oa {q′} {out a′} (≺→≼ {q′} l₂)) x , l₁ , l₂ })

    -- The superseding value's mark is a join row, ordered against the
    -- pair as its image is: no join row lies over either side, so the
    -- mark lies before exactly where its value does.
    sw-cut→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a z z*} → B.oM N q (out a) → HS.JP.IJ.Between N z z* → (∀ {y e} → HS.JP.J.JoinT N y e → ¬ y ⊑ z)
            → (∀ {y e} → HS.JP.J*.JoinT N y e → ¬ y ⊑ z*) → ¬ SOff N q z → ¬ SOff* N (HS.φo N q) z*
    sw-cut→ N {q} {z = z} {z*} xo bt _ nj* nc (_ , _ , x* , l₁ , l₂) = ccs (B.mg-val← N x*) l₁ l₂
      where
        ccs : ∀ {q*} → (Σ Pos λ q′ → Σ A λ a′ → B.oM N q′ (out a′) × q* ≡ B.val* N q′) → HS.φo N q ≺ q* → q* ≺ z* → ⊥
        ccs (q′ , a′ , x′ , refl) m₁ m₂ =
          nc (q′ , a′ , x′ , Equivalence.from (PO.val≺ N xo x′) (subst (_≺ B.val* N q′) (HS.φo-val N xo) m₁)
             , ≺-trans {q′} {q′ ⊕ [ ix 0 ]} {z} (≺-ext q′ [])
                 (proj₂ (bt (inj₁ (skip , Joining.val x′ , tt , HS.mark-late x′)))
                   (subst (_≺ z*) (sym (trans (HS.mg-φ-val N x′) (cong (_⊕ [ ix 0 ]) (HS.φo-val N x′))))
                     (ix0-first {B.val* N q′} {z*} m₂ (nj* (Joining.val (B.each-row x′)))))))

    sw-cut← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a z z*} → B.oM N q (out a) → HS.JP.IJ.Between N z z* → (∀ {y e} → HS.JP.J.JoinT N y e → ¬ y ⊑ z)
            → (∀ {y e} → HS.JP.J*.JoinT N y e → ¬ y ⊑ z*) → ¬ SOff* N (HS.φo N q) z* → ¬ SOff N q z
    sw-cut← N {q} {z = z} {z*} xo bt nj _ nc* (q′ , a′ , x′ , sql , sqz) =
      nc* (B.val* N q′ , a′ , B.each-row x′
          , subst (_≺ B.val* N q′) (sym (HS.φo-val N xo)) (Equivalence.to (PO.val≺ N xo x′) sql)
          , ≺-trans {B.val* N q′} {B.val* N q′ ⊕ [ ix 0 ]} {z*} (≺-ext (B.val* N q′) [])
              (subst (_≺ z*) (trans (HS.mg-φ-val N x′) (cong (_⊕ [ ix 0 ]) (HS.φo-val N x′)))
                (proj₁ (bt (inj₁ (skip , Joining.val x′ , tt , HS.mark-late x′))) (ix0-first {q′} {z} sqz (nj (Joining.val x′))))))

    -- A lane's row uncut in a deeper cut, its lane is clear in a shallower
    -- one before which the row hangs, and uncut there: a superseding
    -- value imaged before the hang point settles into the deeper cut
    -- (`SV.outer-agree`), where it would lie before the row (`HS.val-fair`);
    -- so its lane's boundaries before the hang point are the join's
    -- (`sw-lb`), and every value before the row is imaged before the hang
    -- point (`HS.val-before`).
    sw-lane-uncut : ∀ {N N′ q a k e m z} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : B.oM N q (out a)) (xo′ : B.oM N′ q (out a)) → HS.st* N q ≡ HS.st* N′ q
                  → B.LM a (q ⊕ [ ix 1 ]) N′ k e → ¬ SOff N′ q k → m ≼ k → HS.ZRow N′ xo′ k e z → HS.CQ N z
                  → ¬ SOff N q m × HS.LaneClear N N′ xo′ z
    sw-lane-uncut {N} {N′} {q} {a} {k} {e} {m} {z} le xo xo′ st≡ y′ nck mk zz cl = noff , lc
      where
        v≡ : B.val* N q ≡ B.val* N′ q
        v≡ = ⊕-injˡ (B.val* N q) (B.val* N′ q) (trans (sym (HS.bdl*-sv N xo)) (trans st≡ (HS.bdl*-sv N′ xo′)))

        nc* : ¬ SOff* N (B.val* N q) z
        nc* (v , a′ , x* , l₁ , l₂) = sv (B.mg-val← N′ (proj₁ (upto (SV.outer-agree {N} {N′} {z} le cl) {v} {out a′} (≺→≼ {v} {z} l₂)) x*)) l₁ l₂
          where
            sv : (Σ Pos λ q″ → Σ A λ a″ → B.oM N′ q″ (out a″) × v ≡ B.val* N′ q″) → B.val* N q ≺ v → v ≺ z → ⊥
            sv (q″ , a″ , x″ , refl) m₁ m₂ =
              nck (q″ , a″ , x″ , qq , Equivalence.from (HS.val-fair N′ xo′ y′ zz x″ (λ { refl → ≺-irrefl {q} qq })) m₂)
              where qq = Equivalence.from (PO.val≺ N′ xo′ x″) (subst (_≺ B.val* N′ q″) v≡ m₁)

        lc : HS.LaneClear N N′ xo′ z
        lc = HS.lane-clear-of {N} {N′} {q} {a} {z} xo xo′ st≡ (λ {b} {g} yb → dec (T? (z <ᵖ b)) (λ zb → zb) (λ bz → cl (sw-lb (B.each-row xo) nc* yb bz)))

        noff : ¬ SOff N q m
        noff (q′ , a′ , x , l₁ , l₂) =
          nc* (B.val* N q′ , a′ , B.each-row x , Equivalence.to (PO.val≺ N xo x) l₁
              , HS.val-before le xo xo′ st≡ y′ zz lc x (λ { refl → ≺-irrefl {q} l₁ }) (≺-≼-≺ {q′} {m} {k} l₂ mk))

    -- A pin kept inside its connect's burst, its lane cut at the pin by a
    -- value of the pin's instant (`sw-left-on`), placed in a deeper cut
    -- and the join clear in a shallower one up to the placement: the
    -- value and its pinned row are the shallower cut's too, placed alike.
    -- The open route settles the row as a pin (`Cuts.Bounded.fwd-pin`,
    -- `HorizonJoin.lane-pins`): a pin's path through `Rel`'s steady and
    -- across facts.
    --
    -- DEAD ROUTE: through the lane's own clearness at the placement, as
    --   for an uncut lane (`sw-lane-uncut`). The superseding value's image
    --   cuts the elaborated lane before the placement too (`PO.val-ahead`),
    --   so a lane boundary between them is no join boundary, and a body
    --   boundary inside the burst stays free (`ConnBd.CBd` re-tags only the
    --   source's): the join clear there leaves the lane not.
    postulate
      sw-kept-pull : ∀ {N N′ q a k r l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo′ : B.oM N′ q (out a)) → B.LM a (q ⊕ [ ix 1 ]) N′ k (pin r) → (q ⊕ [ ix 1 ]) ≺ k
                   → ¬ SOff N′ q r → T (inside r k) → SOff N′ q k → HS.Put′ N′ k l → HS.CQ N l
                   → Σ (B.oM N q (out a)) λ xo → B.LM a (q ⊕ [ ix 1 ]) N k (pin r) × HS.Put′ N k l × ¬ SOff N q r

    swH : HS.Hangs
    swH = record
      { bd→ = λ N b → b ; bd← = λ N b → b ; bd*→ = λ N b → b ; bd*← = λ N b → b
      ; off*-up = λ { _ {_} {k} {k′} (q′ , a′ , x , l₁ , l₂) lt → q′ , a′ , x , l₁ , ≺-trans {q′} {k} {k′} l₂ lt }
      ; cut→ = λ N {q} {a} {z} {z*} → sw-cut→ N {q} {a} {z} {z*} ; cut← = λ N {q} {a} {z} {z*} → sw-cut← N {q} {a} {z} {z*}
      ; done-src = λ N {c} → SD.done-src N {c} ; done-lane = λ N {q} {a} {c} → SD.done-lane N {q} {a} {c}
      ; done*-agree = λ {N} {N′} {z} → SV.done*-agree sw-lc (λ _ _ _ → (λ _ → tt) , (λ _ → tt)) sw-ca {N} {N′} {z}
      ; lane-clear = λ le xo xo′ st≡ y ly _ nc mk nck zz bd cl → tt , sw-lane-uncut le xo xo′ st≡ y nck mk zz cl
      ; off? = λ N q k → sup? (listC (3 + N) n s (ρ N) p) q k
      ; left-cut = λ le xo′ y ly _ nr ins ck pl cl → let (xo , y₀ , pu , nc) = sw-kept-pull le xo′ y ly nr ins ck pl cl in xo , y₀ , pu , tt , nc }

  -- The switch's core with its order facts, by the joiner's assembly.
  -- Over abstract hangs, then applied: the concrete hangs passed straight
  -- to `RestBy` exhaust the heap (`docs/agda-traps.md`).
  switch-by : ∀ {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
            → JoinHang.Base.Hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (SwitchTab.swJ Os Ls Lc al lk) → JoinRest.Joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad* switchᶠ Sp
  switch-by Os Ls Lc al lk H = JoinRest.RestBy.joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (SwitchTab.swJ Os Ls Lc al lk) H

  switch-joined : ∀ {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
               → JoinRest.Joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad* switchᶠ Sp
  switch-joined Os Ls Lc al lk = switch-by Os Ls Lc al lk (SwitchTab.swH Os Ls Lc al lk)
