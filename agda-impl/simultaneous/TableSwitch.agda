{-# OPTIONS --guardedness #-}

-- THE SWITCH'S CORE: its joiner and hangs, for `simultaneous.TableJoin`.
module simultaneous.TableSwitch where

open import Data.Bool using (T)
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
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl)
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
open import simultaneous.TableMerge using (module MergeTab)
open import simultaneous.TableCorr using (OkAt; Rel; Corr)
open import simultaneous.TableKit using (TR; Got) renaming (M to Matches)
open import simultaneous.TableEnv using (Ren; LinkedOn; lv-of; Aligned; EnvR; maps; lw; lw*; Admits; Out; Ahead)

open import Relation.Nullary using (¬_)
import denotation.EmissionSet as ES
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.JoinRest using (module JoinRest)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; each; laneˢ; laneSrc; closer; combined; trackers)

-- A row between two of one instant lies in it.
sw-inst-in : ∀ {m v l} → instantOf m ≡ instantOf l → m ≼ v → v ≺ l → instantOf v ≡ instantOf m
sw-inst-in {m} {v} {l} ml mv vl =
  dec (instantOf v ≟ⁱ instantOf m) (λ eq → eq)
    (λ ne → [ (λ lt → ⊥-elim (≺-absurd {v} {l} vl (instant-≺ l v (subst (_≺ⁱ instantOf v) ml (≺-instant m v lt (λ e → ne (sym e)))))))
            , (λ { refl → ⊥-elim (ne refl) }) ]′ (≼-split {m} {v} mv))

module Switching {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  module JR = JoinRest n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  module MT = MergeTab n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open JR using (module JH)
  open JH using () renaming (module MCo to MO)

  ----------------------------------------------------------------------
  -- THE SWITCH: every value's lane subscribed under its row, its rows
  -- shown only before the next value's row; its correspondence is the
  -- merge's assembly over every lane, a lane cut off where the next
  -- value arrives (`MergeCorr.Joiners.Joiner`).
  module SwitchTab {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*) where
    open Parts Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)
    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lane-corr)

    module B = MO.Joiners Os Ls Lc al lk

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

    module PO = MO.PartsOrd Os Ls Lc al lk
    module MV = MO.Over Os Ls Lc al lk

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

    -- WHAT THE SWITCH OWES ITS JOINER: a pin's lane uncut where the pin's
    -- row is, and a lane cut off at a row exactly where its elaboration
    -- is at the row's image.
    --
    -- SUSPECT, both: a pin row is kept past its lane's cut exactly when
    -- the cut falls inside its connect's burst (`Joining.left`), so these
    -- say the switch never cuts there.  A row strictly between a connect
    -- and a pin under it is itself under the connect; an outer value read
    -- from that connect's own source, in its subscribe burst, supersedes
    -- the lane there.  If so, the joiner's `off-inside` goes, and a kept
    -- pin is placed and homed without its lane uncut at it.
    postulate
      sw-off-inside  : ∀ N {q a k r} → B.oM N q (out a) → B.LM a (q ⊕ [ ix 1 ]) N k (pin r) → T (inside r k) → ¬ SOff N q r → ¬ SOff N q k
      sw-off*-inside : ∀ N {q* a* m r} → B.oM* N q* (out a*) → B.LnM* N q* a* m (pin r) → T (inside r m) → ¬ SOff* N q* r → ¬ SOff* N q* m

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
      ; off-inside = sw-off-inside ; off*-inside = sw-off*-inside
      ; img-on = λ N xo _ → sw-img-on N xo ; put-on = λ N xo _ → sw-put-on N xo
      ; on← = λ N xo _ → sw-on← N xo ; seat-runs = λ { _ _ _ _ _ _ () } ; lead-on = λ N xo _ → sw-lead-on N xo }

    module HS = JH.Base Os Ls Lc al lk swJ

    -- The switch's end, at its outer's end and at a lane's, the image's.
    module SD = PO.DoneBy swJ sw-off→ sw-off←

    -- Two cuts agreeing up to a row supersede a value before it alike.
    module SA = MT.AgreeBy Os Ls Lc al lk swJ
    module SV = SA.AgreeVia (λ N b → b)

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

    -- WHAT THE SWITCH OWES ITS HANGS: a lane's row uncut, and its lane
    -- clear, in a shallower cut before which its image or placement lies.
    postulate
      sw-lane-clear : ∀ {N N′ q a k e m z} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : B.oM N q (out a)) (xo′ : B.oM N′ q (out a)) → HS.st* N q ≡ HS.st* N′ q
                    → B.LM a (q ⊕ [ ix 1 ]) N′ k e → (q ⊕ [ ix 1 ]) ≺ k → ¬ SOff N′ q m → m ≼ k → ¬ SOff N′ q k
                    → (z ≡ Rel.φ (Out.rel (HS.LaneRec.lane (B.RC N′ xo′))) N′ k ⊎ Rel.Put (Out.rel (HS.LaneRec.lane (B.RC N′ xo′))) N′ k z)
                    → laneX (HS.st* N′ q) ≼ z → HS.CQ N z
                    → ¬ SOff N q m × HS.LaneClear N N′ xo′ z

    swH : HS.Hangs
    swH = record
      { bd→ = λ N b → b ; bd← = λ N b → b ; bd*→ = λ N b → b ; bd*← = λ N b → b
      ; off*-up = λ { _ {_} {k} {k′} (q′ , a′ , x , l₁ , l₂) lt → q′ , a′ , x , l₁ , ≺-trans {q′} {k} {k′} l₂ lt }
      ; cut→ = λ N {q} {a} {z} {z*} → sw-cut→ N {q} {a} {z} {z*} ; cut← = λ N {q} {a} {z} {z*} → sw-cut← N {q} {a} {z} {z*}
      ; done-src = λ N {c} → SD.done-src N {c} ; done-lane = λ N {q} {a} {c} → SD.done-lane N {q} {a} {c}
      ; done*-agree = λ {N} {N′} {z} → SV.done*-agree sw-lc (λ _ _ _ → (λ _ → tt) , (λ _ → tt)) sw-ca {N} {N′} {z}
      ; lane-clear = λ le xo xo′ st≡ y ly _ nc mk nck zz bd cl → tt , sw-lane-clear le xo xo′ st≡ y ly nc mk nck zz bd cl }

  -- The switch's core with its order facts, by the joiner's assembly.
  switch-joined : ∀ {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*)
               → JR.Joined switchᶠ Sp
  switch-joined Os Ls Lc al lk = JR.RestBy.joined Os Ls Lc al lk (SwitchTab.swJ Os Ls Lc al lk) (SwitchTab.swH Os Ls Lc al lk)
