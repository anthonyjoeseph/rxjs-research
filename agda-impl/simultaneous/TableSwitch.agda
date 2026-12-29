{-# OPTIONS --safe --guardedness #-}

-- THE SWITCH'S CORE: its joiner and how it closes, for `simultaneous.TableJoin`.
module simultaneous.TableSwitch where

open import Data.Bool using (T)
open import Data.List using ([_]; _∷_)
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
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
open import denotation.EmissionSet using (pin; _≼_; _≺_; out; Superseded; Unpinned)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl)
open import adequacy.SubOne using (below-or-under)
open import simultaneous.PosDown using (as-ah)
open import simultaneous.JoinLanes using (module JoinJ)
open import simultaneous.CutParts using (sw-tr→; sw-tr←)
open import simultaneous.LaneEndSched using (laneX)
open import denotation.Laws.Modulus using (≺-≼-≺; ≺-irrefl; ≼-split)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.Readings using (instantOf)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.MergeCorr using (dec; done-dec; sup?)
open import simultaneous.InsideInst using (sw-inst-in; left-inst)
open import simultaneous.TableCorr using (Corr)
open import simultaneous.TableKit using (TR) renaming (M to Matches)
open import simultaneous.TablePos using (asRow; Ren; Ahead)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn; Fair)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*)

open import Relation.Nullary using (¬_)
import denotation.EmissionSet as ES
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeSeats using (module MergeSeats)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.JoinMerge using (module JoinMerge)
open import simultaneous.JoinGenJoin using (module JoinGenJoin)
open import simultaneous.JoinPlain using (module JoinPlain)
open import simultaneous.Budget using (Tab)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; each; laneˢ; laneSrc; closer; combined; trackers)

module Switching {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*

  ----------------------------------------------------------------------
  -- THE SWITCH: every value's lane subscribed under its row, its rows
  -- shown only before the next value's row; its correspondence is the
  -- merge's assembly over every lane, a lane cut off where the next
  -- value arrives (`MergeCorr.Joiners.Joiner`).
  module SwitchTab (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    open Parts Os Ls
    open LaneCorr.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls using (lane-corr)

    module B = MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk

    SOff SOff* : Pos → Pos → Set
    SOff = Superseded B.oM
    SOff* = Superseded B.oM*

    module SJ  = JoinJ B.oM B.LM (λ _ → ⊤) SOff
    module SJ* = JoinJ B.oM* B.LM* (λ _ → ⊤) SOff*

    -- The switch's end decided on both sides: which values are
    -- superseded before a row is.
    sw-done? : ∀ c → Dec (SJ.J.Done c)
    sw-done? c = done-dec (λ _ → ⊤) (λ q → SOff q c) (λ _ → yes tt) (λ q → sup? (Tab n s ρ p) q c)
                     (Tab n s ρ p) (λ a q → Tab n (f a) ρ q) c

    sw-done*? : ∀ c → Dec (SJ*.J.Done c)
    sw-done*? c = done-dec (λ _ → ⊤) (λ q → SOff* q c) (λ _ → yes tt) (λ q → sup? (Tab n eachS ρ*c c₁) q c)
                      (Tab n eachS ρ*c c₁) (λ a q → Tab n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c q) c

    module PO = MergeSeats.PartsOrd n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk

    -- A value superseded before a row is so in the elaboration before the
    -- row's image, or any row every value orders against as its image
    -- does: the superseding value's image supersedes it there.
    sw-off→ : ∀ {q a c m} → (∀ {q′ a′} → B.oM q′ (out a′) → (q′ ≺ c ⇔ B.val* q′ ≺ m))
            → B.oM q (out a) → SOff q c → SOff* (B.val* q) m
    sw-off→ vo xo (q′ , a′ , x′ , lt , lt′) =
      B.val* q′ , a′ , B.each-row x′ , Equivalence.to (PO.val≺ xo x′) lt , Equivalence.to (vo x′) lt′

    sw-off← : ∀ {q a c m} → (∀ {q′ a′} → B.oM q′ (out a′) → (q′ ≺ c ⇔ B.val* q′ ≺ m))
            → B.oM q (out a) → SOff* (B.val* q) m → SOff q c
    sw-off← {q} {c = c} {m} vo xo (_ , _ , x* , lt , lt′) = sb (B.mg-val← x*) lt lt′
      where
        sb : ∀ {q*} → (Σ Pos λ q′ → Σ A λ a′ → B.oM q′ (out a′) × q* ≡ B.val* q′) → B.val* q ≺ q* → q* ≺ m → SOff q c
        sb (q′ , a′ , x′ , refl) lt₁ lt₂ = q′ , a′ , x′ , Equivalence.from (PO.val≺ xo x′) lt₁ , Equivalence.from (vo x′) lt₂

    -- A lane's shown row uncut exactly where its image is: a later value
    -- lies before the row exactly where its image lies before the row's
    -- (`row>`).
    sw-img-on : ∀ {q a k e} (xo : B.oM q (out a)) → B.LM a (q ⊕ [ ix 1 ]) k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ B.RL (B.RC xo) k
              → ¬ SOff q k → ¬ SOff* (B.val* q) (B.lφ (B.RC xo) k)
    sw-img-on {q} {k = k} xo y _ un nl nc (_ , _ , x* , l₁ , l₂) = sb (B.mg-val← x*) l₁ l₂
      where
        sb : ∀ {q*} → (Σ Pos λ q′ → Σ A λ a′ → B.oM q′ (out a′) × q* ≡ B.val* q′) → B.val* q ≺ q* → q* ≺ B.lφ (B.RC xo) k → ⊥
        sb (q′ , a′ , x′ , refl) m₁ m₂ = nc (q′ , a′ , x′ , sql , Equivalence.from (PO.row> xo y un nl x′ sne) m₂)
          where
            sql = Equivalence.from (PO.val≺ xo x′) m₁
            sne : ¬ q′ ≡ q
            sne refl = ≺-irrefl {q} sql

    sw-on← : ∀ {q a k e m} (xo : B.oM q (out a)) → B.LM a (q ⊕ [ ix 1 ]) k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ B.RL (B.RC xo) k
           → B.lφ (B.RC xo) k ≼ m → ¬ SOff* (B.val* q) m → ¬ SOff q k
    sw-on← {q} {k = k} {m = m} xo y _ un nl le nc* (q′ , a′ , x′ , sql , sqk) =
      nc* (B.val* q′ , a′ , B.each-row x′ , Equivalence.to (PO.val≺ xo x′) sql
          , ≺-≼-≺ {B.val* q′} {B.lφ (B.RC xo) k} {m} (Equivalence.to (PO.row> xo y un nl x′ sne) sqk) le)
      where
        sne : ¬ q′ ≡ q
        sne refl = ≺-irrefl {q} sql

    -- A lane's put uncut where its row is: a later value's image before
    -- the put lies at or before the lane's own put, so the value before
    -- the row (`val-ahead`).
    sw-put-on : ∀ {q a k e l} (xo : B.oM q (out a)) → B.LM a (q ⊕ [ ix 1 ]) k e → (q ⊕ [ ix 1 ]) ≺ k
              → ¬ SOff q k → B.lPut (B.RC xo) k l → ¬ SOff* (B.val* q) l
    sw-put-on {q} {k = k} {l = l} xo y _ nc ((l′ , P′ , _ , fm , _) , _) (_ , _ , x* , l₁ , l₂) = sb (B.mg-val← x*) l₁ l₂
      where
        sa′ : ∀ {z x} → ¬ l′ ⊑ z → z ≺ (l′ ⊕ [ x ]) → z ≼ l′
        sa′ {z} {x} nu h = [ (λ le → le) , (λ { (l″ , ls , eq) → ⊥-elim (nu (l″ ∷ ls , eq)) }) ]′ (below-or-under z l′ x h)

        su : ∀ {z} → ¬ l′ ⊑ z → z ≺ l → z ≼ l′
        su {z} nu lt = [ (λ e → sa′ nu (subst (z ≺_) e lt)) , (λ e → sa′ nu (subst (z ≺_) e lt)) ]′ fm

        sb : ∀ {q*} → (Σ Pos λ q′ → Σ A λ a′ → B.oM q′ (out a′) × q* ≡ B.val* q′) → B.val* q ≺ q* → q* ≺ l → ⊥
        sb (q′ , a′ , x′ , refl) m₁ m₂ = nc (q′ , a′ , x′ , sql , sqk)
          where
            sql = Equivalence.from (PO.val≺ xo x′) m₁
            sne : ¬ q′ ≡ q
            sne refl = ≺-irrefl {q} sql
            sah : Ahead k l′ q′ (B.val* q′)
            sah = as-ah (PO.val-ahead xo y P′ x′ sne)
            snk : ¬ k ≺ q′
            snk kq = su (proj₁ (proj₂ sah)) m₂ (Equivalence.to (proj₁ sah) kq)
            sqk : q′ ≺ k
            sqk = [ (λ lt → lt) , (λ { refl → ⊥-elim (proj₂ (proj₂ (proj₂ sah)) (⊑-refl q′)) }) ]′ (≼-split {q′} {k} snk)

    -- A PIN KEPT INSIDE ITS CONNECT (`Joining.left`): its lane uncut, or
    -- cut by a value past the connect and before the pin, so of the pin's
    -- instant; alike in the elaboration, by the value's image.
    sw-left-on : ∀ {q a k r} → B.oM q (out a) → B.LM a (q ⊕ [ ix 1 ]) k (pin r) → T (inside r k) → ¬ SOff q r
               → ¬ SOff q k ⊎ (Σ Pos λ q′ → Σ A λ a′ → B.oM q′ (out a′) × q′ ≺ k × instantOf q′ ≡ instantOf k)
    sw-left-on {q} {k = k} {r} _ _ ins nr = dec (sup? (Tab n s ρ p) q k) sl inj₁
      where
        sl : SOff q k → ¬ SOff q k ⊎ (Σ Pos λ q′ → Σ A λ a′ → B.oM q′ (out a′) × q′ ≺ k × instantOf q′ ≡ instantOf k)
        sl (q′ , a′ , x′ , l₁ , l₂) = inj₂ (q′ , a′ , x′ , l₂ , left-inst {r} {q′} {k} ins (λ l → nr (q′ , a′ , x′ , l₁ , l)) l₂)

    sw-left-on* : ∀ {q* a* m r} → B.oM* q* (out a*) → B.LnM* q* a* m (pin r) → T (inside r m) → ¬ SOff* q* r
                → ¬ SOff* q* m ⊎ (Σ Pos λ q′ → Σ A λ a′ → B.oM q′ (out a′) × instantOf (B.val* q′) ≡ instantOf m)
    sw-left-on* {q*} {m = m} {r} _ _ ins nr = dec (sup? (Tab n eachS ρ*c c₁) q* m) sl* inj₁
      where
        sv : ∀ {v} → (Σ Pos λ q′ → Σ A λ a′ → B.oM q′ (out a′) × v ≡ B.val* q′) → instantOf v ≡ instantOf m
           → Σ Pos λ q′ → Σ A λ a′ → B.oM q′ (out a′) × instantOf (B.val* q′) ≡ instantOf m
        sv (q′ , a′ , x′ , refl) ie = q′ , a′ , x′ , ie

        sl* : SOff* q* m → ¬ SOff* q* m ⊎ (Σ Pos λ q′ → Σ A λ a′ → B.oM q′ (out a′) × instantOf (B.val* q′) ≡ instantOf m)
        sl* (v , a′ , x′ , l₁ , l₂) = inj₂ (sv (B.mg-val← x′) (left-inst {r} {v} {m} ins (λ l → nr (v , a′ , x′ , l₁ , l)) l₂))

    -- A PIN KEPT INSIDE ITS CONNECT, ITS ELABORATED CONNECT UNCUT: a later
    -- value is fair to the lane (`PO.val-fair-lane`), so the lane's pin
    -- bounds it: imaged before the elaborated connect, it lies before the
    -- connect, where the lane is uncut.
    sw-left-pin* : ∀ {q a r p′} (xo : B.oM q (out a)) → ¬ SOff q r
                 → (∀ {u u*} → Fair (maps env) ρ (LaneRec.st (B.RC xo)) (laneX (LaneRec.stE (B.RC xo))) asRow u u* → u* ≺ p′ → u ≺ r)
                 → ¬ SOff* (B.val* q) p′
    sw-left-pin* {q} {a} {r} {p′} xo nr fc (v , _ , x* , l₁ , l₂) = sv (B.mg-val← x*) l₁ l₂
      where
        sv : (Σ Pos λ q′ → Σ A λ a′ → B.oM q′ (out a′) × v ≡ B.val* q′) → B.val* q ≺ v → v ≺ p′ → ⊥
        sv (q′ , a′ , x′ , refl) m₁ m₂ = nr (q′ , a′ , x′ , sql , fc (PO.val-fair-lane xo x′ (λ { refl → ≺-irrefl {q} sql })) m₂)
          where
            sql : q ≺ q′
            sql = Equivalence.from (PO.val≺ xo x′) m₁

    -- A LANE'S LEADING ROW, ITS INSTANT'S ROW UNCUT IN THE ELABORATION:
    -- uncut, or cut by a value whose image the elaborated row lies at or
    -- before, so of its instant.
    sw-lead-on : ∀ {q a k e m} (xo : B.oM q (out a)) → B.LM a (q ⊕ [ ix 1 ]) k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ B.RL (B.RC xo) k
               → Corr.Leads (lane-corr (B.RC xo)) k → instantOf (B.lφ (B.RC xo) k) ≡ instantOf m → ¬ SOff* (B.val* q) m
               → ¬ SOff q k ⊎ (Σ Pos λ q′ → Σ A λ a′ → B.oM q′ (out a′) × instantOf (B.val* q′) ≡ instantOf m)
    sw-lead-on {q} {k = k} {m = m} xo y _ un nl _ ie nc* = dec (sup? (Tab n s ρ p) q k) (λ o → inj₂ (sw-sup-in o)) inj₁
      where
        sw-sup-in : SOff q k → Σ Pos λ q′ → Σ A λ a′ → B.oM q′ (out a′) × instantOf (B.val* q′) ≡ instantOf m
        sw-sup-in (q′ , a′ , x′ , sql , sqk) =
          q′ , a′ , x′ , sw-inst-in {m} {B.val* q′} {B.lφ (B.RC xo) k} (sym ie)
                           (λ vm → nc* (B.val* q′ , a′ , B.each-row x′ , Equivalence.to (PO.val≺ xo x′) sql , vm))
                           (Equivalence.to (PO.row> xo y un nl x′ (λ { refl → ≺-irrefl {q} sql })) sqk)

    swJ : B.Joiner
    swJ = record
      { op = switchᶠ ; Runs = λ _ → ⊤ ; Off = SOff ; Runs* = λ _ → ⊤ ; Off* = SOff*
      ; tr→ = λ x → sw-tr→ n f s {ρ} p x
      ; tr← = λ j → sw-tr← n f s {ρ} p j
      ; tr*→ = λ y → sw-tr→ n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} c₁ y
      ; tr*← = λ j → sw-tr← n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} c₁ j
      ; done? = sw-done? ; done*? = sw-done*? ; runs→ = λ _ _ → tt ; runs← = λ _ _ → tt
      ; off-up = λ { {_} {k} {k′} (q′ , a′ , x , l₁ , l₂) le → q′ , a′ , x , l₁ , ≺-≼-≺ {q′} {k} {k′} l₂ le }
      ; left-on = sw-left-on ; left-on* = sw-left-on* ; left-pin* = λ xo _ _ _ _ nr fc → sw-left-pin* xo nr fc
      ; img-on = λ xo _ → sw-img-on xo ; put-on = λ xo _ → sw-put-on xo
      ; on← = λ xo _ → sw-on← xo ; seat-runs = λ { _ _ _ _ () } ; lead-on = λ xo _ → sw-lead-on xo }

    -- The switch's end, at its outer's end and at a lane's, the image's.
    module SD = MergeSeats.PartsOrd.DoneBy n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk swJ (λ {q} {a} {c} vo → sw-off→ {q} {a} {c} vo) (λ {q} {a} {c} vo → sw-off← {q} {a} {c} vo)

    swCl : JoinGenJoin.Closing.Closes n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk (MergeCorr.Joiners.mergeSeat n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) swJ
    swCl = record
      { done-src = λ {c} → SD.done-src {c}
      ; done-lane = λ {q} {a} {c} → MergeSeats.PartsOrd.DoneBy.done-lane n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk swJ (λ {q} {a} {c} vo → sw-off→ {q} {a} {c} vo) (λ {q} {a} {c} vo → sw-off← {q} {a} {c} vo) {q} {a} {c}
      ; seats = λ { (xo* , refl) → let (q , a , xo , ea , es , eq) = JoinMerge.Base.plain-seat n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk swJ xo* in q , a , xo , ea , es , (xo , refl) } }

    -- Over an abstract record: the concrete one exhausts the heap.
    switch-by = λ (Cl : JoinGenJoin.Closing.Closes n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk (MergeCorr.Joiners.mergeSeat n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) swJ) → JoinPlain.PlainBy.joined n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk swJ Cl

  switch-joined : ∀ (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
               → JoinGenJoin.Joined n f s ρ ρι ρ* env p p* ad ad* switchᶠ Os
  switch-joined Os Ls al lk = SwitchTab.switch-by Os Ls al lk (SwitchTab.swCl Os Ls al lk)
