{-# OPTIONS --safe --guardedness #-}

-- A VALUE'S LANE RECORD IS ONE (`tag-one`), so the bounded merge's
-- elaborated lanes are seated where the plain ones are: a value's own
-- under its image (`own-stE`), a queued one under the image of the end
-- it waited on (`behind-stE`).
--
-- The listing may tag a value with several records.  A tagged record is
-- its value's, or queued at the end of a tagged one (`View`), and its
-- seat says which; and only one value's lane, of a lower level, ends at
-- a queued one's seat.  So two records of one tag are elaborated alike,
-- down the levels.
module simultaneous.ConcatRecs where

open import simultaneous.LaneEndSched using (laneX; laneXt)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (just; nothing)
import Data.Maybe as M
open import Data.Nat using (ℕ; zero; suc; _<_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-pred; n≮0)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import denotation.Laws.Worlds using (⊑-refl; ⊕-injˡ)
open import denotation.Laws.BoundedInv using (end-uniq)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (does)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_; Label)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (_≺_; out; end; module Values)
open import denotation.Up using (up)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren; _⊕ˡ_)
open import simultaneous.TableDen using (Admits; Aligned; tab-at)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps)
open import quickcheck.Tabled using (Table)
open import quickcheck.Tabled.Exact.Base using (≟-true; ≟-refl)
open import simultaneous.SeatRecs using (maybe-∈; no-just)
open import simultaneous.MergeHeld using (module MergeHeld; lastWith-h; lastWith-some)
open import simultaneous.TableFlat using (lastWith; lastWith-∈)
open import simultaneous.MergeCorr using (module MergeCorr)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)

open import simultaneous.ConcatSeat using (module ConcatSeat)
open import simultaneous.Budget using (Tab)

module ConcatRecs {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ ρι ρ* env p p* ad ad*
  open ConcatSeat n f s ρ ρι ρ* env p p* ad ad* using (entriesAt)

  module Records (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
              (k : ℕ) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC)
    open ConcatSeat.Seat n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk k

    -- The tagged records.
    Tags : List (Pos × LaneRec)
    Tags = SR.recsT (entriesAt k) []

    data View (q : Pos) : LaneRec → Set₁ where
      vval : ∀ a (x : TR S q (out a)) → View q (valRec (valAt q a x))
      vqd  : ∀ {q₁} R₁ → (q₁ , R₁) ∈ Tags → ∀ {c} (x : TR (LaneRec.tab R₁) c end) a → View q (queuedRec R₁ x a)

    -- A record before a place is one of the listing's.
    before-tag : ∀ {pre e₀ post R} → entriesAt k ≡ pre ++ e₀ ∷ post → R ∈ SR.recs pre [] → Σ Pos λ q₁ → (q₁ , R) ∈ Tags
    before-tag {pre} {e₀} {post} {R} eq m = go (∈-map⁻ proj₂ (subst (R ∈_) (SR.recs-T pre []) m))
      where
        go : (Σ (Pos × LaneRec) λ t → t ∈ SR.recsT pre [] × R ≡ proj₂ t) → Σ Pos λ q₁ → (q₁ , R) ∈ Tags
        go ((q₁ , _) , mt , refl) = q₁ , fin (SR.recsT-⁻ pre mt)
          where
            fin : SR.Built pre [] q₁ R → (q₁ , R) ∈ Tags
            fin (pre₁ , j , a , ss , post₁ , refl , _ , sm , h) =
              subst (λ es → (q₁ , R) ∈ SR.recsT es []) (sym (trans eq (++-assoc pre₁ _ (e₀ ∷ post)))) (SR.recsT-⁺ pre₁ sm h)

    -- One's view at each choice, over its parts as variables.
    view-val : ∀ {q q′ a′} (x : TR S q′ (out a′)) → q′ ≡ q → View q (valRec (valAt q′ a′ x))
    view-val x refl = vval _ x

    view-true : ∀ {q R} → (Σ ValAt λ v → valAtPos q ≡ just v × R ≡ valRec v) → View q R
    view-true {q} (valAt q′ a′ x , e , eq) =
      subst (View q) (sym eq) (view-val x (≟-true {q′} {q} (lastWith-h (λ v′ → does (ValAt.q v′ ≟ᵖ q)) valsAt e)))

    view-false : ∀ {q a acc c R} → (∀ {R₁} → R₁ ∈ acc → Σ Pos λ q₁ → (q₁ , R₁) ∈ Tags)
               → (Σ (Σ LaneRec λ R₁ → TR (LaneRec.tab R₁) c end) λ w → waitedOn acc c ≡ just w × R ≡ queuedRec (proj₁ w) (proj₂ w) a) → View q R
    view-false {q} {a} {acc} tg ((R₁ , x) , e , eq) = subst (View q) (sym eq) (vqd R₁ (proj₂ (tg (waitedOn-∈ acc e))) x a)

    view-by : ∀ {q a acc st R} b → (∀ {R₁} → R₁ ∈ acc → Σ Pos λ q₁ → (q₁ , R₁) ∈ Tags) → R ∈ oneBy q a acc st b → View q R
    view-by {q} true _ m = view-true (maybe-∈ {g = valRec} (valAtPos q) m)
    view-by {q} {a} {acc} {st} false tg m = view-false tg (maybe-∈ {g = λ w → queuedRec (proj₁ w) (proj₂ w) a} (waitedOn acc (up st)) m)

    view-of : ∀ {q R} → (q , R) ∈ Tags → View q R
    view-of {q} m = go (SR.recsT-⁻ (entriesAt k) m)
      where
        go : ∀ {R} → SR.Built (entriesAt k) [] q R → View q R
        go (pre , _ , _ , _ , _ , eq , (s′ , _) , _ , h) = view-by (does (s′ ≟ᵖ (q ⊕ [ ix 1 ]))) (before-tag eq) h

    -- A value's record, tagged where its lane starts, viewed anywhere.
    rc-pick : ∀ {q a} (xo : oM q (out a)) → (q , RCc xo) ∈ Tags ⊎ (lastWith (λ t → does (proj₁ t ≟ᵖ q)) Tags ≡ nothing)
    rc-pick {q} xo = go (lastWith hq Tags) refl
      where
        hq : Pos × LaneRec → Bool
        hq t = does (proj₁ t ≟ᵖ q)
        go : ∀ m → lastWith hq Tags ≡ m → (q , RCc xo) ∈ Tags ⊎ (lastWith hq Tags ≡ nothing)
        go nothing e = inj₂ e
        go (just (q′ , R′)) e =
          inj₁ (subst₂ (λ z R → (z , R) ∈ Tags) (≟-true {q′} {q} (lastWith-h hq Tags e)) (sym (rc-is xo e)) (lastWith-∈ hq Tags e))

    rc-tag : ∀ {q a} (xo : oM q (out a)) → Started xo → (q , RCc xo) ∈ Tags
    rc-tag {q} xo (_ , _ , sb , _) =
      [ (λ m → m) , (λ e → ⊥-elim (no-just (trans (sym e) (proj₂ (lastWith-some _ Tags (proj₂ (rec-of sb)) (≟-refl q)))))) ]′ (rc-pick xo)

    rc-view : ∀ {q a} (xo : oM q (out a)) → View q (RCc xo)
    rc-view {q} {a} xo = [ view-of , (λ e → subst (View q) (sym (rc-none xo e)) (vval a xo)) ]′ (rc-pick xo)

    ----------------------------------------------------------------------
    -- A SEAT SAYS WHOSE LANE IT IS.

    -- No tagged record ends at a source row.
    end-src : ∀ {q₁ R₁ c q a} → (q₁ , R₁) ∈ Tags → TR (LaneRec.tab R₁) c end → oM q (out a) → c ≡ q → ⊥
    end-src {R₁ = R₁} m x xo refl = src-out xo (proj₁ (proj₂ (proj₂ W₀))) (proj₂ (proj₂ (proj₂ W₀))) (⊑-refl _)
      where
        W₀ = seat-world (subst (R₁ ∈_) (sym (SR.recs-T (entriesAt k) [])) (∈-map⁺ proj₂ m)) x

    -- A tagged record ending where a started lane does is its value's.
    end-tag : ∀ {q₁ R₁ c q′ a′} (xo′ : oM q′ (out a′)) → Started xo′ → TR (LaneRec.tab (RCc xo′)) c end
            → (q₁ , R₁) ∈ Tags → TR (LaneRec.tab R₁) c end → q₁ ≡ q′
    end-tag {q₁} {R₁} {c} {q′} xo′ st y m x =
      ≟-true {q₁} {q′} (trans (sym (held-by-c (λ m′ → endAt m′ c) (λ {m′} → endAt-I m′) (λ {m′} h → end , endAt-E m′ h) xo′ st y (rc-after xo′ y) m))
                              (endAt-I (LaneRec.tab R₁) x))

    -- A tag's records are seated alike, for one value.
    tag-seat : ∀ {q R R′} → (q , R) ∈ Tags → (q , R′) ∈ Tags → LaneRec.seat R ≡ LaneRec.seat R′ × LaneRec.a R ≡ LaneRec.a R′
    tag-seat {q} {R} {R′} m m′ = go (rec-sub m) (rec-sub m′)
      where
        Subbed : LaneRec → Set
        Subbed R₀ = Σ ℕ λ j → Σ Pos λ s₂ → Σ A λ a₂ → CB.BN.Sub j q s₂ a₂ × LaneRec.st R₀ ≡ s₂ × LaneRec.a R₀ ≡ a₂
        go : Subbed R → Subbed R′ → LaneRec.seat R ≡ LaneRec.seat R′ × LaneRec.a R ≡ LaneRec.a R′
        go (i , s₁ , a₁ , sb₁ , st₁ , e₁) (j , s₂ , a₂ , sb₂ , st₂ , e₂) =
          ⊕-injˡ (LaneRec.seat R) (LaneRec.seat R′) (trans st₁ (trans (sym (proj₁ sl)) (sym st₂))) , trans e₁ (trans (sym (proj₂ sl)) (sym e₂))
          where sl = same-lane {i} {j} {q} {a₁} {a₂} {s₁} {s₂} sb₁ sb₂

    -- A queued tagged record's seat ends a started lane of a lower level.
    qd-waited : ∀ {q R c} → (q , R) ∈ Tags → LaneRec.seat R ≡ c → (∀ {a} → oM q (out a) → c ≡ q → ⊥)
              → Σ ℕ λ j → (Σ A λ a → Values.Nth oM j q a) × Waited j c
    qd-waited {q} {R} {c} m es ns = go (rec-sub m)
      where
        go : (Σ ℕ λ j → Σ Pos λ s₂ → Σ A λ a₂ → CB.BN.Sub j q s₂ a₂ × LaneRec.st R ≡ s₂ × LaneRec.a R ≡ a₂) → _
        go (j , s₂ , a₂ , (nth , sts) , st≡ , _) = shape (SO.start-shape sts)
          where
            shape : s₂ ≡ q ⊕ [ ix 1 ] ⊎ Σ Pos (λ c′ → s₂ ≡ c′ ⊕ [ ix 1 ] × q ≺ c′ × CB.BN.Kth (_≡ c′) (CB.BN.Sched j) 0) → _
            shape (inj₁ e) = ⊥-elim (ns (NT.nth-val nth) (trans (sym es) (⊕-injˡ (LaneRec.seat R) q (trans st≡ e))))
            shape (inj₂ (c′ , e , _ , k₀)) =
              j , (a₂ , nth) , subst (Waited j) (trans (sym (⊕-injˡ (LaneRec.seat R) c′ (trans st≡ e))) es) (waited k₀)

    -- Two records of one value, elaborated alike, show their ends alike:
    -- both are the one end of the one elaborated lane.
    end-same : ∀ (R R′ : LaneRec) → LaneRec.a R ≡ LaneRec.a R′ → LaneRec.stE R ≡ LaneRec.stE R′
             → ∀ {c} → TR (LaneRec.tab R) c end → TR (LaneRec.tab R′) c end → endImageAt R c ≡ endImageAt R′ c
    end-same R R′ ea e {c} x x′ =
      end-uniq (tab-at n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f (LaneRec.a R)) k′ c′)) {ρ*c} Dc (LaneRec.adm* R))
        (lane-end-at R x)
        (subst₂ (λ a st → TR (Tab n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c st) (endImageAt R′ c) end) (sym ea) (sym e)
          (lane-end-at R′ x′))

    -- A queued lane's elaborated subscription, under the waited-on end's
    -- image.
    qd-stE : ∀ (R : LaneRec) {c} (x : TR (LaneRec.tab R) c end) → qSt R c ≡ endImageAt R c ⊕ [ ix 1 ]
    qd-stE R x = qSt-end R x

    ----------------------------------------------------------------------
    -- ONE TAG, ONE ELABORATION, by induction on the value's level.
    Under : ℕ → Pos → Set
    Under F q = ∀ {j a} → Values.Nth oM j q a → j < F

    tag-by : ∀ F {q R R′} → (q , R) ∈ Tags → (q , R′) ∈ Tags → Under F q
           → View q R → View q R′ → LaneRec.seat R ≡ LaneRec.seat R′ → LaneRec.stE R ≡ LaneRec.stE R′

    tag-one : ∀ F {q R R′} → (q , R) ∈ Tags → (q , R′) ∈ Tags → Under F q → LaneRec.stE R ≡ LaneRec.stE R′
    tag-one F m m′ h = tag-by F m m′ h (view-of m) (view-of m′) (proj₁ (tag-seat m m′))

    tag-by _ _ _ _ (vval _ _) (vval _ _) _ = refl
    tag-by _ _ _ _ (vval _ x) (vqd _ m₂ x₂ _) e = ⊥-elim (end-src m₂ x₂ x (sym e))
    tag-by _ _ _ _ (vqd _ m₁ x₁ _) (vval _ x) e = ⊥-elim (end-src m₁ x₁ x e)
    tag-by F m _ h (vqd {q₁} R₁ m₁ {c} x₁ _) (vqd {q₂} R₂ m₂ x₂ _) refl = go F h (qd-waited m refl (end-src m₁ x₁))
      where
        go : ∀ F → Under F _ → (Σ ℕ λ j → (Σ A λ a → Values.Nth oM j _ a) × Waited j c) → qSt R₁ c ≡ qSt R₂ c
        go zero     h₁ (_ , (_ , nth) , _) = ⊥-elim (n≮0 (h₁ nth))
        go (suc F₁) h₁ (j , (_ , nth) , j′ , lt , q′ , a′ , nth′ , (st , y) , _) =
          fin (end-tag (NT.nth-val nth′) st y m₁ x₁) (end-tag (NT.nth-val nth′) st y m₂ x₂)
          where
            fin : q₁ ≡ q′ → q₂ ≡ q′ → qSt R₁ c ≡ qSt R₂ c
            fin refl refl =
              trans (qd-stE R₁ x₁) (trans (cong (_⊕ [ ix 1 ]) (end-same R₁ R₂ (proj₂ (tag-seat m₁ m₂)) IH x₁ x₂))
                                            (sym (qd-stE R₂ x₂)))
              where
                IH = tag-one F₁ m₁ m₂ (λ n₃ → subst (_< F₁) (sym (NT.nth-inj n₃ nth′)) (≤-trans lt (≤-pred (h₁ nth))))

    -- A tag's records are elaborated alike.
    tag-stE : ∀ {q R R′} → (q , R) ∈ Tags → (q , R′) ∈ Tags → LaneRec.stE R ≡ LaneRec.stE R′
    tag-stE m m′ = go (rec-sub m)
      where
        go : _ → _
        go (j , _ , _ , (nth , _) , _) = tag-one (suc j) m m′ (λ n₃ → subst (_< suc j) (sym (NT.nth-inj n₃ nth)) ≤-refl)

    ----------------------------------------------------------------------
    -- WHERE THE ELABORATED LANES ARE SUBSCRIBED.

    -- A value's own lane, under its image.
    own-stE : ∀ {q a} (xo : oM q (out a)) → LaneRec.seat (RCc xo) ≡ q → LaneRec.stE (RCc xo) ≡ val* q ⊕ [ ix 1 ]
    own-stE {q} xo = go (rc-view xo)
      where
        go : ∀ {R} → View q R → LaneRec.seat R ≡ q → LaneRec.stE R ≡ val* q ⊕ [ ix 1 ]
        go (vval _ x)     _ = st*-val x
        go (vqd _ m x _)  e = ⊥-elim (end-src m x xo e)

    -- A queued lane, under its waited-on end's image.
    behind-stE : ∀ {q a q′ a′ c} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → LaneRec.seat (RCc xo) ≡ c
               → Started xo′ → TR (LaneRec.tab (RCc xo′)) c end → LaneRec.stE (RCc xo) ≡ lφ (RCc xo′) c ⊕ [ ix 1 ]
    behind-stE {q} {q′ = q′} {c = c} xo xo′ es st y = go (rc-view xo) es
      where
        m′ = rc-tag xo′ st
        go : ∀ {R} → View q R → LaneRec.seat R ≡ c → LaneRec.stE R ≡ lφ (RCc xo′) c ⊕ [ ix 1 ]
        go (vval _ x)      refl = ⊥-elim (end-src m′ y x refl)
        go (vqd R₁ m₁ x _) refl = fin m₁ (end-tag xo′ st y m₁ x)
          where
            fin : ∀ {q₁} → (q₁ , R₁) ∈ Tags → q₁ ≡ q′ → qSt R₁ c ≡ lφ (RCc xo′) c ⊕ [ ix 1 ]
            fin m₁′ refl =
              trans (qd-stE R₁ x) (cong (_⊕ [ ix 1 ])
                (trans (end-same R₁ (RCc xo′) (proj₂ (tag-seat m₁′ m′)) (tag-stE m₁′ m′) x y)
                       (sym (cong (λ b → if b then LaneRec.endImage (RCc xo′) c else LaneRec.outImage (RCc xo′) c) (endAt-I (LaneRec.tab (RCc xo′)) y)))))

    -- And their subscriptions with their lanes' hidden steps.
    cc-own* : ∀ {q a} (xo : oM q (out a)) → LaneRec.seat (RCc xo) ≡ q
            → Σ (List Label) λ ls* → laneX (LaneRec.stE (RCc xo)) ≡ val* q ⊕ˡ (ix 1 ∷ ls*)
    cc-own* {q} xo e = ix 0 ∷ ix 1 ∷ laneXt (val* q ⊕ [ ix 1 ]) , cong laneX (own-stE xo e)

    cc-behind* : ∀ {q a q′ a′ c} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → LaneRec.seat (RCc xo) ≡ c
               → RTc xo′ c end → Σ (List Label) λ ls* → laneX (LaneRec.stE (RCc xo)) ≡ lφ (RCc xo′) c ⊕ˡ (ix 1 ∷ ls*)
    cc-behind* {c = c} xo xo′ e (st , y) = ix 0 ∷ ix 1 ∷ laneXt (lφ (RCc xo′) c ⊕ [ ix 1 ]) , cong laneX (behind-stE xo xo′ e st y)
