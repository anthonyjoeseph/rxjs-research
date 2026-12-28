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

open import simultaneous.LaneEndSched using (laneX; laneXt; readerR)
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
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (does)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_; Label; sub; last)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (_≺_; out; end; module Values)
open import denotation.Up using (up)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren; Tab; _⊕ˡ_)
open import simultaneous.TableDen using (Admits; Aligned; tab-at)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps)
open import quickcheck.Tabled.Exact.Base using (≟-true; ≟-refl)
open import simultaneous.SeatRecs using (maybe-∈; no-just)
open import simultaneous.MergeHeld using (module MergeHeld; lastWith-h; lastWith-some)
open import simultaneous.TableFlat using (lastWith; lastWith-∈)
open import simultaneous.MergeCorr using (module MergeCorr)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)

open import simultaneous.ConcatSeat using (module ConcatSeat)

module ConcatRecs {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open ConcatSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (entriesAt)

  module Records {Sp} (Os : Src Sp) (Ls : Lanes) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
              (k : ℕ) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)
    open ConcatSeat.Seat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk k

    -- The tagged records.
    Tags : ∀ N → List (Pos × LaneRec N)
    Tags N = SR.recsT N (entriesAt k N) []

    data View (N : ℕ) (q : Pos) : LaneRec N → Set₁ where
      vval : ∀ a (x : TR (S N) q (out a)) → View N q (valRec N (valAt q a x))
      vqd  : ∀ {q₁} R₁ → (q₁ , R₁) ∈ Tags N → ∀ {c} (x : TR (LaneRec.tab R₁) c end) a → View N q (queuedRec N R₁ x a)

    -- A record before a place is one of the listing's.
    before-tag : ∀ N {pre e₀ post R} → entriesAt k N ≡ pre ++ e₀ ∷ post → R ∈ SR.recs N pre [] → Σ Pos λ q₁ → (q₁ , R) ∈ Tags N
    before-tag N {pre} {e₀} {post} {R} eq m = go (∈-map⁻ proj₂ (subst (R ∈_) (SR.recs-T N pre []) m))
      where
        go : (Σ (Pos × LaneRec N) λ t → t ∈ SR.recsT N pre [] × R ≡ proj₂ t) → Σ Pos λ q₁ → (q₁ , R) ∈ Tags N
        go ((q₁ , _) , mt , refl) = q₁ , fin (SR.recsT-⁻ N pre mt)
          where
            fin : SR.Built N pre [] q₁ R → (q₁ , R) ∈ Tags N
            fin (pre₁ , j , a , ss , post₁ , refl , _ , sm , h) =
              subst (λ es → (q₁ , R) ∈ SR.recsT N es []) (sym (trans eq (++-assoc pre₁ _ (e₀ ∷ post)))) (SR.recsT-⁺ N pre₁ sm h)

    -- One's view at each choice, over its parts as variables.
    view-val : ∀ N {q q′ a′} (x : TR (S N) q′ (out a′)) → q′ ≡ q → View N q (valRec N (valAt q′ a′ x))
    view-val N x refl = vval _ x

    view-true : ∀ N {q R} → (Σ (ValAt N) λ v → valAtPos N q ≡ just v × R ≡ valRec N v) → View N q R
    view-true N {q} (valAt q′ a′ x , e , eq) =
      subst (View N q) (sym eq) (view-val N x (≟-true {q′} {q} (lastWith-h (λ v′ → does (ValAt.q v′ ≟ᵖ q)) (valsAt N) e)))

    view-false : ∀ N {q a acc c R} → (∀ {R₁} → R₁ ∈ acc → Σ Pos λ q₁ → (q₁ , R₁) ∈ Tags N)
               → (Σ (Σ (LaneRec N) λ R₁ → TR (LaneRec.tab R₁) c end) λ w → waitedOn acc c ≡ just w × R ≡ queuedRec N (proj₁ w) (proj₂ w) a) → View N q R
    view-false N {q} {a} {acc} tg ((R₁ , x) , e , eq) = subst (View N q) (sym eq) (vqd R₁ (proj₂ (tg (waitedOn-∈ acc e))) x a)

    view-by : ∀ N {q a acc st R} b → (∀ {R₁} → R₁ ∈ acc → Σ Pos λ q₁ → (q₁ , R₁) ∈ Tags N) → R ∈ oneBy N q a acc st b → View N q R
    view-by N {q} true _ m = view-true N (maybe-∈ {g = valRec N} (valAtPos N q) m)
    view-by N {q} {a} {acc} {st} false tg m = view-false N tg (maybe-∈ {g = λ w → queuedRec N (proj₁ w) (proj₂ w) a} (waitedOn acc (up st)) m)

    view-of : ∀ N {q R} → (q , R) ∈ Tags N → View N q R
    view-of N {q} m = go (SR.recsT-⁻ N (entriesAt k N) m)
      where
        go : ∀ {R} → SR.Built N (entriesAt k N) [] q R → View N q R
        go (pre , _ , _ , _ , _ , eq , (s′ , _) , _ , h) = view-by N (does (s′ ≟ᵖ (q ⊕ [ ix 1 ]))) (before-tag N eq) h

    -- A value's record, tagged where its lane starts, viewed anywhere.
    rc-pick : ∀ N {q a} (xo : oM N q (out a)) → (q , RCc N xo) ∈ Tags N ⊎ (lastWith (λ t → does (proj₁ t ≟ᵖ q)) (Tags N) ≡ nothing)
    rc-pick N {q} xo = go (lastWith hq (Tags N)) refl
      where
        hq : Pos × LaneRec N → Bool
        hq t = does (proj₁ t ≟ᵖ q)
        go : ∀ m → lastWith hq (Tags N) ≡ m → (q , RCc N xo) ∈ Tags N ⊎ (lastWith hq (Tags N) ≡ nothing)
        go nothing e = inj₂ e
        go (just (q′ , R′)) e =
          inj₁ (subst₂ (λ z R → (z , R) ∈ Tags N) (≟-true {q′} {q} (lastWith-h hq (Tags N) e)) (sym (rc-is N xo e)) (lastWith-∈ hq (Tags N) e))

    rc-tag : ∀ N {q a} (xo : oM N q (out a)) → Started N xo → (q , RCc N xo) ∈ Tags N
    rc-tag N {q} xo (_ , _ , sb , _) =
      [ (λ m → m) , (λ e → ⊥-elim (no-just (trans (sym e) (proj₂ (lastWith-some _ (Tags N) (proj₂ (rec-of N sb)) (≟-refl q)))))) ]′ (rc-pick N xo)

    rc-view : ∀ N {q a} (xo : oM N q (out a)) → View N q (RCc N xo)
    rc-view N {q} {a} xo = [ view-of N , (λ e → subst (View N q) (sym (rc-none N xo e)) (vval a (proj₁ (mg-valAt N xo)))) ]′ (rc-pick N xo)

    ----------------------------------------------------------------------
    -- A SEAT SAYS WHOSE LANE IT IS.

    -- No tagged record ends at a source row.
    end-src : ∀ N {q₁ R₁ c q a} → (q₁ , R₁) ∈ Tags N → TR (LaneRec.tab R₁) c end → oM N q (out a) → c ≡ q → ⊥
    end-src N {R₁ = R₁} m x xo refl = src-out N xo (proj₁ (proj₂ (proj₂ W₀))) (proj₂ (proj₂ (proj₂ W₀))) (⊑-refl _)
      where
        W₀ = seat-world N (subst (R₁ ∈_) (sym (SR.recs-T N (entriesAt k N) [])) (∈-map⁺ proj₂ m)) x

    -- A tagged record ending where a started lane does is its value's.
    end-tag : ∀ N {q₁ R₁ c q′ a′} (xo′ : oM N q′ (out a′)) → Started N xo′ → TR (LaneRec.tab (RCc N xo′)) c end
            → (q₁ , R₁) ∈ Tags N → TR (LaneRec.tab R₁) c end → q₁ ≡ q′
    end-tag N {q₁} {R₁} {c} {q′} xo′ st y m x =
      ≟-true {q₁} {q′} (trans (sym (held-by-c N (λ m′ → endAt m′ c) (λ {m′} → endAt-I m′) (λ {m′} h → end , endAt-E m′ h) xo′ st y (rc-after N xo′ y) m))
                              (endAt-I (LaneRec.tab R₁) x))

    -- A tag's records are seated alike, for one value.
    tag-seat : ∀ N {q R R′} → (q , R) ∈ Tags N → (q , R′) ∈ Tags N → LaneRec.seat R ≡ LaneRec.seat R′ × LaneRec.a R ≡ LaneRec.a R′
    tag-seat N {q} {R} {R′} m m′ = go (rec-sub N m) (rec-sub N m′)
      where
        Subbed : LaneRec N → Set
        Subbed R₀ = Σ ℕ λ j → Σ Pos λ s₂ → Σ A λ a₂ → CB.BN.Sub N j q s₂ a₂ × LaneRec.st R₀ ≡ s₂ × LaneRec.a R₀ ≡ a₂
        go : Subbed R → Subbed R′ → LaneRec.seat R ≡ LaneRec.seat R′ × LaneRec.a R ≡ LaneRec.a R′
        go (i , s₁ , a₁ , sb₁ , st₁ , e₁) (j , s₂ , a₂ , sb₂ , st₂ , e₂) =
          ⊕-injˡ (LaneRec.seat R) (LaneRec.seat R′) (trans st₁ (trans (sym (proj₁ sl)) (sym st₂))) , trans e₁ (trans (sym (proj₂ sl)) (sym e₂))
          where sl = same-lane N {i} {j} {q} {a₁} {a₂} {s₁} {s₂} sb₁ sb₂

    -- A queued tagged record's seat ends a started lane of a lower level.
    qd-waited : ∀ N {q R c} → (q , R) ∈ Tags N → LaneRec.seat R ≡ c → (∀ {a} → oM N q (out a) → c ≡ q → ⊥)
              → Σ ℕ λ j → (Σ A λ a → Values.Nth (oM N) j q a) × Waited N j c
    qd-waited N {q} {R} {c} m es ns = go (rec-sub N m)
      where
        go : (Σ ℕ λ j → Σ Pos λ s₂ → Σ A λ a₂ → CB.BN.Sub N j q s₂ a₂ × LaneRec.st R ≡ s₂ × LaneRec.a R ≡ a₂) → _
        go (j , s₂ , a₂ , (nth , sts) , st≡ , _) = shape (SO.start-shape N sts)
          where
            shape : s₂ ≡ q ⊕ [ ix 1 ] ⊎ Σ Pos (λ c′ → s₂ ≡ c′ ⊕ [ ix 1 ] × q ≺ c′ × CB.BN.Kth N (_≡ c′) (CB.BN.Sched N j) 0) → _
            shape (inj₁ e) = ⊥-elim (ns (NT.nth-val N nth) (trans (sym es) (⊕-injˡ (LaneRec.seat R) q (trans st≡ e))))
            shape (inj₂ (c′ , e , _ , k₀)) =
              j , (a₂ , nth) , subst (Waited N j) (trans (sym (⊕-injˡ (LaneRec.seat R) c′ (trans st≡ e))) es) (waited N k₀)

    -- Two records of one value, elaborated alike, show their ends alike:
    -- both are the one end of the one elaborated lane.
    end-same : ∀ N ⦃ _ : OkAt Sp N ⦄ (R R′ : LaneRec N) → LaneRec.a R ≡ LaneRec.a R′ → LaneRec.stE R ≡ LaneRec.stE R′
             → ∀ {c} → TR (LaneRec.tab R) c end → TR (LaneRec.tab R′) c end → endImageAt R N c ≡ endImageAt R′ N c
    end-same N R R′ ea e {c} x x′ =
      end-uniq (tab-at n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f (LaneRec.a R)) k′ c′)) {ρ*c} uρ*c Dc (LaneRec.adm* R) N)
        (lane-end-at R N ⦃ LaneRec.ok R ⦄ x)
        (subst₂ (λ a st → TR (Tab n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c st N) (endImageAt R′ N c) end) (sym ea) (sym e)
          (lane-end-at R′ N ⦃ LaneRec.ok R′ ⦄ x′))

    -- A queued lane's elaborated subscription, under the waited-on end's
    -- image.
    qd-stE : ∀ N ⦃ _ : OkAt Sp N ⦄ (R : LaneRec N) {c} (x : TR (LaneRec.tab R) c end) → qSt R c ≡ endImageAt R N c ⊕ [ ix 1 ]
    qd-stE N R x = qSt-end R N ⦃ LaneRec.ok R ⦄ x

    ----------------------------------------------------------------------
    -- ONE TAG, ONE ELABORATION, by induction on the value's level.
    Under : ℕ → ℕ → Pos → Set
    Under F N q = ∀ {j a} → Values.Nth (oM N) j q a → j < F

    tag-by : ∀ F N ⦃ _ : OkAt Sp N ⦄ {q R R′} → (q , R) ∈ Tags N → (q , R′) ∈ Tags N → Under F N q
           → View N q R → View N q R′ → LaneRec.seat R ≡ LaneRec.seat R′ → LaneRec.stE R ≡ LaneRec.stE R′

    tag-one : ∀ F N ⦃ _ : OkAt Sp N ⦄ {q R R′} → (q , R) ∈ Tags N → (q , R′) ∈ Tags N → Under F N q → LaneRec.stE R ≡ LaneRec.stE R′
    tag-one F N m m′ h = tag-by F N m m′ h (view-of N m) (view-of N m′) (proj₁ (tag-seat N m m′))

    tag-by _ N _ _ _ (vval _ _) (vval _ _) _ = refl
    tag-by _ N _ _ _ (vval _ x) (vqd _ m₂ x₂ _) e = ⊥-elim (end-src N m₂ x₂ x (sym e))
    tag-by _ N _ _ _ (vqd _ m₁ x₁ _) (vval _ x) e = ⊥-elim (end-src N m₁ x₁ x e)
    tag-by F N m _ h (vqd {q₁} R₁ m₁ {c} x₁ _) (vqd {q₂} R₂ m₂ x₂ _) refl = go F h (qd-waited N m refl (end-src N m₁ x₁))
      where
        go : ∀ F → Under F N _ → (Σ ℕ λ j → (Σ A λ a → Values.Nth (oM N) j _ a) × Waited N j c) → qSt R₁ c ≡ qSt R₂ c
        go zero     h₁ (_ , (_ , nth) , _) = ⊥-elim (n≮0 (h₁ nth))
        go (suc F₁) h₁ (j , (_ , nth) , j′ , lt , q′ , a′ , nth′ , (st , y) , _) =
          fin (end-tag N xo′ st y m₁ x₁) (end-tag N xo′ st y m₂ x₂)
          where
            xo′ = NT.nth-val N nth′
            fin : q₁ ≡ q′ → q₂ ≡ q′ → qSt R₁ c ≡ qSt R₂ c
            fin refl refl =
              trans (qd-stE N R₁ x₁) (trans (cong (_⊕ [ ix 1 ]) (end-same N R₁ R₂ (proj₂ (tag-seat N m₁ m₂)) IH x₁ x₂))
                                            (sym (qd-stE N R₂ x₂)))
              where
                IH = tag-one F₁ N m₁ m₂ (λ n₃ → subst (_< F₁) (sym (NT.nth-inj N n₃ nth′)) (≤-trans lt (≤-pred (h₁ nth))))

    -- A tag's records are elaborated alike.
    tag-stE : ∀ N ⦃ _ : OkAt Sp N ⦄ {q R R′} → (q , R) ∈ Tags N → (q , R′) ∈ Tags N → LaneRec.stE R ≡ LaneRec.stE R′
    tag-stE N m m′ = go (rec-sub N m)
      where
        go : _ → _
        go (j , _ , _ , (nth , _) , _) = tag-one (suc j) N m m′ (λ n₃ → subst (_< suc j) (sym (NT.nth-inj N n₃ nth)) ≤-refl)

    ----------------------------------------------------------------------
    -- WHERE THE ELABORATED LANES ARE SUBSCRIBED.

    -- A value's own lane, under its image.
    own-stE : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → LaneRec.seat (RCc N xo) ≡ q → LaneRec.stE (RCc N xo) ≡ val* N q ⊕ [ ix 1 ]
    own-stE N {q} xo = go (rc-view N xo)
      where
        go : ∀ {R} → View N q R → LaneRec.seat R ≡ q → LaneRec.stE R ≡ val* N q ⊕ [ ix 1 ]
        go (vval _ x)     _ = st*-val x
        go (vqd _ m x _)  e = ⊥-elim (end-src N m x xo e)

    -- A queued lane, under its waited-on end's image.
    behind-stE : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ c} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → LaneRec.seat (RCc N xo) ≡ c
               → Started N xo′ → TR (LaneRec.tab (RCc N xo′)) c end → LaneRec.stE (RCc N xo) ≡ lφ (RCc N xo′) c ⊕ [ ix 1 ]
    behind-stE N {q} {q′ = q′} {c = c} xo xo′ es st y = go (rc-view N xo) es
      where
        m′ = rc-tag N xo′ st
        go : ∀ {R} → View N q R → LaneRec.seat R ≡ c → LaneRec.stE R ≡ lφ (RCc N xo′) c ⊕ [ ix 1 ]
        go (vval _ x)      refl = ⊥-elim (end-src N m′ y x refl)
        go (vqd R₁ m₁ x _) refl = fin m₁ (end-tag N xo′ st y m₁ x)
          where
            fin : ∀ {q₁} → (q₁ , R₁) ∈ Tags N → q₁ ≡ q′ → qSt R₁ c ≡ lφ (RCc N xo′) c ⊕ [ ix 1 ]
            fin m₁′ refl =
              trans (qd-stE N R₁ x) (cong (_⊕ [ ix 1 ])
                (trans (end-same N R₁ (RCc N xo′) (proj₂ (tag-seat N m₁′ m′)) (tag-stE N m₁′ m′) x y)
                       (sym (cong (λ b → if b then LaneRec.endImage (RCc N xo′) c else LaneRec.outImage (RCc N xo′) c) (endAt-I (LaneRec.tab (RCc N xo′)) y)))))

    -- And their subscriptions with their lanes' hidden steps.
    cc-own* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → LaneRec.seat (RCc N xo) ≡ q
            → Σ (List Label) λ ls* → laneX (LaneRec.stE (RCc N xo)) ≡ val* N q ⊕ˡ (ix 1 ∷ ls*)
    cc-own* N {q} xo e = ix 0 ∷ ix 1 ∷ laneXt (val* N q ⊕ [ ix 1 ]) , cong laneX (own-stE N xo e)

    cc-behind* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ c} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → LaneRec.seat (RCc N xo) ≡ c
               → RTc N xo′ c end → Σ (List Label) λ ls* → laneX (LaneRec.stE (RCc N xo)) ≡ lφ (RCc N xo′) c ⊕ˡ (ix 1 ∷ ls*)
    cc-behind* N {c = c} xo xo′ e (st , y) = ix 0 ∷ ix 1 ∷ laneXt (lφ (RCc N xo′) c ⊕ [ ix 1 ]) , cong laneX (behind-stE N xo xo′ e st y)
