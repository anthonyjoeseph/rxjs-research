{-# OPTIONS --safe --guardedness #-}

-- THE PLAIN MERGE'S SEATING, ORDERED, AND ITS PARTS: `MergeParts` over
-- the seating each lane has under its value's row, and where the merge
-- ends as its image does.
module simultaneous.MergeSeats where

open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; _≼_; _≺_; Ev; out; skip; end; Ended; module Joining)
open import simultaneous.PosDown using (Aside)
open import simultaneous.Readings using (instantOf)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-snoc)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≼-≺-≺; ≺-ext)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; Corr; nl-ev)
open import simultaneous.TableKit using (TR; m-ss; m-ee; ends) renaming (M to Matches)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TablePos using (asRow; Mode; Ren; _⊕ˡ_; inst-ˡ; Twin; twin-sym; twin-ext)
open import simultaneous.TableDen using (Admits; Aligned)
open import simultaneous.TableFair using (LinkedOn; Parts; Fair; good; Good; fair-ext; Seated; abroad)
open import simultaneous.SibFair using (sib-twin)
open import simultaneous.OwnSib using (own-sib)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps; Out; RestAt; rel-twin; rel-pre)
open import simultaneous.LaneEndSched using (laneXt; laneX)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)
open import Data.List.Relation.Unary.Any using () renaming (map to any-map)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.MergeCorr using (dec; module MergeCorr)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.SeatUnder using (module SeatUnder)

module MergeSeats {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ ρι ρ* env p p* ad ad* hiding (∧-l; ∧-r; outᵇ-t; outAt-t; outAt-E)

  -- THE MERGE'S SEATING, ORDERED: each lane subscribes under its value's
  -- row, so the source's other rows are fair to it (`below`), and through
  -- it another lane's rows (`lanes-fair₁`); its value's marker is a child
  -- beside its own subscription (`lane-sib`).
  module MergeSeat (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
                   (J : MergeCorr.Joiners.Joiner n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk
    open Joins J
    open LaneCorr.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls using (lZs; lφ-ˡ)
    open MergeParts.SeatOrdOf n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk mergeSeat J using (SeatOrd; module SeatOrd)
    open SeatUnder.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk mergePlain using (SrcClear; mkSrcClear; mkClear; LParts; src-after)
    open Seating mergeSeat using (RT; RT*)

    LS : Pos → List Label
    LS st = ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ laneXt st

    LFair : Pos → Mode → Pos → Pos → Set₁
    LFair q = Fair (maps env) ρ (q ⊕ [ ix 1 ]) (laneX (st* q))

    -- A value's lane subscribes under its row's image.
    lx-eq : ∀ {q a} → oM q (out a) → RO.φ q ⊕ˡ (sub c₁ ∷ LS (st* q)) ≡ laneX (st* q)
    lx-eq {q} xo = subst (λ z → RO.φ q ⊕ˡ (sub c₁ ∷ LS z) ≡ laneX z) (sym (st*-val (proj₁ (mg-valAt xo)))) refl

    -- The source's other rows, and its puts, fair to a value's lane.
    below : ∀ {q a} → oM q (out a) → Parts (maps env) ρ (Out.rel Os) (q ⊕ [ ix 1 ]) (laneX (st* q)) (λ k → ¬ k ≡ q)
    below {q} xo =
      subst (λ z → Parts (maps env) ρ (Out.rel Os) (q ⊕ [ ix 1 ]) z (λ k → ¬ k ≡ q)) (lx-eq xo)
        (RestAt.fair-below (Out.rest Os) xo tt (nl-ev RO.corr xo (λ ())) (ix 1) [] (sub c₁) (LS (st* q)))

    -- A value's other children, fair to its lane.
    lane-sib : ∀ {q a} → oM q (out a) → ∀ j → ¬ j ≡ 1 → LFair q asRow (q ⊕ [ ix j ]) (val* q ⊕ [ ix j ])
    lane-sib {q} xo j nj =
      subst (λ w → Fair (maps env) ρ (q ⊕ [ ix 1 ]) w asRow (q ⊕ [ ix j ]) (val* q ⊕ [ ix j ])) (lx-eq xo)
        (own-sib (Out.rest Os) xo tt (nl-ev RO.corr xo (λ ())) j (sub c₁) (ix 1 ∷ ix 0 ∷ ix j ∷ []) (ix 1) [] (sub c₁) (LS (st* q)) tw)
      where
        v = val* q
        tw : Twin (q ⊕ [ ix j ]) (v ⊕ [ ix j ]) (q ⊕ [ ix 1 ]) (RO.φ q ⊕ˡ (sub c₁ ∷ LS (st* q)))
        tw = subst (Twin (q ⊕ [ ix j ]) (v ⊕ [ ix j ]) (q ⊕ [ ix 1 ])) (trans (cong laneX (sym (st*-val (proj₁ (mg-valAt xo))))) (sym (lx-eq xo)))
               (twin-ext [] [] [] (ix 0 ∷ ix 1 ∷ laneXt (v ⊕ [ ix 1 ])) (sib-twin q v nj))

    -- Two lanes' subscriptions, each another part's from the other.
    lane-good : ∀ {q a q′ a′} → oM q (out a) → oM q′ (out a′) → ¬ q′ ≡ q
              → Good (maps env) ρ (q′ ⊕ [ ix 1 ]) (laneX (st* q′)) (q ⊕ [ ix 1 ]) (laneX (st* q))
    lane-good {q} xo xo′ ne = good (seen xo′ xo (λ e → ne (sym e))) (seen xo xo′ ne)
      (abroad (subst (Seated (maps env) ρ (q ⊕ [ ix 1 ])) (lx-eq xo) (RestAt.own-seat (Out.rest Os) xo tt (nl-ev RO.corr xo (λ ())) (ix 1) [] (sub c₁) (LS (st* q)))))
      where
        seen : ∀ {q a q′ a′} → oM q (out a) → oM q′ (out a′) → ¬ q′ ≡ q
             → Fair (maps env) ρ (q ⊕ [ ix 1 ]) (laneX (st* q)) asRow (q′ ⊕ [ ix 1 ]) (laneX (st* q′))
        seen {q} {q′ = q′} x x′ n =
          subst (Fair (maps env) ρ (q ⊕ [ ix 1 ]) (laneX (st* q)) asRow (q′ ⊕ [ ix 1 ])) (lx-eq x′)
            (proj₁ (below x) (ix 1 ∷ []) (sub c₁ ∷ LS (st* q′)) x′ tt (nl-ev RO.corr x′ (λ ())) n)

    -- A lane's subscription lies after the merge's, in its instant as
    -- its value's.
    mg-sub-after : ∀ {q a} (xo : oM q (out a)) → p ≺ (q ⊕ [ ix 1 ]) × c₁ ≺ laneX (st* q)
    mg-sub-after {q} xo = ≼-≺-≺ {p} {q} {q ⊕ [ ix 1 ]} (RO.after xo) (≺-ext q [])
                          , subst (c₁ ≺_) (lx-eq xo) (src-after xo tt (nl-ev RO.corr xo (λ ())) (sub c₁ ∷ LS (st* q)))

    mg-sub-inst : ∀ {q a} (xo : oM q (out a))
                → (instantOf (q ⊕ [ ix 1 ]) ≡ instantOf p ⇔ instantOf (laneX (st* q)) ≡ instantOf c₁)
    mg-sub-inst {q} xo = mk⇔ to′ from′
      where
        HS = Corr.home RO.corr xo tt (nl-ev RO.corr xo (λ ()))
        i-S* : instantOf (laneX (st* q)) ≡ instantOf (RO.φ q)
        i-S* = trans (inst-ˡ (st* q) (ix 0 ∷ ix 1 ∷ laneXt (st* q))) (trans (cong instantOf (st*-val (proj₁ (mg-valAt xo))))
                 (trans (inst-⊕ (val* q) [ ix 1 ]) (inst-ˡ (RO.φ q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []))))
        to′ : instantOf (q ⊕ [ ix 1 ]) ≡ instantOf p → instantOf (laneX (st* q)) ≡ instantOf c₁
        to′ e = trans i-S* (trans (Equivalence.from HS (trans (sym (inst-⊕ q [ ix 1 ])) e)) (sym ic₁))
        from′ : instantOf (laneX (st* q)) ≡ instantOf c₁ → instantOf (q ⊕ [ ix 1 ]) ≡ instantOf p
        from′ e = trans (inst-⊕ q [ ix 1 ]) (Equivalence.to HS (trans (sym i-S*) (trans e ic₁)))

    -- Another lane's rows and puts, fair to a value's lane.
    lanes-fair₁ : ∀ {q a q′ a′} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → ¬ q′ ≡ q
                → LParts xo′ (q ⊕ [ ix 1 ]) (laneX (st* q)) (λ _ → ⊤)
    lanes-fair₁ {q} {q′ = q′} xo xo′ ne =
      RestAt.fair-apart (Out.rest (LaneRec.lane (RC xo′))) (lane-good xo xo′ ne)

    -- A value's marker is imaged in its elaborated lane's subscription's
    -- instant.
    mg-seat-img : ∀ {q a} (xo : oM q (out a)) → instantOf (φ′ (q ⊕ [ ix 0 ])) ≡ instantOf (st* q)
    mg-seat-img {q} xo =
      trans (cong instantOf (mg-φ-mark xo))
        (trans (inst-⊕ (val* q) [ ix 0 ]) (trans (sym (inst-⊕ (val* q) [ ix 1 ])) (cong instantOf (sym (st*-val (proj₁ (mg-valAt xo)))))))

    -- A lane's parts all kept are kept under any predicate.
    keep-all : ∀ {q a w w* K} {xo : oM q (out a)} → LParts xo w w* (λ _ → ⊤) → LParts xo w w* K
    keep-all (r , u) = (λ zs zs* x un nl _ → r zs zs* x un nl tt) , (λ zs zs* x pu _ → u zs zs* x pu tt)

    -- A source row a value's lane subscribes under is the value's.
    src-under : ∀ {q a b e} → oM q (out a) → oM b e → b ⊑ (q ⊕ [ ix 1 ]) → b ≡ q
    src-under {q} {b = b} {e} xo x bu = go (⊑-snoc q bu)
      where
        go : b ⊑ q ⊎ b ≡ q ⊕ [ ix 1 ] → b ≡ q
        go (inj₁ bq) = dec (b ≟ᵖ q) (λ eq → eq) (λ ne → ⊥-elim (rel-pre (Out.rel Os) x xo ne bq))
        go (inj₂ eq) = ⊥-elim (RO.flat xo (subst (λ z → oM z e) eq x))

    -- The source, seen from a value's lane: its other rows from `below`,
    -- the value's own marker a child beside the lane's.
    mg-src-clear : ∀ {q a} (xo : oM q (out a)) → SrcClear (q ⊕ [ ix 1 ]) (laneX (st* q))
    mg-src-clear {q} {a} xo = mkSrcClear
      (λ zs zs* x u ne nl → proj₁ (below xo) zs zs* x u nl (λ { refl → ne (RO.func x xo) }))
      (λ zs zs* x ne pu → proj₂ (below xo) zs zs* x pu (λ { refl → ne (RO.func x xo) }))
      marks
      where
        marks : ∀ {b a′} zs zs* → oM b (out a′) → LFair q asRow ((b ⊕ [ ix 0 ]) ⊕ˡ zs) ((val* b ⊕ [ ix 0 ]) ⊕ˡ zs*)
        marks {b} zs zs* x = dec (b ≟ᵖ q)
          (λ { refl → fair-ext {u = q ⊕ [ ix 0 ]} zs zs* (lane-sib xo 0 (λ ())) })
          (λ ne → proj₁ (below xo) (ix 0 ∷ zs) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ zs*) x tt (nl-ev RO.corr x (λ ())) ne)

    mergeOrd : SeatOrd
    SeatOrd.src-clear  mergeOrd = mg-src-clear
    SeatOrd.lanes-hang mergeOrd xo xo′ ne = inj₁ (mkClear (keep-all (lanes-fair₁ xo xo′ ne)) (λ { _ _ _ _ () }))
    SeatOrd.sub-after  mergeOrd = mg-sub-after
    SeatOrd.sub-inst   mergeOrd = mg-sub-inst
    SeatOrd.seat-img   mergeOrd = mg-seat-img

  -- THE PLAIN MERGE'S PARTS, ORDERED.
  module PartsBy (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
                 (J : MergeCorr.Joiners.Joiner n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk using (oM; LnM; mergeSeat)
    open MergeCorr.Joiners.Joins n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk J using (Put′; module MJ; part)
    open MergeSeat Os Ls al lk J public
    open MergeParts.SeatParts n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk mergeSeat J mergeOrd public

  -- THE PLAIN MERGE'S END, decided as its image's.
  module PartsOrd (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    open MergeCorr.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk
    open LaneCorr.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls using (lane-corr)
    open PartsBy Os Ls al lk mergeJ

    lane-of-val* : ∀ {q a l e′} → oM q (out a) → LM* a (val* q ⊕ [ ix 1 ]) l e′ → LM* a (st* q) l e′
    lane-of-val* {q} {a} {l} {e′} xo y = subst (λ z → LM* a z l e′) (sym (st*-val (proj₁ (mg-valAt xo)))) y

    lend-row : ∀ {q a c} → oM q (out a) → LM a (q ⊕ [ ix 1 ]) c end → Σ (Ev B) λ e → TR (Pd (mergeᶠ nothing)) c e × Unpinned e
    lend-row {c = c} xo y =
      dec (done? c) (λ d → end , j← (Joining.lend xo tt (y , lane-past xo y) (λ ()) (λ ()) d) tt , tt)
                      (λ nd → skip , j← (Joining.lpass xo tt (y , lane-past xo y) (λ ()) (λ ()) nd) tt , tt)

    -- A value orders against a source row as its image does.
    vo-src : ∀ {c e₀} → oM c e₀ → (∀ {a′} → ¬ e₀ ≡ out a′) → Unpinned e₀ → ¬ RO.Late c
           → ∀ {q a} → oM q (out a) → (q ≺ c ⇔ val* q ≺ φ′ c)
    vo-src {c} x ne u nl {q} {a} xo =
      mk⇔ (λ lt → subst (val* q ≺_) (sym φc) (Equivalence.to tw lt)) (λ lt → Equivalence.from tw (subst (val* q ≺_) φc lt))
      where
        φc : φ′ c ≡ RO.φ c ⊕ˡ srcZs (RO.φ c)
        φc = trans (mg-φ-src x ne u) (srcAt-ˡ (RO.φ c))
        tw : (q ≺ c ⇔ val* q ≺ (RO.φ c ⊕ˡ srcZs (RO.φ c)))
        tw = proj₁ (twin-ext [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) [] (srcZs (RO.φ c))
                      (rel-twin (Out.rest Os) xo x tt u (nl-ev RO.corr xo (λ ())) nl
                        (λ eq → ne (RO.func x (subst (λ z → oM z (out a)) eq xo)))))

    -- Two values order as their images.
    val-twin : ∀ {q a q′ a′} → oM q (out a) → oM q′ (out a′) → ¬ q ≡ q′ → Twin q (val* q) q′ (val* q′)
    val-twin xo xo′ ne =
      twin-ext [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])
        (rel-twin (Out.rest Os) xo xo′ tt tt (nl-ev RO.corr xo (λ ())) (nl-ev RO.corr xo′ (λ ())) ne)

    val≺ : ∀ {q a q′ a′} → oM q (out a) → oM q′ (out a′) → (q ≺ q′ ⇔ val* q ≺ val* q′)
    val≺ {q} {q′ = q′} xo xo′ = dec (q ≟ᵖ q′) same-v (λ ne → proj₁ (val-twin xo xo′ ne))
      where
        same-v : q ≡ q′ → (q ≺ q′ ⇔ val* q ≺ val* q′)
        same-v refl = mk⇔ (λ lt → ⊥-elim (≺-irrefl {q} lt)) (λ lt → ⊥-elim (≺-irrefl {val* q} lt))

    val-inj : ∀ {q a q′ a′} → oM q (out a) → oM q′ (out a′) → val* q ≡ val* q′ → q ≡ q′
    val-inj {q} {q′ = q′} xo xo′ eq = dec (q ≟ᵖ q′) (λ e → e) (λ ne → ⊥-elim (v-apart (val-twin xo xo′ ne)))
      where
        v-apart : Twin q (val* q) q′ (val* q′) → ⊥
        v-apart (_ , _ , _ , _ , na , _) = na (subst (val* q ⊑_) eq (⊑-refl (val* q)))

    -- Another value is fair to a lane (`below`).
    val-fair-lane : ∀ {q a q′ a′} (xo : oM q (out a)) → oM q′ (out a′) → ¬ q′ ≡ q
                  → Fair (maps env) ρ (q ⊕ [ ix 1 ]) (laneX (st* q)) asRow q′ (val* q′)
    val-fair-lane xo x′ ne = proj₁ (below xo) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) x′ tt (nl-ev RO.corr x′ (λ ())) ne

    -- A lane's shown row, another value, and their images.
    row-twin : ∀ {q a k e q₂ a₂} (xo : oM q (out a)) → LM a (q ⊕ [ ix 1 ]) k e → Unpinned e → ¬ RL (RC xo) k
             → oM q₂ (out a₂) → ¬ q₂ ≡ q → Twin k (lφ (RC xo) k) q₂ (val* q₂)
    row-twin {q} {k = k} {q₂ = q₂} xo y un nl xo₂ ne =
      twin-sym (subst (Twin q₂ (val* q₂) k) (sym (lφ-ˡ (RC xo) k)) (twin-ext [] [] [] (lZs (RC xo) k)
        (RestAt.twin (Out.rest (LaneRec.lane (RC xo)))
           (proj₁ (below xo) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) xo₂ tt (nl-ev RO.corr xo₂ (λ ())) ne) y un nl)))

    row< : ∀ {q a k e q₂ a₂} (xo : oM q (out a)) → LM a (q ⊕ [ ix 1 ]) k e → Unpinned e → ¬ RL (RC xo) k
         → oM q₂ (out a₂) → ¬ q₂ ≡ q → (k ≺ q₂ ⇔ lφ (RC xo) k ≺ val* q₂)
    row< xo y un nl xo₂ ne = proj₁ (row-twin xo y un nl xo₂ ne)

    -- A lane's put, another value, and its image.
    val-ahead : ∀ {q a k e l′ q₂ a₂} (xo : oM q (out a)) → LM a (q ⊕ [ ix 1 ]) k e
              → Rel.Put (Out.rel (LaneRec.lane (RC xo))) k l′ → oM q₂ (out a₂) → ¬ q₂ ≡ q → Aside k l′ q₂ (val* q₂)
    val-ahead xo y P xo₂ ne =
      RestAt.put-ahead (Out.rest (LaneRec.lane (RC xo)))
        (proj₁ (below xo) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) xo₂ tt (nl-ev RO.corr xo₂ (λ ())) ne) y P

    -- Another value before a lane's shown row exactly where its image is
    -- before the row's.
    row> : ∀ {q a k e q₂ a₂} (xo : oM q (out a)) → LM a (q ⊕ [ ix 1 ]) k e → Unpinned e → ¬ RL (RC xo) k
         → oM q₂ (out a₂) → ¬ q₂ ≡ q → (q₂ ≺ k ⇔ val* q₂ ≺ lφ (RC xo) k)
    row> xo y un nl xo₂ ne = proj₁ (twin-sym (row-twin xo y un nl xo₂ ne))

    -- A value orders against a lane's row as its image does: its own
    -- lane's past both, another's as the lane's record orders them.
    vo-lane : ∀ {q₁ a₁ c} (xo₁ : oM q₁ (out a₁)) → LM a₁ (q₁ ⊕ [ ix 1 ]) c end → (q₁ ⊕ [ ix 1 ]) ≺ c
            → ∀ {q a} → oM q (out a) → (q ≺ c ⇔ val* q ≺ φ′ c)
    vo-lane {q₁} {c = c} xo₁ y ly {q} xo = dec (q ≟ᵖ q₁) own-l other-l
      where
        own-l : q ≡ q₁ → (q ≺ c ⇔ val* q ≺ φ′ c)
        own-l refl =
          mk⇔ (λ _ → ≺-trans {val* q} {st* q} {φ′ c} (subst (val* q ≺_) (sym (st*-val (proj₁ (mg-valAt xo₁)))) (≺-ext (val* q) []))
                       (subst (st* q ≺_) (sym (lane-φ xo₁ y ly)) (lane-past* xo₁ (lane-end* xo₁ y))))
              (λ _ → ≺-trans {q} {q ⊕ [ ix 1 ]} {c} (≺-ext q []) ly)
        other-l : ¬ q ≡ q₁ → (q ≺ c ⇔ val* q ≺ φ′ c)
        other-l ne = proj₁ (twin-lane xo₁ y ly (RestAt.twin (Out.rest (LaneRec.lane (RC xo₁)))
                     (proj₁ (below xo₁) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) xo tt (nl-ev RO.corr xo (λ ())) ne) y tt (nl-ev (lane-corr (RC xo₁)) y (λ ()))))

    -- A JOIN ON THE MERGE'S SEATING ENDS AS ITS IMAGE DOES, whatever its
    -- joiner, where a value's lane is cut off exactly where its image's
    -- is: the merge's order facts carry every part, and the joiner enters
    -- only through which lanes run and where each is cut off.
    module DoneBy (J : Joiner)
                  (off→ : ∀ {q a c} → (∀ {q′ a′} → oM q′ (out a′) → (q′ ≺ c ⇔ val* q′ ≺ φ′ c))
                        → oM q (out a) → Joiner.Off J q c → Joiner.Off* J (val* q) (φ′ c))
                  (off← : ∀ {q a c} → (∀ {q′ a′} → oM q′ (out a′) → (q′ ≺ c ⇔ val* q′ ≺ φ′ c))
                        → oM q (out a) → Joiner.Off* J (val* q) (φ′ c) → Joiner.Off J q c) where
      module DJ = Joins J

      -- A JOIN ENDS AS ITS IMAGE DOES, at a merge row each value orders
      -- against as its image does: the outer's end by its image's, each
      -- lane's by its image's (`lane-end*`, `Corr.shown←`), placed alike by
      -- the parts' order (`≼-img`).
      done-at : ∀ {c e} → TR (Pd (mergeᶠ nothing)) c e → Unpinned e → ¬ Late′ c
              → (∀ {q a} → oM q (out a) → (q ≺ c ⇔ val* q ≺ φ′ c))
              → DJ.MJ.J.Done c ⇔ DJ.MJ*.J.Done (φ′ c)
      done-at {c} x un nl vo = mk⇔ to from
        where
          ord : ∀ {k} → (Σ (Ev B) λ e′ → TR (Pd (mergeᶠ nothing)) k e′ × Unpinned e′) → ¬ Late′ k → (k ≼ c ⇔ φ′ k ≼ φ′ c)
          ord (_ , x₀ , un₀) nl₀ = ≼-img x₀ x un₀ un nl₀ nl

          img-lane : ∀ {q a} (xo : oM q (out a)) → Ended (LnM q a) c → Ended (LnM* (val* q) a) (φ′ c)
          img-lane xo (c₀ , (y , ly) , le) =
            lφ (RC xo) c₀ , mg-lane-at* xo (lane-end* xo y)
            , subst (_≼ φ′ c) (lane-φ xo y ly) (Equivalence.to (ord (lend-row xo y) (lane-end-late xo y ly)) le)

          lane-of : ∀ {q* a*} → (Σ Pos λ q → Σ A λ a → oM q (out a) × q* ≡ val* q) → oM* q* (out a*) → DJ.Runs* q* → q* ≺ φ′ c
                  → ¬ DJ.Off* q* (φ′ c)
                  → (∀ {q a} → oM q (out a) → DJ.Runs q → q ≺ c → ¬ DJ.Off q c → Ended (LnM q a) c) → Ended (LnM* q* a*) (φ′ c)
          lane-of (q , a , xo , refl) xo* r* lt* nc* ls =
            subst (λ a′ → Ended (LnM* (val* q) a′) (φ′ c)) (sym (each-func xo* (each-row xo)))
              (img-lane xo (ls xo (DJ.runs← xo r*) (Equivalence.from (vo xo) lt*) (λ cu → nc* (off→ vo xo cu))))

          to : DJ.MJ.J.Done c → DJ.MJ*.J.Done (φ′ c)
          to ((c₀ , x₀ , le) , ls) =
            (srcφ c₀ , each-end (s*-end x₀) , subst (_≼ φ′ c) (mg-φ-src x₀ (λ ()) tt) (Equivalence.to (ord (oend-row x₀) (end-late x₀)) le))
            , (λ xo* r* lt* nc* → lane-of (mg-val← xo*) xo* r* lt* nc* ls)

          lane-from : ∀ {q a l₀} (xo : oM q (out a)) → l₀ ≼ φ′ c
                    → (Σ Pos λ k → Σ (Ev B) λ e₀ → l₀ ≡ lφ (RC xo) k × LM a (q ⊕ [ ix 1 ]) k e₀ × Unpinned e₀ × ¬ RL (RC xo) k × Matches e₀ end)
                    → Ended (LnM q a) c
          lane-from {q} {a} xo le* (k , e₀ , eq , yk , un₀ , _ , mt) =
            k , (y , ly) , Equivalence.from (ord (lend-row xo y) (lane-end-late xo y ly)) (subst (_≼ φ′ c) (trans eq (sym (lane-φ xo y ly))) le*)
            where
              y = subst (LM a (q ⊕ [ ix 1 ]) k) (ends un₀ mt) yk
              ly = lane-past xo y

          lane-back : ∀ {q a} (xo : oM q (out a)) → Ended (LnM* (val* q) a) (φ′ c) → Ended (LnM q a) c
          lane-back xo (l₀ , (y* , _) , le*) = lane-from xo le* (Corr.shown← (lane-corr (RC xo)) (lane-of-val* xo y*) tt)

          o-back : ∀ {l₀} → l₀ ≼ φ′ c → (Σ Pos λ c₀ → oM c₀ end × l₀ ≡ srcφ c₀) → Ended oM c
          o-back le* (c₀ , x₀ , eq) =
            c₀ , x₀ , Equivalence.from (ord (oend-row x₀) (end-late x₀)) (subst (_≼ φ′ c) (trans eq (sym (mg-φ-src x₀ (λ ()) tt))) le*)

          from : DJ.MJ*.J.Done (φ′ c) → DJ.MJ.J.Done c
          from ((l₀ , x₀* , le*) , ls*) =
            o-back le* (each-end← x₀*)
            , (λ xo r lt nc → lane-back xo (ls* (each-row xo) (DJ.runs→ xo r) (Equivalence.to (vo xo) lt) (λ cu* → nc (off← vo xo cu*))))

      done-src : ∀ {c} → oM c end → DJ.MJ.J.Done c ⇔ DJ.MJ*.J.Done (srcφ c)
      done-src {c} x =
        subst (λ z → DJ.MJ.J.Done c ⇔ DJ.MJ*.J.Done z) (mg-φ-src x (λ ()) tt)
          (done-at (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) (end-late x)
             (λ {q} {a} → vo-src x (λ ()) tt (nl-ev RO.corr x (λ ())) {q} {a}))
        where r = oend-row x

      -- The lane's record as the seated joiner spells it, which only this
      -- module converts cheaply.
      done-lane : ∀ {q a c} (xo : oM q (out a)) → LM a (q ⊕ [ ix 1 ]) c end → (q ⊕ [ ix 1 ]) ≺ c
                → DJ.MJ.J.Done c ⇔ DJ.MJ*.J.Done (lφ (MergeParts.SeatOrdOf.RC n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk mergeSeat J xo) c)
      done-lane {c = c} xo y ly =
        subst (λ z → DJ.MJ.J.Done c ⇔ DJ.MJ*.J.Done z) (DJ.lane-φ xo y ly)
          (done-at (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) (lane-end-late xo y ly) (λ {q′} {a′} → vo-lane xo y ly {q′} {a′}))
        where r = lend-row xo y

    open DoneBy mergeJ (λ _ _ ()) (λ _ _ ()) using (done-src; done-lane) public
