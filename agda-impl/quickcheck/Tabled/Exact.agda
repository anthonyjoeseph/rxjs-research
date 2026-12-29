{-# OPTIONS --safe --guardedness #-}

-- THE LISTING IS THE EMISSION SET: an uncut listing (`quickcheck.Tabled`) holds
-- exactly the rows of the emission set approximant it mirrors, so every trace
-- the oracle compares against rxjs is read off the relation itself.
--
-- Exact, not merely sound: a listed end or skip decides an emission set predicate
-- that quantifies over the inputs' rows (`Merge.Done`, `Bounded.Queued`,
-- `Connect.Alive`, `Proper`), so it is sound only if those inputs were
-- listed completely.  A cut listing claims nothing.
module quickcheck.Tabled.Exact where

open import Data.Bool using (Bool; true; false; T; not; if_then_else_; _∧_)
open import Data.Bool.Properties using (T-≡)
open import Function.Bundles using (Equivalence)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_]; null) renaming (map to mapL)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-map⁺; ∈-map⁻)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; Later; mergeᶠ; switchᶠ; exhaustᶠ; cold; empty; of; map; scan; takeWhile; flatMap;
  connect; connected; defer)
import denotation.Events as E
open import denotation.Position using (tick; Pos; _<ᵖ_; inside; ix; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet
  using (out; skip; end; pin; EmissionSet; InE; at-out; at-skip; at-end; on-out; on-skip; Proper; Truncate; Rejoin;
  ended; late; Den; enter; After; LaneOf; MapT; map-out; map-skip; map-end; DeferT; guard; DenEnv; approx)
import denotation.EmissionSet as Tb
open import quickcheck.Tabled
  using (Row; Table; Listed; rows; short; over; laneRows; lanesShort; pastL; joinT; tableT;
  module BoundedS; concatMap; when; endAmong; proper; properᵇ; ends; allᵇ; _≼ᵇ_; values; fuel;
  horizon; walk; mapRow; mapRows; rejoinRow; rejoin; outerRow; mergeRows; connRows; takeRows;
  lanes; module MergeL; module TakeL; module ConnL; listT)
open import quickcheck.Tabled.Exact.Base
  using (Exact; Exactly; sound; complete; fromT; fromNot; offT; not-T; T-not; ∨-false; ∧-true; ∧-intro; off; or-of; or-right;
  any⁻; any⁺; any-off; all⁻; all⁺; single⁻; when⁻; when⁺; if⁻; if-t; if-f; cm⁻; cm⁺;
  values⁻; values⁺; endBy→; →endBy; endAmong-ends; proper→; →proper; lanes-from; lanes-to; past-exact; ends⁺; ends⁻)
open import adequacy.Cursor using (JoinF)
open import quickcheck.Tabled.Exact.Scan using (scan-exact)
open import quickcheck.Tabled.Exact.Switch using (switch-exact)
open import quickcheck.Tabled.Exact.Exhaust using (exhaust-exact)
open import quickcheck.Tabled.Exact.Bounded using (bounded-exact)

------------------------------------------------------------------------
-- One input

map-exact : ∀ {A B} (f : A → B) {l : Table A} {t : EmissionSet A} → Exact l t → Exact (mapRows f l) (MapT f t)
map-exact f {l} {t} ex = record { sound = s ; complete = c }
  where
    s : ∀ {q e} → (q , e) ∈ mapL (mapRow f) l → MapT f t q e
    s m with ∈-map⁻ (mapRow f) m
    ... | ((q , out a) , m′ , refl) = map-out (sound ex m′)
    ... | ((q , skip)  , m′ , refl) = map-skip (sound ex m′)
    ... | ((q , end)   , m′ , refl) = map-end (sound ex m′)
    ... | ((q , Tb.pin r) , m′ , refl) = Tb.map-pin (sound ex m′)
    c : ∀ {q e} → MapT f t q e → (q , e) ∈ mapL (mapRow f) l
    c (map-out x)  = ∈-map⁺ (mapRow f) (complete ex x)
    c (map-skip x) = ∈-map⁺ (mapRow f) (complete ex x)
    c (map-end x)  = ∈-map⁺ (mapRow f) (complete ex x)
    c (Tb.map-pin x) = ∈-map⁺ (mapRow f) (complete ex x)

defer-exact : ∀ {A} {s : Den A} {p} {b : Table A} → Exact b (enter s (p ⊕ [ ix 1 ]))
  → Exact ((p ⊕ [ ix 0 ] , skip) ∷ b) (DeferT s p)
defer-exact eb = record
  { sound    = λ { (here refl) → guard ; (there m) → Tb.body (sound eb m) }
  ; complete = λ { guard → here refl ; (Tb.body x) → there (complete eb x) } }

-- `EmissionSet.Truncate` keeps every row of a listing: a list puts
-- finitely many before any.
truncate-exact : ∀ {A} {l : Table A} {t : EmissionSet A} → Exact l t → Exact l (Truncate t)
truncate-exact {l = l} ex = record
  { sound    = λ m → sound ex m , mapL proj₁ l , λ x _ _ → ∈-map⁺ proj₁ (complete ex x)
  ; complete = λ x → complete ex (proj₁ x) }

-- `proper` reads the end positions once; `properᵇ` reads every row.
private
  properᵇ-ends : ∀ {A} (rs : List (Row A)) q → allᵇ (q ≼ᵇ_) (ends rs) ≡ properᵇ rs q
  properᵇ-ends []                 q = refl
  properᵇ-ends ((k , end) ∷ rs)   q = cong ((q ≼ᵇ k) ∧_) (properᵇ-ends rs q)
  properᵇ-ends ((k , out _) ∷ rs) q = properᵇ-ends rs q
  properᵇ-ends ((k , skip) ∷ rs)  q = properᵇ-ends rs q
  properᵇ-ends ((k , pin _) ∷ rs) q = properᵇ-ends rs q

-- `EmissionSet.Proper`, the a hot shows.
proper-exact : ∀ {A} {l : Table A} {t : EmissionSet A} → Exact l t → Exact (proper l) (Proper t)
proper-exact {A} {l} {t} ex = record { sound = s ; complete = c }
  where
    s : ∀ {q e} → (q , e) ∈ proper l → Proper t q e
    s m with cm⁻ {xs = l} m
    ... | ((k , e′) , m′ , h) with when⁻ h
    ... | (pb , refl) = sound ex m′ , proper→ ex (trans (sym (properᵇ-ends l k)) pb)
    c : ∀ {q e} → Proper t q e → (q , e) ∈ proper l
    c {q} (x , h) = cm⁺ (complete ex x) (when⁺ (trans (properᵇ-ends l q) (→proper ex h)))

-- `EmissionSet.Rejoin`, joining a hot at `p`.
private
  rj-row : ∀ {A} {t : EmissionSet A} p {k e q e′} → t k e → (q , e′) ∈ rejoinRow p (k , e) → Rejoin p t q e′
  rj-row p {k} {end} x h with if⁻ {b = p <ᵖ k} h
  ... | inj₁ (pk , m) with single⁻ m
  ... | refl = ended x (Equivalence.from T-≡ pk)
  rj-row p {k} {end} x h | inj₂ (pk , m) with single⁻ m
  ... | refl = late x (offT pk)
  rj-row p {k} {out a} x h with when⁻ h
  ... | (pk , refl) = Tb.shown x tt (Equivalence.from T-≡ pk)
  rj-row p {k} {skip} x h with when⁻ h
  ... | (pk , refl) = Tb.shown x tt (Equivalence.from T-≡ pk)
  rj-row p {k} {Tb.pin _} x h with when⁻ h
  ... | (pk , refl) = Tb.heard x (Equivalence.from T-≡ pk)

  rj-in : ∀ {A} {t : EmissionSet A} p {q e} → Rejoin p t q e → Σ (Row A) λ r → t (proj₁ r) (proj₂ r) × (q , e) ∈ rejoinRow p r
  rj-in p (Tb.shown {k} {out a} x _ pk) = (k , out a) , x , when⁺ (fromT pk)
  rj-in p (Tb.shown {k} {skip} x _ pk)  = (k , skip) , x , when⁺ (fromT pk)
  rj-in p (Tb.shown {k} {end} x () pk)
  rj-in p (Tb.shown {k} {Tb.pin _} x () pk)
  rj-in p (Tb.heard {k} {r} x pk) = (k , Tb.pin r) , x , when⁺ (fromT pk)
  rj-in p (ended {c} x pc) = (c , end) , x , if-t (fromT pc) (here refl)
  rj-in p (late {c} x cp)  = (c , end) , x , if-f (fromNot cp) (here refl)

rejoin-exact : ∀ {A} {l : Table A} {t : EmissionSet A} → Exact l t → ∀ p → Exact (rejoin p l) (Rejoin p t)
rejoin-exact {l = l} {t} ex p = record { sound = s ; complete = c }
  where
    s : ∀ {q e} → (q , e) ∈ concatMap (rejoinRow p) l → Rejoin p t q e
    s m with cm⁻ {xs = l} m
    ... | (r , rm , h) = rj-row p (sound ex rm) h
    c : ∀ {q e} → Rejoin p t q e → (q , e) ∈ concatMap (rejoinRow p) l
    c x with rj-in p x
    ... | ((k , e) , y , h) = cm⁺ (complete ex y) h

------------------------------------------------------------------------
-- Merge

module MergeX {A B : Set} (fD : A → Den B) (t : EmissionSet A) (o : Table A) (ls : List (Pos × A × Table B))
  (exo : Exact o t)
  (ls-from : ∀ {q a l} → (q , a , l) ∈ ls → (q , a) ∈ values o × Exact l (After (fD a) (q ⊕ [ ix 1 ])))
  (ls-to : ∀ {q a} → (q , a) ∈ values o → Σ (Table B) λ l → (q , a , l) ∈ ls)
  where
  open Tb.Merge fD t
  open MergeL.Ended o ls (ends o) using (done; laneRow)

  private
    exl : ∀ {q a l} → (q , a , l) ∈ ls → Exact l (After (fD a) (q ⊕ [ ix 1 ]))
    exl m = proj₂ (ls-from m)

    out-of : ∀ {q a l} → (q , a , l) ∈ ls → t q (out a)
    out-of m = sound exo (values⁻ (proj₁ (ls-from m)))

    done→ : ∀ c → done c ≡ true → Done c
    done→ c e = endBy→ exo {c} (trans (sym (endAmong-ends o c)) (proj₁ (∧-true {endAmong (ends o) c} e))) , λ x _ qc _ →
      let (l , m) = ls-to (values⁺ (complete exo x))
      in endBy→ (exl m) {c} (or-right (fromT qc) (all⁻ {xs = ls} (proj₂ (∧-true {endAmong (ends o) c} e)) m))

    →done : ∀ c → Done c → done c ≡ true
    →done c ((c₀ , x , le) , lanes) = ∧-intro (trans (endAmong-ends o c) (→endBy exo {c₀} {c} x le)) (all⁺ {xs = ls} λ { {q , a , l} m →
      or-of (q <ᵖ c) λ qc → let (c′ , y , le′) = lanes (out-of m) tt (Equivalence.from T-≡ qc) (λ ()) in →endBy (exl m) {c′} {c} y le′ })

    end-row : ∀ {c} → t c end → JoinT c (if done c then end else skip)
    end-row {c} x with done c in dc
    ... | true  = oend x (done→ c dc)
    ... | false = opass x (λ D → offT dc (Equivalence.from T-≡ (→done c D)))

    lend-row : ∀ {q a c} → t q (out a) → LaneOf fD q a c end → JoinT c (if done c then end else skip)
    lend-row {c = c} x y with done c in dc
    ... | true  = lend x tt y (λ ()) (λ ()) (done→ c dc)
    ... | false = lpass x tt y (λ ()) (λ ()) (λ D → offT dc (Equivalence.from T-≡ (→done c D)))

    outer-s : ∀ {r q e} → r ∈ o → (q , e) ∈ outerRow done r → JoinT q e
    outer-s {k , out a} rm h with single⁻ h
    ... | refl = val (sound exo rm)
    outer-s {k , skip} rm h with single⁻ h
    ... | refl = step (sound exo rm)
    outer-s {c , end} rm h with single⁻ h
    ... | refl = end-row (sound exo rm)
    outer-s {k , Tb.pin r} rm h with single⁻ h
    ... | refl = opin (sound exo rm)

    lane-s : ∀ {q₀ a l r q e} → (q₀ , a , l) ∈ ls → r ∈ l → (q , e) ≡ laneRow r → JoinT q e
    lane-s {r = k , out b} m rm refl = lane (out-of m) tt (sound (exl m) rm) (λ ()) tt
    lane-s {r = k , skip}  m rm refl = lane (out-of m) tt (sound (exl m) rm) (λ ()) tt
    lane-s {r = c , end}   m rm refl = lend-row (out-of m) (sound (exl m) rm)
    lane-s {r = k , Tb.pin _} m rm refl = lane (out-of m) tt (sound (exl m) rm) (λ ()) tt

    outer-end : ∀ {c b} → done c ≡ b → (c , (if b then end else skip)) ∈ outerRow {A} {B} done (c , end)
    outer-end refl = here refl

    lane-end : ∀ {c b} {rs : List (Row B)} → done c ≡ b → (c , end) ∈ rs → (c , (if b then end else skip)) ∈ mapL laneRow rs
    lane-end refl r = ∈-map⁺ laneRow r

    lane-in : ∀ {k e} {rs : List (Row B)} → Tb.Work e → (k , e) ∈ rs → (k , e) ∈ mapL laneRow rs
    lane-in {e = out b} _ r = ∈-map⁺ laneRow r
    lane-in {e = skip}  _ r = ∈-map⁺ laneRow r
    lane-in {e = Tb.pin _} _ r = ∈-map⁺ laneRow r
    lane-in {e = end}   () r

  sound-m : ∀ {q e} → (q , e) ∈ mergeRows o ls → JoinT q e
  sound-m m with ∈-++⁻ (concatMap (outerRow done) o) m
  ... | inj₁ h = let (r , rm , h′) = cm⁻ {xs = o} h in outer-s rm h′
  ... | inj₂ h with cm⁻ {xs = ls} h
  ... | ((q₀ , a , l) , lm , h′) with ∈-map⁻ laneRow h′
  ... | (r , rm , eq) = lane-s lm rm eq

  complete-m : ∀ {q e} → JoinT q e → (q , e) ∈ mergeRows o ls
  complete-m (val x)      = ∈-++⁺ˡ (cm⁺ (complete exo x) (here refl))
  complete-m (step x)     = ∈-++⁺ˡ (cm⁺ (complete exo x) (here refl))
  complete-m (oend {c} x D)   = ∈-++⁺ˡ (cm⁺ (complete exo x) (outer-end {c} (→done c D)))
  complete-m (opass {c} x nD) = ∈-++⁺ˡ (cm⁺ (complete exo x) (outer-end {c} (off (done→ c) nD)))
  complete-m (lane x _ y _ w) =
    let (l , m) = ls-to (values⁺ (complete exo x)) in
    ∈-++⁺ʳ (concatMap (outerRow done) o) (cm⁺ m (lane-in w (complete (exl m) y)))
  complete-m (lend {c = c} x _ y _ _ D) =
    let (l , m) = ls-to (values⁺ (complete exo x)) in
    ∈-++⁺ʳ (concatMap (outerRow done) o) (cm⁺ m (lane-end {c} (→done c D) (complete (exl m) y)))
  complete-m (lpass {c = c} x _ y _ _ nD) =
    let (l , m) = ls-to (values⁺ (complete exo x)) in
    ∈-++⁺ʳ (concatMap (outerRow done) o) (cm⁺ m (lane-end {c} (off (done→ c) nD) (complete (exl m) y)))
  complete-m (opin x)     = ∈-++⁺ˡ (cm⁺ (complete exo x) (here refl))
  complete-m (left x _ y _ _) =
    let (l , m) = ls-to (values⁺ (complete exo x)) in
    ∈-++⁺ʳ (concatMap (outerRow done) o) (cm⁺ m (∈-map⁺ laneRow (complete (exl m) y)))
  complete-m (run () _)
  complete-m (rend () _ _)
  complete-m (rpass () _ _)
  complete-m (hand _ _ _ _ ())
  complete-m (rhand () _)

merge-exact : ∀ {A B} (fD : A → Den B) {t : EmissionSet A} (o : Table A) (ls : List (Pos × A × Table B)) → Exact o t
  → (∀ {q a l} → (q , a , l) ∈ ls → (q , a) ∈ values o × Exact l (After (fD a) (q ⊕ [ ix 1 ])))
  → (∀ {q a} → (q , a) ∈ values o → Σ (Table B) λ l → (q , a , l) ∈ ls)
  → Exact (mergeRows o ls) (Tb.Merge.JoinT fD t)
merge-exact fD {t} o ls exo from to = record { sound = sound-m ; complete = complete-m }
  where open MergeX fD t o ls exo from to

------------------------------------------------------------------------
-- takeWhile

module TakeX {A : Set} (incl : Bool) (keep : A → Bool) (t : EmissionSet A) (o : Table A) (ex : Exact o t) where
  open Tb.TakeWhile incl keep t
  open TakeL incl keep o using (failures; failed; takeRow)

  private
    false-of : ∀ {b} → T (not b) → b ≡ false
    false-of {false} _ = refl

    failed→ : ∀ k → failed failures k ≡ true → Failed k
    failed→ k e with any⁻ {xs = failures} e
    ... | (q , m , qk) with cm⁻ {xs = values o} m
    ... | ((_ , a) , vm , h) with when⁻ {b = not (keep a)} h
    ... | (nk , refl) = q , a , sound ex (values⁻ vm) , Equivalence.from T-≡ nk , Equivalence.from T-≡ qk

    →failed : ∀ k → Failed k → failed failures k ≡ true
    →failed k (q , a , x , nk , qk) = any⁺ (cm⁺ (values⁺ (complete ex x)) (when⁺ (fromT nk))) (fromT qk)

    unfailed : ∀ k → failed failures k ≡ false → ¬ Failed k
    unfailed k nf F = offT nf (Equivalence.from T-≡ (→failed k F))

    kept-row : ∀ {k e₀ q e} → t k e₀ → ¬ Failed k → Tb.Unpinned e₀ → (q , e) ∈ TakeL.kept incl keep o (k , e₀) → TakeT q e
    kept-row {e₀ = Tb.pin _} x nF () h
    kept-row {e₀ = out a} x nF _ h with if⁻ {b = keep a} h
    ... | inj₁ (ka , m) with single⁻ m
    ... | refl = pass x (Equivalence.from T-≡ ka) nF
    kept-row {e₀ = out a} x nF _ h | inj₂ (nk , m) with ∈-++⁻ (when incl _) m
    ... | inj₁ m′ with when⁻ {b = incl} m′
    ... | (inc , refl) = fail x (Equivalence.from T-≡ (T-not (offT nk))) nF (Equivalence.from T-≡ inc)
    kept-row {e₀ = out a} x nF _ h | inj₂ (nk , m) | inj₂ m′ with single⁻ m′
    ... | refl = stop x (Equivalence.from T-≡ (T-not (offT nk))) nF
    kept-row {e₀ = skip} x nF _ h with single⁻ h
    ... | refl = step x nF
    kept-row {e₀ = end} x nF _ h with single⁻ h
    ... | refl = tend x nF

    unpinned-t : ∀ {k e₀ q e} → t k e₀ → Tb.Unpinned e₀ → (q , e) ∈ (if failed failures k then [] else TakeL.kept incl keep o (k , e₀)) → TakeT q e
    unpinned-t {k} x un h with if⁻ {b = failed failures k} h
    ... | inj₁ (_ , ())
    ... | inj₂ (nf , h′) = kept-row x (unfailed k nf) un h′

    row-t : ∀ {k e₀ q e} → t k e₀ → (q , e) ∈ takeRow failures (k , e₀) → TakeT q e
    row-t {e₀ = out _} x h = unpinned-t x tt h
    row-t {e₀ = skip}  x h = unpinned-t x tt h
    row-t {e₀ = end}   x h = unpinned-t x tt h
    row-t {k} {e₀ = Tb.pin r} x h with when⁻ h
    ... | (c , refl) with ∧-true {not (failed failures r)} c
    ... | (nf , ins) = left x (λ F → not-T nf (Equivalence.from T-≡ (→failed r F))) (Equivalence.from T-≡ ins)

  sound-t : ∀ {q e} → (q , e) ∈ takeRows incl keep o → TakeT q e
  sound-t m with cm⁻ {xs = o} m
  ... | ((k , e₀) , km , h) = row-t (sound ex km) h

  complete-t : ∀ {q e} → TakeT q e → (q , e) ∈ takeRows incl keep o
  complete-t (pass {q} x kp nF) =
    cm⁺ (complete ex x) (if-f (off (failed→ q) nF) (if-t (fromT kp) (here refl)))
  complete-t (fail {q} x nk nF inc) =
    cm⁺ (complete ex x) (if-f (off (failed→ q) nF) (if-f (false-of nk) (∈-++⁺ˡ (when⁺ (fromT inc)))))
  complete-t (stop {q} x nk nF) =
    cm⁺ (complete ex x) (if-f (off (failed→ q) nF) (if-f (false-of nk) (∈-++⁺ʳ (when incl _) (here refl))))
  complete-t (step {q} x nF) = cm⁺ (complete ex x) (if-f (off (failed→ q) nF) (here refl))
  complete-t (tend {q} x nF) = cm⁺ (complete ex x) (if-f (off (failed→ q) nF) (here refl))
  complete-t (left {q} {r} x nF ins) = cm⁺ (complete ex x) (when⁺ (∧-intro (T-not λ tf → nF (failed→ r (fromT tf))) (fromT ins)))

take-exact : ∀ {A} (i : Bool) (keep : A → Bool) {t : EmissionSet A} (o : Table A) → Exact o t
  → Exact (takeRows i keep o) (Tb.TakeWhile.TakeT i keep t)
take-exact i keep {t} o ex = record { sound = sound-t ; complete = complete-t }
  where open TakeX i keep t o ex

------------------------------------------------------------------------
-- Connect

module ConnX {A B : Set} (sD : Den A) (F : Den A → Den B) (p : Pos) (σl : Table A) (βl : Table B)
  (eσ : Exact σl (Tb.Connect.σ sD F p)) (eβ : Exact βl (Tb.Connect.β sD F p))
  where
  open Tb.Connect sD F p using (r; Alive; ConnT; body; burst; echo; kept)
  open ConnL p σl βl using () renaming (alive to aliveAt; unsub to unsubAt; shown to shownAt)

  private
    es : List Pos
    es = ends βl

    alive : Pos → Bool
    alive = aliveAt es

    unsub : Row A → List (Row B)
    unsub = unsubAt es

    shown : Row A → List (Row B)
    shown = shownAt es

    alive→ : ∀ q → alive q ≡ true → Alive q
    alive→ q e x = Equivalence.from T-≡ (all⁻ {p = q <ᵖ_} e (ends⁺ (complete eβ x)))

    →alive : ∀ q → Alive q → alive q ≡ true
    →alive q h = all⁺ {p = q <ᵖ_} {xs = es} λ m → fromT (h (sound eβ (ends⁻ {rs = βl} m)))

    not-of : ∀ {b} → b ≡ false → T (not b)
    not-of refl = tt

    false-of : ∀ {b} → T (not b) → b ≡ false
    false-of {false} _ = refl

    unsub-row : ∀ {k e₀ q e} → Tb.Connect.σ sD F p k e₀ → inside r k ≡ false → (q , e) ∈ unsub (k , e₀) → ConnT q e
    unsub-row {k} {Tb.pin p′} x nr h with when⁻ h
    ... | (c , refl) with ∧-true {alive p′} c
    ... | (al , ins) = kept x (alive→ p′ al) (not-of nr) (Equivalence.from T-≡ ins)
    unsub-row {k} {out _} x nr h with when⁻ h
    ... | (al , refl) = echo x (alive→ k al) tt (not-of nr)
    unsub-row {k} {skip} x nr h with when⁻ h
    ... | (al , refl) = echo x (alive→ k al) tt (not-of nr)
    unsub-row {k} {end} x nr h with when⁻ h
    ... | (al , refl) = echo x (alive→ k al) tt (not-of nr)

    shown-row : ∀ {k e₀ q e} → Tb.Connect.σ sD F p k e₀ → (q , e) ∈ shown (k , e₀) → ConnT q e
    shown-row {k} x h with if⁻ {b = inside r k} h
    ... | inj₁ (ins , m) with single⁻ m
    ... | refl = burst x (Equivalence.from T-≡ ins)
    shown-row {k} x h | inj₂ (nr , h′) = unsub-row x nr h′

    unsub-in : ∀ {k e} → Tb.Unpinned e → Alive k → (k ⊕ [ ix 0 ] , skip) ∈ unsub (k , e)
    unsub-in {k} {out _} _ A = when⁺ (→alive k A)
    unsub-in {k} {skip}  _ A = when⁺ (→alive k A)
    unsub-in {k} {end}   _ A = when⁺ (→alive k A)

  sound-k : ∀ {q e} → (q , e) ∈ connRows p σl βl → ConnT q e
  sound-k m with ∈-++⁻ βl m
  ... | inj₁ h = body (sound eβ h)
  ... | inj₂ h = let ((k , e₀) , km , h′) = cm⁻ {xs = σl} h in shown-row (sound eσ km) h′

  complete-k : ∀ {q e} → ConnT q e → (q , e) ∈ connRows p σl βl
  complete-k (body x)               = ∈-++⁺ˡ (complete eβ x)
  complete-k (burst {k} x ins)      = ∈-++⁺ʳ βl (cm⁺ (complete eσ x) (if-t (fromT ins) (here refl)))
  complete-k (echo {k} x A un nr)   = ∈-++⁺ʳ βl (cm⁺ (complete eσ x) (if-f (false-of nr) (unsub-in un A)))
  complete-k (kept {k} {p′} x A nr ins) =
    ∈-++⁺ʳ βl (cm⁺ (complete eσ x) (if-f (false-of nr) (when⁺ (∧-intro (→alive p′ A) (fromT ins)))))

conn-exact : ∀ {A B} (sD : Den A) (F : Den A → Den B) (p : Pos) (σl : Table A) (βl : Table B)
  → Exact σl (Tb.Connect.σ sD F p) → Exact βl (Tb.Connect.β sD F p)
  → Exact (connRows p σl βl) (Tb.Connect.ConnT sD F p)
conn-exact sD F p σl βl eσ eβ = record { sound = sound-k ; complete = complete-k }
  where open ConnX sD F p σl βl eσ eβ

------------------------------------------------------------------------
-- A program tree

-- The leaves.
walk-exact : ∀ {A} n (ev : E.Events A) → Exactly (walk n ev) (InE ev)
walk-exact zero ev ()
walk-exact (suc n) (E.out k a r) u with tick k Data.Nat.≤ᵇ horizon
... | true = let ih = walk-exact n (E.Events∞.force r) u in record
  { sound    = λ { (here refl) → at-out ; (there m) → on-out (sound ih m) }
  ; complete = λ { at-out → here refl ; (on-out x) → there (complete ih x) } }
... | false = ⊥-elim (offT u (Equivalence.from T-≡ refl))
walk-exact (suc n) (E.skip k r) u with tick k Data.Nat.≤ᵇ horizon
... | true = let ih = walk-exact n (E.Events∞.force r) u in record
  { sound    = λ { (here refl) → at-skip ; (there m) → on-skip (sound ih m) }
  ; complete = λ { at-skip → here refl ; (on-skip x) → there (complete ih x) } }
... | false = ⊥-elim (offT u (Equivalence.from T-≡ refl))
walk-exact (suc n) (E.end k) u with tick k Data.Nat.≤ᵇ horizon
... | true  = record { sound = λ { (here refl) → at-end ; (there ()) } ; complete = λ { at-end → here refl } }
... | false = ⊥-elim (offT u (Equivalence.from T-≡ refl))
walk-exact (suc n) E.hush u = record { sound = λ () ; complete = λ () }

end-exact : ∀ {A} (k : Pos) → Exact {A} [ k , end ] (InE (E.end k))
end-exact k = record { sound = λ { (here refl) → at-end ; (there ()) } ; complete = λ { at-end → here refl } }


-- A listed lane, read past its subscription.
private
  pastL-exact : ∀ {A B : Set} (ln : A → Pos → Listed B) (D : A → Den B) → (∀ a s → Exactly (ln a s) (enter (D a) s))
    → ∀ a s → Exactly (pastL ln a s) (After (D a) s)
  pastL-exact ln D e a s u = past-exact (e a s u) s

  -- The lanes of a join uncut, each is its lane, and every value has one.
  module Laned {A B : Set} (ln : A → Pos → Listed B) (D : A → Den B) (e : ∀ a s → Exactly (ln a s) (enter (D a) s)) (o : Listed A)
    (u : lanesShort (lanes (pastL ln) (values (rows o))) ≡ false) where
    ls : List (Pos × A × Listed B)
    ls = lanes (pastL ln) (values (rows o))

    from : ∀ {q a l} → (q , a , l) ∈ laneRows ls → (q , a) ∈ values (rows o) × Exact l (After (D a) (q ⊕ [ ix 1 ]))
    from m with ∈-map⁻ _ m
    ... | ((q , a , l) , lm , refl) with lanes-from {ln = pastL ln} {vs = values (rows o)} lm
    ... | vm , refl = vm , pastL-exact ln D e a (q ⊕ [ ix 1 ]) (any-off {xs = ls} u lm)

    to : ∀ {q a} → (q , a) ∈ values (rows o) → Σ (Table B) λ l → (q , a , l) ∈ laneRows ls
    to m = _ , ∈-map⁺ _ (lanes-to {ln = pastL ln} m)

joinT-exact : ∀ {A B} op (F : A → Den B) (ln : A → Pos → Listed B) {O : EmissionSet A} (o : Listed A) → Exactly o O
  → (∀ a s → Exactly (ln a s) (enter (F a) s)) → Exactly (joinT op ln o) (JoinF op F O)
joinT-exact (mergeᶠ nothing) F ln o eo el u = merge-exact F (rows o) _ (eo (proj₁ (∨-false u))) L.from L.to
  where module L = Laned ln F el o (proj₂ (∨-false {short o} u))
joinT-exact switchᶠ F ln o eo el u = switch-exact F (rows o) _ (eo (proj₁ (∨-false u))) L.from L.to
  where module L = Laned ln F el o (proj₂ (∨-false {short o} u))
joinT-exact exhaustᶠ F ln o eo el u = exhaust-exact F (rows o) _ (eo (proj₁ (∨-false u))) L.from L.to
  where module L = Laned ln F el o (proj₂ (∨-false {short o} u))
joinT-exact (mergeᶠ (just k)) F ln o eo el u = bounded-exact rows k F _ (pastL ln) (rows o) (eo (proj₁ (∨-false u)))
  λ { {a = a} {ss = ss} {s = s} gm sm refl → pastL-exact ln F el a s (any-off {xs = ss} (any-off {xs = BoundedS.grown k ln o} (proj₂ (∨-false {short o} u)) gm) sm) }

-- Each listed hot in scope, joined anywhere, is exactly its emission set
-- joined.
data EnvRel : ∀ {Γ} → All Table Γ → DenEnv Γ → Set₁ where
  []  : EnvRel [] []
  _∷_ : ∀ {A Γ} {l : Table A} {d : Den A} {ρL : All Table Γ} {ρD : DenEnv Γ}
      → (∀ p → Exact (rejoin p l) (enter d p)) → EnvRel ρL ρD → EnvRel (l ∷ ρL) (d ∷ ρD)

env-lookup : ∀ {Γ A} {ρL : All Table Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD → (i : A ∈ Γ) → ∀ p → Exact (rejoin p (lookup ρL i)) (enter (lookup ρD i) p)
env-lookup (r ∷ _) (here refl) = r
env-lookup (_ ∷ ρ) (there i)   = env-lookup ρ i

-- Each listed hot in scope, uncut, joined anywhere, is exactly its
-- emission set joined.
data EnvUncut : ∀ {Γ} → All Listed Γ → DenEnv Γ → Set₁ where
  []  : EnvUncut [] []
  _∷_ : ∀ {A Γ} {l : Listed A} {d : Den A} {ρL : All Listed Γ} {ρD : DenEnv Γ}
      → (∀ p → Exactly (over (rejoin p) l) (enter d p)) → EnvUncut ρL ρD → EnvUncut (l ∷ ρL) (d ∷ ρD)

uncut-lookup : ∀ {Γ A} {ρL : All Listed Γ} {ρD : DenEnv Γ} → EnvUncut ρL ρD → (i : A ∈ Γ)
  → ∀ p → Exactly (over (rejoin p) (lookup ρL i)) (enter (lookup ρD i) p)
uncut-lookup (r ∷ _) (here refl) = r
uncut-lookup (_ ∷ ρ) (there i)   = uncut-lookup ρ i

-- THE LISTING IS THE EMISSION SET: whatever `tableT` lists uncut is
-- exactly the rows of `approx` at the same approximant.
tableT-exact : ∀ {Γ A} n (o : Obs Timeline Γ A) {ρL : All Listed Γ} {ρD : DenEnv Γ} → EnvUncut ρL ρD
  → ∀ p → Exactly (tableT n o ρL p) (enter (approx n o ρD) p)
tableT-exact n (cold c)  ρ p u = truncate-exact (walk-exact fuel _ u)
tableT-exact n empty     ρ p u = truncate-exact (end-exact _)
tableT-exact n (of xs)   ρ p u = truncate-exact (walk-exact fuel _ u)
tableT-exact n (map f s) ρ p u = truncate-exact (map-exact f (tableT-exact n s ρ p u))
tableT-exact n (scan f z s) ρ p u = truncate-exact (scan-exact f z _ (tableT-exact n s ρ p u))
tableT-exact n (takeWhile i q s) ρ p u = truncate-exact (take-exact i q _ (tableT-exact n s ρ p u))
tableT-exact n (flatMap (mergeᶠ nothing) f s) {ρL} {ρD} ρ p u =
  truncate-exact (joinT-exact (mergeᶠ nothing) (λ a → approx n (f a) ρD) (λ a → tableT n (f a) ρL) (tableT n s ρL p) (tableT-exact n s ρ p) (λ a s′ → tableT-exact n (f a) ρ s′) u)
tableT-exact n (flatMap (mergeᶠ (just k)) f s) {ρL} {ρD} ρ p u =
  truncate-exact (joinT-exact (mergeᶠ (just k)) (λ a → approx n (f a) ρD) (λ a → tableT n (f a) ρL) (tableT n s ρL p) (tableT-exact n s ρ p) (λ a s′ → tableT-exact n (f a) ρ s′) u)
tableT-exact n (flatMap switchᶠ f s) {ρL} {ρD} ρ p u =
  truncate-exact (joinT-exact switchᶠ (λ a → approx n (f a) ρD) (λ a → tableT n (f a) ρL) (tableT n s ρL p) (tableT-exact n s ρ p) (λ a s′ → tableT-exact n (f a) ρ s′) u)
tableT-exact n (flatMap exhaustᶠ f s) {ρL} {ρD} ρ p u =
  truncate-exact (joinT-exact exhaustᶠ (λ a → approx n (f a) ρD) (λ a → tableT n (f a) ρL) (tableT n s ρL p) (tableT-exact n s ρ p) (λ a s′ → tableT-exact n (f a) ρ s′) u)
tableT-exact n (connect s b) {ρL} {ρD} ρ p u =
  truncate-exact (conn-exact (approx n s ρD) (λ h → approx n b (h ∷ ρD)) p _ _ σx
    (tableT-exact n b ((λ p′ _ → truncate-exact (rejoin-exact (proper-exact σx) p′)) ∷ ρ) (p ⊕ [ ix 0 ]) (proj₂ (∨-false {short σl} u))))
  where
    σl = tableT n s ρL (p ⊕ [ ix 1 ])
    σx = tableT-exact n s ρ (p ⊕ [ ix 1 ]) (proj₁ (∨-false u))
tableT-exact n (connected i) ρ p u = uncut-lookup ρ i p u
tableT-exact zero    (defer l) ρ p ()
tableT-exact (suc n) (defer l) ρ p u = truncate-exact (defer-exact (tableT-exact n (Later.force l) ρ (p ⊕ [ ix 1 ]) u))

-- A closed program, as the oracle lists it.
tabled-exact : ∀ {A} n (o : Obs Timeline [] A) p {l} → listT n o [] p ≡ just l → Exactly l (enter (approx n o []) p)
tabled-exact n o p refl = tableT-exact n o [] p
