{-# OPTIONS --safe --guardedness #-}

-- A MERGE THAT COMPLETES SHOWS ITS LANES' VALUES, NO MORE AND NO FEWER.
-- Each value lies at one position of one lane, so the values met and the
-- lanes' laid end to end are two lists without repeats of the same
-- members: one list rearranged, whatever the timing.
module composite.proof.expand.Gathered where

open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; _++_; [_]; concatMap)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-map⁺)
open import Data.List.Membership.Propositional.Properties.WithK using (unique∧set⇒bag)
open import Data.List.Properties using (map-++)
open import Data.List.Relation.Binary.BagAndSetEquality using (∼bag⇒↭)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; prep; swap; ↭-refl; ↭-trans; ↭-reflexive) renaming (refl to same; trans to then)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (map⁺; ++⁺; ++⁺ˡ; shifts)
open import Data.List.Relation.Unary.All using (All; []; lookup)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
import Data.List.Relation.Unary.AllPairs as AllPairs
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties as Unique
open import Data.Maybe using (just)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)

open import denotation.Position using (Pos; ix; _⊕_; root)
open import denotation.EmissionSet using (out; end; skip; pin; enter; module Joining; LaneOf; Ended)
open import denotation.Laws using (inv-⟦⟧)
open import denotation.Laws.JoinInv using (module Join)
open import denotation.Laws.Modulus using (≺-irrefl; ≺→≼; ≼-refl; ≼-or-≻; ≼-trans)
open import denotation.Read using ([])
open import sobs.proof.common.Layers using (inv-at; run-row; seen-at)
open import library.Stamps using (Met; outs; values; Ends)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched; plain)
open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import composite.proof.common.Chain using (Rising; rising; out-in; ends-snoc)
open import composite.proof.common.Layout using (Rows)
open import composite.proof.common.Living using (live-merged; few-by-tick)
open import composite.proof.common.Merged using (module Merged; listed; reached)
open import composite.implementation.Operators using (mergeMap)
open import composite.proof.common.Reading using (at-root; module Elsewhere; module Total; Read; []; keep; drop; read-off; closed; closed-at)
open import composite.proof.Runs using (Finishes; Live)
open import composite.proof.common.Shifted using (under)
open import composite.proof.common.Transfer using (module Shift)
open import composite.proof.flatMap.Turns using (all-met)

-- Completes, with these values in some order, and never hangs.
Shows : ∀ {A} → Unbatched [] A → List A → Set
Shows s bs = Live s × Σ _ λ us → Finishes s us × us ↭ bs

rising-unique : ∀ {X : Set} {xs : List (Pos × X)} → Rising xs → Unique xs
rising-unique = AllPairs.map λ { {q , _} lt refl → ≺-irrefl {q} lt }

concatMap-↭ : ∀ {A B : Set} (h : A → List B) {xs ys} → xs ↭ ys → concatMap h xs ↭ concatMap h ys
concatMap-↭ h same         = ↭-refl
concatMap-↭ h (prep x p)   = ++⁺ˡ (h x) (concatMap-↭ h p)
concatMap-↭ h (swap x y p) = ↭-trans (shifts (h x) (h y)) (++⁺ˡ (h y) (++⁺ˡ (h x) (concatMap-↭ h p)))
concatMap-↭ h (then p q)   = ↭-trans (concatMap-↭ h p) (concatMap-↭ h q)

------------------------------------------------------------------------
-- A completed run, met where a lane is

module _ {A : Set} {M : Pos → Pos → Set} where
  same-values : ∀ {rs rs′ : Rows A} → Read just M rs rs′ → values rs ≡ values rs′
  same-values []                        = refl
  same-values (keep {e = out a} _ refl r) = cong (a ∷_) (same-values r)
  same-values (keep {e = skip} _ refl r)  = same-values r
  same-values (keep {e = pin _} _ refl r) = same-values r
  same-values (keep {e = end} _ refl r)   = same-values r
  same-values (drop () _)

  same-ends : ∀ {rs rs′ : Rows A} → Read just M rs rs′ → Ends rs → Ends rs′
  same-ends (keep _ refl _) (here eq) = here eq
  same-ends (keep _ refl r) (there i) = there (same-ends r i)
  same-ends (drop () _) _

module _ {A B} (f : A → Unbatched [] B) (h : A → List B) (s : Unbatched [] A) {as} (lvs : Live s) (fin : Finishes s as) (ls : All (λ a → Shows (f a) (h a)) as) where
  private
    open Merged f s at-root
    open Join at-root F (λ a → inv-⟦⟧ (plain (f a)) [] (λ ())) io using (one-lane)

    rx : Rows A
    rx = proj₁ fin

    mx : Met (events s) rx
    mx = proj₁ (proj₂ fin)

    known : ∀ {q a} → events s q (out a) → (q , a) ∈ outs rx
    known = all-met io mx (proj₁ (proj₂ (proj₂ fin)))

    lane : ∀ {q a} → events s q (out a) → Shows (f a) (h a)
    lane x = lookup ls (subst (_ ∈_) (proj₂ (proj₂ (proj₂ fin))) (∈-map⁺ proj₂ (known x)))

    -- A lane's own run, at its seat.
    Seated : Pos → A → Set
    Seated q a = Σ (Rows B) λ rs → Met (enter (F a) (q ⊕ [ ix 1 ])) rs × Ends rs × values rs ↭ h a

    seated : ∀ {q a} → events s q (out a) → Seated q a
    seated {q} {a} x = go (lane x)
      where
        open Elsewhere (f a) at-root (ok-lane x)
        module T = Total to-there from-there (Shift.cmp (under root (q ⊕ [ ix 1 ])))

        go : Shows (f a) (h a) → Seated q a
        go (_ , _ , (rs , m , e , refl) , p) = let (rs′ , m′ , r) = read-off (closed (f a)) (closed-at (f a) (ok-lane x)) T.there-on m in
          rs′ , m′ , same-ends r e , ↭-trans (↭-reflexive (sym (same-values r))) p

    ----------------------------------------------------------------------
    -- The lanes' values, laid end to end

    record Laid (vs : List (Pos × A)) : Set where
      field
        rows : List (Pos × B)
        once : Unique rows
        from : ∀ {k b} → (k , b) ∈ rows → Σ Pos λ q → Σ A λ a → (q , a) ∈ vs × LaneOf F q a k (out b)
        into : ∀ {k b q a} → (q , a) ∈ vs → LaneOf F q a k (out b) → (k , b) ∈ rows
        list : L.map proj₂ rows ↭ concatMap h (L.map proj₂ vs)

    laid : ∀ vs → Rising vs → (∀ {q a} → (q , a) ∈ vs → events s q (out a)) → Laid vs
    laid []             _        _ = record { rows = [] ; once = [] ; from = λ () ; into = λ () ; list = ↭-refl }
    laid ((q , a) ∷ vs) (l ∷ rv) x = join (seated (x (here refl))) (laid vs rv λ i → x (there i))
      where
        x₀ : events s q (out a)
        x₀ = x (here refl)

        join : Seated q a → Laid vs → Laid ((q , a) ∷ vs)
        join (rs , m , e , p) K = record
          { rows = outs rs ++ K.rows
          ; once = Unique.++⁺ (rising-unique (rising m)) K.once λ (i , j) → apart (mine i) (K.from j)
          ; from = λ i → from (∈-++⁻ (outs rs) i)
          ; into = into
          ; list = subst (_↭ _) (sym (map-++ proj₂ (outs rs) K.rows)) (++⁺ p K.list) }
          where
            module K = Laid K

            mine : ∀ {k b} → (k , b) ∈ outs rs → LaneOf F q a k (out b)
            mine i = past x₀ (proj₁ (run-row m (out-in rs i)))

            apart : ∀ {k b} → LaneOf F q a k (out b) → (Σ Pos λ q′ → Σ A λ a′ → (q′ , a′) ∈ vs × LaneOf F q′ a′ k (out b)) → ⊥
            apart y (q′ , a′ , i , y′) with one-lane x₀ (x (there i)) y y′
            ... | refl = ≺-irrefl {q} (lookup l i)

            from : ∀ {k b} → (k , b) ∈ outs rs ⊎ (k , b) ∈ K.rows → Σ Pos λ q′ → Σ A λ a′ → (q′ , a′) ∈ (q , a) ∷ vs × LaneOf F q′ a′ k (out b)
            from (inj₁ i) = q , a , here refl , mine i
            from (inj₂ i) = let (q′ , a′ , j , y) = K.from i in q′ , a′ , there j , y

            into : ∀ {k b q′ a′} → (q′ , a′) ∈ (q , a) ∷ vs → LaneOf F q′ a′ k (out b) → (k , b) ∈ outs rs ++ K.rows
            into (here refl) (y , _) = ∈-++⁺ˡ (all-met (lane-inv x₀ a) m e y)
            into (there i)   y       = ∈-++⁺ʳ (outs rs) (K.into i y)

    ----------------------------------------------------------------------
    -- The merge completes

    vals : ∀ {q a} → (q , a) ∈ outs rx → events s q (out a)
    vals i = proj₁ (run-row mx (out-in rx i))

    source-end : Σ Pos λ c → events s c end
    source-end = go rx (proj₁ (proj₂ (proj₂ fin))) (λ i → proj₁ (run-row mx i))
      where
        go : ∀ rs → Ends rs → (∀ {k e} → (k , e) ∈ rs → events s k e) → Σ Pos λ c → events s c end
        go (_ ∷ _)  (here refl) r = _ , r (here refl)
        go (_ ∷ rs) (there i)   r = go rs i λ j → r (there j)

    lane-end : ∀ {q a} → events s q (out a) → Σ Pos λ c → LaneOf F q a c end
    lane-end {q} {a} x = go (seated x)
      where
        go : Seated q a → Σ Pos λ c → LaneOf F q a c end
        go (rs , m , e , _) = at rs e λ i → past x (proj₁ (run-row m i))
          where
            at : ∀ rs → Ends rs → (∀ {k e} → (k , e) ∈ rs → LaneOf F q a k e) → Σ Pos λ c → LaneOf F q a c end
            at (_ ∷ _)  (here refl) r = _ , r (here refl)
            at (_ ∷ rs) (there i)   r = at rs i λ j → r (there j)

    -- A point past the source's end and every lane's.
    late : ∀ vs → (∀ {q a} → (q , a) ∈ vs → events s q (out a)) → Σ Pos λ c → Ended (events s) c × (∀ {q a} → (q , a) ∈ vs → Ended (LaneOf F q a) c)
    late []             _ = let (e₀ , y) = source-end in e₀ , (e₀ , y , ≼-refl {e₀}) , λ ()
    late ((q , a) ∷ vs) x = go (lane-end (x (here refl))) (late vs λ i → x (there i))
      where
        go : (Σ Pos λ c → LaneOf F q a c end) → (Σ Pos λ c → Ended (events s) c × (∀ {q a} → (q , a) ∈ vs → Ended (LaneOf F q a) c))
           → Σ Pos λ c → Ended (events s) c × (∀ {q′ a′} → (q′ , a′) ∈ (q , a) ∷ vs → Ended (LaneOf F q′ a′) c)
        go (c₁ , l) (c , (e₀ , y , le) , h) with ≼-or-≻ c₁ c
        ... | inj₁ le₁ = c , (e₀ , y , le) , λ { (here refl) → c₁ , l , le₁ ; (there i) → h i }
        ... | inj₂ lt  = c₁ , (e₀ , y , ≼-trans {e₀} {c} {c₁} le (≺→≼ {c} {c₁} lt)) ,
          λ { (here refl) → c₁ , l , ≼-refl {c₁} ; (there i) → let (d , l′ , le′) = h i in d , l′ , ≼-trans {d} {c} {c₁} le′ (≺→≼ {c} {c₁} lt) }

    over : Σ Pos λ c → Done c
    over = let (c , e , h) = late (outs rx) vals in c , e , λ x _ _ _ → h (known x)

    X = events (mergeMap f s)

    listing = live-merged f s at-root lvs (λ x → proj₁ (lane x)) (proj₁ (listed s at-root (proj₂ source-end))) (proj₂ (listed s at-root (proj₂ source-end)))

    shown : ∀ {k e} → JoinT k e → X k e
    shown {k} y = reached (few-by-tick f s at-root listing k) (≼-refl {k}) y

    -- A value of the merge is one lane's.
    of-lane : ∀ {k b} → JoinT k (out b) → Σ Pos λ q → Σ A λ a → events s q (out a) × LaneOf F q a k (out b)
    of-lane (Joining.lane x _ l _ _) = _ , _ , x , l
    of-lane (Joining.run () _)

  gathered : Shows (mergeMap f s) (concatMap h as)
  gathered = (λ T → let (ks , h) = listing T in ks , λ x le → h (proj₁ x) le) , whole-run (finished (proj₂ over))
    where
      whole-run : Ended JoinT (proj₁ over) → Σ _ λ us → Finishes (mergeMap f s) us × us ↭ concatMap h as
      whole-run (c , z , _) = go (reach (plain (mergeMap f s)) (simulated (plain (mergeMap f s))) [] (seen-at (plain (mergeMap f s)) (shown z) tt) tt tt)
        where
          go : (Σ _ λ ys → Met X (ys ++ [ (c , end) ])) → Σ _ λ us → Finishes (mergeMap f s) us × us ↭ concatMap h as
          go (ys , m) = values rs , (rs , m , ends-snoc ys , refl) ,
              ↭-trans (map⁺ proj₂ (∼bag⇒↭ (unique∧set⇒bag (rising-unique (rising m)) G.once (mk⇔ there-on back-on))))
                (subst (λ w → L.map proj₂ G.rows ↭ concatMap h w) (proj₂ (proj₂ (proj₂ fin))) G.list)
            where
              rs = ys ++ [ (c , end) ]
              module G = Laid (laid (outs rx) (rising mx) vals)

              there-on : ∀ {z} → z ∈ outs rs → z ∈ G.rows
              there-on i = let (_ , _ , x , l) = of-lane (proj₁ (proj₁ (run-row m (out-in rs i)))) in G.into (known x) l

              back-on : ∀ {z} → z ∈ G.rows → z ∈ outs rs
              back-on i = let (_ , _ , j , l) = G.from i in all-met (inv-at (plain (mergeMap f s))) m (ends-snoc ys) (shown (J.lane (vals j) tt l (λ ()) tt))
