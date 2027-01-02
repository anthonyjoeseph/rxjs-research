{-# OPTIONS --safe --guardedness #-}

-- APPROXIMANTS REACH THE MEANING: whatever finitely many rows settle of a
-- program, some approximant of it settles the same way.
module library.TowardRows where

import Data.List.Relation.Unary.Any as Any
open import denotation.Laws using (inv-approx; inv-⟦⟧) renaming (from to within)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_]; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; subst)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable.Core using (T?)
open import Tree using (Obs)
open import denotation.Position using (Pos; instant; _≟ⁱ_; _<ᵖ_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Ev; out; end; EmissionSet; Few; Seen; Proper; _≺_; _≼_; module Values; enter; approx; ⟦_⟧)
open import denotation.Read using (Visible)
open import denotation.Laws.Modulus using (AgreeTo; ⟨_⟩; upto; ≼-refl; ≺→≼; ≼-trans; ≼-split; ≼-or-≻; ≺-≼-≺)
open import denotation.Laws.Worlds using (Ok; Hots; InvAt; ⊑-refl)
open import denotation.Laws.ConnectNe using (proper-ag)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.Truth using (Opens; Finite)
open import denotation.Laws.Truthful using (reached; never-lies; finite-true)
open import library.Programs using (Unbatched; events)
open import library.Instants using (_≺ⁱ_; ≺-instant; instant-≺)
open import library.Stamps using (Over; Left)
open import library.MetAtEnd using (visible-unpinned)
open import library.EnterFew using (enter-few)
open import library.Listing using (Listing)
open import library.Attribution using (Live; V; vrow)
open import library.Settled using (module Run)
open import library.TableDen using (Admits; none)
open import denotation.Laws.Limit using (Limit; Eventually)
open import library.Carry using (nth-ag; live-ag; seen-ag)
open Values using (Nth)
open Equivalence using (to; from)

-- A value's own row.
value-row : ∀ {X B : Set} {u : EmissionSet X} (f : X → List B) {i k a} → Nth (V f u) i k a → Σ X λ x → u k (out x) × f x ≡ a ∷ []
value-row {u = u} f n with Nths.nth-val (V f u) n
... | vrow r fx = _ , r , fx

------------------------------------------------------------------------
-- Finitely many rows, and an instant's first

-- Few before a row, finitely many after: finitely many in all.
finite-of : ∀ {X} {u : EmissionSet X} {q ks} → Few u q → (∀ {k e} → u k e → q ≺ k → k ∈ ks) → Finite u
finite-of {u = u} {q} {ks} (ps , h) h′ = ps ++ q ∷ ks , place
  where
    place : ∀ {k e} → u k e → k ∈ ps ++ q ∷ ks
    place {k} x with ≼-or-≻ k q
    ... | inj₂ qk = ∈-++⁺ʳ ps (there (h′ x qk))
    ... | inj₁ kq with ≼-split {k} {q} kq
    ...   | inj₁ lt   = ∈-++⁺ˡ (h x lt)
    ...   | inj₂ refl = ∈-++⁺ʳ ps (here refl)

module _ {X : Set} {u : EmissionSet X} where
  private
    Least : Pos → List Pos → Set
    Least w ks = Σ Pos λ f₁ → Σ (Ev X) (u f₁) × instant f₁ ≡ instant w × f₁ ≼ w × (∀ {m} → m ∈ ks → instant m ≡ instant w → f₁ ≼ m)

    least : ∀ {w ew} → u w ew → (ks : List Pos) → (∀ {m} → m ∈ ks → m ≺ w × Σ (Ev X) (u m)) → Least w ks
    least {w} {ew} uw [] _ = w , (ew , uw) , refl , ≼-refl {w} , λ ()
    least {w} uw (m ∷ ks) s with least uw ks (λ i → s (there i)) | instant m ≟ⁱ instant w
    ... | f₁ , xf , if , fw , all | no ne = f₁ , xf , if , fw , λ { (here refl) im → ⊥-elim (ne im) ; (there i) im → all i im }
    ... | f₁ , xf , if , fw , all | yes im with T? (m <ᵖ f₁)
    ...   | yes mf = m , proj₂ (s (here refl)) , im , ≺→≼ {m} {w} (proj₁ (s (here refl))) ,
      λ { (here refl) _ → ≼-refl {m} ; {m′} (there i) im′ → ≼-trans {m} {f₁} {m′} (≺→≼ {m} {f₁} mf) (all i im′) }
    ...   | no nf = f₁ , xf , if , fw , λ { (here refl) _ → nf ; (there i) im′ → all i im′ }

  -- Where finitely many rows precede and they are listed, a row's instant
  -- has a first row.
  opening : Listing u → ∀ {w ew} → u w ew → Few u w
          → Σ Pos λ f₁ → Σ (Ev X) (u f₁) × instant f₁ ≡ instant w × f₁ ≼ w × Opens u f₁
  opening lst {w} uw F with lst F
  ... | ks , cover , sound with least uw ks sound
  ...   | f₁ , xf , if , fw , all = f₁ , xf , if , fw , op
    where
      op : Opens u f₁
      op {k} x ik with ≼-or-≻ w k
      ... | inj₁ wk = ≼-trans {f₁} {w} {k} fw wk
      ... | inj₂ kw = all (cover x kw) (trans ik if)

------------------------------------------------------------------------
-- A closed program's approximants and its meaning

module Toward {A : Set} (s : Obs Timeline [] A) (p : Pos) (adm : Admits none p) where
  private
    ok : Ok (Hots []) p
    ok = proj₁ (proj₁ adm) , λ ()

  t : EmissionSet A
  t = enter (⟦ s ⟧ []) p

  tₙ : ℕ → EmissionSet A
  tₙ n = enter (approx n s []) p

  -- The meaning is its approximants' limit.
  reach : Limit tₙ t
  reach = reached s [] (λ ()) p ok

  down : ∀ {q e} → t q e → Visible e → Eventually λ m → AgreeTo q t (tₙ m)
  down x v = reach (enter-few (⟦ s ⟧ []) p x (visible-unpinned v))

  -- A row an approximant shows: the meaning's, its past too.
  up : ∀ n {q e} → tₙ n q e → Visible e → AgreeTo q (tₙ n) t
  up n x v = never-lies s [] (λ ()) p ok n (enter-few (approx n s []) p x (visible-unpinned v)) (inj₂ (_ , x , v))

  -- A value's row, either way.
  value-down : ∀ {B : Set} (f : A → List B) {i k a} → Nth (V f t) i k a → Eventually λ m → AgreeTo k t (tₙ m)
  value-down f n with Nths.nth-val (V f t) n
  ... | vrow r _ = down r tt

  value-up : ∀ {B : Set} (f : A → List B) n {i k a} → Nth (V f (tₙ n)) i k a → AgreeTo k (tₙ n) t
  value-up f n nk with Nths.nth-val (V f (tₙ n)) nk
  ... | vrow r _ = up n r tt

  -- A live value an approximant shows, or a live end, is the meaning's.
  value-out : ∀ {B : Set} (f : A → List B) n {i a} → (Σ Pos λ k → Nth (V f (tₙ n)) i k a × Live (tₙ n) k) → Σ Pos λ k → Nth (V f t) i k a × Live t k
  value-out f n (k , nk , lv) = k , nth-ag (value-up f n nk) f (≼-refl {k}) nk , live-ag (value-up f n nk) (≼-refl {k}) lv

  end-out : ∀ n → (Σ Pos λ c → tₙ n c end × Live (tₙ n) c) → Σ Pos λ c → t c end × Live t c
  end-out n (c , x , lv) = c , proj₁ (upto (up n x tt) {c} (≼-refl {c})) x , live-ag (up n x tt) (≼-refl {c}) lv

  -- NO VALUE LEFT IN THE MEANING is none left in any approximant.
  left-down : ∀ {B : Set} (f : A → List B) {q} → Left f t q → ∀ m → Left f (tₙ m) q
  left-down f lf m {k} x qk ik = lf (proj₁ (upto (up m x tt) {k} (≼-refl {k})) x) qk ik

  -- AN INSTANT OVER IN THE MEANING is over in every deep enough approximant.
  over-down : ∀ {B : Set} (f : A → List B) {q x} → t q (out x) → Over f t (just q)
            → Eventually λ m → Over f (tₙ m) (just q)
  over-down f {q} tq (lf , inj₁ (k , e , sn , qk , d)) with reach (proj₂ sn)
  ... | N , ag = N , λ m le → left-down f {q} lf m , inj₁ (k , e , seen-ag (ag m le) (≼-refl {k}) sn , qk , d)
  over-down f {q} tq (lf , inj₂ (ks , h)) = length L , λ m le → left-down f {q} lf m , inj₂ (ks , spent m le)
    where
      fin : Finite t
      fin = finite-of (enter-few (⟦ s ⟧ []) p tq tt) (λ x qk → proj₁ (h x qk))

      L : List Pos
      L = proj₁ fin

      same : ∀ m → length L ≤ m → ∀ {y e} → (t y e → tₙ m y e) × (tₙ m y e → t y e)
      same m le {y} {e} = within m s [] (λ ()) p ok y e (inj₁ (L , le , λ x _ _ → inj₂ (Any.map (λ { refl → ⊑-refl _ }) (proj₂ fin x))))

      spent : ∀ m → length L ≤ m → ∀ {k e} → tₙ m k e → q ≺ k → k ∈ ks × Proper (tₙ m) k e
      spent m le {k} x qk with h (proj₂ (same m le) x) qk
      ... | mk , pr = mk , proj₁ (upto (proper-ag {Q = k} ⟨ (λ {y} {e} _ → same m le {y} {e}) ⟩) {k} (≼-refl {k})) pr

  -- AN INSTANT OVER IN AN APPROXIMANT is over in the meaning.
  over-up : ∀ {B : Set} (f : A → List B) n {q x} → tₙ n q (out x) → Over f (tₙ n) (just q) → Over f t (just q)
  over-up f n {q} tq (lf , inj₁ (k₁ , e₁ , sn@((tk₁ , pr₁) , F₁) , qk₁ , inj₂ refl)) =
    left , inj₁ (k₁ , end , seen-ag ag₁ (≼-refl {k₁}) sn , qk₁ , inj₂ refl)
    where
      ag₁ : AgreeTo k₁ (tₙ n) t
      ag₁ = up n tk₁ tt

      left : Left f t q
      left {k} x qk ik with ≼-or-≻ k k₁
      ... | inj₁ kk₁ = lf (proj₂ (upto ag₁ {k} kk₁) x) qk ik
      ... | inj₂ k₁k with InvAt.quiet (inv-⟦⟧ s [] (λ ()) p ok) (proj₁ (upto ag₁ {k₁} (≼-refl {k₁})) tk₁) x k₁k
      ...   | _ , () , _
  over-up f n {q} tq (lf , inj₁ (k₁ , e₁ , ((tk₁ , pr₁) , F₁) , qk₁ , inj₁ ne)) = at-first (opening (Run.listing n s p adm) tk₁ F₁)
    where
      later₁ : instant q ≺ⁱ instant k₁
      later₁ = ≺-instant q k₁ qk₁ (λ eq → ne (sym eq))

      at-first : (Σ Pos λ f₁ → Σ (Ev A) (tₙ n f₁) × instant f₁ ≡ instant k₁ × f₁ ≼ k₁ × Opens (tₙ n) f₁) → Over f t (just q)
      at-first (f₁ , (e′ , xf) , if , fk₁ , opens) = left , inj₁ (f₁ , e′ , seen-ag ag₁ (≼-refl {f₁}) sn₁ , instant-≺ q f₁ later , inj₁ nf₁)
        where
          F₁′ : Few (tₙ n) f₁
          F₁′ = proj₁ F₁ , λ {k} x kf → proj₂ F₁ x (≺-≼-≺ {k} {f₁} {k₁} kf fk₁)

          ag₁ : AgreeTo f₁ (tₙ n) t
          ag₁ = never-lies s [] (λ ()) p ok n F₁′ (inj₁ opens)

          sn₁ : Seen (tₙ n) f₁ e′
          sn₁ = (xf , λ {c} xc → ≼-trans {f₁} {k₁} {c} fk₁ (pr₁ xc)) , F₁′

          later : instant q ≺ⁱ instant f₁
          later = subst (instant q ≺ⁱ_) (sym if) later₁

          nf₁ : instant f₁ ≢ instant q
          nf₁ eq = ne (trans (sym if) eq)

          left : Left f t q
          left {k} x qk ik = lf (proj₂ (upto ag₁ {k} (≺→≼ {k} {f₁} (instant-≺ k f₁ (subst (_≺ⁱ instant f₁) (sym ik) later)))) x) qk ik
  over-up f n {q} tq (lf , inj₂ (ks , h)) =
    (λ x qk ik → lf (proj₂ eq x) qk ik) ,
    inj₂ (ks , λ {k} x qk → proj₁ (h (proj₂ eq x) qk) , proj₁ (upto (proper-ag {Q = k} ⟨ (λ {y} {e} _ → eq {y} {e}) ⟩) {k} (≼-refl {k})) (proj₂ (h (proj₂ eq x) qk)))
    where
      eq : ∀ {y e} → (tₙ n y e → t y e) × (t y e → tₙ n y e)
      eq = finite-true s [] (λ ()) p ok n (finite-of (enter-few (approx n s []) p tq tt) (λ x qk → proj₁ (h x qk)))

VE : ∀ {k A} → Unbatched k [] A → EmissionSet A
VE o = V [_] (events o)
