{-# OPTIONS --safe --guardedness #-}

-- THE ERASURE'S ROW FACTS, CARRIED FROM THE APPROXIMANTS TO THE MEANING.
-- At each approximant the program's elaboration, where the top subscribes
-- it (`core`), carries the plain run (`erasingₙ`), so there the i-th value is the i-th, at one rank, its
-- instant over exactly when the other's is, and either side ends exactly
-- when the other does.  Each fact reaches the meaning by the
-- approximants' truth (`denotation.Laws.Truthful`): a row of the meaning
-- with finitely many before it is a row of every deep enough approximant,
-- its past too, and a row an approximant shows is the meaning's.
--
-- An instant's being over looks past its row, so it carries by its exit:
-- a reached row of a later instant, read off that instant's first row;
-- the end, a row shown; or a finite run, which is all of the meaning.
module simultaneous.Approximants where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_]; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using ([])
import Data.List.Relation.Unary.Any as Any
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Bool using (true; false)
open import Data.Unit using (tt)
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; subst)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; instant; _≟ᵖ_; _≟ⁱ_; _<ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; end; EmissionSet; Few; Seen; Proper; _≺_; _≼_; module Values; enter; approx; ⟦_⟧)
open import denotation.Read using (Visible)
open import denotation.Laws.Modulus using (AgreeTo; ⟨_⟩; upto; AgreeTo-sym; ≼-refl; ≺→≼; ≼-trans; ≼-split; ≼-or-≻; ≺-≼-≺)
open import denotation.Laws.Worlds using (Ok; Hots; InvAt; ⊑-refl)
open import denotation.Laws.ConnectNe using (proper-ag)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws using (inv-approx; inv-⟦⟧) renaming (from to within)
open import denotation.Laws.Truth using (Opens; Finite)
open import denotation.Laws.Truthful using (reached; never-lies; finite-true)
open import simultaneous.InstEmit using (instEmit; value; mark; valuesOf)
open import simultaneous.SObs using (SObs; plain; lone; module Elaborate)
open import simultaneous.Instants using (_≺ⁱ_; ≺-instant; instant-≺)
open import simultaneous.Relations using (Rank; Over; Left; events)
open import simultaneous.Reaching using (visible-unpinned)
open import simultaneous.EnterFew using (enter-few)
open import denotation.Laws.Shows using (k-shows)
open import denotation.Laws.ShowsEv using (sk-approx)
open import simultaneous.Listing using (Listing)
open import simultaneous.Reach using (module Reached)
open import simultaneous.Attribution using (Live; Single; V; vrow; Every; One; Reads)
open import simultaneous.Attributed using (Attribution; module Attributed)
open import simultaneous.TableErasure using (erasingᵀ)
open import simultaneous.RootErasure using (live-plain)
open import simultaneous.Settled using (module Run)
open import simultaneous.RootDeep using (ok-root)
open import simultaneous.TableDen using (Admits; none)
open import denotation.Laws.Limit using (Limit; Eventually; at-stage; both)
open import simultaneous.Carry using (nth-ag; live-ag; rank-ag; seen-ag)
open import simultaneous.TableTop using (core₀)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab)
open Values using (Nth)
open Equivalence using (to; from)

private
  ok₀ : Ok (Hots []) root
  ok₀ = tt , λ ()

  okᶜ : Ok (Hots []) core₀
  okᶜ = tt , λ ()

  ok₁ : Admits none core₀
  ok₁ = (tt , λ { (_ , ()) }) , tt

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
  over-up f n {q} tq (lf , inj₁ (k₁ , e₁ , ((tk₁ , pr₁) , F₁) , qk₁ , inj₁ ne)) = at-first (opening (Run.listing true n s p adm) tk₁ F₁)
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

------------------------------------------------------------------------
-- The erasure at each approximant

-- The program's elaboration, where the top subscribes it.
coreˢ : ∀ {A} → SObs [] A → Obs Timeline [] (IE A)
coreˢ o = elab (λ i → i) (plain o)

core : ∀ {A} → SObs [] A → EmissionSet (IE A)
core o = enter (⟦ coreˢ o ⟧ []) core₀

-- One value or none off each elaborated emit.
single-values : ∀ {A} → Single {IE A} valuesOf
single-values (instEmit (value a) _) = inj₂ (a , refl)
single-values (instEmit (mark _) _)  = inj₁ refl

-- THE ELABORATION CARRIES THE PLAIN RUN, at each approximant: each
-- unpinned plain row at or before the end is carried by the elaborated
-- row elaborating it, a value by its value and the end by the end, in
-- order, instant for instant.  The elaboration adds no instant and holds
-- no value; switch, exhaust and the bounded queue are the real cases.
--
-- REFUTED: e10449e the ranks agreeing, with a rank counting only instants
--   holding rows: a run with no row in the subscribe frame ranks its
--   values one below its elaboration, whose subscribed mark lies there.
-- DEAD ROUTE: carrying every row, past the ends too.  A connect whose
--   body ends at once puts its source's burst pins past its end in the
--   subscribe frame, and the elaboration's end is that frame's last row:
--   no elaborated row lies past it to carry them in order.
-- DEAD ROUTE: carrying the pins in order.  Concat's elaboration
--   subscribes a queued lane under its own readers, so a pin of a later
--   lane's subscribe can fall past a value the plain run puts after it:
--   no elaborated row carries it in order.  A pin is carried only into
--   its instant, which is all a rank or an exit reads of it.
-- DEAD ROUTE: carrying the meaning directly, as the approximants' limit.
--   Each approximant's carry picks its own map and image; nothing makes
--   them agree from one index to the next, and an image is not fixed by
--   the fields (a plain skip may sit on any unshown elaborated row of its
--   instant), so no limit carry is assembled from them.
-- REFUTED: 711567f3 finitely many elaborated rows past every plain row's
--   carrier, outright: a connect whose source is an endless synchronous
--   burst under a silent body leaves endlessly many elaborated rows past
--   each; finitely many follow only a plain row past which finitely many
--   do.
-- REFUTED: 711567f3 every elaborated row put on a plain row or ahead of
--   all: under `connect (of [1]) (λ _ → ones)` a pin lies past endlessly
--   many carriers, so no reader reaches it to put it anywhere; only rows
--   a reader reaches are placed, each in the instant of a carrier.
erasingₙ : ∀ n {A} (o : SObs [] A)
         → Attribution Every (One valuesOf) (Reads valuesOf) (enter (approx n (plain o) []) root) (enter (approx n (coreˢ o) []) core₀) root root
erasingₙ n o = erasingᵀ n o

private
  module Erₙ (n : ℕ) {A : Set} (o : SObs [] A) =
    Attributed {A} {IE A} {valuesOf} single-values {enter (approx n (plain o) []) root} {enter (approx n (coreˢ o) []) core₀}
      (λ {y} {e} {e′} → InvAt.func (inv-approx n (plain o) [] (λ ()) root ok₀) {y} {e} {e′})
      (λ {y} {e} {e′} → InvAt.func (inv-approx n (coreˢ o) [] (λ ()) core₀ okᶜ) {y} {e} {e′})
      (λ {k} {e} → Reached.seen (approx n (plain o) []) root (inv-approx n (plain o) [] (λ ()) root ok₀) {k} {e})
      (λ {k} {e} → Reached.seen (approx n (coreˢ o) []) core₀ (inv-approx n (coreˢ o) [] (λ ()) core₀ okᶜ) {k} {e})
      (λ {k} {e} → enter-few (approx n (plain o) []) root {k} {e}) (λ {k} {e} → live-plain n (plain o) {k} {e})
      (λ {q} → Run.listing true n (plain o) root ok-root {q}) (λ {q} → Run.listing false n (coreˢ o) core₀ ok₁ {q})
      (k-shows λ m → sk-approx m n (plain o) [] (λ ()) root ok₀)
      (erasingₙ n o)

------------------------------------------------------------------------
-- The erasure in the meaning

-- The core's values, and the plain program's.
VC : ∀ {A} → SObs [] A → EmissionSet A
VC o = V valuesOf (core o)

VE : ∀ {A} → SObs [] A → EmissionSet A
VE o = V [_] (events o)

-- THE I-TH VALUE IS THE I-TH: before each side's end, the elaborated
-- program's i-th value is its plain program's, at the same rank, its
-- instant over exactly when the other's is; and each side reaches an end
-- exactly when the other does.
module _ {A : Set} (o : SObs [] A) where
  private
    module TE = Toward (plain o) root ok-root
    module TX = Toward (coreˢ o) core₀ ok₁

    -- Two i-th values, at an approximant holding both: the plain one is
    -- the elaborated one's carried.
    module At {i k k′ a b} (nx : Nth (VC o) i k a) (ne : Nth (VE o) i k′ b) m (aX : AgreeTo k (core o) (TX.tₙ m)) (aE : AgreeTo k′ (events o) (TE.tₙ m)) where
      nxm : Nth (V valuesOf (TX.tₙ m)) i k a
      nxm = nth-ag aX valuesOf (≼-refl {k}) nx

      nem : Nth (V [_] (TE.tₙ m)) i k′ b
      nem = nth-ag aE [_] (≼-refl {k′}) ne

      carried : Σ Pos λ k₀ → Attribution.Img (erasingₙ m o) k₀ k × Nth (V [_] (TE.tₙ m)) i k₀ a
      carried = Erₙ.nth-ut m o nxm

      image : Attribution.Img (erasingₙ m o) (proj₁ carried) k
      image = proj₁ (proj₂ carried)

      row : Σ A λ x → TE.tₙ m (proj₁ carried) (out x) × [ x ] ≡ a ∷ []
      row = value-row [_] (proj₂ (proj₂ carried))

      rowˣ : Σ (IE A) λ x → TX.tₙ m k (out x) × valuesOf x ≡ a ∷ []
      rowˣ = value-row valuesOf nxm

      own : proj₁ carried ≡ k′
      own = Nths.nth-fun (V [_] (TE.tₙ m)) (proj₂ (proj₂ carried)) nem

  opaque
    core-x : ∀ {i k a} → Nth (VC o) i k a → Live (core o) k → Σ Pos λ k′ → Nth (VE o) i k′ a × Live (events o) k′
    core-x {k = k} nx lx = at-stage (TX.value-down valuesOf nx) λ N ag →
      TE.value-out [_] N (Erₙ.values-ut N o (nth-ag ag valuesOf (≼-refl {k}) nx))

    core-e : ∀ {i k′ a} → Nth (VE o) i k′ a → Live (events o) k′ → Σ Pos λ k → Nth (VC o) i k a × Live (core o) k
    core-e {k′ = k′} ne le = at-stage (TE.value-down [_] ne) λ N ag →
      TX.value-out valuesOf N (Erₙ.values-tu N o (nth-ag ag [_] (≼-refl {k′}) ne) (live-ag ag (≼-refl {k′}) le))

    core-rank : ∀ {i k k′ a b n} → Nth (VC o) i k a → Live (core o) k → Nth (VE o) i k′ b → Live (events o) k′
               → Rank (core o) k n → Rank (events o) k′ n
    core-rank {k = k} {k′} {n = n} nx _ ne _ r = at-stage (both (TX.value-down valuesOf nx) (TE.value-down [_] ne)) λ m (aX , aE) →
      let module P = At nx ne m aX aE
      in rank-ag (AgreeTo-sym aE) (≼-refl {k′})
           (subst (λ q → Rank (TE.tₙ m) q n) P.own (Erₙ.rank-v m o P.nxm P.image (rank-ag aX (≼-refl {k}) r)))

    core-over : ∀ {i k k′ a b} → Nth (VC o) i k a → Live (core o) k → Nth (VE o) i k′ b → Live (events o) k′
               → Over valuesOf (core o) (just k) ⇔ Over [_] (events o) (just k′)
    core-over {k = k} {k′} nx _ ne _ = mk⇔
      (λ ov → at-stage (both seen (TX.over-down valuesOf (proj₁ (proj₂ (value-row valuesOf nx))) ov)) λ m ((aX , aE) , od) →
        TE.over-up [_] m (proj₁ (upto aE {k′} (≼-refl {k′})) (proj₁ (proj₂ (value-row [_] ne)))) (to (at m aX aE) od))
      (λ ov → at-stage (both seen (TE.over-down [_] (proj₁ (proj₂ (value-row [_] ne))) ov)) λ m ((aX , aE) , od) →
        TX.over-up valuesOf m (proj₁ (upto aX {k} (≼-refl {k})) (proj₁ (proj₂ (value-row valuesOf nx)))) (from (at m aX aE) od))
      where
        seen : Eventually λ m → AgreeTo k (core o) (TX.tₙ m) × AgreeTo k′ (events o) (TE.tₙ m)
        seen = both (TX.value-down valuesOf nx) (TE.value-down [_] ne)

        at : ∀ m → AgreeTo k (core o) (TX.tₙ m) → AgreeTo k′ (events o) (TE.tₙ m)
           → Over valuesOf (TX.tₙ m) (just k) ⇔ Over [_] (TE.tₙ m) (just k′)
        at m aX aE = subst (λ q → Over valuesOf (TX.tₙ m) (just k) ⇔ Over [_] (TE.tₙ m) (just q)) P.own
          (Erₙ.over-ut m o P.image (proj₁ (proj₂ P.rowˣ)) (_ , proj₂ (proj₂ P.rowˣ)) (proj₁ (proj₂ P.row)))
          where
            module P = At nx ne m aX aE

    -- No value of the elaborated value's instant left, none of its
    -- counterpart's: a plain value past it is shown, deep enough, beside
    -- the counterpart.
    core-left : ∀ {i k k′ a b} → Nth (VC o) i k a → Live (core o) k → Nth (VE o) i k′ b → Live (events o) k′
               → Left valuesOf (core o) k → Left [_] (events o) k′
    core-left {k = k} nx _ ne _ lf {r} er qr ir =
      at-stage (both (both (TX.value-down valuesOf nx) (TE.value-down [_] ne)) (TE.down er tt)) λ m ((aX , aE) , aR) →
        let module P = At nx ne m aX aE
        in subst (λ q → Left [_] (TE.tₙ m) q) P.own (Erₙ.left-ut m o P.image (proj₁ (proj₂ P.row)) (TX.left-down valuesOf {k} lf m))
             (proj₁ (upto aR {r} (≼-refl {r})) er) qr ir

    core-end : (Σ Pos λ c → core o c end × Live (core o) c) ⇔ (Σ Pos λ c′ → events o c′ end × Live (events o) c′)
    core-end = mk⇔
      (λ (c , xc , lc) → at-stage (TX.down xc tt) λ N ag →
        TE.end-out N (to (Erₙ.ends N o) (c , proj₁ (upto ag {c} (≼-refl {c})) xc , live-ag ag (≼-refl {c}) lc)))
      (λ (c′ , ec′ , lc′) → at-stage (TE.down ec′ tt) λ N ag →
        TX.end-out N (from (Erₙ.ends N o) (c′ , proj₁ (upto ag {c′} (≼-refl {c′})) ec′ , live-ag ag (≼-refl {c′}) lc′)))
