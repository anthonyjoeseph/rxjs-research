{-# OPTIONS --safe --guardedness #-}

-- THE ERASURE'S ROW FACTS, CARRIED FROM THE APPROXIMANTS TO THE MEANING.
-- At each approximant the program's elaboration carries the plain run (`erasingₙ`), so there the i-th value is the i-th, at one rank, its
-- instant over exactly when the other's is, and either side ends exactly
-- when the other does.  Each fact reaches the meaning by the
-- approximants' truth (`denotation.Laws.Truthful`): a row of the meaning
-- with finitely many before it is a row of every deep enough approximant,
-- its past too, and a row an approximant shows is the meaning's.
--
-- An instant's being over looks past its row, so it carries by its exit:
-- a reached row of a later instant, read off that instant's first row;
-- the end, a row shown; or a finite run, which is all of the meaning.
module sobs.proof.assembly.Approximants where

open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using ([])
import Data.List.Relation.Unary.Any as Any
open import Data.Maybe using (just)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

open import denotation.Position using (Pos; root)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (out; end; EmissionSet; module Values; enter; approx)
open import denotation.Laws.Modulus using (AgreeTo; upto; AgreeTo-sym; ≼-refl)
open import denotation.Laws.Worlds using (Ok; Hots; InvAt)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws using (inv-approx; inv-⟦⟧) renaming (from to within)
open import sobs.implementation.InstEmit using (value; begin; valuesOf; IE)
open import library.Programs using (Kind; Unbatched; plain; events)
open import sobs.implementation.SObs using (module Elaborate)
open import library.Stamps using (Rank; Over; Left)
open import sobs.implementation.Operators using (core)
open import sobs.proof.Relations using (elaborated)
open import library.EnterFew using (enter-few)
open import denotation.Laws.Shows using (k-shows)
open import denotation.Laws.ShowsEv using (sk-approx)
open import library.Reach using (module Reached)
open import library.Attribution using (Live; Single; V; Every; One; Reads)
open import library.Attributed using (Attribution; module Attributed)
open import sobs.proof.assembly.TableErasure using (erasingᵀ)
open import sobs.proof.assembly.RootErasure using (live-plain)
open import library.Settled using (module Run)
open import library.FewClear using (ok-root)
open import sobs.proof.assembly.RootDeep using (ok-core)
open import denotation.Laws.Limit using (Eventually; at-stage; both)
open import library.Carry using (nth-ag; live-ag; rank-ag)
open import library.TowardRows using (value-row; module Toward; VE)

open Elaborate {C = Timeline} ending using (elaborate)
open Values using (Nth)
open Equivalence using (to; from)

private
  ok₀ : Ok (Hots []) root
  ok₀ = tt , λ ()

  okᶜ : Ok (Hots []) core
  okᶜ = tt , λ ()

------------------------------------------------------------------------
-- The erasure at each approximant

-- One value or none off each elaborated emit.
single-values : ∀ {A} → Single {IE A} valuesOf
single-values (value a) = inj₂ (a , refl)
single-values begin  = inj₁ refl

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
erasingₙ : ∀ n {k A} (o : Unbatched k [] A)
         → Attribution Every (One valuesOf) (Reads valuesOf) (enter (approx n (plain o) []) root) (enter (approx n (elaborate (plain o)) []) core) root root
erasingₙ n o = erasingᵀ n o

private
  module Erₙ (n : ℕ) {k : Kind} {A : Set} (o : Unbatched k [] A) =
    Attributed {A} {IE A} {valuesOf} single-values {enter (approx n (plain o) []) root} {enter (approx n (elaborate (plain o)) []) core}
      (λ {y} {e} {e′} → InvAt.func (inv-approx n (plain o) [] (λ ()) root ok₀) {y} {e} {e′})
      (λ {y} {e} {e′} → InvAt.func (inv-approx n (elaborate (plain o)) [] (λ ()) core okᶜ) {y} {e} {e′})
      (λ {k} {e} → Reached.seen (approx n (plain o) []) root (inv-approx n (plain o) [] (λ ()) root ok₀) {k} {e})
      (λ {k} {e} → Reached.seen (approx n (elaborate (plain o)) []) core (inv-approx n (elaborate (plain o)) [] (λ ()) core okᶜ) {k} {e})
      (λ {k} {e} → enter-few (approx n (plain o) []) root {k} {e}) (λ {k} {e} → live-plain n (plain o) {k} {e})
      (λ {q} → Run.listing n (plain o) root ok-root {q}) (λ {q} → Run.listing n (elaborate (plain o)) core ok-core {q})
      (k-shows λ m → sk-approx m n (plain o) [] (λ ()) root ok₀)
      (erasingₙ n o)

------------------------------------------------------------------------
-- The erasure in the meaning

-- The elaborated program's values, and the plain program's.
VX : ∀ {k A} → Unbatched k [] A → EmissionSet A
VX o = V valuesOf (elaborated o)

-- THE I-TH VALUE IS THE I-TH: before each side's end, the elaborated
-- program's i-th value is its plain program's, at the same rank, its
-- instant over exactly when the other's is; and each side reaches an end
-- exactly when the other does.
module _ {k : Kind} {A : Set} (o : Unbatched k [] A) where
  private
    module TE = Toward (plain o) root ok-root
    module TX = Toward (elaborate (plain o)) core ok-core

    -- Two i-th values, at an approximant holding both: the plain one is
    -- the elaborated one's carried.
    module At {i k k′ a b} (nx : Nth (VX o) i k a) (ne : Nth (VE o) i k′ b) m (aX : AgreeTo k (elaborated o) (TX.tₙ m)) (aE : AgreeTo k′ (events o) (TE.tₙ m)) where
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
    erase-x : ∀ {i k a} → Nth (VX o) i k a → Live (elaborated o) k → Σ Pos λ k′ → Nth (VE o) i k′ a × Live (events o) k′
    erase-x {k = k} nx lx = at-stage (TX.value-down valuesOf nx) λ N ag →
      TE.value-out [_] N (Erₙ.values-ut N o (nth-ag ag valuesOf (≼-refl {k}) nx))

    erase-e : ∀ {i k′ a} → Nth (VE o) i k′ a → Live (events o) k′ → Σ Pos λ k → Nth (VX o) i k a × Live (elaborated o) k
    erase-e {k′ = k′} ne le = at-stage (TE.value-down [_] ne) λ N ag →
      TX.value-out valuesOf N (Erₙ.values-tu N o (nth-ag ag [_] (≼-refl {k′}) ne) (live-ag ag (≼-refl {k′}) le))

    erase-rank : ∀ {i k k′ a b n} → Nth (VX o) i k a → Live (elaborated o) k → Nth (VE o) i k′ b → Live (events o) k′
               → Rank (elaborated o) k n → Rank (events o) k′ n
    erase-rank {k = k} {k′} {n = n} nx _ ne _ r = at-stage (both (TX.value-down valuesOf nx) (TE.value-down [_] ne)) λ m (aX , aE) →
      let module P = At nx ne m aX aE
      in rank-ag (AgreeTo-sym aE) (≼-refl {k′})
           (subst (λ q → Rank (TE.tₙ m) q n) P.own (Erₙ.rank-v m o P.nxm P.image (rank-ag aX (≼-refl {k}) r)))

    erase-over : ∀ {i k k′ a b} → Nth (VX o) i k a → Live (elaborated o) k → Nth (VE o) i k′ b → Live (events o) k′
               → Over valuesOf (elaborated o) (just k) ⇔ Over [_] (events o) (just k′)
    erase-over {k = k} {k′} nx _ ne _ = mk⇔
      (λ ov → at-stage (both seen (TX.over-down valuesOf (proj₁ (proj₂ (value-row valuesOf nx))) ov)) λ m ((aX , aE) , od) →
        TE.over-up [_] m (proj₁ (upto aE {k′} (≼-refl {k′})) (proj₁ (proj₂ (value-row [_] ne)))) (to (at m aX aE) od))
      (λ ov → at-stage (both seen (TE.over-down [_] (proj₁ (proj₂ (value-row [_] ne))) ov)) λ m ((aX , aE) , od) →
        TX.over-up valuesOf m (proj₁ (upto aX {k} (≼-refl {k})) (proj₁ (proj₂ (value-row valuesOf nx)))) (from (at m aX aE) od))
      where
        seen : Eventually λ m → AgreeTo k (elaborated o) (TX.tₙ m) × AgreeTo k′ (events o) (TE.tₙ m)
        seen = both (TX.value-down valuesOf nx) (TE.value-down [_] ne)

        at : ∀ m → AgreeTo k (elaborated o) (TX.tₙ m) → AgreeTo k′ (events o) (TE.tₙ m)
           → Over valuesOf (TX.tₙ m) (just k) ⇔ Over [_] (TE.tₙ m) (just k′)
        at m aX aE = subst (λ q → Over valuesOf (TX.tₙ m) (just k) ⇔ Over [_] (TE.tₙ m) (just q)) P.own
          (Erₙ.over-ut m o P.image (proj₁ (proj₂ P.rowˣ)) (_ , proj₂ (proj₂ P.rowˣ)) (proj₁ (proj₂ P.row)))
          where
            module P = At nx ne m aX aE

    -- No value of the elaborated value's instant left, none of its
    -- counterpart's: a plain value past it is shown, deep enough, beside
    -- the counterpart.
    erase-left : ∀ {i k k′ a b} → Nth (VX o) i k a → Live (elaborated o) k → Nth (VE o) i k′ b → Live (events o) k′
               → Left valuesOf (elaborated o) k → Left [_] (events o) k′
    erase-left {k = k} nx _ ne _ lf {r} er qr ir =
      at-stage (both (both (TX.value-down valuesOf nx) (TE.value-down [_] ne)) (TE.down er tt)) λ m ((aX , aE) , aR) →
        let module P = At nx ne m aX aE
        in subst (λ q → Left [_] (TE.tₙ m) q) P.own (Erₙ.left-ut m o P.image (proj₁ (proj₂ P.row)) (TX.left-down valuesOf {k} lf m))
             (proj₁ (upto aR {r} (≼-refl {r})) er) qr ir

    erase-end : (Σ Pos λ c → elaborated o c end × Live (elaborated o) c) ⇔ (Σ Pos λ c′ → events o c′ end × Live (events o) c′)
    erase-end = mk⇔
      (λ (c , xc , lc) → at-stage (TX.down xc tt) λ N ag →
        TE.end-out N (to (Erₙ.ends N o) (c , proj₁ (upto ag {c} (≼-refl {c})) xc , live-ag ag (≼-refl {c}) lc)))
      (λ (c′ , ec′ , lc′) → at-stage (TE.down ec′ tt) λ N ag →
        TX.end-out N (from (Erₙ.ends N o) (c′ , proj₁ (upto ag {c′} (≼-refl {c′})) ec′ , live-ag ag (≼-refl {c′}) lc′)))
