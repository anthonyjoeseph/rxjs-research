{-# OPTIONS --safe --guardedness #-}

-- THE ERASURE, READ OFF ONE CUT PER INSTANT.  Where every instant is
-- finite, the program up to any tick is one of its cuts, a finite table
-- (`simultaneous.OverrunAgree.closed-cut`), and so is its elaboration,
-- which overruns no earlier (`simultaneous.TableCorr.Rel.over`).  So a
-- row's image is read off the cut chosen for the row's own tick (`Img`):
-- two rows of one tick share a cut, where the tables correspond along
-- one map (`simultaneous.TableCorr.Corr`); two rows of different ticks
-- are imaged at those ticks, in order.  No image is chosen twice, and no
-- limit is taken.
--
-- DEAD ROUTE: the erasure of every program, its hypothesis dropped.  A
--   program with a synchronous loop has no last row before its next
--   instant, so an image must be read off a cut the loop overran, and
--   what a deeper cut would show there has to be carried through every
--   operator beside the rows.
-- RECOVERY: git show 5da952e2^ restores the erasure by induction over the
--   emission sets themselves, with no cut, its switch cut proven.
-- RECOVERY: git show 5763bc13 restores the erasure of every program,
--   proven, over the cuts a loop overruns.
module simultaneous.RootErasure where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; foldr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; _+_; _≤_; _<_; _⊔_; z≤n)
open import Data.Nat.Properties using (≤-refl; ≤-reflexive; ≤-trans; <-≤-trans; <-irrefl; <-cmp; _≟_; _≤?_; ≰⇒>; m≤m⊔n; m≤n⊔m)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (_⇔_; mk⇔)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst₂)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; frame; cascade; _∙_; tick; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; skip; end; pin; Unpinned; EmissionSet; Few; _≺_; enter; ⟦_⟧)
open import denotation.Laws.Modulus using (≺→≼; ≼-split; ≼-or-≻; ≺-irrefl)
open import denotation.Laws.Ticks using (tick-lt; tick-≺)
open import denotation.Laws.Worlds using (Ok; Hots)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Relations using (Spent)
open import simultaneous.Attribution using (Live; Every; One; Reads; Shown)
open import simultaneous.Attributed using (Attribution; Into)
open import simultaneous.Finite using (listed; listing-few)
open import simultaneous.Overrun using (Over; After; FiniteInstants)
open import simultaneous.OverrunAgree using (closed-cut)
open import simultaneous.TableCorr using (Corr; Rel; module Rel; keys; in-keys)
open import simultaneous.TableKit using (TR; M; ends)
open import simultaneous.Budget using (Budget; both)
open import simultaneous.TableTop using (Top; module Top; Plain; At; core₀)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

-- Rows of one instant are at one tick.
same-tick : ∀ {x y} → instantOf x ≡ instantOf y → tick x ≡ tick y
same-tick {frame ∙ _}         {frame ∙ _}         refl = refl
same-tick {cascade _ _ _ ∙ _} {cascade _ _ _ ∙ _} refl = refl

-- The latest tick of a list's.
latest : List Pos → ℕ
latest = foldr (λ k m → tick k ⊔ m) 0

latest-≥ : ∀ {k ks} → k ∈ ks → tick k ≤ latest ks
latest-≥ {k} {_ ∷ ks} (here refl) = m≤m⊔n (tick k) (latest ks)
latest-≥ {_} {j ∷ ks} (there m)   = ≤-trans (latest-≥ m) (m≤n⊔m (tick j) (latest ks))

-- THE ELABORATED CUT OF A TICK RUNS OVER NO EARLIER than the plain one.
later-over : ∀ {A} {P : Obs Timeline [] A} {Q : Obs Timeline [] (IE A)} (fin : FiniteInstants P) → (∀ n → Top n P Q core₀)
           → ∀ T → After (Over (3 + proj₁ (fin T)) (proj₁ (fin T)) Q [] core₀) T
later-over fin top T v = let (_ , w , le) = Rel.over (Top.rel (top (both (proj₁ (fin T))))) v in <-≤-trans (proj₂ (fin T) w) le

module Erased {A : Set} (P : Obs Timeline [] A) (Q : Obs Timeline [] (IE A)) (fin : FiniteInstants P) (top : ∀ n → Top n P Q core₀) where
  t : EmissionSet A
  t = enter (⟦ P ⟧ []) root

  u : EmissionSet (IE A)
  u = enter (⟦ Q ⟧ []) core₀

  ------------------------------------------------------------------------
  -- The cut of a tick

  private
    -- How far it reads.
    far : ℕ → ℕ
    far T = proj₁ (fin T)

    cut : ℕ → Budget
    cut T = both (far T)

    cP : ℕ → EmissionSet A
    cP T = TR (Plain (cut T) P)

    cQ : ℕ → EmissionSet (IE A)
    cQ T = TR (At (cut T) Q core₀)

    φ : ℕ → Pos → Pos
    φ T = Rel.φ (Top.rel (top (cut T)))

    Late : ℕ → Pos → Set
    Late T = Rel.Late (Top.rel (top (cut T)))

    C : ∀ T → Corr root core₀ (φ T) (Rel.Put (Top.rel (top (cut T)))) (Late T) (Rel.Hd (Top.rel (top (cut T)))) (cP T) (cQ T)
    C T = Rel.corr (Top.rel (top (cut T)))

    ok : ∀ {p} → p ≡ root ⊎ p ≡ core₀ → Ok (Hots []) p
    ok (inj₁ refl) = tt , λ ()
    ok (inj₂ refl) = tt , λ ()

    -- So each run up to the tick is its cut.
    tI : ∀ {T k e} → tick k ≤ T → t k e → cP T k e
    tI {T} le = proj₁ (closed-cut (3 + far T) (far T) P root (ok (inj₁ refl)) (proj₂ (fin T)) le)

    tO : ∀ {T k e} → tick k ≤ T → cP T k e → t k e
    tO {T} le = proj₂ (closed-cut (3 + far T) (far T) P root (ok (inj₁ refl)) (proj₂ (fin T)) le)

    uI : ∀ {T k e} → tick k ≤ T → u k e → cQ T k e
    uI {T} le = proj₁ (closed-cut (3 + far T) (far T) Q core₀ (ok (inj₂ refl)) (later-over fin top T) le)

    uO : ∀ {T k e} → tick k ≤ T → cQ T k e → u k e
    uO {T} le = proj₂ (closed-cut (3 + far T) (far T) Q core₀ (ok (inj₂ refl)) (later-over fin top T) le)

  -- Finitely many rows precede any position.
  few : ∀ {l} → Few u l
  few = listing-few (listed Q core₀ (tt , λ ()) λ T → far T , later-over fin top T)

  ------------------------------------------------------------------------
  -- Images

  private
    -- A row of its own image, at a tick's cut.
    Mine : ℕ → Pos → Set
    Mine T k = Σ (Ev A) λ e → cP T k e × Unpinned e × ¬ Late T k

    mine : ∀ {T k e} → cP T k e → Unpinned e → ¬ Late T k → Mine T k
    mine {e = e} x un nl = e , x , un , nl

    ticks : ∀ {T k} → Mine T k → tick (φ T k) ≡ tick k
    ticks {T} (_ , x , un , nl) = Top.ticks (top (cut T)) x un nl

  -- A plain row on its image, along the map of its tick's cut.
  Img : Pos → Pos → Set
  Img k l = Σ ℕ λ T → tick k ≡ T × Mine T k × l ≡ φ T k

  img-tick : ∀ {k l} → Img k l → tick l ≡ tick k
  img-tick (_ , _ , o , refl) = ticks o

  img-row : ∀ {k l} → Img k l → Σ (Ev A) λ e → t k e × Unpinned e
  img-row (_ , tk , (e , x , un , _) , _) = e , tO (≤-reflexive tk) x , un

  img-fun : ∀ {k l l′} → Img k l → Img k l′ → l ≡ l′
  img-fun (_ , refl , _ , refl) (_ , refl , _ , refl) = refl

  img-mono : ∀ {k k′ l l′} → Img k l → Img k′ l′ → k ≺ k′ → l ≺ l′
  img-mono {k} {k′} {l} {l′} i@(T , tk , (_ , x , un , nl) , refl) i′@(T′ , tk′ , (_ , x′ , un′ , nl′) , refl) lt with <-cmp T T′
  ... | tri≈ _ refl _ = Corr.mono (C T) x x′ un un′ nl nl′ lt
  ... | tri< TT _ _   = tick-lt {l} {l′} (subst₂ _<_ (sym (trans (img-tick i) tk)) (sym (trans (img-tick i′) tk′)) TT)
  ... | tri> _ _ TT   = ⊥-elim (<-irrefl refl (<-≤-trans (subst₂ _<_ (sym tk′) (sym tk) TT) (tick-≺ {k} {k′} lt)))

  inst : ∀ {k k′ l l′} → Img k l → Img k′ l′ → (instantOf l ≡ instantOf l′ ⇔ instantOf k ≡ instantOf k′)
  inst {k} {k′} {l} {l′} i@(T , tk , (_ , x , un , nl) , refl) i′@(T′ , tk′ , (_ , x′ , un′ , nl′) , refl) with T ≟ T′
  ... | yes refl = Corr.inst (C T) x x′ un un′ nl nl′
  ... | no ne = mk⇔ (λ e → ⊥-elim (ne (trans (sym (trans (img-tick i) tk)) (trans (same-tick {l} {l′} e) (trans (img-tick i′) tk′)))))
                    (λ e → ⊥-elim (ne (trans (sym tk) (trans (same-tick {k} {k′} e) tk′))))

  home : ∀ {k l} → Img k l → (instantOf l ≡ instantOf root ⇔ instantOf k ≡ instantOf root)
  home (T , _ , (_ , x , un , nl) , refl) = Corr.home (C T) x un nl

  ------------------------------------------------------------------------
  -- Every row told of

  private
    homed : ∀ {T k} → tick k ≡ T → Corr.Homed (C T) k → Into Img u root k
    homed tk (inj₁ ie) = inj₁ ie
    homed {T} {k} tk (inj₂ (k₀ , e₀ , x₀ , un , nl , (e′ , y , _) , _ , ie)) =
      let tk₀ = trans (same-tick {k₀} {k} ie) tk
          o   = mine x₀ un nl
      in inj₂ (k₀ , φ T k₀ , (T , tk₀ , o , refl) , (e′ , uO (≤-reflexive (trans (ticks o) tk₀)) y) , few , ie)

  img : ∀ {k e} → t k e → Unpinned e → Live t k → Few t k
      → (Σ Pos λ l → Img k l × Σ (Ev (IE A)) λ e′ → u l e′ × Few u l × M e e′) ⊎ (e ≡ skip × Into Img u root k)
  img {k} {e} x un _ _ with Corr.row→ (C (tick k)) (tI ≤-refl x) un
  ... | inj₂ (eq , _ , _ , h)     = inj₂ (eq , homed refl h)
  ... | inj₁ ((e′ , y , mt) , nl) =
    let o = mine (tI ≤-refl x) un nl in inj₁ (φ (tick k) k , (tick k , refl , o , refl) , e′ , uO (≤-reflexive (ticks o)) y , few , mt)

  pinned : ∀ {k p} → t k (pin p) → Live t k → Few t k → Into Img u root k
  pinned {k} x _ _ = homed refl (proj₂ (Corr.pin→ (C (tick k)) (tI ≤-refl x)))

  private
    -- A row of `u` that shows anything, with its row.
    source : ∀ {l e′} → u l e′ → Shown (One valuesOf) e′ → Σ Pos λ k → Img k l × Σ (Ev A) λ e → t k e × Unpinned e × M e e′
    source {l} {e′} y sh = go (tick l) refl
      where
        go : ∀ T → tick l ≡ T → Σ Pos λ k → Img k l × Σ (Ev A) λ e → t k e × Unpinned e × M e e′
        go T tl with Corr.shown← (C T) (uI (≤-reflexive tl) y) sh
        ... | k , e , refl , x , un , nl , mt =
          let o  = mine x un nl
              tk = trans (sym (ticks o)) tl
          in k , (T , tk , o , refl) , e , tO (≤-reflexive tk) x , un , mt

    end-from : ∀ {c} → u c end → Σ Pos λ k → Img k c × t k end
    end-from y with source y tt
    ... | k , i , e , x , un , mt with ends un mt
    ...   | refl = k , i , x

  shown : ∀ {l e′} → u l e′ → Shown (One valuesOf) e′ → Live u l → Few u l → Σ Pos λ k → Img k l × Σ (Ev A) λ e → t k e × M e e′
  shown y sh _ _ = let (k , i , e , x , _ , mt) = source y sh in k , i , e , x , mt

  place : ∀ {m e} → u m e → Live u m → Few u m → instantOf m ≡ instantOf root ⊎ Σ Pos λ k → Σ Pos λ l → Img k l × instantOf l ≡ instantOf m
  place {m} y lv _ with Corr.place (C (tick m)) (uI ≤-refl y) reach
    where
      reach : Live (cQ (tick m)) m
      reach {c} yc with tick c ≤? tick m
      ... | yes le = lv (uO le yc)
      ... | no nle = ≺→≼ {m} {c} (tick-lt {m} {c} (≰⇒> nle))
  ... | inj₂ hd        = ⊥-elim (Top.deaf (top (cut (tick m))) hd)
  ... | inj₁ (inj₁ rt) = inj₁ rt
  ... | inj₁ (inj₂ (k , e , x , un , nl , _ , _ , ie)) =
    let o = mine x un nl in inj₂ (k , φ (tick m) k , (tick m , trans (sym (ticks o)) (same-tick {φ (tick m) k} {m} ie) , o , refl) , ie)

  live : ∀ {k l} → Img k l → Live t k → Live u l
  live {k} {l} i lv {c} y with ≼-or-≻ l c
  ... | inj₁ le = le
  ... | inj₂ cl with end-from y
  ...   | k′ , i′ , x with ≼-split {k} {k′} (lv x)
  ...     | inj₁ kk = ⊥-elim (≺→≼ {l} {c} (img-mono i i′ kk) cl)
  ...     | inj₂ refl with img-fun i i′
  ...       | refl = ⊥-elim (≺-irrefl {l} cl)

  ------------------------------------------------------------------------
  -- Finitely many

  private
    -- Past a row, a run with finitely many rows left has a last tick.
    last-tick : ∀ {X : Set} {w : EmissionSet X} {k} → (s : Spent w (just k)) → ∀ {r e} → w r e → tick r ≤ latest (k ∷ proj₁ s)
    last-tick {k = k} (ks , f) {r} x with ≼-or-≻ r k
    ... | inj₂ kr = latest-≥ {r} {k ∷ ks} (there (proj₁ (f x kr)))
    ... | inj₁ rk with ≼-split {r} {k} rk
    ...   | inj₁ lt   = ≤-trans (tick-≺ {r} {k} lt) (latest-≥ {k} {k ∷ ks} (here refl))
    ...   | inj₂ refl = latest-≥ {k} {k ∷ ks} (here refl)

    in-root : ∀ {x T} → instantOf x ≡ instantOf root → tick x ≤ T
    in-root {x} rt = ≤-trans (≤-reflexive (same-tick {x} {root} rt)) z≤n

  -- A run that halts without ending is elaborated to one that does: each
  -- row is in the frame or at the tick of a row of the other's.
  spent : ∀ {k l} → Img k l → Spent t (just k) → (∀ {c} → t c end → ⊥) → Σ (List Pos) λ ls → ∀ {r e} → u r e → l ≺ r → r ∈ ls
  spent {k} _ sp endless = keys (At (cut T) Q core₀) , λ {r} y _ → in-keys (uI {T} {r} (by y) y)
    where
      T = latest (k ∷ proj₁ sp)

      by : ∀ {r e} → u r e → tick r ≤ T
      by {r} y with place {r} y (λ {c} yc → ⊥-elim (endless (proj₂ (proj₂ (end-from {c} yc))))) few
      ... | inj₁ rt                = in-root {r} rt
      ... | inj₂ (k₁ , l₁ , i , ie) = ≤-trans (≤-reflexive (trans (sym (same-tick {l₁} {r} ie)) (img-tick {k₁} {l₁} i))) (last-tick {k = k} sp {k₁} (proj₁ (proj₂ (img-row {k₁} {l₁} i))))

  spent← : ∀ {k l} → Img k l → Spent u (just l) → (∀ {c} → t c end → ⊥) → Σ (List Pos) λ ks → ∀ {r e} → t r e → k ≺ r → r ∈ ks
  spent← {l = l} _ sp _ = keys (Plain (cut T) P) , λ {r} x _ → in-keys (tI {T} {r} (by x) x)
    where
      T = latest (l ∷ proj₁ sp)

      from : ∀ {r} → Into Img u root r → tick r ≤ T
      from {r} (inj₁ rt) = in-root {r} rt
      from {r} (inj₂ (k₀ , l₀ , i , (_ , y) , _ , ie)) = ≤-trans (≤-reflexive (trans (sym (same-tick {k₀} {r} ie)) (sym (img-tick {k₀} {l₀} i)))) (last-tick {k = l} sp {l₀} y)

      own : ∀ {r e} → t r e → Unpinned e → tick r ≤ T
      own {r} {e} x un with Corr.row→ (C (tick r)) (tI ≤-refl x) un
      ... | inj₂ (_ , _ , _ , h)     = from {r} (homed {k = r} refl h)
      ... | inj₁ ((e′ , y , _) , nl) = let o = e , tI ≤-refl x , un , nl in ≤-trans (≤-reflexive (sym (ticks o))) (last-tick {k = l} sp {φ (tick r) r} (uO (≤-reflexive (ticks o)) y))

      by : ∀ {r e} → t r e → tick r ≤ T
      by {r} {pin _} x = from {r} (homed {k = r} refl (proj₂ (Corr.pin→ (C (tick r)) (tI ≤-refl x))))
      by {e = skip}  x = own x tt
      by {e = end}   x = own x tt
      by {e = Ev.out _} x = own x tt

  erasing : Attribution Every (One valuesOf) (Reads valuesOf) t u root root
  erasing = record
    { Img = Img ; img = img ; shown = shown ; img-row = img-row ; img-fun = img-fun ; img-mono = img-mono
    ; inst = inst ; home = home ; place = place ; live = live ; spent = spent ; spent← = spent← ; pinned = pinned }
