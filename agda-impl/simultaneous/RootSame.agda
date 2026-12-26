{-# OPTIONS --safe --guardedness #-}

-- A CLOSED PROGRAM'S IMAGES ACROSS CUTS.  A row clear at a cut and at a
-- deeper one may be imaged at another position there: only a row the
-- elaborated run shows pins its image, and a skip's is whichever unshown
-- row its layer finds.  What holds across cuts:
--
-- A shown row, a value or an end, is imaged alike (`shown-same`).
--
-- And every image keeps its instant: a row of the deeper cut in the
-- instant of a row clear at both is imaged in the instant of that row's
-- first image (`stay`).  By induction on the rows before it: the first
-- image is a row of the deeper cut, placed there in the instant of some
-- row's image, and that row is in the instant of the first.
module simultaneous.RootSame where

open import Data.Empty using (⊥-elim)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_; yes; no)

open import denotation.Position using (Pos; root; _≟ᵖ_; _≟ⁱ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; end; Unpinned; EmissionSet; Few; _≺_; _≼_)
open import denotation.Read using (Visible)
open import denotation.Laws.Modulus using (upto; few-ind; ≼-refl; ≺→≼; ≼-trans; ≼-split; ≼-or-≻; ≺-irrefl; ≺-absurd; ≺-≼-≺; ≼-≺-≺)
import quickcheck.Tabled as Tb
open import simultaneous.Attribution using (Live; One; Shown)
open import simultaneous.HorizonCorr using (Own; OwnPut; module Inter)
open import simultaneous.Horizon using (Tag; module Cuts)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.Instants using (_≺ⁱ_; ≺-instant; instant-≺)
open import simultaneous.Readings using (instantOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Corr; Rel; module Rel; Every; rel-pull; keys; in-keys)
open import simultaneous.TableKit using (TR; M; ends)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

visible-un : ∀ {X : Set} {e : Ev X} → Visible e → Unpinned e
visible-un {e = out _} _ = tt
visible-un {e = end}   _ = tt

module Same {A : Set} {Pt : ℕ → Maybe (Tb.Listed A)} {Qt : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {s s* : Pos}
  (R : Rel Every Pt Qt H H* s s*) (deaf : ∀ {N m} → ¬ Rel.Hd R N m) where
  open Rel R using (φ; Put; Late; Bd; Bd*; bounded; bounded*; bcorr) renaming (corr to C)

  cP : ℕ → EmissionSet A
  cP N = TR (Pt N)

  cQ : ℕ → EmissionSet (IE A)
  cQ N = TR (Qt N)

  ClP ClQ : ℕ → Pos → Set
  ClP = Cuts.Clear cP Bd
  ClQ = Cuts.Clear cQ Bd*

  Mine : ℕ → Pos → Set
  Mine N = Own (cP N) (Late N)

  module I (N : ℕ) = Inter (Mine N) (φ N) (OwnPut (cP N) (Put N)) (Bd N) (Bd* N)

  clear→ : ∀ {N k} → Mine N k → ClP N k → ClQ N (φ N k)
  clear→ {N} o cl = I.clear→ N (bcorr N) o cl

  clear← : ∀ {N k} → Mine N k → ClQ N (φ N k) → ClP N k
  clear← {N} o cl = I.clear← N (bcorr N) o cl

  clear-put : ∀ {N k e l} → cP N k e → Put N k l → ClP N k → ClQ N l
  clear-put {N} x pl cl = I.clear-put N (bcorr N) ((_ , x) , pl) cl

  downP : ∀ {N} {k q} → k ≼ q → ClP N q → ClP N k
  downP {k = k} {q} kq cl {b} bd = ≼-≺-≺ {k} {q} {b} kq (cl bd)

  downQ : ∀ {N k q} → k ≼ q → ClQ N q → ClQ N k
  downQ {k = k} {q} kq cl {b} bd = ≼-≺-≺ {k} {q} {b} kq (cl bd)

  -- Before a cut's boundaries, a deeper cut holds its rows, and it the
  -- deeper's.
  P→ : ∀ {N N′ k e} → N ≤ N′ → ClP N k → cP N k e → cP N′ k e
  P→ {N} {k = k} le cl = proj₁ (upto (Cuts.Bounded.fwd bounded {N} {k} cl le) (≼-refl {k}))

  P← : ∀ {N N′ k e} → N ≤ N′ → ClP N k → cP N′ k e → cP N k e
  P← {N} {k = k} le cl = proj₂ (upto (Cuts.Bounded.fwd bounded {N} {k} cl le) (≼-refl {k}))

  Q→ : ∀ {N N′ k e} → N ≤ N′ → ClQ N k → cQ N k e → cQ N′ k e
  Q→ {N} {k = k} le cl = proj₁ (upto (Cuts.Bounded.fwd bounded* {N} {k} cl le) (≼-refl {k}))

  Q← : ∀ {N N′ k e} → N ≤ N′ → ClQ N k → cQ N′ k e → cQ N k e
  Q← {N} {k = k} le cl = proj₂ (upto (Cuts.Bounded.fwd bounded* {N} {k} cl le) (≼-refl {k}))

  mono : ∀ {N k k′} → Mine N k → Mine N k′ → k ≺ k′ → φ N k ≺ φ N k′
  mono {N} (_ , x , un , nl) (_ , x′ , un′ , nl′) = Corr.mono (C N) x x′ un un′ nl nl′

  mono← : ∀ {N k k′} → Mine N k → Mine N k′ → φ N k ≺ φ N k′ → k ≺ k′
  mono← {N} {k} {k′} o o′ lt with ≼-or-≻ k′ k
  ... | inj₂ kk = kk
  ... | inj₁ kk with ≼-split {k′} {k} kk
  ...   | inj₁ k′k  = ⊥-elim (≺-absurd {φ N k} {φ N k′} lt (mono o′ o k′k))
  ...   | inj₂ refl = ⊥-elim (≺-irrefl {φ N k} lt)

  one : ∀ {N k k′} → Mine N k → Mine N k′ → φ N k ≡ φ N k′ → k ≡ k′
  one {N} {k} {k′} o o′ eq with ≼-or-≻ k′ k
  ... | inj₂ kk = ⊥-elim (≺-irrefl {φ N k} (subst (φ N k ≺_) (sym eq) (mono o o′ kk)))
  ... | inj₁ kk with ≼-split {k′} {k} kk
  ...   | inj₁ k′k  = ⊥-elim (≺-irrefl {φ N k} (subst (_≺ φ N k) (sym eq) (mono o′ o k′k)))
  ...   | inj₂ refl = refl

  inst→ : ∀ {N k k′} → Mine N k → Mine N k′ → instantOf k ≡ instantOf k′ → instantOf (φ N k) ≡ instantOf (φ N k′)
  inst→ {N} (_ , x , un , nl) (_ , x′ , un′ , nl′) = Equivalence.from (Corr.inst (C N) x x′ un un′ nl nl′)

  inst← : ∀ {N k k′} → Mine N k → Mine N k′ → instantOf (φ N k) ≡ instantOf (φ N k′) → instantOf k ≡ instantOf k′
  inst← {N} (_ , x , un , nl) (_ , x′ , un′ , nl′) = Equivalence.to (Corr.inst (C N) x x′ un un′ nl nl′)

  home→ : ∀ {N k} → Mine N k → instantOf k ≡ instantOf s → instantOf (φ N k) ≡ instantOf s*
  home→ {N} (_ , x , un , nl) = Equivalence.from (Corr.home (C N) x un nl)

  home← : ∀ {N k} → Mine N k → instantOf (φ N k) ≡ instantOf s* → instantOf k ≡ instantOf s
  home← {N} (_ , x , un , nl) = Equivalence.to (Corr.home (C N) x un nl)

  -- An own row's image.
  imaged : ∀ {N k} (o : Mine N k) → Σ (Ev (IE A)) λ e′ → cQ N (φ N k) e′ × M (proj₁ o) e′
  imaged {N} (_ , x , un , nl) with Corr.row→ (C N) x un
  ... | inj₁ (im , _)      = im
  ... | inj₂ (_ , lt , _)       = ⊥-elim (nl lt)

  -- A deeper cut's own row whose image is clear here is one of ours,
  -- imaged alike.
  pull : ∀ {N N′ k} → N ≤ N′ → Mine N′ k → ClQ N (φ N′ k) → Mine N k × φ N k ≡ φ N′ k × ClP N k
  pull le (e , x , un , nl) cl* = let (x₀ , nl₀ , eq , cl) = rel-pull R le x un nl cl* in (e , x₀ , un , nl₀) , eq , cl

  -- A row's is its own, or it is late, in the subscription's instant or an
  -- earlier own row's.
  settle : ∀ {N k e} → cP N k e → Unpinned e → Mine N k ⊎ instantOf k ≡ instantOf s ⊎ Σ Pos λ k₀ → Mine N k₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k
  settle {N} x un with Corr.row→ (C N) x un
  ... | inj₁ (_ , nl)                                        = inj₁ (_ , x , un , nl)
  ... | inj₂ (_ , _ , _ , inj₁ ie)                           = inj₂ (inj₁ ie)
  ... | inj₂ (_ , _ , _ , inj₂ (k₀ , e₀ , x₀ , un₀ , nl₀ , _ , lt , ie)) = inj₂ (inj₂ (k₀ , (e₀ , x₀ , un₀ , nl₀) , lt , ie))

  -- At or before every end, its image is.
  live-row : ∀ {N k} → Mine N k → Live (cP N) k → Live (cQ N) (φ N k)
  live-row {N} {k} o lv {c*} y with ≼-or-≻ (φ N k) c*
  ... | inj₁ le = le
  ... | inj₂ lt with Corr.shown← (C N) y tt
  ...   | k′ , e , refl , x , un , nl , mt with ends un mt
  ...     | refl = ⊥-elim (≺-irrefl {k} (≼-≺-≺ {k} {k′} {k} (lv x) (mono← (_ , x , un , nl) o lt)))

  ------------------------------------------------------------------------
  -- Shown rows

  -- A shown row's image carries it.
  shown-row : ∀ {N k e} → cP N k e → Visible e → Mine N k × Σ (Ev (IE A)) λ e′ → cQ N (φ N k) e′ × M e e′
  shown-row {N} x v with Corr.row→ (C N) x (visible-un v)
  shown-row x v    | inj₁ ((e′ , y , mt) , nl) = (_ , x , visible-un v , nl) , e′ , y , mt
  shown-row {e = out _} x v | inj₂ (() , _)
  shown-row {e = end}   x v | inj₂ (() , _)

  shown-same : ∀ {N N′ k e} → N ≤ N′ → ClP N k → cP N k e → Visible e → φ N k ≡ φ N′ k
  shown-same {N} {N′} {k} le cl x v with shown-row x v
  ... | o , e′ , y , mt with Corr.shown← (C N′) (Q→ le (clear→ o cl) y) (seen v mt)
    where
      seen : ∀ {e e′} → Visible e → M e e′ → Shown (One valuesOf) e′
      seen {out _} _ mt with proj₁ mt tt
      ... | _ , refl , fx = _ , fx
      seen {end} _ mt with proj₁ mt tt
      ... | refl = tt
  ...   | k″ , e″ , eq , x″ , un″ , nl″ , _ with pull le (e″ , x″ , un″ , nl″) (subst (ClQ N) eq (clear→ o cl))
  ...     | o₂ , eq₂ , _ with one o o₂ (trans eq (sym eq₂))
  ...       | refl = eq

  ------------------------------------------------------------------------
  -- Instants

  live-up : ∀ {N N′ m} → N ≤ N′ → ClQ N m → Live (cQ N) m → Live (cQ N′) m
  live-up {m = m} le cl lv {c} y with ≼-or-≻ m c
  ... | inj₁ mc = mc
  ... | inj₂ cm = lv (Q← le (downQ {q = m} (≺→≼ {c} {m} cm) cl) y)

  downL : ∀ {N k q} → k ≼ q → Live (cP N) q → Live (cP N) k
  downL {k = k} {q} kq lv {c} y = ≼-trans {k} {q} {c} kq (lv y)

  -- An earlier row of another instant is of an earlier one.
  before : ∀ {k k′ m} → k ≺ k′ → ¬ instantOf k ≡ instantOf k′ → instantOf k′ ≡ instantOf m → k ≺ m
  before {k} {k′} {m} lt ne eq = instant-≺ k m (subst (instantOf k ≺ⁱ_) eq (≺-instant k k′ lt ne))

  -- A cut's rows are few.
  fewP : ∀ N k → Few (cP N) k
  fewP N k = keys (Pt N) , λ x _ → in-keys x

  Stays : ℕ → ℕ → Pos → Set
  Stays N N′ k = Mine N k → ClP N k → Live (cP N) k → ∀ {x} → Mine N′ x → instantOf x ≡ instantOf k → instantOf (φ N′ x) ≡ instantOf (φ N k)

  -- EVERY IMAGE KEEPS ITS INSTANT.
  stay : ∀ {N N′} → N ≤ N′ → ∀ k → Stays N N′ k
  stay {N} {N′} le k = few-ind {t = cP N} (Stays N N′) (λ _ → at) (fewP N k)
    where
      at : ∀ {k} → (∀ {v e} → cP N v e → v ≺ k → Stays N N′ v) → Stays N N′ k
      at {k} ih o cl lv {x} ox ix with imaged o
      ... | _ , y , _ with Corr.place (C N′) (Q→ le (clear→ o cl) y) (live-up le (clear→ o cl) (live-row o lv))
      ...   | inj₂ hd             = ⊥-elim (deaf hd)
      ...   | inj₁ (inj₁ rt)      = trans (home→ ox (trans ix (home← o rt))) (sym rt)
      ...   | inj₁ (inj₂ (k₁ , e₁ , x₁ , un₁ , nl₁ , _ , nr , ie)) = trans (inst→ ox o₁ (trans ix (sym (same nr)))) ie
        where
          o₁ : Mine N′ k₁
          o₁ = e₁ , x₁ , un₁ , nl₁

          same : φ N′ k₁ ≼ φ N k ⊎ Corr.Leads (C N′) k₁ → instantOf k₁ ≡ instantOf k
          same (inj₁ at-m) with pull le o₁ (downQ {q = φ N k} at-m (clear→ o cl))
          ... | o₂ , eq , _ = inst← o₂ o (trans (cong instantOf eq) ie)
          same (inj₂ ld) with ≼-or-≻ k₁ k
          ... | inj₂ kk₁ with instantOf k₁ ≟ⁱ instantOf k
          ...   | yes e = e
          ...   | no ne = ⊥-elim (ne′ (trans (trans (cong instantOf (sym eq)) (inst→ o₂ o ix)) (sym ie)))
            where
              ne′ : ¬ instantOf (φ N′ x) ≡ instantOf (φ N′ k₁)
              ne′ e = ne (trans (sym (inst← ox o₁ e)) ix)

              xk₁ : x ≺ k₁
              xk₁ = instant-≺ x k₁ (subst (_≺ⁱ instantOf k₁) (sym ix) (≺-instant k k₁ kk₁ (λ e → ne (sym e))))

              xm : φ N′ x ≺ φ N k
              xm = before {φ N′ x} {φ N′ k₁} {φ N k} (mono ox o₁ xk₁) ne′ ie

              P = pull le ox (downQ {q = φ N k} (≺→≼ {φ N′ x} {φ N k} xm) (clear→ o cl))
              o₂ = proj₁ P
              eq = proj₁ (proj₂ P)
          same (inj₂ ld) | inj₁ k₁k with ≼-split {k₁} {k} k₁k
          ... | inj₂ refl = refl
          ... | inj₁ lt with settle (P← le (downP {q = k} k₁k cl) x₁) un₁
          ...   | inj₁ o₂ = inst← o₂ o (trans (sym (ih (proj₁ (proj₂ o₂)) lt o₂ (downP {q = k} k₁k cl) (downL {q = k} k₁k lv) o₁ refl)) ie)
          ...   | inj₂ (inj₁ rt) = trans rt (sym (home← o (trans (sym ie) (home→ o₁ rt))))
          ...   | inj₂ (inj₂ (k₀ , (_ , x₀ , un₀ , _) , k₀k₁ , i₀)) =
            ⊥-elim (≺-irrefl {k₀} (≺-≼-≺ {k₀} {k₁} {k₀} k₀k₁ (ld (P→ le (downP {q = k} (≼-trans {k₀} {k₁} {k} (≺→≼ {k₀} {k₁} k₀k₁) k₁k) cl) x₀) un₀ i₀)))

  -- So a row clear at both is carried to an own row of its instant there,
  -- at or before it, imaged in its image's instant; or lies in the
  -- subscription's.
  Moved : ℕ → ℕ → Pos → Set
  Moved N N′ k = Σ Pos λ x → Mine N′ x × x ≼ k × instantOf x ≡ instantOf k × instantOf (φ N′ x) ≡ instantOf (φ N k)

  move : ∀ {N N′ k} → N ≤ N′ → Mine N k → ClP N k → Live (cP N) k → instantOf k ≡ instantOf s ⊎ Moved N N′ k
  move {N} {N′} {k} le o@(_ , x , un , _) cl lv with settle (P→ le cl x) un
  ... | inj₁ o′                      = inj₂ (k , o′ , ≼-refl {k} , refl , stay le k o cl lv o′ refl)
  ... | inj₂ (inj₁ rt)               = inj₁ rt
  ... | inj₂ (inj₂ (k₀ , o₀ , lt , ie)) = inj₂ (k₀ , o₀ , ≺→≼ {k₀} {k} lt , ie , stay le k o cl lv o₀ ie)
