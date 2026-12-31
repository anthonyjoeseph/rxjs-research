{-# OPTIONS --safe --guardedness #-}

-- THE ELABORATED READER OF THE CONNECT'S HOT, OFF THE ELABORATED SOURCE,
-- whose rows it rejoins: a source row past the subscription is read one
-- label down (`at-image`, `at-put`); a shown reader row is a source
-- value's or the end (`q-shown`); and the reader ends where the source
-- does (`rd-end-src*`, `rd-ends*`).
module simultaneous.ElabRead where

open import Data.Empty using (⊥-elim)
open import Data.Fin using () renaming (zero to fzero)
open import Data.List using (_∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Function using (Equivalence)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.EmissionSet using (EmissionSet; out; skip; end; pin; _≺_; _≼_; Rejoin; shown; heard; ended; late)
open import denotation.Events using (Timeline; ending)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Modulus using (≼-refl; ≺-irrefl; ≺-≼-≺; ≼-or-≻)
open import denotation.Position using (Pos; sub; last; _⊕_)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import quickcheck.Tabled.Exact.Base using (sound; complete)
open import library.Attribution using (Shown; One)
open import simultaneous.HotReader using (headOr; module ReaderTab)
open import library.HotRows using (cd-tr; hot-ex)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.TableFlat using (corr-end)
open import library.Listing using (UncutEnv)
open import library.Readings using (instantOf)
open import simultaneous.SObs using (ext; module Elaborate)
open import simultaneous.TableCorr using (Muted; muted-end; muted-out)
open import library.OkAt using (OkAt)
open import simultaneous.RelRecord using (module Rel)
open import library.TableDen using (Admits; admits-ix; tab-at)
open import simultaneous.TableEnv using (EnvR; Heard; lw; lw*)
open import simultaneous.TableFlat using (module TabRows)
open import simultaneous.TableHot using (module ConnEnv)
open import library.TableKit using (Rows; TR)
open import library.Readings using (inst-⊕)
open import simultaneous.ElabTab using (Ren; hotᴱ)
open import library.TableRows using (RjRow)

open Elaborate {C = Timeline} ending using (IE; elab)
open TabRows using (endsOf; ends-in; ends-tr)

module ElabRead {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp₀) n′ (q q* : Pos) where
  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open ReaderTab n s ρ uρ ρι ρ* uρ* env p p* a a* Rs n′ q q*

  module Elab (ad* : Admits D*′ q*) (N : ℕ) where

    private
      H* : EmissionSet (IE A)
      H* = Rows (hotOf (σ* N))

      hot← : ∀ {k e} → TR (S* N) k e → (∀ {c} → TR (S* N) c end → k ≼ c) → H* k e
      hot← x pr = complete (hot-ex n (elab ρι s) uρ* p* N) (x , pr)

      hot→ : ∀ {k e} → H* k e → TR (S* N) k e
      hot→ m = proj₁ (sound (hot-ex n (elab ρι s) uρ* p* N) m)

      rd← : ∀ {k e} → Rejoin q* H* k e → TR (Q N) k e
      rd← = Equivalence.from (cd-tr (3 + N) n′ (here refl) (uρ*′ N) q*)

      rd→ : ∀ {k e} → TR (Q N) k e → Rejoin q* H* k e
      rd→ = Equivalence.to (cd-tr (3 + N) n′ (here refl) (uρ*′ N) q*)

    -- One end.
    one-end : ∀ {w w′} → TR (S* N) w end → TR (S* N) w′ end → w ≡ w′
    one-end = end-uniq (tab-at n (elab ρι s) uρ* (lw* env) (admits-ix (lw* env) 1 a*) N)

    private
      only : ∀ {w} → TR (S* N) w end → ∀ {c} → TR (S* N) c end → w ≼ c
      only {w} y y′ with one-end y y′
      ... | refl = ≼-refl {w}

    -- A SOURCE ROW PAST THE SUBSCRIPTION IS READ ONE LABEL DOWN: a value,
    -- or a mute row as a skip.
    at-image : ∀ {l e′} → TR (S* N) l e′ → ¬ e′ ≡ end → (∀ {c} → TR (S* N) c end → l ≼ c) → q* ≺ l
             → (Σ _ λ x → e′ ≡ out x × TR (Q N) (l ⊕ [ sub q* ]) (out x)) ⊎ (Muted e′ × TR (Q N) (l ⊕ [ sub q* ]) skip)
    at-image {e′ = out x} y _ pr lt  = inj₁ (x , refl , rd← (shown (hot← y pr) tt lt))
    at-image {e′ = skip} y _ pr lt   = inj₂ (inj₁ refl , rd← (shown (hot← y pr) tt lt))
    at-image {e′ = pin r} y _ pr lt  = inj₂ (inj₂ (r , refl) , rd← (heard (hot← y pr) lt))
    at-image {e′ = end} _ ne _ _     = ⊥-elim (ne refl)

    -- A mute one, so, as a skip.
    at-put : ∀ {l e′} → TR (S* N) l e′ → Muted e′ → (∀ {c} → TR (S* N) c end → l ≼ c) → q* ≺ l → TR (Q N) (l ⊕ [ sub q* ]) skip
    at-put y mu pr lt with at-image y (muted-end mu) pr lt
    ... | inj₁ (_ , eq , _) = ⊥-elim (muted-out mu eq)
    ... | inj₂ (_ , z)      = z

    -- The source's end: the reader's, past the subscription, else its own.
    at-end : ∀ {w} → TR (S* N) w end → q* ≺ w → TR (Q N) (w ⊕ [ sub q* ]) end
    at-end y lt = rd← (ended (hot← y (only y)) lt)

    own-end : ∀ {w} → TR (S* N) w end → w ≼ q* → TR (Q N) (q* ⊕ [ last ]) end
    own-end y le = rd← (late (hot← y (only y)) le)

    -- THE READER ENDS in its own subscribe, or one label under the
    -- source's end past the subscription.
    rd-end-src* : ∀ {c} → TR (Q N) c end
                → c ≡ q* ⊕ [ last ] × (∀ {w} → TR (S* N) w end → ¬ q* ≺ w)
                ⊎ Σ Pos λ w → TR (S* N) w end × q* ≺ w × c ≡ w ⊕ [ sub q* ]
    rd-end-src* y with rd→ y
    ... | shown _ () _
    ... | ended {w} m lt = inj₂ (w , hot→ m , lt , refl)
    ... | late {w} m le  = inj₁ (refl , λ yw′ lt → ≺-irrefl {q*} (≺-≼-≺ {q*} {w} {q*} (subst (q* ≺_) (one-end yw′ (hot→ m)) lt) le))

    -- So the elaborated source has ended, and there is one reader end.
    src-end : ∀ {c} → TR (Q N) c end → Σ Pos λ w → TR (S* N) w end
    src-end y with rd→ y
    ... | shown _ () _
    ... | ended {w} m _ = w , hot→ m
    ... | late {w} m _  = w , hot→ m

    one-q : ∀ {c c′} → TR (Q N) c end → TR (Q N) c′ end → c ≡ c′
    one-q = end-uniq (tab-at n′ (hotᴱ (ext ρι) (here refl)) uρ*′ D*′ ad* N)

    -- EVERY READER ROW IS IN THE SUBSCRIPTION'S INSTANT, or a hot row's.
    q-inst : ∀ {m e} → TR (Q N) m e → instantOf m ≡ instantOf q* ⊎ Heard (ext ρι) ρ*′ N m
    q-inst y with rd→ y
    ... | shown {h} m _ _ = inj₂ (fzero , h , _ , m , sym (inst-⊕ h [ sub q* ]))
    ... | heard {h} m _   = inj₂ (fzero , h , _ , m , sym (inst-⊕ h [ sub q* ]))
    ... | ended {h} m _   = inj₂ (fzero , h , _ , m , sym (inst-⊕ h [ sub q* ]))
    ... | late _ _        = inj₁ (inst-⊕ q* [ last ])

    -- A SHOWN READER ROW is a source value's, one label down, or the end.
    q-shown : ∀ {m e′} → TR (Q N) m e′ → Shown (One valuesOf) e′
            → (Σ Pos λ l → Σ _ λ x → TR (S* N) l (out x) × q* ≺ l × m ≡ l ⊕ [ sub q* ] × e′ ≡ out x) ⊎ e′ ≡ end
    q-shown y sh with rd→ y
    q-shown y sh | shown {h} {out x} m _ lt = inj₁ (h , x , hot→ m , lt , refl , refl)
    q-shown y () | shown {e = skip} m _ lt
    q-shown y () | heard _ _
    q-shown y sh | ended _ _ = inj₂ refl
    q-shown y sh | late _ _  = inj₂ refl

    ----------------------------------------------------------------------
    -- Its end, where the plain reader has ended

    module _ ⦃ ok₀ : OkAt Sp₀ N ⦄ where

      -- The plain hot ended, the elaborated reader has.
      hot-ends* : ∀ {h} → Rows (hotOf (σ N)) h end → Σ Pos λ c → TR (Q N) c end
      hot-ends* {h} m with ≼-or-≻ (Rel.φ R₀ N h) q*
      ... | inj₁ le = _ , own-end (corr-end (Rel.corr R₀ N) (src-row N m)) le
      ... | inj₂ lt = _ , at-end (corr-end (Rel.corr R₀ N) (src-row N m)) lt

      -- The plain reader ended, so has the elaborated one.
      rd-ends* : ∀ {k} → TR (P N) k end → TR (Q N) (headOr (q* ⊕ [ last ]) (endsOf (Q N))) end
      rd-ends* x = let (_ , y) = hot-ends* (proj₂ (hot-end (rd-row x))) in head (endsOf (Q N)) (ends-tr (Q N)) (ends-in (Q N) y)
        where
          hot-end : ∀ {k} → RjRow q (hotOf (σ N)) k end → Σ Pos λ h → Rows (hotOf (σ N)) h end
          hot-end (inj₁ (h , e₀ , m , _ , _ , ee)) = h , subst (Rows (hotOf (σ N)) h) (unpin-end e₀ (sym ee)) m
          hot-end (inj₂ (h , m , _))               = h , m

          head : ∀ cs → (∀ {c} → c ∈ cs → TR (Q N) c end) → ∀ {c} → c ∈ cs → TR (Q N) (headOr (q* ⊕ [ last ]) cs) end
          head (c ∷ _) f _ = f (here refl)
