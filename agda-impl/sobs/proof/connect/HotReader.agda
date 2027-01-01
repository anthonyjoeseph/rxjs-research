{-# OPTIONS --safe --guardedness #-}

-- A READER OF THE CONNECT'S HOT, subscribed at `q` and `q*`: its rows and
-- its elaborated rows, the map between them, and what the map says of one
-- row or two.
--
-- Either reader rejoins each hot row past its subscription one label
-- down (`Tb.rejoin`), a pin as a skip.  So a row's image is its hot row's
-- source image, one label down.
--
-- A hot pin's skip, and a skip of a source row late for the source, is
-- late for the reader: it has no image, only the source's late
-- placement carried the same way.
module sobs.proof.connect.HotReader where

open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Bool using (Bool; true; false; T; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Unit using (tt)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.EmissionSet using (Ev; out; skip; end; Unpinned; pin; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺→≼; ≺-ext; ≺-≼-≺)
open import denotation.Laws.Worlds using (⊑-≼; ⊑-snoc⁺)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import sobs.implementation.Operators using (ext)
open import sobs.implementation.InstEmit using (IE)
open import library.Listing using (UncutEnv; connected-is)
open import library.ReadRows using (Muted)
open import sobs.proof.common.TableCorr using (nl-ev)
open import library.OkAt using (OkAt)
open import sobs.proof.common.RelRecord using (Rel)
open import library.HorizonTree using (bd)
open import library.TableKit using (Rows; TR)
open import library.ListTR using (tr-at)
open import denotation.Up using (up; up-⊕)
open import library.TablePos using (Tab; after-ok; cut; shownᵇ)
open import sobs.proof.common.ElabTab using (Ren; TabE; hotᴱ)
open import sobs.proof.connect.TableHot using (module ConnEnv)
open import library.TableDen using (dbd; Aligned; Admits; tab-func; tab-at; admits-ix)
open import library.TableFair using (lv-of; LinkedOn)
open import sobs.proof.common.TableEnv using (Out; out; EnvR; lw; lw*)
open import library.TabRows using (module TabRows)
open import sobs.proof.flatMap.TableFlat using (corr-end)
open import library.TableRows using (RjRow; rejoin-inv; unpin)

open TabRows using (endAt; endsOf; endAt-I; ends-tr)

-- The first of some positions, or a default.
headOr : Pos → List Pos → Pos
headOr d []      = d
headOr d (c ∷ _) = c

false≢true : ¬ (false ≡ true)
false≢true ()

-- A rejoined row read through a reader's image: its end on the
-- elaborated reader's end or a default, any other row on its hot row's.
reader-cases : ∀ {X : Set} q (L : Tb.Listed X) (G : Pos → Set) (b : Bool) d (cs : List Pos) (img : Pos → Pos) {k e}
             → RjRow q L k e → (e ≡ end → b ≡ true) → G d → (∀ {c} → c ∈ cs → G c)
             → (∀ {h e₀} → Rows L h e₀ → q ≺ h → k ≡ h ⊕ [ sub q ] → b ≡ false → ¬ e₀ ≡ end → G (img h))
             → G (if b then headOr d cs else img (up k))
reader-cases q L G true  d []       img _ _ gd gc _ = gd
reader-cases q L G true  d (c ∷ cs) img _ _ gd gc _ = gc (here refl)
reader-cases q L G false d cs img (inj₁ (h , e₀ , m , qh , kk , ee)) eb _ _ gi =
  subst (λ z → G (img z)) (sym (trans (cong up kk) (up-⊕ h (sub q)))) (gi m qh kk refl (λ e0 → false≢true (eb (trans ee (cong unpin e0)))))
reader-cases q L G false d cs img (inj₂ (_ , _ , _ , _ , ee)) eb _ _ _ = ⊥-elim (false≢true (eb ee))

-- A READER OF THE CONNECT'S HOT, subscribed at `q` and `q*`: its rows
-- and its elaborated rows, and the map between them.
module ReaderTab {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (sᵉ : Obs Timeline Δ (IE A)) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι sᵉ ρ* uρ* env p p* a a* Sp₀) n′ (q q* : Pos) where
  open ConnEnv n s ρ uρ ρι sᵉ ρ* uρ* env p p* a a*

  -- The two readers' tables.
  P : ℕ → Maybe (Tb.Listed A)
  P = Tab n′ (connected (here refl)) ρ′ q

  Q : ℕ → Maybe (Tb.Listed (IE A))
  Q = TabE n′ (hotᴱ (ext ρι) (here refl)) ρ*′ q*

  -- The source's record and its two tables.
  R₀ : Rel Sp₀ (Tab n s ρ (p ⊕ [ ix 1 ])) (TabE n sᵉ ρ* (p* ⊕ [ ix 1 ]))
           (bd n s ρ uρ (dbd (lw env)) (p ⊕ [ ix 1 ])) (bd n sᵉ ρ* uρ* (dbd (lw* env)) (p* ⊕ [ ix 1 ]))
           (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
  R₀ = Out.rel Rs

  S : ℕ → Maybe (Tb.Listed A)
  S = Tab n s ρ (p ⊕ [ ix 1 ])

  S* : ℕ → Maybe (Tb.Listed (IE A))
  S* = TabE n sᵉ ρ* (p* ⊕ [ ix 1 ])

  -- The reader's end on the elaborated reader's end; any other row on
  -- its hot row's source image, one label down.
  φᵣ : ℕ → Pos → Pos
  φᵣ N y = if endAt (P N) y then headOr (q* ⊕ [ last ]) (endsOf (Q N)) else Rel.φ R₀ N (up y) ⊕ [ sub q* ]

  -- A row's late placements: its source row's on a mute row, one label
  -- down; the reader's end is placed nowhere.
  Putᵣ : ℕ → Pos → Pos → Set
  Putᵣ N y l = (Σ _ λ e → TR (P N) y e)
             × Σ Pos λ l₀ → Rel.Put R₀ N (up y) l₀ × (Σ _ λ e′ → TR (S* N) l₀ e′ × Muted e′) × l ≡ l₀ ⊕ [ sub q* ] × endAt (P N) y ≡ false
             × (∀ {e} → TR (S N) (up y) e → Unpinned e → Rel.Late R₀ N (up y))

  -- A row is late where its source row is a pin or late.
  Lateᵣ : ℕ → Pos → Set
  Lateᵣ N y = endAt (P N) y ≡ false × ((Σ Pos λ r → TR (S N) (up y) (pin r)) ⊎ Rel.Late R₀ N (up y))

  -- One event at a position, none under another: each table is listed
  -- off its lawful emission set.
  module Gen (ad : Admits D′ q) (ad* : Admits D*′ q*) where
    rd-func : ∀ {N y e e′} → TR (P N) y e → TR (P N) y e′ → e ≡ e′
    rd-func = tab-func n′ (connected (here refl)) uρ′ D′ ad

  rd-after : ∀ {N k e} → TR (P N) k e → q ≼ k
  rd-after {N} = after-ok (3 + N) n′ (connected (here refl)) (uρ′ N) q

  rd-after* : ∀ {N l e} → TR (Q N) l e → q* ≼ l
  rd-after* {N} = after-ok (3 + N) n′ (hotᴱ (ext ρι) (here refl)) (uρ*′ N) q*

  -- A reader row, read off its hot.
  rd-row : ∀ {N k e} → TR (P N) k e → RjRow q (hotOf (σ N)) k e
  rd-row {N} x = rejoin-inv q (hotOf (σ N)) (tr-at (connected-is (3 + N) n′ (here refl) q) x)

  -- A reader row off a hot row, not late: that row unpinned and not late
  -- for the source.
  rd-src : ∀ {N k h e₀} → k ≡ h ⊕ [ sub q ] → endAt (P N) k ≡ false → Rows (hotOf (σ N)) h e₀ → ¬ Lateᵣ N k
         → Unpinned e₀ × ¬ Rel.Late R₀ N h
  rd-src {N} {k} {h} {e₀} kk ek m nl = unp e₀ m , λ lt → nl (ek , inj₂ (subst (Rel.Late R₀ N) (sym uk) lt))
    where
      uk : up k ≡ h
      uk = trans (cong up kk) (up-⊕ h (sub q))

      unp : ∀ e → Rows (hotOf (σ N)) h e → Unpinned e
      unp (pin r) m′ = ⊥-elim (nl (ek , inj₁ (r , subst (λ z → TR (S N) z (pin r)) (sym uk) (src-row N m′))))
      unp (out _) _  = tt
      unp skip    _  = tt
      unp end     _  = tt

  -- A source image past the elaborated reader's subscription, one label
  -- down still past it.
  img-past : ∀ l → q* ≺ l → q* ≼ (l ⊕ [ sub q* ])
  img-past l lt = ≺→≼ {q*} {l ⊕ [ sub q* ]} (≺-≼-≺ {q*} {l} {l ⊕ [ sub q* ]} lt (⊑-≼ {l} {l ⊕ [ sub q* ]} (⊑-snoc⁺ l)))

  -- The reader's image past its subscription: its end among the
  -- elaborated reader's rows, any other row's off the source's
  -- alignment with its hot row.
  rd-after-φ : ∀ {Sp} → Aligned (Ψ′ Rs) ρ′ Sp q q* → ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → Unpinned e → ¬ Lateᵣ N k → q* ≼ φᵣ N k
  rd-after-φ al {N} {k} {e} x un nl =
    reader-cases q (hotOf (σ N)) (q* ≼_) (endAt (P N) k) (q* ⊕ [ last ]) (endsOf (Q N)) (λ l → Rel.φ R₀ N l ⊕ [ sub q* ]) (rd-row x)
      (λ ee → endAt-I (P N) (subst (TR (P N) k) ee x))
      (≺→≼ {q*} {q* ⊕ [ last ]} (≺-ext q* []))
      (λ c∈ → rd-after* (ends-tr (Q N) c∈))
      (λ {h} m qh kk ek ne → img-past (Rel.φ R₀ N h)
         (proj₁ (cut (al (here refl) N) m (proj₁ (rd-src kk ek m nl)) (proj₂ (rd-src kk ek m nl))) qh))

  -- A reader is related where its hot's source is.
  src-ok : ∀ {Sp} → LinkedOn (Ψ′ Rs) ρ′ Sp q q* → ∀ N ⦃ _ : OkAt Sp N ⦄ → OkAt Sp₀ N
  src-ok lk N = lv-of lk N (here refl)

  sh-un : ∀ (e₀ : Ev A) → T (shownᵇ (unpin e₀)) → T (shownᵇ e₀)
  sh-un (out _) t = t
  sh-un end     t = t
  sh-un skip    ()
  sh-un (pin _) ()

  -- An end of the reader's hot: the elaborated source's end at its image.
  module EndRow N (ok₀ : OkAt Sp₀ N) {h} (m : Rows (hotOf (σ N)) h end) where
    φh : Pos
    φh = Rel.φ R₀ N h

    nl₀ : ¬ Rel.Late R₀ N h
    nl₀ = nl-ev (Rel.corr R₀ N ⦃ ok₀ ⦄) (src-row N m) (λ ())

    ye : TR (S* N) φh end
    ye = corr-end (Rel.corr R₀ N ⦃ ok₀ ⦄) (src-row N m)

    -- the elaborated source's end, its only one
    at-end : ∀ {w} → TR (S* N) w end → w ≡ φh
    at-end yw = end-uniq (tab-at n sᵉ uρ* (lw* env) (admits-ix (lw* env) 1 a*) N) yw ye

  unpin-end : ∀ (e₀ : Ev A) → unpin e₀ ≡ end → e₀ ≡ end
  unpin-end end     _ = refl
  unpin-end (out _) ()
  unpin-end skip    ()
  unpin-end (pin _) ()

  -- The reader shows no pin.
  rd-no-pin : ∀ {N k r} → ¬ TR (P N) k (pin r)
  rd-no-pin x with rd-row x
  ... | inj₁ (_ , e₀ , _ , _ , _ , eq) = shows e₀ eq
    where
      shows : ∀ {r} e₀ → ¬ pin r ≡ unpin e₀
      shows (out _) ()
      shows skip    ()
      shows end     ()
      shows (pin _) ()
  ... | inj₂ (_ , _ , _ , _ , ())
