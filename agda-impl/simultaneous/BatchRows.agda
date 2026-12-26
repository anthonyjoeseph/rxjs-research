{-# OPTIONS --guardedness #-}

-- THE BATCHER'S ROWS, UNDER THE RUN'S: an `each` over a `scan`, every
-- row of it hangs under a row of the elaborated run, every row of the run
-- with few before it has one of its own, and a batch is what the scan's
-- step released at the emit met there.
module simultaneous.BatchRows where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Properties using (∷-injectiveˡ; ∷-injectiveʳ)
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)

open import Tree using (Obs; scan)
open import denotation.Position using (Pos; Path; root; ix; _⊕_)
open import denotation.Events using (Timeline; ofᴱ)
open import denotation.EmissionSet using (EmissionSet; Ev; out; skip; end; pin; Few; Reach; _≺_; _≼_; ⟦_⟧; InE; at-out; on-out; module Scan)
open import denotation.Read using (Run; _∷_) renaming ([] to []ʳ)
open import denotation.Laws.Modulus using (≼-split; ≼-antisym; ≺→≼; ≼-≺-≺; ≼-or-≻; ≼-refl; ≺-ext)
open import denotation.Laws.Worlds using (⊕-identityʳ)
open import denotation.Laws.Worlds.Leaves using (of-rows; of-in)
open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import adequacy.SubOne using (acc-at)
open import simultaneous.Relations using (Met; values; Ends)
open import simultaneous.Listing using (listed)
open import simultaneous.Layers using (at; at-func; inv-at; seen-at; run-row; vis-end-at; before-last; snoc≢[]; scanRows; each-in; module ScanLayer; module EachLayer)
open import simultaneous.TopRows using (scan-row)

------------------------------------------------------------------------
-- A scan's row, back to the run it steps over

-- A row of the scan is a row of its source.
scan-src : ∀ {A B : Set} (f : B → A → B) z (s : Obs Timeline [] A) {q e} → at (scan f z s) q e → Σ (Ev A) (at s q)
scan-src f z s (Scan.sval ac , _)  = _ , proj₂ (acc-at ac)
scan-src f z s (Scan.sstep x , _)  = _ , x
scan-src f z s (Scan.spin x , _)   = _ , x
scan-src f z s (Scan.send x , _)   = _ , x

-- A row of the source is a row of the scan.
scan-has : ∀ {A B : Set} (f : B → A → B) z (s : Obs Timeline [] A) {q e} → at s q e → Σ (Ev B) (at (scan f z s) q)
scan-has f z s {e = out _} x with scan-row f z s x
... | _ , y = _ , y
scan-has f z s {e = skip}  x = _ , ScanLayer.toSc f z (⟦ s ⟧ []ᴬ) root (at-func s) (Scan.sstep x)
scan-has f z s {e = end}   x = _ , ScanLayer.toSc f z (⟦ s ⟧ []ᴬ) root (at-func s) (Scan.send x)
scan-has f z s {e = pin _} x = _ , ScanLayer.toSc f z (⟦ s ⟧ []ᴬ) root (at-func s) (Scan.spin x)

scan-few : ∀ {A B : Set} (f : B → A → B) z (s : Obs Timeline [] A) {q} → Few (at s) q → Few (at (scan f z s)) q
scan-few f z s (ks , h) = ks , λ x lt → h (proj₂ (scan-src f z s x)) lt

-- The scan's last value is its source's, folded in.
scan-snoc : ∀ {A B : Set} (f : B → A → B) {t : EmissionSet A} {c} b rx ys {q v} → Run t c rx → scanRows f b rx ≡ ys ++ [ (q , out v) ]
          → Σ _ λ rx₀ → Σ A λ a → rx ≡ rx₀ ++ [ (q , out a) ] × v ≡ f (L.foldl f b (values rx₀)) a
scan-snoc f b [] ys _ eq = ⊥-elim (snoc≢[] ys _ (sym eq))
scan-snoc f b ((q , out a) ∷ []) [] _ refl = [] , a , refl , refl
scan-snoc f b ((q , out a) ∷ (q′ , out a′) ∷ rx) [] _ ()
scan-snoc f b ((q , out a) ∷ (q′ , end) ∷ rx) [] _ ()
scan-snoc f b ((q , out a) ∷ (q′ , skip) ∷ rx) [] (_ ∷ (_ , () , _) ∷ _) _
scan-snoc f b ((q , out a) ∷ (q′ , pin _) ∷ rx) [] (_ ∷ (_ , () , _) ∷ _) _
scan-snoc f b ((q , out a) ∷ rx) (y ∷ ys) (_ ∷ run) eq with scan-snoc f (f b a) rx ys run (∷-injectiveʳ eq)
... | rx₀ , a′ , refl , e = (q , out a) ∷ rx₀ , a′ , refl , e
scan-snoc f b ((q , end) ∷ rx) [] _ ()
scan-snoc f b ((q , end) ∷ rx) (y ∷ ys) _ eq = ⊥-elim (snoc≢[] ys _ (sym (∷-injectiveʳ eq)))
scan-snoc f b ((q , skip) ∷ rx) _ ((_ , () , _) ∷ _) _
scan-snoc f b ((q , pin _) ∷ rx) _ ((_ , () , _) ∷ _) _

-- A SCAN'S VALUE, BY THE RUN UP TO IT: its source met to that row, not
-- ended before it, the value the fold of what was met.
scan-met : ∀ {A B : Set} (f : B → A → B) z (s : Obs Timeline [] A) {q v} → at (scan f z s) q (out v)
         → Σ _ λ rx → Σ A λ a → Met (at s) (rx ++ [ (q , out a) ]) × v ≡ f (L.foldl f z (values rx)) a × (∀ {c} → (c , end) ∈ rx → ⊥)
scan-met f z s {q} y with reach (scan f z s) (simulated (scan f z s)) []ʳ (seen-at (scan f z s) y tt) tt tt
... | rs , m with ScanLayer.out-go f z (⟦ s ⟧ []ᴬ) root (at-func s) ScanLayer.none m
...   | rx , run , _ , _ , eq with scan-snoc f z rx rs run (sym eq)
...     | rx₀ , a , refl , e = rx₀ , a , run , e , λ {c} i →
  vis-end-at s (proj₁ (run-row run (∈-++⁺ʳ rx₀ (here refl)))) tt (proj₁ (run-row run (∈-++⁺ˡ i))) (before-last rx₀ run i)

------------------------------------------------------------------------
-- An each's rows, under its source's

-- A lane's row carries one of its list.
of-mem : ∀ {Y : Set} p i (xs : List Y) {k b} → InE (ofᴱ p i xs) k (out b) → b ∈ xs
of-mem p i []       ()
of-mem p i (x ∷ xs) at-out     = here refl
of-mem p i (x ∷ xs) (on-out y) = there (of-mem p (suc i) xs y)

ends-row : ∀ {A : Set} (rs : List (Pos × Ev A)) → Ends rs → Σ Pos λ c → (c , end) ∈ rs
ends-row ((c , _) ∷ _) (here refl) = c , here refl
ends-row (_ ∷ rs)      (there i) with ends-row rs i
... | c , m = c , there m

module EachRows {X Y : Set} (f : X → List Y) (s : Obs Timeline [] X) where
  open EachLayer f (⟦ s ⟧ []ᴬ) root (inv-at s) using (S; E; module M; fu; ln; none-under; lane-≼; lane-at; vis; vlane; vis-end; end-vend)

  -- A source row, and a row at or under it.
  Under : Pos → Pos → Set
  Under q k = Σ Path λ ys → k ≡ q ⊕ ys

  self : ∀ q → Under q q
  self q = [] , sym (⊕-identityʳ q)

  on-lane : ∀ {q a k} {e : Ev Y} → InE (ofᴱ (ln q) 0 (f a)) k e → Under q k
  on-lane {q} {a} y with lane-at {q} {f a} y
  ... | ys , eq = ix 1 ∷ ys , eq

  -- Every row of the each hangs under one of its source.
  home : ∀ {k e} → E k e → Σ Pos λ q → Σ (Ev X) λ e₀ → S q e₀ × Under q k
  home (M.val {q} x , _)   = q , _ , x , [ ix 0 ] , refl
  home (M.step {q} x , _)  = q , _ , x , self q
  home (M.opin {q} x , _)  = q , _ , x , self q
  home (M.oend {q} x _ , _)  = q , _ , x , self q
  home (M.opass {q} x _ , _) = q , _ , x , self q
  home (M.lane {q} {a} x _ ((y , _) , _) _ _ , _)    = q , _ , x , on-lane {q} {a} y
  home (M.lend {q} {a} x _ ((y , _) , _) _ _ _ , _)  = q , _ , x , on-lane {q} {a} y
  home (M.lpass {q} {a} x _ ((y , _) , _) _ _ _ , _) = q , _ , x , on-lane {q} {a} y
  home (M.left {q} {a} x _ ((y , _) , _) _ _ , _)    = q , _ , x , on-lane {q} {a} y
  home (M.hand _ _ _ _ () , _)
  home (M.run () _ , _)
  home (M.rend () _ _ , _)
  home (M.rpass () _ _ , _)
  home (M.rhand () _ , _)

  -- A value of the each is one of the list at its source row.
  home-val : ∀ {k b} → E k (out b) → Σ Pos λ q → Σ X λ a → S q (out a) × b ∈ f a × Under q k
  home-val y with vis y tt
  ... | q , vlane {a = a} x z = q , a , x , of-mem (ln q) 0 (f a) z , on-lane {q} {a} z

  ----------------------------------------------------------------------
  -- A source row's own

  rowsOf : Pos → Ev X → List Pos
  rowsOf q (out a) = q ∷ (q ⊕ [ ix 0 ]) ∷ of-rows (ln q) 0 (f a)
  rowsOf q skip    = [ q ]
  rowsOf q end     = [ q ]
  rowsOf q (pin _) = [ q ]

  self-in : ∀ {q} e → q ∈ rowsOf q e
  self-in (out _) = here refl
  self-in skip    = here refl
  self-in end     = here refl
  self-in (pin _) = here refl

  -- What hangs under listed rows.
  hung : ∀ ks → (∀ {k} → k ∈ ks → Σ (Ev X) (S k)) → List Pos
  hung []       _ = []
  hung (k ∷ ks) h = rowsOf k (proj₁ (h (here refl))) ++ hung ks (λ i → h (there i))

  in-hung : ∀ ks (h : ∀ {k} → k ∈ ks → Σ (Ev X) (S k)) {k e r} → k ∈ ks → S k e → r ∈ rowsOf k e → r ∈ hung ks h
  in-hung (k ∷ ks) h {r = r} (here refl) x m = ∈-++⁺ˡ (subst (λ e → r ∈ rowsOf k e) (fu x (proj₂ (h (here refl)))) m)
  in-hung (k ∷ ks) h (there i) x m = ∈-++⁺ʳ (rowsOf k (proj₁ (h (here refl)))) (in-hung ks (λ i → h (there i)) i x m)

  module _ {b e₀} (x₀ : S b e₀) (F : Few S b) where
    private
      L = listed s F
      ls = proj₁ L

      KS : List Pos
      KS = rowsOf b e₀ ++ hung ls (λ i → proj₂ (proj₂ (proj₂ L) i))

      in-KS : ∀ {q e r} → S q e → q ≼ b → r ∈ rowsOf q e → r ∈ KS
      in-KS {q} {r = r} x le m with ≼-split {q} {b} le
      ... | inj₁ lt   = ∈-++⁺ʳ (rowsOf b e₀) (in-hung ls _ (proj₁ (proj₂ L) x lt) x m)
      ... | inj₂ refl = ∈-++⁺ˡ (subst (λ e → r ∈ rowsOf b e) (fu x x₀) m)

      -- Rows hanging at or before `b` are listed with it.
      reach-by : ∀ {k} {e : Ev Y} → (∀ {q′ e′ k′} → S q′ e′ → q′ ≼ k′ → k′ ≺ k → q′ ≼ b) → Reach M.JoinT k e
      reach-by {k} anc = KS , λ y lt _ → pick y lt
        where
          pick : ∀ {k′ e′} → M.JoinT k′ e′ → k′ ≺ k → k′ ∈ KS
          pick {k′} (M.val {q} x) lt = in-KS x (anc {k′ = k′} x (≺→≼ {q} {q ⊕ [ ix 0 ]} (≺-ext q [])) lt) (there (here refl))
          pick {k′} (M.step {q} x) lt = in-KS x (anc {k′ = k′} x (≼-refl {q}) lt) (here refl)
          pick {k′} (M.opin {q} x) lt = in-KS x (anc {k′ = k′} x (≼-refl {q}) lt) (here refl)
          pick {k′} (M.oend {q} x _) lt = in-KS x (anc {k′ = k′} x (≼-refl {q}) lt) (here refl)
          pick {k′} (M.opass {q} x _) lt = in-KS x (anc {k′ = k′} x (≼-refl {q}) lt) (here refl)
          pick {k′} (M.lane {q} {a} x _ ((y , _) , _) _ _) lt = in-KS x (anc {k′ = k′} x (lane-≼ {q} {f a} y) lt) (there (there (of-in (ln q) 0 (f a) y)))
          pick {k′} (M.lend {q} {a} x _ ((y , _) , _) _ _ _) lt = in-KS x (anc {k′ = k′} x (lane-≼ {q} {f a} y) lt) (there (there (of-in (ln q) 0 (f a) y)))
          pick {k′} (M.lpass {q} {a} x _ ((y , _) , _) _ _ _) lt = in-KS x (anc {k′ = k′} x (lane-≼ {q} {f a} y) lt) (there (there (of-in (ln q) 0 (f a) y)))
          pick {k′} (M.left {q} {a} x _ ((y , _) , _) _ _) lt = in-KS x (anc {k′ = k′} x (lane-≼ {q} {f a} y) lt) (there (there (of-in (ln q) 0 (f a) y)))
          pick (M.hand _ _ _ _ ()) _
          pick (M.run () _) _
          pick (M.rend () _ _) _
          pick (M.rpass () _ _) _
          pick (M.rhand () _) _

      before-b : ∀ {q′ e′ k′} → S q′ e′ → q′ ≼ k′ → k′ ≺ b → q′ ≼ b
      before-b {q′} {k′ = k′} _ le lt = ≺→≼ {q′} {b} (≼-≺-≺ {q′} {k′} {b} le lt)

      own-by : ∀ e → S b e → Σ Pos λ k → Σ (Ev Y) λ e′ → E k e′ × Under b k
      own-by (out a) x = b ⊕ [ ix 0 ] , skip , (M.val x , reach-by {b ⊕ [ ix 0 ]} {skip} (λ {q′} {e′} {k′} → anc {q′} {e′} {k′})) , [ ix 0 ] , refl
        where
          anc : ∀ {q′ e′ k′} → S q′ e′ → q′ ≼ k′ → k′ ≺ (b ⊕ [ ix 0 ]) → q′ ≼ b
          anc {q′} {k′ = k′} x′ le lt with ≼-or-≻ q′ b
          ... | inj₁ le′ = le′
          ... | inj₂ bq  = ⊥-elim (none-under [ ix 0 ] x x′ bq (≺→≼ {q′} {b ⊕ [ ix 0 ]} (≼-≺-≺ {q′} {k′} {b ⊕ [ ix 0 ]} le lt)))
      own-by skip    x = b , skip , (M.step x , reach-by {b} {skip} (λ {q′} {e′} {k′} → before-b {q′} {e′} {k′})) , self b
      own-by (pin r) x = b , pin r , (M.opin x , reach-by {b} {pin r} (λ {q′} {e′} {k′} → before-b {q′} {e′} {k′})) , self b
      own-by end     x with reach s (simulated s) []ʳ (seen-at s x tt) tt tt
      ... | rs , m with each-in f s m
      ...   | rs′ , mE , _ , en with ends-row rs′ (en (∈-ends rs))
        where
          ∈-ends : ∀ (zs : List (Pos × Ev X)) → Ends (zs ++ [ (b , end) ])
          ∈-ends []       = here refl
          ∈-ends (_ ∷ zs) = there (∈-ends zs)
      ...     | c , i with proj₁ (run-row mE i)
      ...       | y = b , end , subst (λ k → E k end) (≼-antisym {c} {b} (vis-end (end-vend y) tt x) (vis-end x tt (end-vend y))) y , self b

    -- A ROW OF THE SOURCE WITH FEW BEFORE IT HAS A ROW OF ITS OWN.
    own : Σ Pos λ k → Σ (Ev Y) λ e → E k e × Under b k
    own = own-by e₀ x₀
