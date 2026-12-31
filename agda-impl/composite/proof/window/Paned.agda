{-# OPTIONS --safe --guardedness #-}

-- ONE PANE AT A TIME.  Where every item, and every shutting, comes with a
-- pane open, and every opening with none, an item has one opening it lies
-- in: the last before it, with nothing shut between.
module composite.proof.window.Paned where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Properties using (++-assoc)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import denotation.Position using (Pos)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; _≺_)
open import denotation.Laws.Modulus using (≺→≼)
open import denotation.Read using (Run; []; _∷_; After)
open import sobs.proof.common.Layers using (at-func; seen-at; run-has; run-row; run-after; run-tail; before-last; cursor-snoc)
open import library.Stamps using (Met; values)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.implementation.Operators using (Pane; item; shut; open′)

-- Told so, `true` while a pane is open.
data Paned {A : Set} : Bool → List (Pane A) → Set where
  []    : ∀ {b} → Paned b []
  item  : ∀ {a ps} → Paned true ps → Paned true (item a ∷ ps)
  shut  : ∀ {ps} → Paned false ps → Paned true (shut ∷ ps)
  open′ : ∀ {ps} → Paned true ps → Paned false (open′ ∷ ps)

private
  Shutless : ∀ {A : Set} → List (Pos × Ev (Pane A)) → Set
  Shutless rs = ∀ {z} → (z , out shut) ∈ rs → ⊥

  -- What precedes an item: nothing shut, or the opening it lies in.
  data Lies {A : Set} (b : Bool) : List (Pos × Ev (Pane A)) → Set where
    within : ∀ {rs} → b ≡ true → Shutless rs → Lies b rs
    after  : ∀ xs {o ys} → Shutless ys → Lies b (xs ++ (o , out open′) ∷ ys)

  -- One row more, of no shutting.
  more : ∀ {A : Set} {b} {q} {e : Ev (Pane A)} {rs} → (e ≡ out shut → ⊥) → Lies b rs → Lies b ((q , e) ∷ rs)
  more n (within eq h) = within eq λ { (here refl) → n refl ; (there i) → h i }
  more n (after xs h)  = after (_ ∷ xs) h

  lies : ∀ {A : Set} {b} rs {r} {a : A} → Paned b (values (rs ++ [ (r , out (item a)) ])) → Lies b rs
  lies []                         (item _)  = within refl λ ()
  lies ((_ , out (item _)) ∷ rs)  (item p)  = more (λ ()) (lies rs p)
  lies ((_ , out shut) ∷ rs)      (shut p)  = on (lies rs p)
    where
      on : ∀ {A : Set} {q} {rs : List (Pos × Ev (Pane A))} → Lies false rs → Lies true ((q , out shut) ∷ rs)
      on (within () _)
      on (after xs h) = after (_ ∷ xs) h
  lies ((_ , out open′) ∷ rs)     (open′ p) = on (lies rs p)
    where
      on : ∀ {A : Set} {q} {rs : List (Pos × Ev (Pane A))} → Lies true rs → Lies false ((q , out open′) ∷ rs)
      on (within _ h) = after [] h
      on (after xs h) = after (_ ∷ xs) h
  lies ((_ , skip) ∷ rs)          p         = more (λ ()) (lies rs p)
  lies ((_ , pin _) ∷ rs)         p         = more (λ ()) (lies rs p)
  lies ((_ , end) ∷ rs)           p         = more (λ ()) (lies rs p)

  -- Between two openings something shuts.
  shuts : ∀ {A : Set} ys {o′} {zs : List (Pos × Ev (Pane A))} → Paned true (values (ys ++ (o′ , out open′) ∷ zs)) → Σ Pos λ z → (z , out shut) ∈ ys
  shuts []                        ()
  shuts ((_ , out (item _)) ∷ ys) (item p) = let (z , i) = shuts ys p in z , there i
  shuts ((z , out shut) ∷ ys)     _        = z , here refl
  shuts ((_ , out open′) ∷ ys)    ()
  shuts ((_ , skip) ∷ ys)         p        = let (z , i) = shuts ys p in z , there i
  shuts ((_ , pin _) ∷ ys)        p        = let (z , i) = shuts ys p in z , there i
  shuts ((_ , end) ∷ ys)          p        = let (z , i) = shuts ys p in z , there i

  shuts-after : ∀ {A : Set} {b} xs {o} ys {o′} {zs : List (Pos × Ev (Pane A))} → Paned b (values (xs ++ (o , out open′) ∷ ys ++ (o′ , out open′) ∷ zs)) → Σ Pos λ z → (z , out shut) ∈ ys
  shuts-after []                        ys (open′ p) = shuts ys p
  shuts-after ((_ , out (item _)) ∷ xs) ys (item p)  = shuts-after xs ys p
  shuts-after ((_ , out shut) ∷ xs)     ys (shut p)  = shuts-after xs ys p
  shuts-after ((_ , out open′) ∷ xs)    ys (open′ p) = shuts-after xs ys p
  shuts-after ((_ , skip) ∷ xs)         ys p         = shuts-after xs ys p
  shuts-after ((_ , pin _) ∷ xs)        ys p         = shuts-after xs ys p
  shuts-after ((_ , end) ∷ xs)          ys p         = shuts-after xs ys p

-- Nothing shuts between.
Clear : ∀ {A : Set} → EmissionSet (Pane A) → Pos → Pos → Set
Clear t o r = ∀ {z} → t z (out shut) → o ≺ z → z ≺ r → ⊥

module _ {A : Set} (s : Unbatched [] (Pane A)) (paned : ∀ {rs} → Met (events s) rs → Paned false (values rs)) where
  private
    t = events s

    upto : ∀ {q e} → t q (out e) → Σ _ λ rs → Met t (rs ++ [ (q , out e) ])
    upto x = reach (plain s) (simulated (plain s)) [] (seen-at (plain s) x tt) tt tt

    split : ∀ xs {y : Pos × Ev (Pane A)} ys z → (xs ++ y ∷ ys) ++ [ z ] ≡ xs ++ y ∷ ys ++ [ z ]
    split xs ys z = ++-assoc xs _ [ z ]

  opener : ∀ {r a} → t r (out (item a)) → Σ Pos λ o → t o (out open′) × o ≺ r × Clear t o r
  opener {r} {a} x = go (upto x)
    where
      go : (Σ _ λ rs → Met t (rs ++ [ (r , out (item a)) ])) → Σ Pos λ o → t o (out open′) × o ≺ r × Clear t o r
      go (rs , m) = found (lies rs (paned m)) m
        where
          found : ∀ {rs} → Lies false rs → Met t (rs ++ [ (r , out (item a)) ]) → Σ Pos λ o → t o (out open′) × o ≺ r × Clear t o r
          found (within () _)
          found (after xs {o} {ys} h) m = past (run-tail xs (subst (Met t) (split xs ys _) m))
            where
              past : ∀ {c} → Run t c ((o , out open′) ∷ ys ++ [ (r , out (item a)) ]) → Σ Pos λ o → t o (out open′) × o ≺ r × Clear t o r
              past ((((y , _) , _) , _) ∷ run) = o , y , run-after run (∈-++⁺ʳ ys (here refl)) , λ {z} w oz zr →
                at z zr (∈-++⁻ ys (run-has (at-func (plain s)) run w tt oz (≺→≼ {z} {r} zr) (∈-++⁺ʳ ys (here refl))))
                where
                  at : ∀ z → z ≺ r → (z , out shut) ∈ ys ⊎ (z , out shut) ∈ [ (r , out (item a)) ] → ⊥
                  at _ _ (inj₁ i)         = h i
                  at _ _ (inj₂ (here ()))

  between : ∀ {o o′} → t o (out open′) → t o′ (out open′) → o ≺ o′ → Σ Pos λ z → t z (out shut) × o ≺ z × z ≺ o′
  between {o} {o′} x x′ lt = go (upto x)
    where
      go : (Σ _ λ rs → Met t (rs ++ [ (o , out open′) ])) → Σ Pos λ z → t z (out shut) × o ≺ z × z ≺ o′
      go (rs , m) = on (reach (plain s) (simulated (plain s)) m (seen-at (plain s) x′ tt) tt (subst (λ c → After c o′) (sym (cursor-snoc nothing rs)) lt))
        where
          on : (Σ _ λ ys → Met t ((rs ++ [ (o , out open′) ]) ++ ys ++ [ (o′ , out open′) ])) → Σ Pos λ z → t z (out shut) × o ≺ z × z ≺ o′
          on (ys , m′) = at (shuts-after rs ys (paned m″)) (run-tail rs m″)
            where
              m″ = subst (Met t) (++-assoc rs [ (o , out open′) ] _) m′

              at : ∀ {c} → (Σ Pos λ z → (z , out shut) ∈ ys) → Run t c ((o , out open′) ∷ ys ++ [ (o′ , out open′) ]) → Σ Pos λ z → t z (out shut) × o ≺ z × z ≺ o′
              at (z , i) (_ ∷ run) = z , proj₁ (run-row run (∈-++⁺ˡ i)) , run-after run (∈-++⁺ˡ i) , before-last ys run i
