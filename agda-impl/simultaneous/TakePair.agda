{-# OPTIONS --safe --guardedness #-}

-- A TAKE OVER CORRESPONDING SOURCES keeps their boundaries' pairs: a
-- failing value lies before the one exactly when its image lies before
-- the other, so the take keeps a boundary where its partner's take does
-- (`TakePair`).  Its late placements stay on a boundary's side, one moved
-- onto a failing value's row too.
--
-- Before a position no deeper cut fails, a take clear of its kept
-- boundaries is clear of its source's (`Unfailed`).
module simultaneous.TakePair where

open import Data.Bool using (Bool; T; not)
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; [_])
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Level using (Level)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import denotation.Position using (Pos; _⊕_)
open import denotation.EmissionSet using (out; EmissionSet; Few; _≺_; module TakeWhile)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≼-refl; ≼-≺-≺; upto)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans)
open import simultaneous.TakeKit using (Run; Lab; module Take)
open import simultaneous.Horizon using (Tag; free; held; module Cuts; module TakeBd; module TakeB; past-child)
open import simultaneous.HorizonCorr using (PW; Own; OwnPut; module Inter)

-- A failure at the shallower cut before a position clear there is one at
-- every deeper cut, its first being settled.
module Unfailed {A : Set} (incl : Bool) (keep : A → Bool) (c : ℕ → EmissionSet A) (Bd : ℕ → Pos → Tag → Set)
  (run : ∀ N → Run (c N)) (failed? : ∀ N w → Dec (TakeWhile.Failed incl keep (c N) w)) (fin : ∀ N w → Few (c N) w) (B : Cuts.Bounded c Bd) where

  open TakeB incl keep c Bd run failed? fin B using (Clear′; Fl; clear-kept; clear-first)

  unfailed : ∀ {N N′ z} → N ≤ N′ → Clear′ N z → ¬ Fl N′ z → ¬ Fl N z × Cuts.Clear c Bd N z
  unfailed {N} {N′} {z} le cl nF′ with failed? N z
  ... | no nF = nF , clear-kept {N} {z} nF cl
  ... | yes (q , a , y , nk , qz) with Take.One.first incl keep (run N) (failed? N) (fin N) y nk
  ...   | f , a′ , yf , nkf , nFf , fq = ⊥-elim (nF′ (f , a′ , proj₁ (upto (Cuts.Bounded.fwd B {N} {f} cf le) (≼-refl {f})) yf , nkf , fz))
    where
      fz : f ≺ z
      fz = ≼-≺-≺ {f} {q} {z} fq qz

      cf : Cuts.Clear c Bd N f
      cf = clear-first {N} {z} {f} cl nFf fz

module TakePair {A X : Set} (incl : Bool) (keep : A → Bool) (keep* : X → Bool)
  (cs : ℕ → EmissionSet A) (ds : ℕ → EmissionSet X) (Bds Bds* : ℕ → Pos → Tag → Set) (N : ℕ)
  (φ : Pos → Pos) (Put : Pos → Pos → Set) (Late : Pos → Set)
  (R : Run (cs N)) (B : Cuts.Bounded cs Bds) (B* : Cuts.Bounded ds Bds*)
  -- a failing value's image fails, and an elaborated failing value is one's image
  (nl-out : ∀ {o a} → cs N o (out a) → ¬ Late o)
  (fail→ : ∀ {f a} → cs N f (out a) → T (not (keep a)) → Σ X λ x → ds N (φ f) (out x) × T (not (keep* x)))
  (fail← : ∀ {f* x} → ds N f* (out x) → T (not (keep* x)) → Σ Pos λ f → Σ A λ a → cs N f (out a) × T (not (keep a)) × f* ≡ φ f)
  -- the take's images: a kept row's its source row's, a made row's under its value's
  (φ′ : Pos → Pos)
  (φ′-self : ∀ {k e} → cs N k e → φ′ k ≡ φ k)
  (φ′-new : ∀ {o a l} → cs N o (out a) → T (not (keep a)) → Lab l → φ′ (o ⊕ [ l ]) ≡ φ o ⊕ [ l ])
  -- its late rows its source's, its placements on their side of a pair no
  -- elaborated row lies over
  (Late′ : Pos → Set) (nl-kept : ∀ {k e} → cs N k e → ¬ Late′ k → ¬ Late k)
  (Put′ : Pos → Pos → Set)
  (placed : ∀ {z z*} → (∀ {y e} → ds N y e → ¬ y ⊑ z*) → PW (OwnPut (cs N) Put) z z* → PW (OwnPut (TakeWhile.TakeT incl keep (cs N)) Put′) z z*)
  where

  c = cs N
  d = ds N
  Bd = Bds N
  Bd* = Bds* N
  module CB  = Cuts.Bounded B
  module CB* = Cuts.Bounded B*
  module Tk = TakeBd incl keep cs Bds
  module Te = TakeBd incl keep* ds Bds*
  open Take incl keep using (module One; made-lab)
  module I = Inter (Own c Late) φ (OwnPut c Put) Bd Bd*
  module I′ = Inter (Own (TakeWhile.TakeT incl keep c) Late′) φ′ (OwnPut (TakeWhile.TakeT incl keep c) Put′) (Tk.Bd′ N) (Te.Bd′ N)

  -- A failure before a position carries to its partner, and back.
  fail-to : ∀ {z z*} → I.Between z z* → Tk.Fl N z → Te.Fl N z*
  fail-to btw (f , a , x , nk , fz) with fail→ x nk
  ... | x* , y , nk* = φ f , x* , y , nk* , proj₁ (btw (out a , x , _ , nl-out x)) fz

  fail-from : ∀ {z z*} → I.Between z z* → Te.Fl N z* → Tk.Fl N z
  fail-from btw (f* , x , y , nk* , fz*) with fail← y nk*
  ... | f , a , xf , nk , refl = f , a , xf , nk , proj₂ (btw (out a , xf , _ , nl-out xf)) fz*

  -- The take's rows keep the order against partners no row lies over.
  between-at : ∀ {b b*} → (∀ {y e} → c y e → ¬ y ⊑ b) → (∀ {y e} → d y e → ¬ y ⊑ b*) → I.Between b b* → I′.Between b b*
  between-at {b} {b*} ng ng* btw {k} (e , tk , un , nl) with One.from R tk
  ... | One.self x _ = subst (λ w → (k ≺ b → w ≺ b*) × (w ≺ b* → k ≺ b)) (sym (φ′-self x)) (btw (e , x , un , nl-kept x nl))
  ... | One.new {o} {a} x nk _ (l , refl , m) = subst (λ w → (k ≺ b → w ≺ b*) × (w ≺ b* → k ≺ b)) (sym (φ′-new x nk (made-lab m))) (fw , bw)
    where
      ob = btw (out a , x , _ , nl-out x)

      fw : (o ⊕ [ l ]) ≺ b → (φ o ⊕ [ l ]) ≺ b*
      fw lt = past-child l (proj₁ ob (≺-trans {o} {o ⊕ [ l ]} {b} (≺-ext o []) lt)) (ng* (proj₁ (proj₂ (fail→ x nk))))

      bw : (φ o ⊕ [ l ]) ≺ b* → (o ⊕ [ l ]) ≺ b
      bw lt = past-child l (proj₂ ob (≺-trans {φ o} {φ o ⊕ [ l ]} {b*} (≺-ext (φ o) []) lt)) (ng x)

  -- Nor over a connect a boundary waits on.
  held-gap : ∀ {b q y e} → Bd b (held q) → c y e → ¬ y ⊑ q
  held-gap bd x h = CB.gap bd x (⊑-trans h (CB.held-under bd))

  held-gap* : ∀ {b q y e} → Bd* b (held q) → d y e → ¬ y ⊑ q
  held-gap* bd x h = CB*.gap bd x (⊑-trans h (CB*.held-under bd))

  -- A KEPT BOUNDARY'S PARTNER IS KEPT, each way.  What a hang waits on: a
  -- plain free one's partner may be held, an elaborated free one's too.
  free→ : ∀ {b b*} g* → Bd* b* g* → I.Between b b* → Tk.Keep N b free → Te.Keep N b* g*
  free→ free _ btw kp F* = kp (fail-from btw F*)
  free→ {b* = b*} (held q*) bd* btw kp (f* , x , y , nk* , fq*) = kp (fail-from btw (f* , x , y , nk* , ≺-trans {f*} {q*} {b*} fq* (CB*.held-in bd*)))

  free← : ∀ {b b*} g → Bd b g → I.Between b b* → Te.Keep N b* free → Tk.Keep N b g
  free← free _ btw kp F = kp (fail-to btw F)
  free← {b = b} (held q) bd btw kp (f , a , x , nk , fq) = kp (fail-to btw (f , a , x , nk , ≺-trans {f} {q} {b} fq (CB.held-in bd)))

  between′ : ∀ {b b* g g*} → Bd b g → Bd* b* g* → I.Between b b* → I′.Between b b*
  between′ bd bd* = between-at (CB.gap bd) (CB*.gap bd*)

  betweenq : ∀ {b b* q q*} → Bd b (held q) → Bd* b* (held q*) → I.Between q q* → I′.Between q q*
  betweenq bd bd* = between-at (held-gap bd) (held-gap* bd*)

  corr′ : I.BCorr → I′.BCorr
  corr′ C = record { to = λ bd → to′ (proj₁ bd) (proj₂ bd) ; from = λ bd* → from′ (proj₁ bd*) (proj₂ bd*) }
    where
      to′ : ∀ {b g} → Bd b g → Tk.Keep N b g → Σ Pos λ b* → Σ Tag λ g* → Te.Bd′ N b* g* × I′.Between b b* × I′.Placed b b* × I′.TagTo g g*
      to′ bd kp with I.BCorr.to C bd
      ... | b* , g* , bd* , btw , pw , I.plain-free = b* , g* , (bd* , free→ g* bd* btw kp) , between′ bd bd* btw , placed (CB*.gap bd*) pw , I′.plain-free
      ... | b* , held q* , bd* , btw , pw , I.both-held bq =
        b* , held q* , (bd* , λ F* → kp (fail-from bq F*)) , between′ bd bd* btw , placed (CB*.gap bd*) pw , I′.both-held (betweenq bd bd* bq)

      from′ : ∀ {b* g*} → Bd* b* g* → Te.Keep N b* g* → Σ Pos λ b → Σ Tag λ g → Tk.Bd′ N b g × I′.Between b b* × I′.Placed b b* × I′.TagFrom g g*
      from′ bd* kp with I.BCorr.from C bd*
      ... | b , g , bd , btw , pw , I.elab-free = b , g , (bd , free← g bd btw kp) , between′ bd bd* btw , placed (CB*.gap bd*) pw , I′.elab-free
      ... | b , held q , bd , btw , pw , I.both-held bq =
        b , held q , (bd , λ F → kp (fail-to bq F)) , between′ bd bd* btw , placed (CB*.gap bd*) pw , I′.both-held (betweenq bd bd* bq)

  -- And what more a pair cuts alike, where no row lies over it.
  corrX : ∀ {ℓ ℓ′ : Level} {X : Pos → Pos → Set ℓ} {X′ : Pos → Pos → Set ℓ′}
        → (∀ {z z*} → (∀ {y e} → c y e → ¬ y ⊑ z) → (∀ {y e} → d y e → ¬ y ⊑ z*) → I.Between z z* → I.Placed z z* → X z z* → X′ z z*)
        → I.BCorrX X → I′.BCorrX X′
  corrX {X = X} {X′} w C = record { to = λ bd → to′ (proj₁ bd) (proj₂ bd) ; from = λ bd* → from′ (proj₁ bd*) (proj₂ bd*) }
    where
      to′ : ∀ {b g} → Bd b g → Tk.Keep N b g → Σ Pos λ b* → Σ Tag λ g* → Te.Bd′ N b* g* × I′.Between b b* × I′.Placed b b* × X′ b b* × I′.TagToX X′ g g*
      to′ bd kp with I.BCorrX.to C bd
      ... | b* , g* , bd* , btw , pw , x , I.plain-free =
        b* , g* , (bd* , free→ g* bd* btw kp) , between′ bd bd* btw , placed (CB*.gap bd*) pw , w (CB.gap bd) (CB*.gap bd*) btw pw x , I′.plain-free
      ... | b* , held q* , bd* , btw , pw , x , I.both-held bq pq xq =
        b* , held q* , (bd* , λ F* → kp (fail-from bq F*)) , between′ bd bd* btw , placed (CB*.gap bd*) pw , w (CB.gap bd) (CB*.gap bd*) btw pw x
        , I′.both-held (betweenq bd bd* bq) (placed (held-gap* bd*) pq) (w (held-gap bd) (held-gap* bd*) bq pq xq)

      from′ : ∀ {b* g*} → Bd* b* g* → Te.Keep N b* g* → Σ Pos λ b → Σ Tag λ g → Tk.Bd′ N b g × I′.Between b b* × I′.Placed b b* × X′ b b* × I′.TagFromX X′ g g*
      from′ bd* kp with I.BCorrX.from C bd*
      ... | b , g , bd , btw , pw , x , I.elab-free =
        b , g , (bd , free← g bd btw kp) , between′ bd bd* btw , placed (CB*.gap bd*) pw , w (CB.gap bd) (CB*.gap bd*) btw pw x , I′.elab-free
      ... | b , held q , bd , btw , pw , x , I.both-held bq pq xq =
        b , held q , (bd , λ F → kp (fail-to bq F)) , between′ bd bd* btw , placed (CB*.gap bd*) pw , w (CB.gap bd) (CB*.gap bd*) btw pw x
        , I′.both-held (betweenq bd bd* bq) (placed (held-gap* bd*) pq) (w (held-gap bd) (held-gap* bd*) bq pq xq)
