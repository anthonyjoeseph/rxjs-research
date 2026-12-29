{-# OPTIONS --safe --guardedness #-}

-- A LISTED STREAM AND ITS DENOTATION: a cut's hots listed exactly off
-- a lawful environment, the subscriptions it admits, and the alignment of
-- two subscriptions over one scope.
module simultaneous.TableDen where

open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (_+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; _⊕_; _∙_; ix; sub)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; EmissionSet; DenEnv; enter)
import denotation.EmissionSet as ES
open import denotation.Laws using (inv-cons)
open import denotation.Laws.Worlds using (InvEnv; _⊑_; ⊑-refl; ⊑-trans; ⊑-snoc; ⊑-snoc⁺; ⊑-inside; Ok; InvAt; Hots; Lawful; ok-step; W; W⁼; step; timer; join; here; inW; real-snoc; plain-ix; shrink; ok-in; _∪ʰ_)
open import denotation.Laws.Cut using (inv-capprox; inv-sub)
import denotation.Laws.Connect as Cn
open import quickcheck.Tabled using (Table; rejoin)
open import quickcheck.Tabled.Exact using (EnvRel; _∷_)
import quickcheck.Tabled.Exact as Ex
open import quickcheck.Tabled.Exact.Base using (Exact; sound)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; listC-exact)
open import denotation.Laws.Ticks using (ok-mono)
open import simultaneous.TableKit using (TR)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; reader; joinStep)
open import simultaneous.TablePos using (Alike; HotMap; _⊕ˡ_; alike-l; alike-r; alike-r*)
open import simultaneous.Budget using (Tab; defers; leaves)

-- Each cut's hots listed exactly off a lawful environment, so a table's
-- func and flat are its denotation's, read at an admissible subscription.
--
-- Each hot's connect subscribes its body at `dlo` over hot rows `dH`:
-- the scope's, and the hot's own.  The scope's later hots' rows lie in
-- that world (`dnest`), and no position of it leads the hot's rows
-- (`dfree`).
--
-- DEAD ROUTE: func and flat over an arbitrary aligned environment.  A hot
--   row the alignment exempts may sit in the subscription's world, and the
--   table then lists rows the invariant does not cover.
record DenOf {Γ} (ρ : All Table Γ) : Set₁ where
  constructor denOf
  field
    den    : DenEnv Γ
    den-ex : EnvRel ρ den
    den-ok : InvEnv (Hots den) den
    dlo    : ∀ {X : Set} → X ∈ Γ → Pos
    dH     : ∀ {X : Set} → X ∈ Γ → Pos → Set
    dnest    : ∀ {X : Set} (i : X ∈ Γ) {h} → Hots den h → dH i h ⊎ W (dH i) (dlo i) h
    dfree    : ∀ {X : Set} (i : X ∈ Γ) {h e w} → TR (lookup ρ i) h e → W⁼ (dH i) (dlo i) w → ¬ w ⊑ h
    drow     : ∀ {X : Set} (i : X ∈ Γ) {h e} → TR (lookup ρ i) h e → Hots den h
    dlist    : ∀ {h} → Hots den h → Σ Set λ X → Σ (X ∈ Γ) λ i → Σ (Ev X) λ e → TR (lookup ρ i) h e
open DenOf public

-- A world reached from one whose hot rows lie in another's lies in it.
mutual
  transfer : ∀ {H H′ : Pos → Set} {f x w} → (∀ {h} → H h → H′ h ⊎ W H′ f h) → W⁼ H′ f x → W H x w → W H′ f w
  transfer t fx (step w l)           = step (transfer⁼ t fx w) l
  transfer t fx (timer i w lt pl)    = timer i (transfer⁼ t fx w) lt pl
  transfer t fx (join (inj₁ h) w eh) = join (t h) (transfer⁼ t fx w) eh
  transfer t fx (join (inj₂ v) w eh) = join (inj₂ (transfer t fx v)) (transfer⁼ t fx w) eh

  transfer⁼ : ∀ {H H′ : Pos → Set} {f x w} → (∀ {h} → H h → H′ h ⊎ W H′ f h) → W⁼ H′ f x → W⁼ H x w → W⁼ H′ f w
  transfer⁼ t fx here    = fx
  transfer⁼ t fx (inW w) = inW (transfer t fx w)

-- A timer's first position is led by itself alone.
fire-lead : ∀ {p i} → p ⊑ (i ∙ []) → p ≡ (i ∙ [])
fire-lead {i ∙ []}      (_ , refl) = refl
fire-lead {i ∙ (_ ∷ _)} (_ , ())

-- A POSITION LEADING ONE OF A WORLD: past the world's subscription, in
-- the world, or leading a hot row the world joined.
mutual
  under-w : ∀ {H : Pos → Set} {f p k} → W⁼ H f k → p ⊑ k → f ⊑ k ⊎ W⁼ H f p ⊎ (Σ Pos λ h → Σ Pos λ e → H h × p ⊑ h × (h ⊕ [ sub e ]) ⊑ k)
  under-w {f = f} here _ = inj₁ (⊑-refl f)
  under-w (inW w) u      = under-w′ w u

  under-w′ : ∀ {H : Pos → Set} {f p k} → W H f k → p ⊑ k → f ⊑ k ⊎ W⁼ H f p ⊎ (Σ Pos λ h → Σ Pos λ e → H h × p ⊑ h × (h ⊕ [ sub e ]) ⊑ k)
  under-w′ (step {x = x} {l} w pl) u with ⊑-snoc x u
  ... | inj₂ refl = inj₂ (inj₁ (inW (step w pl)))
  ... | inj₁ v with under-w w v
  ...   | inj₁ fx                           = inj₁ (⊑-trans fx (⊑-snoc⁺ x))
  ...   | inj₂ (inj₁ wp)                    = inj₂ (inj₁ wp)
  ...   | inj₂ (inj₂ (h , e , hh , ph , q)) = inj₂ (inj₂ (h , e , hh , ph , ⊑-trans q (⊑-snoc⁺ x)))
  under-w′ (timer t w lt pl) u with fire-lead u
  ... | refl = inj₂ (inj₁ (inW (timer t w lt pl)))
  under-w′ (join {h = h} {e} hw w eh) u with ⊑-snoc h u
  ... | inj₂ refl = inj₂ (inj₁ (inW (join hw w eh)))
  ... | inj₁ v with hw
  ...   | inj₁ hh = inj₂ (inj₂ (h , e , hh , v , ⊑-refl _))
  ...   | inj₂ w′ with under-w′ w′ v
  ...     | inj₁ fx                              = inj₁ (⊑-trans fx (⊑-snoc⁺ h))
  ...     | inj₂ (inj₁ wp)                       = inj₂ (inj₁ wp)
  ...     | inj₂ (inj₂ (h′ , e′ , hh , ph , q)) = inj₂ (inj₂ (h′ , e′ , hh , ph , ⊑-trans q (⊑-snoc⁺ h)))

-- No hots: nothing listed, nothing to keep.
none : DenOf {[]} All.[]
none = denOf All.[] Ex.[] (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ())

-- One fact per scope entry, by recursion: a product indexed over `Set`
-- would not be small.
Each : ∀ {Γ : List Set} → (∀ {X : Set} → X ∈ Γ → Set) → Set
Each {[]}    P = ⊤
Each {_ ∷ Γ} P = P (here refl) × Each {Γ} (λ i → P (there i))

each-at : ∀ {Γ : List Set} {P : ∀ {X : Set} → X ∈ Γ → Set} → Each P → ∀ {X : Set} (i : X ∈ Γ) → P i
each-at {_ ∷ Γ} (x , _)  (here refl) = x
each-at {_ ∷ Γ} (_ , xs) (there i)   = each-at xs i

each : ∀ {Γ : List Set} {P : ∀ {X : Set} → X ∈ Γ → Set} → (∀ {X : Set} (i : X ∈ Γ) → P i) → Each P
each {[]}    f = tt
each {_ ∷ Γ} f = f (here refl) , each (λ i → f (there i))

-- In the world of each hot's body.
Inside : ∀ {Γ} {ρ : All Table Γ} → DenOf ρ → Pos → Set
Inside D p = Each (λ i → W⁼ (dH D i) (dlo D i) p)

-- Its family named, for a scope whose `Each` has already unfolded.
inside-by : ∀ {Γ} {ρ : All Table Γ} (D : DenOf ρ) {p} → (∀ {X : Set} (i : X ∈ Γ) → W⁼ (dH D i) (dlo D i) p) → Inside D p
inside-by D f = each f

inside-at : ∀ {Γ} {ρ : All Table Γ} (D : DenOf ρ) {p} → Inside D p → ∀ {X : Set} (i : X ∈ Γ) → W⁼ (dH D i) (dlo D i) p
inside-at D f i = each-at f i

-- ADMISSIBLE: reachable, no hot row in its world, and in each hot's
-- scope: in its connect's body's world.
Admits : ∀ {Γ} {ρ : All Table Γ} → DenOf ρ → Pos → Set
Admits D p = Ok (Hots (den D)) p × Inside D p

admits-step : ∀ {Γ} {ρ : All Table Γ} (D : DenOf ρ) {p} → Admits D p → Admits D (p ⊕ [ ix 1 ])
admits-step D {p} (o , fp) = ok-step p o , each (λ i → inW (step (each-at fp i) plain-ix))

admits-ix : ∀ {Γ} {ρ : All Table Γ} (D : DenOf ρ) {p} i → Admits D p → Admits D (p ⊕ [ ix i ])
admits-ix D {p} i ((r , dj) , fp) = (real-snoc p plain-ix r , λ hh w ins → dj hh (shrink w) ins) , each (λ j → inW (step (each-at fp j) plain-ix))

-- A table listed at an admissible subscription keeps the invariant.
tab-inv : ∀ {Γ X} N n (o : Obs Timeline Γ X) {ρL : All Table Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD → InvEnv (Hots ρD) ρD
        → ∀ q → Ok (Hots ρD) q → InvAt (Hots ρD) q (TR (listC N n o ρL q))
tab-inv N n o ex g q ok = inv-sub (sound (listC-exact N n o ex q)) (inv-capprox N n o _ g q ok)

tab-at : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : All Table Γ} → (D : DenOf ρ)
       → ∀ {q} → Admits D q → InvAt (Hots (den D)) q (TR (Tab n o ρ q))
tab-at n o D {q} a = tab-inv (3 + leaves n) (defers n) o (den-ex D) (den-ok D) q (proj₁ a)

-- NO HOT ROW IN A ROW'S WORLD: a row listed at an admissible
-- subscription lies in its world, which holds no hot row in scope.
row-free : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : All Table Γ} → (D : DenOf ρ)
         → ∀ {q} → Admits D q → ∀ {y e} → TR (Tab n o ρ q) y e → ∀ {Y : Set} (i : Y ∈ Γ) {h e′} → TR (lookup ρ i) h e′ → ¬ y ⊑ h
row-free n o D a x i r le = proj₂ (proj₁ a) (drow D i r) (InvAt.world (tab-at n o D a) x) (⊑-inside le)

-- One event at a position, none under another.
tab-func : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : All Table Γ} → (D : DenOf ρ)
         → ∀ {q} → Admits D q → ∀ {y e e′} → TR (Tab n o ρ q) y e → TR (Tab n o ρ q) y e′ → e ≡ e′
tab-func n o D a = InvAt.func (tab-at n o D a)

tab-flat : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : All Table Γ} → (D : DenOf ρ)
         → ∀ {q} → Admits D q → ∀ {y e l ys e′} → TR (Tab n o ρ q) y e → TR (Tab n o ρ q) (y ⊕ (l ∷ ys)) e′ → ⊥
tab-flat n o D a = InvAt.flat (tab-at n o D a)

-- A row of a table listed admissibly: admissible past its plain child.
admits-row : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : All Table Γ} (D : DenOf ρ)
           → ∀ {q} → Admits D q → ∀ {k e} → TR (Tab n o ρ q) k e → Admits D (k ⊕ [ ix 1 ])
admits-row n o D {q} a {k} x =
  ok-step k (ok-in (proj₁ a) (InvAt.world I x) (InvAt.real I x)) ,
  each (λ i → inW (step (inW (transfer (λ hh → dnest D i hh) (each-at (proj₂ a) i) (InvAt.world I x))) plain-ix))
  where I = tab-at n o D a

-- A hot of the scope `D`, listed exactly off a lawful emission set: its
-- source subscribed at `hat ⊕ [ ix 1 ]`, its rows in that world.
record HotD {Γ} {ρ : All Table Γ} (D : DenOf ρ) {X : Set} (t : Table X) : Set₁ where
  constructor hotD
  field
    hev  : EmissionSet X
    hex  : ∀ p → Exact (rejoin p t) (enter (ES.hot hev) p)
    hlaw : Lawful hev
    hat  : Pos
    hadm : Admits D hat
    hin  : ∀ {h e} → hev h e → W (Hots (den D)) (hat ⊕ [ ix 1 ]) h
    hrow     : ∀ {h e} → TR t h e → hev h e
    hlist    : ∀ {h e} → hev h e → TR t h e
open HotD public

den-cons : ∀ {Γ X} {t : Table X} {ρ : All Table Γ} {D : DenOf ρ} → HotD D t → DenOf (t ∷ ρ)
den-cons {Γ} {X} {t = t} {ρ = ρ} {D} h =
  denOf (ES.hot (hev h) ∷ den D) (hex h ∷ den-ex D) (inv-cons (hlaw h) (den-ok D))
    lo′ H′ dn df dr li
  where
    lo′ : ∀ {Y : Set} → Y ∈ X ∷ Γ → Pos
    lo′ (here refl) = hat h ⊕ [ ix 0 ]
    lo′ (there i)   = dlo D i

    H′ : ∀ {Y : Set} → Y ∈ X ∷ Γ → Pos → Set
    H′ (here refl) = Hots (den D) ∪ʰ hev h
    H′ (there i)   = dH D i

    dn : ∀ {Y : Set} (i : Y ∈ X ∷ Γ) {k} → Hots (ES.hot (hev h) ∷ den D) k → H′ i k ⊎ W (H′ i) (lo′ i) k
    dn (here refl) hh             = inj₁ hh
    dn (there i)   (inj₁ (e , x)) = inj₂ (transfer (dnest D i) (inW (step (each-at (proj₂ (hadm h)) i) plain-ix)) (hin h x))
    dn (there i)   (inj₂ hh)      = dnest D i hh

    df : ∀ {Y : Set} (i : Y ∈ X ∷ Γ) {k e w} → TR (lookup (t ∷ ρ) i) k e → W⁼ (H′ i) (lo′ i) w → ¬ w ⊑ k
    df (here refl) m w = Cn.Apart.body-leads (hev h) (hat h) (proj₁ (hadm h)) (hin h) w (inW (hin h (hrow h m)))
    df (there i)   = dfree D i

    dr : ∀ {Y : Set} (i : Y ∈ X ∷ Γ) {k e} → TR (lookup (t ∷ ρ) i) k e → Hots (ES.hot (hev h) ∷ den D) k
    dr (here refl) {e = e} m = inj₁ (e , hrow h m)
    dr (there i)   m = inj₂ (drow D i m)

    li : ∀ {k} → Hots (ES.hot (hev h) ∷ den D) k → Σ Set λ Y → Σ (Y ∈ X ∷ Γ) λ i → Σ (Ev Y) λ e → TR (lookup (t ∷ ρ) i) k e
    li (inj₁ (e , x)) = X , here refl , e , hlist h x
    li (inj₂ hh)      = let (Y , i , e , m) = dlist D hh in Y , there i , e , m

-- One hot more, a world no smaller.
admits-wk : ∀ {Γ X} {t : Table X} {ρ : All Table Γ} {D : DenOf ρ} (h : HotD D t) {p} → Admits (den-cons h) p → Admits D p
admits-wk h (o , fp) = ok-mono inj₂ o , proj₂ fp

------------------------------------------------------------------------
-- The hots in scope

-- Each hot's map onto its elaborated hot.
Maps : List Set → Set₁
Maps Γ = ∀ {X} → X ∈ Γ → HotMap

-- Two subscriptions cutting every hot in scope alike.
Aligned : ∀ {Γ} → Maps Γ → All Table Γ → Pos → Pos → Set₁
Aligned {Γ} Ψ ρ q q* = ∀ {X} (i : X ∈ Γ) → Alike (Ψ i) (TR (lookup ρ i)) q q*

aligned-r* : ∀ {Γ} {Ψ : Maps Γ} {ρ q q*} → Aligned Ψ ρ q q* → ∀ ys → Aligned Ψ ρ q (q* ⊕ˡ ys)
aligned-r* al ys i = alike-r* (al i) ys

aligned-⊕ : ∀ {Γ} {Ψ : Maps Γ} {ρ q q*} → Aligned Ψ ρ q q* → ∀ l l* → (∀ {v} → ¬ l ≡ sub v) → Aligned Ψ ρ (q ⊕ [ l ]) (q* ⊕ [ l* ])
aligned-⊕ al l l* nl i = alike-r (alike-l (al i) l (λ _ _ e → nl e)) l*
