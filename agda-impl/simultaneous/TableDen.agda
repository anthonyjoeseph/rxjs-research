{-# OPTIONS --guardedness #-}

-- A LISTED STREAM AND ITS DENOTATION: each cut's hots listed exactly off
-- a lawful environment, the subscriptions it admits, and the alignment of
-- two subscriptions over one scope.
module simultaneous.TableDen where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; _⊕_; _∙_; ix; sub)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; EmissionSet; _≼_; DenEnv; enter)
import denotation.EmissionSet as ES
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-snoc; ⊑-snoc⁺; ⊑-inside; Ok; InvAt; GoodEnv; Hots; Lawful; ok-step; W; W⁼; step; timer; join; here;
  inW; real-snoc; plain-ix; shrink; ok-in; _∪ʰ_)
open import denotation.Laws.Cut using (inv-capprox; inv-sub)
open import denotation.Laws using (good-cons)
import denotation.Laws.Connect as Cn
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rejoin)
open import quickcheck.Tabled.Exact using (EnvRel; _∷_)
import quickcheck.Tabled.Exact as Ex
open import quickcheck.Tabled.Exact.Base using (Exactly; sound)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; listC-ok; listC-exact; UncutEnv)
open import simultaneous.ListTR using (tr-at)
open import simultaneous.TableCorr using (OkAt; okAt)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.Horizon using (Tag; module Cuts)
open import simultaneous.HorizonTree using (BdEnv; _∷ᵇ_; bd)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; reader; joinStep)
open import simultaneous.TablePos using (Alike; HotMap; Linked; Tab; _⊕ˡ_; alike-l; alike-r; alike-r*; live)

-- Each cut's hots listed exactly off a lawful environment, so a table's
-- func and flat are its denotation's, read at an admissible subscription.
--
-- Each hot's connect subscribes its body at `dlo` over hot rows `dH`:
-- the scope's, and the hot's own.  The scope's later hots' rows lie in
-- that world (`dnest`), and no position of it leads the hot's
-- boundaries (`dlead`) or its rows (`dfree`).
--
-- DEAD ROUTE: func and flat over an arbitrary aligned environment.  A hot
--   row the alignment exempts may sit in the subscription's world, and the
--   table then lists rows the invariant does not cover.
record DenOf {Γ} (ρ : ℕ → All Tb.Listed Γ) : Set₁ where
  constructor denOf
  field
    den    : ℕ → DenEnv Γ
    den-ex : ∀ N → EnvRel (ρ N) (den N)
    den-ok : ∀ N → GoodEnv (den N)
    dlo    : ∀ {X : Set} → X ∈ Γ → Pos
    dH     : ∀ {X : Set} → X ∈ Γ → Pos → Set
    dbd      : BdEnv Γ
    dsettles : ∀ {X : Set} (i : X ∈ Γ) → Cuts.Settles (λ N → Rows (lookup (ρ N) i)) (dbd i)
    dnest    : ∀ {X : Set} (i : X ∈ Γ) {h} → (Σ ℕ λ N → Hots (den N) h) → dH i h ⊎ W (dH i) (dlo i) h
    dlead    : ∀ {X : Set} (i : X ∈ Γ) {N b g w} → dbd i N b g → W⁼ (dH i) (dlo i) w → ¬ w ⊑ b
    dfree    : ∀ {X : Set} (i : X ∈ Γ) {N h e w} → Rows (lookup (ρ N) i) h e → W⁼ (dH i) (dlo i) w → ¬ w ⊑ h
    dends    : ∀ {X : Set} (i : X ∈ Γ) → Cuts.Ends (λ N → Rows (lookup (ρ N) i)) (dbd i)
    drow     : ∀ {X : Set} (i : X ∈ Γ) {N h e} → Rows (lookup (ρ N) i) h e → Hots (den N) h
    dlist    : ∀ {N h} → Hots (den N) h → Σ Set λ X → Σ (X ∈ Γ) λ i → Σ (Ev X) λ e → Rows (lookup (ρ N) i) h e
open DenOf public

-- More hot rows, the world no smaller.
mutual
  w-mono : ∀ {H H′ : Pos → Set} {p w} → (∀ {h} → H h → H′ h) → W H p w → W H′ p w
  w-mono f (step w l)           = step (w-mono⁼ f w) l
  w-mono f (timer i w lt pl)    = timer i (w-mono⁼ f w) lt pl
  w-mono f (join (inj₁ h) w eh) = join (inj₁ (f h)) (w-mono⁼ f w) eh
  w-mono f (join (inj₂ v) w eh) = join (inj₂ (w-mono f v)) (w-mono⁼ f w) eh

  w-mono⁼ : ∀ {H H′ : Pos → Set} {p w} → (∀ {h} → H h → H′ h) → W⁼ H p w → W⁼ H′ p w
  w-mono⁼ f here    = here
  w-mono⁼ f (inW w) = inW (w-mono f w)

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

-- Fewer hot rows, still admissible.
ok-mono : ∀ {H H′ : Pos → Set} {p} → (∀ {h} → H h → H′ h) → Ok H′ p → Ok H p
ok-mono f (r , dj) = r , λ hh w i → dj (f hh) (w-mono f w) i

-- Every cut's hot rows.
HotsAll : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} → DenOf ρ → Pos → Set
HotsAll D h = Σ ℕ λ N → Hots (den D N) h

-- No hots: nothing listed, nothing to keep.
none : DenOf {[]} (λ _ → All.[])
none = denOf (λ _ → All.[]) (λ _ → Ex.[]) (λ _ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ())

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
Inside : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} → DenOf ρ → Pos → Set
Inside D p = Each (λ i → W⁼ (dH D i) (dlo D i) p)

-- Its family named, for a scope whose `Each` has already unfolded.
inside-by : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {p} → (∀ {X : Set} (i : X ∈ Γ) → W⁼ (dH D i) (dlo D i) p) → Inside D p
inside-by D f = each f

inside-at : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {p} → Inside D p → ∀ {X : Set} (i : X ∈ Γ) → W⁼ (dH D i) (dlo D i) p
inside-at D f i = each-at f i

-- ADMISSIBLE: reachable, and no cut's hot row in its world.  Every cut's
-- at once, because a lane subscribed under a row of one cut is read at
-- every cut, where that row's world may join other cuts' rows.  And in
-- each hot's scope: in its connect's body's world.
Admits : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} → DenOf ρ → Pos → Set
Admits D p = Ok (HotsAll D) p × Inside D p

-- A hot's boundary is led by no position of a world reached from its
-- body's, nor of an admissible reader's.
scope-lead : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {X : Set} (i : X ∈ Γ) {N b g} → dbd D i N b g
           → ∀ {H : Pos → Set} {x w} → (∀ {h} → H h → dH D i h ⊎ W (dH D i) (dlo D i) h) → W⁼ (dH D i) (dlo D i) x → W⁼ H x w → ¬ w ⊑ b
scope-lead D i bd t fx v = dlead D i bd (transfer⁼ t fx v)

reader-lead : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {p} → Admits D p → ∀ {X : Set} (i : X ∈ Γ) {N b g} → dbd D i N b g
            → ∀ {M w} → W⁼ (Hots (den D M)) p w → ¬ w ⊑ b
reader-lead D a i bd {M} v = scope-lead D i bd (λ hh → dnest D i (M , hh)) (each-at (proj₂ a) i) v

-- Nor any hot row.
reader-free : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {p} → Admits D p → ∀ {X : Set} (i : X ∈ Γ) {N h e} → Rows (lookup (ρ N) i) h e
            → ∀ {M w} → W⁼ (Hots (den D M)) p w → ¬ w ⊑ h
reader-free D a i r {M} v = dfree D i r (transfer⁼ (λ hh → dnest D i (M , hh)) (each-at (proj₂ a) i) v)

admits-at : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {p} → Admits D p → ∀ N → Ok (Hots (den D N)) p
admits-at D a N = ok-mono (λ hh → N , hh) (proj₁ a)

admits-step : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {p} → Admits D p → Admits D (p ⊕ [ ix 1 ])
admits-step D {p} (o , fp) = ok-step p o , each (λ i → inW (step (each-at fp i) plain-ix))

admits-ix : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {p} i → Admits D p → Admits D (p ⊕ [ ix i ])
admits-ix D {p} i ((r , dj) , fp) = (real-snoc p plain-ix r , λ hh w ins → dj hh (shrink w) ins) , each (λ j → inW (step (each-at fp j) plain-ix))

-- A table listed at an admissible subscription keeps the invariant.
tab-inv : ∀ {Γ X} N n (o : Obs Timeline Γ X) {ρL : All Tb.Listed Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD → GoodEnv ρD → UncutEnv ρL
        → ∀ q → Ok (Hots ρD) q → InvAt (Hots ρD) q (TR (listC N n o ρL q))
tab-inv N n o ex g u q ok with listC-ok N n o u q
... | L , eq , uL = inv-sub (λ x → sound (listC-exact N n o ex q eq uL) (tr-at eq x)) (inv-capprox N n o _ g q ok)

tab-at : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} → (∀ N → UncutEnv (ρ N)) → (D : DenOf ρ)
       → ∀ {q} → Admits D q → ∀ N → InvAt (Hots (den D N)) q (TR (Tab n o ρ q N))
tab-at n o u D {q} a N = tab-inv (3 + N) n o (den-ex D N) (den-ok D N) (u N) q (admits-at D a N)

-- NO HOT ROW IN A ROW'S WORLD: a row listed at an admissible
-- subscription lies in its world, which holds no hot row in scope.
row-free : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} → (∀ N → UncutEnv (ρ N)) → (D : DenOf ρ)
         → ∀ {q} → Admits D q → ∀ N {y e} → TR (Tab n o ρ q N) y e → ∀ {Y : Set} (i : Y ∈ Γ) {M h e′} → Rows (lookup (ρ M) i) h e′ → ¬ y ⊑ h
row-free n o u D a N x i {M} r le = proj₂ (proj₁ a) (M , drow D i r) (w-mono (λ hh → N , hh) (InvAt.world (tab-at n o u D a N) x)) (⊑-inside le)

-- One event at a position, none under another.
tab-func : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} → (∀ N → UncutEnv (ρ N)) → (D : DenOf ρ)
         → ∀ {q} → Admits D q → ∀ {N y e e′} → TR (Tab n o ρ q N) y e → TR (Tab n o ρ q N) y e′ → e ≡ e′
tab-func n o u D a {N} = InvAt.func (tab-at n o u D a N)

tab-flat : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} → (∀ N → UncutEnv (ρ N)) → (D : DenOf ρ)
         → ∀ {q} → Admits D q → ∀ {N y e l ys e′} → TR (Tab n o ρ q N) y e → TR (Tab n o ρ q N) (y ⊕ (l ∷ ys)) e′ → ⊥
tab-flat n o u D a {N} = InvAt.flat (tab-at n o u D a N)

-- A row of a table listed admissibly: admissible past its plain child.
admits-row : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} (u : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ)
           → ∀ {q} → Admits D q → ∀ {N k e} → TR (Tab n o ρ q N) k e → Admits D (k ⊕ [ ix 1 ])
admits-row n o u D {q} a {N} {k} x =
  ok-step k (ok-in (proj₁ a) (w-mono (λ hh → N , hh) (InvAt.world I x)) (InvAt.real I x)) ,
  each (λ i → inW (step (inW (transfer (λ hh → dnest D i (N , hh)) (each-at (proj₂ a) i) (InvAt.world I x))) plain-ix))
  where I = tab-at n o u D a N

-- A hot of the scope `D`, listed exactly off a lawful emission set: its
-- source subscribed at `hat ⊕ [ ix 1 ]`, its rows in that world, its
-- boundaries led by no position of its body's world.
record HotD {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {X : Set} (t : ℕ → Tb.Listed X) : Set₁ where
  constructor hotD
  field
    hev  : ℕ → EmissionSet X
    hex  : ∀ N p → Exactly (rejoin p (t N)) (enter (ES.hot (hev N)) p)
    hlaw : ∀ N → Lawful (hev N)
    hat  : Pos
    hadm : Admits D hat
    hin  : ∀ N {h e} → hev N h e → W (HotsAll D) (hat ⊕ [ ix 1 ]) h
    hbd      : ℕ → Pos → Tag → Set
    hsettles : Cuts.Settles (λ N → Rows (t N)) hbd
    hlead    : ∀ {N b g w} → hbd N b g → W⁼ (HotsAll D ∪ʰ (λ h e → Σ ℕ λ N → hev N h e)) (hat ⊕ [ ix 0 ]) w → ¬ w ⊑ b
    hends    : Cuts.Ends (λ N → Rows (t N)) hbd
    hrow     : ∀ N {h e} → Rows (t N) h e → hev N h e
    hlist    : ∀ N {h e} → hev N h e → Rows (t N) h e
open HotD public

den-cons : ∀ {Γ X} {t : ℕ → Tb.Listed X} {ρ : ℕ → All Tb.Listed Γ} {D : DenOf ρ} → HotD D t → DenOf (λ N → t N ∷ ρ N)
den-cons {Γ} {X} {t = t} {ρ = ρ} {D} h =
  denOf (λ N → ES.hot (hev h N) ∷ den D N) (λ N → hex h N ∷ den-ex D N) (λ N → good-cons (hlaw h N) (den-ok D N))
    lo′ H′ (hbd h ∷ᵇ dbd D) db dn dl df de dr li
  where
    σ∞ : EmissionSet X
    σ∞ k e = Σ ℕ λ N → hev h N k e

    lo′ : ∀ {Y : Set} → Y ∈ X ∷ Γ → Pos
    lo′ (here refl) = hat h ⊕ [ ix 0 ]
    lo′ (there i)   = dlo D i

    H′ : ∀ {Y : Set} → Y ∈ X ∷ Γ → Pos → Set
    H′ (here refl) = HotsAll D ∪ʰ σ∞
    H′ (there i)   = dH D i

    db : ∀ {Y : Set} (i : Y ∈ _ ∷ _) → Cuts.Settles (λ N → Rows (lookup (t N ∷ ρ N) i)) ((hbd h ∷ᵇ dbd D) i)
    db (here refl) = hsettles h
    db (there i)   = dsettles D i

    dn : ∀ {Y : Set} (i : Y ∈ X ∷ Γ) {k} → (Σ ℕ λ N → Hots (ES.hot (hev h N) ∷ den D N) k) → H′ i k ⊎ W (H′ i) (lo′ i) k
    dn (here refl) (N , inj₁ (e , x)) = inj₁ (inj₁ (e , N , x))
    dn (here refl) (N , inj₂ hh)      = inj₁ (inj₂ (N , hh))
    dn (there i)   (N , inj₁ (e , x)) = inj₂ (transfer (dnest D i) (inW (step (each-at (proj₂ (hadm h)) i) plain-ix)) (hin h N x))
    dn (there i)   (N , inj₂ hh)      = dnest D i (N , hh)

    dl : ∀ {Y : Set} (i : Y ∈ X ∷ Γ) {N b g w} → (hbd h ∷ᵇ dbd D) i N b g → W⁼ (H′ i) (lo′ i) w → ¬ w ⊑ b
    dl (here refl) = hlead h
    dl (there i)   = dlead D i

    df : ∀ {Y : Set} (i : Y ∈ X ∷ Γ) {N k e w} → Rows (lookup (t N ∷ ρ N) i) k e → W⁼ (H′ i) (lo′ i) w → ¬ w ⊑ k
    df (here refl) {N} m w = Cn.Apart.body-leads σ∞ (hat h) (proj₁ (hadm h)) (λ (M , x) → hin h M x) w (inW (hin h N (hrow h N m)))
    df (there i)   = dfree D i

    de : ∀ {Y : Set} (i : Y ∈ X ∷ Γ) → Cuts.Ends (λ N → Rows (lookup (t N ∷ ρ N) i)) ((hbd h ∷ᵇ dbd D) i)
    de (here refl) = hends h
    de (there i)   = dends D i

    dr : ∀ {Y : Set} (i : Y ∈ X ∷ Γ) {N k e} → Rows (lookup (t N ∷ ρ N) i) k e → Hots (ES.hot (hev h N) ∷ den D N) k
    dr (here refl) {N} {e = e} m = inj₁ (e , hrow h N m)
    dr (there i)   m = inj₂ (drow D i m)

    li : ∀ {N k} → Hots (ES.hot (hev h N) ∷ den D N) k → Σ Set λ Y → Σ (Y ∈ X ∷ Γ) λ i → Σ (Ev Y) λ e → Rows (lookup (t N ∷ ρ N) i) k e
    li {N} (inj₁ (e , x)) = X , here refl , e , hlist h N x
    li {N} (inj₂ hh)      = let (Y , i , e , m) = dlist D {N} hh in Y , there i , e , m

-- One hot more, a world no smaller.
admits-wk : ∀ {Γ X} {t : ℕ → Tb.Listed X} {ρ : ℕ → All Tb.Listed Γ} {D : DenOf ρ} (h : HotD D t) {p} → Admits (den-cons h) p → Admits D p
admits-wk h (o , fp) = ok-mono (λ { (N , hh) → N , inj₂ hh }) o , proj₂ fp

------------------------------------------------------------------------
-- The hots in scope

-- Each hot's map onto its elaborated hot, one per cut.
Maps : List Set → Set₁
Maps Γ = ∀ {X} → X ∈ Γ → ℕ → HotMap

-- Two subscriptions cutting every hot in scope alike at a cut.
AlignedAt : ∀ {Γ} → Maps Γ → (ℕ → All Tb.Listed Γ) → ℕ → Pos → Pos → Set₁
AlignedAt {Γ} Ψ ρ N q q* = ∀ {X} (i : X ∈ Γ) → Alike (Ψ i N) (Rows (lookup (ρ N) i)) q q*

-- Every hot in scope related at a cut.
HotsLive : ∀ {Γ} → Maps Γ → ℕ → Set₁
HotsLive {Γ} Ψ N = ∀ {X} (i : X ∈ Γ) → live (Ψ i N)

-- And at every cut a record speaks for.
Aligned : ∀ {Γ} → Maps Γ → (ℕ → All Tb.Listed Γ) → (ℕ → Set) → Pos → Pos → Set₁
Aligned {Γ} Ψ ρ Sp q q* = ∀ {X} (i : X ∈ Γ) N ⦃ _ : OkAt Sp N ⦄ → Alike (Ψ i N) (Rows (lookup (ρ N) i)) q q*

-- Aligned at one cut, a record speaking for that cut alone.
at-only : ∀ {Γ} {Ψ : Maps Γ} {ρ N q q*} → AlignedAt Ψ ρ N q q* → Aligned Ψ ρ (_≡ N) q q*
at-only al i _ ⦃ okAt refl ⦄ = al i

aligned-r* : ∀ {Γ} {Ψ : Maps Γ} {ρ Sp q q*} → Aligned Ψ ρ Sp q q* → ∀ ys → Aligned Ψ ρ Sp q (q* ⊕ˡ ys)
aligned-r* al ys i N = alike-r* (al i N) ys

aligned-⊕ : ∀ {Γ} {Ψ : Maps Γ} {ρ Sp q q*} → Aligned Ψ ρ Sp q q* → ∀ l l* → (∀ {v} → ¬ l ≡ sub v) → Aligned Ψ ρ Sp (q ⊕ [ l ]) (q* ⊕ [ l* ])
aligned-⊕ al l l* nl i N = alike-r (alike-l (al i N) l (λ _ _ e → nl e)) l*

alignedAt-⊕ : ∀ {Γ} {Ψ : Maps Γ} {ρ N q q*} → AlignedAt Ψ ρ N q q* → ∀ l l* → (∀ {v} → ¬ l ≡ sub v) → AlignedAt Ψ ρ N (q ⊕ [ l ]) (q* ⊕ [ l* ])
alignedAt-⊕ al l l* nl i = alike-r (alike-l (al i) l (λ _ _ e → nl e)) l*

alignedAt-r* : ∀ {Γ} {Ψ : Maps Γ} {ρ N q q*} → AlignedAt Ψ ρ N q q* → ∀ ys → AlignedAt Ψ ρ N q (q* ⊕ˡ ys)
alignedAt-r* al ys i = alike-r* (al i) ys

-- A pair stepping alike: a row linked to its image, a placement at or
-- before the image linked to its row.  Position order is tick first:
-- untied, a pair at ticks 10 and 20 past a cold's subscription would be
-- fair to the cold, whose row at tick 15 lies after the one and before
-- the other.
Tied : Bool → Pos → Pos → Set
Tied true  u u* = Linked u u*
Tied false u u* = Σ Pos λ v* → Linked u v* × u* ≼ v*
