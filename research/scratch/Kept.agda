{-# OPTIONS --safe --guardedness #-}

-- TWO CUTS HANG ALIKE, WITH NO BOUNDARY MATCHED TO ANOTHER.  Unsubscribe
-- a cut at `f`: what still hangs is each boundary whose hold is at or
-- before `f`.  `Kept H f u` says none of it hangs at or before `u`.  Two
-- programs hang alike over a class of matching moments when, at every two
-- of them, the one is clear where the other is (`Alike`).
--
-- The statement reads the same from either side, so each former is proven
-- one way (`Half`) and the other is its two sides swapped.
module scratch.Kept where

open import Data.Bool using (Bool; T; not)
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; [_])
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import denotation.Position using (Pos; root; inside; ix; _⊕_)
open import denotation.EmissionSet using (EmissionSet; out; end; _≺_; _≼_; module TakeWhile)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≺→≼; ≼-refl; ≼-or-≻; ≼-split; ≼-≺-≺; ≺-≼-≺; ≼-trans)
open import simultaneous.Horizon using (Tag; free; held; hold; not-T; module TakeBd; module ConnBd)
open import simultaneous.HorizonCorr using (module Inter)
open import simultaneous.HorizonJoin using (module JoinBd)
open import simultaneous.HotTag using (HotW; burstH; keepH)

Hangs : Set₁
Hangs = Pos → Tag → Set

-- Matching moments of the two programs.
Pairs : Set₁
Pairs = Pos → Pos → Set

Kept : Hangs → Pos → Pos → Set
Kept H f u = ∀ {b g} → H b g → hold g b ≼ f → u ≺ b

Half : Pairs → Hangs → Hangs → Set
Half C H H* = ∀ {f f* u u*} → C f f* → C u u* → Kept H f u → Kept H* f* u*

swap : Pairs → Pairs
swap C z* z = C z z*

record Alike (C : Pairs) (H H* : Hangs) : Set where
  constructor alike
  field
    there : Half C H H*
    back  : Half (swap C) H* H
open Alike

-- Matching moments never cross; two may meet on one side alone, as a row
-- put on a later one's image does.
Uncrossed : Pairs → Set
Uncrossed C = ∀ {c c* d d*} → C c c* → C d d* → (c ≺ d → c* ≼ d*) × (c* ≺ d* → c ≼ d)

uncrossed-swap : ∀ {C} → Uncrossed C → Uncrossed (swap C)
uncrossed-swap U c d = proj₂ (U c d) , proj₁ (U c d)

-- CLEAR AT A MOMENT is clear at its match: what a row's settling asks.
clear : ∀ {C H H*} → (∀ {b g} → H b g → hold g b ≼ b) → (∀ {b g} → H* b g → hold g b ≼ b) → Half C H H*
      → ∀ {u u*} → C u u* → (∀ {b g} → H b g → u ≺ b) → ∀ {b g} → H* b g → u* ≺ b
clear h h* A {u} {u*} c cl {b} {g} x with ≼-or-≻ b u*
... | inj₂ lt = lt
... | inj₁ le = A c c (λ y _ → cl y) x (≼-trans {hold g b} {b} {u*} (h* x) le)

-- THE EARLIER OF TWO MATCHING MOMENTS, on both sides.
module _ {C : Pairs} (U : Uncrossed C) where
  record Min (c c* d d* : Pos) : Set where
    constructor min
    field
      {m m*} : Pos
      in-c : C m m*
      to   : ∀ {x} → x ≼ m → x ≼ c × x ≼ d
      from : ∀ {x} → x ≼ c* → x ≼ d* → x ≼ m*

  earlier : ∀ {c c* d d*} → C c c* → C d d* → Min c c* d d*
  earlier {c} {c*} {d} {d*} cc cd with ≼-or-≻ c d
  ... | inj₂ dc = min cd (λ {x} xd → ≼-trans {x} {d} {c} xd (≺→≼ {d} {c} dc) , xd) (λ _ xd → xd)
  ... | inj₁ le with ≼-split {c} {d} le
  ...   | inj₁ lt   = min cc (λ {x} xc → xc , ≼-trans {x} {c} {d} xc le) (λ xc _ → xc)
  ...   | inj₂ refl = min cc (λ xc → xc , xc) (λ xc _ → xc)

------------------------------------------------------------------------
-- A leaf

-- One boundary, ordered against every moment as its match is.
leaf : ∀ {C : Pairs} {b b*} → (∀ {c c*} → C c c* → (b* ≼ c* → b ≼ c) × (c ≺ b → c* ≺ b*))
     → Half C (λ z g → g ≡ free × z ≡ b) (λ z g → g ≡ free × z ≡ b*)
leaf o cf cu cl (refl , refl) le = proj₂ (o cu) (cl (refl , refl) (proj₁ (o cf) le))

------------------------------------------------------------------------
-- A take: its source's, unsubscribed at the first failing value too

module Take {A X : Set} (incl : Bool) (keep : A → Bool) (keep* : X → Bool)
  (c : ℕ → EmissionSet A) (d : ℕ → EmissionSet X) (Bd Bd* : ℕ → Pos → Tag → Set) (N : ℕ) (C : Pairs)
  (h : ∀ {b g} → Bd N b g → hold g b ≼ b) where

  module P = TakeBd incl keep c Bd
  module Q = TakeBd incl keep* d Bd*

  -- Each position is before every failing value or past the first, whose
  -- match fails and is a moment.
  First : Pos → Set
  First f = ¬ P.Fl N f ⊎ (Σ Pos λ v → Σ Pos λ v* → v ≺ f × ¬ P.Fl N v × C v v* × (∀ {z} → v* ≺ z → Q.Fl N z))

  kept : ∀ {b} g → Bd N b g → ¬ P.Fl N (hold g b) → P.Bd′ N b g
  kept free     bd nF = bd , nF
  kept (held q) bd nF = bd , nF

  unfailed : ∀ {b} g → Q.Bd′ N b g → Bd* N b g × ¬ Q.Fl N (hold g b)
  unfailed free     x = x
  unfailed (held q) x = x

  fl-up : ∀ {z w} → z ≼ w → P.Fl N z → P.Fl N w
  fl-up {z} {w} zw (q , a , x , nk , qz) = q , a , x , nk , ≺-≼-≺ {q} {z} {w} qz zw

  take : (∀ f → First f) → Half C (Bd N) (Bd* N) → Half C (P.Bd′ N) (Q.Bd′ N)
  take first A {f} {f*} {u} {u*} cf cu cl {b*} {g*} x le with first f | unfailed g* x
  ... | inj₁ nF | y , _ = A cf cu (λ {b} {g} bd hf → cl (kept g bd (λ F → nF (fl-up {hold g b} {f} hf F))) hf) y le
  ... | inj₂ (v , v* , vf , nv , cv , past) | y , nk =
    A cv cu (λ {b} {g} bd hv → cl (kept g bd (λ F → nv (fl-up {hold g b} {v} hv F))) (≼-trans {hold g b} {v} {f} hv (≺→≼ {v} {f} vf))) y before
    where
      before : hold g* b* ≼ v*
      before lt = nk (past lt)

------------------------------------------------------------------------
-- A burst: its own boundaries again, held by the subscription

module Burst (C : Pairs) (U : Uncrossed C) (p p* r r* t t* : Pos) (B B* : Hangs)
  (h* : ∀ {b g} → B* b g → hold g b ≼ b)
  (ct : C t t*)
  (at-t : ∀ {b g} → B b g → b ≼ t → T (inside r b) ⊎ b ≺ p)
  (in-t : ∀ {b} → T (inside r* b) → b ≼ t*)
  where

  -- What hangs in the source up to the burst's end, seen by a reader that
  -- holds the burst itself, and what hung before the subscription.
  burst : Half C B B* → ∀ {u u*} → C u u* → (∀ {b g} → B b g → T (inside r b) → u ≺ b) → (∀ {b g} → B b g → b ≺ p → u ≺ b)
        → ∀ {b g} → B* b g → T (inside r* b) → u* ≺ b
  burst A {u} {u*} cu cb ce {b*} {g*} x ins with ≼-or-≻ b* u*
  ... | inj₂ lt = lt
  ... | inj₁ le with earlier U {t} {t*} {u} {u*} ct cu
  ...   | min {m} {m*} cm to from = ⊥-elim (bm (A cm cm cl x (≼-trans {hold g* b*} {b*} {m*} (h* x) bm)))
    where
      bm : b* ≼ m*
      bm = from {b*} (in-t ins) le

      cl : Kept B m m
      cl {b} {g} y _ with ≼-or-≻ b m
      ... | inj₂ lt = lt
      ... | inj₁ bm′ with to {b} bm′
      ...   | bt , bu with at-t y bt
      ...     | inj₁ i  = ⊥-elim (bu (cb y i))
      ...     | inj₂ bp = ⊥-elim (bu (ce y bp))

  -- A HOT'S BOUNDARIES hang alike where its source's do.
  hot : (∀ {b g} → B b g → hold g b ≼ b) → (∀ {f f*} → C f f* → r* ≼ f* → r ≼ f) → p ≼ r
      → Half C B B* → Half C (HotW r (λ _ → B) 0) (HotW r* (λ _ → B*) 0)
  hot h at-r pr A cf cu cl (keepH x) le = A cf cu (λ y → cl (keepH y)) x le
  hot h at-r pr A {f} cf cu cl (burstH x ins) le =
    burst A cu (λ y i → cl (burstH y i) (at-r cf le))
      (λ {b} {g} y bp → cl (keepH y) (≼-trans {hold g b} {b} {f} (h y) (≺→≼ {b} {f} (≺-≼-≺ {b} {p} {f} bp (≼-trans {p} {r} {f} pr (at-r cf le)))))) x ins

------------------------------------------------------------------------
-- A connect: its body's; its source's, unsubscribed at the body's end
-- too; and the burst, held by the connect

module Conn {A B A* B* : Set} (p p* : Pos)
  (σ : ℕ → EmissionSet A) (β : ℕ → EmissionSet B) (σ* : ℕ → EmissionSet A*) (β* : ℕ → EmissionSet B*)
  (Bdσ Bdβ Bdσ* Bdβ* : ℕ → Pos → Tag → Set) (N : ℕ) (C : Pairs) (U : Uncrossed C) where

  module P = ConnBd p σ β Bdσ Bdβ
  module Q = ConnBd p* σ* β* Bdσ* Bdβ*

  -- What a side owes of its own cut.
  record Own : Set where
    field
      h      : ∀ {b g} → Bdσ N b g → hold g b ≼ b
      σ-held : ∀ {b g} → Bdσ N b g → T (inside P.r b) → P.r ≼ hold g b
      gap    : ∀ {b g c} → Bdσ N b g → β N c end → ¬ c ≡ hold g b
      β-past : ∀ {c} → β N c end → p ≺ c

  -- And what the moments do: the body's end is one, and so is a position
  -- the burst lies before.
  record Meets : Set where
    field
      at-p : ∀ {f f*} → C f f* → p* ≼ f* → p ≼ f
      ends : (∀ {c} → ¬ β N c end) ⊎ (Σ Pos λ c → Σ Pos λ c* → C c c* × β* N c* end × (∀ {d} → β N d end → d ≡ c))
      {t t*} : Pos
      ct   : C t t*
      at-t : ∀ {b g} → Bdσ N b g → b ≼ t → T (inside P.r b) ⊎ b ≺ p
      in-t : ∀ {b} → T (inside Q.r b) → b ≼ t*

  module _ (O : Own) (h* : ∀ {b g} → Bdσ* N b g → hold g b ≼ b) (M : Meets) where
    open Own O
    open Meets M

    p-r : p ≼ P.r
    p-r = ≺→≼ {p} {P.r} (≺-ext p [])

    -- A source boundary held at or before `f` while the body is alive is
    -- the connect's, held at or before `f`.
    keeps : ∀ {f b} g → Bdσ N b g → hold g b ≼ f → P.Al N (hold g b) → Σ Tag λ g′ → P.CBd N b g′ × hold g′ b ≼ f
    keeps {f} {b} g bd le al with T? (inside P.r b)
    keeps {f} {b} g bd le al | yes i = held p , P.burstB bd i , ≼-trans {p} {hold g b} {f} (≼-trans {p} {P.r} {hold g b} p-r (σ-held bd i)) le
    keeps free     bd le al | no n = free , P.echoB bd (not-T n) al , le
    keeps (held q) bd le al | no n = held q , P.keptB bd (not-T n) al , le

    past-burst : Half C (Bdσ N) (Bdσ* N) → ∀ {f f* u u*} → C f f* → C u u* → Kept (P.CBd N) f u
               → ∀ {b g} → Bdσ* N b g → Q.Al N (hold g b) → hold g b ≼ f* → u* ≺ b
    past-burst A {f} {f*} {u} {u*} cf cu cl {b*} {g*} x al* le with ends
    ... | inj₁ none = A cf cu (λ {b} {g} bd hf → let (_ , y , le′) = keeps {f} {b} g bd hf (λ e → ⊥-elim (none e)) in cl y le′) x le
    ... | inj₂ (c , c* , cc , e* , only) with earlier U {f} {f*} {c} {c*} cf cc
    ...   | min {m} cm to from = A cm cu
      (λ {b} {g} bd hm → let (hf , hc) = to {hold g b} hm
                             (_ , y , le′) = keeps {f} {b} g bd hf (λ {d} e → alive {hold g b} {d} hc (only e) (gap bd e)) in cl y le′)
      x (from {hold g* b*} le (≺→≼ {hold g* b*} {c*} (al* e*)))
      where
        alive : ∀ {q d} → q ≼ c → d ≡ c → ¬ d ≡ q → q ≺ d
        alive {q} qc refl ne with ≼-split {q} {c} qc
        ... | inj₁ lt   = lt
        ... | inj₂ refl = ⊥-elim (ne refl)

    conn : Half C (Bdσ N) (Bdσ* N) → Half C (Bdβ N) (Bdβ* N) → Half C (P.CBd N) (Q.CBd N)
    conn Aσ Aβ cf cu cl (Q.bodyB x)      le = Aβ cf cu (λ y → cl (P.bodyB y)) x le
    conn Aσ Aβ cf cu cl (Q.echoB x _ al) le = past-burst Aσ cf cu cl x al le
    conn Aσ Aβ cf cu cl (Q.keptB x _ al) le = past-burst Aσ cf cu cl x al le
    conn Aσ Aβ {f} cf cu cl (Q.burstB x i) le =
      Burst.burst C U p p* P.r Q.r t t* (Bdσ N) (Bdσ* N) h* ct at-t in-t Aσ cu (λ y j → cl (P.burstB y j) pf) early x i
      where
        pf : p ≼ f
        pf = at-p cf le

        early : ∀ {b g} → Bdσ N b g → b ≺ p → _
        early {b} {g} bd bp = cl y (≼-trans {hold g′ b} {hold g b} {f} le′ (≺→≼ {hold g b} {f} (≺-≼-≺ {hold g b} {p} {f} hp pf)))
          where
            hp : hold g b ≺ p
            hp = ≼-≺-≺ {hold g b} {b} {p} (h bd) bp
            k = keeps {hold g b} g bd (≼-refl {hold g b}) (λ {c} e → ≺-trans {hold g b} {p} {c} hp (β-past e))
            g′ = proj₁ k
            y = proj₁ (proj₂ k)
            le′ = proj₂ (proj₂ k)

------------------------------------------------------------------------
-- A join: its outer's, and each lane's, unsubscribed at its cut too

module Join {A X : Set} (o : EmissionSet A) (o* : EmissionSet X) (Runs Runs* : Pos → Set) (Cut Cut* : Pos → Pos → Set)
  (Bdo Bdo* : Hangs) (L : Pos → A → Hangs) (L* : Pos → X → Hangs) (C : Pairs) (U : Uncrossed C) where

  module P = JoinBd o Runs Cut Bdo L
  module Q = JoinBd o* Runs* Cut* Bdo* L*

  -- Where a lane is cut: nowhere, or past a moment.
  Until : Pos → Pos → Set
  Until q q* = (∀ z → ¬ Cut q z) ⊎ (Σ Pos λ v → Σ Pos λ v* → C v v* × (∀ {z} → z ≼ v → ¬ Cut q z) × (∀ {z} → ¬ Cut* q* z → z ≼ v*))

  Lanes : Set
  Lanes = ∀ {q* x} → o* q* (out x) → Runs* q* → (∀ {b g} → ¬ L* q* x b g) ⊎ (Σ Pos λ q → Σ A λ a → o q (out a) × Runs q × Until q q* × Half C (L q a) (L* q* x))

  lane : ∀ {q a b} g → o q (out a) → Runs q → L q a b g → ¬ Cut q (hold g b) → P.JBd b g
  lane free     = P.laneB
  lane (held _) = P.laneH

  join : Half C Bdo Bdo* → Lanes → Half C P.JBd Q.JBd
  join Ao ls {f} {f*} {u} {u*} cf cu cl = go
    where
      at : ∀ {q* x b g} → o* q* (out x) → Runs* q* → L* q* x b g → ¬ Cut* q* (hold g b) → hold g b ≼ f* → u* ≺ b
      at {b = b*} {g*} xo rn y nc le with ls xo rn
      ... | inj₁ none = ⊥-elim (none y)
      ... | inj₂ (q , a , xq , rq , inj₁ uncut , A) = A cf cu (λ {b} {g} z hf → cl (lane g xq rq z (uncut (hold g b))) hf) y le
      ... | inj₂ (q , a , xq , rq , inj₂ (v , v* , cv , before , past) , A) with earlier U {f} {f*} {v} {v*} cf cv
      ...   | min cm to from = A cm cu (λ {b} {g} z hm → let (hf , hv) = to {hold g b} hm in cl (lane g xq rq z (before hv)) hf) y (from {hold g* b*} le (past nc))

      go : Kept Q.JBd f* u*
      go (Q.outerB x)         le = Ao cf cu (λ y → cl (P.outerB y)) x le
      go (Q.laneB xo rn y nc) le = at xo rn y nc le
      go (Q.laneH xo rn y nc) le = at xo rn y nc le

------------------------------------------------------------------------
-- What it takes

-- ONE MOMENT IS NOT ENOUGH.  Two cuts, each with one hang at 5, the one
-- held by a connect at 2 and the other by one at 4.  At 3 both are clear
-- and at 6 neither is, so they are clear together at each moment alone;
-- unsubscribed at 3 and read at 6, the one still hangs and the other does
-- not.  So a frontier must be asked for a pair of moments.
module OneShort where
  at : ℕ → Pos
  at i = root ⊕ [ ix i ]

  One Two : Hangs
  One b g = b ≡ at 5 × g ≡ held (at 2)
  Two b g = b ≡ at 5 × g ≡ held (at 4)

  alone₃ : Kept One (at 3) (at 3) × Kept Two (at 3) (at 3)
  alone₃ = (λ { (refl , refl) _ → tt }) , (λ { (refl , refl) _ → tt })

  alone₆ : ¬ Kept One (at 6) (at 6) × ¬ Kept Two (at 6) (at 6)
  alone₆ = (λ k → k (refl , refl) (λ ())) , (λ k → k (refl , refl) (λ ()))

  apart : ¬ Kept One (at 3) (at 6) × Kept Two (at 3) (at 6)
  apart = (λ k → k (refl , refl) (λ ())) , (λ { (refl , refl) le → ⊥-elim (le tt) })

-- MATCHED BOUNDARIES GIVE IT, over the moments ordered against each match
-- as their own matches are: so the statement is no stronger than the
-- matching, and what it asks of a moment is what the matching carries.
module Matched {Row : Pos → Set} {φ : Pos → Pos} {Puts : Pairs} {H H* : Hangs} {X : Pos → Pos → Set}
  (h : ∀ {b g} → H b g → hold g b ≼ b) (h* : ∀ {b g} → H* b g → hold g b ≼ b) where
  open Inter Row φ Puts H H*

  Moment : Pairs
  Moment c c* = ∀ z z* → X z z* → (c ≺ z → c* ≺ z*) × (c* ≺ z* → c ≺ z)

  matched : BCorrX X → Alike Moment H H*
  matched M = alike (λ {f} {f*} {u} {u*} → to′ {f} {f*} {u} {u*}) (λ {f} {f*} {u} {u*} → from′ {f} {f*} {u} {u*})
    where
      to′ : Half Moment H H*
      to′ {f} {f*} {u} {u*} cf cu cl {b*} bd* le with BCorrX.from M bd*
      ... | b , g , bd , _ , _ , x , elab-free = proj₁ (cu b b* x) (cl bd (λ lt → le (proj₁ (cf b b* x) (≺-≼-≺ {f} {hold g b} {b} lt (h bd)))))
      ... | b , _ , bd , _ , _ , x , both-held {q} {q*} _ _ xq = proj₁ (cu b b* x) (cl bd (λ lt → le (proj₁ (cf q q* xq) lt)))

      from′ : Half (swap Moment) H* H
      from′ {f*} {f} {u*} {u} cf cu cl {b} bd le with BCorrX.to M bd
      ... | b* , g* , bd* , _ , _ , x , plain-free = proj₂ (cu b b* x) (cl bd* (λ lt → le (proj₂ (cf b b* x) (≺-≼-≺ {f*} {hold g* b*} {b*} lt (h* bd*)))))
      ... | b* , _ , bd* , _ , _ , x , both-held {q} {q*} _ _ xq = proj₂ (cu b b* x) (cl bd* (λ lt → le (proj₂ (cf q q* xq) lt)))
