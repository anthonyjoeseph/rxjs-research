{-# OPTIONS --safe --guardedness #-}

-- A HANG IS THE NEXT ROW.  A cut stops at a hang because the row there is
-- one the next cut lists.  So a cut's hangs are the rows the next cut adds,
-- and comparing two programs' hangs can be comparing their rows.
--
-- `Next` says it of one program, and it is proven of a timer, a connect and
-- the hot a connect's body reads.  `clear-back` is what it buys of two: a
-- value of the plain program is before every plain hang where its image is
-- before every elaborated one, by the rows' correspondence alone, no hang
-- of the one matched to a hang of the other.
module scratch.NextRow where

open import Data.Bool using (T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; suc; _+_; _≤_; _<_)
open import Data.Nat.Properties using (<⇒≤; +-monoʳ-≤)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import Tree using (cold)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact.Base using (sound; complete)
open import denotation.Position using (Pos; root; _≟ᵖ_; inside; ix; _⊕_)
open import denotation.Events using (Timeline; timelineAt; start; fresh)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; EmissionSet; _≺_; _≼_; module Connecting)
open import denotation.Laws.ColdInv using (depth; cold-asc)
open import denotation.Laws.Modulus using (upto; few-ind; ≺-ext; ≺-trans; ≺→≼; ≼-refl; ≼-or-≻; ≼-split; ≼-≺-≺; ≺-≼-≺; ≼-trans; ≺-irrefl; ≺-absurd)
open import denotation.Laws.Worlds using (Ok; _⊑_; ⊑-refl; ⊑-snoc⁺; ⊑-trans; ⊑-≼; ⊑-inside; inside-⊑; ⊕-injˡ)
open import simultaneous.Attribution using (One; Shown)
open import simultaneous.ColdBounded using (cold-row)
open import simultaneous.Horizon using (Tag; free; held; hold; not-T; past-sub; sub-between; past-child; under-child; module Cuts; module ConnBd)
open import simultaneous.HorizonCorr using (Own)
open import simultaneous.HorizonTree using (Cut; cold-bd)
open import simultaneous.HotTag using (HotW; burstH; keepH)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.Listing using (walkN-exact; cold-is)
open import simultaneous.ListTR using (at-tr)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Corr; Rel; module Rel; Stable; OkAt; keys; in-keys)
open import simultaneous.TableKit using (TR; M)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

-- A row a deeper cut adds.
New : ∀ {A} → (ℕ → EmissionSet A) → ℕ → ℕ → Pos → Ev A → Set
New c N N′ y e = c N′ y e × (∀ {e′} → ¬ c N y e′)

-- Before a position and all under it.
Before : Pos → Pos → Set
Before y b = y ≺ b × ¬ y ⊑ b

-- At a hang: under it, or before.
At : Pos → Pos → Set
At b y = b ⊑ y ⊎ Before y b


before-≼ : ∀ {y b} → Before y b → y ≼ b
before-≼ {y} {b} (lt , _) = ≺→≼ {y} {b} lt

-- Before a connect is before what it holds.
before-dn : ∀ {y q b} → Before y q → q ⊑ b → Before y b
before-dn {y} {q} {b} (yq , ny) qb = yb , λ h → ny (sub-between h (≺→≼ {y} {q} yq) (⊑-≼ qb))
  where
    yb : y ≺ b
    yb = ≺-≼-≺ {y} {q} {b} yq (⊑-≼ qb)

-- A change by a hang is before whatever lies past the hang and not under it.
at-≺ : ∀ {b y k} → At b y → b ≼ k → ¬ b ⊑ k → y ≺ k
at-≺ (inj₁ u) bk nk = past-sub u bk nk
at-≺ {b} {y} {k} (inj₂ (lt , _)) bk _ = ≺-≼-≺ {y} {b} {k} lt bk

------------------------------------------------------------------------
-- One program

-- At a hang every deeper cut adds a row; at one a connect holds, that
-- connect's pin, or else a row before the connect.
AnyAt : ∀ {A} → (ℕ → EmissionSet A) → ℕ → ℕ → Pos → Set
AnyAt {A} c N N′ b = Σ Pos λ y → Σ (Ev A) λ e → New c N N′ y e × At b y

HeldAt : ∀ {A} → (ℕ → EmissionSet A) → ℕ → ℕ → Pos → Pos → Set
HeldAt {A} c N N′ q b = (Σ Pos λ y → Σ Pos λ q′ → q′ ≼ q × New c N N′ y (pin q′) × At b y)
                      ⊎ (Σ Pos λ y → Σ (Ev A) λ e → New c N N′ y e × Before y q)

NextAt : ∀ {A} → (ℕ → EmissionSet A) → ℕ → ℕ → Pos → Tag → Set
NextAt c N N′ b free     = AnyAt c N N′ b
NextAt c N N′ b (held q) = HeldAt c N N′ q b

Next : ∀ {A} → (ℕ → EmissionSet A) → (ℕ → Pos → Tag → Set) → Set
Next c Bd = ∀ {N N′ b g} → N < N′ → Bd N b g → NextAt c N N′ b g

next-any : ∀ {A} {c : ℕ → EmissionSet A} {N N′ b} g → (∀ {q} → g ≡ held q → q ⊑ b) → NextAt c N N′ b g → AnyAt c N N′ b
next-any free     _ a = a
next-any (held q) _ (inj₁ (y , q′ , _ , nw , at)) = y , pin q′ , nw , at
next-any (held q) u (inj₂ (y , e , nw , bf))      = y , e , nw , inj₂ (before-dn bf (u refl))

-- A TIMER'S HANG IS ITS NEXT ROW, exactly.
cold-next : ∀ {Γ A} n (c : Timeline A) (ρ : ℕ → All Tb.Listed Γ) p {H} → Ok H p → Next (Cut n (cold c) ρ p) (cold-bd c p)
cold-next n c ρ p ok {N} {N′} {b} lt (refl , e , x , d) = b , e , (row , fresh′) , inj₁ (⊑-refl b)
  where
    ev = start p (timelineAt c p)

    row : Cut n (cold c) ρ p N′ b e
    row = at-tr (cold-is (3 + N′) n c p) (complete (walkN-exact (3 + N′) ev) (x , subst (λ i → suc i ≤ 3 + N′) (sym d) (+-monoʳ-≤ 3 lt′)))
      where
        lt′ : suc N ≤ N′
        lt′ = lt

    fresh′ : ∀ {e′} → ¬ Cut n (cold c) ρ p N b e′
    fresh′ r = let (x′ , lt₀) = cold-row n c ρ p {N} r in
      ≺-irrefl {b} (cold-asc p (timelineAt c p) (proj₁ ok) x′ x (subst (suc (depth x′) ≤_) (sym d) lt₀))

-- A CONNECT, over the real rows (`ConnT`) and hangs (`CBd`).  Its body
-- reads the source as a hot, so a hang of the body's may be the source's:
-- the row it adds is the body's or the source's (`Heard`).
module Conn {A B : Set} (p : Pos) (σ : ℕ → EmissionSet A) (β : ℕ → EmissionSet B) (Bdσ Bdβ : ℕ → Pos → Tag → Set) where
  open ConnBd p σ β Bdσ Bdβ

  -- What a body's hang adds.
  Heard : ℕ → ℕ → Pos → Tag → Set
  Heard N N′ b free     = AnyAt β N N′ b ⊎ AnyAt σ N N′ b
  Heard N N′ b (held q) = HeldAt β N N′ q b ⊎ HeldAt σ N N′ q b
                        ⊎ (p ≼ q × Σ Pos λ y → Σ (Ev A) λ e → New σ N N′ y e × At b y × T (inside r y))

  -- Where a hang stops the connect.
  Stop : ℕ → Pos → Set
  Stop N z = Σ Pos λ b → Σ Tag λ g → (Bdσ N b g ⊎ Bdβ N b g) × (z ≡ b ⊎ g ≡ held z)

  -- THE HOT A BODY READS: it hangs where the source does, the source's
  -- burst held by the connect's second label, and the row it adds is the
  -- source's.
  hot-next : Next σ Bdσ → (∀ {N b q} → Bdσ N b (held q) → q ⊑ b) → (∀ {M y e} → σ M y e → r ≼ y)
           → ∀ {N N′ b g} → N < N′ → HotW r Bdσ N b g → Heard N N′ b g
  hot-next nx _ _ lt (keepH {g = free} bd)   = inj₂ (nx lt bd)
  hot-next nx _ _ lt (keepH {g = held q} bd) = inj₂ (inj₁ (nx lt bd))
  hot-next nx un in-r lt (burstH {b} {g} bd i) with next-any {b = b} g (λ { refl → un bd }) (nx lt bd)
  ... | y , e , nw , at = inj₂ (inj₂ (≺→≼ {p} {r} (≺-ext p []) , y , e , nw , at , ⊑-inside (under at)))
    where
      under : At b y → r ⊑ y
      under (inj₁ u)        = ⊑-trans (inside-⊑ r b i) u
      under (inj₂ (lt , _)) = sub-between (inside-⊑ r b i) (in-r (proj₁ nw)) (≺→≼ {y} {b} lt)

  module _
    (σ-next : Next σ Bdσ)
    (β-next : ∀ {N N′ b g} → N < N′ → Bdβ N b g → Heard N N′ b g)
    -- a source's rows lie under the connect's second label, its pins under
    -- their connects; no body row sits where a source's is shown
    (σ-in   : ∀ {M y e} → σ M y e → r ≼ y)
    (σ-pin  : ∀ {M y q} → σ M y (pin q) → T (inside q y))
    (sep    : ∀ {M M′ y e k e′} → β M y e → σ M′ k e′ → ¬ y ≡ k ⊕ [ ix 0 ])
    -- the body ends past its hangs, neither over a hang nor under one
    (ends   : ∀ {N b g} → Bdβ N b g → Al N (hold g b))
    (led    : ∀ {N M z c} → Stop N z → β M c end → ¬ c ⊑ z)
    (above  : ∀ {N b g c} → Bdσ N b g ⊎ Bdβ N b g → β N c end → ¬ b ⊑ c)
    -- an end stays an end; a held hang lies under its connect, and one that
    -- hears the burst's pins is held by it or by a connect past it
    (ends-stay : ∀ {N N′ c e} → N < N′ → β N c e → β N′ c end → e ≡ end)
    (σ-under   : ∀ {N b q} → Bdσ N b (held q) → q ⊑ b)
    (held-past : ∀ {N b q M y q′} → Bdσ N b (held q) ⊎ Bdβ N b (held q) → σ M y (pin q′) → T (inside r y) → q′ ≼ q → p ≼ q)
    -- each cut is a finite listing
    (ended? : ∀ M z → Dec (Σ Pos λ c → β M c end × c ≼ z))
    (row?   : ∀ M c → Dec (Σ (Ev B) (β M c)))
    where


    -- The connect's row over a source row is over that row.
    over : ∀ {M z e y} → Cc M z e → z ≡ y ⊕ [ ix 0 ] → (∀ {k e′} → β M k e′ → ¬ k ≡ y ⊕ [ ix 0 ]) → Σ (Ev A) (σ M y)
    over         (Connecting.body x)           eq nb = ⊥-elim (nb x eq)
    over {y = y} (Connecting.burst {k} x _)    eq _  = subst (λ w → Σ _ (σ _ w)) (⊕-injˡ k y eq) (_ , x)
    over {y = y} (Connecting.echo {k} x _ _ _) eq _  = subst (λ w → Σ _ (σ _ w)) (⊕-injˡ k y eq) (_ , x)
    over {y = y} (Connecting.kept {k} x _ _ _) eq _  = subst (λ w → Σ _ (σ _ w)) (⊕-injˡ k y eq) (_ , x)

    child : ∀ {N N′ y e e₁} → New σ N N′ y e → Cc N′ (y ⊕ [ ix 0 ]) e₁ → New Cc N N′ (y ⊕ [ ix 0 ]) e₁
    child (x , nx) z = z , λ w → nx (proj₂ (over w refl (λ b → sep b x)))

    -- A new row of the body's is the connect's.
    in-body : ∀ {M z e y} → Cc M z e → z ≡ y → (∀ {k e′} → σ M k e′ → ¬ y ≡ k ⊕ [ ix 0 ]) → Σ (Ev B) (β M y)
    in-body (Connecting.body x)        refl _  = _ , x
    in-body (Connecting.burst x _)     refl ns = ⊥-elim (ns x refl)
    in-body (Connecting.echo x _ _ _)  refl ns = ⊥-elim (ns x refl)
    in-body (Connecting.kept x _ _ _)  refl ns = ⊥-elim (ns x refl)

    own : ∀ {N N′ y e} → New β N N′ y e → New Cc N N′ y e
    own (x , nx) = Connecting.body x , λ w → nx (proj₂ (in-body w refl (sep x)))

    alive : ∀ {M z} → ¬ (Σ Pos λ c → β M c end × c ≼ z) → Al M z
    alive {M} {z} nd {c} x with ≼-or-≻ c z
    ... | inj₁ le = ⊥-elim (nd (c , x , le))
    ... | inj₂ lt = lt

    child-at : ∀ {b y} → At b y → At b (y ⊕ [ ix 0 ])
    child-at {y = y} (inj₁ u)        = inj₁ (⊑-trans u (⊑-snoc⁺ y))
    child-at {b} {y} (inj₂ (lt , n)) = inj₂ (past-child {y} {b} (ix 0) lt n , under-child (ix 0) n)

    child-before : ∀ {q y} → Before y q → Before (y ⊕ [ ix 0 ]) q
    child-before {q} {y} (lt , n) = past-child {y} {q} (ix 0) lt n , under-child (ix 0) n

    -- A new source row shows while the body is alive there.
    show : ∀ {N N′ y e} → New σ N N′ y e → Al N′ y → Σ (Ev B) (New Cc N N′ (y ⊕ [ ix 0 ]))
    show {y = y} nw al with T? (inside r y)
    ... | yes i = _ , child nw (Connecting.burst (proj₁ nw) i)
    show {e = out _} nw al | no n = _ , child nw (Connecting.echo (proj₁ nw) al tt (not-T n))
    show {e = skip}  nw al | no n = _ , child nw (Connecting.echo (proj₁ nw) al tt (not-T n))
    show {e = end}   nw al | no n = _ , child nw (Connecting.echo (proj₁ nw) al tt (not-T n))
    show {y = y} {pin q} nw al | no n =
      _ , child nw (Connecting.kept (proj₁ nw) (λ {c} x → ≼-≺-≺ {q} {y} {c} (⊑-≼ (inside-⊑ q y (σ-pin (proj₁ nw)))) (al x)) (not-T n) (σ-pin (proj₁ nw)))

    -- What the body's end hides was changed by that end, itself new.
    ended-new : ∀ {N N′ c z} → N < N′ → Al N z → β N′ c end → c ≼ z → New Cc N N′ c end
    ended-new {N} {N′} {c} {z} lt al x cz with row? N c
    ... | no nr = own (x , λ w → nr (_ , w))
    ... | yes (_ , w) = ⊥-elim (cz (al (subst (β N c) (ends-stay lt w x) w)))

    -- A source's change by a hang the body lives to see.
    seen : ∀ {N N′ b g} → N < N′ → Bdσ N b g ⊎ Bdβ N b g → Al N b → AnyAt σ N N′ b → AnyAt Cc N N′ b
    seen {N} {N′} {b} {g} lt bd al (y , e , nw , at) with ended? N′ y
    ... | no ne = let (e₁ , nw₁) = show nw (alive {z = y} ne) in y ⊕ [ ix 0 ] , e₁ , nw₁ , child-at at
    ... | yes (c , xc , cy) = c , end , ended , by at
      where
        ended : New Cc N N′ c end
        ended with row? N c
        ... | no nr = own (xc , λ w → nr (_ , w))
        ... | yes (_ , w) = ⊥-elim (gone (subst (β N c) (ends-stay lt w xc) w) at)
          where
            gone : β N c end → At b y → ⊥
            gone x (inj₁ u)        = above bd x (sub-between u (≺→≼ {b} {c} (al x)) cy)
            gone x (inj₂ (lt , _)) = ≺-absurd {b} {c} (al x) (≼-≺-≺ {c} {y} {b} cy lt)

        by : At b y → At b c
        by (inj₂ (lt , _)) = inj₂ (≼-≺-≺ {c} {y} {b} cy lt , led (b , g , bd , inj₁ refl) xc)
        by (inj₁ u) with ≼-or-≻ b c
        ... | inj₁ bc = inj₁ (sub-between u bc cy)
        ... | inj₂ cb = inj₂ (cb , led (b , g , bd , inj₁ refl) xc)

    -- And by one a connect holds, that the body lived to see subscribed.
    seen-held : ∀ {N N′ b q} → N < N′ → Bdσ N b (held q) ⊎ Bdβ N b (held q) → Al N q → HeldAt σ N N′ q b → HeldAt Cc N N′ q b
    seen-held {N} {N′} {b} {q} lt bd al (inj₁ (y , q′ , le , nw , at)) with ended? N′ q′
    ... | yes (c , xc , cq) = inj₂ (c , end , ended-new {z = q} lt al xc c≼q , c≺q , led (b , held q , bd , inj₂ refl) xc)
      where
        c≼q : c ≼ q
        c≼q = ≼-trans {c} {q′} {q} cq le

        c≺q : c ≺ q
        c≺q with ≼-split {c} {q} c≼q
        ... | inj₁ lt   = lt
        ... | inj₂ refl = ⊥-elim (led (b , held q , bd , inj₂ refl) xc (⊑-refl c))
    ... | no ne with T? (inside r y)
    ...   | no n  = inj₁ (y ⊕ [ ix 0 ] , q′ , le , child nw (Connecting.kept (proj₁ nw) (alive {z = q′} ne) (not-T n) (σ-pin (proj₁ nw))) , child-at at)
    ...   | yes i = inj₁ (y ⊕ [ ix 0 ] , p , burst-≼ , child nw (Connecting.burst (proj₁ nw) i) , child-at at)
      where
        burst-≼ : p ≼ q
        burst-≼ = held-past bd (proj₁ nw) i le
    seen-held {N} {N′} {b} {q} lt bd al (inj₂ (y , e , nw , bf@(yq , n))) with ended? N′ y
    ... | no ne = let (e₁ , nw₁) = show nw (alive {z = y} ne) in inj₂ (y ⊕ [ ix 0 ] , e₁ , nw₁ , child-before bf)
    ... | yes (c , xc , cy) = inj₂ (c , end , ended-new {z = q} lt al xc (≺→≼ {c} {q} cq) , cq , led (b , held q , bd , inj₂ refl) xc)
      where
        cq : c ≺ q
        cq = ≼-≺-≺ {c} {y} {q} cy yq

    -- Its source's burst shows whatever the body did.
    burst : ∀ {N N′ b} → T (inside r b) → AnyAt σ N N′ b → HeldAt Cc N N′ p b
    burst {b = b} i (y , e , nw , at) =
      inj₁ (y ⊕ [ ix 0 ] , p , ≼-refl {p} , child nw (Connecting.burst (proj₁ nw) (⊑-inside (under at))) , child-at at)
      where
        under : At b y → r ⊑ y
        under (inj₁ u)        = ⊑-trans (inside-⊑ r b i) u
        under (inj₂ (lt , _)) = sub-between (inside-⊑ r b i) (σ-in (proj₁ nw)) (≺→≼ {y} {b} lt)

    -- EVERY HANG OF THE CONNECT'S IS ITS NEXT ROW.
    conn-next : Next Cc CBd
    conn-next lt (bodyB {g = free} bd) with β-next lt bd
    ... | inj₁ (y , e , nw , at) = y , e , own nw , at
    ... | inj₂ a                 = seen lt (inj₂ bd) (ends bd) a
    conn-next lt (bodyB {g = held q} bd) with β-next lt bd
    ... | inj₁ (inj₁ (y , q′ , le , nw , at)) = inj₁ (y , q′ , le , own nw , at)
    ... | inj₁ (inj₂ (y , e , nw , bf))       = inj₂ (y , e , own nw , bf)
    ... | inj₂ (inj₁ h)                       = seen-held lt (inj₂ bd) (ends bd) h
    ... | inj₂ (inj₂ (pq , y , e , nw , at , i)) = inj₁ (y ⊕ [ ix 0 ] , p , pq , child nw (Connecting.burst (proj₁ nw) i) , child-at at)
    conn-next lt (burstB {b} {g} bd i) = burst i (next-any {b = b} g (λ { refl → σ-under bd }) (σ-next lt bd))
    conn-next lt (echoB bd _ al) = seen lt (inj₁ bd) al (σ-next lt bd)
    conn-next lt (keptB bd _ al) = seen-held lt (inj₁ bd) al (σ-next lt bd)

------------------------------------------------------------------------
-- Two programs

-- NO ROW BEFORE A POSITION IS NEW (`none`), where every row before it is
-- imaged or placed no later than a position before the elaborated hangs.
-- A new row's image is then before those hangs, so the row was there
-- already (`Stable`).  Nothing says where the elaborated hangs are, or asks
-- a hang of one side for one of the other.
module None {A : Set} {Sp : ℕ → Set} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {s s* : Pos}
  (R : Rel Sp P Q H H* s s*) {N N′ : ℕ} (lt : N < N′) ⦃ o₀ : OkAt Sp N ⦄ ⦃ o₁ : OkAt Sp N′ ⦄
  (next : Next (λ M → TR (P M)) H)
  -- no hang lies over the connect of a pin a deeper cut adds
  (off-pin : ∀ {b g y q} → H N b g → TR (P N′) y (pin q) → ¬ b ⊑ q)
  (k z* : Pos) (cl* : Cuts.Clear (λ M → TR (Q M)) H* N z*)
  (img : ∀ {y e} → TR (P N′) y e → Unpinned e → ¬ Rel.Late R N′ y → y ≺ k → Rel.φ R N′ y ≼ z*)
  (put-skip : ∀ {y l e′} → TR (P N′) y skip → Rel.Late R N′ y → Rel.Put R N′ y l → TR (Q N′) l e′ → y ≺ k → l ≼ z*)
  (put-pin  : ∀ {y q l q*} → TR (P N′) y (pin q) → Rel.Put R N′ y l → TR (Q N′) l (pin q*) → y ≺ k → l ≼ z*)
  where
  open Rel R
  module C₁ = Corr (corr N′)
  module HP = Cuts (λ M → TR (P M)) H
  module HQ = Cuts (λ M → TR (Q M)) H*

  le : N ≤ N′
  le = <⇒≤ lt

  at-hang : ∀ {b g} → H N b g → AnyAt (λ M → TR (P M)) N N′ b
  at-hang {b} {g} bd = next-any {b = b} g (λ { refl → Cuts.Bounded.held-under bounded bd }) (next lt bd)

  down : ∀ {l} → l ≼ z* → HQ.Clear N l
  down {l} lz bd = ≼-≺-≺ {l} {z*} lz (cl* bd)

  none : ∀ {y e′} → New (λ M → TR (P M)) N N′ y e′ → y ≺ k → ⊥
  none {y} = few-ind {t = TR (P N′)} (λ y → ∀ {e′} → New (λ M → TR (P M)) N N′ y e′ → y ≺ k → ⊥) step
               {y} (keys (P N′) , λ x _ → in-keys {m = P N′} x)
    where
      unp : ∀ {y e′} → TR (P N′) y e′ → Unpinned e′ → (∀ {e″} → ¬ TR (P N) y e″) → y ≺ k → ⊥
      unp {y} x u nx yk with C₁.row→ x u
      ... | inj₁ (_ , nl) = nx (proj₁ (Stable.pull stable le x u nl (down (img x u nl yk))))
      ... | inj₂ (refl , lt′ , (l , _ , y* , pl) , _) = nx (proj₂ (proj₁ (Stable.put-pull stable le x pl (down (put-skip x lt′ pl y* yk)))))

      step : ∀ {w} → _ → (∀ {v e′} → TR (P N′) v e′ → v ≺ w → ∀ {e″} → New (λ M → TR (P M)) N N′ v e″ → v ≺ k → ⊥)
           → ∀ {e′} → New (λ M → TR (P M)) N N′ w e′ → w ≺ k → ⊥
      step _ _  {out _} (x , nx) wk = unp x tt nx wk
      step _ _  {skip}  (x , nx) wk = unp x tt nx wk
      step _ _  {end}   (x , nx) wk = unp x tt nx wk
      step {w} _ ih {pin q} (x , nx) wk with C₁.pin→ x
      ... | (l , q* , y , pl , _) , _ = nx (proj₁ (Stable.pin-pull stable le x pl y clq (down {q*} (≼-trans {q*} {l} {z*} q*l lz)) (λ bd → down {l} lz bd)))
        where
          lz : l ≼ z*
          lz = put-pin x pl y wk

          q*l : q* ≼ l
          q*l = ⊑-≼ (inside-⊑ q* l (pin-in* y))

          qw : q ≼ w
          qw = ⊑-≼ (inside-⊑ q w (pin-in x))

          clq : HP.Clear N q
          clq {b} bd with ≼-or-≻ b q
          ... | inj₂ bq = bq
          ... | inj₁ bq with at-hang bd
          ...   | v , e′ , nw , at = ⊥-elim (ih (proj₁ nw) vw nw (≺-trans {v} {w} {k} vw wk))
            where
              vw : v ≺ w
              vw = ≺-≼-≺ {v} {q} {w} (at-≺ at bq (off-pin bd x)) qw

  -- So no hang lies at or before what is at or before it, but over it.
  clear : ∀ {w} → w ≼ k → (∀ {b g} → H N b g → ¬ b ⊑ w) → HP.Clear N w
  clear {w} wk off {b} bd with ≼-or-≻ b w
  ... | inj₂ bw = bw
  ... | inj₁ bw with at-hang bd
  ...   | y , _ , nw , at = ⊥-elim (none nw (≺-≼-≺ {y} {w} {k} (at-≺ at bw (off bd)) wk))

-- A SHOWN ROW IMAGED BEFORE THE ELABORATED HANGS IS THE DEEPER CUT'S TOO,
-- imaged alike: the deeper elaborated cut keeps its image, some row of the
-- deeper plain cut shows it, and that row, pulled back, is this one.
module Up {A : Set} {Sp : ℕ → Set} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {s s* : Pos}
  (R : Rel Sp P Q H H* s s*) {N N′ : ℕ} (le : N ≤ N′) ⦃ o₀ : OkAt Sp N ⦄ ⦃ o₁ : OkAt Sp N′ ⦄ where
  open Rel R
  private
    module C₀ = Corr (corr N)
    module C₁ = Corr (corr N′)
    module HQ = Cuts (λ M → TR (Q M)) H*

  row-up : ∀ {k e e′} → TR (P N) k e → Unpinned e → ¬ Late N k → TR (Q N) (φ N k) e′ → Shown (One valuesOf) e′
         → HQ.Clear N (φ N k) → TR (P N′) k e × ¬ Late N′ k × φ N k ≡ φ N′ k
  row-up {k} x u nl y sh cl* with C₁.shown← (proj₁ (upto (Cuts.Bounded.fwd bounded* {N} {φ N k} cl* le) (≼-refl {φ N k})) y) sh
  ... | k′ , e₁ , eq , x₁ , u₁ , nl₁ , _ with Stable.pull stable le x₁ u₁ nl₁ (subst (HQ.Clear N) eq cl*)
  ...   | x₀ , nl₀ , eq₀ with same
    where
      eq′ : φ N k ≡ φ N k′
      eq′ = trans eq (sym eq₀)

      same : k ≡ k′
      same with ≼-or-≻ k k′
      ... | inj₂ kk = ⊥-elim (≺-irrefl {φ N k} (subst (_≺ φ N k) (sym eq′) (C₀.mono x₀ x u₁ u nl₀ nl kk)))
      ... | inj₁ kk with ≼-split {k} {k′} kk
      ...   | inj₂ q  = q
      ...   | inj₁ kk′ = ⊥-elim (≺-irrefl {φ N k} (subst (φ N k ≺_) (sym eq′) (C₀.mono x x₀ u u₁ nl nl₀ kk′)))
  ...     | refl with func x x₀
  ...       | refl = x₁ , nl₁ , eq

  -- A value's image is shown.
  val-up : ∀ {k a} → TR (P N) k (out a) → HQ.Clear N (φ N k) → TR (P N′) k (out a) × ¬ Late N′ k × φ N k ≡ φ N′ k
  val-up {k} x cl* with C₀.row→ x tt
  ... | inj₁ ((e′ , y , m) , nl) with proj₁ m tt
  ...   | v , refl , rd = row-up x tt nl y (_ , rd) cl*

-- A VALUE IS BEFORE EVERY PLAIN HANG where its image is before every
-- elaborated one: the rows before it are imaged and placed before its
-- image.
module Back {A : Set} {Sp : ℕ → Set} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {s s* : Pos}
  (R : Rel Sp P Q H H* s s*) {N N′ : ℕ} (lt : N < N′) ⦃ o₀ : OkAt Sp N ⦄ ⦃ o₁ : OkAt Sp N′ ⦄
  (next : Next (λ M → TR (P M)) H)
  (off-row : ∀ {b g y e} → H N b g → TR (P N) y e → ¬ b ⊑ y)
  (off-pin : ∀ {b g y q} → H N b g → TR (P N′) y (pin q) → ¬ b ⊑ q)
  where
  open Rel R
  module C₀ = Corr (corr N)
  module C₁ = Corr (corr N′)
  module HP = Cuts (λ M → TR (P M)) H
  module HQ = Cuts (λ M → TR (Q M)) H*

  clear-back : ∀ {k e e′} → TR (P N) k e → Unpinned e → ¬ Late N k → TR (Q N) (φ N k) e′ → Shown (One valuesOf) e′
             → HQ.Clear N (φ N k) → HP.Clear N k
  clear-back {k} x u nl y sh cl* with Up.row-up R (<⇒≤ lt) x u nl y sh cl*
  ... | x₁ , nl₁ , eq = None.clear R lt next off-pin k (φ N′ k) (subst (HQ.Clear N) eq cl*)
                     (λ {y} x′ u′ nl′ yk → ≺→≼ {φ N′ y} {φ N′ k} (C₁.mono x′ x₁ u′ u nl′ nl₁ yk))
                     (λ x′ _ pl _ yk → C₁.put-before x′ pl x₁ u nl₁ yk)
                     (λ x′ pl _ yk → C₁.pin-before x′ pl x₁ u nl₁ yk)
                     (≼-refl {k}) (λ bd → off-row bd x)

-- A PULLED PLACEMENT KEEPS ITS EVENT: what `Stable.put-pull` leaves open.
PutSame : ∀ {A : Set} {Sp P Q H H* s s*} → Rel {A} Sp P Q H H* s s* → Set
PutSame {Sp = Sp} {P} {Q} {H* = H*} R = ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P N′) k e → Rel.Put R N′ k l
  → Cuts.Clear (λ M → TR (Q M)) H* N l → TR (P N) k e

-- THE OTHER WAY ROUND the same argument needs two facts more, which no
-- record states: a settled row keeps its image (`still`), and a row the
-- elaboration adds that shows nothing comes only with a plain row the next
-- cut adds (`extra`).  The rows' correspondence places such a row beside a
-- plain one at each cut, and says nothing of the cut it first appears in.
module Forth {A : Set} {Sp : ℕ → Set} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {s s* : Pos}
  (R : Rel Sp P Q H H* s s*) {N N′ : ℕ} (lt : N < N′) ⦃ o₀ : OkAt Sp N ⦄ ⦃ o₁ : OkAt Sp N′ ⦄
  (let open Rel R)
  (next*    : Next (λ M → TR (Q M)) H*)
  (off-row* : ∀ {b g y e} → H* N b g → TR (Q N) y e → ¬ b ⊑ y)
  (still    : ∀ {k e} → TR (P N) k e → Unpinned e → ¬ Late N k → Cuts.Clear (λ M → TR (P M)) H N k → ¬ Late N′ k × φ N k ≡ φ N′ k)
  (extra    : ∀ {k l e} → Cuts.Clear (λ M → TR (P M)) H N k → New (λ M → TR (Q M)) N N′ l e → ¬ Shown (One valuesOf) e → ¬ l ≺ φ N k)
  (shown?   : ∀ (e : Ev (IE A)) → Dec (Shown (One valuesOf) e))
  where
  module C₀ = Corr (corr N)
  module C₁ = Corr (corr N′)
  module HP = Cuts (λ M → TR (P M)) H
  module HQ = Cuts (λ M → TR (Q M)) H*

  clear-forth : ∀ {k e e′} → TR (P N) k e → Unpinned e → ¬ Late N k → TR (Q N) (φ N k) e′ → HP.Clear N k → HQ.Clear N (φ N k)
  clear-forth {k} {e} x u nl y cl {b} {g} bd with ≼-or-≻ b (φ N k)
  ... | inj₂ bφ = bφ
  ... | inj₁ le with next-any {b = b} g (λ { refl → Cuts.Bounded.held-under bounded* bd }) (next* lt bd)
  ...   | l , e₁ , nw , at with shown? e₁
  ...     | no ns  = ⊥-elim (extra cl nw ns (at-≺ at le (off-row* bd y)))
  ...     | yes sh with C₁.shown← (proj₁ nw) sh
  ...       | k′ , e₂ , refl , x′ , u′ , nl′ , mt = ⊥-elim (old mt (back x′))
    where
      ag : ∀ {y e} → y ≼ k → (TR (P N) y e → TR (P N′) y e) × (TR (P N′) y e → TR (P N) y e)
      ag = upto (Cuts.Bounded.fwd bounded {N} {k} cl (<⇒≤ lt))

      lk : φ N′ k′ ≺ φ N′ k
      lk = subst (φ N′ k′ ≺_) (proj₂ (still x u nl cl)) (at-≺ at le (off-row* bd y))

      k′k : k′ ≺ k
      k′k with ≼-or-≻ k k′
      ... | inj₂ kk = kk
      ... | inj₁ kk with ≼-split {k} {k′} kk
      ...   | inj₂ refl = ⊥-elim (≺-irrefl {φ N′ k} lk)
      ...   | inj₁ kk′  = ⊥-elim (≺-absurd {φ N′ k′} {φ N′ k} lk (C₁.mono (proj₁ (ag (≼-refl {k})) x) x′ u u′ (proj₁ (still x u nl cl)) nl′ kk′))

      back : TR (P N′) k′ e₂ → TR (P N) k′ e₂
      back = proj₂ (ag (≺→≼ {k′} {k} k′k))

      cl′ : HP.Clear N k′
      cl′ {b} bd′ = ≺-trans {k′} {k} {b} k′k (cl bd′)

      old : M e₂ e₁ → TR (P N) k′ e₂ → ⊥
      old mt x₀ with C₀.row→ x₀ u′
      ... | inj₁ ((_ , y₀ , _) , nl₀) = proj₂ nw (subst (λ w → TR (Q N) w _) (proj₂ (still x₀ u′ nl₀ cl′)) y₀)
      ... | inj₂ (refl , _)           = proj₂ mt (λ ()) sh
