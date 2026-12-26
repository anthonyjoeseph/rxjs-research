{-# OPTIONS --safe --guardedness #-}

-- A CONNECT OVER CORRESPONDING PARTS CORRESPONDS.  The plain connect's
-- source and body each correspond to the elaborated connect's, the body
-- seeing the source's rows as its environment; then the two connects'
-- boundaries correspond (`ConnPairX.conn-corrX`).
--
-- A connect's own rows are its body's, at their places, and its echoes,
-- each a source row's first child; its pins are no row.  So against any
-- pair the body's rows and the source's cut alike, a connect row orders
-- as its part's (`Pair.lift`): an echo as its source row, since
-- nothing lies between a position and its first child but what is under
-- that child.
--
-- A body boundary has the body's partner.  A source boundary has the
-- source's, kept alike: in the burst on both sides together, held by the
-- connect itself, whose position orders against the connect's rows and
-- the environment alike; past it, echoed while the body is alive on both
-- sides together, since the body's ends are each other's images and the
-- body's rows cut the pair alike (`Pair.al→`, `Pair.al←`).
--
-- WHAT THE PARTS OWE, as parameters: their correspondences, the body's
-- partners cutting its source alike along the source's map (`SrcCut`);
-- the burst holds partners together (`home→`,
-- `home←`); the body's ends correspond; rows lie past the connect, and
-- the environment cuts the two connects alike (`env-p`); and the gaps
-- every former's boundaries keep from its rows.
module simultaneous.HorizonConn where

open import Data.Bool using (T; not)
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; [_])
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; inside; ix; _⊕_)
open import denotation.EmissionSet using (Ev; end; EmissionSet; _≺_; _≼_; module Connecting)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≺-absurd; ≼-or-≻; ≼-split; ≺-irrefl; ≺-≼-≺)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans)
open import simultaneous.Horizon using (Tag; held; module Cuts; module ConnB)
open import simultaneous.HorizonCorr using (Btw; PB; PA; Own; OwnPut; _∪_; _∪²_; module Inter; first-child; ix0-first)

-- A boundary, or the connect a held one waits on.
Mark : (Pos → Tag → Set) → Pos → Set
Mark Bd z = Σ Pos λ b → Σ Tag λ g → Bd b g × (z ≡ b ⊎ g ≡ held z)

mark : ∀ {Bd : Pos → Tag → Set} {b g} → Bd b g → Mark Bd b
mark {b = b} {g} bd = b , g , bd , inj₁ refl

mark-q : ∀ {Bd : Pos → Tag → Set} {b q} → Bd b (held q) → Mark Bd q
mark-q {b = b} {q} bd = b , held q , bd , inj₂ refl

-- No row of a listing lies over a mark of what bounds it.
mark-gap : ∀ {X : Set} {c : ℕ → EmissionSet X} {Bd : ℕ → Pos → Tag → Set} → Cuts.Bounded c Bd → ∀ {N y e z} → c N y e → Mark (Bd N) z → ¬ y ⊑ z
mark-gap B y (_ , _ , bd , inj₁ refl)    = Cuts.Bounded.gap B bd y
mark-gap B y (_ , _ , bd , inj₂ refl) le = Cuts.Bounded.gap B bd y (⊑-trans le (Cuts.Bounded.held-under B bd))

retarget : ∀ {k z z* w w′} → w′ ≡ w → (k ≺ z → w ≺ z*) × (w ≺ z* → k ≺ z) → (k ≺ z → w′ ≺ z*) × (w′ ≺ z* → k ≺ z)
retarget refl x = x

-- THE PARTS OF TWO CONNECTS, the plain and the elaborated: their
-- sources, bodies and boundaries, and the environment with each part's
-- map, late rows and placements.  One argument for every module over
-- them: a telescope is copied onto the type of each definition beneath it.
record ConnParts (A B X Y : Set) : Set₁ where
  no-eta-equality
  field
    N : ℕ
    p p* : Pos
    σ : ℕ → EmissionSet A
    β : ℕ → EmissionSet B
    Bdσ Bdβ : ℕ → Pos → Tag → Set
    Bσ : Cuts.Bounded σ Bdσ
    Bβ : Cuts.Bounded β Bdβ
    σ-out : ∀ {N b g} → Bdσ N b g → b ≺ p ⊎ (p ⊕ [ ix 1 ]) ≺ b
    σ-held : ∀ {N b q} → Bdσ N b (held q) → T (inside (p ⊕ [ ix 1 ]) b) → (p ⊕ [ ix 1 ]) ≼ q
    β-after : ∀ {N c} → β N c end → p ≺ c
    gap-sb : ∀ {N b g y e} → Bdσ N b g → β N y e → ¬ y ⊑ b
    gap-bs : ∀ {N b g k e} → Bdβ N b g → σ N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ b
    σ* : ℕ → EmissionSet X
    β* : ℕ → EmissionSet Y
    Bdσ* Bdβ* : ℕ → Pos → Tag → Set
    Bσ* : Cuts.Bounded σ* Bdσ*
    Bβ* : Cuts.Bounded β* Bdβ*
    σ-out* : ∀ {N b g} → Bdσ* N b g → b ≺ p* ⊎ (p* ⊕ [ ix 1 ]) ≺ b
    σ-held* : ∀ {N b q} → Bdσ* N b (held q) → T (inside (p* ⊕ [ ix 1 ]) b) → (p* ⊕ [ ix 1 ]) ≼ q
    β-after* : ∀ {N c} → β* N c end → p* ≺ c
    gap-sb* : ∀ {N b g y e} → Bdσ* N b g → β* N y e → ¬ y ⊑ b
    gap-bs* : ∀ {N b g k e} → Bdβ* N b g → σ* N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ b
    -- the environment, and each part's map, late rows and placements
    Env : Pos → Set
    EnvPut : Pos → Pos → Set
    φσ φβ φc : Pos → Pos
    Lσ Lβ Lc : Pos → Set
    Pσ Pβ Pc : Pos → Pos → Set

module ConnPair {A B X Y : Set} (Π : ConnParts A B X Y) where
  open ConnParts Π
  module P = ConnB p σ β Bdσ Bdβ Bσ Bβ σ-out σ-held β-after gap-sb gap-bs
  module E = ConnB p* σ* β* Bdσ* Bdβ* Bσ* Bβ* σ-out* σ-held* β-after* gap-sb* gap-bs*

  SrcRow : Pos → Set
  SrcRow = Own (σ N) Lσ ∪ Env

  SrcPut : Pos → Pos → Set
  SrcPut = OwnPut (σ N) Pσ ∪² EnvPut

  -- The body's environment: its source, as its hot, and the connect's,
  -- each read along the source's map.
  SrcCut : Pos → Pos → Set
  SrcCut z z* = Btw SrcRow φσ z z* × PB SrcPut z z* × PA SrcPut z z*

  ConnRow : Pos → Set
  ConnRow = Own (P.Cc N) Lc ∪ Env

  ConnPut : Pos → Pos → Set
  ConnPut = OwnPut (P.Cc N) Pc ∪² EnvPut

  module IS = Inter SrcRow φσ SrcPut (Bdσ N) (Bdσ* N)
  module IB = Inter (Own (β N) Lβ) φβ (OwnPut (β N) Pβ) (Bdβ N) (Bdβ* N)
  module IC = Inter ConnRow φc ConnPut (P.CBd N) (E.CBd N)

  r r* : Pos
  r  = p ⊕ [ ix 1 ]
  r* = p* ⊕ [ ix 1 ]

-- WHAT THE PARTS OWE THE PAIR.
record PairOwes {A B X Y : Set} (Π : ConnParts A B X Y) : Set where
  no-eta-equality
  open ConnParts Π
  open ConnPair Π
  field
    -- one map: the connect reads its body's rows and environment as they
    -- do, an echo under its row's
    φc-body : ∀ {k e} → β N k e → φc k ≡ φβ k
    φc-echo : ∀ {k e} → σ N k e → φc (k ⊕ [ ix 0 ]) ≡ φσ k ⊕ [ ix 0 ]
    φc-env : ∀ {k} → Env k → φc k ≡ φσ k
    late-body : ∀ {k e} → β N k e → Lβ k → Lc k
    late-echo : ∀ {k e} → σ N k e → T (not (inside (p ⊕ [ ix 1 ]) k)) → Lσ k → Lc (k ⊕ [ ix 0 ])
    put-split : ∀ {k e l} → P.Cc N k e → Pc k l
      → (Σ (Ev B) λ e′ → β N k e′ × Pβ k l)
      ⊎ (Σ Pos λ j → Σ (Ev A) λ e′ → Σ Pos λ l₀ → σ N j e′ × k ≡ j ⊕ [ ix 0 ] × Pσ j l₀ × l ≡ l₀ ⊕ [ ix 0 ])
    -- a row's image lies past the connect, and neither an image nor a
    -- placement over an elaborated boundary or what one waits on
    img-off : ∀ {k z*} → Own (P.Cc N) Lc k → Mark (E.CBd N) z* → ¬ φc k ⊑ z*
    img-after : ∀ {k} → Own (P.Cc N) Lc k → p* ≼ φc k
    put-off : ∀ {k e l z*} → P.Cc N k e → Pc k l → Mark (E.CBd N) z* → ¬ l ⊑ z*
    -- the body's ends are each other's images
    end→ : ∀ {c} → β N c end → ¬ Lβ c × β* N (φβ c) end
    end← : ∀ {c*} → β* N c* end → Σ Pos λ c → β N c end × ¬ Lβ c × c* ≡ φβ c
    -- the connect's rows lie past it; the environment cuts the two alike
    rows-after  : ∀ {k e} → P.Cc N k e → p ≺ k
    env-p : Btw Env φc p p*
    -- so do its placements, the environment's cut alike
    put-after : ∀ {k e l} → P.Cc N k e → Pc k l → p* ≼ l
    env-put-p : PB EnvPut p p* × PA EnvPut p p*

module Pair {A B X Y : Set} (Π : ConnParts A B X Y) (O : PairOwes Π) where
  open ConnParts Π
  open ConnPair Π
  open PairOwes O
  gapc : ∀ {b g y e} → P.CBd N b g → P.Cc N y e → ¬ y ⊑ b
  gapc cb y = P.gap-c cb y

  -- A CONNECT ROW ORDERS AS ITS PART'S ROW.
  lift : ∀ {z z*} → Btw (Own (β N) Lβ) φβ z z* → Btw SrcRow φσ z z*
       → (∀ {y e} → P.Cc N y e → ¬ y ⊑ z) → Mark (E.CBd N) z*
       → Btw ConnRow φc z z*
  lift {z} {z*} bb bs ng m* {k} (inj₂ en) = retarget {k} {z} {z*} (φc-env en) (bs (inj₂ en))
  lift {z} {z*} bb bs ng m* {k} (inj₁ (e , Connecting.body x , un , nl)) = retarget {k} {z} {z*} (φc-body x) (bb (e , x , un , λ l → nl (late-body x l)))
  lift bb bs ng m* (inj₁ (_ , Connecting.burst _ _ , () , _))
  lift bb bs ng m* (inj₁ (_ , Connecting.kept _ _ _ _ , () , _))
  lift {z} {z*} bb bs ng m* (inj₁ (_ , y@(Connecting.echo {j} {e} x al un nin) , un′ , nl)) =
    retarget {j ⊕ [ ix 0 ]} {z} {z*} (φc-echo x)
      (first-child {j} {φσ j} {z} {z*} (bs (inj₁ (e , x , un , λ l → nl (late-echo x nin l)))) (ng y)
        (subst (λ w → ¬ w ⊑ z*) (φc-echo x) (img-off (_ , y , un′ , nl) m*)))

  liftβ : ∀ {z z*} → IB.Between z z* → SrcCut z z* → (∀ {y e} → P.Cc N y e → ¬ y ⊑ z) → Mark (E.CBd N) z* → IC.Between z z*
  liftβ btw (bs , _) = lift btw bs

  -- A late connect row is a body row or an echo, placed as there.
  putC : ∀ {z z*} → PB (OwnPut (β N) Pβ) z z* → PB SrcPut z z* → Mark (E.CBd N) z* → PB ConnPut z z*
  putC pbb pbs m* (inj₂ x) kz = pbs (inj₂ x) kz
  putC {z} pbb pbs m* (inj₁ ((e , y) , pl)) kz with put-split y pl
  ... | inj₁ (e′ , x , pl′) = pbb ((e′ , x) , pl′) kz
  ... | inj₂ (j , e′ , l₀ , x , refl , pl′ , refl) =
    ix0-first (pbs (inj₁ ((e′ , x) , pl′)) (≺-trans {j} {j ⊕ [ ix 0 ]} {z} (≺-ext j []) kz)) (put-off y pl m*)

  putC← : ∀ {z z*} → PA (OwnPut (β N) Pβ) z z* → PA SrcPut z z* → (∀ {y e} → P.Cc N y e → ¬ y ⊑ z) → PA ConnPut z z*
  putC← pab pas ng (inj₂ x) lz = pas (inj₂ x) lz
  putC← {z} {z*} pab pas ng (inj₁ ((e , y) , pl)) lz with put-split y pl
  ... | inj₁ (e′ , x , pl′) = pab ((e′ , x) , pl′) lz
  ... | inj₂ (j , e′ , l₀ , x , refl , pl′ , refl) =
    ix0-first (pas (inj₁ ((e′ , x) , pl′)) (≺-trans {l₀} {l₀ ⊕ [ ix 0 ]} {z*} (≺-ext l₀ []) lz)) (ng y)

  -- The connect's own position, against its rows and the environment.
  at-p : Btw ConnRow φc p p*
  at-p (inj₂ en) = env-p en
  at-p {k} (inj₁ o@(_ , y , _ , _)) =
    (λ lt → ⊥-elim (≺-absurd {k} {p} lt (rows-after y)))
    , (λ lt → ⊥-elim (≺-irrefl {φc k} (≺-≼-≺ {φc k} {p*} {φc k} lt (img-after o))))

  at-p-put : PB ConnPut p p* × PA ConnPut p p*
  at-p-put = before , after
    where
      before : PB ConnPut p p*
      before (inj₂ en) lt               = proj₁ env-put-p en lt
      before {k} (inj₁ ((_ , y) , _)) lt = ⊥-elim (≺-absurd {k} {p} lt (rows-after y))

      after : PA ConnPut p p*
      after (inj₂ en) lt                    = proj₂ env-put-p en lt
      after {l = l} (inj₁ ((_ , y) , pl)) lt = ⊥-elim (≺-irrefl {l} (≺-≼-≺ {l} {p*} {l} lt (put-after y pl)))

  -- ALIVE TOGETHER: the body's ends are images, cutting the pair alike.
  al→ : ∀ {z z*} → Btw (Own (β N) Lβ) φβ z z* → (∀ {y e} → E.Cc N y e → ¬ y ⊑ z*) → P.Al N z → E.Al N z*
  al→ {z} {z*} bb ng* al {c*} x* with end← x*
  ... | c , x , nl , refl with ≼-or-≻ z* (φβ c)
  ...   | inj₂ lt = ⊥-elim (≺-absurd {z} {c} (al x) (proj₂ (bb (end , x , _ , nl)) lt))
  ...   | inj₁ le with ≼-split {z*} {φβ c} le
  ...     | inj₁ lt   = lt
  ...     | inj₂ refl = ⊥-elim (ng* (Connecting.body x*) (⊑-refl z*))

  al← : ∀ {z z*} → Btw (Own (β N) Lβ) φβ z z* → (∀ {y e} → P.Cc N y e → ¬ y ⊑ z) → E.Al N z* → P.Al N z
  al← {z} {z*} bb ng al* {c} x with end→ x
  ... | nl , x* with ≼-or-≻ z c
  ...   | inj₂ lt = ⊥-elim (≺-absurd {z*} {φβ c} (al* x*) (proj₁ (bb (end , x , _ , nl)) lt))
  ...   | inj₁ le with ≼-split {z} {c} le
  ...     | inj₁ lt   = lt
  ...     | inj₂ refl = ⊥-elim (ng (Connecting.body x) (⊑-refl z))
