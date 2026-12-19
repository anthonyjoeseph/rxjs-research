{-# OPTIONS --guardedness #-}

-- A JOIN OVER CORRESPONDING PARTS CORRESPONDS: flatMap's merge, switch and
-- exhaust and bounded merge, a lane per outer value, none begun, an end
-- handing its place on where `Hand` holds.
--
-- A join's boundaries are `simultaneous.HorizonJoin`'s.
--
-- A join's own rows are its outer's at their places, its lanes' at
-- theirs, and each value's marker at its first child.  So a join row
-- orders against a pair as its part's row (`JoinPair.lift`).  A boundary
-- has its part's partner: the outer's, or the lane of the value's image,
-- whose cut the policy decides alike from rows cut alike (`cut→`, `cut←`).
--
-- WHAT THE PARTS OWE, as parameters: their correspondences, a lane's for
-- each value and its image; the facts about two parts at once, that one
-- part's rows cut the other's marks alike (`outer-lane`, `lane-outer`,
-- `lane-lane`); values and their running correspond; and the gaps every
-- former's boundaries keep from its rows.
module simultaneous.HorizonJoinPair where

open import Data.Empty using (⊥)
open import Data.List using ([_])
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_; yes; no)

open import denotation.Position using (Pos; ix; _⊕_; _≟ᵖ_)
open import denotation.EmissionSet using (Ev; out; end; skip; EmissionSet; _≺_; module Joining)
open import denotation.Laws.Worlds using (_⊑_)
open import simultaneous.Horizon using (Tag; free; held)
open import simultaneous.HorizonCorr using (Btw; PB; PA; Own; OwnPut; _∪_; _∪²_; module Inter; first-child)
open import simultaneous.HorizonConn using (Mark; mark; mark-q; retarget)
open import simultaneous.HorizonJoin using (module JoinBd)

module JoinPair {A B X Y : Set}
  (Lane : Pos → A → EmissionSet B) (o : EmissionSet A) (Over Runs : Pos → Set) (Cut : Pos → Pos → Set)
  (Lane* : Pos → X → EmissionSet Y) (o* : EmissionSet X) (Over* Runs* : Pos → Set) (Cut* : Pos → Pos → Set)
  -- the ends that hand a lane's place on, on each side
  (Hand Hand* : Pos → Set)
  (Bdo : Pos → Tag → Set) (BdL : Pos → A → Pos → Tag → Set)
  (Bdo* : Pos → Tag → Set) (BdL* : Pos → X → Pos → Tag → Set)
  -- the environment, and each part's map, late rows and placements
  (Env : Pos → Set) (EnvPut : Pos → Pos → Set)
  (φo φj : Pos → Pos) (φL : Pos → A → Pos → Pos)
  (Lo Lj : Pos → Set) (Ll : Pos → A → Pos → Set)
  (Po Pj : Pos → Pos → Set) (PL : Pos → A → Pos → Pos → Set)
  where
  module J  = Joining Lane o (λ _ _ → ⊥) Over Runs Cut Hand
  module J* = Joining Lane* o* (λ _ _ → ⊥) Over* Runs* Cut* Hand*

  JBd : Pos → Tag → Set
  JBd = JoinBd.JBd o Runs Cut Bdo BdL

  JBd* : Pos → Tag → Set
  JBd* = JoinBd.JBd o* Runs* Cut* Bdo* BdL*

  open JoinBd using (outerB; laneB; laneH)

  ORow : Pos → Set
  ORow = Own o Lo ∪ Env

  OPut : Pos → Pos → Set
  OPut = OwnPut o Po ∪² EnvPut

  LRow : Pos → A → Pos → Set
  LRow q a = Own (Lane q a) (Ll q a) ∪ Env

  LPut : Pos → A → Pos → Pos → Set
  LPut q a = OwnPut (Lane q a) (PL q a) ∪² EnvPut

  JRow : Pos → Set
  JRow = Own J.JoinT Lj ∪ Env

  JPut : Pos → Pos → Set
  JPut = OwnPut J.JoinT Pj ∪² EnvPut

  module IO = Inter ORow φo OPut Bdo Bdo*
  module IL (q : Pos) (a : A) (q* : Pos) (a* : X) = Inter (LRow q a) (φL q a) (LPut q a) (BdL q a) (BdL* q* a*)
  module IJ = Inter JRow φj JPut JBd JBd*

  -- Every lane's rows, cut alike.
  Lanes : Pos → Pos → Set
  Lanes z z* = ∀ {q a} → o q (out a) → Btw (Own (Lane q a) (Ll q a)) (φL q a) z z*

  LanesP : Pos → Pos → Set
  LanesP z z* = ∀ {q a} → o q (out a) → PB (OwnPut (Lane q a) (PL q a)) z z*

  LanesA : Pos → Pos → Set
  LanesA z z* = ∀ {q a} → o q (out a) → PA (OwnPut (Lane q a) (PL q a)) z z*

  module Pair
    -- what more each part's partners cut alike
    (Xo : Pos → Pos → Set₁) (XL : Pos → A → Pos → Pos → Set₁)
    (Co : IO.BCorrX Xo)
    -- a value's image is a value, running alike, and their lanes correspond
    (val→ : ∀ {q a} → o q (out a) → Σ X λ a* → o* (φo q) (out a*))
    (val← : ∀ {q* a*} → o* q* (out a*) → Σ Pos λ q → Σ A λ a → o q (out a) × q* ≡ φo q)
    (runs→ : ∀ {q a} → o q (out a) → Runs q → Runs* (φo q))
    (runs← : ∀ {q a} → o q (out a) → Runs* (φo q) → Runs q)
    (o-func : ∀ {q a a′} → o q (out a) → o q (out a′) → a ≡ a′)
    (CL : ∀ {q a a*} → o q (out a) → o* (φo q) (out a*) → IL.BCorrX q a (φo q) a* (XL q a))
    -- one map: the join reads each part's rows and the environment as they do
    (φj-outer : ∀ {k e} → o k e → (∀ {a} → ¬ e ≡ out a) → φj k ≡ φo k)
    (φj-val : ∀ {q a} → o q (out a) → φj (q ⊕ [ ix 0 ]) ≡ φo q ⊕ [ ix 0 ])
    (φj-lane : ∀ {q a k e} → o q (out a) → Lane q a k e → φj k ≡ φL q a k)
    (φj-env : ∀ {k} → Env k → φj k ≡ φo k)
    (φL-env : ∀ {q a k} → Env k → φL q a k ≡ φo k)
    (nl-out : ∀ {q a} → o q (out a) → ¬ Lo q)
    (late-outer : ∀ {k} → Lo k → Lj k)
    (late-lane : ∀ {q a k e} → o q (out a) → Lane q a k e → Ll q a k → Lj k)
    (put-split : ∀ {k e l} → J.JoinT k e → Pj k l
               → (Σ (Ev A) λ e′ → o k e′ × Po k l) ⊎ (Σ Pos λ q → Σ A λ a → Σ (Ev B) λ e′ → o q (out a) × Lane q a k e′ × PL q a k l))
    (img-val : ∀ {q a} → o q (out a) → Σ (Ev Y) (J*.JoinT (φj (q ⊕ [ ix 0 ]))))
    -- a hand-off's row under its lane's end, imaged under the end's image
    (φj-hand : ∀ {q a c} → o q (out a) → Lane q a c end → Hand c → φj (c ⊕ [ ix 0 ]) ≡ φL q a c ⊕ [ ix 0 ])
    (img-hand : ∀ {q a c} → o q (out a) → Lane q a c end → Hand c → Σ (Ev Y) (J*.JoinT (φj (c ⊕ [ ix 0 ]))))
    (nl-hand : ∀ {q a c} → o q (out a) → Lane q a c end → Hand c → ¬ Ll q a c)
    -- no join row lies over a part's boundary, or a connect one waits on
    (gap-o  : ∀ {b g y e} → Bdo b g → J.JoinT y e → ¬ y ⊑ b)
    (gap-o* : ∀ {b g y e} → Bdo* b g → J*.JoinT y e → ¬ y ⊑ b)
    (held-o  : ∀ {b q y e} → Bdo b (held q) → J.JoinT y e → ¬ y ⊑ q)
    (held-o* : ∀ {b q y e} → Bdo* b (held q) → J*.JoinT y e → ¬ y ⊑ q)
    (gap-l  : ∀ {q a b g y e} → o q (out a) → BdL q a b g → J.JoinT y e → ¬ y ⊑ b)
    (gap-l* : ∀ {q a b g y e} → o* q (out a) → BdL* q a b g → J*.JoinT y e → ¬ y ⊑ b)
    (held-l  : ∀ {q a b r y e} → o q (out a) → BdL q a b (held r) → J.JoinT y e → ¬ y ⊑ r)
    (held-l* : ∀ {q a b r y e} → o* q (out a) → BdL* q a b (held r) → J*.JoinT y e → ¬ y ⊑ r)
    (held-in-l  : ∀ {q a b r} → o q (out a) → BdL q a b (held r) → r ≺ b)
    (held-in-l* : ∀ {q a b r} → o* q (out a) → BdL* q a b (held r) → r ≺ b)
    -- a lane is cut alike, and stays cut
    (cut→ : ∀ {q a z z*} → o q (out a) → IJ.Between z z* → (∀ {y e} → J.JoinT y e → ¬ y ⊑ z) → (∀ {y e} → J*.JoinT y e → ¬ y ⊑ z*)
          → ¬ Cut q z → ¬ Cut* (φo q) z*)
    (cut← : ∀ {q a z z*} → o q (out a) → IJ.Between z z* → (∀ {y e} → J.JoinT y e → ¬ y ⊑ z) → (∀ {y e} → J*.JoinT y e → ¬ y ⊑ z*)
          → ¬ Cut* (φo q) z* → ¬ Cut q z)
    (cut-up  : ∀ {q k k′} → Cut q k → k ≺ k′ → Cut q k′)
    (cut-up* : ∀ {q k k′} → Cut* q k → k ≺ k′ → Cut* q k′)
    -- each part's rows cut the other parts' marks alike
    (outer-lane : ∀ {z z*} → Mark Bdo z → Mark Bdo* z* → IO.Between z z* → Xo z z* → Lanes z z*)
    (outer-lane-put : ∀ {z z*} → Mark Bdo z → Mark Bdo* z* → IO.PutBefore z z* → Xo z z* → LanesP z z*)
    (outer-lane-put← : ∀ {z z*} → Mark Bdo z → Mark Bdo* z* → IO.PutAfter z z* → Xo z z* → LanesA z z*)
    (lane-outer : ∀ {q a a* z z*} → o q (out a) → o* (φo q) (out a*) → Mark (BdL q a) z → Mark (BdL* (φo q) a*) z*
                → IL.Between q a (φo q) a* z z* → XL q a z z* → Btw (Own o Lo) φo z z*)
    (lane-outer-put : ∀ {q a a* z z*} → o q (out a) → o* (φo q) (out a*) → Mark (BdL q a) z → Mark (BdL* (φo q) a*) z*
                    → IL.PutBefore q a (φo q) a* z z* → XL q a z z* → PB (OwnPut o Po) z z*)
    (lane-outer-put← : ∀ {q a a* z z*} → o q (out a) → o* (φo q) (out a*) → Mark (BdL q a) z → Mark (BdL* (φo q) a*) z*
                     → IL.PutAfter q a (φo q) a* z z* → XL q a z z* → PA (OwnPut o Po) z z*)
    (lane-lane : ∀ {q a a* z z*} → o q (out a) → o* (φo q) (out a*) → Mark (BdL q a) z → Mark (BdL* (φo q) a*) z*
               → IL.Between q a (φo q) a* z z* → XL q a z z* → ∀ {q′ a′} → o q′ (out a′) → ¬ q′ ≡ q → Btw (Own (Lane q′ a′) (Ll q′ a′)) (φL q′ a′) z z*)
    (lane-lane-put : ∀ {q a a* z z*} → o q (out a) → o* (φo q) (out a*) → Mark (BdL q a) z → Mark (BdL* (φo q) a*) z*
                   → IL.PutBefore q a (φo q) a* z z* → XL q a z z* → ∀ {q′ a′} → o q′ (out a′) → ¬ q′ ≡ q → PB (OwnPut (Lane q′ a′) (PL q′ a′)) z z*)
    (lane-lane-put← : ∀ {q a a* z z*} → o q (out a) → o* (φo q) (out a*) → Mark (BdL q a) z → Mark (BdL* (φo q) a*) z*
                    → IL.PutAfter q a (φo q) a* z z* → XL q a z z* → ∀ {q′ a′} → o q′ (out a′) → ¬ q′ ≡ q → PA (OwnPut (Lane q′ a′) (PL q′ a′)) z z*)
    where
    open Inter.BCorrX Co renaming (to to toO; from to fromO)

    -- A JOIN ROW ORDERS AS ITS PART'S ROW.
    lift : ∀ {z z*} → IO.Between z z* → Lanes z z*
         → (∀ {y e} → J.JoinT y e → ¬ y ⊑ z) → (∀ {y e} → J*.JoinT y e → ¬ y ⊑ z*) → IJ.Between z z*
    lift {z} {z*} bo bl ng ng* {k} (inj₂ en) = retarget {k} {z} {z*} (φj-env en) (bo (inj₂ en))
    lift {z} {z*} bo bl ng ng* (inj₁ (_ , y@(Joining.val {q} {a} x) , un , nl)) =
      retarget {q ⊕ [ ix 0 ]} {z} {z*} (φj-val x)
        (first-child {q} {φo q} {z} {z*} (bo (inj₁ (out a , x , _ , nl-out x))) (ng y)
          (subst (λ w → ¬ w ⊑ z*) (φj-val x) (ng* (proj₂ (img-val x)))))
    lift {z} {z*} bo bl ng ng* {k} (inj₁ (_ , Joining.step x , _ , nl)) =
      retarget {k} {z} {z*} (φj-outer x (λ ())) (bo (inj₁ (skip , x , _ , λ l → nl (late-outer l))))
    lift bo bl ng ng* (inj₁ (_ , Joining.opin _ , () , _))
    lift {z} {z*} bo bl ng ng* {k} (inj₁ (_ , Joining.oend x _ , _ , nl)) =
      retarget {k} {z} {z*} (φj-outer x (λ ())) (bo (inj₁ (end , x , _ , λ l → nl (late-outer l))))
    lift {z} {z*} bo bl ng ng* {k} (inj₁ (_ , Joining.opass x _ , _ , nl)) =
      retarget {k} {z} {z*} (φj-outer x (λ ())) (bo (inj₁ (end , x , _ , λ l → nl (late-outer l))))
    lift {z} {z*} bo bl ng ng* {k} (inj₁ (e , Joining.lane x _ y _ _ , un , nl)) =
      retarget {k} {z} {z*} (φj-lane x y) (bl x (e , y , un , λ l → nl (late-lane x y l)))
    lift {z} {z*} bo bl ng ng* {k} (inj₁ (_ , Joining.lend x _ y _ _ _ , _ , nl)) =
      retarget {k} {z} {z*} (φj-lane x y) (bl x (end , y , _ , λ l → nl (late-lane x y l)))
    lift {z} {z*} bo bl ng ng* {k} (inj₁ (_ , Joining.lpass x _ y _ _ _ , _ , nl)) =
      retarget {k} {z} {z*} (φj-lane x y) (bl x (end , y , _ , λ l → nl (late-lane x y l)))
    lift {z} {z*} bo bl ng ng* (inj₁ (_ , y@(Joining.hand {c = c} x _ yl _ h) , _ , _)) =
      retarget {c ⊕ [ ix 0 ]} {z} {z*} (φj-hand x yl h)
        (first-child {c} {φL _ _ c} {z} {z*} (bl x (end , yl , _ , nl-hand x yl h)) (ng y)
          (subst (λ w → ¬ w ⊑ z*) (φj-hand x yl h) (ng* (proj₂ (img-hand x yl h)))))
    lift bo bl ng ng* (inj₁ (_ , Joining.left _ _ _ _ _ , () , _))
    lift bo bl ng ng* (inj₁ (_ , Joining.run () _ , _ , _))
    lift bo bl ng ng* (inj₁ (_ , Joining.rend () _ _ , _ , _))
    lift bo bl ng ng* (inj₁ (_ , Joining.rpass () _ _ , _ , _))
    lift bo bl ng ng* (inj₁ (_ , Joining.rhand () _ , _ , _))

    -- A late join row is its outer's or a lane's, placed as there.
    putJ : ∀ {z z*} → IO.PutBefore z z* → LanesP z z* → IJ.PutBefore z z*
    putJ po pl (inj₂ x) kz = po (inj₂ x) kz
    putJ po pl (inj₁ ((e , y) , p)) kz with put-split y p
    ... | inj₁ (e′ , x , p′) = po (inj₁ ((e′ , x) , p′)) kz
    ... | inj₂ (q , a , e′ , x , y′ , p′) = pl x ((e′ , y′) , p′) kz

    putJ← : ∀ {z z*} → IO.PutAfter z z* → LanesA z z* → IJ.PutAfter z z*
    putJ← po pl (inj₂ x) lz = po (inj₂ x) lz
    putJ← po pl (inj₁ ((e , y) , p)) lz with put-split y p
    ... | inj₁ (e′ , x , p′) = po (inj₁ ((e′ , x) , p′)) lz
    ... | inj₂ (q , a , e′ , x , y′ , p′) = pl x ((e′ , y′) , p′) lz

    -- At a lane's mark: its own rows, and every other lane's.
    lanes-at : ∀ {q a z z*} → o q (out a) → Btw (Own (Lane q a) (Ll q a)) (φL q a) z z*
             → (∀ {q′ a′} → o q′ (out a′) → ¬ q′ ≡ q → Btw (Own (Lane q′ a′) (Ll q′ a′)) (φL q′ a′) z z*) → Lanes z z*
    lanes-at {q} x own other {q′} x′ with q′ ≟ᵖ q
    ... | no ne = other x′ ne
    ... | yes refl with o-func x′ x
    ...   | refl = own

    lanes-at-put : ∀ {q a z z*} → o q (out a) → PB (OwnPut (Lane q a) (PL q a)) z z*
                 → (∀ {q′ a′} → o q′ (out a′) → ¬ q′ ≡ q → PB (OwnPut (Lane q′ a′) (PL q′ a′)) z z*) → LanesP z z*
    lanes-at-put {q} x own other {q′} x′ with q′ ≟ᵖ q
    ... | no ne = other x′ ne
    ... | yes refl with o-func x′ x
    ...   | refl = own

    lanes-at-put← : ∀ {q a z z*} → o q (out a) → PA (OwnPut (Lane q a) (PL q a)) z z*
                  → (∀ {q′ a′} → o q′ (out a′) → ¬ q′ ≡ q → PA (OwnPut (Lane q′ a′) (PL q′ a′)) z z*) → LanesA z z*
    lanes-at-put← {q} x own other {q′} x′ with q′ ≟ᵖ q
    ... | no ne = other x′ ne
    ... | yes refl with o-func x′ x
    ...   | refl = own

    liftO : ∀ {z z*} → Mark Bdo z → Mark Bdo* z* → IO.Between z z* → Xo z z*
          → (∀ {y e} → J.JoinT y e → ¬ y ⊑ z) → (∀ {y e} → J*.JoinT y e → ¬ y ⊑ z*) → IJ.Between z z*
    liftO m m* btw xo = lift btw (outer-lane m m* btw xo)

    liftL : ∀ {q a a* z z*} → o q (out a) → o* (φo q) (out a*) → Mark (BdL q a) z → Mark (BdL* (φo q) a*) z*
          → IL.Between q a (φo q) a* z z* → XL q a z z*
          → (∀ {y e} → J.JoinT y e → ¬ y ⊑ z) → (∀ {y e} → J*.JoinT y e → ¬ y ⊑ z*) → IJ.Between z z*
    liftL {q} {a} {a*} {z} {z*} x x* m m* btw xl =
      lift (btw-o) (lanes-at x (λ r → btw (inj₁ r)) (lane-lane x x* m m* btw xl))
      where
        btw-o : IO.Between z z*
        btw-o (inj₁ r) = lane-outer x x* m m* btw xl r
        btw-o {k} (inj₂ en) = retarget {k} {z} {z*} (sym (φL-env en)) (btw (inj₂ en))

    putL : ∀ {q a a* z z*} → o q (out a) → o* (φo q) (out a*) → Mark (BdL q a) z → Mark (BdL* (φo q) a*) z*
         → IL.PutBefore q a (φo q) a* z z* → XL q a z z* → IJ.PutBefore z z*
    putL x x* m m* pb xl =
      putJ (λ { (inj₁ p) → lane-outer-put x x* m m* pb xl p ; (inj₂ p) → pb (inj₂ p) })
           (lanes-at-put x (λ p → pb (inj₁ p)) (lane-lane-put x x* m m* pb xl))

    putL← : ∀ {q a a* z z*} → o q (out a) → o* (φo q) (out a*) → Mark (BdL q a) z → Mark (BdL* (φo q) a*) z*
          → IL.PutAfter q a (φo q) a* z z* → XL q a z z* → IJ.PutAfter z z*
    putL← x x* m m* pa xl =
      putJ← (λ { (inj₁ p) → lane-outer-put← x x* m m* pa xl p ; (inj₂ p) → pa (inj₂ p) })
            (lanes-at-put← x (λ p → pa (inj₁ p)) (lane-lane-put← x x* m m* pa xl))

    -- THE PAIR, its pairs cutting alike whatever each part's pairs carry
    -- to (`xO`, `xL`).
    module CX {ℓ} (JX : Pos → Pos → Set ℓ) (xO : ∀ {z z*} → Xo z z* → JX z z*)
              (xL : ∀ {q a z z*} → o q (out a) → XL q a z z* → JX z z*) where
     tagO→ : ∀ {b b* g g*} → Bdo b g → Bdo* b* g* → IO.TagToX Xo g g* → IJ.TagToX JX g g*
     tagO→ _  _   IO.plain-free         = IJ.plain-free
     tagO→ bd bd* (IO.both-held btw xo) = IJ.both-held (liftO (mark-q bd) (mark-q bd*) btw xo (held-o bd) (held-o* bd*)) (xO xo)

     tagO← : ∀ {b b* g g*} → Bdo b g → Bdo* b* g* → IO.TagFromX Xo g g* → IJ.TagFromX JX g g*
     tagO← _  _   IO.elab-free          = IJ.elab-free
     tagO← bd bd* (IO.both-held btw xo) = IJ.both-held (liftO (mark-q bd) (mark-q bd*) btw xo (held-o bd) (held-o* bd*)) (xO xo)

     to : ∀ {b g} → JBd b g → Σ Pos λ b* → Σ Tag λ g* → JBd* b* g* × IJ.Between b b* × IJ.PutAfter b b* × JX b b* × IJ.TagToX JX g g*
     to (outerB bd) with toO bd
     ... | b* , g* , bd* , btw , pa , xo , tt =
       b* , g* , outerB bd* , liftO (mark bd) (mark bd*) btw xo (gap-o bd) (gap-o* bd*)
       , putJ← pa (outer-lane-put← (mark bd) (mark bd*) pa xo) , xO xo , tagO→ bd bd* tt
     to (laneB {q} {a} {b} x rn bd nc) with val→ x
     ... | a* , x* with Inter.BCorrX.to (CL x x*) bd
     ...   | b* , free , bd* , btw , pa , xl , _ =
       b* , free , laneB x* (runs→ x rn) bd* (cut→ x jb (gap-l x bd) (gap-l* x* bd*) nc) , jb , putL← x x* (mark bd) (mark bd*) pa xl , xL x xl , IJ.plain-free
       where jb = liftL x x* (mark bd) (mark bd*) btw xl (gap-l x bd) (gap-l* x* bd*)
     ...   | b* , held r* , bd* , btw , pa , xl , _ =
       b* , held r* , laneH x* (runs→ x rn) bd* (λ c → cut→ x jb (gap-l x bd) (gap-l* x* bd*) nc (cut-up* c (held-in-l* x* bd*))) , jb , putL← x x* (mark bd) (mark bd*) pa xl , xL x xl , IJ.plain-free
       where jb = liftL x x* (mark bd) (mark bd*) btw xl (gap-l x bd) (gap-l* x* bd*)
     to (laneH {q} {a} {b} {r} x rn bd nc) with val→ x
     ... | a* , x* with Inter.BCorrX.to (CL x x*) bd
     ...   | b* , _ , bd* , btw , pa , xl , IL.both-held {q* = r*} btwr xr =
       b* , held r* , laneH x* (runs→ x rn) bd* (cut→ x jr (held-l x bd) (held-l* x* bd*) nc)
       , liftL x x* (mark bd) (mark bd*) btw xl (gap-l x bd) (gap-l* x* bd*) , putL← x x* (mark bd) (mark bd*) pa xl , xL x xl , IJ.both-held jr (xL x xr)
       where jr = liftL x x* (mark-q bd) (mark-q bd*) btwr xr (held-l x bd) (held-l* x* bd*)

     from : ∀ {b* g*} → JBd* b* g* → Σ Pos λ b → Σ Tag λ g → JBd b g × IJ.Between b b* × IJ.PutBefore b b* × JX b b* × IJ.TagFromX JX g g*
     from (outerB bd*) with fromO bd*
     ... | b , g , bd , btw , pb , xo , tf =
       b , g , outerB bd , liftO (mark bd) (mark bd*) btw xo (gap-o bd) (gap-o* bd*)
       , putJ pb (outer-lane-put (mark bd) (mark bd*) pb xo) , xO xo , tagO← bd bd* tf
     from (laneB {a = a*} x* rn* bd* nc*) with val← x*
     ... | q , a , x , refl with Inter.BCorrX.from (CL x x*) bd*
     ...   | b , free , bd , btw , pb , xl , _ =
       b , free , laneB x (runs← x rn*) bd (cut← x jb (gap-l x bd) (gap-l* x* bd*) nc*) , jb , putL x x* (mark bd) (mark bd*) pb xl , xL x xl , IJ.elab-free
       where jb = liftL x x* (mark bd) (mark bd*) btw xl (gap-l x bd) (gap-l* x* bd*)
     ...   | b , held r , bd , btw , pb , xl , _ =
       b , held r , laneH x (runs← x rn*) bd (λ c → cut← x jb (gap-l x bd) (gap-l* x* bd*) nc* (cut-up c (held-in-l x bd))) , jb , putL x x* (mark bd) (mark bd*) pb xl , xL x xl , IJ.elab-free
       where jb = liftL x x* (mark bd) (mark bd*) btw xl (gap-l x bd) (gap-l* x* bd*)
     from (laneH {a = a*} x* rn* bd* nc*) with val← x*
     ... | q , a , x , refl with Inter.BCorrX.from (CL x x*) bd*
     ...   | b , _ , bd , btw , pb , xl , IL.both-held {q = r} btwr xr =
       b , held r , laneH x (runs← x rn*) bd (cut← x jr (held-l x bd) (held-l* x* bd*) nc*)
       , liftL x x* (mark bd) (mark bd*) btw xl (gap-l x bd) (gap-l* x* bd*) , putL x x* (mark bd) (mark bd*) pb xl , xL x xl , IJ.both-held jr (xL x xr)
       where jr = liftL x x* (mark-q bd) (mark-q bd*) btwr xr (held-l x bd) (held-l* x* bd*)

     corrX : IJ.BCorrX JX
     corrX = record { to = to ; from = from }
