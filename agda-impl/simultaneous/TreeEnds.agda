{-# OPTIONS --safe --guardedness #-}

-- EVERY BOUNDARY HOLDS AT OR BEFORE EVERY END (`Cuts.Ends`), former by
-- former.  A leaf has no boundary or no end past its listing; a spin no
-- end; a marker is no end; a one-to-one former keeps its child's ends.
--
-- A take ends at its child's end, or past a failing value, which no
-- boundary it keeps follows.  A connect ends where its body does: its
-- body's boundaries by the body's own, its source's because each is kept
-- only while the body is alive at its hold, its burst's because the body
-- runs past the connect.  A reader ends where its hot does, or past its
-- subscription when the hot ended before it.
--
-- A join ends where every part has: past the outer's end, which follows
-- every value, so past each running lane's end unless the lane was cut
-- first, and a lane is cut only past its kept boundaries.
module simultaneous.TreeEnds where

open import Data.Bool using (Bool; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; [_])
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; last; sub; ix; _⊕_)
open import denotation.EmissionSet using (EmissionSet; out; skip; end; pin; _≺_; _≼_; Ended; At; Superseded; Rejoin; shown; ended;
  late; module TakeWhile; module Joining; module Connecting; module Scan)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≺→≼; ≼-trans; ≼-≺-≺; ≺-≼-≺; ≼-or-≻; ≼-antisym)
open import denotation.Laws.Worlds using (InvAt; PinBy)
import quickcheck.Tabled as Tb
open import simultaneous.TableKit using (TR)
open import simultaneous.TableMap using (Mapped; tr-map→)
open import simultaneous.SpinKit using (sp→)
open import simultaneous.CutParts using (Marked)
open import simultaneous.Horizon using (Tag; free; held; hold; module Cuts; module SpinB; module TakeBd; module ConnBd)
open import simultaneous.HorizonJoin using (module JoinBd; module JoinJ)

open Scan using (ScanT; send)

------------------------------------------------------------------------
-- Leaves and one-to-one formers

-- Every value lies before the end.
val-end : ∀ {C : Set} {H s} {X : EmissionSet C} → InvAt H s X → ∀ {c q a} → X c end → X q (out a) → q ≺ c
val-end {X = X} I {c} {q} xc xq with ≼-or-≻ c q | ≼-or-≻ q c
... | inj₂ lt | _        = lt
... | inj₁ _  | inj₂ lt′ = ⊥-elim (loud (InvAt.quiet I xc xq lt′))
  where loud : ∀ {a} → PinBy c (out a) → ⊥
        loud (_ , () , _)
... | inj₁ le | inj₁ le′ = ⊥-elim (diff (InvAt.func I xc (subst (λ z → X z (out _)) (≼-antisym {q} {c} le′ le) xq)))
  where diff : ∀ {a} → end ≡ out a → ⊥
        diff ()

spin-ends : ∀ {X : Set} (p : Pos) → Cuts.Ends (SpinB.c {X} p) (SpinB.Bd {X} p)
spin-ends p _ x with sp→ x
... | _ , _ , _ , ()

mark-ends : ∀ {A : Set} (q : Pos) {c : ℕ → EmissionSet A} {Bd : ℕ → Pos → Tag → Set} → Cuts.Ends c Bd → Cuts.Ends (λ N → Marked q (c N)) Bd
mark-ends q E bd (inj₁ (_ , ()))
mark-ends q E bd (inj₂ x) = E bd x

-- A mapped end is its child's.
map-end : ∀ {A B : Set} (f : A → B) (m : Maybe (Tb.Listed A)) {k} → TR (Mapped f m) k end → TR m k end
map-end f m x with tr-map→ f m x
... | end   , x₀ , refl = x₀
... | out _ , _  , ()
... | skip  , _  , ()
... | pin _ , _  , ()

-- A scanned end is its child's.
scan-end : ∀ {X Y : Set} {f : Y → X → Y} {z : Y} {t : EmissionSet X} {y} → ScanT f z t y end → t y end
scan-end (send x) = x

------------------------------------------------------------------------
-- A take

module TakeE {A : Set} (incl : Bool) (keep : A → Bool) (c : ℕ → EmissionSet A) (Bd : ℕ → Pos → Tag → Set)
  (E : Cuts.Ends c Bd) where

  open TakeBd incl keep c Bd

  failed : ∀ {N q a h} → c N q (out a) → T (not (keep a)) → (q ⊕ [ last ]) ≺ h → Fl N h
  failed {q = q} {h = h} x nk lt = q , _ , x , nk , ≺-trans {q} {q ⊕ [ last ]} {h} (≺-ext q []) lt

  ends : Cuts.Ends (λ N → TakeWhile.TakeT incl keep (c N)) Bd′
  ends {g = free}   (_ , kp) (TakeWhile.stop x nk _) lt = kp (failed x nk lt)
  ends {g = held r} (_ , kp) (TakeWhile.stop x nk _) lt = kp (failed x nk lt)
  ends              (bd , _) (TakeWhile.tend x _)       = E bd x

------------------------------------------------------------------------
-- A connect

module ConnE {A B : Set} (p : Pos) (σ : ℕ → EmissionSet A) (β : ℕ → EmissionSet B) (Bdσ Bdβ : ℕ → Pos → Tag → Set)
  (Eβ : Cuts.Ends β Bdβ) (after : ∀ {N c e} → β N c e → p ≺ c) where

  open ConnBd p σ β Bdσ Bdβ

  ends : Cuts.Ends Cc CBd
  ends (bodyB bb)     (Connecting.body y) = Eβ bb y
  ends              (burstB _ _)           (Connecting.body {k = c} y) = ≺→≼ {p} {c} (after y)
  ends {b = b}      (echoB _ _ al)         (Connecting.body {k = c} y) = ≺→≼ {b} {c} (al y)
  ends              (keptB {q = q} _ _ al) (Connecting.body {k = c} y) = ≺→≼ {q} {c} (al y)

------------------------------------------------------------------------
-- A reader

rejoin-ends : ∀ {A : Set} (s : Pos) {h : ℕ → EmissionSet A} {Bd : ℕ → Pos → Tag → Set} → Cuts.Ends h Bd → Cuts.Ends (λ N → Rejoin s (h N)) Bd
rejoin-ends s E                 bd (shown _ () _)
rejoin-ends s E {N} {b} {g}     bd (ended {c} x _) =
  ≼-trans {hold g b} {c} {c ⊕ [ sub s ]} (E bd x) (≺→≼ {c} {c ⊕ [ sub s ]} (≺-ext c []))
rejoin-ends s E {N} {b} {g}     bd (late {c} x cs) =
  ≼-trans {hold g b} {s} {s ⊕ [ last ]} (≼-trans {hold g b} {c} {s} (E bd x) cs) (≺→≼ {s} {s ⊕ [ last ]} (≺-ext s []))

------------------------------------------------------------------------
-- A join

module JoinE {A B : Set} (Lane : Pos → A → EmissionSet B) (o : EmissionSet A) (Runs : Pos → Set) (Cut : Pos → Pos → Set)
  (Hand : Pos → Set) (Bdo : Pos → Tag → Set) (BdL : Pos → A → Pos → Tag → Set)
  (eo : ∀ {b g e} → Bdo b g → o e end → hold g b ≼ e)
  (eL : ∀ {q a} → o q (out a) → Runs q → ∀ {b g e} → BdL q a b g → Lane q a e end → hold g b ≼ e)
  (v-end : ∀ {c q a} → o c end → o q (out a) → q ≺ c)
  (sep : ∀ {q c h} → Cut q c → ¬ Cut q h → h ≼ c) where

  open Joining Lane o (λ _ _ → ⊥) (Ended o) Runs Cut Hand
  open JoinBd o Runs Cut Bdo BdL

  done : ∀ {e} → JoinT e end → Done e
  done (oend _ d)         = d
  done (lend _ _ _ _ _ d) = d
  done (lane _ _ _ _ ())
  done (run () _)
  done (rend () _ _)

  lanes : ∀ {q a b g e} → o q (out a) → Runs q → BdL q a b g → ¬ Cut q (hold g b) → Done e → hold g b ≼ e
  lanes {q} {a} {b} {g} {e} xq rq bl nc d eh = eL xq rq bl (proj₁ (proj₂ en)) (≼-≺-≺ {proj₁ en} {e} {hold g b} (proj₂ (proj₂ en)) eh)
    where
      ov : Ended o e
      ov = proj₁ d
      qe : q ≺ e
      qe = ≺-≼-≺ {q} {proj₁ ov} {e} (v-end (proj₁ (proj₂ ov)) xq) (proj₂ (proj₂ ov))
      en : Ended (Lane q a) e
      en = proj₂ d xq rq qe (λ ce → sep ce nc eh)

  ends : ∀ {b g e} → JBd b g → JoinT e end → hold g b ≼ e
  ends {b} {g} {e} (outerB bo) x = ≼-trans {hold g b} {proj₁ ov} {e} (eo bo (proj₁ (proj₂ ov))) (proj₂ (proj₂ ov))
    where ov = proj₁ (done x)
  ends (laneB xq rq bl nc) x = lanes xq rq bl nc (done x)
  ends (laneH xq rq bl nc) x = lanes xq rq bl nc (done x)

-- A join as `JoinJ` cuts it: each value's lane at its second child.
joinj-ends : ∀ {A B : Set} (o : ℕ → EmissionSet A) (Bdo : ℕ → Pos → Tag → Set) (L : A → Pos → ℕ → EmissionSet B)
             (BdL : A → Pos → ℕ → Pos → Tag → Set) (Runs : ℕ → Pos → Set) (Cut : ℕ → Pos → Pos → Set)
           → Cuts.Ends o Bdo → (∀ {N q a} → o N q (out a) → Cuts.EndsAt (L a (q ⊕ [ ix 1 ])) (BdL a (q ⊕ [ ix 1 ])) N)
           → (∀ {N c q a} → o N c end → o N q (out a) → q ≺ c) → (∀ {N q c h} → Cut N q c → ¬ Cut N q h → h ≼ c)
           → Cuts.Ends (JoinJ.Jc o L Runs Cut) (λ N → JoinBd.JBd (o N) (Runs N) (Cut N) (Bdo N) (λ q a → BdL a (q ⊕ [ ix 1 ]) N))
joinj-ends o Bdo L BdL Runs Cut eo eL ve sep {N} =
  JoinE.ends (At (λ a s → L a s N)) (o N) (Runs N) (Cut N) (λ _ → ⊥) (Bdo N) (λ q a → BdL a (q ⊕ [ ix 1 ]) N)
    eo (λ xq _ bl y → eL xq bl (proj₁ y)) ve sep

-- A switch cuts a lane at the next value, past every boundary it keeps.
sw-sep : ∀ {A : Set} {o : EmissionSet A} {q c h} → Superseded o q c → ¬ Superseded o q h → h ≼ c
sw-sep {q = q} {c} {h} (q′ , a′ , x , qq , qc) nh ch = nh (q′ , a′ , x , qq , ≺-trans {q′} {c} {h} qc ch)
