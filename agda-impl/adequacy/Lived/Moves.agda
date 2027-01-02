{-# OPTIONS --safe --guardedness #-}

-- THE LIVE RUN BESIDE THE KEY-ORDERED CHAIN.  Its frames are the pushed
-- loop's, with what a cold does as it returns between them (`Loops`); its
-- leaves are sane; and, its cells read, it is where the chain reaches
-- (`Rel`).  From there some turns later (`Goes`) either a call has
-- returned, or the chain has taken its next step (`Next`).
open import operation.driver.Scripted using (Memory; module Scripted)
open import operation.driver.Pure using (PureObs; module Machine)
open import Data.List using (List; []; _∷_; [_]; _++_; length)

module adequacy.Lived.Moves (V : Memory) (R : Set) (o : PureObs [] R) where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _<_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import denotation.Position using (Pos; Instant)
open import operation.Key using (Key)
open import operation.Live using (returned)
open import adequacy.KeyOrder using (module Driver)
open import adequacy.Pushed.Keeps using (One)
open import adequacy.Pushed.Reach using (Reached)
import adequacy.Pushed.Stack as Pushed
import adequacy.Lived.Stack as Lived
open import adequacy.Lived.Sane V R using (Level; level; within; between; Sane; everyK)
open import adequacy.Lived.Turn V R using (K; halt-same; shuts-as)

open Memory V using (Mem)
open Scripted V R using (Made; Sim; sim; module Liveᴹ)
open Liveᴹ using (Conf; Shown; cp; poke)
private
  module Lᴸ = Scripted.Live.Loop V R
module P = Pushed.Stack R
module L = Lived V R

------------------------------------------------------------------------
-- Turns

-- A live run stopped: its frames, its machine, its memory.
record Live : Set₁ where
  constructor live
  field
    calls : List L.Frame
    conf  : Conf R
    mem   : Mem

-- One turn on, showing `r`.
record Turn (r : Shown R) (x y : Live) : Set₁ where
  constructor turn
  field
    run : ∀ n h rs f → Σ Bool λ h′ → L.exec (suc n) (Live.calls x) (sim (Live.conf x) (Live.mem x) h rs f) ≡ L.exec n (Live.calls y) (sim (Live.conf y) (Live.mem y) h′ (rs ++ r) n)

-- No turn: what the driver does as calls return.
record Free (x y : Live) : Set₁ where
  constructor free
  field
    run : ∀ n h rs f → Σ Bool λ h′ → L.exec n (Live.calls x) (sim (Live.conf x) (Live.mem x) h rs f) ≡ L.exec n (Live.calls y) (sim (Live.conf y) (Live.mem y) h′ rs f)

-- Some turns on, the last showing `r`.
data Goes (r : Shown R) (x y : Live) : Set₁ where
  one   : Turn r x y → Goes r x y
  _then_ : ∀ {z} → Turn [] x z → Goes r z y → Goes r x y

infixr 5 _then_ _⟫_

-- Turns after turns, showing nothing until the last.
_⟫_ : ∀ {r x y z} → Goes [] x y → Goes r y z → Goes r x z
one t      ⟫ g = t then g
(t then h) ⟫ g = t then (h ⟫ g)

freely : ∀ {r x y z} → Turn r x y → Free y z → Turn r x z
freely {r} (turn t) (free f) = turn λ n h rs g → proj₁ (f n (proj₁ (t n h rs g)) (rs ++ r) n) , trans (proj₂ (t n h rs g)) (proj₂ (f n (proj₁ (t n h rs g)) (rs ++ r) n))

-- A frame whose return takes a turn.
Timed : L.Frame → Set
Timed (L.shuts _ _) = ⊥
Timed (L.halts _)   = ⊥
Timed L.frees       = ⊥
Timed _             = ⊤

turned-on : ∀ {g gs fs k m k′ m′ r} → Timed g → (h⁺ : Bool → Bool) → (∀ h rs n → L.turned g (sim k m h rs n) ≡ (gs , sim k′ m′ (h⁺ h) (rs ++ r) n))
          → Turn r (live (g ∷ fs) k m) (live (gs ++ fs) k′ m′)
turned-on {g} {gs} {fs} {k} {m} {k′} {m′} {r} tm h⁺ e = turn λ n h rs f → h⁺ h , trans (by n h rs f g tm) (cong (λ x → L.exec n (proj₁ x ++ fs) (proj₂ x)) (e h rs n))
  where
    by : ∀ n h rs f g → Timed g → L.exec (suc n) (g ∷ fs) (sim k m h rs f) ≡ L.exec n (proj₁ (L.turned g (sim k m h rs n)) ++ fs) (proj₂ (L.turned g (sim k m h rs n)))
    by _ _ _ _ (L.settle _)  _ = refl
    by _ _ _ _ (L.push _)    _ = refl
    by _ _ _ _ (L.burst _ _) _ = refl
    by _ _ _ _ L.drains      _ = refl
    by _ _ _ _ L.ticks       _ = refl

-- One that shows nothing.
quietly : ∀ {g gs fs k m k′ m′} → Timed g → (h⁺ : Bool → Bool) → (∀ h rs n → L.turned g (sim k m h rs n) ≡ (gs , sim k′ m′ (h⁺ h) rs n))
        → Turn [] (live (g ∷ fs) k m) (live (gs ++ fs) k′ m′)
quietly tm h⁺ e = turned-on tm h⁺ λ h rs n → trans (e h rs n) (cong (λ x → _ , sim _ _ (h⁺ h) x n) (sym (++-identityʳ rs)))

shut-free : ∀ {A} {r : Made A} {π ls k m} → Free (live (L.shuts r π ∷ ls) k m) (live ls k (L.inCell r returned m))
shut-free {r = r} {π} {ls} {k} {m} = free λ n h rs f → h , cong (λ x → L.exec n ls (sim k x h rs f)) (shuts-as r (Lᴸ.asked (poke π k)) m)

frees-free : ∀ {ls k m} → Free (live (L.frees ∷ ls) k m) (live ls k m)
frees-free = free λ n h rs f → false , refl

------------------------------------------------------------------------
-- Frames

-- A cold to stop once its completion settles.
data Halts : List L.Frame → Set₁ where
  none : Halts []
  halt : ∀ {A} (r : Made A) → Halts (L.halts r ∷ [])

halts-free : ∀ {hs ls k m} → Halts hs → Free (live (hs ++ ls) k m) (live ls k m)
halts-free none = free λ n h rs f → h , refl
halts-free {ls = ls} {k} {m} (halt r) = free λ n h rs f → h , cong (λ x → L.exec n ls (sim k x h rs f)) (halt-same r m)

-- The loops still running, innermost first: each cold's first frame, and
-- the instant's ends.
data Loops : List L.Frame → List P.Frame → List Level → Set₁ where
  ends  : Loops (L.drains ∷ L.frees ∷ L.ticks ∷ []) (P.burst nothing ∷ []) []
  first : ∀ {A hs ls fs Lv} (r : Made A) π p b → Halts hs → Loops ls fs Lv
        → Loops (L.burst r π ∷ L.shuts r π ∷ L.settle b ∷ hs ++ ls) (P.burst (just p) ∷ P.settle b ∷ fs) (level r π p ∷ Lv)

level-in : ∀ {ls fs Lv l} → Loops ls fs Lv → l ∈ Lv → P.burst (just (Level.from l)) ∈ fs
level-in (first r π p b h L) (here refl) = here refl
level-in (first r π p b h L) (there i)   = there (there (level-in L i))

-- A live run, and where the chain reaches: settling, in a loop of pushes,
-- between arrivals, or done.
data Rel : Live → Shown R → Machine.Conf R → Set₁ where
  settling : ∀ {I b hs ls fs Lv k m rs k₀} → Halts hs → Loops ls fs Lv → Sane (within I) Lv m (everyK k) → Reached o I rs (P.settle b ∷ fs) k₀ (K m k)
           → Rel (live (L.settle b ∷ hs ++ ls) k m) rs k₀
  looping  : ∀ {I ls fs Lv k m rs k₀} → Loops ls fs Lv → Sane (within I) Lv m (everyK k) → Reached o I rs fs k₀ (K m k) → Rel (live ls k m) rs k₀
  ticking  : ∀ {I k m rs k₀} → Sane between [] m (everyK k) → Reached o I rs (P.burst nothing ∷ []) k₀ (K m k) → Rel (live (L.ticks ∷ []) k m) rs k₀
  done     : ∀ {I k m rs k₀} → Reached o I rs [] k₀ (K m k) → Rel (live [] k m) rs k₀

open Driver R using (outcome)

data Next (x : Live) (rs : Shown R) (k₀ : Machine.Conf R) : Set₁ where
  stops : Live.calls x ≡ [] → Driver.step R k₀ ≡ Driver.drained → Next x rs k₀
  falls : ∀ {y} → Goes [] x y → length (Live.calls y) < length (Live.calls x) → Rel y rs k₀ → Next x rs k₀
  steps : ∀ {y r t k₁} → Goes r x y → Driver.step R k₀ ≡ outcome r t k₁ → One r → Rel y (rs ++ r) k₁ → Next x rs k₀
  ends  : ∀ {y p} → Goes [ (p , cp) ] x y → Driver.step R k₀ ≡ Driver.complete p → Next x rs k₀
