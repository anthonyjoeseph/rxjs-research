{-# OPTIONS --safe --guardedness #-}

-- A COMPOUND'S CUT IS ITS OPERATOR OVER ITS PARTS' CUTS.  A merge's cut
-- is the join of its outer's cut and its lanes' (`merge-tr→`,
-- `merge-tr←`, and the switch's and exhaust's likewise), a connect's the connect of its source's and its body's
-- (`conn-tr→`, `conn-tr←`).  Each is the listing's exactness read
-- against the parts' own tables as denotations (`simultaneous.ListTR`):
-- a listed table, truncated, holds the same rows.
module simultaneous.CutParts where

open import Data.List.Membership.Propositional using (_∈_)
open import Data.Empty using (⊥)
open import Data.List using (_∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (_+_)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Unit using (⊤)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (sym; subst)

open import Tree using (Obs; mergeᶠ; switchᶠ; exhaustᶠ; flatMap; connect)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; Den; coldAt; Ended; LaneOf; At; Superseded; module Joining; module Connecting;
  module ExhaustOn)
import denotation.EmissionSet as ES
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (Table)
open import quickcheck.Tabled.Exact using (conn-exact; truncate-exact)
open import quickcheck.Tabled.Exact.Base using (Exact; sound; complete)
open import simultaneous.Listing using (listC-is)
open import simultaneous.TableKit using (TR)
open import simultaneous.ListTR using (self-exact; ent; laneD; merge-tr; sw-tr; ex-tr; bounded-tr)
open import simultaneous.Cut using (Cut; srcL; bodyρ)
open import simultaneous.JoinLanes using (module MergeJ; module JoinJ; module CcJ)
open import simultaneous.Budget using (Run; Tab; defers; leaves)

------------------------------------------------------------------------
-- Tables

private
  ended-map : ∀ {X : Set} {t t′ : EmissionSet X} → (∀ {k e} → t k e → t′ k e) → ∀ {c} → Ended t c → Ended t′ c
  ended-map f (c₀ , x , cc) = c₀ , f x , cc

------------------------------------------------------------------------
-- Joins and connects over parts holding the same rows

-- An exhaust's cursor over two lane families holding the same rows.
cur-cong : ∀ {A B : Set} {L L′ : Pos → A → EmissionSet B} (o : EmissionSet A)
         → (∀ {q a k e} → L q a k e → L′ q a k e) → (∀ {q a k e} → L′ q a k e → L q a k e)
         → ∀ {q₁ q} → ExhaustOn.Cur L o q₁ q → ExhaustOn.Cur L′ o q₁ q
cur-cong o l→ l← (ExhaustOn.cur₀ x m)            = ExhaustOn.cur₀ x m
cur-cong o l→ l← (ExhaustOn.run c x l cq x₂ qq nx)   = ExhaustOn.run (cur-cong o l→ l← c) x (l→ l) cq x₂ qq nx
cur-cong o l→ l← (ExhaustOn.drop c x nd x₂ qq nx)    = ExhaustOn.drop (cur-cong o l→ l← c) x (λ l → nd (l← l)) x₂ qq nx

module JoinCong {A B : Set} {L L′ : Pos → A → EmissionSet B} {o o′ : EmissionSet A} {Over Over′ : Pos → Set}
  (Bg : EmissionSet B) (Runs Runs′ : Pos → Set) (Cut′ : Pos → Pos → Set) (Hand : Pos → Set)
  (l→ : ∀ {q a k e} → L q a k e → L′ q a k e) (l← : ∀ {q a k e} → L′ q a k e → L q a k e)
  (o→ : ∀ {k e} → o k e → o′ k e) (o← : ∀ {k e} → o′ k e → o k e)
  (ov→ : ∀ {c} → Over c → Over′ c) (ov← : ∀ {c} → Over′ c → Over c)
  (r→ : ∀ {q} → Runs q → Runs′ q) (r← : ∀ {q} → Runs′ q → Runs q) where

  private
    module J  = Joining L  o  Bg Over  Runs  Cut′ Hand
    module J′ = Joining L′ o′ Bg Over′ Runs′ Cut′ Hand

  done→ : ∀ {c} → J.Done c → J′.Done c
  done→ {c} (ov , ls) = ov→ ov , λ {q} {a} x r qc nc → ended-map {t = L q a} {t′ = L′ q a} (λ {k} {e} → l→ {q} {a} {k} {e}) {c} (ls {q} {a} (o← x) (r← r) qc nc)

  done← : ∀ {c} → J′.Done c → J.Done c
  done← {c} (ov , ls) = ov← ov , λ {q} {a} x r qc nc → ended-map {t = L′ q a} {t′ = L q a} (λ {k} {e} → l← {q} {a} {k} {e}) {c} (ls {q} {a} (o→ x) (r→ r) qc nc)

  to : ∀ {k e} → J.JoinT k e → J′.JoinT k e
  to (Joining.val x)                = Joining.val (o→ x)
  to (Joining.step x)               = Joining.step (o→ x)
  to (Joining.opin x)               = Joining.opin (o→ x)
  to (Joining.oend x d)             = Joining.oend (o→ x) (done→ d)
  to (Joining.opass x nd)           = Joining.opass (o→ x) (λ d → nd (done← d))
  to (Joining.lane x r l nc w)      = Joining.lane (o→ x) (r→ r) (l→ l) nc w
  to (Joining.lend x r l nc nh d)   = Joining.lend (o→ x) (r→ r) (l→ l) nc nh (done→ d)
  to (Joining.lpass x r l nc nh nd) = Joining.lpass (o→ x) (r→ r) (l→ l) nc nh (λ d → nd (done← d))
  to (Joining.hand x r l nc h)      = Joining.hand (o→ x) (r→ r) (l→ l) nc h
  to (Joining.left x r l nc ins)    = Joining.left (o→ x) (r→ r) (l→ l) nc ins
  to (Joining.run b w)              = Joining.run b w
  to (Joining.rend b nh d)          = Joining.rend b nh (done→ d)
  to (Joining.rpass b nh nd)        = Joining.rpass b nh (λ d → nd (done← d))
  to (Joining.rhand b h)            = Joining.rhand b h

  from : ∀ {k e} → J′.JoinT k e → J.JoinT k e
  from (Joining.val x)                = Joining.val (o← x)
  from (Joining.step x)               = Joining.step (o← x)
  from (Joining.opin x)               = Joining.opin (o← x)
  from (Joining.oend x d)             = Joining.oend (o← x) (done← d)
  from (Joining.opass x nd)           = Joining.opass (o← x) (λ d → nd (done→ d))
  from (Joining.lane x r l nc w)      = Joining.lane (o← x) (r← r) (l← l) nc w
  from (Joining.lend x r l nc nh d)   = Joining.lend (o← x) (r← r) (l← l) nc nh (done← d)
  from (Joining.lpass x r l nc nh nd) = Joining.lpass (o← x) (r← r) (l← l) nc nh (λ d → nd (done→ d))
  from (Joining.hand x r l nc h)      = Joining.hand (o← x) (r← r) (l← l) nc h
  from (Joining.left x r l nc ins)    = Joining.left (o← x) (r← r) (l← l) nc ins
  from (Joining.run b w)              = Joining.run b w
  from (Joining.rend b nh d)          = Joining.rend b nh (done← d)
  from (Joining.rpass b nh nd)        = Joining.rpass b nh (λ d → nd (done→ d))
  from (Joining.rhand b h)            = Joining.rhand b h

module ConnCong {A B : Set} (p : Pos) {σ σ′ : EmissionSet A} {β β′ : EmissionSet B}
  (s→ : ∀ {k e} → σ k e → σ′ k e) (s← : ∀ {k e} → σ′ k e → σ k e)
  (b→ : ∀ {k e} → β k e → β′ k e) (b← : ∀ {k e} → β′ k e → β k e) where

  private
    module C  = Connecting p σ  β
    module C′ = Connecting p σ′ β′

  to : ∀ {k e} → C.ConnT k e → C′.ConnT k e
  to (Connecting.body x)        = Connecting.body (b→ x)
  to (Connecting.burst x i)     = Connecting.burst (s→ x) i
  to (Connecting.echo x al u n) = Connecting.echo (s→ x) (λ y → al (b← y)) u n
  to (Connecting.kept x al n i) = Connecting.kept (s→ x) (λ y → al (b← y)) n i

  from : ∀ {k e} → C′.ConnT k e → C.ConnT k e
  from (Connecting.body x)        = Connecting.body (b← x)
  from (Connecting.burst x i)     = Connecting.burst (s← x) i
  from (Connecting.echo x al u n) = Connecting.echo (s← x) (λ y → al (b→ y)) u n
  from (Connecting.kept x al n i) = Connecting.kept (s← x) (λ y → al (b→ y)) n i

------------------------------------------------------------------------
-- A join's cut

module _ {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) {ρ : All Table Γ} p where
  private
    Lt Lc : Pos → A → EmissionSet B
    Lt = LaneOf (laneD (3 + leaves n) (defers n) f ρ)
    Lc = JoinJ.Lane (Cut n s ρ p) (λ a q → Cut n (f a) ρ q) (λ _ → ⊤) (λ _ _ → ⊥)

    -- A lane read off its listing, truncated, holds that listing's rows.
    lt→ : ∀ {q a k e} → Lt q a k e → Lc q a k e
    lt→ l = proj₁ (proj₁ l) , proj₂ l

    lt← : ∀ {q a k e} → Lc q a k e → Lt q a k e
    lt← {q} {a} l = ent (proj₁ l) , proj₂ l

  -- An exhaust runs the same values over either.
  ex-run→ : ∀ {q} → ExhaustOn.Run Lt (Cut n s ρ p) q → ExhaustOn.Run (At (λ a q′ → Cut n (f a) ρ q′)) (Cut n s ρ p) q
  ex-run→ = cur-cong (Cut n s ρ p) (λ {q} {a} {k} {e} → lt→ {q} {a} {k} {e}) (λ {q} {a} {k} {e} → lt← {q} {a} {k} {e})

  ex-run← : ∀ {q} → ExhaustOn.Run (At (λ a q′ → Cut n (f a) ρ q′)) (Cut n s ρ p) q → ExhaustOn.Run Lt (Cut n s ρ p) q
  ex-run← = cur-cong (Cut n s ρ p) (λ {q} {a} {k} {e} → lt← {q} {a} {k} {e}) (λ {q} {a} {k} {e} → lt→ {q} {a} {k} {e})

  private
    module Cg = JoinCong {L = Lt} {L′ = Lc}
      {o = Cut n s ρ p} {o′ = Cut n s ρ p} {Over = Ended (Cut n s ρ p)} {Over′ = Ended (Cut n s ρ p)}
      (λ _ _ → ⊥) (λ _ → ⊤) (λ _ → ⊤) (λ _ _ → ⊥) (λ _ → ⊥) lt→ lt←
      (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x)

    module Cs = JoinCong {L = Lt} {L′ = Lc}
      {o = Cut n s ρ p} {o′ = Cut n s ρ p} {Over = Ended (Cut n s ρ p)} {Over′ = Ended (Cut n s ρ p)}
      (λ _ _ → ⊥) (λ _ → ⊤) (λ _ → ⊤) (Superseded (Cut n s ρ p)) (λ _ → ⊥) lt→ lt←
      (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x)

    module Ce = JoinCong {L = Lt} {L′ = Lc}
      {o = Cut n s ρ p} {o′ = Cut n s ρ p} {Over = Ended (Cut n s ρ p)} {Over′ = Ended (Cut n s ρ p)}
      (λ _ _ → ⊥) (ExhaustOn.Run Lt (Cut n s ρ p)) (ExhaustOn.Run Lc (Cut n s ρ p)) (λ _ _ → ⊥) (λ _ → ⊥) lt→ lt←
      (λ x → x) (λ x → x) (λ x → x) (λ x → x)
      ex-run→ ex-run←

  -- The switch: every lane runs, each cut where the next value arrives.
  SwJ : EmissionSet B
  SwJ = JoinJ.Jc (Cut n s ρ p) (λ a q → Cut n (f a) ρ q) (λ _ → ⊤) (Superseded (Cut n s ρ p))

  -- The exhaust: a lane runs when the last run has ended.
  ExJ : EmissionSet B
  ExJ = JoinJ.Jc (Cut n s ρ p) (λ a q → Cut n (f a) ρ q) (ExhaustOn.Run (At (λ a q → Cut n (f a) ρ q)) (Cut n s ρ p)) (λ _ _ → ⊥)

  sw-tr→ : ∀ {y e} → Cut n (flatMap switchᶠ f s) ρ p y e → SwJ y e
  sw-tr→ x = Cs.to (Equivalence.to (sw-tr (3 + leaves n) (defers n) f s p) x)

  sw-tr← : ∀ {y e} → SwJ y e → Cut n (flatMap switchᶠ f s) ρ p y e
  sw-tr← j = Equivalence.from (sw-tr (3 + leaves n) (defers n) f s p) (Cs.from j)

  ex-tr→ : ∀ {y e} → Cut n (flatMap exhaustᶠ f s) ρ p y e → ExJ y e
  ex-tr→ x = Ce.to (Equivalence.to (ex-tr (3 + leaves n) (defers n) f s p) x)

  ex-tr← : ∀ {y e} → ExJ y e → Cut n (flatMap exhaustᶠ f s) ρ p y e
  ex-tr← j = Equivalence.from (ex-tr (3 + leaves n) (defers n) f s p) (Ce.from j)

  merge-tr→ : ∀ {y e} → Cut n (flatMap (mergeᶠ nothing) f s) ρ p y e → MergeJ.Jc (Cut n s ρ p) (λ a q → Cut n (f a) ρ q) y e
  merge-tr→ x = Cg.to (Equivalence.to (merge-tr (3 + leaves n) (defers n) f s p) x)

  merge-tr← : ∀ {y e} → MergeJ.Jc (Cut n s ρ p) (λ a q → Cut n (f a) ρ q) y e → Cut n (flatMap (mergeᶠ nothing) f s) ρ p y e
  merge-tr← j = Equivalence.from (merge-tr (3 + leaves n) (defers n) f s p) (Cg.from j)

  -- The bounded merge: each lane read off its listing, as is.
  cc-tr→ : ∀ k {y e} → Cut n (flatMap (mergeᶠ (just k)) f s) ρ p y e → CcJ.Jc k (Cut n s ρ p) (λ a q → Cut n (f a) ρ q) y e
  cc-tr→ k x = Equivalence.to (bounded-tr (3 + leaves n) (defers n) k f s p) x

  cc-tr← : ∀ k {y e} → CcJ.Jc k (Cut n s ρ p) (λ a q → Cut n (f a) ρ q) y e → Cut n (flatMap (mergeᶠ (just k)) f s) ρ p y e
  cc-tr← k j = Equivalence.from (bounded-tr (3 + leaves n) (defers n) k f s p) j

------------------------------------------------------------------------
-- A connect's cut

module _ {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) {ρ : All Table Γ} p where
  private
    sD : Den A
    sD = coldAt (λ _ → TR (srcL n s ρ p))

    F : Den A → Den B
    F _ = coldAt (λ _ → TR (Tab n b (bodyρ n s ρ p) (p ⊕ [ ix 0 ])))

    module Cg = ConnCong p {σ = ES.Connect.σ sD F p} {σ′ = Cut n s ρ (p ⊕ [ ix 1 ])}
      {β = ES.Connect.β sD F p} {β′ = Cut n b (bodyρ n s ρ p) (p ⊕ [ ix 0 ])}
      proj₁ ent proj₁ ent

    -- The connect's join over the parts' tables, as the listing read them.
    exact : Exact (Tb.connRows p (srcL n s ρ p) (Tab n b (bodyρ n s ρ p) (p ⊕ [ ix 0 ]))) (ES.Connect.ConnT sD F p)
    exact = conn-exact sD F p _ _ (truncate-exact self-exact) (truncate-exact self-exact)

  opaque
    conn-tr→ : ∀ {y e} → Cut n (connect s b) ρ p y e
             → Connecting.ConnT p (Cut n s ρ (p ⊕ [ ix 1 ])) (Cut n b (bodyρ n s ρ p) (p ⊕ [ ix 0 ])) y e
    conn-tr→ r = Cg.to (sound exact (subst (_ ∈_) (listC-is (3 + leaves n) (defers n) (connect s b) ρ p) r))

    conn-tr← : ∀ {y e} → Connecting.ConnT p (Cut n s ρ (p ⊕ [ ix 1 ])) (Cut n b (bodyρ n s ρ p) (p ⊕ [ ix 0 ])) y e
             → Cut n (connect s b) ρ p y e
    conn-tr← j = subst (_ ∈_) (sym (listC-is (3 + leaves n) (defers n) (connect s b) ρ p)) (complete exact (Cg.from j))
