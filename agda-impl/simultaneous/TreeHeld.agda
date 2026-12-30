{-# OPTIONS --safe --guardedness #-}

-- WHAT A CUT HOLDS BEFORE EACH BOUNDARY (`tree-backed`).  A program's cut
-- at `N` stops short of a boundary only after as many rows of its hang as
-- the cut is deep, so it holds `3 + N` rows before each, unless the
-- boundary is its scope's (`Backed.deep`).  A former keeping a boundary
-- keeps those rows: each lies before where the boundary holds, or is a pin
-- of a connect at or before it.
--
-- And a boundary's instant is begun before it (`Backed.led`): it is the
-- subscription's, or the boundary is its instant's root, or the cut holds
-- an unpinned row of that instant before where the boundary holds.
module simultaneous.TreeHeld where

open import Data.Bool using (Bool; true; false; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n; toℕ-injective)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (<⇒≤; <-cmp)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import Tree using (Obs; mergeᶠ; switchᶠ; exhaustᶠ; Later; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos; ix; last; inside; _⊕_; nested; fired; _▸_)
open import denotation.Events using (Timeline; start; seat; tape; Events; From; Frame; done; quiet; at; emit; stall; close; module From∞; module Frame∞; frames; burst)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; EmissionSet; _≺_; _≼_; At; Superseded; InE; at-out;
  at-skip; at-end; on-out; on-skip; module TakeWhile; module Joining; module ExhaustOn;
  module Bounded; module Connecting)
open import denotation.Laws.ColdInv using (depth; cold-asc)
open import denotation.Laws.Cut using (ix-asc)
open import denotation.Laws.BoundedInv using (module BoundedI)
open import denotation.Laws.JoinInv using (switch-cut-up)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≺-irrefl; ≺→≼; ≺-≼-≺; ≼-≺-≺; ≼-refl; ≼-split; ≼-trans)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.Worlds using (_⊑_; InvAt; Real; real-seat; Hots; here; inW; step; plain-ix; ⊑-refl; ⊑-trans; ⊑-≼; ⊑-inside; inside-⊑;
  ⊕-injˡ; world-after; world-after⁼)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact.Base using (complete)
open import simultaneous.ColdBounded using (shallower)
open import simultaneous.CutParts using (merge-tr←; cc-tr←; sw-tr←; ex-tr←; conn-tr←; defer-tr←)
open import simultaneous.Horizon using (Tag; free; held; hold; past-child; sub-between; not-T; module Cuts; module TakeBd;
  module ConnBd)
open import simultaneous.HorizonCc using (module CcB)
open import simultaneous.HorizonJoin using (module JoinBd; module JoinJ)
open import simultaneous.HorizonTree using (Cut; bdM; join-bd; EnvB; cold-bd; module FlatW)
open import simultaneous.HotTag using (hot-bd; burstH; keepH)
open import simultaneous.Listing using (listC; UncutEnv; walkN-exact; cold-is; map-is; scan-is; take-is; spin-is)
open import simultaneous.ListTR using (via; at-tr; tr-at)
open import simultaneous.Placed using (module Placing)
open import simultaneous.Readings using (instantOf; rootOf)
open import simultaneous.TableKit using (TR; ev)
open import simultaneous.SpinKit using (S; sp←; step-inj; ix-inj)
open import simultaneous.TableDen using (Admits; DenOf; den; dbd; admits-row; admits-step; tab-at)
open import simultaneous.TableMap using (tr-map←)
open import simultaneous.TablePos using (pin-ok)
open import simultaneous.TableScan using (tr-scan←; row-to)
open import simultaneous.TableTake using (tr-take←)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TreeCc using (Cc; module Cc; cc-tree)
open import simultaneous.TreeBounded using (tree-placed; tree-bounded; tree-ends; env-lead; env-in)
open import simultaneous.TreeOff using (module ConnO)

------------------------------------------------------------------------
-- Rows before a boundary

-- `M` positions of a kind.
record Many (M : ℕ) (P : Pos → Set) : Set where
  field
    spot  : Fin M → Pos
    holds : ∀ i → P (spot i)
    apart : ∀ {i j} → spot i ≡ spot j → i ≡ j

-- A row a former keeping what holds at `h` keeps: before it, or a pin of
-- a connect at or before it.
KeepR : ∀ {A : Set} → Pos → Pos → Ev A → Set
KeepR h y e = y ≺ h ⊎ Σ Pos λ q → e ≡ pin q × q ≼ h

record Backed {A : Set} (t : EmissionSet A) (M : ℕ) (p b h : Pos) : Set where
  field
    led  : instantOf b ≡ instantOf p ⊎ b ≡ rootOf b ⊎ Σ Pos λ y → Σ (Ev A) λ e → t y e × Unpinned e × y ≺ h × instantOf y ≡ instantOf b
    deep : Many M (λ y → Σ (Ev A) λ e → t y e × y ≺ b × KeepR h y e)

Led : ∀ {A : Set} → EmissionSet A → Pos → Pos → Pos → Set
Led {A} t p b h = instantOf b ≡ instantOf p ⊎ b ≡ rootOf b ⊎ Σ Pos λ y → Σ (Ev A) λ e → t y e × Unpinned e × y ≺ h × instantOf y ≡ instantOf b

-- A former's row on its child's, for a boundary holding the child at `h`
-- and the former at `h′`: at its position or one label under.
record Moved {A B : Set} (t′ : EmissionSet B) (p′ b h h′ y : Pos) (e : Ev A) : Set where
  field
    to    : Pos
    ev′   : Ev B
    near  : to ≡ y ⊎ to ≡ y ⊕ [ ix 0 ]
    row   : t′ to ev′
    below : to ≺ b
    keeps : KeepR h′ to ev′
    shows : Unpinned e → y ≺ h → (Unpinned ev′ × to ≺ h′) ⊎ instantOf y ≡ instantOf p′

near-inst : ∀ {y y′} → y′ ≡ y ⊎ y′ ≡ y ⊕ [ ix 0 ] → instantOf y′ ≡ instantOf y
near-inst     (inj₁ refl) = refl
near-inst {y} (inj₂ refl) = inst-⊕ y [ ix 0 ]

-- So a former backs a boundary its child backs, no child row lying under
-- another.
carry : ∀ {A B : Set} {t : EmissionSet A} {t′ : EmissionSet B} {M p p′ b h h′}
      → (∀ {y e e′} → t y e → t (y ⊕ [ ix 0 ]) e′ → ⊥) → h ≼ b
      → (∀ {y e} → t y e → y ≺ b → KeepR h y e → Moved t′ p′ b h h′ y e)
      → (instantOf b ≡ instantOf p → Led t′ p′ b h′)
      → Backed t M p b h → Backed t′ M p′ b h′
carry {t = t} {t′} {M} {p} {p′} {b} {h} {h′} flat hb mv ledp B = record { led = led′ (Backed.led B) ; deep = record { spot = λ i → Moved.to (m i) ; holds = hol ; apart = ap } }
  where
    module D = Many (Backed.deep B)

    m : ∀ i → Moved t′ p′ b h h′ (D.spot i) (proj₁ (D.holds i))
    m i = let (_ , x , yb , k) = D.holds i in mv x yb k

    hol : ∀ i → _
    hol i = Moved.ev′ (m i) , Moved.row (m i) , Moved.below (m i) , Moved.keeps (m i)

    ap : ∀ {i j} → Moved.to (m i) ≡ Moved.to (m j) → i ≡ j
    ap {i} {j} eq with Moved.near (m i) | Moved.near (m j)
    ... | inj₁ a | inj₁ c = D.apart (trans (sym a) (trans eq c))
    ... | inj₂ a | inj₂ c = D.apart (⊕-injˡ (D.spot i) (D.spot j) (trans (sym a) (trans eq c)))
    ... | inj₁ a | inj₂ c = ⊥-elim (flat (proj₁ (proj₂ (D.holds j))) (subst (λ z → t z _) (trans (sym a) (trans eq c)) (proj₁ (proj₂ (D.holds i)))))
    ... | inj₂ a | inj₁ c = ⊥-elim (flat (proj₁ (proj₂ (D.holds i))) (subst (λ z → t z _) (trans (sym c) (trans (sym eq) a)) (proj₁ (proj₂ (D.holds j)))))

    led′ : Led t p b h → Led t′ p′ b h′
    led′ (inj₁ eq)        = ledp eq
    led′ (inj₂ (inj₁ rt)) = inj₂ (inj₁ rt)
    led′ (inj₂ (inj₂ (y , e , x , un , yh , iy))) with mv x (≺-≼-≺ {y} {h} {b} yh hb) (inj₁ yh)
    ... | M′ with Moved.shows M′ un yh
    ...   | inj₁ (un′ , lt) = inj₂ (inj₂ (_ , _ , Moved.row M′ , un′ , lt , trans (near-inst {y} (Moved.near M′)) iy))
    ...   | inj₂ ip        = inj₁ (trans (sym iy) ip)

-- A row kept in place.
stay : ∀ {A : Set} {t′ : EmissionSet A} {p′ b h y e} → t′ y e → y ≺ b → KeepR h y e → Moved t′ p′ b h h y e
stay x yb k = record { to = _ ; ev′ = _ ; near = inj₁ refl ; row = x ; below = yb ; keeps = k ; shows = λ un yh → inj₁ (un , yh) }

-- Kept in place, its event of the same kind.
stay-as : ∀ {A B : Set} {t′ : EmissionSet B} {p′ b h y} {e : Ev A} (e′ : Ev B) → ev (λ _ → tt) e′ ≡ ev (λ _ → tt) e
        → t′ y e′ → y ≺ b → KeepR h y e → Moved t′ p′ b h h y e
stay-as {h = h} {y} {e} e′ eq x yb k = record { to = _ ; ev′ = e′ ; near = inj₁ refl ; row = x ; below = yb ; keeps = kp e e′ eq k ; shows = λ un yh → inj₁ (sh e e′ eq un , yh) }
  where
    kp : ∀ e e′ → ev (λ _ → tt) e′ ≡ ev (λ _ → tt) e → KeepR h y e → KeepR h y e′
    kp _       _       _    (inj₁ yh)              = inj₁ yh
    kp (pin _) (pin _) refl (inj₂ (_ , refl , qh)) = inj₂ (_ , refl , qh)
    kp (pin _) (out _) ()   (inj₂ _)
    kp (pin _) skip    ()   (inj₂ _)
    kp (pin _) end     ()   (inj₂ _)

    sh : ∀ e e′ → ev (λ _ → tt) e′ ≡ ev (λ _ → tt) e → Unpinned e → Unpinned e′
    sh (out _) (out _) _  _ = tt
    sh (out _) skip    () _
    sh (out _) end     () _
    sh (out _) (pin _) () _
    sh skip    (out _) () _
    sh skip    skip    _  _ = tt
    sh skip    end     () _
    sh skip    (pin _) () _
    sh end     (out _) () _
    sh end     skip    () _
    sh end     end     _  _ = tt
    sh end     (pin _) () _
    sh (pin _) _       _  ()

------------------------------------------------------------------------
-- Where a boundary holds

module _ {A : Set} {c : ℕ → EmissionSet A} {Bd : ℕ → Pos → Tag → Set} (B : Cuts.Bounded c Bd) where
  private module B = Cuts.Bounded B

  hold-⊑ : ∀ {N b} g → Bd N b g → hold g b ⊑ b
  hold-⊑ {b = b} free     _  = ⊑-refl b
  hold-⊑         (held q) bd = B.held-under bd

  hold-≼ : ∀ {N b} g → Bd N b g → hold g b ≼ b
  hold-≼ g bd = ⊑-≼ (hold-⊑ g bd)

-- Its own holds past the subscription.
own-hold : ∀ {A : Set} {H : ℕ → Pos → Set} {Env p} {c : ℕ → EmissionSet A} {N b} g → Placing.Own H Env p c N b g → p ≼ hold g b
own-hold {p = p} {b = b} free own = ≺→≼ {p} {b} (world-after (Placing.Own.world own) (Placing.Own.real own))
own-hold (held q) own = world-after⁼ (proj₁ (Placing.Own.holder own refl)) (proj₂ (Placing.Own.holder own refl))

-- A child of a row before a boundary, before where it holds.
child-hold : ∀ {b h y} l → ¬ y ⊑ b → h ⊑ b → y ≺ h → (y ⊕ [ l ]) ≺ h
child-hold {b} {h} {y} l ny hb yh = past-child {y} {h} l yh (λ le → ny (⊑-trans le hb))

------------------------------------------------------------------------
-- A cold

-- A COLD'S ROW is in its subscription's instant, or its instant's root: a
-- frame past the subscribe burst fires each effect as a cascade.
module _ {A : Set} (p : Pos) where
  private
    Begun : Pos → Set
    Begun y = instantOf y ≡ instantOf p ⊎ y ≡ rootOf y

    mutual
      in-burst : ∀ {t y e} τ r i (b : Frame A t) → (∀ l → Begun (r ▸ l)) → InE (burst τ r i b) y e → Begun y
      in-burst τ r i (emit a k) R at-out      = R (ix i)
      in-burst τ r i (emit a k) R (on-out x)  = in-burst τ r (suc i) k R x
      in-burst τ r i (stall k)  R at-skip     = R (ix i)
      in-burst τ r i (stall k)  R (on-skip x) = in-burst τ r (suc i) (Frame∞.force k) R x
      in-burst τ r i (close k)  R at-skip     = R (ix i)
      in-burst τ r i (close k)  R (on-skip x) = in-frames τ (r ▸ last) (From∞.force k) (R last) x

      in-frames : ∀ {t y e} τ q (m : From A t) → Begun q → InE (frames τ q m) y e → Begun y
      in-frames τ q done       R at-end = R
      in-frames τ q quiet      R ()
      in-frames τ q (at t _ b) R x      = in-burst τ (fired (τ + t) q) 0 b (λ _ → inj₂ refl) x

  cold-begun : ∀ {y e} (m : From A 0) → InE (start p m) y e → Begun y
  cold-begun (at zero _ b)    x = in-burst _ (nested p) 0 b (λ l → inj₁ (inst-⊕ p [ l ])) x
  cold-begun (at (suc t) l b) x = in-frames _ (p ⊕ [ last ]) (at (suc t) l b) (inj₁ (inst-⊕ p [ last ])) x
  cold-begun done             x = in-frames {t = 0} 0 (p ⊕ [ last ]) done (inj₁ (inst-⊕ p [ last ])) x
  cold-begun quiet            x = in-frames {t = 0} 0 (p ⊕ [ last ]) quiet (inj₁ (inst-⊕ p [ last ])) x

cold-backed : ∀ {Γ A} n (c : Timeline A) (ρ : ℕ → All Tb.Listed Γ) p → Real p → ∀ {N b g} → cold-bd c p N b g → Backed (Cut n (cold c) ρ p N) (3 + N) p b (hold g b)
cold-backed {A = A} n c ρ p rp {N} {b} (refl , e₀ , xb , db) = record { led = led ; deep = record { spot = λ i → proj₁ (s i) ; holds = hol ; apart = ap } }
  where
    evs : Events A
    evs = start (seat c p) (tape c)

    s : ∀ (i : Fin (3 + N)) → Σ Pos λ y → Σ (Ev A) λ e → Σ (InE evs y e) λ x → depth x ≡ toℕ i
    s i = shallower xb (toℕ i) (subst (toℕ i ≤_) (sym db) (<⇒≤ (toℕ<n i)))

    before : ∀ {y y′ e e′} (x : InE evs y e) (x′ : InE evs y′ e′) → depth x < depth x′ → y ≺ y′
    before = cold-asc (seat c p) (tape c) (real-seat c p rp)

    hol : ∀ i → Σ (Ev A) λ e → Cut n (cold c) ρ p N (proj₁ (s i)) e × proj₁ (s i) ≺ b × KeepR b (proj₁ (s i)) e
    hol i = let (y , e , x , d) = s i ; lt = toℕ<n i
                yb = before x xb (subst (depth x <_) (sym db) (subst (_< 3 + N) (sym d) lt))
            in e , at-tr (cold-is (3 + N) n c p) (complete (walkN-exact (3 + N) evs) (x , subst (_< 3 + N) (sym d) lt)) , yb , inj₁ yb

    lt-apart : ∀ {i j} → toℕ i < toℕ j → ¬ proj₁ (s i) ≡ proj₁ (s j)
    lt-apart {i} {j} lt eq = let (y , _ , x , d) = s i ; (_ , _ , x′ , d′) = s j in
      ≺-irrefl {y} (subst (y ≺_) (sym eq) (before x x′ (subst (_< depth x′) (sym d) (subst (toℕ i <_) (sym d′) lt))))

    ap : ∀ {i j} → proj₁ (s i) ≡ proj₁ (s j) → i ≡ j
    ap {i} {j} eq with <-cmp (toℕ i) (toℕ j)
    ... | tri≈ _ e _ = toℕ-injective e
    ... | tri< lt _ _ = ⊥-elim (lt-apart {i} {j} lt eq)
    ... | tri> _ _ gt = ⊥-elim (lt-apart {j} {i} gt (sym eq))

    led : Led (Cut n (cold c) ρ p N) p b b
    led with cold-begun (seat c p) (tape c) xb
    ... | inj₁ ip = inj₁ ip
    ... | inj₂ rt = inj₂ (inj₁ rt)

------------------------------------------------------------------------
-- A take

module TakeH {A : Set} (incl : Bool) (keep : A → Bool) (c : ℕ → EmissionSet A) (Bd : ℕ → Pos → Tag → Set) (B : Cuts.Bounded c Bd)
  (pin-in : ∀ {N y r} → c N y (pin r) → T (inside r y)) where

  open TakeBd incl keep c Bd

  unfailed : ∀ {N b} g → Keep N b g → ¬ Fl N (hold g b)
  unfailed free     kp = kp
  unfailed (held _) kp = kp

  move : ∀ {N b g p y e} → Bd′ N b g → c N y e → y ≺ b → KeepR (hold g b) y e → Moved (TakeWhile.TakeT incl keep (c N)) p b (hold g b) (hold g b) y e
  move {N} {b} {g} {y = y} (bd , kp) x yb k = go _ x k
    where
      h = hold g b

      nF : y ≺ h → ¬ Fl N y
      nF yh (q , a , xq , nk , qy) = unfailed g kp (q , a , xq , nk , ≺-trans {q} {y} {h} qy yh)

      go : ∀ e → c N y e → KeepR h y e → Moved (TakeWhile.TakeT incl keep (c N)) _ b h h y e
      go (out a) x (inj₁ yh) with T? (keep a)
      ... | yes k = stay (TakeWhile.pass x k (nF yh)) yb (inj₁ yh)
      ... | no nk = ⊥-elim (unfailed g kp (y , a , x , not-T nk , yh))
      go skip    x (inj₁ yh) = stay (TakeWhile.step x (nF yh)) yb (inj₁ yh)
      go end     x (inj₁ yh) = stay (TakeWhile.tend x (nF yh)) yb (inj₁ yh)
      go (pin r) x k         = stay (TakeWhile.left x nFr (pin-in x)) yb k
        where
          nFr : ¬ Fl N r
          nFr (q , a , xq , nk , qr) = unfailed g kp (q , a , xq , nk , ≺-≼-≺ {q} {r} {h} qr (rh k))
            where
              rh : KeepR h y (pin r) → r ≼ h
              rh (inj₁ yh)              = ≺→≼ {r} {h} (≼-≺-≺ {r} {y} {h} (⊑-≼ (inside-⊑ r y (pin-in x))) yh)
              rh (inj₂ (_ , refl , qh)) = qh
      go (out _) x (inj₂ (_ , () , _))
      go skip    x (inj₂ (_ , () , _))
      go end     x (inj₂ (_ , () , _))

------------------------------------------------------------------------
-- A join's rows on its parts'

module _ {A B : Set} {Lane : Pos → A → EmissionSet B} {o : EmissionSet A} {Bg : EmissionSet B} {Over : Pos → Set} {Runs : Pos → Set} {Cut′ : Pos → Pos → Set} {Hand : Pos → Set} where
  open Joining Lane o Bg Over Runs Cut′ Hand using (JoinT)

  -- An outer row before its boundary: ends lie past it.
  outer-move : ∀ {p b h y e} → o y e → ¬ y ⊑ b → h ⊑ b → (e ≡ end → h ≼ y) → y ≺ b → KeepR h y e → Moved JoinT p b h h y e
  outer-move {b = b} {h} {y} {out a} x ny hb _ yb (inj₁ yh) = record
    { to = _ ; ev′ = _ ; near = inj₂ refl ; row = Joining.val x ; below = past-child {y} {b} (ix 0) yb ny
    ; keeps = inj₁ (child-hold (ix 0) ny hb yh) ; shows = λ _ _ → inj₁ (tt , child-hold (ix 0) ny hb yh) }
  outer-move {e = skip}  x _ _ _ yb (inj₁ yh) = stay-as skip refl (Joining.step x) yb (inj₁ yh)
  outer-move {e = end}   x _ _ E yb (inj₁ yh) = ⊥-elim (E refl yh)
  outer-move {e = pin r} x _ _ _ yb k         = stay-as (pin r) refl (Joining.opin x) yb k
  outer-move {e = out _} x _ _ _ yb (inj₂ (_ , () , _))
  outer-move {e = skip}  x _ _ _ yb (inj₂ (_ , () , _))
  outer-move {e = end}   x _ _ _ yb (inj₂ (_ , () , _))

  -- A running lane's row before its boundary, uncut there.
  lane-move : ∀ {p b h q a y e} → o q (out a) → Runs q → Lane q a y e → (∀ {z} → z ≼ h → ¬ Cut′ q z) → (∀ {r} → e ≡ pin r → T (inside r y))
            → (e ≡ end → h ≼ y) → y ≺ b → KeepR h y e → Moved JoinT p b h h y e
  lane-move {h = h} {y = y} {out a} x rn l nc _ _ yb (inj₁ yh) = stay (Joining.lane x rn l (nc (≺→≼ {y} {h} yh)) tt) yb (inj₁ yh)
  lane-move {h = h} {y = y} {skip}  x rn l nc _ _ yb (inj₁ yh) = stay (Joining.lane x rn l (nc (≺→≼ {y} {h} yh)) tt) yb (inj₁ yh)
  lane-move {e = end} x rn l nc _ E yb (inj₁ yh) = ⊥-elim (E refl yh)
  lane-move {h = h} {y = y} {pin r} x rn l nc pi _ yb k = stay (Joining.left x rn l (nc (rh k)) (pi refl)) yb k
    where
      rh : KeepR h y (pin r) → r ≼ h
      rh (inj₁ yh)              = ≺→≼ {r} {h} (≼-≺-≺ {r} {y} {h} (⊑-≼ (inside-⊑ r y (pi refl))) yh)
      rh (inj₂ (_ , refl , qh)) = qh
  lane-move {e = out _} x rn l _ _ _ yb (inj₂ (_ , () , _))
  lane-move {e = skip}  x rn l _ _ _ yb (inj₂ (_ , () , _))
  lane-move {e = end}   x rn l _ _ _ yb (inj₂ (_ , () , _))

  -- A lane subscribed under its value begins in the value's instant, its
  -- marker before it.
  marker-led : ∀ {p b h q a} → o q (out a) → (q ⊕ [ ix 1 ]) ≼ h → instantOf b ≡ instantOf (q ⊕ [ ix 1 ]) → Led JoinT p b h
  marker-led {h = h} {q} x qh eq = inj₂ (inj₂ (_ , _ , Joining.val x , tt , ≺-≼-≺ {q ⊕ [ ix 0 ]} {q ⊕ [ ix 1 ]} {h} (ix-asc q (s≤s z≤n)) qh
    , trans (inst-⊕ q [ ix 0 ]) (sym (trans eq (inst-⊕ q [ ix 1 ])))))

module JoinH {A B : Set} (o : ℕ → EmissionSet A) (Bdo : ℕ → Pos → Tag → Set) (Bo : Cuts.Bounded o Bdo) (Eo : Cuts.Ends o Bdo)
  (L : A → Pos → ℕ → EmissionSet B) (BdL : A → Pos → ℕ → Pos → Tag → Set)
  (BL : ∀ {N q a} → o N q (out a) → Cuts.Bounded (L a (q ⊕ [ ix 1 ])) (BdL a (q ⊕ [ ix 1 ])))
  (EL : ∀ {N q a} → o N q (out a) → Cuts.Ends (L a (q ⊕ [ ix 1 ])) (BdL a (q ⊕ [ ix 1 ])))
  (pin-in : ∀ {N q a y r} → o N q (out a) → L a (q ⊕ [ ix 1 ]) N y (pin r) → T (inside r y))
  (Runs : ℕ → Pos → Set) (Cut′ : ℕ → Pos → Pos → Set) (cut-up : ∀ {N q k y} → Cut′ N q k → k ≼ y → Cut′ N q y)
  (H : ℕ → Pos → Set) (Env : ℕ → Pos → Tag → Set) (p : Pos) (N : ℕ)
  (io : InvAt (H N) p (o N)) (li : ∀ {q a} → o N q (out a) → InvAt (H N) (q ⊕ [ ix 1 ]) (L a (q ⊕ [ ix 1 ]) N))
  (pl : ∀ {q a} → o N q (out a) → Placing.Placed H Env (q ⊕ [ ix 1 ]) (L a (q ⊕ [ ix 1 ])) (BdL a (q ⊕ [ ix 1 ])))
  {M : ℕ}
  (Ho : ∀ {b g} → Bdo N b g → Env N b g ⊎ Backed (o N) M p b (hold g b))
  (HL : ∀ {q a} → o N q (out a) → ∀ {b g} → BdL a (q ⊕ [ ix 1 ]) N b g → Env N b g ⊎ Backed (L a (q ⊕ [ ix 1 ]) N) M (q ⊕ [ ix 1 ]) b (hold g b))
  where

  open JoinJ o L Runs Cut′ using (Jc)
  open JoinBd using (outerB; laneB; laneH)

  lane : ∀ {q a b} g (x : o N q (out a)) → Runs N q → BdL a (q ⊕ [ ix 1 ]) N b g → ¬ Cut′ N q (hold g b)
       → Env N b g ⊎ Backed (Jc N) M p b (hold g b)
  lane {q} g x rn bd nc with HL x bd | pl x bd
  ... | inj₁ env | _        = inj₁ env
  ... | inj₂ _   | inj₂ env = inj₁ env
  ... | inj₂ k   | inj₁ own = inj₂ (carry (λ l l′ → InvAt.flat (li x) l l′) (hold-≼ (BL x) g bd)
      (λ {y} l → lane-move x rn (l , world-after (InvAt.world (li x) l) (InvAt.real (li x) l)) (λ {z} zh ct → nc (cut-up ct zh))
        (λ { refl → pin-in x l }) (λ { refl → EL x bd l }))
      (marker-led {p = p} x (own-hold g own)) k)

  backed : ∀ {b g} → JoinBd.JBd (o N) (Runs N) (Cut′ N) (Bdo N) (λ q a → BdL a (q ⊕ [ ix 1 ]) N) b g → Env N b g ⊎ Backed (Jc N) M p b (hold g b)
  backed {g = g} (outerB bd) with Ho bd
  ... | inj₁ env = inj₁ env
  ... | inj₂ k   = inj₂ (carry (λ x x′ → InvAt.flat io x x′) (hold-≼ Bo g bd)
      (λ x → outer-move x (Cuts.Bounded.gap Bo bd x) (hold-⊑ Bo g bd) (λ { refl → Eo bd x })) inj₁ k)
  backed (laneB x rn bd nc) = lane free x rn bd nc
  backed (laneH x rn bd nc) = lane (held _) x rn bd nc

module CcH {A B : Set} (K : Cc A B) (open Cc K) (Eo : Cuts.Ends o Bdo) (EL : ∀ {a s} → Adm s → Cuts.Ends (L a s) (BdL a s)) (N : ℕ) {M : ℕ}
  (Ho : ∀ {b g} → Bdo N b g → Env N b g ⊎ Backed (o N) M p b (hold g b))
  (HL : ∀ {a s} → Adm s → ∀ {b g} → BdL a s N b g → Env N b g ⊎ Backed (L a s N) M s b (hold g b))
  where

  module C = CcB m o Bdo Bo L BdL Adm BL reach pin-after pin-in H Env p ok io li adm-row adm-end po pl el
  open C using (MBd; Jc; fi; fD)
  open CcB.At m o Bdo Bo L BdL Adm BL reach pin-after pin-in H Env p ok io li adm-row adm-end po pl el N using (adm)
  open Bounded m (fD N) (o N) using (Sub; Indexed; Starts; Sched; room; freed; queued; JoinT)
  open BoundedI (ok N) m (fD N) (fi N) (io N) using (okS; kth-lane; ending)
  open Nths (o N) using (nth-val)
  open JoinBd using (outerB; laneB; laneH)

  -- A lane begins in the instant of its value, or of the end that frees
  -- it, whose first child shows it.
  start-led : ∀ {i q s a b h} → Sub i q s a → s ≼ h → instantOf b ≡ instantOf s → Led (Jc N) p b h
  start-led (nq , room _)    sh eq = marker-led {p = p} (nth-val nq) sh eq
  start-led (nq , freed _ _) sh eq = marker-led {p = p} (nth-val nq) sh eq
  start-led {i} {q} {a = a} {h = h} sb@(nq , queued _ _ kc _ _) sh eq with kth-lane i kc
  ... | ending {c = c} j<i (_ , _ , _ , nj , stj , ac) refl =
    inj₂ (inj₂ (c ⊕ [ ix 0 ] , skip , Joining.hand (nth-val nj) (_ , _ , nj) (_ , _ , (nj , stj) , ac) (λ ()) (i , q , a , sb) , tt
      , ≺-≼-≺ {c ⊕ [ ix 0 ]} {c ⊕ [ ix 1 ]} {h} (ix-asc c (s≤s z≤n)) sh
      , trans (inst-⊕ c [ ix 0 ]) (sym (trans eq (inst-⊕ c [ ix 1 ])))))

  lane : ∀ {q a b} g → o N q (out a) → Indexed q → C.LBd BdL N q a b g → Env N b g ⊎ Backed (Jc N) M p b (hold g b)
  lane {a = a} g x rn (i , s , sb , bd) with HL (adm sb) bd | pl (adm sb) bd
  ... | inj₁ env | _        = inj₁ env
  ... | inj₂ _   | inj₂ env = inj₁ env
  ... | inj₂ k   | inj₁ own = inj₂ (carry (λ l l′ → InvAt.flat I l l′) (hold-≼ (BL (adm sb)) g bd)
      (λ {y} l → lane-move x rn (i , s , sb , ((l , reach l) , world-after (InvAt.world I l) (InvAt.real I l))) (λ _ ())
        (λ { refl → pin-in l }) (λ { refl → EL (adm sb) bd l }))
      (start-led sb (own-hold g own)) k)
    where
      I : InvAt (H N) s (L a s N)
      I = li N a s (okS sb)

  backed : ∀ {b g} → MBd N b g → Env N b g ⊎ Backed (Jc N) M p b (hold g b)
  backed {g = g} (outerB bd) with Ho bd
  ... | inj₁ env = inj₁ env
  ... | inj₂ k   = inj₂ (carry (λ x x′ → InvAt.flat (io N) x x′) (hold-≼ Bo g bd)
      (λ x → outer-move x (Cuts.Bounded.gap Bo bd x) (hold-⊑ Bo g bd) (λ { refl → Eo bd x })) inj₁ k)
  backed (laneB x rn bd _) = lane free x rn bd
  backed (laneH x rn bd _) = lane (held _) x rn bd

------------------------------------------------------------------------
-- A connect

module ConnH (m : Bool) {Γ A B} (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) p (a : Admits D p)
  (N : ℕ) {M : ℕ}
  (Hσ : ∀ {c g} → bdM m n s ρ uρ (dbd D) (p ⊕ [ ix 1 ]) N c g
      → EnvB (dbd D) N c g ⊎ Backed (Cut n s ρ (p ⊕ [ ix 1 ]) N) M (p ⊕ [ ix 1 ]) c (hold g c))
  where

  open ConnO m ρ uρ D n s b p a N using (r; ρ′; u′; D′; a′; H; Bσ; Bβ; I; Ps; module Ap; bw; kw)

  σ = Cut n s ρ r N
  β = Cut n b ρ′ (p ⊕ [ ix 0 ]) N

  open Connecting p σ β using (ConnT; Alive)

  Bs = tree-bounded m n s ρ uρ D r (admits-step D a)

  -- A SOURCE'S BOUNDARY `c`, the connect holding at `h`: its rows in the
  -- burst are the connect's pins, the rest shown while the body lives.
  module _ {c g₀} (bd : Bσ N c g₀) (h : Pos) (ph : p ≼ h)
    (rel : T (inside r c) ⊎ (h ≡ hold g₀ c × (∀ {z} → z ≺ h → Alive z) × (∀ {k q} → σ k (pin q) → q ≼ h → Alive q))) where

    move : ∀ {y e} → σ y e → y ≺ c → KeepR (hold g₀ c) y e → Moved ConnT p c (hold g₀ c) h y e
    move {y} {e} x yc k with T? (inside r y)
    ... | yes ins = record
      { to = _ ; ev′ = _ ; near = inj₂ refl ; row = Connecting.burst x ins ; below = past-child {y} {c} (ix 0) yc (Cuts.Bounded.gap Bs bd x)
      ; keeps = inj₂ (p , refl , ph) ; shows = λ _ _ → inj₂ (trans (cong instantOf (proj₂ (inside-⊑ r y ins))) (trans (inst-⊕ r (proj₁ (inside-⊑ r y ins))) (inst-⊕ p [ ix 1 ]))) }
    ... | no nins = past rel
     where
      past : T (inside r c) ⊎ (h ≡ hold g₀ c × (∀ {z} → z ≺ h → Alive z) × (∀ {k q} → σ k (pin q) → q ≼ h → Alive q)) → Moved ConnT p c (hold g₀ c) h y e
      past (inj₁ insc) = ⊥-elim (nins (⊑-inside (sub-between (inside-⊑ r c insc) (≺→≼ {r} {y} (world-after (kw x) (InvAt.real (tab-at n s uρ D (admits-step D a) N) x))) (≺→≼ {y} {c} yc))))
      past (inj₂ (eq , al , alp)) = go e x (subst (λ z → KeepR z y e) (sym eq) k)
       where
        hs : h ⊑ c
        hs = subst (_⊑ c) (sym eq) (hold-⊑ Bs g₀ bd)

        ch : y ≺ h → (y ⊕ [ ix 0 ]) ≺ h
        ch yh = child-hold (ix 0) (Cuts.Bounded.gap Bs bd x) hs yh

        dn : (y ⊕ [ ix 0 ]) ≺ c
        dn = past-child {y} {c} (ix 0) yc (Cuts.Bounded.gap Bs bd x)

        shown : ∀ {e} → σ y e → Unpinned e → y ≺ h → Moved ConnT p c (hold g₀ c) h y e
        shown x un yh = record { to = _ ; ev′ = _ ; near = inj₂ refl ; row = Connecting.echo x (al {y} yh) un (not-T nins) ; below = dn ; keeps = inj₁ (ch yh) ; shows = λ _ _ → inj₁ (tt , ch yh) }



        go : ∀ e → σ y e → KeepR h y e → Moved ConnT p c (hold g₀ c) h y e
        go (out _) x (inj₁ yh) = shown x tt yh
        go skip    x (inj₁ yh) = shown x tt yh
        go end     x (inj₁ yh) = shown x tt yh
        go (pin q) x k         = record
          { to = _ ; ev′ = _ ; near = inj₂ refl ; row = Connecting.kept x (alp x qh) (not-T nins) ins ; below = dn ; keeps = inj₂ (q , refl , qh) ; shows = λ () }
          where
            ins : T (inside q y)
            ins = pin-ok (3 + N) n s (uρ N) r x

            qh′ : KeepR h y (pin q) → q ≼ h
            qh′ (inj₁ yh)              = ≺→≼ {q} {h} (≼-≺-≺ {q} {y} {h} (⊑-≼ (inside-⊑ q y ins)) yh)
            qh′ (inj₂ (_ , refl , le)) = le

            qh : q ≼ h
            qh = qh′ k
        go (out _) x (inj₂ (_ , () , _))
        go skip    x (inj₂ (_ , () , _))
        go end     x (inj₂ (_ , () , _))

    src : Backed σ M r c (hold g₀ c) → Backed ConnT M p c h
    src = carry (λ x x′ → InvAt.flat (tab-at n s uρ D (admits-step D a) N) x x′) (hold-≼ Bs g₀ bd) move (λ eq → inj₁ (trans eq (inst-⊕ p [ ix 1 ])))

  -- Its scope's own lie outside its burst.
  not-env : ∀ {c g} → EnvB (dbd D) N c g → ¬ T (inside r c)
  not-env {c} env ins = env-lead D a env (inW (step here plain-ix)) (inside-⊑ r c ins)

  p≼r : p ≼ r
  p≼r = ≺→≼ {p} {r} (≺-ext p [])

  source : ∀ {c g₀} (bd : Bσ N c g₀) h → (r ≼ hold g₀ c → p ≼ h)
         → T (inside r c) ⊎ (h ≡ hold g₀ c × (∀ {z} → z ≺ h → Alive z) × (∀ {k q} → σ k (pin q) → q ≼ h → Alive q))
         → EnvB (dbd D) N c g₀ ⊎ Backed ConnT M p c h
  source {g₀ = g₀} bd h ph rel with Hσ bd | Ps bd
  ... | inj₁ env | _        = inj₁ env
  ... | inj₂ _   | inj₂ env = inj₁ env
  ... | inj₂ k   | inj₁ own = inj₂ (src bd h (ph (own-hold g₀ own)) rel k)

  held-past : ∀ {c} g → r ≼ hold g c → p ≼ hold g c
  held-past {c} g rh = ≼-trans {p} {r} {hold g c} p≼r rh

  -- Held where the body lives.
  source-live : ∀ {c} g₀ (bd : Bσ N c g₀) → Alive (hold g₀ c) → EnvB (dbd D) N c g₀ ⊎ Backed ConnT M p c (hold g₀ c)
  source-live {c} g₀ bd al = source bd (hold g₀ c) (held-past {c} g₀)
    (inj₂ (refl , (λ {z} zh {e} y → ≺-trans {z} {hold g₀ c} {e} zh (al y)) , (λ {_} {q} _ qh {e} y → ≼-≺-≺ {q} {hold g₀ c} {e} qh (al y))))

  -- Held before the body's ends: no end is a connect the source waits on.
  source-ends : ∀ {c} g₀ (bd : Bσ N c g₀) → (∀ {e} → β e end → hold g₀ c ≼ e) → EnvB (dbd D) N c g₀ ⊎ Backed ConnT M p c (hold g₀ c)
  source-ends {c} g₀ bd he = source bd (hold g₀ c) (held-past {c} g₀)
    (inj₂ (refl , (λ {z} zh {e} y → ≺-≼-≺ {z} {hold g₀ c} {e} zh (he y)) , pins))
    where
      pins : ∀ {k q} → σ k (pin q) → q ≼ hold g₀ c → Alive q
      pins {q = q} x qh {e} y with ≼-split {q} {e} (≼-trans {q} {hold g₀ c} {e} qh (he y))
      ... | inj₁ lt   = lt
      ... | inj₂ refl = ⊥-elim (Ap.body-leads (inW (bw y)) (proj₁ (InvAt.pinned (tab-at n s uρ D (admits-step D a) N) x)) (⊑-refl q))

  -- A hot's boundary: its source's own, or one in its burst, held there.
  hot-cases : ∀ m′ {B : ℕ → Pos → Tag → Set} {c g} → hot-bd m′ r B N c g → B N c g ⊎ (Σ Tag (B N c) × T (inside r c) × g ≡ held r)
  hot-cases false x              = inj₁ x
  hot-cases true  (keepH x)      = inj₁ x
  hot-cases true  (burstH x ins) = inj₂ ((_ , x) , ins , refl)

  module _
    (Hβ : ∀ {c g} → Bβ N c g → EnvB (dbd D′) N c g ⊎ Backed β M (p ⊕ [ ix 0 ]) c (hold g c)) where

    Bb = tree-bounded m n b ρ′ u′ D′ (p ⊕ [ ix 0 ]) a′

    backed : ∀ {c g} → ConnBd.CBd p (Cut n s ρ r) (Cut n b ρ′ (p ⊕ [ ix 0 ])) Bσ Bβ N c g → EnvB (dbd D) N c g ⊎ Backed ConnT M p c (hold g c)
    backed {g = g} (ConnBd.bodyB bd) with Hβ bd
    ... | inj₂ k = inj₂ (carry (λ y y′ → InvAt.flat (tab-at n b u′ D′ a′ N) y y′) (hold-≼ Bb g bd)
                          (λ y yc k → stay (Connecting.body y) yc k) (λ eq → inj₁ (trans eq (inst-⊕ p [ ix 0 ]))) k)
    ... | inj₁ (inj₂ env) = inj₁ env
    ... | inj₁ (inj₁ sb) with hot-cases m sb
    ...   | inj₁ bd₀ = source-ends g bd₀ (tree-ends m n b ρ′ u′ D′ (p ⊕ [ ix 0 ]) a′ bd)
    ...   | inj₂ ((_ , bd₀) , ins , refl) with source bd₀ r (λ _ → p≼r) (inj₁ ins)
    ...     | inj₁ env = ⊥-elim (not-env env ins)
    ...     | inj₂ k   = inj₂ k
    backed (ConnBd.burstB bd ins) with source bd p (λ _ → ≼-refl {p}) (inj₁ ins)
    ... | inj₁ env = ⊥-elim (not-env env ins)
    ... | inj₂ k   = inj₂ k
    backed (ConnBd.echoB bd _ al) = source-live free bd al
    backed (ConnBd.keptB bd _ al) = source-live (held _) bd al

------------------------------------------------------------------------
-- A spin

spin-backed : ∀ {A : Set} {N} p → Backed {A} (TR (S (3 + N) p)) (3 + N) p (p ⊕ [ ix (3 + N) ]) (p ⊕ [ ix (3 + N) ])
spin-backed {N = N} p = record
  { led  = inj₁ (inst-⊕ p [ ix (3 + N) ])
  ; deep = record
      { spot  = λ i → p ⊕ [ ix (toℕ i) ]
      ; holds = λ i → skip , sp← (toℕ<n i) , ix-asc p (toℕ<n i) , inj₁ (ix-asc p (toℕ<n i))
      ; apart = λ eq → toℕ-injective (ix-inj (step-inj p eq)) } }

------------------------------------------------------------------------
-- Every tree

-- The same rows, tabled.
over : ∀ {A : Set} {t t′ : EmissionSet A} {E : Set} {M p b h} → (∀ {y e} → t y e → t′ y e) → E ⊎ Backed t M p b h → E ⊎ Backed t′ M p b h
over to (inj₁ env) = inj₁ env
over {t = t} {t′} {M = M} {p} {b} {h} to (inj₂ k) = inj₂ (record
  { led = led (Backed.led k)
  ; deep = record { spot = D.spot ; holds = λ i → let (e , x , r) = D.holds i in e , to x , r ; apart = D.apart } })
  where
    module D = Many (Backed.deep k)

    led : Led t p b h → Led t′ p b h
    led (inj₁ eq)                      = inj₁ eq
    led (inj₂ (inj₁ rt))               = inj₂ (inj₁ rt)
    led (inj₂ (inj₂ (y , e , x , r))) = inj₂ (inj₂ (y , e , to x , r))

via-moved : ∀ {A B : Set} {t t′ : EmissionSet B} {p b h h′ y} {e : Ev A} → (∀ {y e} → t y e → t′ y e) → Moved t p b h h′ y e → Moved t′ p b h h′ y e
via-moved to M = record { to = M.to ; ev′ = M.ev′ ; near = M.near ; row = to M.row ; below = M.below ; keeps = M.keeps ; shows = M.shows }
  where module M = Moved M

-- A one-to-one former over a child subscribed where it is.
module Same1 {Γ X} n (s : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) p (a : Admits D p) N
  {Bd : ℕ → Pos → Tag → Set} (B : Cuts.Bounded (Cut n s ρ p) Bd) {b g} (bd : Bd N b g) where

  lift : ∀ {Y : Set} {t′ : EmissionSet Y} {E : Set} {M}
       → (∀ {y e} → Cut n s ρ p N y e → y ≺ b → KeepR (hold g b) y e → Moved t′ p b (hold g b) (hold g b) y e)
       → E ⊎ Backed (Cut n s ρ p N) M p b (hold g b) → E ⊎ Backed t′ M p b (hold g b)
  lift mv (inj₁ env) = inj₁ env
  lift mv (inj₂ k)   = inj₂ (carry (λ x x′ → InvAt.flat (tab-at n s uρ D a N) x x′) (hold-≼ B g bd) mv inj₁ k)

mutual
  -- EVERY BOUNDARY IS BACKED, unless it is the scope's.
  tree-backed : (m : Bool) → ∀ {Γ A} n (o : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ)
              → ∀ p → Admits D p → ∀ {N b g} → bdM m n o ρ uρ (dbd D) p N b g → EnvB (dbd D) N b g ⊎ Backed (Cut n o ρ p N) (3 + N) p b (hold g b)
  tree-backed m n (cold c) ρ uρ D p a bd = inj₂ (cold-backed n c ρ p (proj₁ (proj₁ a)) bd)
  tree-backed m n empty    ρ uρ D p a ()
  tree-backed m n (of xs)  ρ uρ D p a ()
  tree-backed m n (map f s) ρ uρ D p a {N} {b} {g} bd =
    lift (λ {y} {e} x yb k → stay-as (ev f e) (like e) (via (sym (map-is (3 + N) n f s p)) (tr-map← f (listC (3 + N) n s (ρ N) p) x)) yb k)
      (tree-backed m n s ρ uρ D p a bd)
    where
      open Same1 n s uρ D p a N (tree-bounded m n s ρ uρ D p a) bd
      like : ∀ e → ev (λ _ → tt) (ev f e) ≡ ev (λ _ → tt) e
      like (out _) = refl
      like skip    = refl
      like end     = refl
      like (pin _) = refl
  tree-backed m n (scan f z s) ρ uρ D p a {N} {b} {g} bd =
    lift (λ x yb k → let (e′ , sc , eq) = row-to f z (listC (3 + N) n s (ρ N) p) x in
        stay-as e′ eq (via (sym (scan-is (3 + N) n f z s p)) (tr-scan← f z (listC (3 + N) n s (ρ N) p) sc)) yb k)
      (tree-backed m n s ρ uρ D p a bd)
    where open Same1 n s uρ D p a N (tree-bounded m n s ρ uρ D p a) bd
  tree-backed m n (takeWhile i q s) ρ uρ D p a {N} {b} {g} (bd , kp) =
    lift (λ x yb k → via-moved (λ tk → via (sym (take-is (3 + N) n i q s p)) (tr-take← i q (listC (3 + N) n s (ρ N) p) tk))
        (TakeH.move i q (Cut n s ρ p) (bdM m n s ρ uρ (dbd D) p) (tree-bounded m n s ρ uρ D p a) (λ {M} x → pin-ok (3 + M) n s (uρ M) p x) (bd , kp) x yb k))
      (tree-backed m n s ρ uρ D p a bd)
    where open Same1 n s uρ D p a N (tree-bounded m n s ρ uρ D p a) bd
  tree-backed false n (flatMap op f s) ρ uρ D p a bd                   = join-backed false n op f s ρ uρ D p a bd
  tree-backed true  n (flatMap op f s) ρ uρ D p a (FlatW.ownB bd)      = join-backed true n op f s ρ uρ D p a bd
  tree-backed true  n (flatMap op f s) ρ uρ D p a (FlatW.watchB env _) = inj₁ env
  tree-backed m n (connect s b) ρ uρ D p a {N} bd =
    over (conn-tr← n s b uρ p)
      (ConnH.backed m ρ uρ D n s b p a N (λ {c} {g} → tree-backed m n s ρ uρ D (p ⊕ [ ix 1 ]) (admits-step D a) {N} {c} {g})
        (λ {c} {g} → tree-backed m n b (C.ρ′) (C.u′) (C.D′) (p ⊕ [ ix 0 ]) (C.a′) {N} {c} {g}) bd)
    where module C = ConnO m ρ uρ D n s b p a N
  tree-backed m n (connected i) ρ uρ D p a bd = inj₁ (env-in (dbd D) i bd)
  tree-backed m zero (defer l) ρ uρ D p a {N} (refl , refl) =
    over {t = TR (S (3 + N) p)} (λ x → at-tr (spin-is (3 + N) l p) (tr-at refl x)) (inj₂ (spin-backed p))
  tree-backed m (suc n) (defer l) ρ uρ D p a {N} {b} {g} bd with tree-backed m n (Later.force l) ρ uρ D (p ⊕ [ ix 1 ]) (admits-step D a) bd
  ... | inj₁ env = inj₁ env
  ... | inj₂ k   = inj₂ (carry (λ x x′ → InvAt.flat (tab-at n (Later.force l) uρ D (admits-step D a) N) x x′)
      (hold-≼ (tree-bounded m n (Later.force l) ρ uρ D (p ⊕ [ ix 1 ]) (admits-step D a)) g bd)
      (λ x yb k → stay (defer-tr← n l uρ p (inj₂ x)) yb k) (λ eq → inj₁ (trans eq (inst-⊕ p [ ix 1 ]))) k)

  -- A flatMap's own, by its join.
  join-backed : (m : Bool) → ∀ {Γ A B} n op (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ)
              → ∀ p → Admits D p → ∀ {N b g}
              → join-bd op p (Cut n s ρ p) (bdM m n s ρ uρ (dbd D) p) (λ v q → Cut n (f v) ρ q) (λ v q → bdM m n (f v) ρ uρ (dbd D) q) N b g
              → EnvB (dbd D) N b g ⊎ Backed (Cut n (flatMap op f s) ρ p N) (3 + N) p b (hold g b)
  join-backed m n (mergeᶠ nothing) f s ρ uρ D p a {N} bd = over (merge-tr← n f s uρ p)
    (JoinH.backed (Cut n s ρ p) (bdM m n s ρ uρ (dbd D) p) (tree-bounded m n s ρ uρ D p a)
      (λ {M} {b} {g} {e} → tree-ends m n s ρ uρ D p a {M} {b} {g} {e})
      (λ v q → Cut n (f v) ρ q) (λ v q → bdM m n (f v) ρ uρ (dbd D) q)
      (λ {M} {q} {v} x → tree-bounded m n (f v) ρ uρ D (q ⊕ [ ix 1 ]) (admits-row n s uρ D a x))
      (λ {M} {q} {v} x {M′} {b} {g} {e} → tree-ends m n (f v) ρ uρ D (q ⊕ [ ix 1 ]) (admits-row n s uρ D a x) {M′} {b} {g} {e})
      (λ {M} {q} {v} x l → pin-ok (3 + M) n (f v) (uρ M) (q ⊕ [ ix 1 ]) l)
      (λ _ _ → ⊤) (λ _ _ _ → ⊥) (λ ())
      (λ M → Hots (den D M)) (EnvB (dbd D)) p N (tab-at n s uρ D a N)
      (λ {q} {v} x → tab-at n (f v) uρ D (admits-row n s uρ D a x) N)
      (λ {q} {v} x {M} {b} {g} → tree-placed m n (f v) ρ uρ D (q ⊕ [ ix 1 ]) (admits-row n s uρ D a x) {M} {b} {g})
      (λ {b} {g} → tree-backed m n s ρ uρ D p a {N} {b} {g})
      (λ {q} {v} x {b} {g} → tree-backed m n (f v) ρ uρ D (q ⊕ [ ix 1 ]) (admits-row n s uρ D a x) {N} {b} {g}) bd)
  join-backed m n switchᶠ f s ρ uρ D p a {N} bd = over (sw-tr← n f s uρ p)
    (JoinH.backed (Cut n s ρ p) (bdM m n s ρ uρ (dbd D) p) (tree-bounded m n s ρ uρ D p a)
      (λ {M} {b} {g} {e} → tree-ends m n s ρ uρ D p a {M} {b} {g} {e})
      (λ v q → Cut n (f v) ρ q) (λ v q → bdM m n (f v) ρ uρ (dbd D) q)
      (λ {M} {q} {v} x → tree-bounded m n (f v) ρ uρ D (q ⊕ [ ix 1 ]) (admits-row n s uρ D a x))
      (λ {M} {q} {v} x {M′} {b} {g} {e} → tree-ends m n (f v) ρ uρ D (q ⊕ [ ix 1 ]) (admits-row n s uρ D a x) {M′} {b} {g} {e})
      (λ {M} {q} {v} x l → pin-ok (3 + M) n (f v) (uρ M) (q ⊕ [ ix 1 ]) l)
      (λ _ _ → ⊤) (λ M → Superseded (Cut n s ρ p M)) (λ {M} {q} {k} {y} → switch-cut-up (Cut n s ρ p M) {q} {k} {y})
      (λ M → Hots (den D M)) (EnvB (dbd D)) p N (tab-at n s uρ D a N)
      (λ {q} {v} x → tab-at n (f v) uρ D (admits-row n s uρ D a x) N)
      (λ {q} {v} x {M} {b} {g} → tree-placed m n (f v) ρ uρ D (q ⊕ [ ix 1 ]) (admits-row n s uρ D a x) {M} {b} {g})
      (λ {b} {g} → tree-backed m n s ρ uρ D p a {N} {b} {g})
      (λ {q} {v} x {b} {g} → tree-backed m n (f v) ρ uρ D (q ⊕ [ ix 1 ]) (admits-row n s uρ D a x) {N} {b} {g}) bd)
  join-backed m n exhaustᶠ f s ρ uρ D p a {N} bd = over (ex-tr← n f s uρ p)
    (JoinH.backed (Cut n s ρ p) (bdM m n s ρ uρ (dbd D) p) (tree-bounded m n s ρ uρ D p a)
      (λ {M} {b} {g} {e} → tree-ends m n s ρ uρ D p a {M} {b} {g} {e})
      (λ v q → Cut n (f v) ρ q) (λ v q → bdM m n (f v) ρ uρ (dbd D) q)
      (λ {M} {q} {v} x → tree-bounded m n (f v) ρ uρ D (q ⊕ [ ix 1 ]) (admits-row n s uρ D a x))
      (λ {M} {q} {v} x {M′} {b} {g} {e} → tree-ends m n (f v) ρ uρ D (q ⊕ [ ix 1 ]) (admits-row n s uρ D a x) {M′} {b} {g} {e})
      (λ {M} {q} {v} x l → pin-ok (3 + M) n (f v) (uρ M) (q ⊕ [ ix 1 ]) l)
      (λ M → ExhaustOn.Run (At (λ v q → Cut n (f v) ρ q M)) (Cut n s ρ p M)) (λ _ _ _ → ⊥) (λ ())
      (λ M → Hots (den D M)) (EnvB (dbd D)) p N (tab-at n s uρ D a N)
      (λ {q} {v} x → tab-at n (f v) uρ D (admits-row n s uρ D a x) N)
      (λ {q} {v} x {M} {b} {g} → tree-placed m n (f v) ρ uρ D (q ⊕ [ ix 1 ]) (admits-row n s uρ D a x) {M} {b} {g})
      (λ {b} {g} → tree-backed m n s ρ uρ D p a {N} {b} {g})
      (λ {q} {v} x {b} {g} → tree-backed m n (f v) ρ uρ D (q ⊕ [ ix 1 ]) (admits-row n s uρ D a x) {N} {b} {g}) bd)
  join-backed m n (mergeᶠ (just k)) f s ρ uρ D p a {N} bd = over (cc-tr← n f s uρ p k)
    (CcH.backed (cc-tree m n k f s ρ uρ D p a)
      (λ {M} {b} {g} {e} → tree-ends m n s ρ uρ D p a {M} {b} {g} {e})
      (λ {v} {q} ad {M} {b} {g} {e} → tree-ends m n (f v) ρ uρ D q ad {M} {b} {g} {e})
      N (λ {b} {g} → tree-backed m n s ρ uρ D p a {N} {b} {g})
      (λ {v} {q} ad {b} {g} → tree-backed m n (f v) ρ uρ D q ad {N} {b} {g}) bd)
