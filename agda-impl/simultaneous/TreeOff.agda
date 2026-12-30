{-# OPTIONS --safe --guardedness #-}

-- NO ROW OF A CUT LIES UNDER ITS BOUNDARIES (`tree-off`).  A boundary is
-- the next row of a run the cut stops short of, so the cut holds nothing
-- that run would make under it.
--
-- A boundary led by no position of a world, lying at neither the world's
-- subscription nor a hot row it joins, leads nothing of the world
-- (`world-off`).  So a scope's boundary leads no row of a program
-- admissible beside it, and a join's boundary leads no row of a lane it
-- is not the lane's own; a lane's own leads no outer row, which its
-- value's child's world never leads.
module simultaneous.TreeOff where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (<-cmp)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs; mergeᶠ; switchᶠ; exhaustᶠ; Later; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos; ix; _⊕_; _≟ᵖ_)
open import denotation.Events using (Timeline; start; seat; tape)
open import denotation.EmissionSet using (out; EmissionSet; enter; At; Superseded; InE; module ExhaustOn; module Bounded;
  module Connecting; module Op)
open import denotation.Laws.ColdInv using (cold-inv; cold-reach)
open import denotation.Laws.Worlds using (_⊑_; InvAt; real-seat; Disj; Real; W; W⁼; Hots; here; inW; step; timer; join; plain-ix; ⊑-snoc; ⊑-refl;
  ⊑-inside; ⊕-identityʳ; ⊕-injˡ; nest; nest⁼; shrink; not-up)
open import denotation.Laws.BoundedInv using (module BoundedI)
open import denotation.Laws.Cut using (capprox; inv-capprox)
import denotation.Laws.Connect as Cn
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact.Base using (complete)
open import simultaneous.ColdBounded using (cold-row)
open import simultaneous.CutParts using (merge-tr→; cc-tr→; sw-tr→; ex-tr→; conn-tr→; defer-tr→)
open import simultaneous.Horizon using (Tag; module Cuts; module ConnBd)
open import simultaneous.HorizonCc using (module CcB)
open import simultaneous.HorizonJoin using (module JoinBd; module JoinJ; module JoinP; module JoinRows)
open import simultaneous.HorizonTree using (Cut; bdM; join-bd; bodyρ; bodyU; EnvB; module FlatW)
open import simultaneous.HotTag using (hot-src)
open import simultaneous.Listing using (listC; listC-ok; listC-exact; UncutEnv; map-is; scan-is; take-is; spin-is)
open import simultaneous.ListTR using (via; at-tr; tr-at)
open import simultaneous.Placed using (module Placing)
open import simultaneous.SpinKit using (sp→; S)
open import simultaneous.TableDen using (fire-lead; Admits; DenOf; den; den-ok; den-ex; dbd; den-cons; hev; admits-at; admits-row;
  admits-step; tab-at; tab-func)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableMap using (tr-map→)
open import simultaneous.TableScan using (scan-of; scan-src)
open import simultaneous.TableTake using (tr-take→)
open import simultaneous.TreeCc using (Cc; module Cc; cc-tree)
open import simultaneous.TreeBounded using (take-stands; PlacedAt; tree-placed; tree-bounded; listHot; admits-body; env-lead; env-in;
  cut-enter; conn-gap-at)

------------------------------------------------------------------------
-- A world a boundary leads nothing of

-- Strictly under.
_⊏_ : Pos → Pos → Set
b ⊏ y = b ⊑ y × ¬ b ≡ y

⊏-snoc : ∀ {b} y {l} → b ⊏ (y ⊕ [ l ]) → b ⊑ y
⊏-snoc y (le , ne) with ⊑-snoc y le
... | inj₁ by = by
... | inj₂ eq = ⊥-elim (ne eq)

-- A position no position of a world leads leads none of it, once it leads
-- neither the subscription nor a hot row.
module _ {H : Pos → Set} {p b : Pos} (el : ∀ {w} → W⁼ H p w → ¬ w ⊑ b) (np : ¬ b ⊑ p) (nh : ∀ {h} → H h → ¬ b ⊑ h) where
  mutual
    world-off : ∀ {y} → W⁼ H p y → ¬ b ⊑ y
    world-off here    le = np le
    world-off (inW w) le = world-off′ w le

    world-off′ : ∀ {y} → W H p y → ¬ b ⊑ y
    world-off′ (step {x} w pl) le with ⊑-snoc x le
    ... | inj₁ bx   = world-off w bx
    ... | inj₂ refl = el (inW (step w pl)) (⊑-refl b)
    world-off′ (timer t w lt pl) le with fire-lead le
    ... | refl = el (inW (timer t w lt pl)) (⊑-refl b)
    world-off′ (join {h} hw w eh) le with ⊑-snoc h le
    ... | inj₂ refl = el (inW (join hw w eh)) (⊑-refl b)
    world-off′ (join (inj₁ hh) w eh) le | inj₁ bh = nh hh bh
    world-off′ (join (inj₂ v) w eh)  le | inj₁ bh = world-off′ v bh

-- From a position's plain child on.
child-off : ∀ {H x l b} → (∀ {w} → W⁼ H (x ⊕ [ l ]) w → ¬ w ⊑ b) → ¬ b ⊑ x → (∀ {h} → H h → ¬ b ⊑ h)
          → ∀ {y} → W⁼ H (x ⊕ [ l ]) y → ¬ b ⊑ y
child-off {x = x} {l} {b} el nx nh = world-off el top nh
  where
    top : ¬ b ⊑ (x ⊕ [ l ])
    top le with ⊑-snoc x le
    ... | inj₁ bx   = nx bx
    ... | inj₂ refl = el here (⊑-refl b)

------------------------------------------------------------------------
-- A join's rows

module JoinO {A B : Set} (o : ℕ → EmissionSet A) (Bdo : ℕ → Pos → Tag → Set)
  (L : A → Pos → ℕ → EmissionSet B) (BdL : A → Pos → ℕ → Pos → Tag → Set)
  (Runs : ℕ → Pos → Set) (Cut′ : ℕ → Pos → Pos → Set)
  (o-func : ∀ {N y e e′} → o N y e → o N y e′ → e ≡ e′)
  (H : ℕ → Pos → Set) (Env : ℕ → Pos → Tag → Set) (p : Pos)
  (io : ∀ N → InvAt (H N) p (o N)) (dj : ∀ N → Disj (H N) p)
  (lw : ∀ {N q a y e} → o N q (out a) → L a (q ⊕ [ ix 1 ]) N y e → W (H N) (q ⊕ [ ix 1 ]) y)
  (po : Placing.Placed H Env p o Bdo)
  (pl : ∀ {N q a} → o N q (out a) → Placing.Placed H Env (q ⊕ [ ix 1 ]) (L a (q ⊕ [ ix 1 ])) (BdL a (q ⊕ [ ix 1 ])))
  (N : ℕ)
  -- the scope's boundaries lead nothing of the world, and neither the
  -- outer's nor a lane's lead their own rows
  (env-off : ∀ {b g} → Env N b g → ∀ {w} → W⁼ (H N) p w → ¬ b ⊑ w)
  (Oo : ∀ {b g y e} → Bdo N b g → o N y e → ¬ b ⊑ y)
  (OL : ∀ {q a b g y e} → o N q (out a) → BdL a (q ⊕ [ ix 1 ]) N b g → L a (q ⊕ [ ix 1 ]) N y e → ¬ b ⊑ y)
  where

  open JoinP o Bdo L BdL Runs Cut′ o-func H Env p io dj lw po pl using (MBd; Stand; stand; on; mark; inln)
  open JoinJ o L Runs Cut′ using (Jc)
  open JoinBd using (outerB; laneB; laneH)
  open JoinRows o H p io dj using (ow; off-lane)

  module _ {q a} (x : o N q (out a)) where
    lane-in : ∀ {w} → W⁼ (H N) (q ⊕ [ ix 1 ]) w → W⁼ (H N) p w
    lane-in = nest⁼ (inW (ow x))

  outer : ∀ {b g y} → Bdo N b g → Stand N y → ¬ b ⊏ y
  outer bd (on x _ refl)      (le , _) = Oo bd x le
  outer bd (mark {q} x refl)  lt       = Oo bd x (⊏-snoc q lt)
  outer {b} bd (inln {q} x l) (le , _) with po bd
  ... | inj₂ env = env-off env (lane-in x (inW (lw x l))) le
  ... | inj₁ own = child-off (λ v → Placing.Own.under own x plain-ix v) (Oo bd x)
                     (λ hh r → dj N hh (Placing.Own.world own) (⊑-inside r)) (inW (lw x l)) le

  lane : ∀ {q a b g y} (x₀ : o N q (out a)) → BdL a (q ⊕ [ ix 1 ]) N b g → Stand N y → ¬ b ⊏ y
  lane {q₀} {a₀} {b} {g} x₀ bd s lt with pl x₀ bd
  ... | inj₂ env = env-off env (stands s) (proj₁ lt)
    where
      stands : ∀ {y} → Stand N y → W⁼ (H N) p y
      stands (on x _ refl)  = inW (InvAt.world (io N) x)
      stands (mark x refl)  = inW (step (inW (InvAt.world (io N) x)) plain-ix)
      stands (inln x l)     = lane-in x (inW (lw x l))
  ... | inj₁ own = go s lt
    where
      wb : W⁼ (H N) (q₀ ⊕ [ ix 1 ]) b
      wb = inW (Placing.Own.world own)

      no-outer : ∀ {y e} → o N y e → ¬ b ⊑ y
      no-outer x = InvAt.under (io N) x₀ x plain-ix wb

      go : ∀ {y} → Stand N y → ¬ b ⊏ y
      go (on x _ refl)      (le , _) = no-outer x le
      go (mark {q} x refl)  lt′      = no-outer x (⊏-snoc q lt′)
      go (inln {q} x l) (le , _) with q ≟ᵖ q₀
      ... | no ne = child-off (λ v → off-lane x₀ x plain-ix v (λ eq → ne (⊕-injˡ q q₀ eq)) wb) (no-outer x)
                      (λ hh r → dj N hh (nest (inW (ow x₀)) (Placing.Own.world own)) (⊑-inside r)) (inW (lw x l)) le
      ... | yes refl with o-func x x₀
      ...   | refl = OL x₀ bd l le

  off : ∀ {b g y e} → MBd N b g → Jc N y e → ¬ b ⊏ y
  off (outerB bd)       j = outer bd (stand j)
  off (laneB x₀ _ bd _) j = lane x₀ bd (stand j)
  off (laneH x₀ _ bd _) j = lane x₀ bd (stand j)

------------------------------------------------------------------------
-- A bounded merge's rows

module CcO {A B : Set} (K : Cc A B) (open Cc K) (N : ℕ)
  (env-off : ∀ {b g} → Env N b g → ∀ {w} → W⁼ (H N) p w → ¬ b ⊑ w)
  (Oo : ∀ {b g y e} → Bdo N b g → o N y e → ¬ b ⊑ y)
  (OL : ∀ {a s b g y e} → Adm s → W (H N) p s → BdL a s N b g → L a s N y e → ¬ b ⊑ y)
  where

  module C = CcB m o Bdo Bo L BdL Adm BL reach pin-after pin-in H Env p ok io li adm-row adm-end po pl el
  open C using (MBd; Jc; fi; fD)
  open CcB.At m o Bdo Bo L BdL Adm BL reach pin-after pin-in H Env p ok io li adm-row adm-end po pl el N using (Row; on; mark; inl; row; root; adm)
  open Bounded m (fD N) (o N) using (Sub)
  open BoundedI (ok N) m (fD N) (fi N) (io N) using (Rel; Lr; lr-row; lr-hand; lr-w; s-w; LI; rel; apart; queued-in; apart-lead; sub-fun; row-w)
  open JoinBd using (outerB; laneB; laneH)

  dj : Disj (H N) p
  dj = proj₂ (ok N)

  world-r : ∀ {y} → Row y → W⁼ (H N) p y
  world-r (on x _)      = inW (InvAt.world (io N) x)
  world-r (mark x refl) = inW (step (inW (InvAt.world (io N) x)) plain-ix)
  world-r (inl sb l)    = inW (nest (inW (s-w sb)) (lr-w sb l))

  outer : ∀ {b g y} → Bdo N b g → Row y → ¬ b ⊏ y
  outer bd (on x _)           (le , _) = Oo bd x le
  outer bd (mark {q} x refl)  lt       = Oo bd x (⊏-snoc q lt)
  outer bd (inl sb l) (le , _) with po bd
  ... | inj₂ env = env-off env (world-r (inl sb l)) le
  ... | inj₁ own = let (_ , _ , xr , rw) = root sb in
                   child-off (λ v → Placing.Own.under own xr plain-ix v) (Oo bd xr)
                     (λ hh r → dj hh (Placing.Own.world own) (⊑-inside r)) (inW (nest rw (lr-w sb l))) le

  module _ {i q s a b g} (sb : Sub i q s a) (bd : BdL a s N b g) (own : Placing.Own H Env s (L a s) N b g) where
    bw : W (H N) s b
    bw = Placing.Own.world own

    bp : ∀ {h} → H N h → ¬ b ⊑ h
    bp hh r = dj hh (nest (inW (s-w sb)) bw) (⊑-inside r)

    -- Its own lane's rows.
    same : ∀ {y} → Lr a s y → ¬ b ⊏ y
    same (lr-row x _)          (le , _) = OL (adm sb) (s-w sb) bd (proj₁ (proj₁ x)) le
    same (lr-hand {c} x _ refl) lt      = OL (adm sb) (s-w sb) bd (proj₁ (proj₁ x)) (⊏-snoc c lt)

    no-outer : ∀ {y e} → o N y e → ¬ b ⊑ y
    no-outer x = let (_ , _ , xr , rw) = root sb in InvAt.under (io N) xr x plain-ix (inW (nest rw bw))

    -- Under a value's second child apart from its own lane's.
    apart-off : ∀ {r r′ c c′ y} → o N r (out c) → o N r′ (out c′) → ¬ r ≡ r′ → W⁼ (H N) (r ⊕ [ ix 1 ]) s
              → W⁼ (H N) (r′ ⊕ [ ix 1 ]) y → ¬ b ⊑ y
    apart-off xr xr′ ne rw yw = child-off (λ v → apart-lead xr′ xr (λ eq → ne (sym eq)) v (nest rw bw)) (no-outer xr′) bp yw

    other : ∀ {i′ q′ s′ a′ y} → Sub i′ q′ s′ a′ → Lr a′ s′ y → ¬ b ⊏ y
    other {i′} sb′ l′ with <-cmp i i′
    ... | tri≈ _ refl _ with sub-fun sb sb′
    ...   | refl , refl , refl = same l′
    other {i′} sb′ l′ | tri< lt _ _ with rel lt sb sb′
    ...   | apart xr xr′ ne rw rw′ = λ b<y → apart-off xr xr′ ne rw (inW (nest rw′ (lr-w sb′ l′))) (proj₁ b<y)
    ...   | queued-in ac _ v       = λ b<y →
            child-off (λ u → Placing.Own.under own (proj₁ (proj₁ ac)) plain-ix u) (OL (adm sb) (s-w sb) bd (proj₁ (proj₁ ac))) bp
              (inW (nest v (lr-w sb′ l′))) (proj₁ b<y)
    other {i′} sb′ l′ | tri> _ _ gt with rel gt sb′ sb
    ...   | apart xr′ xr ne rw′ rw = λ b<y → apart-off xr xr′ (λ eq → ne (sym eq)) rw (inW (nest rw′ (lr-w sb′ l′))) (proj₁ b<y)
    other {i′} sb′ (lr-row x _)           | tri> _ _ gt | queued-in ac Q v = λ b<y →
      InvAt.under (LI sb′) (proj₁ ac) (proj₁ x) plain-ix (inW (nest v bw)) (proj₁ b<y)
    other {i′} sb′ (lr-hand {c} x _ refl) | tri> _ _ gt | queued-in ac Q v = λ b<y →
      InvAt.under (LI sb′) (proj₁ ac) (proj₁ x) plain-ix (inW (nest v bw)) (⊏-snoc c b<y)

  lane : ∀ {i q s a b g y} → Sub i q s a → BdL a s N b g → Row y → ¬ b ⊏ y
  lane sb bd r lt with pl (adm sb) bd
  ... | inj₂ env = env-off env (world-r r) (proj₁ lt)
  lane sb bd (on x _)          lt | inj₁ own = no-outer sb bd own x (proj₁ lt)
  lane sb bd (mark {q} x refl) lt | inj₁ own = no-outer sb bd own x (⊏-snoc q lt)
  lane sb bd (inl sb′ l′)      lt | inj₁ own = other sb bd own sb′ l′ lt

  off : ∀ {b g y e} → MBd N b g → Jc N y e → ¬ b ⊏ y
  off (outerB bd)                      j = outer bd (row j)
  off (laneB _ _ (_ , _ , sb , bd) _) j = lane sb bd (row j)
  off (laneH _ _ (_ , _ , sb , bd) _) j = lane sb bd (row j)

------------------------------------------------------------------------
-- Every tree

-- The scope's boundaries lead neither the subscription nor a hot row.
record ScopeOff {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) (p : Pos) (N : ℕ) : Set where
  field
    off-p : ∀ {b g} → EnvB (dbd D) N b g → ¬ b ⊑ p
    off-h : ∀ {b g h} → EnvB (dbd D) N b g → Hots (den D N) h → ¬ b ⊑ h

open ScopeOff

-- So nothing of the subscription's world.
scope-off : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {p N} → Admits D p → ScopeOff D p N
          → ∀ {b g} → EnvB (dbd D) N b g → ∀ {w} → W⁼ (Hots (den D N)) p w → ¬ b ⊑ w
scope-off D a so env = world-off (env-lead D a env) (off-p so env) (off-h so env)

scope-in : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {p q N} → Admits D p → ScopeOff D p N → W⁼ (Hots (den D N)) p q → ScopeOff D q N
scope-in D a so w = record { off-p = λ env → scope-off D a so env w ; off-h = off-h so }

-- A CONNECT'S ROWS, over the hot `hD` listing its source's.
module ConnO (m : Bool) {Γ A B} (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) p (a : Admits D p)
  (N : ℕ)
  where

  hD = listHot m n s uρ D p a

  ρ′ = bodyρ n s uρ p
  u′ = bodyU n s uρ p

  D′ : DenOf ρ′
  D′ = den-cons hD

  a′ : Admits D′ (p ⊕ [ ix 0 ])
  a′ = admits-body m n s uρ D p a

  r = p ⊕ [ ix 1 ]

  Bσ = bdM m n s ρ uρ (dbd D) r

  H : Pos → Set
  H = Hots (den D N)

  dj : Disj H p
  dj = proj₂ (admits-at D a N)

  Ps : PlacedAt m ρ uρ D n s r
  Ps = tree-placed m n s ρ uρ D r (admits-step D a)

  rp : Real p
  rp = proj₁ (proj₁ a)

  I : InvAt H r (enter (capprox (3 + N) n s (den D N)) r)
  I = inv-capprox (3 + N) n s (den D N) (den-ok D N) r (proj₁ (admits-at D (admits-step D a) N) , proj₂ (admits-at D (admits-step D a) N))

  σw : ∀ {h e} → hev hD N h e → W H r h
  σw z = InvAt.world I (proj₁ z)

  module Ap = Cn.Apart (hev hD N) p (admits-at D a N) σw

  -- What the hot lists, the source's cut holds.
  hrow : ∀ {h e} → hev hD N h e → Cut n s ρ r N h e
  hrow z = let ok = listC-ok (3 + N) n s (uρ N) r in
           at-tr (proj₁ (proj₂ ok)) (complete (listC-exact (3 + N) n s (den-ex D N) r (proj₁ (proj₂ ok)) (proj₂ (proj₂ ok))) (proj₁ z))

  Bβ = bdM m n b ρ′ u′ (dbd D′) (p ⊕ [ ix 0 ])

  Pb : PlacedAt m ρ′ u′ D′ n b (p ⊕ [ ix 0 ])
  Pb = tree-placed m n b ρ′ u′ D′ (p ⊕ [ ix 0 ]) a′

  bw : ∀ {y e} → Cut n b ρ′ (p ⊕ [ ix 0 ]) N y e → W (Hots (den D′ N)) (p ⊕ [ ix 0 ]) y
  bw y = InvAt.world (tab-at n b u′ D′ a′ N) y

  kw : ∀ {k e} → Cut n s ρ r N k e → W H r k
  kw x = InvAt.world I (cut-enter n s uρ D r N x)

  -- Once no row of the source lies under its boundaries.
  module Off (so : ScopeOff D p N)
    (Oσ : ∀ {b g y e} → bdM m n s ρ uρ (dbd D) (p ⊕ [ ix 1 ]) N b g → Cut n s ρ (p ⊕ [ ix 1 ]) N y e → ¬ b ⊑ y) where

    -- A source boundary leads neither the body's subscription nor a hot
    -- row the body reads.
    src-p₀ : ∀ {c g} → Bσ N c g → ¬ c ⊑ (p ⊕ [ ix 0 ])
    src-p₀ {c} bd le with Ps bd
    ... | inj₂ env = scope-off D a so env (inW (step here plain-ix)) le
    ... | inj₁ own with ⊑-snoc p le
    ...   | inj₁ cp   = not-up {H = H} rp (inW (Placing.Own.world own)) cp
    ...   | inj₂ refl = Ap.body-leads here (inW (Placing.Own.world own)) (⊑-refl c)

    src-hot : ∀ {c g h} → Bσ N c g → H h → ¬ c ⊑ h
    src-hot bd hh le with Ps bd
    ... | inj₂ env = off-h so env hh le
    ... | inj₁ own = dj hh (shrink (Placing.Own.world own)) (⊑-inside le)

    -- The body's scope, its source's hot first.
    body-so : ScopeOff D′ (p ⊕ [ ix 0 ]) N
    body-so = record
      { off-p = λ { (inj₁ sb) → src-p₀ (proj₂ (hot-src m sb)) ; (inj₂ env) → scope-off D a so env (inW (step here plain-ix)) }
      ; off-h = λ { (inj₁ sb) (inj₁ (_ , z)) → Oσ (proj₂ (hot-src m sb)) (hrow z)
                  ; (inj₁ sb) (inj₂ hh)      → src-hot (proj₂ (hot-src m sb)) hh
                  ; (inj₂ env) (inj₁ (_ , z)) → scope-off D a so env (inW (shrink (σw z)))
                  ; (inj₂ env) (inj₂ hh)      → off-h so env hh } }

    -- Its rows, once its body's boundaries lead none of the body's.
    module Rows′ (Oβ : ∀ {c g y e} → bdM m n b ρ′ u′ (dbd D′) (p ⊕ [ ix 0 ]) N c g → Cut n b ρ′ (p ⊕ [ ix 0 ]) N y e → ¬ c ⊑ y) where

      -- A source boundary, against the body's rows and the source's marks.
      src-body : ∀ {c g y e} → Bσ N c g → Cut n b ρ′ (p ⊕ [ ix 0 ]) N y e → ¬ c ⊑ y
      src-body {c} bd y = world-off leads (src-p₀ bd) hots (inW (bw y))
        where
          leads : ∀ {w} → W⁼ (Hots (den D′ N)) (p ⊕ [ ix 0 ]) w → ¬ w ⊑ c
          leads = conn-gap-at m ρ uρ D n s p a hD (λ N → proj₁) Ps bd

          hots : ∀ {h} → Hots (den D′ N) h → ¬ c ⊑ h
          hots (inj₁ (_ , z)) = Oσ bd (hrow z)
          hots (inj₂ hh)      = src-hot bd hh

      -- A body boundary, against a source row.
      body-src : ∀ {c g k e} → Bβ N c g → Cut n s ρ r N k e → ¬ c ⊑ k
      body-src bd x le with Pb bd
      ... | inj₁ own        = Ap.body-leads (inW (Placing.Own.world own)) (inW (kw x)) le
      ... | inj₂ (inj₁ sb)  = Oσ (proj₂ (hot-src m sb)) x le
      ... | inj₂ (inj₂ env) = scope-off D a so env (inW (shrink (kw x))) le

      src : ∀ {c g y e} → Bσ N c g → Connecting.ConnT p (Cut n s ρ r N) (Cut n b ρ′ (p ⊕ [ ix 0 ]) N) y e → ¬ c ⊏ y
      src bd (Connecting.body y)           (le , _) = src-body bd y le
      src bd (Connecting.burst {k} x _)    lt = Oσ bd x (⊏-snoc k lt)
      src bd (Connecting.echo {k} x _ _ _) lt = Oσ bd x (⊏-snoc k lt)
      src bd (Connecting.kept {k} x _ _ _) lt = Oσ bd x (⊏-snoc k lt)

      off : ∀ {c g y e} → ConnBd.CBd p (Cut n s ρ r) (Cut n b ρ′ (p ⊕ [ ix 0 ])) Bσ Bβ N c g
          → Connecting.ConnT p (Cut n s ρ r N) (Cut n b ρ′ (p ⊕ [ ix 0 ]) N) y e → ¬ c ⊏ y
      off (ConnBd.bodyB bd) (Connecting.body y)           (le , _) = Oβ bd y le
      off (ConnBd.bodyB bd) (Connecting.burst {k} x _)    lt = body-src bd x (⊏-snoc k lt)
      off (ConnBd.bodyB bd) (Connecting.echo {k} x _ _ _) lt = body-src bd x (⊏-snoc k lt)
      off (ConnBd.bodyB bd) (Connecting.kept {k} x _ _ _) lt = body-src bd x (⊏-snoc k lt)
      off (ConnBd.burstB bd _)  y = src bd y
      off (ConnBd.echoB bd _ _) y = src bd y
      off (ConnBd.keptB bd _ _) y = src bd y

private
  as-spin : ∀ {Γ A N} (l : Later Timeline Γ A) {ρ : All Tb.Listed Γ} p {k e} → TR (listC (3 + N) zero (defer l) ρ p) k e → TR (S (3 + N) p) k e
  as-spin {N = N} l p x = at-tr refl (tr-at (spin-is (3 + N) l p) x)

mutual
  -- NO ROW OF A CUT LIES UNDER ITS BOUNDARIES, once the scope's lead
  -- neither the subscription nor a hot row.
  tree-off : (m : Bool) → ∀ {Γ A} n (o : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ)
           → ∀ p → Admits D p → ∀ {N} → ScopeOff D p N
           → ∀ {b g y e} → bdM m n o ρ uρ (dbd D) p N b g → Cut n o ρ p N y e → ¬ b ⊑ y
  tree-off m n o ρ uρ D p a {N} so {b} {y = y} bd x le with b ≟ᵖ y
  ... | yes refl = Cuts.Bounded.gap (tree-bounded m n o ρ uρ D p a) bd x (⊑-refl b)
  ... | no ne    = tree-off′ m n o ρ uρ D p a so bd x (le , ne)

  -- Strictly.
  tree-off′ : (m : Bool) → ∀ {Γ A} n (o : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ)
            → ∀ p → Admits D p → ∀ {N} → ScopeOff D p N
            → ∀ {b g y e} → bdM m n o ρ uρ (dbd D) p N b g → Cut n o ρ p N y e → ¬ b ⊏ y
  tree-off′ m n (cold c) ρ uρ D p a {N} so {b} (refl , _ , xb , _) x ((l ∷ ys , refl) , _) =
    InvAt.flat (cold-inv c p (admits-at D a N)) (entered xb) (entered (proj₁ (cold-row n c ρ p x)))
    where
      entered : ∀ {y e} → InE (start (seat c p) (tape c)) y e → enter (Op.cold c) p y e
      entered x = x , cold-reach (seat c p) (tape c) (real-seat c p (proj₁ (proj₁ a))) x
  tree-off′ m n (cold c) ρ uρ D p a so {b} _ x (([] , eq) , ne) = ne (sym (trans eq (⊕-identityʳ b)))
  tree-off′ m n empty   ρ uρ D p a so () _
  tree-off′ m n (of xs) ρ uρ D p a so () _
  tree-off′ m n (map f s) ρ uρ D p a {N} so bd x (le , _) =
    let (_ , x₀ , _) = tr-map→ f (listC (3 + N) n s (ρ N) p) (via (map-is (3 + N) n f s p) x) in tree-off m n s ρ uρ D p a so bd x₀ le
  tree-off′ m n (scan f z s) ρ uρ D p a {N} so bd x (le , _) =
    tree-off m n s ρ uρ D p a so bd (proj₂ (scan-src (proj₁ (scan-of f z (listC-ok (3 + N) n s (uρ N) p)) (via (scan-is (3 + N) n f z s p) x)))) le
  tree-off′ m n (takeWhile i q s) ρ uρ D p a {N} so (bd , _) x lt
    with take-stands i q (tr-take→ i q (listC (3 + N) n s (ρ N) p) (via (take-is (3 + N) n i q s p) x))
  ... | y , (_ , x₀) , inj₁ refl              = tree-off m n s ρ uρ D p a so bd x₀ (proj₁ lt)
  ... | y , (_ , x₀) , inj₂ (l , _ , refl)    = tree-off m n s ρ uρ D p a so bd x₀ (⊏-snoc y lt)
  tree-off′ false n (flatMap op f s) ρ uρ D p a so bd              x lt = join-off false n op f s ρ uρ D p a so bd x lt
  tree-off′ true  n (flatMap op f s) ρ uρ D p a so (FlatW.ownB bd) x lt = join-off true n op f s ρ uρ D p a so bd x lt
  tree-off′ true  n (flatMap op f s) ρ uρ D p a {N} so (FlatW.watchB env _) x lt =
    scope-off D a so env (inW (InvAt.world (tab-at n (flatMap op f s) uρ D a N) x)) (proj₁ lt)
  tree-off′ m n (connect s b) ρ uρ D p a {N} so bd x lt =
    O.Rows′.off (tree-off m n b C.ρ′ C.u′ C.D′ (p ⊕ [ ix 0 ]) C.a′ O.body-so) bd (conn-tr→ n s b uρ p x) lt
    where
      module C = ConnO m ρ uρ D n s b p a N
      module O = ConnO.Off m ρ uρ D n s b p a N so (tree-off m n s ρ uρ D (p ⊕ [ ix 1 ]) (admits-step D a) (scope-in D a so (inW (step here plain-ix))))
  tree-off′ m n (connected i) ρ uρ D p a {N} so bd x lt =
    scope-off D a so (env-in (dbd D) i bd) (inW (InvAt.world (tab-at n (connected i) uρ D a N) x)) (proj₁ lt)
  tree-off′ m zero (defer l) ρ uρ D p a {N} so (refl , refl) x lt with sp→ (as-spin {N = N} l p x)
  ... | i , _ , refl , refl = not-up {H = λ _ → ⊥} (proj₁ (proj₁ a)) here (⊏-snoc p lt)
  tree-off′ m (suc n) (defer l) ρ uρ D p a {N} so bd x lt with defer-tr→ n l uρ p x
  ... | inj₂ x₀ = tree-off m n (Later.force l) ρ uρ D (p ⊕ [ ix 1 ]) (admits-step D a) (scope-in D a so (inW (step here plain-ix))) bd x₀ (proj₁ lt)
  ... | inj₁ (refl , refl) with tree-placed m n (Later.force l) ρ uρ D (p ⊕ [ ix 1 ]) (admits-step D a) bd
  ...   | inj₂ env = off-p so env (⊏-snoc p lt)
  ...   | inj₁ own = not-up {H = Hots (den D N)} (proj₁ (proj₁ a)) (inW (Placing.Own.world own)) (⊏-snoc p lt)

  -- A FLATMAP'S OWN, by its join.
  join-off : (m : Bool) → ∀ {Γ A B} n op (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ)
           → ∀ p → Admits D p → ∀ {N} → ScopeOff D p N
           → ∀ {b g y e} → join-bd op p (Cut n s ρ p) (bdM m n s ρ uρ (dbd D) p) (λ v q → Cut n (f v) ρ q) (λ v q → bdM m n (f v) ρ uρ (dbd D) q) N b g
           → Cut n (flatMap op f s) ρ p N y e → ¬ b ⊏ y
  join-off m n (mergeᶠ nothing) f s ρ uρ D p a {N} so bd x =
    JoinO.off (Cut n s ρ p) (bdM m n s ρ uρ (dbd D) p) (λ v q → Cut n (f v) ρ q) (λ v q → bdM m n (f v) ρ uρ (dbd D) q) (λ _ _ → ⊤) (λ _ _ _ → ⊥)
      (λ {N} {y} {e} {e′} → tab-func n s uρ D a {N} {y} {e} {e′})
      (λ N → Hots (den D N)) (EnvB (dbd D)) p (λ N → tab-at n s uρ D a N) (λ N → proj₂ (admits-at D a N))
      (λ {N} {q} {v} {y} {e} x l → InvAt.world (tab-at n (f v) uρ D (admits-row n s uρ D a x) N) l)
      (λ {N} {b} {g} → tree-placed m n s ρ uρ D p a {N} {b} {g})
      (λ {N} {q} {v} x {M} {b} {g} → tree-placed m n (f v) ρ uρ D (q ⊕ [ ix 1 ]) (admits-row n s uρ D a x) {M} {b} {g})
      N (scope-off D a so) (tree-off m n s ρ uρ D p a so) (λ {q} {v} x → lane-off m n f s ρ uρ D p a so {q} {v} x) bd (merge-tr→ n f s uρ p x)
  join-off m n switchᶠ f s ρ uρ D p a {N} so bd x =
    JoinO.off (Cut n s ρ p) (bdM m n s ρ uρ (dbd D) p) (λ v q → Cut n (f v) ρ q) (λ v q → bdM m n (f v) ρ uρ (dbd D) q) (λ _ _ → ⊤) (λ N → Superseded (Cut n s ρ p N))
      (λ {N} {y} {e} {e′} → tab-func n s uρ D a {N} {y} {e} {e′})
      (λ N → Hots (den D N)) (EnvB (dbd D)) p (λ N → tab-at n s uρ D a N) (λ N → proj₂ (admits-at D a N))
      (λ {N} {q} {v} {y} {e} x l → InvAt.world (tab-at n (f v) uρ D (admits-row n s uρ D a x) N) l)
      (λ {N} {b} {g} → tree-placed m n s ρ uρ D p a {N} {b} {g})
      (λ {N} {q} {v} x {M} {b} {g} → tree-placed m n (f v) ρ uρ D (q ⊕ [ ix 1 ]) (admits-row n s uρ D a x) {M} {b} {g})
      N (scope-off D a so) (tree-off m n s ρ uρ D p a so) (λ {q} {v} x → lane-off m n f s ρ uρ D p a so {q} {v} x) bd (sw-tr→ n f s uρ p x)
  join-off m n exhaustᶠ f s ρ uρ D p a {N} so bd x =
    JoinO.off (Cut n s ρ p) (bdM m n s ρ uρ (dbd D) p) (λ v q → Cut n (f v) ρ q) (λ v q → bdM m n (f v) ρ uρ (dbd D) q)
      (λ N → ExhaustOn.Run (At (λ v q → Cut n (f v) ρ q N)) (Cut n s ρ p N)) (λ _ _ _ → ⊥)
      (λ {N} {y} {e} {e′} → tab-func n s uρ D a {N} {y} {e} {e′})
      (λ N → Hots (den D N)) (EnvB (dbd D)) p (λ N → tab-at n s uρ D a N) (λ N → proj₂ (admits-at D a N))
      (λ {N} {q} {v} {y} {e} x l → InvAt.world (tab-at n (f v) uρ D (admits-row n s uρ D a x) N) l)
      (λ {N} {b} {g} → tree-placed m n s ρ uρ D p a {N} {b} {g})
      (λ {N} {q} {v} x {M} {b} {g} → tree-placed m n (f v) ρ uρ D (q ⊕ [ ix 1 ]) (admits-row n s uρ D a x) {M} {b} {g})
      N (scope-off D a so) (tree-off m n s ρ uρ D p a so) (λ {q} {v} x → lane-off m n f s ρ uρ D p a so {q} {v} x) bd (ex-tr→ n f s uρ p x)
  join-off m n (mergeᶠ (just k)) f s ρ uρ D p a {N} so bd x =
    CcO.off (cc-tree m n k f s ρ uρ D p a)
      N (scope-off D a so) (tree-off m n s ρ uρ D p a so)
      (λ {v} {q} ad w → tree-off m n (f v) ρ uρ D q ad (scope-in D a so (inW w))) bd (cc-tr→ n f s uρ p k x)

  -- A lane's, subscribed under its value's row.
  lane-off : (m : Bool) → ∀ {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ)
           → ∀ p → Admits D p → ∀ {N} → ScopeOff D p N → ∀ {q v} (x : Cut n s ρ p N q (out v))
           → ∀ {b g y e} → bdM m n (f v) ρ uρ (dbd D) (q ⊕ [ ix 1 ]) N b g → Cut n (f v) ρ (q ⊕ [ ix 1 ]) N y e → ¬ b ⊑ y
  lane-off m n f s ρ uρ D p a {N} so {q} {v} x =
    tree-off m n (f v) ρ uρ D (q ⊕ [ ix 1 ]) (admits-row n s uρ D a x) (scope-in D a so (inW (step (inW (InvAt.world (tab-at n s uρ D a N) x)) plain-ix)))
