{-# OPTIONS --safe --guardedness #-}

-- A PROPERTY OF POSITIONS THAT EVERY STEP BELOW ONE KEEPS IS KEPT BY EVERY
-- READING subscribed where it holds: an operator hangs its rows below its
-- subscription, its inputs' rows and its lanes' ends.  A timer's cascades
-- and an `ending` leaf's seat are the leaves' own business: a property
-- need not be kept by either.
module simultaneous.Keeps where

open import Data.Empty using (⊥)
open import Data.List using (List; [_])
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans; m<m+n)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (mergeᶠ; switchᶠ; exhaustᶠ)
open import denotation.Position using (Pos; Label; Root; ix; sub; last; nested; fired; _▸_; tick; _⊕_)
open import denotation.Events using (From; done; quiet; at; Frame; module Frame∞; module From∞; emit; stall; close; fixed; frames;
  burst)
open import denotation.EmissionSet using (EmissionSet; Den; out; InE; at-out; at-skip; at-end; on-out; on-skip; enter; hot; Proper;
  shown; heard; ended; late; spin; map-out; map-skip; map-pin; map-end; guard; body; After;
  LaneOf; module Op; module Scan; module TakeWhile; module Joining; module Bounded;
  module Connecting)
open import denotation.Laws.Worlds.Leaves using (of-idx)
open import denotation.Laws.Nth using (module Nths)
open import adequacy.SubOne using (acc-at)

-- A step an operator takes below a position.
data Own : Label → Set where
  own-ix   : ∀ {i} → Own (ix i)
  own-last : Own last
  own-sub  : ∀ {p} → Own (sub p)

module _ {Q : Pos → Set} (down : ∀ {q l} → Own l → Q q → Q (q ⊕ [ l ])) where

  Kept : ∀ {A} → EmissionSet A → Set
  Kept t = ∀ {y e} → t y e → Q y

  -- Kept wherever it is read.
  record Keep {A} (d : Den A) : Set where
    constructor keep-at
    field keeps : ∀ p → Q p → Kept (enter d p)
  open Keep

  ----------------------------------------------------------------------
  -- Leaves

  of-keep : ∀ {A} (xs : List A) → Keep (Op.of xs)
  of-keep xs .keeps p qp (x , _) with of-idx p 0 xs x
  ... | inj₁ (_ , _ , refl) = down own-ix qp
  ... | inj₂ refl           = down own-last qp

  empty-keep : ∀ {A} → Keep (Op.empty {A})
  empty-keep .keeps p qp (at-end , _) = down own-last qp

  spin-keep : ∀ {A} → Keep (Op.⊥ {A})
  spin-keep .keeps p qp (spin _ , _) = down own-ix qp

  -- A fixed cold, once its timers' steps are kept: they fire in a later
  -- tick than it is subscribed in.
  module _ (timer : ∀ {p t e l} → Q p → tick p < t → Own l → Q (fired t e ▸ l)) where
    mutual
      frames-keep : ∀ {A t} p e (m : From A (suc t)) → Q p → Q e → Kept (InE (frames (tick p) e m))
      frames-keep p e done        qp qe at-end = qe
      frames-keep p e (at t le b) qp qe x      = burst-keep p (fired (tick p + t) e) 0 b qp (timer {p} {tick p + t} {e} qp (m<m+n (tick p) (≤-trans (s≤s z≤n) le))) x

      burst-keep : ∀ {A t} p (r : Root) i (b : Frame A t) → Q p → (∀ {l} → Own l → Q (r ▸ l)) → Kept (InE (burst (tick p) r i b))
      burst-keep p r i (emit a k) qp h at-out      = h own-ix
      burst-keep p r i (emit a k) qp h (on-out x)  = burst-keep p r (suc i) k qp h x
      burst-keep p r i (stall k)  qp h at-skip     = h own-ix
      burst-keep p r i (stall k)  qp h (on-skip x) = burst-keep p r (suc i) (Frame∞.force k) qp h x
      burst-keep p r i (close k)  qp h at-skip     = h own-ix
      burst-keep p r i (close k)  qp h (on-skip x) = frames-keep p (r ▸ last) (From∞.force k) qp (h own-last) x

    cold-keep : ∀ {A} (m : From A 0) → Keep (Op.cold (fixed m))
    cold-keep done             .keeps p qp (at-end , _) = down own-last qp
    cold-keep quiet            .keeps p qp (() , _)
    cold-keep (at zero _ b)    .keeps p qp (x , _) = burst-keep p (nested p) 0 b qp (λ o → down o qp) x
    cold-keep (at (suc t) _ b) .keeps p qp (x , _) = burst-keep p (fired (tick p + suc t) (p ⊕ [ last ])) 0 b qp (timer {p} {tick p + suc t} {p ⊕ [ last ]} qp (m<m+n (tick p) (s≤s z≤n))) x

  ----------------------------------------------------------------------
  -- One input

  map-keep : ∀ {A B} (f : A → B) {d} → Keep d → Keep (Op.map f d)
  map-keep f k .keeps p qp (map-out x , _)  = k .keeps p qp x
  map-keep f k .keeps p qp (map-skip x , _) = k .keeps p qp x
  map-keep f k .keeps p qp (map-pin x , _)  = k .keeps p qp x
  map-keep f k .keeps p qp (map-end x , _)  = k .keeps p qp x

  scan-keep : ∀ {A B} (f : B → A → B) z {d} → Keep d → Keep (Op.scan f z d)
  scan-keep f z k .keeps p qp (Scan.sval ac , _) = k .keeps p qp (proj₂ (acc-at ac))
  scan-keep f z k .keeps p qp (Scan.sstep x , _) = k .keeps p qp x
  scan-keep f z k .keeps p qp (Scan.spin x , _)  = k .keeps p qp x
  scan-keep f z k .keeps p qp (Scan.send x , _)  = k .keeps p qp x

  take-kept : ∀ {A i keep} {t : EmissionSet A} → Kept t → Kept (TakeWhile.TakeT i keep t)
  take-kept k (TakeWhile.pass x _ _)   = k x
  take-kept k (TakeWhile.fail x _ _ _) = down own-ix (k x)
  take-kept k (TakeWhile.stop x _ _)   = down own-last (k x)
  take-kept k (TakeWhile.step x _)     = k x
  take-kept k (TakeWhile.tend x _)     = k x
  take-kept k (TakeWhile.left x _ _)   = k x

  take-keep : ∀ {A} i (keep : A → _) {d} → Keep d → Keep (Op.takeWhile i keep d)
  take-keep i keep k .keeps p qp (x , _) = take-kept (k .keeps p qp) x

  defer-keep : ∀ {A} {d : Den A} → Keep d → Keep (Op.defer d)
  defer-keep k .keeps p qp (guard , _)  = down own-ix qp
  defer-keep k .keeps p qp (body x , _) = k .keeps (p ⊕ [ ix 1 ]) (down own-ix qp) x

  ----------------------------------------------------------------------
  -- Connect

  -- A hot's rows are rekeyed below.
  hot-keep : ∀ {A} {t : EmissionSet A} → Kept t → Keep (hot t)
  hot-keep k .keeps p qp (shown x _ _ , _) = down own-sub (k x)
  hot-keep k .keeps p qp (heard x _ , _)   = down own-sub (k x)
  hot-keep k .keeps p qp (ended x _ , _)   = down own-sub (k x)
  hot-keep k .keeps p qp (late _ _ , _)    = down own-last qp

  conn-kept : ∀ {A B p} {σ : EmissionSet A} {β : EmissionSet B} → Kept σ → Kept β → Kept (Connecting.ConnT p σ β)
  conn-kept s b (Connecting.body x)       = b x
  conn-kept s b (Connecting.burst x _)    = down own-ix (s x)
  conn-kept s b (Connecting.echo x _ _ _) = down own-ix (s x)
  conn-kept s b (Connecting.kept x _ _ _) = down own-ix (s x)

  connect-keep : ∀ {A B} {s : Den A} {F : Den A → Den B} → Keep s → (∀ {h} → Keep h → Keep (F h)) → Keep (Op.connect s F)
  connect-keep {s = s} {F} ks kF .keeps p qp (x , _) = conn-kept σk (kF {hot (Proper (enter s (p ⊕ [ ix 1 ])))} (hot-keep (λ y → σk (proj₁ y))) .keeps (p ⊕ [ ix 0 ]) (down own-ix qp)) x
    where
      σk : Kept (enter s (p ⊕ [ ix 1 ]))
      σk = ks .keeps (p ⊕ [ ix 1 ]) (down own-ix qp)

  ----------------------------------------------------------------------
  -- FlatMap

  -- A joiner's rows are its outer's and its lanes', or one step below.
  join-kept : ∀ {A B} {L : Pos → A → EmissionSet B} {o : EmissionSet A} {Over Runs Cut Hand} → Kept o → (∀ {q a} → o q (out a) → Kept (L q a))
            → Kept (Joining.JoinT L o (λ _ _ → ⊥) Over Runs Cut Hand)
  join-kept k l (Joining.val x)             = down own-ix (k x)
  join-kept k l (Joining.step x)            = k x
  join-kept k l (Joining.opin x)            = k x
  join-kept k l (Joining.oend x _)          = k x
  join-kept k l (Joining.opass x _)         = k x
  join-kept k l (Joining.lane x _ y _ _)    = l x y
  join-kept k l (Joining.lend x _ y _ _ _)  = l x y
  join-kept k l (Joining.lpass x _ y _ _ _) = l x y
  join-kept k l (Joining.hand x _ y _ _)    = down own-ix (l x y)
  join-kept k l (Joining.left x _ y _ _)    = l x y
  join-kept k l (Joining.run () _)
  join-kept k l (Joining.rend () _ _)
  join-kept k l (Joining.rpass () _ _)
  join-kept k l (Joining.rhand () _)

  module _ {A B : Set} {f : A → Den B} (kf : ∀ a → Keep (f a)) {o : EmissionSet A} (ko : Kept o) where

    lane-kept : ∀ {q a} → o q (out a) → Kept (LaneOf f q a)
    lane-kept {q} {a} x (y , _) = kf a .keeps (q ⊕ [ ix 1 ]) (down own-ix (ko x)) y

    -- A queued lane starts below an earlier lane's end.
    module _ (n : ℕ) where
      open Bounded n f o using (Sub; Starts; room; freed; queued; Kth; Sched; Lane)
      open Nths o using (nth-val)

      mutual
        sub-kept : ∀ i {q s a} → Sub i q s a → Kept (After (f a) s)
        sub-kept i {s = s} {a} (nt , st) (y , _) = kf a .keeps s (start-kept i (ko (nth-val nt)) st) y

        start-kept : ∀ i {q s} → Q q → Starts i q (Sched i) s → Q s
        start-kept i qq (room _)              = down own-ix qq
        start-kept i qq (freed _ _)           = down own-ix qq
        start-kept i qq (queued _ _ kc _ _)   = down own-ix (kth-kept i kc)

        kth-kept : ∀ i {c} → Kth (_≡ c) (Sched i) 0 → Q c
        kth-kept (suc i) (inj₁ (_ , (_ , _ , _ , nt , st , aft) , refl)) = sub-kept i (nt , st) aft
        kth-kept (suc i) (inj₂ k)                                        = kth-kept i k

      sched-kept : ∀ {q a} → o q (out a) → Kept (Lane q a)
      sched-kept x (i , _ , sb , aft) = sub-kept i sb aft

  flat-keep : ∀ {A B} op {f : A → Den B} {d : Den A} → (∀ a → Keep (f a)) → Keep d → Keep (Op.flatMap op f d)
  flat-keep (mergeᶠ nothing)  {f} {d} kf kd .keeps p qp (x , _) = join-kept (kd .keeps p qp) (λ y → lane-kept {f = f} kf {enter d p} (λ {k} {e} → kd .keeps p qp {k} {e}) y) x
  flat-keep (mergeᶠ (just n)) {f} {d} kf kd .keeps p qp (x , _) = join-kept (kd .keeps p qp) (λ y → sched-kept {f = f} kf {enter d p} (λ {k} {e} → kd .keeps p qp {k} {e}) n y) x
  flat-keep switchᶠ           {f} {d} kf kd .keeps p qp (x , _) = join-kept (kd .keeps p qp) (λ y → lane-kept {f = f} kf {enter d p} (λ {k} {e} → kd .keeps p qp {k} {e}) y) x
  flat-keep exhaustᶠ          {f} {d} kf kd .keeps p qp (x , _) = join-kept (kd .keeps p qp) (λ y → lane-kept {f = f} kf {enter d p} (λ {k} {e} → kd .keeps p qp {k} {e}) y) x
