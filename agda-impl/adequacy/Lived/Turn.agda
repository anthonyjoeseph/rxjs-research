{-# OPTIONS --safe --guardedness #-}

-- ONE TURN OF THE LIVE RUN, read as the pure loop's.  Each leaf read as
-- what its script has left (`K`), the machine's own steps are the pure
-- one's (`settled-as`), and a cold's turn — its script stepped, what it
-- sends pushed and taken from its cell — is the pure loop's push of its
-- tape (`speaks`); so is an instant's end, told (`tells`).
open import operation.driver.Scripted using (Memory; module Scripted)

module adequacy.Lived.Turn (V : Memory) (R : Set) where

open import Data.Bool using (true; false; not; _∧_; _∨_; if_then_else_)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_; tabulate) renaming (map to all-map)
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ; ++⁻ʳ)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

open import Tree using (cold)
open import denotation.Events using (Timeline; emit; stall; close; seat; tape)
open import denotation.Position using (Time; tick; ix; _▸_)
open import operation.Key using (Key) renaming (at to atᴷ)
import operation.Live as Live
open import operation.Live using (Inbox; inbox; Leaf; made; told; sent; keeps; oldest)
open import operation.driver.Pure using (Tape; play; ending; over; due; opening; module Machine; module World)
open import operation.driver.Scripted using (Script; script)
import operation.Leaves as Leaves
import operation.Places as Places
import operation.Reread as Reread
import operation.Searches as Searches
open import adequacy.Pushed.Reach using (_≈_; rest)
import adequacy.Pushed.Stack as Pushed
import adequacy.Lived.Stack as Lived
open import adequacy.Lived.Sane V R using (Apart; ref; Place; places; everyK; Wrote; wrote)
open import adequacy.Lived.Word using (Next; ended; shut; said; held; moved)

open Memory V using (Mem; at; size; read; write; new; write-read; write-size; write-else)
open Scripted V R using (Made; view; Sim; sim; module Liveᴹ)
open Liveᴹ using (Conf; ⟨_,_,_,_⟩; Ctx; St; plug; dirs; closed; top; pend; coldS; absorbed; subscribing; rising; nx; cp; poke; calm; gone; leaf; Mode)
open Places Timeline (Leaf Made) using (before; after; around; hole; hole-of; at-leaf; poke-leaf; cold; node)
private
  module P  = Pushed.Stack R
  module L  = Lived V R
  module W  = World R
  module T  = Places Timeline Tape
  module Lᴸ = Scripted.Live.Loop V R

-- A run, its cells read.
K : Mem → Conf R → Machine.Conf R
K m k = Leaves.Read.conf Timeline (λ {A} → view m {A}) k

private
  module _ (m : Mem) where
    open Leaves.Steady Timeline {Leaf Made} {Tape} (λ {A} → view m {A}) public
    open Searches.Alike Timeline {Leaf Made} {Tape} (λ {A} → view m {A}) (λ _ → nothing) (λ _ → nothing) (λ _ → nothing) (λ _ → nothing) public
      using (next-is; step-is; Heard; Hears)

  heard : ∀ m (k : Conf R) → Heard m {R} k
  heard m ⟨ c , s , _ , _ ⟩ = tabulate λ _ → refl , λ ()

-- The pure loop's state at a turn.
pure : Machine.Conf R → W.Sim
pure k = W.sim k 0 [] 0

next-as : ∀ m k → W.Loop.next (K m k) ≡ Lᴸ.next k
next-as m k = next-is m {R} k (heard m k)

------------------------------------------------------------------------
-- The machine's own turn

data Settled (b : Maybe Key) (k : Conf R) (m : Mem) : Set₁ where
  stops  : (∀ h rs n → L.turned (L.settle b) (sim k m h rs n) ≡ ([] , sim k m h rs n)) → proj₁ (P.turned (P.settle b) (pure (K m k))) ≡ [] → Settled b k m
  goes   : ∀ {k′ r c} → (∀ h rs n → L.turned (L.settle b) (sim k m h rs n) ≡ (L.settle b ∷ [] , sim k′ m h (rs ++ r) n))
         → P.turned (P.settle b) (pure (K m k)) ≡ (P.settle b ∷ [] , W.sim (K m k′) c r 0) → everyK k′ ≡ everyK k → Settled b k m
  starts : ∀ {Γ A} {c : Ctx R Γ A} {x p q ck} → k ≡ ⟨ c , pend (cold x) p , subscribing , q ⟩
         → (∀ h rs n → L.turned (L.settle b) (sim k m h rs n) ≡ L.settled b false (Liveᴹ.starting x p λ l → ⟨ c , coldS {u = p} true l , absorbed , p ⟩) (sim k m h rs n))
         → P.turned (P.settle b) (pure (K m k)) ≡ (P.burst (just p) ∷ P.settle b ∷ [] , W.sim Machine.⟨ ctx m c , Machine.coldS {u = p} true (opening (seat x p) (tape x p)) , Machine.absorbed , p ⟩ ck [] 0)
         → Settled b k m

private
  tears-same : ∀ t m → L.tearsᵐ t m ≡ m
  tears-same []                 m = refl
  tears-same ((_ , _ , made r) ∷ t) m = trans (cong (L.tearsᵐ t) (Memory.write-back V r m)) (tears-same t m)
  tears-same ((_ , _ , told _) ∷ t) m = tears-same t m

  calm-as : ∀ m k → Machine.calm (K m k) ≡ calm k
  calm-as m ⟨ c , s , absorbed , p ⟩    = refl
  calm-as m ⟨ c , s , subscribing , p ⟩ = refl
  calm-as m ⟨ c , s , rising e , p ⟩    = refl

settled-as : ∀ b k m → Settled b k m
settled-as b k m = by (calm k ∧ not (Lᴸ.below b (Lᴸ.next k))) refl (cong₂ (λ x y → x ∧ not (W.Loop.below b y)) (calm-as m k) (next-as m k))
                      (Lᴸ.step k) refl (W.Loop.step (K m k)) refl (step-is m {R} k (heard m k)) (Searches.Within.step-keeps Timeline (Leaf Made) (λ _ → nothing) (λ _ → nothing) k)
  where
    module S = Searches.Within Timeline (Leaf Made) (λ _ → nothing) (λ _ → nothing)
    finᴾ = Machine.calm (K m k) ∧ not (W.Loop.below b (W.Loop.next (K m k)))
    finᴸ = calm k ∧ not (Lᴸ.below b (Lᴸ.next k))
    by : ∀ fin → finᴸ ≡ fin → finᴾ ≡ calm k ∧ not (W.Loop.below b (Lᴸ.next k)) → ∀ st → Lᴸ.step k ≡ st → ∀ st′ → W.Loop.step (K m k) ≡ st′ → Like m st′ st → S.Did k st → Settled b k m
    by true e e′ st es st′ es′ lk dd =
      stops (λ h rs n → cong (λ x → L.settled b x (Lᴸ.step k) (sim k m h rs n)) e) (cong (λ x → proj₁ (P.settled b x (W.Loop.step (K m k)) (pure (K m k)))) (trans e′ e))
    by false e e′ _ es _ es′ (moved {k′} {r} {t}) (S.node kp) =
      goes (λ h rs n → trans (cong₂ (λ x y → L.settled b x y (sim k m h rs n)) e es) (cong (λ z → _ , sim k′ z h (rs ++ r) n) (tears-same t m)))
           (cong₂ (λ x y → P.settled b x y (pure (K m k))) (trans e′ e) es′) kp
    by false e e′ _ es _ es′ lk (S.cold {x = x} {p} refl) with lk
    ... | starting κ = starts refl (λ h rs n → cong₂ (λ x y → L.settled b x y (sim k m h rs n)) e es)
                         (trans (cong₂ (λ x y → P.settled b x y (pure (K m k))) (trans e′ e) es′) (cong (λ z → _ , W.sim z _ [] 0) (κ (told (opening (seat x p) (tape x p))))))
    by false e e′ _ es _ es′ turn  dd = stops (λ h rs n → cong₂ (λ x y → L.settled b x y (sim k m h rs n)) e es) (cong₂ (λ x y → proj₁ (P.settled b x y (pure (K m k)))) (trans e′ e) es′)
    by false e e′ _ es _ es′ quiet dd = stops (λ h rs n → cong₂ (λ x y → L.settled b x y (sim k m h rs n)) e es) (cong₂ (λ x y → proj₁ (P.settled b x y (pure (K m k)))) (trans e′ e) es′)

------------------------------------------------------------------------
-- A cell, twice written

private
  -- A cell written, whatever it holds.
  record Put {A} (r : Made A) (b : Inbox Script A) (m m′ : Mem) : Set₁ where
    constructor puts
    field
      sized : size m′ ≡ size m
      else′ : ∀ {B} (r′ : Made B) → at r ≢ at r′ → read r′ m′ ≡ read r′ m
      holds : read r m′ ≡ b

  put-once : ∀ {A} (r : Made A) b m → Put r b m (write r b m)
  put-once r b m = puts (write-size r b m) (λ r′ ne → write-else r b m r′ ne) (write-read r b m)

  put-on : ∀ {A} {r : Made A} {b m m′} f → Put r b m m′ → Put r (f b) m (L.inCell r f m′)
  put-on {r = r} {b} {m} {m′} f (puts z e h) =
    puts (trans (write-size r _ m′) z) (λ r′ ne → trans (write-else r _ m′ r′ ne) (e r′ ne)) (trans (write-read r _ m′) (cong f h))

  wrote-of : ∀ {A} {r : Made A} {b m m′} → Put r b m m′ → Inbox.waiting b ≡ [] ⊎ Script.left (Inbox.own b) ≡ over → Wrote r (Inbox.own b) m m′
  wrote-of (puts z e refl) w = wrote z e w refl

  -- What was sent alone is the oldest, and leaves nothing waiting.
  alone : ∀ {A} n (e : Maybe A) (b : Inbox Script A) → Inbox.waiting b ≡ []
        → Σ (Inbox Script A) λ b′ → oldest (λ o _ → Script.put o) n (sent e b) ≡ just (e , Script.put (Inbox.own b) , b′) × Inbox.waiting b′ ≡ [] × Inbox.own b′ ≡ Inbox.own b
  alone n e b@(inbox .[] u i true  o) refl = _ , refl , refl , refl
  alone n e b@(inbox .[] u i false o) refl = _ , refl , refl , refl

-- A cold's observer, a subscription returned.
returned-as : ∀ {A} (r : Made A) m → Inbox.waiting (read r m) ≡ [] ⊎ Script.left (Inbox.own (read r m)) ≡ over → Wrote r (Inbox.own (read r m)) m (L.inCell r Live.returned m)
returned-as r m w = wrote-of (put-on Live.returned (puts refl (λ _ _ → refl) refl)) w

halt-same : ∀ {A} (r : Made A) m → L.haltᵐ r m ≡ m
halt-same r m = Memory.write-back V r m

shuts-as : ∀ {A} (r : Made A) b m → L.shutsᵐ r b m ≡ L.inCell r Live.returned m
shuts-as r true  m = halt-same r (L.inCell r Live.returned m)
shuts-as r false m = refl

------------------------------------------------------------------------
-- A leaf of the run, pushed

private
  -- Two memories that differ only at a cold read all else alike.
  ctx-as : ∀ {Γ A B} {r : Made B} {s m m′} (c : Ctx R Γ A) → Wrote r s m m′ → All (λ y → Apart (just (at r)) (ref y)) (before c ++ after c) → ctx m c ≡ ctx m′ c
  ctx-as {r = r} {m = m} {m′} c (wrote _ el _ _) ne =
    Reread.ctx-again Timeline (λ {A} → view m {A}) (λ {A} → view m′ {A}) c (all-map (λ {y} → same {y}) (++⁻ˡ (before c) ne)) (all-map (λ {y} → same {y}) (++⁻ʳ (before c) ne))
    where
      same : ∀ {y} → Apart (just (at r)) (ref y) → view m (proj₂ (proj₂ y)) ≡ view m′ (proj₂ (proj₂ y))
      same {_ , _ , made r′} ne = sym (cong (λ b → Script.left (Inbox.own b)) (el r′ ne))
      same {_ , _ , told _}  ne = refl

  module _ {ν Γ A Γ′ B} {c : Ctx R Γ A} {s : St Γ A} {p} (c′ : Ctx R Γ′ B) b l (fit : plug c′ (coldS {u = ν} b l) ≡ plug c s) where
    k₁ : Conf R
    k₁ = ⟨ c , s , absorbed , p ⟩

    asked-as : Lᴸ.asked (poke (dirs c′) k₁) ≡ not b ∨ closed c′
    asked-as = cong Lᴸ.asked (poke-leaf c s {absorbed} {p} c′ b l fit)

    live-push : ∀ m h rs n → L.turned (L.push (dirs c′)) (sim k₁ m h rs n) ≡ L.pushed (Lᴸ.next k₁) true (at-leaf {ν} c′ b l (closed c′) p) (sim k₁ m h rs n)
    live-push m h rs n = cong (λ x → L.pushed (Lᴸ.next k₁) true x (sim k₁ m h rs n)) (poke-leaf c s {absorbed} {p} c′ b l fit)

    pure-push : ∀ m → P.turned (P.push (dirs c′)) (pure (K m k₁)) ≡ P.pushed (Lᴸ.next k₁) true (W.deliver (T.at-leaf {ν} (ctx m c′) b (view m l) (closed c′) p)) (pure (K m k₁))
    pure-push m = cong₂ (λ x y → P.pushed x true (W.deliver y) (pure (K m k₁))) (next-as m k₁)
      (trans (cong (λ π → Machine.poke π (K m k₁)) (sym (dirs-is m c′)))
        (trans (T.poke-leaf (ctx m c) (st m s) {Machine.absorbed} {p} (ctx m c′) b (view m l) (trans (plug-is m c′ (coldS {u = ν} b l)) (trans (cong (st m) fit) (sym (plug-is m c s)))))
               (cong (λ x → T.at-leaf {ν} (ctx m c′) b (view m l) x p) (closed-is m c′))))

-- The pure loop's push of a cold that has nothing to say: at rest, where
-- the live run is.
record Hushed (k : Conf R) (m : Mem) (π : List ℕ) {A} (r : Made A) (s′ : Script A) (m₁ : Mem) : Set₁ where
  constructor hushed
  field
    {k°}  : Machine.Conf R
    {ck}  : Time
    cell  : Wrote r s′ m m₁
    next  : Next (Script.left (Inbox.own (read r m))) (Script.left s′)
    from  : Script.from s′ ≡ Script.from (Inbox.own (read r m))
    push  : P.turned (P.push π) (pure (K m k)) ≡ (P.settle (Lᴸ.next k) ∷ [] , W.sim k° ck [] 0)
    rests : Machine.calm k° ≡ true
    near  : k° ≈ K m₁ k

-- A script's step: in silence; sent, and not taken; or sent and taken, as
-- the pure loop's push is.
data Says (k : Conf R) (m : Mem) (π : List ℕ) {A} (r : Made A) (fs : List L.Frame) : List L.Frame × Mem → Set₁ where
  hush : ∀ {s′ m₁} → Hushed k m π r s′ m₁ → Says k m π r fs ([] , m₁)
  drop : ∀ {s′ m₁} → (∀ h rs n → L.turned (L.push π) (sim k m₁ h rs n) ≡ ([] , sim k m₁ h rs n)) → Hushed k m π r s′ m₁ → Says k m π r fs (L.push π ∷ L.halts r ∷ fs , m₁)
  says : ∀ hs {m₁ s′ k′ m₂ ck} → (hs ≡ [] ⊎ hs ≡ L.halts r ∷ [])
       → (∀ h rs n → L.turned (L.push π) (sim k m₁ h rs n) ≡ (L.settle (Lᴸ.next k) ∷ [] , sim k′ m₂ h rs n))
       → P.turned (P.push π) (pure (K m k)) ≡ (P.settle (Lᴸ.next k) ∷ [] , W.sim (K m₂ k′) ck [] 0)
       → (Conf.mode k′ ≡ subscribing → ⊥) → due (Script.left (Inbox.own (read r m))) ≡ just (atᴷ (Conf.pos k′))
       → everyK k′ ≡ everyK k → Wrote r s′ m m₂ → Next (Script.left (Inbox.own (read r m))) (Script.left s′) → Script.from s′ ≡ Script.from (Inbox.own (read r m))
       → Says k m π r fs (L.push π ∷ hs ++ fs , m₁)

a-turn : ∀ {ν} {Γ A Γ′ B} {c : Ctx R Γ A} {s p} fs (c′ : Ctx R Γ′ B) b (r : Made B) m {κ} → plug c′ (coldS {u = ν} b (made r)) ≡ plug c s
     → All (λ y → Apart (just (at r)) (ref y)) (before c′ ++ after c′) → Inbox.waiting (read r m) ≡ [] → due (Script.left (Inbox.own (read r m))) ≡ just κ
     → let k = ⟨ c , s , absorbed , p ⟩ ; o = Inbox.own (read r m) in
       Says k m (dirs c′) r fs (L.scripted fs r (dirs c′) (Lᴸ.asked (poke (dirs c′) k)) (Script.from o) (Script.left o) m)
a-turn {ν} {c = c} {s} {p} fs c′ b r m {κ} fit ne wt du =
  subst (λ x → Says k m π r fs (L.scripted fs r π x (Script.from o) (Script.left o) m)) (sym (asked-as {c = c} {s} {p} c′ b (made r) fit)) (go b (closed c′) refl refl (Script.left o) refl du)
  where
    k : Conf R
    k = ⟨ c , s , absorbed , p ⟩
    π = dirs c′
    o = Inbox.own (read r m)
    b₀ = read r m

    rest-as : ∀ {x s′ m₁} → b ≡ x → Wrote r s′ m m₁ → Machine.⟨ ctx m c′ , Machine.coldS {u = ν} x (Script.left s′) , Machine.absorbed , p ⟩ ≈ K m₁ k
    rest-as {s′ = s′} {m₁} refl w = rest (trans (cong₂ (λ z t → Machine.plug z (Machine.coldS {u = ν} b t)) (ctx-as c′ w ne) (sym (cong Script.left (Wrote.own′ w))))
                                   (trans (plug-is m₁ c′ (coldS {u = ν} b (made r))) (trans (cong (st m₁) fit) (sym (plug-is m₁ c s)))))

    pure-as : ∀ {x cl t} → b ≡ x → closed c′ ≡ cl → Script.left o ≡ t → P.turned (P.push π) (pure (K m k)) ≡ P.pushed (Lᴸ.next k) true (W.deliver (T.at-leaf {ν} (ctx m c′) x t cl p)) (pure (K m k))
    pure-as refl refl refl = pure-push {c = c} {s} {p} c′ b (made r) fit m

    live-as : ∀ {x cl} → b ≡ x → closed c′ ≡ cl → ∀ m₁ h rs n → L.turned (L.push π) (sim k m₁ h rs n) ≡ L.pushed (Lᴸ.next k) true (at-leaf {ν} c′ x (made r) cl p) (sim k m₁ h rs n)
    live-as refl refl m₁ h rs n = live-push {c = c} {s} {p} c′ b (made r) fit m₁ h rs n

    kept : ∀ x cl {e : Liveᴹ.Ev _} {q} → everyK ⟨ c′ , coldS {u = ν} x (made r) , (if not cl then rising e else absorbed) , q ⟩ ≡ everyK k
    kept x cl = trans (around c′ (coldS {u = ν} x (made r))) (trans (sym (around c′ (coldS {u = ν} b (made r)))) (cong (places []) fit))

    -- After a push, with its conf written otherwise.
    conf-as : ∀ {ck z z′} → z ≡ z′ → _≡_ {A = List P.Frame × W.Sim} (P.settle (Lᴸ.next k) ∷ [] , W.sim z ck [] 0) (P.settle (Lᴸ.next k) ∷ [] , W.sim z′ ck [] 0)
    conf-as refl = refl

    -- Its script moved on, and nothing sent.
    silent : ∀ {t} s′ → Script.left o ≡ t → Next t (Script.left s′) → Script.from s′ ≡ Script.from o
           → (∀ {ck} → P.turned (P.push π) (pure (K m k)) ≡ (P.settle (Lᴸ.next k) ∷ [] , W.sim Machine.⟨ ctx m c′ , Machine.coldS {u = ν} b (Script.left s′) , Machine.absorbed , p ⟩ ck [] 0) → Hushed k m π r s′ (L.inCell r (keeps s′) m))
    silent s′ refl on fr e = hushed w on fr e refl (rest-as refl w)
      where w = wrote-of (put-once r (keeps s′ b₀) m) (inj₁ wt)

    -- What is sent taken, at where its script has it.
    module Sent (e : Maybe _) (s′ : Script _) where
      m₁ = L.inCell r (sent e) (L.inCell r (keeps s′) m)
      p₁ = put-on (sent e) (put-once r (keeps s′ b₀) m)
      lone = alone (tick p) e (keeps s′ b₀) wt
      b′ = proj₁ lone
      m₂ = write r b′ m₁
      old : oldest (λ o _ → Script.put o) (tick p) (read r m₁) ≡ just (e , Script.put s′ , b′)
      old = trans (cong (oldest (λ o _ → Script.put o) (tick p)) (Put.holds p₁)) (proj₁ (proj₂ lone))
      w₂ : Wrote r s′ m m₂
      w₂ = subst (λ s → Wrote r s m m₂) (proj₂ (proj₂ (proj₂ lone))) (wrote-of (put-on (λ _ → b′) p₁) (inj₁ (proj₁ (proj₂ (proj₂ lone)))))
      -- The run after it, read.
      read-as : ∀ x ev → Machine.⟨ ctx m c′ , Machine.coldS {u = ν} x (Script.left s′) , ev , Script.put s′ ⟩ ≡ Machine.⟨ ctx m₂ c′ , Machine.coldS {u = ν} x (view m₂ (made r)) , ev , Script.put s′ ⟩
      read-as x ev = cong₂ (λ z t → Machine.⟨ z , Machine.coldS {u = ν} x t , ev , Script.put s′ ⟩) (ctx-as c′ w₂ ne) (sym (cong Script.left (Wrote.own′ w₂)))

    go : ∀ x cl → b ≡ x → closed c′ ≡ cl → ∀ t → Script.left o ≡ t → due t ≡ just κ → Says k m π r fs (L.scripted fs r π (not x ∨ cl) (Script.from o) t m)
    go true  cl    eb ec (ending e) et du = ends cl eb ec
      where
        open Sent nothing (script (Script.from o) e over)
        ends : ∀ cl → b ≡ true → closed c′ ≡ cl → Says k m π r fs (L.push π ∷ L.halts r ∷ fs , m₁)
        ends cl eb ec = says (L.halts r ∷ []) {k′ = ⟨ c′ , coldS {u = ν} false (made r) , (if not cl then rising cp else absorbed) , e ⟩} (inj₂ refl)
          (λ h rs n → trans (live-as eb ec m₁ h rs n) (cong (λ x → let t = L.took k r cl (λ ev → λ b′ p′ → ⟨ c′ , coldS {u = ν} b′ (made r) , (if not cl then rising ev else absorbed) , p′ ⟩) x m₁ in
             (if proj₁ t then L.settle (Lᴸ.next k) ∷ [] else []) , sim (proj₁ (proj₂ t)) (proj₂ (proj₂ t)) h rs n) old))
          (trans (pure-as eb ec et) (conf-as (stops′ cl)))
          (loud cl) (cong due et) (kept false cl {cp} {e}) w₂ (subst (λ t → Next t over) (sym et) ended) refl
          where
            loud : ∀ cl → (if not cl then rising cp else absorbed) ≡ subscribing → ⊥
            loud true  ()
            loud false ()
            stops′ : ∀ cl → Machine.⟨ ctx m c′ , Machine.coldS {u = ν} false over , (if not cl then Machine.rising Machine.cp else Machine.absorbed) , e ⟩ ≡ K m₂ ⟨ c′ , coldS {u = ν} false (made r) , (if not cl then rising cp else absorbed) , e ⟩
            stops′ true  = read-as false Machine.absorbed
            stops′ false = read-as false (Machine.rising Machine.cp)
    go false cl    eb ec (ending e) et du =
      drop (λ h rs n → live-as eb ec m₁ h rs n) (hushed w (subst (λ t → Next t over) (sym et) ended) refl (pure-as eb ec et) refl (rest-as eb w))
      where
        open Sent nothing (script (Script.from o) e over)
        w = wrote-of p₁ (inj₂ refl)
    go false cl    eb ec (play τ u i t fr) et du = hush (silent (script _ _ over) et shut refl (trans (pure-as eb ec et) (conf-as (cong (λ x → Machine.⟨ ctx m c′ , Machine.coldS {u = ν} x over , Machine.absorbed , p ⟩) (sym eb)))))
    go true  true  eb ec (play τ u i t fr) et du = hush (silent (script _ _ over) et shut refl (trans (pure-as eb ec et) (conf-as (cong (λ x → Machine.⟨ ctx m c′ , Machine.coldS {u = ν} x over , Machine.absorbed , p ⟩) (sym eb)))))
    go true  false eb ec (play τ u i t (stall fr)) et du = hush (silent (script _ _ _) et held refl (trans (pure-as eb ec et) (conf-as (cong (λ x → Machine.⟨ ctx m c′ , Machine.coldS {u = ν} x _ , Machine.absorbed , p ⟩) (sym eb)))))
    go true  false eb ec (play τ u i t (close fr)) et du = hush (silent (script _ _ _) et moved refl (trans (pure-as eb ec et) (conf-as (cong (λ x → Machine.⟨ ctx m c′ , Machine.coldS {u = ν} x _ , Machine.absorbed , p ⟩) (sym eb)))))
    go true  false eb ec (play τ u i t (emit a fr)) et du =
      says [] {k′ = ⟨ c′ , coldS {u = ν} true (made r) , rising (nx a) , u ▸ ix i ⟩} (inj₁ refl)
        (λ h rs n → trans (live-as eb ec m₁ h rs n) (cong (λ x → let t = L.took k r false (λ ev → λ b′ p′ → ⟨ c′ , coldS {u = ν} b′ (made r) , rising ev , p′ ⟩) x m₁ in
           (if proj₁ t then L.settle (Lᴸ.next k) ∷ [] else []) , sim (proj₁ (proj₂ t)) (proj₂ (proj₂ t)) h rs n) old))
        (trans (pure-as eb ec et) (conf-as (read-as true (Machine.rising (Machine.nx a)))))
        (λ ()) (cong due et) (kept true false {nx a} {u ▸ ix i}) w₂ (subst (λ t → Next t _) (sym et) said) refl
      where open Sent (just a) (script (Script.from o) (u ▸ ix i) (play τ u (suc i) t fr))

-- An instant's end, told its next step: as the pure loop's push of it.
record Tells (k : Conf R) (m : Mem) (π : List ℕ) {A} (t : Tape A) : Set₁ where
  constructor tells
  field
    {t′}   : Tape A
    {k′}   : Conf R
    {ck}   : Time
    {B As} : List Place
    onward : Next t t′
    live   : ∀ h rs n → L.turned (L.push π) (sim k m h rs n) ≡ (L.settle (Lᴸ.next k) ∷ [] , sim k′ m h rs n)
    push   : P.turned (P.push π) (pure (K m k)) ≡ (P.settle (Lᴸ.next k) ∷ [] , W.sim (K m k′) ck [] 0)
    here   : everyK k ≡ B ++ (π , A , told t) ∷ As
    there  : everyK k′ ≡ B ++ (π , A , told t′) ∷ As

tells-turn : ∀ {ν} {Γ A Γ′ B} {c : Ctx R Γ A} {s p} (c′ : Ctx R Γ′ B) b (t : Tape B) m {κ} → plug c′ (coldS {u = ν} b (told t)) ≡ plug c s → due t ≡ just κ
           → Tells ⟨ c , s , absorbed , p ⟩ m (dirs c′) t
tells-turn {ν} {c = c} {s} {p} c′ b t m fit du = by b (closed c′) t refl refl refl du
  where
    k : Conf R
    k = ⟨ c , s , absorbed , p ⟩
    π = dirs c′

    deed : ∀ {x cl u} → b ≡ x → closed c′ ≡ cl → t ≡ u → ∀ h rs n → L.turned (L.push π) (sim k m h rs n) ≡ L.pushed (Lᴸ.next k) true (at-leaf {ν} c′ x (told u) cl p) (sim k m h rs n)
    deed refl refl refl h rs n = live-push {c = c} {s} {p} c′ b (told t) fit m h rs n

    word : ∀ {x cl u} → b ≡ x → closed c′ ≡ cl → t ≡ u → P.turned (P.push π) (pure (K m k)) ≡ P.pushed (Lᴸ.next k) true (W.deliver (T.at-leaf {ν} (ctx m c′) x u cl p)) (pure (K m k))
    word refl refl refl = pure-push {c = c} {s} {p} c′ b (told t) fit m

    place : ∀ x u → places [] (plug c′ (coldS {u = ν} x (told u))) ≡ before c′ ++ (π , _ , told u) ∷ after c′
    place x u = around c′ (coldS {u = ν} x (told u))

    from-here : everyK k ≡ before c′ ++ (π , _ , told t) ∷ after c′
    from-here = trans (cong (places []) (sym fit)) (place b t)

    by : ∀ x cl u → b ≡ x → closed c′ ≡ cl → t ≡ u → due u ≡ just _ → Tells k m π t
    by true  true  (ending e)               eb ec et _ = tells (subst (λ t → Next t _) (sym et) ended) (deed eb ec et) (word eb ec et) from-here (place false over)
    by true  false (ending e)               eb ec et _ = tells (subst (λ t → Next t _) (sym et) ended) (deed eb ec et) (word eb ec et) from-here (place false over)
    by false cl    (ending e)               eb ec et _ = tells (subst (λ t → Next t _) (sym et) ended) (deed eb ec et) (word eb ec et) from-here (place false over)
    by false cl    (play τ u i t′ fr)       eb ec et _ = tells (subst (λ t → Next t _) (sym et) shut)  (deed eb ec et) (word eb ec et) from-here (place false over)
    by true  true  (play τ u i t′ fr)       eb ec et _ = tells (subst (λ t → Next t _) (sym et) shut)  (deed eb ec et) (word eb ec et) from-here (place true over)
    by true  false (play τ u i t′ (emit a fr)) eb ec et _ = tells (subst (λ t → Next t _) (sym et) said)  (deed eb ec et) (word eb ec et) from-here (place true _)
    by true  false (play τ u i t′ (stall fr))  eb ec et _ = tells (subst (λ t → Next t _) (sym et) held)  (deed eb ec et) (word eb ec et) from-here (place true _)
    by true  false (play τ u i t′ (close fr))  eb ec et _ = tells (subst (λ t → Next t _) (sym et) moved) (deed eb ec et) (word eb ec et) from-here (place true _)
