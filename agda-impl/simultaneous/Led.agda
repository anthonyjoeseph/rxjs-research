{-# OPTIONS --safe --guardedness #-}

-- LED: past an instant, everything a reading shows comes at or after a
-- row of the same instant carrying what is wanted (`By`), a `begin` once
-- the reading is an elaborated program's.  What each operator does to a
-- led reading.
--
-- UNDER DOUBLE NEGATION, since a program with hot readings bound need not
-- decide which value a scan reads last before a position.  Closed, a
-- program's rows are listed, and the row is found (`simultaneous.LedTop`).
--
-- A JOINER'S LANE (`module Joined`) is led by its own rows, unless the
-- row shares its subscription's instant.  Then it is as led as what
-- subscribed it: its value, or, queued, the end of an earlier lane.  A
-- value's own leading row may be shown by another lane altogether, so it
-- is answered abstractly, by `Z`.
module simultaneous.Led where

open import Data.Bool using (Bool; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_]; concatMap)

import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; s≤s; z≤n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Data.Bool.Properties using (T-≡)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (FlatOp; mergeᶠ; switchᶠ; exhaustᶠ)
open import denotation.Position using (Pos; Path; Instant; instant; ix; last; sub; _⊕_)
open import denotation.Events using (<ᵖ-between; <ᵖ-part)
open import denotation.EmissionSet using (EmissionSet; Den; Ev; out; end; skip; pin; Few; Truncate; After; enter; hot; Proper; shown; ended; late;
  _≺_; _≼_; at-out; at-end; on-out; map-out; map-end; body; module Op; module Scan; module TakeWhile; module Connect; module Bounded; module Merge; module Joining)
open import denotation.Read using (Visible)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺→≼; ≼-refl; ≼-trans; ≼-split; ≼-or-≻; ≺-≼-≺; ≼-≺-≺; ≺-absurd; ≺-ext; entered-few)
open import denotation.Laws.Worlds using (InvD; InvAt; Ok; Lawful; world-after; full; ⊕-assoc; ⊕-identityʳ)
open import denotation.Laws.Worlds.Leaves using (of-reach; of-idx)
open import denotation.Laws.Fold using (fold)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.Rejoined using (lower)
open import denotation.Laws.Cut using (ix-asc)
open import simultaneous.Instants using (_≺ⁱ_; triⁱ; irrⁱ; transⁱ; ≺-instant; instant-≺)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.LaneView using (module View; lane-at; lane-sub; join-out; join-end; join-in; cutat-up)

-- A row at or before `y`, of its instant, carrying `W`.
By : ∀ {A : Set} → (A → Set) → EmissionSet A → Pos → Set
By {A} W t y = Σ Pos λ g → Σ A λ v → t g (out v) × W v × instant g ≡ instant y × g ≼ y

-- Past `ι`, everything shown is led.
LedAt : ∀ {A : Set} → (A → Set) → Instant → EmissionSet A → Set
LedAt W ι t = ∀ {y e} → t y e → Visible e → ι ≺ⁱ instant y → ¬ ¬ By W t y

------------------------------------------------------------------------
-- Order

-- A reading's rows come after its subscription.
past-sub : ∀ {A H p} {X : EmissionSet A} → InvAt H p X → ∀ {q e} → X q e → p ≺ q
past-sub I x = world-after (InvAt.world I x) (InvAt.real I x)

-- What comes after a position is no earlier than an instant it is not
-- earlier than.
not-early : ∀ {ι} p q → p ≼ q → ¬ instant p ≺ⁱ ι → ¬ instant q ≺ⁱ ι
not-early {ι} p q pq n lt with triⁱ ι (instant p)
... | inj₁ a           = pq (instant-≺ q p (transⁱ lt a))
... | inj₂ (inj₁ refl) = pq (instant-≺ q p lt)
... | inj₂ (inj₂ a)    = n a

-- What lies under an earlier row of a flat reading comes before a later
-- row, and before all under it.
under-≺ : ∀ {A} {X : EmissionSet A} → (∀ {y e l ys e′} → X y e → X (y ⊕ (l ∷ ys)) e′ → ⊥)
        → ∀ {g q e e′} zs → X g e → X q e′ → g ≺ q → (g ⊕ zs) ≺ q
under-≺ {X = X} fl {g} {q} {e} {e′} zs x x′ gq with ≼-or-≻ q (g ⊕ zs)
... | inj₂ lt = lt
... | inj₁ le with ≼-split {q} {g ⊕ zs} le
...   | inj₂ refl = ⊥-elim (lead zs refl)
  where
    lead : ∀ ws → q ≡ g ⊕ ws → ⊥
    lead []       eq = ≺-irrefl {g} (subst (g ≺_) (trans eq (⊕-identityʳ g)) gq)
    lead (l ∷ ws) eq = fl x (subst (λ z → X z e′) eq x′)
...   | inj₁ lt with <ᵖ-between g q zs (Equivalence.to T-≡ gq) (Equivalence.to T-≡ lt)
...     | [] , eq       = ⊥-elim (≺-irrefl {g} (subst (g ≺_) (trans eq (⊕-identityʳ g)) gq))
...     | (l ∷ ws) , eq = ⊥-elim (fl x (subst (λ z → X z e′) eq x′))

------------------------------------------------------------------------
-- Few rows before

vis-dep : ∀ {A} {y} {e : Ev A} → Visible e → ∀ {k e′} → denotation.EmissionSet.Dep {A} y e k e′
vis-dep {e = out _} _ = tt
vis-dep {e = end}   _ = tt

-- A row before one shown is reached with it.
raise : ∀ {A} {t : EmissionSet A} {y e} → Truncate t y e → Visible e → ∀ {g e′} → g ≼ y → t g e′ → Truncate t g e′
raise {y = y} (_ , ks , h) v {g} le x = x , ks , λ {k} r kl _ → h r (≺-≼-≺ {k} {g} {y} kl le) (vis-dep v)

raise-by : ∀ {A} {W : A → Set} {t : EmissionSet A} {y e} → Truncate t y e → Visible e → By W t y → By W (Truncate t) y
raise-by {t = t} x v (g , a , r , w , i , le) = g , a , raise {t = t} x v le r , w , i , le

few-of : ∀ {A} (d : Den A) p {q e} → enter d p q e → Visible e → Few (enter d p) q
few-of d p x v = entered-few d p (vis-dep v) x

------------------------------------------------------------------------
-- One input

map-led : ∀ {A B ι} {W : A → Set} {W′ : B → Set} (f : A → B) (d : Den A) p → (∀ {a} → W a → W′ (f a))
        → LedAt W ι (enter d p) → LedAt W′ ι (enter (Op.map f d) p)
map-led f d p w L (map-out x , r) v lt ¬b = L x tt lt λ (g , a , y , wa , i , le) → ¬b (g , f a , raise (map-out x , r) tt le (map-out y) , w wa , i , le)
map-led f d p w L (map-end x , r) v lt ¬b = L x tt lt λ (g , a , y , wa , i , le) → ¬b (g , f a , raise (map-end x , r) tt le (map-out y) , w wa , i , le)

module _ {A B : Set} {ι : Instant} {W : A → Set} {W′ : B → Set} (f : B → A → B) (z : B) (d : Den A) (p : Pos) where
  private module Sc = Scan f z (enter d p)

  acc-src : ∀ {q b} → Sc.Acc q b → Σ A λ a → enter d p q (out a)
  acc-src (Sc.acc₀ x _)    = _ , x
  acc-src (Sc.acc _ x _ _) = _ , x

  -- A scan's rows are its source's, and its fold there carries `W′`
  -- wherever the source's row past `ι` carries `W`.
  scan-led : (∀ {q a b} → enter d p q (out a) → W a → ι ≺ⁱ instant q → Sc.Acc q (f b a) → W′ (f b a))
           → LedAt W ι (enter d p) → LedAt W′ ι (enter (Op.scan f z d) p)
  scan-led w L {y} {e} r@(raw , _) v lt ¬b = src raw v λ x vx → L x vx lt λ (g , a , yg , wa , i , le) →
    fold f z (enter d p) (few-of d p yg tt) yg λ (b , ac) →
      ¬b (g , f b a , raise r v le (Sc.sval ac) , w yg wa (subst (ι ≺ⁱ_) (sym i) lt) ac , i , le)
    where
      src : ∀ {e} → Sc.ScanT y e → Visible e → (∀ {e′ : Ev A} → enter d p y e′ → Visible e′ → ⊥) → ⊥
      src (Sc.sval ac) _ k = k (proj₂ (acc-src ac)) tt
      src (Sc.send x)  _ k = k x tt

module _ {A : Set} {ι : Instant} {W : A → Set} (i : Bool) (keep : A → Bool) (d : Den A) (p : Pos) (w : ∀ {a} → W a → T (keep a)) where
  private module Tk = TakeWhile i keep (enter d p)

  -- A takeWhile's failing value is led as its row is.
  take-led : LedAt W ι (enter d p) → LedAt W ι (enter (Op.takeWhile i keep d) p)
  take-led L {y} {e} r@(raw , _) v lt ¬b = go raw v
    where
      from : ∀ {q e′} → enter d p q e′ → Visible e′ → ¬ Tk.Failed q → instant q ≡ instant y → q ≼ y → ⊥
      from {q} x vx nf iq qy = L x vx (subst (ι ≺ⁱ_) (sym iq) lt) λ (g , a , yg , wa , ig , le) →
        ¬b (g , a , raise r v (≼-trans {g} {q} {y} le qy)
              (Tk.pass yg (w wa) λ (k , b , xk , nk , kg) → nf (k , b , xk , nk , ≺-≼-≺ {k} {g} {q} kg le))
           , wa , trans ig iq , ≼-trans {g} {q} {y} le qy)

      go : ∀ {e} → Tk.TakeT y e → Visible e → ⊥
      go (Tk.pass x _ nf)           _ = from x tt nf refl (≼-refl {y})
      go (Tk.fail {q = q} x _ nf _) _ = from x tt nf (sym (inst-⊕ q [ ix 0 ])) (≺→≼ {q} {q ⊕ [ ix 0 ]} (≺-ext q []))
      go (Tk.stop {q = q} x _ nf)   _ = from x tt nf (sym (inst-⊕ q [ last ])) (≺→≼ {q} {q ⊕ [ last ]} (≺-ext q []))
      go (Tk.tend x nf)             _ = from x tt nf refl (≼-refl {y})

-- An `of`'s rows are its subscription's.
of-calm : ∀ {A} {W : A → Set} (xs : List A) p → LedAt W (instant p) (enter (Op.of xs) p)
of-calm xs p (x , _) _ lt with of-idx p 0 xs x
... | inj₁ (j , _ , refl) = ⊥-elim (irrⁱ (subst (instant p ≺ⁱ_) (inst-⊕ p [ ix j ]) lt))
... | inj₂ refl           = ⊥-elim (irrⁱ (subst (instant p ≺ⁱ_) (inst-⊕ p [ last ]) lt))

-- A defer's body is what it shows.
defer-led : ∀ {A} {W : A → Set} (d : Den A) p → LedAt W (instant (p ⊕ [ ix 1 ])) (enter d (p ⊕ [ ix 1 ])) → LedAt W (instant p) (enter (Op.defer d) p)
defer-led d p L r@(body x , _) v lt ¬b = L x v (subst (_≺ⁱ _) (sym (inst-⊕ p [ ix 1 ])) lt) λ (g , a , yg , wa , ig , le) →
  ¬b (g , a , raise r v le (body yg) , wa , ig , le)

------------------------------------------------------------------------
-- Connect, and its handle

module _ {A B : Set} (s : Den A) (F : Den A → Den B) (p : Pos) where
  private module Cn = Connect s F p

  -- A connect shows its body.
  connect-led : ∀ {W} → LedAt W (instant (p ⊕ [ ix 0 ])) Cn.β → LedAt W (instant p) (enter (Op.connect s F) p)
  connect-led L r@(Cn.body x , _) v lt ¬b = L x v (subst (_≺ⁱ _) (sym (inst-⊕ p [ ix 0 ])) lt) λ (g , a , yg , wa , ig , le) →
    ¬b (g , a , raise r v le (Cn.body yg) , wa , ig , le)

proper-led : ∀ {A ι} {W : A → Set} {t : EmissionSet A} → LedAt W ι t → LedAt W ι (Proper t)
proper-led L {y} (x , pr) v lt ¬b = L x v lt λ (g , a , yg , wa , ig , le) →
  ¬b (g , a , (yg , λ {c} e → ≼-trans {g} {y} {c} le (pr e)) , wa , ig , le)

-- A led hot is led wherever it is read.
hot-led : ∀ {A} {W : A → Set} {t : EmissionSet A} → Lawful t → ∀ {ι} → LedAt W ι t → ∀ p → ¬ instant p ≺ⁱ ι → LedAt W (instant p) (enter (hot t) p)
hot-led {A} {W} {t} Lw {ι} L p np {y} {e} r@(raw , _) v lt ¬b = go raw v
  where
    from : ∀ {q e′} → t q e′ → Visible e′ → y ≡ q ⊕ [ sub p ] → ⊥
    from {q} x vx refl = L x vx past λ (g , a , yg , wa , ig , le) →
      let pg = instant-≺ p g (subst (instant p ≺ⁱ_) (trans (inst-⊕ q [ sub p ]) (sym ig)) lt)
          le′ = λ lt′ → le (lower Lw yg x lt′) in
      ¬b (g ⊕ [ sub p ] , a , raise r v le′ (shown yg tt pg) , wa , trans (inst-⊕ g [ sub p ]) (trans ig (sym (inst-⊕ q [ sub p ]))) , le′)
      where
        pq : instant p ≺ⁱ instant q
        pq = subst (instant p ≺ⁱ_) (inst-⊕ q [ sub p ]) lt
        past : ι ≺ⁱ instant q
        past with triⁱ ι (instant p)
        ... | inj₁ a           = transⁱ a pq
        ... | inj₂ (inj₁ refl) = pq
        ... | inj₂ (inj₂ a)    = ⊥-elim (np a)

    go : ∀ {e} → denotation.EmissionSet.Rejoin p t y e → Visible e → ⊥
    go (shown x _ _) v = from x v refl
    go (ended x _)   v = from x tt refl
    go (late _ _)    _ = irrⁱ (subst (instant p ≺ⁱ_) (inst-⊕ p [ last ]) lt)

------------------------------------------------------------------------
-- A joiner

module Joined {A B : Set} {H : Pos → Set} (op : FlatOp) (d : Den A) (f : A → Den B) (Id : InvD H d) (If : ∀ a → InvD H (f a))
              (p : Pos) (ok : Ok H p) (W : B → Set) (ι : Instant) (np : ¬ instant p ≺ⁱ ι) (K : Pos → Set) where
  O : EmissionSet A
  O = enter d p

  open View f O using (Lane; Runs; CutAt; Join)

  -- Answered by one of the rows named.
  Z : Pos → Set
  Z y = Σ Pos λ g → K g × instant g ≡ instant y × g ≼ y

  Res : Pos → Set
  Res y = By W (Join op) y ⊎ Z y

  z-up : ∀ {k y} → instant k ≡ instant y → k ≼ y → Z k → Z y
  z-up {k} {y} i le (g , kg , ig , gk) = g , kg , trans ig i , ≼-trans {g} {k} {y} gk le

  res-up : ∀ {k y} → instant k ≡ instant y → k ≼ y → Res k → Res y
  res-up {k} {y} i le (inj₁ (g , v , x , w , ig , gk)) = inj₁ (g , v , x , w , trans ig i , ≼-trans {g} {k} {y} gk le)
  res-up {k} {y} i le (inj₂ z)                        = inj₂ (z-up {k} {y} i le z)

  module _ (outer : ∀ {q e} → O q e → Visible e → ι ≺ⁱ instant q → ¬ ¬ Z q)
           (lanes : ∀ a s → Ok H s → ¬ instant s ≺ⁱ ι → LedAt W (instant s) (enter (f a) s)) where

    -- A lane's row is led by its lane, or shares its subscription's instant.
    lane-led : ∀ {q a y e} (x : O q (out a)) → Runs op q → (l : Lane op q a y e) → ¬ CutAt op q y → Visible e
             → (instant (proj₁ (lane-at op d f Id If p ok x l)) ≡ instant y → ¬ ¬ Res y) → ¬ ¬ Res y
    lane-led {q} {a} {y} {e} x rn l nc v same ¬r = go (triⁱ (instant s) (instant y))
      where
        at = lane-at op d f Id If p ok x l
        s = proj₁ at
        oks = proj₁ (proj₂ at)
        r = proj₁ (proj₂ (proj₂ at))
        sy = proj₁ (proj₂ (proj₂ (proj₂ at)))
        mk : ∀ {c e′} → enter (f a) s c e′ → s ≺ c → Lane op q a c e′
        mk = proj₂ (proj₂ (proj₂ (proj₂ at)))
        qs = lane-sub op d f Id If p ok x l
        ns : ¬ instant s ≺ⁱ ι
        ns = not-early p s (≺→≼ {p} {s} (≺-trans {p} {q} {s} (past-sub (Id p ok) x) qs)) np
        nc′ : ∀ g → g ≼ y → ¬ CutAt op q g
        nc′ g le ct with ≼-split {g} {y} le
        ... | inj₁ gy   = nc (cutat-up op f O gy ct)
        ... | inj₂ refl = nc ct
        go : _ → ⊥
        go (inj₂ (inj₁ e)) = same e ¬r
        go (inj₂ (inj₂ g)) = ≺-absurd {s} {y} sy (instant-≺ y s g)
        go (inj₁ lt)       = lanes a s oks ns r v lt λ (g , b , rg , wb , ig , le) →
          ¬r (inj₁ (g , b , join-in op f O x rn (mk rg (instant-≺ s g (subst (instant s ≺ⁱ_) (sym ig) lt))) (nc′ g le) tt , wb , ig , le))

    -- Subscribed at its value's second child, a lane is as led as its value.
    at-value : ∀ {q a y} → O q (out a) → q ≺ y → ι ≺ⁱ instant y → instant (q ⊕ [ ix 1 ]) ≡ instant y → ¬ ¬ Res y
    at-value {q} {y = y} x qy lt e ¬r = outer x tt (subst (ι ≺ⁱ_) (sym iq) lt) λ z → ¬r (inj₂ (z-up {q} {y} iq (≺→≼ {q} {y} qy) z))
      where iq = trans (sym (inst-⊕ q [ ix 1 ])) e

    module Bnd (n : ℕ) (op≡ : op ≡ mergeᶠ (just n)) where
      open Bounded n f O using (Sub; Starts; room; freed; queued; Kth; Sched)
      open Nths O using (nth-val)

      mutual
        sub-led : ∀ i {q s a} → Sub i q s a → ∀ {k e} → After (f a) s k e → Visible e → ι ≺ⁱ instant k → ¬ ¬ Res k
        sub-led i {q} {s} {a} sb@(nt , st) {k} aft v lt = go op≡
          where
            go : op ≡ mergeᶠ (just n) → ¬ ¬ Res k
            go refl = lane-led (nth-val nt) (i , a , nt) (i , s , sb , aft) (λ ()) v λ e → start-led i nt st (proj₂ aft) lt e

        start-led : ∀ i {q a s} → denotation.EmissionSet.Values.Nth O i q a → Starts i q (Sched i) s → ∀ {k} → s ≺ k → ι ≺ⁱ instant k → instant s ≡ instant k → ¬ ¬ Res k
        start-led i {q} nt (room _)    {k} sk lt e = at-value (nth-val nt) (≺-trans {q} {q ⊕ [ ix 1 ]} {k} (≺-ext q []) sk) lt e
        start-led i {q} nt (freed _ _) {k} sk lt e = at-value (nth-val nt) (≺-trans {q} {q ⊕ [ ix 1 ]} {k} (≺-ext q []) sk) lt e
        start-led i nt (queued {c} _ _ kc _ _) {k} sk lt e ¬r =
          kth-led i kc (subst (ι ≺ⁱ_) (sym ic) lt) λ r → ¬r (res-up {c} {k} ic (≺→≼ {c} {k} (≺-trans {c} {c ⊕ [ ix 1 ]} {k} (≺-ext c []) sk)) r)
          where ic = trans (sym (inst-⊕ c [ ix 1 ])) e

        kth-led : ∀ i {c} → Kth (_≡ c) (Sched i) 0 → ι ≺ⁱ instant c → ¬ ¬ Res c
        kth-led (suc i) (inj₁ (_ , (_ , _ , _ , nt , st , aft) , refl)) lt = sub-led i (nt , st) aft tt lt
        kth-led (suc i) (inj₂ k)                                      lt = kth-led i k lt

    any-lane : ∀ op′ → op ≡ op′ → ∀ {q a y e} → O q (out a) → Runs op q → Lane op q a y e → ¬ CutAt op q y → Visible e → ι ≺ⁱ instant y → ¬ ¬ Res y
    any-lane (mergeᶠ nothing) refl {q} {y = y} x rn l@(_ , sy) nc v lt =
      lane-led x rn l nc v (at-value x (≺-trans {q} {q ⊕ [ ix 1 ]} {y} (≺-ext q []) sy) lt)
    any-lane switchᶠ refl {q} {y = y} x rn l@(_ , sy) nc v lt =
      lane-led x rn l nc v (at-value x (≺-trans {q} {q ⊕ [ ix 1 ]} {y} (≺-ext q []) sy) lt)
    any-lane exhaustᶠ refl {q} {y = y} x rn l@(_ , sy) nc v lt =
      lane-led x rn l nc v (at-value x (≺-trans {q} {q ⊕ [ ix 1 ]} {y} (≺-ext q []) sy) lt)
    any-lane (mergeᶠ (just n)) refl x rn (i , s , sb , aft) nc v lt = Bnd.sub-led n refl i sb aft v lt

    -- EVERYTHING A JOINER SHOWS is led by a lane, or answered.
    joined : ∀ {y e} → Join op y e → Visible e → ι ≺ⁱ instant y → ¬ ¬ Res y
    joined {e = out _} x v lt with join-out op f O x
    ... | q , a , xq , rn , l , nc = any-lane op refl xq rn l nc tt lt
    joined {e = end} x v lt with join-end op f O x
    ... | inj₁ xq                           = λ ¬r → outer xq tt lt λ z → ¬r (inj₂ z)
    ... | inj₂ (q , a , xq , rn , l , nc) = any-lane op refl xq rn l nc tt lt

-- A joiner's reading is its policy's joiner's.
flat-to : ∀ {A B} op (f : A → Den B) (d : Den A) p {k e} → enter (Op.flatMap op f d) p k e → Truncate (View.Join f (enter d p) op) k e
flat-to (mergeᶠ nothing)  f d p x = x
flat-to (mergeᶠ (just _)) f d p x = x
flat-to switchᶠ           f d p x = x
flat-to exhaustᶠ          f d p x = x

flat-from : ∀ {A B} op (f : A → Den B) (d : Den A) p {k e} → Truncate (View.Join f (enter d p) op) k e → enter (Op.flatMap op f d) p k e
flat-from (mergeᶠ nothing)  f d p x = x
flat-from (mergeᶠ (just _)) f d p x = x
flat-from switchᶠ           f d p x = x
flat-from exhaustᶠ          f d p x = x

-- A joiner whose outer shows nothing past `ι` is led where its lanes are.
flat-led : ∀ {A B H} op (d : Den A) (f : A → Den B) → InvD H d → (∀ a → InvD H (f a)) → ∀ p → Ok H p → ∀ {ι} → ¬ instant p ≺ⁱ ι → ∀ {W}
         → (∀ {q e} → enter d p q e → Visible e → ι ≺ⁱ instant q → ⊥) → (∀ a s → Ok H s → ¬ instant s ≺ⁱ ι → LedAt W (instant s) (enter (f a) s))
         → LedAt W ι (enter (Op.flatMap op f d) p)
flat-led op d f Id If p ok {ι} np {W} calm lanes r v lt ¬b =
  J.joined (λ x v′ l → ⊥-elim (calm x v′ l)) lanes (proj₁ r′) v lt λ
    { (inj₁ (g , a , x , w , i , le)) → ¬b (g , a , flat-from op f d p (raise r′ v le x) , w , i , le)
    ; (inj₂ (_ , () , _)) }
  where
    module J = Joined op d f Id If p ok W ι np (λ _ → ⊥)
    r′ = flat-to op f d p r

-- A MERGE HAS FEW ROWS WHERE ITS OUTER HAS, its lanes' rows lying at the
-- same finitely many places whatever their value.
merge-few : ∀ {A B} (f : A → Den B) (o : EmissionSet A) (shape : List Path) → (∀ a s {k e} → enter (f a) s k e → k ∈ L.map (s ⊕_) shape)
          → ∀ {w} → Few o w → Few (Merge.JoinT f o) w
merge-few f o shape in-shape {w} (ks , h) = concatMap at ks , pick
  where
    at : Pos → List Pos
    at q = q ∷ (q ⊕ [ ix 0 ]) ∷ L.map ((q ⊕ [ ix 1 ]) ⊕_) shape

    found : ∀ {k q ks′} → q ∈ ks′ → k ∈ at q → k ∈ concatMap at ks′
    found (here refl) i          = ∈-++⁺ˡ i
    found {ks′ = z ∷ _} (there m) i = ∈-++⁺ʳ (at z) (found m i)

    lane-in : ∀ {q a k e} → o q (out a) → After (f a) (q ⊕ [ ix 1 ]) k e → k ≺ w → k ∈ concatMap at ks
    lane-in {q} {a} {k} x (r , lt) kw = found (h x (≺-trans {q} {k} {w} (≺-trans {q} {q ⊕ [ ix 1 ]} {k} (≺-ext q []) lt) kw)) (there (there (in-shape a (q ⊕ [ ix 1 ]) r)))

    pick : ∀ {k e} → Merge.JoinT f o k e → k ≺ w → k ∈ concatMap at ks
    pick (Joining.val {q = q} x) lt     = found (h x (≺-trans {q} {q ⊕ [ ix 0 ]} {w} (≺-ext q []) lt)) (there (here refl))
    pick (Joining.step x) lt            = found (h x lt) (here refl)
    pick (Joining.opin x) lt            = found (h x lt) (here refl)
    pick (Joining.oend x _) lt          = found (h x lt) (here refl)
    pick (Joining.opass x _) lt         = found (h x lt) (here refl)
    pick (Joining.lane x _ l _ _) lt    = lane-in x l lt
    pick (Joining.lend x _ l _ _ _) lt  = lane-in x l lt
    pick (Joining.lpass x _ l _ _ _) lt = lane-in x l lt
    pick (Joining.hand _ _ _ _ ()) _
    pick (Joining.left x _ l _ _) lt    = lane-in x l lt
    pick (Joining.run () _) _
    pick (Joining.rend () _ _) _
    pick (Joining.rpass () _ _) _
    pick (Joining.rhand () _) _

------------------------------------------------------------------------
-- An `each`

module Each {A B : Set} (f : A → List B) (d : Den A) (p : Pos) where
  F : A → Den B
  F a = Op.of (f a)

  E : Den B
  E = Op.flatMap (mergeᶠ nothing) F d

  private module M = Merge F (enter d p)

  -- Where a value's first emit is shown.
  hd : Pos → Pos
  hd g = (g ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

  hd-at : ∀ g → hd g ≡ g ⊕ (ix 1 ∷ ix 0 ∷ [])
  hd-at g = ⊕-assoc g [ ix 1 ] [ ix 0 ]

  hd-inst : ∀ g → instant (hd g) ≡ instant g
  hd-inst g = trans (inst-⊕ (g ⊕ [ ix 1 ]) [ ix 0 ]) (inst-⊕ g [ ix 1 ])

  hd-row : ∀ {g a b bs} → enter d p g (out a) → f a ≡ b ∷ bs → M.JoinT (hd g) (out b)
  hd-row {g} {a} {b} {bs} x eq = Joining.lane x tt (subst (λ l → enter (Op.of l) (g ⊕ [ ix 1 ]) (hd g) (out b)) (sym eq)
    (at-out , of-reach (g ⊕ [ ix 1 ]) 0 (b ∷ bs) {hd g} {out b}) , ≺-ext (g ⊕ [ ix 1 ]) []) (λ ()) tt

  -- What an `each` shows, some row of its source at or before it shows
  -- in the same instant.
  origin : ∀ {y e} → M.JoinT y e → Visible e → enter d p y end ⊎ Σ Pos λ q → Σ A λ a → enter d p q (out a) × Σ (Ev B) λ e′ → enter (F a) (q ⊕ [ ix 1 ]) y e′
  origin {e = out _} x _ with join-out (mergeᶠ nothing) F (enter d p) x
  ... | q , a , xq , _ , l , _ = inj₂ (q , a , xq , _ , proj₁ l)
  origin {e = end} x _ with join-end (mergeᶠ nothing) F (enter d p) x
  ... | inj₁ xe = inj₁ xe
  ... | inj₂ (q , a , xq , _ , l , _) = inj₂ (q , a , xq , _ , proj₁ l)

  lane-place : ∀ s {a y e} → enter (F a) s y e → instant y ≡ instant s × (s ⊕ [ ix 0 ]) ≼ y
  lane-place s {a} l with of-idx s 0 (f a) (proj₁ l)
  ... | inj₁ (zero , _ , refl)  = inst-⊕ s [ ix 0 ] , ≼-refl {s ⊕ [ ix 0 ]}
  ... | inj₁ (suc j , _ , refl) = inst-⊕ s [ ix (suc j) ] , ≺→≼ {s ⊕ [ ix 0 ]} {s ⊕ [ ix (suc j) ]} (ix-asc s (s≤s z≤n))
  ... | inj₂ refl               = inst-⊕ s [ last ] , ≺→≼ {s ⊕ [ ix 0 ]} {s ⊕ [ last ]} (Equivalence.from T-≡ (<ᵖ-part s [] [] refl))

  from-src : ∀ {y e} → enter E p y e → Visible e → Σ Pos λ q → Σ (Ev A) λ e′ → enter d p q e′ × Visible e′ × instant q ≡ instant y × q ≼ y
  from-src {y} r v with origin (proj₁ r) v
  ... | inj₁ x                    = y , end , x , tt , refl , ≼-refl {y}
  ... | inj₂ (q , a , x , _ , l) with lane-place (q ⊕ [ ix 1 ]) {a} l
  ...   | i , le = q , out a , x , tt , trans (sym (inst-⊕ q [ ix 1 ])) (sym i)
                 , ≺→≼ {q} {y} (≺-≼-≺ {q} {hd q} {y} (subst (q ≺_) (sym (hd-at q)) (≺-ext q (ix 0 ∷ []))) le)

  -- An `each` emitting at most one apiece shows a value's emit where it
  -- shows the value.
  hd-in : ∀ {H} → InvAt H p (enter d p) → (∀ a → f a ≡ [] ⊎ Σ B λ b → f a ≡ b ∷ []) → ∀ {g a b bs} → enter d p g (out a) → f a ≡ b ∷ bs → enter E p (hd g) (out b)
  hd-in I one {g} {a} {b} {bs} x eq = hd-row x eq , proj₁ few , λ r lt _ → proj₂ few r lt
    where
      shape : List Path
      shape = [ ix 0 ] ∷ [ last ] ∷ []

      in-shape : ∀ a s {k e} → enter (F a) s k e → k ∈ L.map (s ⊕_) shape
      in-shape a s (r , _) with f a | one a
      in-shape a s (at-end , _)          | _ | inj₁ refl       = there (here refl)
      in-shape a s (at-out , _)          | _ | inj₂ (_ , refl) = here refl
      in-shape a s (on-out at-end , _)   | _ | inj₂ (_ , refl) = there (here refl)

      before : Few (enter d p) (hd g)
      before = let (ks , h) = few-of d p x tt in g ∷ ks , λ {k} r lt → case (≼-or-≻ g k) r lt h
        where
          case : ∀ {k e ks} → g ≼ k ⊎ k ≺ g → enter d p k e → k ≺ hd g → (∀ {k e} → enter d p k e → k ≺ g → k ∈ ks) → k ∈ g ∷ ks
          case (inj₂ kg) r lt h = there (h r kg)
          case {k} (inj₁ gk) r lt h with ≼-split {g} {k} gk
          ... | inj₂ refl = here refl
          ... | inj₁ gk′  = ⊥-elim (≺-absurd {hd g} {k} (subst (_≺ k) (sym (hd-at g)) (under-≺ {X = enter d p} (InvAt.flat I) (ix 1 ∷ ix 0 ∷ []) x r gk′)) lt)

      few : Few M.JoinT (hd g)
      few = merge-few F (enter d p) shape in-shape before

  -- Led by a value whose emits lead.
  each-led : ∀ {H ι W} {W′ : B → Set} → InvAt H p (enter d p) → (∀ {a} → W a → Σ B λ b → Σ (List B) λ bs → f a ≡ b ∷ bs × W′ b)
           → LedAt W ι (enter d p) → LedAt W′ ι (enter E p)
  each-led {ι = ι} {W} {W′} I w L {y} {e} r v lt ¬b = go (origin (proj₁ r) v)
    where
      give : ∀ g {a} → enter d p g (out a) → W a → instant g ≡ instant y → hd g ≼ y → ⊥
      give g x wa ig le with w wa
      ... | b , bs , eq , wb = ¬b (hd g , b , raise {t = M.JoinT} r v le (hd-row x eq) , wb , trans (hd-inst g) ig , le)

      before : ∀ {g a q e′} → enter d p g (out a) → enter d p q e′ → g ≺ q → q ≼ y → hd g ≼ y
      before {g} {q = q} x xq gq qy = ≺→≼ {hd g} {y} (≺-≼-≺ {hd g} {q} {y} (subst (_≺ q) (sym (hd-at g)) (under-≺ {X = enter d p} (InvAt.flat I) (ix 1 ∷ ix 0 ∷ []) x xq gq)) qy)

      go : (enter d p y end ⊎ Σ Pos λ q → Σ A λ a → enter d p q (out a) × Σ (Ev B) λ e′ → enter (F a) (q ⊕ [ ix 1 ]) y e′) → ⊥
      go (inj₁ xe) = L xe tt lt λ (g , a , yg , wa , ig , le) → strict yg wa ig (≼-split {g} {y} le)
        where
          strict : ∀ {g a} → enter d p g (out a) → W a → instant g ≡ instant y → g ≺ y ⊎ g ≡ y → ⊥
          strict {g} yg wa ig (inj₁ gy) = give g yg wa ig (before yg xe gy (≼-refl {y}))
          strict yg wa ig (inj₂ refl) with InvAt.func I yg xe
          ... | ()
      go (inj₂ (q , a , xq , e′ , l)) = L xq tt (subst (ι ≺ⁱ_) (sym iq) lt) λ (g , a , yg , wa , ig , le) → at yg wa ig (≼-split {g} {q} le)
        where
          s = q ⊕ [ ix 1 ]
          place = lane-place s {a} l
          iq : instant q ≡ instant y
          iq = trans (sym (inst-⊕ q [ ix 1 ])) (sym (proj₁ place))
          at : ∀ {g a} → enter d p g (out a) → W a → instant g ≡ instant q → g ≺ q ⊎ g ≡ q → ⊥
          at {g} yg wa ig (inj₂ refl) = give g yg wa (trans ig iq) (proj₂ place)
          at {g} yg wa ig (inj₁ gq)   = give g yg wa (trans ig iq) (before yg xq gq
            (≺→≼ {q} {y} (≺-≼-≺ {q} {s ⊕ [ ix 0 ]} {y} (≺-trans {q} {s} {s ⊕ [ ix 0 ]} (≺-ext q []) (≺-ext s [])) (proj₂ place))))
