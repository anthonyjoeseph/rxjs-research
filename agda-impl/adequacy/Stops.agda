{-# OPTIONS --safe --guardedness #-}

-- EVERY TEARDOWN IS IN ORDER: whatever inputs a step of the engine stops,
-- it stops in an order the program allows (`denotation.Stops`).
--
-- The engine's tree keeps the shape of the program it runs: every input in
-- it is one of the program's, subscribed where the program subscribes it,
-- and a flatMap's lanes stand oldest first (`Fits`).  A lane begun is the
-- newest because the run's clock never runs back: every lane standing was
-- begun no later than the clock.  Unsubscribing walks the tree, so it
-- meets the inputs in the program's order.
module adequacy.Stops where

open import Data.Bool using (true; false; not; if_then_else_; _∨_)
open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_]; _++_; _ʳ++_; reverse) renaming (map to mapᴸ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (++-identityʳ; map-++; ʳ++-defn; reverse-involutive)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (pred; _<ᵇ_; _≡ᵇ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst; cong)

open import Tree using (LaterOf; mergeᶠ; switchᶠ; exhaustᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect;
  connected; defer)
open import denotation.EmissionSet using (_≺_)
open import denotation.Events using (emit; stall; close)
open import denotation.Position using (Pos; ix; root; _⊕_)
open import denotation.Stops using (StopOrder; Lanes; none; lane; cold; map; scan; takeWhile; flatMap; connect; defer)
open import operation.Key using (Key; at; after; never; _<ᴷ_; at-<ᴷ; at-after₀)
open import operation.driver.Pure using (PureObs; module Machine; play; ending; rest; opening) renaming (over to overT)
open import adequacy.KeyOrder using (module Driver)
open Machine using (Ctx; top; inMap; inScan; inCut; inLn; inTake; inOuter; inLanes; inSrc; inBody; St; pend; coldS; ofS; doneS; mapS; scanS; cutS; lnS; takeS; flatS; connS; joinS;
                    CS; cs; Conf; ⟨_,_,_,_⟩; plug; load; subscribing; absorbed; rising; nx; cp; Ev; closed; closedUp; alive; ended; same?;
                    attAt; attached; free; cpAt; cutAt; overAt; unsub; cut; torn; killAll; unsubIf; off; offL; offIf; feed; feedL;
                    Torn; Shown; Stepped; moved; starting; turn; quiet; gone; leaf; rise; run; begin; start; dequeue; admit; search; found)
open import adequacy.Floor using (clock-abs; clock-mono)
open import adequacy.Floor.Keys using (lo-weaken; ⊑-refl; below)
open import adequacy.Apart.Floor using (floor)
open import adequacy.Found using (Marked; ofK; attK; conK; joinK; leafK; stopK; cutK; found-mark; found-plug)
open import adequacy.Stamped using (played-val)
open import adequacy.Path using (_⊑_; ⊑i; ⊑-trans; Path; []; tau; val; fin) renaming (_▹_ to _then_)
open import adequacy.Weight using (Clock)

------------------------------------------------------------------------
-- A tree of the program's shape

-- `s` is a state of `o` subscribed at `p`, every lane in it begun by `κ`.
-- A switch and a lane's wrapper are the engine's own, so they fit whatever
-- is in them does; a state with no input left in it fits any program.
data Fits (κ : Key) : ∀ {Γ A} → PureObs Γ A → Pos → St Γ A → Set₁
data LnsFit (κ : Key) {Γ A B} (f : A → PureObs Γ B) : Pos → List (St Γ B) → Set₁

data Fits κ where
  pend  : ∀ {Γ A p} {o : PureObs Γ A} → Fits κ o p (pend o p)
  cold  : ∀ {Γ A p b l x} → Fits κ {Γ} {A} (cold x) p (coldS {u = p} b l)
  of    : ∀ {Γ A p i r xs} {o : PureObs Γ A} → Fits κ o p (ofS i r xs)
  done  : ∀ {Γ A p} {o : PureObs Γ A} → Fits κ o p doneS
  join  : ∀ {Γ A p j g x ib} {o : PureObs Γ A} → Fits κ o p (joinS j g x ib)
  map   : ∀ {Γ A B p s t} {f g : A → B} → Fits κ {Γ} s p t → Fits κ (map f s) p (mapS g t)
  scan  : ∀ {Γ A B p s t} {f g : B → A → B} {z z′} → Fits κ {Γ} s p t → Fits κ (scan f z s) p (scanS g z′ t)
  take  : ∀ {Γ A p s t i i′ q w} {q′ : A → _} → Fits κ {Γ} s p t → Fits κ (takeWhile i q s) p (takeS i′ q′ w t)
  flat  : ∀ {Γ A B p s t op op′ ω d n q ls} {f : A → PureObs Γ B}
        → at p ⊑ κ → Fits κ s p t → LnsFit κ f p ls → Fits κ (flatMap op f s) p (flatS op′ f ω d n q t ls)
  conn  : ∀ {Γ A B p s k o t} {b : PureObs (A ∷ Γ) B}
        → Fits κ {Γ} s (p ⊕ [ ix 1 ]) o → Fits κ b (p ⊕ [ ix 0 ]) t → Fits κ (connect s b) p (connS k o t)
  defer : ∀ {Γ A p t} {l : LaterOf _ _ Γ A} → Fits κ (LaterOf.force l) (p ⊕ [ ix 1 ]) t → Fits κ (defer l) p t
  cutF  : ∀ {Γ A p l a t} {o : PureObs Γ A} → Fits κ o p t → Fits κ o p (cutS l a t)
  lnF   : ∀ {Γ A p b t} {o : PureObs Γ A} → Fits κ o p t → Fits κ o p (lnS b t)

data LnsFit κ f where
  []   : ∀ {q} → LnsFit κ f q []
  next : ∀ {q r a t ls} → q ≺ r → at r ⊑ κ → Fits κ (f a) r t → LnsFit κ f r ls → LnsFit κ f q (t ∷ ls)

------------------------------------------------------------------------
-- A change of state, fitting whatever the old one did

Goes : ∀ {Γ A} → Key → Key → St Γ A → St Γ A → Set₁
Goes κ κ′ s s′ = ∀ {o p} → Fits κ o p s → Fits κ′ o p s′

LnsGo : ∀ {Γ B} → Key → Key → List (St Γ B) → List (St Γ B) → Set₁
LnsGo {Γ} {B} κ κ′ ls ls′ = ∀ {A} {f : A → PureObs Γ B} {q} → LnsFit κ f q ls → LnsFit κ′ f q ls′

module Moves {κ κ′ : Key} (le : κ ⊑ κ′) where
  infix 4 _⇒_ _⇒ᴸ_

  _⇒_ : ∀ {Γ A} → St Γ A → St Γ A → Set₁
  _⇒_ = Goes κ κ′

  _⇒ᴸ_ : ∀ {Γ B} → List (St Γ B) → List (St Γ B) → Set₁
  _⇒ᴸ_ = LnsGo κ κ′

  -- Each node, its children changed and what it keeps of its own anything.
  cold⇒ : ∀ {Γ A u b b′ l l′} → coldS {Γ} {A = A} {u} b l ⇒ coldS {u = u} b′ l′
  cold⇒ cold      = cold
  cold⇒ (defer x) = defer (cold⇒ x)

  map⇒ : ∀ {Γ A B} {f g : A → B} {s s′ : St Γ A} → s ⇒ s′ → mapS f s ⇒ mapS g s′
  map⇒ h (map x)   = map (h x)
  map⇒ h (defer x) = defer (map⇒ h x)

  scan⇒ : ∀ {Γ A B} {f g : B → A → B} {z z′} {s s′ : St Γ A} → s ⇒ s′ → scanS f z s ⇒ scanS g z′ s′
  scan⇒ h (scan x)  = scan (h x)
  scan⇒ h (defer x) = defer (scan⇒ h x)

  take⇒ : ∀ {Γ A i i′ w w′} {q q′ : A → _} {s s′ : St Γ A} → s ⇒ s′ → takeS i q w s ⇒ takeS i′ q′ w′ s′
  take⇒ h (take x)  = take (h x)
  take⇒ h (defer x) = defer (take⇒ h x)

  cut⇒ : ∀ {Γ A l l′ a a′} {s s′ : St Γ A} → s ⇒ s′ → cutS l a s ⇒ cutS l′ a′ s′
  cut⇒ h (cutF x)  = cutF (h x)
  cut⇒ h (defer x) = defer (cut⇒ h x)

  ln⇒ : ∀ {Γ A b b′} {s s′ : St Γ A} → s ⇒ s′ → lnS b s ⇒ lnS b′ s′
  ln⇒ h (lnF x)   = lnF (h x)
  ln⇒ h (defer x) = defer (ln⇒ h x)

  flat⇒ : ∀ {Γ A B op op′ ω ω′ d d′ n n′ q q′} {f : A → PureObs Γ B} {o o′ ls ls′}
        → o ⇒ o′ → ls ⇒ᴸ ls′ → flatS op f ω d n q o ls ⇒ flatS op′ f ω′ d′ n′ q′ o′ ls′
  flat⇒ h hs (flat w x xs) = flat (⊑-trans w le) (h x) (hs xs)
  flat⇒ h hs (defer x)     = defer (flat⇒ h hs x)

  conn⇒ : ∀ {Γ X B k k′} {o o′ : St Γ X} {b b′ : St (X ∷ Γ) B} → o ⇒ o′ → b ⇒ b′ → connS k o b ⇒ connS k′ o′ b′
  conn⇒ h h′ (conn x y) = conn (h x) (h′ y)
  conn⇒ h h′ (defer x)  = defer (conn⇒ h h′ x)

  next⇒ : ∀ {Γ A} {s s′ : St Γ A} {ls ls′} → s ⇒ s′ → ls ⇒ᴸ ls′ → s ∷ ls ⇒ᴸ s′ ∷ ls′
  next⇒ h hs (next lt w x xs) = next lt (⊑-trans w le) (h x) (hs xs)

  -- A pending subscription, whatever it became.
  pend⇒ : ∀ {Γ A} {o : PureObs Γ A} {q s′} → Fits κ′ o q s′ → pend o q ⇒ s′
  pend⇒ h pend      = h
  pend⇒ h (defer x) = defer (pend⇒ h x)

  mutual
    same : ∀ {Γ A} (s : St Γ A) → s ⇒ s
    same (pend o q)                x = pend⇒ pend x
    same (coldS b l)               x = cold⇒ x
    same (ofS i p xs)              _ = of
    same doneS                     _ = done
    same (mapS f s)                x = map⇒ (same s) x
    same (scanS f z s)             x = scan⇒ (same s) x
    same (cutS l a s)              x = cut⇒ (same s) x
    same (lnS b s)                 x = ln⇒ (same s) x
    same (takeS i q w s)           x = take⇒ (same s) x
    same (flatS op f ω d n q o ls) x = flat⇒ (same o) (sameL ls) x
    same (connS k o b)             x = conn⇒ (same o) (same b) x
    same (joinS j g x ib)          _ = join

    sameL : ∀ {Γ A} (ls : List (St Γ A)) → ls ⇒ᴸ ls
    sameL []       []  = []
    sameL (s ∷ ls) xs = next⇒ (same s) (sameL ls) xs

  rev⇒ : ∀ {Γ A} (pre : List (St Γ A)) {ls ls′} → ls ⇒ᴸ ls′ → pre ʳ++ ls ⇒ᴸ pre ʳ++ ls′
  rev⇒ []        h = h
  rev⇒ (s ∷ pre) h = rev⇒ pre (next⇒ (same s) h)

  -- The hole's state changed, the whole changed with it.
  swap : ∀ {R Γ A} (c : Ctx R Γ A) {s s′} → s ⇒ s′ → plug c s ⇒ plug c s′
  swap top                                h = h
  swap (inMap f c)                        h = swap c (map⇒ h)
  swap (inScan f z c)                     h = swap c (scan⇒ h)
  swap (inCut l a c)                      h = swap c (cut⇒ h)
  swap (inLn b c)                         h = swap c (ln⇒ h)
  swap (inTake i q w c)                   h = swap c (take⇒ h)
  swap (inOuter op f ω d n q ls c)        h = swap c (flat⇒ h (sameL ls))
  swap (inLanes op f ω d n q o pre post c) h = swap c (flat⇒ (same o) (rev⇒ pre (next⇒ h (sameL post))))
  swap (inSrc k b c)                      h = swap c (conn⇒ h (same b))
  swap (inBody k o c)                     h = swap c (conn⇒ (same o) h)

  ----------------------------------------------------------------------
  -- Teardown and feed keep the shape

  mutual
    off⇒ : ∀ {Γ A} (s : St Γ A) → s ⇒ off s
    off⇒ (pend o q)                x = same (pend o q) x
    off⇒ (coldS b l)               x = cold⇒ x
    off⇒ (ofS i p xs)              _ = of
    off⇒ doneS                     _ = done
    off⇒ (mapS f s)                x = map⇒ (off⇒ s) x
    off⇒ (scanS f z s)             x = scan⇒ (off⇒ s) x
    off⇒ (cutS l a s)              x = cut⇒ (off⇒ s) x
    off⇒ (lnS b s)                 x = ln⇒ (off⇒ s) x
    off⇒ (takeS i q w s)           x = take⇒ (off⇒ s) x
    off⇒ (flatS op f ω d n q o ls) x = flat⇒ (off⇒ o) (offL⇒ ls) x
    off⇒ (connS k o b)             x = conn⇒ (offIf⇒ (CS.srcAtt k) o) (off⇒ b) x
    off⇒ (joinS j g x ib)          _ = join

    offL⇒ : ∀ {Γ A} (ls : List (St Γ A)) → ls ⇒ᴸ offL ls
    offL⇒ []       []  = []
    offL⇒ (s ∷ ls) xs = next⇒ (off⇒ s) (offL⇒ ls) xs

    offIf⇒ : ∀ {Γ A} b (s : St Γ A) → s ⇒ offIf b s
    offIf⇒ true  s x = off⇒ s x
    offIf⇒ false s x = same s x

  mutual
    unsub⇒ : ∀ {Γ A} (s : St Γ A) → s ⇒ proj₁ (unsub s)
    unsub⇒ (coldS b l)               x = cold⇒ x
    unsub⇒ (mapS f s)                x = map⇒ (unsub⇒ s) x
    unsub⇒ (scanS f z s)             x = scan⇒ (unsub⇒ s) x
    unsub⇒ (takeS i q w s)           x = take⇒ (shut⇒ s) x
    unsub⇒ (flatS op f ω d n q o ls) x = flat⇒ (shut⇒ o) (killAll⇒ ls) x
    unsub⇒ (connS k o b)             x = conn⇒ (unsubIf⇒ (CS.srcAtt k) o) (unsub⇒ b) x
    unsub⇒ (joinS j g x ib)          _ = join
    unsub⇒ s@(pend o q)              x = same s x
    unsub⇒ s@(ofS i p xs)            x = same s x
    unsub⇒ doneS                     x = same doneS x
    unsub⇒ s@(cutS l a t)            x = same s x
    unsub⇒ s@(lnS b t)               x = same s x

    shut⇒ : ∀ {Γ A} (s : St Γ A) → s ⇒ proj₁ (cut s)
    shut⇒ (cutS l attached s)           x = cut⇒ (unsub⇒ s) x
    shut⇒ (cutS l (attAt p) s)          x = cut⇒ (off⇒ s) x
    shut⇒ s@(pend o q)                  x = same s x
    shut⇒ s@(coldS b l)                 x = same s x
    shut⇒ s@(ofS i p xs)                x = same s x
    shut⇒ doneS                         x = same doneS x
    shut⇒ s@(mapS f t)                  x = same s x
    shut⇒ s@(scanS f z t)               x = same s x
    shut⇒ s@(lnS b t)                   x = same s x
    shut⇒ s@(takeS i q w t)             x = same s x
    shut⇒ s@(flatS op f ω d n q o ls)   x = same s x
    shut⇒ s@(connS k o b)               x = same s x
    shut⇒ s@(joinS j g y ib)            x = same s x

    killAll⇒ : ∀ {Γ A} (ls : List (St Γ A)) → ls ⇒ᴸ proj₁ (killAll ls)
    killAll⇒ []                 []  = []
    killAll⇒ (lnS true s ∷ ls)  xs = next⇒ (ln⇒ (shut⇒ s)) (killAll⇒ ls) xs
    killAll⇒ (s@(lnS false t) ∷ ls)                xs = next⇒ (same s) (killAll⇒ ls) xs
    killAll⇒ (s@(pend o q) ∷ ls)                   xs = next⇒ (same s) (killAll⇒ ls) xs
    killAll⇒ (s@(coldS b l) ∷ ls)                  xs = next⇒ (same s) (killAll⇒ ls) xs
    killAll⇒ (s@(ofS i p vs) ∷ ls)                 xs = next⇒ (same s) (killAll⇒ ls) xs
    killAll⇒ (doneS ∷ ls)                          xs = next⇒ (same doneS) (killAll⇒ ls) xs
    killAll⇒ (s@(mapS f t) ∷ ls)                   xs = next⇒ (same s) (killAll⇒ ls) xs
    killAll⇒ (s@(scanS f z t) ∷ ls)                xs = next⇒ (same s) (killAll⇒ ls) xs
    killAll⇒ (s@(cutS l a t) ∷ ls)                 xs = next⇒ (same s) (killAll⇒ ls) xs
    killAll⇒ (s@(takeS i q w t) ∷ ls)              xs = next⇒ (same s) (killAll⇒ ls) xs
    killAll⇒ (s@(flatS op f ω d n q o l) ∷ ls)     xs = next⇒ (same s) (killAll⇒ ls) xs
    killAll⇒ (s@(connS k o b) ∷ ls)                xs = next⇒ (same s) (killAll⇒ ls) xs
    killAll⇒ (s@(joinS j g x ib) ∷ ls)             xs = next⇒ (same s) (killAll⇒ ls) xs

    unsubIf⇒ : ∀ {Γ A} b (s : St Γ A) → s ⇒ proj₁ (unsubIf b s)
    unsubIf⇒ true  s x = unsub⇒ s x
    unsubIf⇒ false s x = same s x

  mutual
    feed⇒ : ∀ {Γ X A} (i : X ∈ Γ) p (e : Ev X) (s : St Γ A) → s ⇒ feed i p e s
    feed⇒ i p e (joinS j true y ib) x with same? i y
    ... | just refl = join
    ... | nothing   = join
    feed⇒ i p e (joinS j false y ib)        _ = join
    feed⇒ i p e (mapS f s)                  x = map⇒ (feed⇒ i p e s) x
    feed⇒ i p e (scanS f z s)               x = scan⇒ (feed⇒ i p e s) x
    feed⇒ i p e (cutS l a s)                x = cut⇒ (feed⇒ i p e s) x
    feed⇒ i p e (lnS b s)                   x = ln⇒ (feed⇒ i p e s) x
    feed⇒ i p e (takeS v q w s)             x = take⇒ (feed⇒ i p e s) x
    feed⇒ i p e (flatS op f ω d n q o ls)   x = flat⇒ (feed⇒ i p e o) (feedL⇒ i p e ls) x
    feed⇒ i p e (connS k o b)               x = conn⇒ (feed⇒ i p e o) (feed⇒ (there i) p e b) x
    feed⇒ i p e s@(pend o q)                x = same s x
    feed⇒ i p e (coldS b l)                 x = cold⇒ x
    feed⇒ i p e (ofS j q xs)                _ = of
    feed⇒ i p e doneS                       _ = done

    feedL⇒ : ∀ {Γ X A} (i : X ∈ Γ) p (e : Ev X) (ls : List (St Γ A)) → ls ⇒ᴸ feedL i p e ls
    feedL⇒ i p e []       []  = []
    feedL⇒ i p e (s ∷ ls) xs = next⇒ (feed⇒ i p e s) (feedL⇒ i p e ls) xs

  ended⇒ : ∀ {Γ A} (s : St Γ A) → s ⇒ ended s
  ended⇒ (lnS b (cutS l a s))                  x = ln⇒ (cut⇒ (same s)) x
  ended⇒ s@(lnS b (pend o q))                  x = same s x
  ended⇒ s@(lnS b (coldS y l))                 x = same s x
  ended⇒ s@(lnS b (ofS i p xs))                x = same s x
  ended⇒ s@(lnS b doneS)                       x = same s x
  ended⇒ s@(lnS b (mapS f t))                  x = same s x
  ended⇒ s@(lnS b (scanS f z t))               x = same s x
  ended⇒ s@(lnS b (lnS y t))                   x = same s x
  ended⇒ s@(lnS b (takeS i q w t))             x = same s x
  ended⇒ s@(lnS b (flatS op f ω d n q o ls))   x = same s x
  ended⇒ s@(lnS b (connS k o y))               x = same s x
  ended⇒ s@(lnS b (joinS j g y ib))            x = same s x
  ended⇒ s@(pend o q)                          x = same s x
  ended⇒ s@(coldS b l)                         x = same s x
  ended⇒ s@(ofS i p xs)                        x = same s x
  ended⇒ doneS                                 x = same doneS x
  ended⇒ s@(mapS f t)                          x = same s x
  ended⇒ s@(scanS f z t)                       x = same s x
  ended⇒ s@(cutS l a t)                        x = same s x
  ended⇒ s@(takeS i q w t)                     x = same s x
  ended⇒ s@(flatS op f ω d n q o ls)           x = same s x
  ended⇒ s@(connS k o b)                       x = same s x
  ended⇒ s@(joinS j g y ib)                    x = same s x

open Moves

------------------------------------------------------------------------
-- What a teardown stops, in order

-- Where the colds torn down were subscribed.
spots : Torn → List Pos
spots = mapᴸ proj₁

module _ {κ : Key} where
  infix 4 _stops_ _stopsᴸ_

  -- Whatever program `s` is a state of may stop `ps`, in order.
  _stops_ : ∀ {Γ A} → St Γ A → List Pos → Set₁
  s stops ps = ∀ {o p} → Fits κ o p s → StopOrder o p ps

  _stopsᴸ_ : ∀ {Γ B} → List (St Γ B) → List Pos → Set₁
  _stopsᴸ_ {Γ} {B} ls ps = ∀ {A} {f : A → PureObs Γ B} {q} → LnsFit κ f q ls → Lanes f q ps

  cold-stops : ∀ {Γ A u b l} → coldS {Γ} {A = A} {u} b l stops [ u ]
  cold-stops cold      = cold
  cold-stops (defer x) = defer (cold-stops x)

  map-stops : ∀ {Γ A B ps} {f : A → B} {s : St Γ A} → s stops ps → mapS f s stops ps
  map-stops h (map x)   = map (h x)
  map-stops h (defer x) = defer (map-stops h x)

  scan-stops : ∀ {Γ A B ps} {f : B → A → B} {z} {s : St Γ A} → s stops ps → scanS f z s stops ps
  scan-stops h (scan x)  = scan (h x)
  scan-stops h (defer x) = defer (scan-stops h x)

  take-stops : ∀ {Γ A ps i w} {q : A → _} {s : St Γ A} → s stops ps → takeS i q w s stops ps
  take-stops h (take x)  = takeWhile (h x)
  take-stops h (defer x) = defer (take-stops h x)

  cut-stops : ∀ {Γ A ps l a} {s : St Γ A} → s stops ps → cutS l a s stops ps
  cut-stops h (cutF x)  = h x
  cut-stops h (defer x) = defer (cut-stops h x)

  ln-stops : ∀ {Γ A ps b} {s : St Γ A} → s stops ps → lnS b s stops ps
  ln-stops h (lnF x)   = h x
  ln-stops h (defer x) = defer (ln-stops h x)

  flat-stops : ∀ {Γ A B ps qs op ω d n q} {f : A → PureObs Γ B} {o ls}
             → o stops ps → ls stopsᴸ qs → flatS op f ω d n q o ls stops ps ++ qs
  flat-stops h hs (flat _ x xs) = flatMap (h x) (hs xs)
  flat-stops h hs (defer x)     = defer (flat-stops h hs x)

  conn-stops : ∀ {Γ X B ps qs k} {o : St Γ X} {b : St (X ∷ Γ) B} → b stops ps → o stops qs → connS k o b stops ps ++ qs
  conn-stops h h′ (conn x y) = connect (h y) (h′ x)
  conn-stops h h′ (defer x)  = defer (conn-stops h h′ x)

  next-stops : ∀ {Γ A ps qs} {s : St Γ A} {ls} → s stops ps → ls stopsᴸ qs → s ∷ ls stopsᴸ ps ++ qs
  next-stops h hs (next lt _ x xs) = lane lt (h x) (hs xs)

  -- Two teardowns, one after the other, where they stopped.
  joined : ∀ {Γ A} {s : St Γ A} t u → s stops spots t ++ spots u → s stops spots (t ++ u)
  joined t u h {o} {p} x = subst (StopOrder o p) (sym (map-++ proj₁ t u)) (h x)

  joinedᴸ : ∀ {Γ A} {ls : List (St Γ A)} t u → ls stopsᴸ spots t ++ spots u → ls stopsᴸ spots (t ++ u)
  joinedᴸ t u h {f = f} {q} x = subst (Lanes f q) (sym (map-++ proj₁ t u)) (h x)

  -- The second part stopping nothing.
  alone : ∀ {Γ A} {s : St Γ A} {ps} → s stops ps ++ [] → s stops ps
  alone {ps = ps} h {o} {p} x = subst (StopOrder o p) (++-identityʳ ps) (h x)

  mutual
    unsub-stops : ∀ {Γ A} (s : St Γ A) → s stops spots (proj₂ (unsub s))
    unsub-stops (coldS b l)               x = cold-stops x
    unsub-stops (mapS f s)                x = map-stops (unsub-stops s) x
    unsub-stops (scanS f z s)             x = scan-stops (unsub-stops s) x
    unsub-stops (takeS i q w s)           x = take-stops (shut-stops s) x
    unsub-stops (flatS op f ω d n q o ls) x = joined (proj₂ (cut o)) (torn ls) (flat-stops (shut-stops o) (torn-stops ls)) x
    unsub-stops (connS k o b)             x = joined (proj₂ (unsub b)) _ (conn-stops (unsub-stops b) (unsubIf-stops (CS.srcAtt k) o)) x
    unsub-stops (joinS j g y ib)          _ = none
    unsub-stops (pend o q)                _ = none
    unsub-stops (ofS i p xs)              _ = none
    unsub-stops doneS                     _ = none
    unsub-stops (cutS l a s)              _ = none
    unsub-stops (lnS b s)                 _ = none

    shut-stops : ∀ {Γ A} (s : St Γ A) → s stops spots (proj₂ (cut s))
    shut-stops (cutS l attached s)         x = cut-stops (unsub-stops s) x
    shut-stops (cutS l (attAt p) s)        x = cut-stops (unsub-stops s) x
    shut-stops (pend o q)                  _ = none
    shut-stops (coldS b l)                 _ = none
    shut-stops (ofS i p xs)                _ = none
    shut-stops doneS                       _ = none
    shut-stops (mapS f s)                  _ = none
    shut-stops (scanS f z s)               _ = none
    shut-stops (lnS b s)                   _ = none
    shut-stops (takeS i q w s)             _ = none
    shut-stops (flatS op f ω d n q o ls)   _ = none
    shut-stops (connS k o b)               _ = none
    shut-stops (joinS j g y ib)            _ = none

    torn-stops : ∀ {Γ A} (ls : List (St Γ A)) → ls stopsᴸ spots (torn ls)
    torn-stops []                _  = none
    torn-stops (lnS b s ∷ ls)    xs = joinedᴸ (proj₂ (cut s)) (torn ls) (next-stops (ln-stops (shut-stops s)) (torn-stops ls)) xs
    torn-stops (pend o q ∷ ls)                   xs = next-stops (λ _ → none) (torn-stops ls) xs
    torn-stops (coldS b l ∷ ls)                  xs = next-stops (λ _ → none) (torn-stops ls) xs
    torn-stops (ofS i p vs ∷ ls)                 xs = next-stops (λ _ → none) (torn-stops ls) xs
    torn-stops (doneS ∷ ls)                      xs = next-stops (λ _ → none) (torn-stops ls) xs
    torn-stops (mapS f s ∷ ls)                   xs = next-stops (λ _ → none) (torn-stops ls) xs
    torn-stops (scanS f z s ∷ ls)                xs = next-stops (λ _ → none) (torn-stops ls) xs
    torn-stops (cutS l a s ∷ ls)                 xs = next-stops (λ _ → none) (torn-stops ls) xs
    torn-stops (takeS i q w s ∷ ls)              xs = next-stops (λ _ → none) (torn-stops ls) xs
    torn-stops (flatS op f ω d n q o l ∷ ls)     xs = next-stops (λ _ → none) (torn-stops ls) xs
    torn-stops (connS k o b ∷ ls)                xs = next-stops (λ _ → none) (torn-stops ls) xs
    torn-stops (joinS j g x ib ∷ ls)             xs = next-stops (λ _ → none) (torn-stops ls) xs

    unsubIf-stops : ∀ {Γ A} b (s : St Γ A) → s stops spots (proj₂ (unsubIf b s))
    unsubIf-stops true  s x = unsub-stops s x
    unsubIf-stops false s _ = none

  -- A switch's live lanes.
  killAll-stops : ∀ {Γ A} (ls : List (St Γ A)) → ls stopsᴸ spots (proj₂ (killAll ls))
  killAll-stops []                  _  = none
  killAll-stops (lnS true s ∷ ls)   xs = joinedᴸ (proj₂ (cut s)) (proj₂ (killAll ls)) (next-stops (ln-stops (shut-stops s)) (killAll-stops ls)) xs
  killAll-stops (lnS false s ∷ ls)                xs = next-stops (λ _ → none) (killAll-stops ls) xs
  killAll-stops (pend o q ∷ ls)                   xs = next-stops (λ _ → none) (killAll-stops ls) xs
  killAll-stops (coldS b l ∷ ls)                  xs = next-stops (λ _ → none) (killAll-stops ls) xs
  killAll-stops (ofS i p vs ∷ ls)                 xs = next-stops (λ _ → none) (killAll-stops ls) xs
  killAll-stops (doneS ∷ ls)                      xs = next-stops (λ _ → none) (killAll-stops ls) xs
  killAll-stops (mapS f s ∷ ls)                   xs = next-stops (λ _ → none) (killAll-stops ls) xs
  killAll-stops (scanS f z s ∷ ls)                xs = next-stops (λ _ → none) (killAll-stops ls) xs
  killAll-stops (cutS l a s ∷ ls)                 xs = next-stops (λ _ → none) (killAll-stops ls) xs
  killAll-stops (takeS i q w s ∷ ls)              xs = next-stops (λ _ → none) (killAll-stops ls) xs
  killAll-stops (flatS op f ω d n q o l ∷ ls)     xs = next-stops (λ _ → none) (killAll-stops ls) xs
  killAll-stops (connS k o b ∷ ls)                xs = next-stops (λ _ → none) (killAll-stops ls) xs
  killAll-stops (joinS j g x ib ∷ ls)             xs = next-stops (λ _ → none) (killAll-stops ls) xs

  rev-stops : ∀ {Γ A ps} (pre : List (St Γ A)) {ls} → ls stopsᴸ ps → pre ʳ++ ls stopsᴸ ps
  rev-stops []        h = h
  rev-stops (s ∷ pre) h = rev-stops pre (next-stops (λ _ → none) h)

  -- What the hole stops, the whole stops.
  up : ∀ {R Γ A ps} (c : Ctx R Γ A) {s} → s stops ps → plug c s stops ps
  up top                                 h = h
  up (inMap f c)                         h = up c (map-stops h)
  up (inScan f z c)                      h = up c (scan-stops h)
  up (inCut l a c)                       h = up c (cut-stops h)
  up (inLn b c)                          h = up c (ln-stops h)
  up (inTake i q w c)                    h = up c (take-stops h)
  up (inOuter op f ω d n q ls c)         h = up c (alone (flat-stops h (λ _ → none)))
  up (inLanes op f ω d n q o pre post c) h = up c (flat-stops (λ _ → none) (rev-stops pre (one h)))
    where
      one : ∀ {Γ A ps} {s : St Γ A} {ls} → s stops ps → s ∷ ls stopsᴸ ps
      one {ps = ps} h {f = f} {q} xs = subst (Lanes f q) (++-identityʳ ps) (next-stops h (λ _ → none) xs)
  up (inSrc k b c)                       h = up c (conn-stops (λ _ → none) h)
  up (inBody k o c)                      h = up c (alone (conn-stops h (λ _ → none)))

------------------------------------------------------------------------
-- A step keeps the shape, and stops in order

treeOf : ∀ {R} → Conf R → St [] R
treeOf k = plug (Conf.ctx k) (Conf.foc k)

-- `k` fits whatever program `t` did at clock `κ`, at any clock it may have.
record Kept {R} (κ : Key) (t : St [] R) (k : Conf R) : Set₁ where
  constructor kept
  field keeps : ∀ {κ′} → κ ⊑ κ′ → Clock k ⊑ κ′ → Goes κ κ′ t (treeOf k)
open Kept

-- A step from `t`: it hands on a conf that fits, or one for every state the
-- runtime gives back, and stops what it stops in order.
data Step {R} (κ : Key) (t : St [] R) : Stepped R → Set₁ where
  moves  : ∀ {k u} → Kept κ t k → _stops_ {κ} t (spots u) → Step κ t (moved k [] u)
  -- shown at the root, where the run is
  shows  : ∀ {p e} → κ ≡ at p → Step κ t (moved ⟨ top , t , absorbed , p ⟩ [ (p , e) ] [])
  starts : ∀ {A x p} {k : _ → Conf R} → (∀ l → Kept κ t (k l)) → Step κ t (starting {A = A} x p k)
  plays  : ∀ {A b l cl dv st} → (∀ e l′ b′ p′ → Kept κ t (dv e l′ b′ p′)) → (∀ l′ → Kept κ t (st l′))
         → Step κ t (turn (leaf {A = A} b l cl dv st))
  gone   : Step κ t (turn gone)
  rests  : Step κ t quiet

-- A step stopping nothing.
on : ∀ {R κ} {t : St [] R} {k} → Kept κ t k → Step κ t (moved k [] [])
on h = moves h (λ _ → none)

-- The hole's state changed in place.
inside : ∀ {R Γ A} {κ} (c : Ctx R Γ A) {s s′ m p} → (∀ {κ′} → κ ⊑ κ′ → Goes κ κ′ s s′) → Kept κ (plug c s) ⟨ c , s′ , m , p ⟩
inside c h = kept λ le _ → swap le c (h le)

-- Nothing changed.
still : ∀ {R κ} {t : St [] R} {k} → treeOf k ≡ t → Step κ t (moved k [] [])
still {t = t} refl = on (kept λ le _ → same le t)

begin-step : ∀ {R Γ A κ} (c : Ctx R Γ A) (o : PureObs Γ A) q → Step κ (plug c (pend o q)) (begin c o q)
begin-step c (cold x)          q = starts λ l → kept λ le _ → swap le c (pend⇒ le cold)
begin-step c empty             q = on (kept λ le _ → swap le c (pend⇒ le of))
begin-step c (of xs)           q = on (kept λ le _ → swap le c (pend⇒ le of))
begin-step c (map f s)         q = on (kept λ le _ → swap le c (pend⇒ le (map pend)))
begin-step c (scan f z s)      q = on (kept λ le _ → swap le c (pend⇒ le (scan pend)))
begin-step c (takeWhile i f s) q = on (kept λ le _ → swap le c (pend⇒ le (take (cutF pend))))
begin-step c (flatMap op f s)  q = on (kept λ le ck → swap le c (pend⇒ le (flat ck (cutF pend) [])))
begin-step c (connect s b)     q = on (kept λ le _ → swap le c (pend⇒ le (conn pend pend)))
begin-step c (connected x)     q with closedUp c x
... | true  = on (kept λ le _ → swap le c (pend⇒ le of))
... | false = on (kept λ le _ → swap le c (pend⇒ le join))
begin-step c (defer l)         q = on (kept λ le _ → swap le c (pend⇒ le (defer pend)))

-- What was subscribed by `p` was subscribed before anything under it.
before : ∀ q p {l} → at q ⊑ at p → q ≺ (p ⊕ [ l ])
before q p {l} (⊑i h) = Equivalence.from T-≡ (trans (sym (at-<ᴷ q (p ⊕ [ l ]))) (earlier (at q <ᴷ at (p ⊕ [ l ])) refl))
  where
    earlier : ∀ b → at q <ᴷ at (p ⊕ [ l ]) ≡ b → b ≡ true
    earlier true  _ = refl
    earlier false e with trans (sym (below p {l})) (_⊑_.un (⊑-trans {at (p ⊕ [ l ])} {at q} {at p} (⊑i e) (⊑i h)))
    ... | ()

-- A lane begun at `p` is the newest.
newest : ∀ {κ′ p Γ A B} {f : A → PureObs Γ B} {a x} (le : at p ⊑ κ′) → at (p ⊕ [ ix 1 ]) ⊑ κ′ → Fits κ′ (f a) (p ⊕ [ ix 1 ]) x
       → ∀ {q} ls → at q ⊑ at p → LnsFit (at p) f q ls → LnsFit κ′ f q (ls ++ [ x ])
newest {p = p} le ck h {q} []  w []                 = next (before q p w) ck h []
newest {p = p} le ck h (s ∷ ls) w (next lt w′ x xs) = next lt (⊑-trans w′ le) (same le s x) (newest le ck h ls w′ xs)

lane-in : ∀ {κ′ p Γ A B op ω ω′ d d′ n n′ q q′} {f : A → PureObs Γ B} {a o x} ls (le : at p ⊑ κ′) → at (p ⊕ [ ix 1 ]) ⊑ κ′ → Fits κ′ (f a) (p ⊕ [ ix 1 ]) x
        → Goes (at p) κ′ (flatS op f ω d n q o ls) (flatS op f ω′ d′ n′ q′ o (reverse ls ʳ++ [ x ]))
lane-in {x = x} ls le ck h (flat w y ys) =
  flat (⊑-trans w le) (same le _ y)
    (subst (LnsFit _ _ _) (sym (trans (ʳ++-defn (reverse ls)) (cong (_++ [ x ]) (reverse-involutive ls)))) (newest le ck h ls w ys))
lane-in ls le ck h (defer y) = defer (lane-in ls le ck h y)

start-kept : ∀ {R Γ A B} (c : Ctx R Γ B) op (f : A → PureObs Γ B) ω d n q o ls a p {t}
           → Goes (at p) (at p) t (plug c (flatS op f ω d n q o ls)) → Kept (at p) t (start c op f ω d n q o ls a p)
start-kept c op f ω d n q o ls a p h with closed c
... | true  = kept λ le _ x → swap le c (same le _) (h x)
... | false = kept λ le ck x → swap le c (lane-in ls le ck (lnF (cutF pend))) (h x)

dequeue-kept : ∀ {R Γ A B} (c : Ctx R Γ B) op (f : A → PureObs Γ B) ω d n q o ls p {t}
             → (∀ n′ q′ → Goes (at p) (at p) t (plug c (flatS op f ω d n′ q′ o ls))) → Kept (at p) t (dequeue c op f ω d n q o ls p)
dequeue-kept c op f ω d n []      o ls p h = kept λ le _ x → swap le c (same le _) (h n [] x)
dequeue-kept c op f ω d n (a ∷ q) o ls p h = start-kept c op f ω d n q o ls a p (h n q)

admit-step : ∀ {R Γ A B} (c : Ctx R Γ B) op (f : A → PureObs Γ B) ω d n q o ls a p
           → Step (at p) (plug c (flatS op f ω d n q o ls)) (admit c op f ω d n q o ls a p)
admit-step c op@(mergeᶠ nothing)  f ω d n q o ls a p = on (start-kept c op f ω d n q o ls a p (same ⊑-refl (plug c (flatS op f ω d n q o ls))))
admit-step c op@(mergeᶠ (just m)) f ω d n q o ls a p with n <ᵇ m
... | true  = on (start-kept c op f ω d n q o ls a p (same ⊑-refl (plug c (flatS op f ω d n q o ls))))
... | false = on (inside c λ le → flat⇒ le (same le o) (sameL le ls))
admit-step c switchᶠ           f ω d n q o ls a p with killAll ls | killAll⇒ {at p} {at p} ⊑-refl ls | killAll-stops {at p} ls
... | ls′ , u | h | st = moves (start-kept c switchᶠ f ω d 0 q o ls′ a p (swap ⊑-refl c (flat⇒ ⊑-refl (same ⊑-refl o) h)))
                               (up c (flat-stops {ps = []} (λ _ → none) st))
admit-step c exhaustᶠ          f ω d n q o ls a p with n ≡ᵇ 0
... | true  = on (start-kept c exhaustᶠ f ω d n q o ls a p (same ⊑-refl (plug c (flatS exhaustᶠ f ω d n q o ls))))
... | false = still refl

-- A lane's end: out of the list, and the next waiting one begun.
lane-over : ∀ {R Γ A B} (c : Ctx R Γ B) op (f : A → PureObs Γ B) ω d n q o pre s post p
          → Kept (at p) (plug c (flatS op f ω d n q o (pre ʳ++ s ∷ post))) (dequeue c op f ω d (pred n) q o (pre ʳ++ ended s ∷ post) p)
lane-over c op f ω d n q o pre s post p = dequeue-kept c op f ω d (pred n) q o (pre ʳ++ ended s ∷ post) p
  λ n′ q′ → swap ⊑-refl c (flat⇒ ⊑-refl (same ⊑-refl o) (rev⇒ ⊑-refl pre (next⇒ ⊑-refl (ended⇒ ⊑-refl s) (sameL ⊑-refl post))))

-- … and what it started stopped.
head-stops : ∀ {κ Γ B} (s : St Γ B) {post} → _stopsᴸ_ {κ} (s ∷ post) (spots (torn (s ∷ [])))
head-stops s (next lt w x _) = torn-stops (s ∷ []) (next lt w x [])

rise-step : ∀ {R Γ A} (c : Ctx R Γ A) s (e : Ev A) p → Step (at p) (plug c s) (rise c s e p)
rise-step top                 s e      p = shows refl
rise-step (inMap f c)         s e      p = still refl
rise-step (inScan f z c)      s (nx a) p = on (inside c λ le → scan⇒ le (same le s))
rise-step (inScan f z c)      s cp     p = still refl
rise-step (inCut l a c)       s e      p = still refl
rise-step (inLn b c)          s e      p = still refl
rise-step (inTake i q free c) s (nx a) p with q a | i
... | true  | _     = on (inside c λ le → take⇒ le (same le s))
... | false | true  = on (inside c λ le → take⇒ le (same le s))
... | false | false = on (inside c λ le → take⇒ le (same le s))
rise-step (inTake i q free c)       s cp p = still refl
rise-step (inTake i q (cpAt r) c)   s e  p = still refl
rise-step (inTake i q (cutAt r) c)  s e  p = still refl
rise-step (inTake i q (overAt r) c) s e  p = still refl
rise-step (inOuter op f ω d n q ls c) o (nx a) p = admit-step c op f ω d n q o ls a p
rise-step (inOuter op f ω d n q ls c) o cp     p = on (inside c λ le → flat⇒ le (same le o) (sameL le ls))
rise-step (inLanes op f ω d n q o pre post c) s (nx b) p with alive s
... | true  = still refl
... | false = still refl
rise-step (inLanes (mergeᶠ m) f ω d n q o pre post c) s cp p with alive s
... | true  = moves (lane-over c (mergeᶠ m) f ω d n q o pre s post p) (up c (flat-stops {ps = []} (λ _ → none) (rev-stops pre (head-stops s))))
... | false = still refl
rise-step (inLanes switchᶠ f ω d n q o pre post c) s cp p with alive s
... | true  = on (lane-over c switchᶠ f ω d n q o pre s post p)
... | false = still refl
rise-step (inLanes exhaustᶠ f ω d n q o pre post c) s cp p with alive s
... | true  = on (lane-over c exhaustᶠ f ω d n q o pre s post p)
... | false = still refl
rise-step (inSrc k b c) s (nx a) p = on (inside c λ le → conn⇒ le (same le s) (feed⇒ le (here refl) p (nx a) b))
rise-step (inSrc k b c) s cp     p = on (inside c λ le → conn⇒ le (same le s) (feed⇒ le (here refl) p cp b))
rise-step (inBody k o c) s (nx b) p with CS.srcLive k
... | true  = still refl
... | false = still refl
rise-step (inBody k o c) s cp     p with CS.srcLive k
... | true  = on (inside c λ le → conn⇒ le (same le o) (same le s))
... | false = still refl

run-step : ∀ {R Γ A κ} (c : Ctx R Γ A) {s : St Γ A} {m} → Marked s m → ∀ r → Step κ (plug c s) (run c s m r)
run-step c (ofK i p xs) r with closed c | xs
... | true  | _      = on (inside c λ _ _ → done)
... | false | []     = on (inside c λ _ _ → done)
... | false | x ∷ vs = on (inside c λ _ _ → of)
run-step c (attK l p s) r = moves (inside c λ le → cut⇒ le (unsubIf⇒ le (not l) s)) (up c (cut-stops (unsubIf-stops (not l) s)))
run-step c (conK k o b _ (inj₁ refl)) r with CS.bodyAt k
... | just p  = on (kept λ le _ → swap le c (conn⇒ le (same le o) (same le b)))
... | nothing = still refl
run-step c (conK k o b _ (inj₂ (inj₁ refl))) r with CS.attSrc k
... | just p  = moves (inside c λ le → conn⇒ le (unsubIf⇒ le (not (CS.srcLive k) ∨ closed c) o) (same le b))
                      (up c (conn-stops {ps = []} (λ _ → none) (unsubIf-stops (not (CS.srcLive k) ∨ closed c) o)))
... | nothing = still refl
run-step c (conK k o b _ (inj₂ (inj₂ refl))) r with CS.owedAt k
... | just p  = moves (inside c λ le → conn⇒ le (unsubIf⇒ le (CS.srcAtt k) o) (same le b))
                      (up c (joined (proj₂ (unsub b)) _ (conn-stops (unsub-stops b) (unsubIf-stops (CS.srcAtt k) o))))
... | nothing = still refl
run-step c (joinK j g x q (nx a) ib) r = on (inside c λ _ _ → join)
run-step c (joinK j g x q cp ib)     r = on (inside c λ _ _ → join)
run-step c (leafK b l) r = plays (λ e l′ b′ p′ → inside c λ le → cold⇒ le) (λ l′ → inside c λ le → cold⇒ le)
run-step c (stopK i q p s) r = on (inside c λ le → take⇒ le (same le s))
run-step c (cutK i q p s) r = moves (inside c λ le → take⇒ le (shut⇒ le s)) (up c (take-stops (shut-stops s)))

absorbed-step : ∀ {R Γ A κ} (c : Ctx R Γ A) s p → Step κ (plug c s) (Machine.step ⟨ c , s , absorbed , p ⟩)
absorbed-step {κ = κ} c s p with search top (plug c s) in fd
... | nothing = rests
... | just (found (_ , _ , c′ , s′) m _) = subst (λ t → Step κ t (run c′ s′ m p)) (found-plug c s fd) (run-step c′ (found-mark c s fd) p)

-- EVERY STEP, at the run's clock.
each : ∀ {R} (k : Conf R) → Step (Clock k) (treeOf k) (Machine.step k)
each ⟨ c , s , rising e , p ⟩ = rise-step c s e p
each ⟨ c , s , absorbed , p ⟩ = absorbed-step c s p
each ⟨ c , pend o q , subscribing , p ⟩ = begin-step c o q
each ⟨ c , coldS b l , subscribing , p ⟩ = still refl
each ⟨ c , ofS i q xs , subscribing , p ⟩ = still refl
each ⟨ c , doneS , subscribing , p ⟩ = still refl
each ⟨ c , mapS f s , subscribing , p ⟩ = still refl
each ⟨ c , scanS f z s , subscribing , p ⟩ = still refl
each ⟨ c , cutS l a s , subscribing , p ⟩ = still refl
each ⟨ c , lnS b s , subscribing , p ⟩ = still refl
each ⟨ c , takeS i q w s , subscribing , p ⟩ = still refl
each ⟨ c , flatS op f ω d n q o ls , subscribing , p ⟩ = still refl
each ⟨ c , connS k o b , subscribing , p ⟩ = still refl
each ⟨ c , joinS j g x ib , subscribing , p ⟩ = still refl

------------------------------------------------------------------------
-- Along a run

module _ {R : Set} where
  open Driver R using (took; silent; value)

  took-silent : ∀ {κ t} {x : Stepped R} → Step κ t x → ∀ {τ k′} → took x ≡ silent τ k′ → Kept κ t k′
  took-silent (moves h _) refl = h
  took-silent (shows {e = nx _} _) ()
  took-silent (shows {e = cp} _) ()
  took-silent (starts h) refl = h _
  took-silent (plays {b = true}  {ending e} d s) refl = d _ _ _ _
  took-silent (plays {b = false} d s) refl = s _
  took-silent (plays {b = true}  {play τ u i t fr} {true} d s) refl = s _
  took-silent (plays {b = true}  {overT} {true} d s) refl = s _
  took-silent (plays {b = true}  {play τ u i t (emit a k)} {false} d s) refl = d _ _ _ _
  took-silent (plays {b = true}  {play τ u i t (stall k)} {false} d s) refl = s _
  took-silent (plays {b = true}  {play τ u i t (close k)} {false} d s) refl = s _
  took-silent (plays {b = true}  {overT} {false} d s) refl = s _
  took-silent gone ()
  took-silent rests ()

  took-value : ∀ {κ t} {x : Stepped R} → Step κ t x → ∀ {τ p a k′} → took x ≡ value τ p a k′ → κ ≡ at p × k′ ≡ ⟨ top , t , absorbed , p ⟩
  took-value (moves h _) ()
  took-value (shows {e = nx _} w) refl = w , refl
  took-value (shows {e = cp} _) ()
  took-value (starts h) ()
  took-value (plays {b = b} {l} {cl} {dv} {st} _ _) e = ⊥-elim (played-val (leaf b l cl dv st) e)
  took-value gone ()
  took-value rests ()

  -- The clock a value leaves no earlier: it was shown where the run is, and
  -- every mark left lies past there.
  shown-clock : (o : PureObs [] R) → ∀ {rs k} → Path (load o) rs k → ∀ {τ p a k′} → Driver.step R k ≡ value τ p a k′
              → Clock k ⊑ Clock k′ × treeOf k ≡ treeOf k′
  shown-clock o {k = k@(⟨ c , s , rising _ , q ⟩)} pth e with took-value (each k) e
  ... | refl , refl = clock-abs top (plug c s) q (lo-weaken (at q) (after q) (floor o pth tt) (at-after₀ q)) , refl
  shown-clock o {k = k@(⟨ c , s , subscribing , q ⟩)} pth e with took-value (each k) e
  ... | refl , refl = clock-abs top (plug c s) q (lo-weaken (at q) (after q) (floor o pth tt) (at-after₀ q)) , refl
  shown-clock o {k = ⟨ c , s , absorbed , q ⟩} pth e with took-value (absorbed-step {κ = never} c s q) e
  ... | () , _

  fits-on : (o : PureObs [] R) → ∀ {rs k rs′ k′} → Path (load o) rs k → Fits (Clock k) o root (treeOf k) → Path k rs′ k′ → Fits (Clock k′) o root (treeOf k′)
  fits-on o pre h [] = h
  fits-on o pre h (tau {k} e pth) = fits-on o (pre then tau e []) (keeps (took-silent (each k) e) (clock-mono o pre (_ , e)) ⊑-refl h) pth
  fits-on o pre h (fin {s} {p} pth) =
    fits-on o (pre then fin []) (same (clock-abs top s p (lo-weaken (at p) (after p) (floor o pre tt) (at-after₀ p))) s h) pth
  fits-on o pre h (val {k} e pth) = fits-on o (pre then val e []) (shown-fits h (shown-clock o pre e)) pth
    where
      shown-fits : ∀ {κ κ′ t t′} → Fits κ o root t → κ ⊑ κ′ × t ≡ t′ → Fits κ′ o root t′
      shown-fits {t = t} h (le , refl) = same le t h

-- EVERY TEARDOWN A RUN MAKES IS IN THE PROGRAM'S ORDER: a step reached
-- from the root stops inputs only in an order the program allows.
stops-in-order : ∀ {R} (o : PureObs [] R) {rs k k′ sh u} → Path (load o) rs k → Machine.step k ≡ moved k′ sh u → StopOrder o root (spots u)
stops-in-order o {k = k} pth e with Machine.step k | each k | fits-on o [] pend pth
stops-in-order o pth refl | _ | moves _ st | h = st h
stops-in-order o pth refl | _ | shows _    | _ = none
