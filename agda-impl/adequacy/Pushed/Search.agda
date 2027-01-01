{-# OPTIONS --safe --guardedness #-}

-- TWO SEARCHES OF ONE TREE.  The loop's machine and the one stepped in
-- key order search the same states by the same races, and differ only in
-- whether a tape has a key.  So where every tape's key is past the least
-- mark, both find that mark (`agree`); and either way what is found is
-- keyed no later than anything owed (`seek-owed`).
module adequacy.Pushed.Search where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_]; _++_; _ʳ++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Relation.Unary.All using (All) renaming ([] to []ᴬ; _∷_ to _∷ᴬ_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing) renaming (map to mapᴹ)
open import Data.Nat using (zero; suc; _+_)
open import Data.Nat.Properties using (+-identityʳ; +-suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Tree using (Obs)
open import denotation.Events using (Timeline)
open import denotation.Position using (Pos; _<ᵖ_)
open import operation.Key using (Key; at; never; _<ᴷ_; clash; ≮ᴷ-trans; <ᴷ-irrefl; <ᴷ-asym; at-<ᴷ)
import operation.Observable as O
open import operation.driver.Pure using (Tape; due; peek; module Machine)
open Machine using (St; Ctx; CS; cs; attAt; attached; free; cpAt; cutAt; overAt; Ev; Found; found; Mark; leafM; Cand; Out; alive; plug; dirs; downs; pickL;
                    first; retag; raceT; sourceT; mapT; scanT; cutT; takeT; outerT; laneT;
                    pend; coldS; ofS; doneS; mapS; scanS; cutS; lnS; takeS; flatS; connS; joinS;
                    top; inMap; inScan; inCut; inLn; inTake; inOuter; inLanes; inSrc; inBody)
open import adequacy.Least using (KeyIn; k-own; Lo; Below; keyOf; Keeps; first-l; first-r; race-l; race-r; source-l; source-r; retag-b;
                                  mapKp; scanKp; cutKp; takeKp; outerKp; laneKp)
open import adequacy.Found using (Marked; ofK; attK; conK; joinK; leafK; stopK; cutK; Owned; o-none; o-just; seek-owned; found-least)
open import adequacy.Floor.Keys using (plug-in; own-cls; ob; os; oo)
open import adequacy.Stamped using (StOK; LOK; QOK)
open import adequacy.Pushed.Owed using (Owed; OwedL; attO; oweO; csO; ibO; both; anything)

-- What a runtime says of its leaves.
Due Peek : Set₁
Due  = ∀ {A} → Tape A → Maybe Key
Peek = ∀ {A} → Tape A → Maybe (Maybe A)

------------------------------------------------------------------------
-- What is found is keyed no later than anything owed

-- No earlier than a key no earlier than the least.
below-up : ∀ x {κ κ′} → Below x κ → κ′ <ᴷ κ ≡ false → Below x κ′
below-up (just h) {κ} {κ′} b u = ≮ᴷ-trans κ′ κ h u b

-- A leaf owns its tape's key, if it has one.
module Leaf (d : Due) (pk : Peek) where
  private module E = O.Engine Timeline Tape d pk

  data Owns {Γ : List Set} {A : Set} (b : Bool) (l : Tape A) : List (Mark × Key) → Set where
    none : Owns {Γ} b l []
    some : ∀ {κ} → d l ≡ just κ → Owns {Γ} b l [ (leafM , κ) ]

  owns : ∀ {Γ A} b (l : Tape A) → Owns {Γ} b l (E.own (coldS {Γ = Γ} b l))
  owns b l with d l in e
  ... | just κ  = some e
  ... | nothing = none

module Bound (d : Due) (pk : Peek) where
  private module E = O.Engine Timeline Tape d pk

  private
    leaf-in : ∀ {Γ A} b (l : Tape A) {κ} → d l ≡ just κ → (leafM , κ) ∈ E.own (coldS {Γ = Γ} b l)
    leaf-in b l e with d l
    leaf-in b l refl | just _ = here refl

  module _ (M : Key → Set) (T : ∀ {A} → Tape A → Set) (tapes : ∀ {A} (l : Tape A) → (∀ {κ} → d l ≡ just κ → M κ) → T l) where
    private
      Least : ∀ {R A} → Maybe (Cand R A) → Set
      Least x = ∀ {κ} → Below (keyOf x) κ → M κ

      own-b : ∀ {R Γ A} (c : Ctx R Γ A) s ms {m κ} → (m , κ) ∈ ms → Below (keyOf (E.ownBest c s ms)) κ
      own-b c s ((m , κ) ∷ ms) (here refl) = first-l (just _) (E.ownBest c s ms) (<ᴷ-irrefl κ)
      own-b c s (_ ∷ ms)       (there mk)  = first-r (just _) (E.ownBest c s ms) (own-b c s ms mk)

      -- A node's own mark's key, where its subtree's least is a bound.
      bound : ∀ {R Γ A} (c : Ctx R Γ A) s {m κ} → (m , κ) ∈ E.own s → Below (keyOf (E.seek c s)) κ
      bound c s mk = first-l (E.ownBest c s (E.own s)) (E.kids c s) (own-b c s (E.own s) mk)

      mine : ∀ {R Γ A} (c : Ctx R Γ A) s {m κ} → (m , κ) ∈ E.own s → Least (E.seek c s) → M κ
      mine c s mk h = h (bound c s mk)

      kid : ∀ {R Γ A} (c : Ctx R Γ A) s → Least (E.seek c s) → Least (E.kids c s)
      kid c s h b = h (first-r (E.ownBest c s (E.own s)) (E.kids c s) b)

      cs-owed : ∀ {R Γ X B} (c : Ctx R Γ B) k (o : St Γ X) (b : St (X ∷ Γ) B) → Least (E.seek c (connS k o b)) → csO M T k
      cs-owed c k@(cs _ _ _ nothing  nothing  nothing  _ _ _ _) o b h = tt , tt , tt
      cs-owed c k@(cs _ _ _ nothing  nothing  (just _) _ _ _ _) o b h = tt , tt , mine c (connS k o b) (here refl) h
      cs-owed c k@(cs _ _ _ nothing  (just _) nothing  _ _ _ _) o b h = tt , mine c (connS k o b) (here refl) h , tt
      cs-owed c k@(cs _ _ _ nothing  (just _) (just _) _ _ _ _) o b h = tt , mine c (connS k o b) (here refl) h , mine c (connS k o b) (there (here refl)) h
      cs-owed c k@(cs _ _ _ (just _) nothing  nothing  _ _ _ _) o b h = mine c (connS k o b) (here refl) h , tt , tt
      cs-owed c k@(cs _ _ _ (just _) nothing  (just _) _ _ _ _) o b h = mine c (connS k o b) (here refl) h , tt , mine c (connS k o b) (there (here refl)) h
      cs-owed c k@(cs _ _ _ (just _) (just _) nothing  _ _ _ _) o b h = mine c (connS k o b) (here refl) h , mine c (connS k o b) (there (here refl)) h , tt
      cs-owed c k@(cs _ _ _ (just _) (just _) (just _) _ _ _ _) o b h =
        mine c (connS k o b) (here refl) h , mine c (connS k o b) (there (here refl)) h , mine c (connS k o b) (there (there (here refl))) h

      -- An inbox in order, its head a bound.
      ib-owed : ∀ {A} x q (ib : List (Pos × Ev A)) → (∀ {κ} → Below x κ → M κ) → Below x (at q) → QOK ((q , Machine.cp {A = A}) ∷ ib) → ibO M T ib
      ib-owed x q []             h b _        = tt
      ib-owed x q ((r , e) ∷ ib) h b (lt , hs) = h b′ , ib-owed x r ib h b′ hs
        where b′ = below-up x b (trans (at-<ᴷ r q) lt)

    mutual
      seek-owed : ∀ {R Γ A} (c : Ctx R Γ A) s → StOK s → Least (E.seek c s) → Owed M T s
      seek-owed c (pend o q)              ok h = tt
      seek-owed {Γ = Γ} c (coldS b l)     ok h = tapes l (λ {κ} e → mine c (coldS b l) (leaf-in {Γ} b l e) h)
      seek-owed c (ofS i p [])            ok h = mine c (ofS i p []) (here refl) h
      seek-owed c (ofS i p (x ∷ xs))      ok h = mine c (ofS i p (x ∷ xs)) (here refl) h
      seek-owed c doneS                   ok h = tt
      seek-owed c (mapS f s)              ok h = seek-owed (inMap f c) s ok (λ b → kid c (mapS f s) h (retag-b (mapKp f) (E.seek (inMap f c) s) b))
      seek-owed c (scanS f z s)           ok h = seek-owed (inScan f z c) s ok (λ b → kid c (scanS f z s) h (retag-b (scanKp f z) (E.seek (inScan f z c) s) b))
      seek-owed c (cutS l a s)            ok h =
        att a h , seek-owed (inCut l a c) s ok (λ b → kid c (cutS l a s) h (retag-b (cutKp l) (E.seek (inCut l a c) s) b))
        where
          att : ∀ a → Least (E.seek c (cutS l a s)) → attO M T a
          att attached  h = tt
          att (attAt p) h = mine c (cutS l (attAt p) s) (here refl) h
      seek-owed c (lnS b s)               ok h = seek-owed (inLn b c) s ok (kid c (lnS b s) h)
      seek-owed c (takeS i q w s)         ok h =
        owe w h , seek-owed (inTake i q w c) s ok (λ b → kid c (takeS i q w s) h (retag-b (takeKp i q w) (E.seek (inTake i q w c) s) b))
        where
          owe : ∀ w → Least (E.seek c (takeS i q w s)) → oweO M T w
          owe free       h = tt
          owe (cpAt p)   h = mine c (takeS i q (cpAt p) s) (here refl) h
          owe (cutAt p)  h = mine c (takeS i q (cutAt p) s) (here refl) h
          owe (overAt p) h = tt
      seek-owed c (flatS op f ω δ n q o ls) (ho , hl) h =
          seek-owed (inOuter op f ω δ n q ls c) o ho (λ b → kid c (flatS op f ω δ n q o ls) h (race-l δ n q (E.seek (inOuter op f ω δ n q ls c) o) (E.lanes c op f ω δ n q o [] ls) b))
        , lanes-owed c op f ω δ n q o [] ls hl (λ b → kid c (flatS op f ω δ n q o ls) h (race-r δ n q (E.seek (inOuter op f ω δ n q ls c) o) (E.lanes c op f ω δ n q o [] ls) b))
      seek-owed c (connS k o b)           (ho , hb , _) h =
          cs-owed c k o b h
        , seek-owed (inSrc k b c) o ho (λ x → kid c (connS k o b) h (source-l (E.seek (inSrc k b c) o) (E.seek (inBody k o c) b) x))
        , seek-owed (inBody k o c) b hb (λ x → kid c (connS k o b) h (source-r (E.seek (inSrc k b c) o) (E.seek (inBody k o c) b) x))
      seek-owed c (joinS j g x [])              ok h = tt
      seek-owed c (joinS j g x ((q , e) ∷ ib)) ok h =
        mine c (joinS j g x ((q , e) ∷ ib)) (here refl) h
        , ib-owed (keyOf (E.seek c (joinS j g x ((q , e) ∷ ib)))) q ib h (bound c (joinS j g x ((q , e) ∷ ib)) {κ = at q} (here refl)) ok

      lanes-owed : ∀ {R Γ A B} (c : Ctx R Γ B) op (f : A → Obs Timeline Γ B) ω δ n q (o : St Γ A) pre ls → LOK ls
                 → Least (E.lanes c op f ω δ n q o pre ls) → OwedL M T ls
      lanes-owed c op f ω δ n q o pre []         _        h = tt
      lanes-owed c op f ω δ n q o pre (s ∷ post) (hs , hl) h =
          seek-owed (inLanes op f ω δ n q o pre post c) s hs (λ b → h (first-l x y (retag-b (cutKp (alive s)) (E.seek (inLanes op f ω δ n q o pre post c) s) b)))
        , lanes-owed c op f ω δ n q o (s ∷ pre) post hl (λ b → h (first-r x y b))
        where
          x = retag (cutT (alive s)) (E.seek (inLanes op f ω δ n q o pre post c) s)
          y = E.lanes c op f ω δ n q o (s ∷ pre) post

------------------------------------------------------------------------
-- Two searches racing the same marks up to a key

module Agree (d : Due) (pk : Peek) (d′ : Due) (pk′ : Peek) (M : Key → Set) (κ₀ : Key) where
  private
    module E = O.Engine Timeline Tape d pk
    module F = O.Engine Timeline Tape d′ pk′

  -- Raced by the mark's own key, and that one `M` holds of.
  Good : ∀ {R} → Found R → Key → Set
  Good f h = Found.key f ≡ h × M h

  -- Nothing, or keyed past `κ₀`.
  High : ∀ {R A} → Maybe (Cand R A) → Set
  High nothing            = ⊤
  High (just (f , h , _)) = κ₀ <ᴷ h ≡ true × Good f h

  -- One mark, keyed no later than `κ₀`; or none of either's is.
  data Same {R A : Set} : Maybe (Cand R A) → Maybe (Cand R A) → Set₁ where
    low  : ∀ {f h o o′} → κ₀ <ᴷ h ≡ false → Good f h → Same (just (f , h , o)) (just (f , h , o′))
    high : ∀ {x y} → High x → High y → Same x y

  private
    gap : ∀ h h′ → κ₀ <ᴷ h ≡ false → κ₀ <ᴷ h′ ≡ true → h <ᴷ h′ ≡ true
    gap h h′ lo hi with h <ᴷ h′ in e
    ... | true  = refl
    ... | false = ⊥-elim (clash hi (≮ᴷ-trans κ₀ h h′ lo e))

    Hi : ∀ {R A} → Maybe (Cand R A) → Set
    Hi = High

    first-hi : ∀ {R A} (x y : Maybe (Cand R A)) → Hi x → Hi y → Hi (first x y)
    first-hi nothing            y        hx hy = hy
    first-hi (just _)           nothing  hx hy = hx
    first-hi (just (_ , h , _)) (just (_ , h′ , _)) hx hy with h′ <ᴷ h
    ... | true  = hy
    ... | false = hx

    first-lo : ∀ {R A} f h o (y : Maybe (Cand R A)) → κ₀ <ᴷ h ≡ false → Hi y → first (just (f , h , o)) y ≡ just (f , h , o)
    first-lo f h o nothing             lo hy = refl
    first-lo f h o (just (_ , h′ , _)) lo (hy , _) rewrite <ᴷ-asym h h′ (gap h h′ lo hy) = refl

    first-hl : ∀ {R A} (x : Maybe (Cand R A)) g h o → Hi x → κ₀ <ᴷ h ≡ false → first x (just (g , h , o)) ≡ just (g , h , o)
    first-hl nothing             g h o hx lo = refl
    first-hl (just (_ , h′ , _)) g h o (hx , _) lo rewrite gap h h′ lo hx = refl

  first-same : ∀ {R A} {x x′ y y′ : Maybe (Cand R A)} → Same x x′ → Same y y′ → Same (first x y) (first x′ y′)
  first-same (low {h = h} lx kx) (low {h = h′} ly ky) with h′ <ᴷ h
  ... | true  = low ly ky
  ... | false = low lx kx
  first-same {y = y} {y′} (low {f} {h} {o} {o′} lx kx) (high hy hy′) rewrite first-lo f h o y lx hy | first-lo f h o′ y′ lx hy′ = low lx kx
  first-same {x = x} {x′} (high hx hx′) (low {g} {h} {o} {o′} ly ky) rewrite first-hl x g h o hx ly | first-hl x′ g h o′ hx′ ly = low ly ky
  first-same {x = x} {x′} {y} {y′} (high hx hx′) (high hy hy′) = high (first-hi x y hx hy) (first-hi x′ y′ hx′ hy′)

  private
    -- A frame's reading keeps the key.
    hi-t : ∀ {R A B} {t : Key → Out A → Key × Out B} → Keeps t → ∀ (f : Found R) h o → Hi (just (f , h , o)) → Hi (just (f , t h o))
    hi-t kp f h o hx rewrite kp h o = hx

    lo-t : ∀ {R A B} {t u : Key → Out A → Key × Out B} → Keeps t → Keeps u → ∀ (f : Found R) h o o′ → κ₀ <ᴷ h ≡ false → Good f h
         → Same (just (f , t h o)) (just (f , u h o′))
    lo-t {t = t} {u} kp kp′ f h o o′ lo k with t h o | kp h o | u h o′ | kp′ h o′
    ... | _ , _ | refl | _ , _ | refl = low lo k

  retag-same : ∀ {R A B} {t : Key → Out A → Key × Out B} {x x′ : Maybe (Cand R A)} → Keeps t → Same x x′ → Same (retag t x) (retag t x′)
  retag-same {t = t} kp (low lo k) = lo-t {t = t} {t} kp kp _ _ _ _ lo k
  retag-same {t = t} {x} {x′} kp (high hx hx′) = high (go x hx) (go x′ hx′)
    where
      go : ∀ x → Hi x → Hi (retag t x)
      go nothing            _  = tt
      go (just (f , h , o)) hx = hi-t {t = t} kp f h o hx

  module _ {A B : Set} δ n (q : List A) where
    private
      Race : ∀ {R} → Maybe (Cand R A) → Maybe (Cand R B) → Maybe (Cand R B)
      Race = raceT δ n q

      race-hi : ∀ {R} (x : Maybe (Cand R A)) (y : Maybe (Cand R B)) → Hi x → Hi y → Hi (Race x y)
      race-hi nothing            nothing             hx hy = tt
      race-hi nothing            (just (g , k , o′)) hx hy = hi-t {t = laneT δ n q} (laneKp δ n q) g k o′ hy
      race-hi (just (f , h , o)) nothing             hx hy = hi-t {t = outerT n q} (outerKp n q) f h o hx
      race-hi (just (f , h , o)) (just (g , k , o′)) hx hy with h <ᴷ k
      ... | true  = hi-t {t = outerT n q} (outerKp n q) f h o hx
      ... | false = hi-t {t = laneT δ n q} (laneKp δ n q) g k o′ hy

      race-lo : ∀ {R} f h o (y : Maybe (Cand R B)) → κ₀ <ᴷ h ≡ false → Hi y → Race (just (f , h , o)) y ≡ just (f , outerT n q h o)
      race-lo f h o nothing            lo hy       = refl
      race-lo f h o (just (_ , k , _)) lo (hy , _) rewrite gap h k lo hy = refl

      race-hl : ∀ {R} (x : Maybe (Cand R A)) g k o → Hi x → κ₀ <ᴷ k ≡ false → Race x (just (g , k , o)) ≡ just (g , laneT δ n q k o)
      race-hl nothing            g k o hx       lo = refl
      race-hl (just (_ , h , _)) g k o (hx , _) lo rewrite <ᴷ-asym k h (gap k h lo hx) = refl

    race-same : ∀ {R} {x x′ : Maybe (Cand R A)} {y y′ : Maybe (Cand R B)} → Same x x′ → Same y y′ → Same (Race x y) (Race x′ y′)
    race-same (low {f} {h} {o} {o′} lx kx) (low {g} {k} {p} {p′} ly ky) with h <ᴷ k
    ... | true  = lo-t {t = outerT n q} {outerT n q} (outerKp n q) (outerKp n q) f h o o′ lx kx
    ... | false = lo-t {t = laneT δ n q} {laneT δ n q} (laneKp δ n q) (laneKp δ n q) g k p p′ ly ky
    race-same {y = y} {y′} (low {f} {h} {o} {o′} lx kx) (high hy hy′) rewrite race-lo f h o y lx hy | race-lo f h o′ y′ lx hy′ =
      lo-t {t = outerT n q} {outerT n q} (outerKp n q) (outerKp n q) f h o o′ lx kx
    race-same {x = x} {x′} (high hx hx′) (low {g} {k} {o} {o′} ly ky) rewrite race-hl x g k o hx ly | race-hl x′ g k o′ hx′ ly =
      lo-t {t = laneT δ n q} {laneT δ n q} (laneKp δ n q) (laneKp δ n q) g k o o′ ly ky
    race-same {x = x} {x′} {y} {y′} (high hx hx′) (high hy hy′) = high (race-hi x y hx hy) (race-hi x′ y′ hx′ hy′)

  private
    source-hi : ∀ {R A B} (x : Maybe (Cand R A)) (y : Maybe (Cand R B)) → Hi x → Hi y → Hi (sourceT x y)
    source-hi nothing            y       hx hy = hy
    source-hi (just _)           nothing hx hy = hx
    source-hi (just (_ , h , _)) (just (_ , k , _)) hx hy with h <ᴷ k
    ... | true  = hx
    ... | false = hy

    source-lo : ∀ {R A B} f h (o : Out A) (y : Maybe (Cand R B)) → κ₀ <ᴷ h ≡ false → Hi y → sourceT (just (f , h , o)) y ≡ just (f , h , Machine.still)
    source-lo f h o nothing            lo hy       = refl
    source-lo f h o (just (_ , k , _)) lo (hy , _) rewrite gap h k lo hy = refl

    source-hl : ∀ {R A B} (x : Maybe (Cand R A)) g k (o : Out B) → Hi x → κ₀ <ᴷ k ≡ false → sourceT x (just (g , k , o)) ≡ just (g , k , o)
    source-hl nothing            g k o hx       lo = refl
    source-hl (just (_ , h , _)) g k o (hx , _) lo rewrite <ᴷ-asym k h (gap k h lo hx) = refl

  source-same : ∀ {R A B} {x x′ : Maybe (Cand R A)} {y y′ : Maybe (Cand R B)} → Same x x′ → Same y y′ → Same (sourceT x y) (sourceT x′ y′)
  source-same (low {h = h} lx kx) (low {h = k} ly ky) with h <ᴷ k
  ... | true  = low lx kx
  ... | false = low ly ky
  source-same {y = y} {y′} (low {f} {h} {o} {o′} lx kx) (high hy hy′) rewrite source-lo f h o y lx hy | source-lo f h o′ y′ lx hy′ = low lx kx
  source-same {x = x} {x′} (high hx hx′) (low {g} {k} {o} {o′} ly ky) rewrite source-hl x g k o hx ly | source-hl x′ g k o′ hx′ ly = low ly ky
  source-same {x = x} {x′} {y} {y′} (high hx hx′) (high hy hy′) = high (source-hi x y hx hy) (source-hi x′ y′ hx′ hy′)

  -- Every tape past `κ₀`, to both.
  Far : ∀ {A} → Tape A → Set
  Far l = (∀ {κ} → d l ≡ just κ → κ₀ <ᴷ κ ≡ true × M κ) × (∀ {κ} → d′ l ≡ just κ → κ₀ <ᴷ κ ≡ true × M κ)

  private
    marks : ∀ {R Γ A} (c : Ctx R Γ A) s ms → All (λ mk → M (proj₂ mk)) ms → Same (E.ownBest c s ms) (F.ownBest c s ms)
    marks c s []             _         = high tt tt
    marks c s ((m , κ) ∷ ms) (h ∷ᴬ hs) = first-same one (marks c s ms hs)
      where
        one : Same (just (found (_ , _ , c , s) m κ , κ , E.outOf c s m)) (just (found (_ , _ , c , s) m κ , κ , F.outOf c s m))
        one with κ₀ <ᴷ κ in e
        ... | true  = high (e , refl , h) (e , refl , h)
        ... | false = low e (refl , h)

  mutual
    seek-same : ∀ {R Γ A} (c : Ctx R Γ A) s → Owed M Far s → Same (E.seek c s) (F.seek c s)
    seek-same c (pend o q)              h = high tt tt
    seek-same {Γ = Γ} c (coldS b l)     (h , h′) =
      first-same {x = E.ownBest c (coldS b l) (E.own (coldS {Γ = Γ} b l))} {F.ownBest c (coldS b l) (F.own (coldS {Γ = Γ} b l))}
        (high (leaf-e {E.own (coldS {Γ = Γ} b l)} (Leaf.owns d pk {Γ} b l)) (leaf-f {F.own (coldS {Γ = Γ} b l)} (Leaf.owns d′ pk′ {Γ} b l))) (high tt tt)
      where
        leaf-e : ∀ {ms} → Leaf.Owns d pk {Γ} b l ms → High (E.ownBest c (coldS b l) ms)
        leaf-e Leaf.none     = tt
        leaf-e (Leaf.some e) = proj₁ (h e) , refl , proj₂ (h e)
        leaf-f : ∀ {ms} → Leaf.Owns d′ pk′ {Γ} b l ms → High (F.ownBest c (coldS b l) ms)
        leaf-f Leaf.none     = tt
        leaf-f (Leaf.some e) = proj₁ (h′ e) , refl , proj₂ (h′ e)
    seek-same c s@(ofS i p [])            h = first-same (marks c s (E.own s) (h ∷ᴬ []ᴬ)) (high tt tt)
    seek-same c s@(ofS i p (_ ∷ _))       h = first-same (marks c s (E.own s) (h ∷ᴬ []ᴬ)) (high tt tt)
    seek-same c doneS                   h = high tt tt
    seek-same c (mapS f s)              h = first-same (high tt tt) (retag-same (mapKp f) (seek-same (inMap f c) s h))
    seek-same c (scanS f z s)           h = first-same (high tt tt) (retag-same (scanKp f z) (seek-same (inScan f z c) s h))
    seek-same c t@(cutS l attached s)   (_ , h) = first-same (high tt tt) (retag-same (cutKp l) (seek-same (inCut l attached c) s h))
    seek-same c t@(cutS l (attAt p) s)  (hw , h) = first-same (marks c t (E.own t) (hw ∷ᴬ []ᴬ)) (retag-same (cutKp l) (seek-same (inCut l (attAt p) c) s h))
    seek-same c (lnS b s)               h = first-same (high tt tt) (seek-same (inLn b c) s h)
    seek-same c t@(takeS i q w@free s)       (_ , h) = first-same (high tt tt) (retag-same (takeKp i q w) (seek-same (inTake i q w c) s h))
    seek-same c t@(takeS i q w@(cpAt _) s)   (hw , h) = first-same (marks c t (E.own t) (hw ∷ᴬ []ᴬ)) (retag-same (takeKp i q w) (seek-same (inTake i q w c) s h))
    seek-same c t@(takeS i q w@(cutAt _) s)  (hw , h) = first-same (marks c t (E.own t) (hw ∷ᴬ []ᴬ)) (retag-same (takeKp i q w) (seek-same (inTake i q w c) s h))
    seek-same c t@(takeS i q w@(overAt _) s) (_ , h) = first-same (high tt tt) (retag-same (takeKp i q w) (seek-same (inTake i q w c) s h))
    seek-same c (flatS op f ω δ n q o ls) (ho , hl) =
      first-same (high tt tt) (race-same δ n q (seek-same (inOuter op f ω δ n q ls c) o ho) (lanes-same c op f ω δ n q o [] ls hl))
    seek-same c t@(connS k o b) (hk , ho , hb) =
      first-same (conn k hk) (source-same (seek-same (inSrc k b c) o ho) (seek-same (inBody k o c) b hb))
      where
        conn : ∀ k → csO M Far k → Same (E.ownBest c (connS k o b) (E.own (connS k o b))) (F.ownBest c (connS k o b) (F.own (connS k o b)))
        conn k@(cs _ _ _ nothing  nothing  nothing  _ _ _ _) _ = high tt tt
        conn k@(cs _ _ _ nothing  nothing  (just _) _ _ _ _) (_ , _ , h₃) = marks c (connS k o b) (E.own (connS k o b)) (h₃ ∷ᴬ []ᴬ)
        conn k@(cs _ _ _ nothing  (just _) nothing  _ _ _ _) (_ , h₂ , _) = marks c (connS k o b) (E.own (connS k o b)) (h₂ ∷ᴬ []ᴬ)
        conn k@(cs _ _ _ nothing  (just _) (just _) _ _ _ _) (_ , h₂ , h₃) = marks c (connS k o b) (E.own (connS k o b)) (h₂ ∷ᴬ h₃ ∷ᴬ []ᴬ)
        conn k@(cs _ _ _ (just _) nothing  nothing  _ _ _ _) (h₁ , _ , _) = marks c (connS k o b) (E.own (connS k o b)) (h₁ ∷ᴬ []ᴬ)
        conn k@(cs _ _ _ (just _) nothing  (just _) _ _ _ _) (h₁ , _ , h₃) = marks c (connS k o b) (E.own (connS k o b)) (h₁ ∷ᴬ h₃ ∷ᴬ []ᴬ)
        conn k@(cs _ _ _ (just _) (just _) nothing  _ _ _ _) (h₁ , h₂ , _) = marks c (connS k o b) (E.own (connS k o b)) (h₁ ∷ᴬ h₂ ∷ᴬ []ᴬ)
        conn k@(cs _ _ _ (just _) (just _) (just _) _ _ _ _) (h₁ , h₂ , h₃) = marks c (connS k o b) (E.own (connS k o b)) (h₁ ∷ᴬ h₂ ∷ᴬ h₃ ∷ᴬ []ᴬ)
    seek-same c (joinS j g x [])              h = high tt tt
    seek-same c t@(joinS j g x ((_ , _) ∷ _)) (h , _) = first-same (marks c t (E.own t) (h ∷ᴬ []ᴬ)) (high tt tt)

    lanes-same : ∀ {R Γ A B} (c : Ctx R Γ B) op (f : A → Obs Timeline Γ B) ω δ n q (o : St Γ A) pre ls → OwedL M Far ls
               → Same (E.lanes c op f ω δ n q o pre ls) (F.lanes c op f ω δ n q o pre ls)
    lanes-same c op f ω δ n q o pre []         _        = high tt tt
    lanes-same c op f ω δ n q o pre (s ∷ post) (h , hl) =
      first-same (retag-same (cutKp (alive s)) (seek-same (inLanes op f ω δ n q o pre post c) s h)) (lanes-same c op f ω δ n q o (s ∷ pre) post hl)

------------------------------------------------------------------------
-- A leaf found again by its path

private
  pick : ∀ {Γ B} (pre ys : List (St Γ B)) j → pickL (length pre + j) [] (pre ʳ++ ys) ≡ pickL j pre ys
  pick []        ys j = refl
  pick (x ∷ pre) ys j = trans (cong (λ i → pickL i [] (pre ʳ++ (x ∷ ys))) (sym (+-suc (length pre) j))) (pick pre (x ∷ ys) (suc j))

  lane : ∀ {R Γ A B} (c : Ctx R Γ B) op (f : A → Obs Timeline Γ B) ω d n q (o : St Γ A) ls i π {pre s post}
       → pickL i [] ls ≡ just (pre , s , post) → downs (suc i ∷ π) c (flatS op f ω d n q o ls) ≡ downs π (inLanes op f ω d n q o pre post c) s
  lane c op f ω d n q o ls zero    π e with pickL zero [] ls
  lane c op f ω d n q o ls zero    π refl | just _ = refl
  lane c op f ω d n q o ls (suc i) π e with pickL (suc i) [] ls
  lane c op f ω d n q o ls (suc i) π refl | just _ = refl

  downs-++ : ∀ {R Γ A} (c : Ctx R Γ A) s π → downs (dirs c ++ π) top (plug c s) ≡ downs π c s
  downs-++ top s π = refl
  downs-++ (inMap f c)                       s π rewrite ++-assoc (dirs c) [ 0 ] π = downs-++ c (mapS f s) (0 ∷ π)
  downs-++ (inScan f z c)                    s π rewrite ++-assoc (dirs c) [ 0 ] π = downs-++ c (scanS f z s) (0 ∷ π)
  downs-++ (inCut l a c)                     s π rewrite ++-assoc (dirs c) [ 0 ] π = downs-++ c (cutS l a s) (0 ∷ π)
  downs-++ (inLn b c)                        s π rewrite ++-assoc (dirs c) [ 0 ] π = downs-++ c (lnS b s) (0 ∷ π)
  downs-++ (inTake i q w c)                  s π rewrite ++-assoc (dirs c) [ 0 ] π = downs-++ c (takeS i q w s) (0 ∷ π)
  downs-++ (inOuter op f ω d n q ls c)       s π rewrite ++-assoc (dirs c) [ 0 ] π = downs-++ c (flatS op f ω d n q s ls) (0 ∷ π)
  downs-++ (inLanes op f ω d n q o pre post c) s π
    rewrite ++-assoc (dirs c) [ suc (length pre) ] π =
      trans (downs-++ c (flatS op f ω d n q o (pre ʳ++ s ∷ post)) (suc (length pre) ∷ π))
            (lane c op f ω d n q o (pre ʳ++ s ∷ post) (length pre) π
              (trans (cong (λ i → pickL i [] (pre ʳ++ s ∷ post)) (sym (+-identityʳ (length pre)))) (pick pre (s ∷ post) 0)))
  downs-++ (inSrc k b c)                     s π rewrite ++-assoc (dirs c) [ 0 ] π = downs-++ c (connS k s b) (0 ∷ π)
  downs-++ (inBody k o c)                    s π rewrite ++-assoc (dirs c) [ 1 ] π = downs-++ c (connS k o s) (1 ∷ π)

downs-dirs : ∀ {R Γ A} (c : Ctx R Γ A) s → downs (dirs c) top (plug c s) ≡ just (Γ , A , c , s)
downs-dirs c s = trans (cong (λ π → downs π top (plug c s)) (sym (++-identityʳ (dirs c)))) (downs-++ c s [])

------------------------------------------------------------------------
-- The found mark

-- What is asked of every mark and tape, asked of a mark a node owns.
own-owed : ∀ {M : Key → Set} {T : ∀ {A} → Tape A → Set} {Γ A} {s : St Γ A} {m κ} → Marked s m → (m , κ) ∈ Machine.own s → Owed M T s
         → M κ ⊎ (m ≡ leafM × (Σ Set λ B → Σ (Tape B) λ l → T l × due l ≡ just κ))
own-owed (ofK i p [])           (here refl) h       = inj₁ h
own-owed (ofK i p (_ ∷ _))      (here refl) h       = inj₁ h
own-owed (attK l p s)           (here refl) (h , _) = inj₁ h
own-owed (joinK j g x q e ib)   (here refl) (h , _) = inj₁ h
own-owed (stopK i q r s)        (here refl) (h , _) = inj₁ h
own-owed (cutK i q r s)         (here refl) (h , _) = inj₁ h
own-owed (conK k o b _ _) mi ((h₁ , h₂ , h₃) , _) with own-cls k {o} {b} mi
... | ob e rewrite e = inj₁ h₁
... | os e rewrite e = inj₁ h₂
... | oo e rewrite e = inj₁ h₃
own-owed (leafK b l) mi h with due l in e
own-owed (leafK b l) (here refl) h | just _ = inj₂ (refl , _ , l , h , e)

-- No key owed earlier than a bound: of every mark and every tape.
Since : Key → Key → Set
Since h κ = κ <ᴷ h ≡ false

Sinceᵀ : Key → ∀ {A} → Tape A → Set
Sinceᵀ h l = ∀ {κ} → due l ≡ just κ → κ <ᴷ h ≡ false

lo-owed : ∀ {R} (t : St [] R) {h} → StOK t → Lo t h → Owed (Since h) (Sinceᵀ h) t
lo-owed t {h} ok lo = Bound.seek-owed due peek (Since h) (Sinceᵀ h) (λ l f → f) top t ok bound
  where
    bound : ∀ {κ} → Below (keyOf (Machine.seek top t)) κ → κ <ᴷ h ≡ false
    bound b with Machine.seek top t | seek-owned top t
    bound {κ} b | just (found (_ , _ , c , s) m κ′ , _ , _) | o-just mk mi pe refl =
      ≮ᴷ-trans κ κ′ h b (lo (subst (λ z → KeyIn z κ′) pe (plug-in c (k-own mi))))

------------------------------------------------------------------------
-- The loop's search, no tape keyed

-- No tape is the machine's to play.
none : Due
none _ = nothing

mute : Peek
mute _ = nothing

module P = O.Engine Timeline Tape none mute

-- Past a bound: no earlier than the key, or, under none, never.
Past : Maybe Key → Key → Set
Past = Below

-- The marks owed are no earlier than the next the loop would run.
next-owed : ∀ {R} (t : St [] R) → StOK t → Owed (Past (mapᴹ Found.key (P.search top t))) (λ _ → ⊤) t
next-owed t ok = Bound.seek-owed none mute (Past (mapᴹ Found.key (P.search top t))) (λ _ → ⊤) (λ _ _ → tt) top t ok
  (raced (Agree.seek-same none mute none mute (λ _ → ⊤) never top t (anything (λ _ → (λ ()) , λ ()) t)))
  where
    -- raced by its own key
    raced : ∀ {x} → Agree.Same none mute none mute (λ _ → ⊤) never x x → ∀ {κ} → Below (keyOf x) κ → Past (mapᴹ Found.key (mapᴹ proj₁ x)) κ
    raced {just _} (Agree.low _ (e , _))      {κ} b = subst (λ z → κ <ᴷ z ≡ false) (sym e) b
    raced {just _} (Agree.high (_ , e , _) _) {κ} b = subst (λ z → κ <ᴷ z ≡ false) (sym e) b

-- The mark the loop finds is one the tree owes.
found-in : ∀ {R} (t : St [] R) {M fo} → Owed M (λ _ → ⊤) t → P.search top t ≡ just fo → M (Found.key fo)
found-in t {M} h = go (Agree.seek-same none mute none mute M never top t (both (λ m _ → m) (λ _ _ → (λ ()) , λ ()) t h h))
  where
    go : ∀ {x fo} → Agree.Same none mute none mute M never x x → mapᴹ proj₁ x ≡ just fo → M (Found.key fo)
    go {just _} (Agree.low _ (e , m))      refl = subst M (sym e) m
    go {just _} (Agree.high (_ , e , m) _) refl = subst M (sym e) m

-- WITH EVERY TAPE'S KEY PAST THE MARK THE LOOP FINDS, BOTH FIND IT.
agree : ∀ {R} (t : St [] R) {fo} → Owed (λ _ → ⊤) (λ l → ∀ {κ} → due l ≡ just κ → Found.key fo <ᴷ κ ≡ true) t
      → P.search top t ≡ just fo → Machine.search top t ≡ just fo
agree t {fo} h = go (Agree.seek-same none mute due peek (λ _ → ⊤) (Found.key fo) top t (both (λ _ _ → tt) (λ f _ → (λ ()) , λ {κ} d → f {κ} d , tt) t h h))
  where
    go : ∀ {x y} → Agree.Same none mute due peek (λ _ → ⊤) (Found.key fo) x y → mapᴹ proj₁ x ≡ just fo → mapᴹ proj₁ y ≡ just fo
    go (Agree.low _ _) refl = refl
    go {just _} (Agree.high (lt , e , _) _) refl = ⊥-elim (clash lt (subst (λ z → Found.key fo <ᴷ z ≡ false) e (<ᴷ-irrefl (Found.key fo))))
