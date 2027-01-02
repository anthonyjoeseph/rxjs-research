{-# OPTIONS --safe --guardedness #-}

-- A SEARCH READ.  What a search finds sits in the tree searched; and where
-- two kinds of leaf are due alike, the tree over the one and its reading
-- over the other are searched alike: the same mark, at the same key, at
-- the hole read (`search-is`).
module operation.Searches where

open import Data.Bool using (Bool; true; false; not; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_; [_]; _++_; _ʳ++_; length; null)
open import Data.List.Relation.Unary.All using (All) renaming ([] to []ᴬ; _∷_ to _∷ᴬ_)
open import Data.List.Relation.Unary.All.Properties using () renaming (++⁻ˡ to all-++ˡ; ++⁻ʳ to all-++ʳ)
open import Data.Maybe using (Maybe; just; nothing) renaming (map to mapᴹ)
open import Data.Nat using (ℕ; suc; pred; _≡ᵇ_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Level using (Lift; lift) renaming (suc to lsuc; zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos)
open import operation.Key using (Key; _<ᴷ_)
import operation.Observable as O
open import operation.Leaves using (module Steady)
import operation.Places as Places

------------------------------------------------------------------------
-- What is found is in the tree

module Within (C : Set → Set₁) (L : Set → Set) (due : ∀ {A} → L A → Maybe Key) (peek : ∀ {A} → L A → Maybe (Maybe A)) where
  open O.Engine C L due peek
  open Places C L using (places; everyK; Kept; cold; node; begin-keeps; rise-keeps; run-keeps)

  private
    In : ∀ {R A} → St [] R → Maybe (Cand R A) → Set₁
    In t nothing                                 = Lift (lsuc lzero) ⊤
    In t (just (found (_ , _ , c , s) _ _ , _ )) = plug c s ≡ t

    first-in : ∀ {R A} {t : St [] R} (x y : Maybe (Cand R A)) → In t x → In t y → In t (first x y)
    first-in nothing            y                   hx hy = hy
    first-in (just _)           nothing             hx hy = hx
    first-in (just (_ , h , _)) (just (_ , h′ , _)) hx hy with h′ <ᴷ h
    ... | true  = hy
    ... | false = hx

    retag-in : ∀ {R A B} {t : St [] R} {g : Key → Out A → Key × Out B} (x : Maybe (Cand R A)) → In t x → In t (retag g x)
    retag-in nothing  h = _
    retag-in (just _) h = h

    race-in : ∀ {R A B} {t : St [] R} d n (q : List A) (x : Maybe (Cand R A)) (y : Maybe (Cand R B)) → In t x → In t y → In t (raceT d n q x y)
    race-in d n q nothing            nothing            hx hy = _
    race-in d n q nothing            (just _)           hx hy = hy
    race-in d n q (just _)           nothing            hx hy = hx
    race-in d n q (just (_ , h , _)) (just (_ , k , _)) hx hy with h <ᴷ k
    ... | true  = hx
    ... | false = hy

    source-in : ∀ {R A B} {t : St [] R} (x : Maybe (Cand R A)) (y : Maybe (Cand R B)) → In t x → In t y → In t (sourceT x y)
    source-in nothing            y                  hx hy = hy
    source-in (just _)           nothing            hx hy = hx
    source-in (just (_ , h , _)) (just (_ , k , _)) hx hy with h <ᴷ k
    ... | true  = hx
    ... | false = hy

    own-in : ∀ {R Γ A} (c : Ctx R Γ A) s ms → In (plug c s) (ownBest c s ms)
    own-in c s []       = _
    own-in c s (_ ∷ ms) = first-in (just _) (ownBest c s ms) refl (own-in c s ms)

    mutual
      seek-in : ∀ {R Γ A} (c : Ctx R Γ A) s → In (plug c s) (seek c s)
      seek-in c s = first-in (ownBest c s (own s)) (kids c s) (own-in c s (own s)) (kids-in c s)

      kids-in : ∀ {R Γ A} (c : Ctx R Γ A) s → In (plug c s) (kids c s)
      kids-in c (mapS f s)                = retag-in (seek (inMap f c) s) (seek-in (inMap f c) s)
      kids-in c (scanS f z s)             = retag-in (seek (inScan f z c) s) (seek-in (inScan f z c) s)
      kids-in c (cutS l a s)              = retag-in (seek (inCut l a c) s) (seek-in (inCut l a c) s)
      kids-in c (lnS b s)                 = seek-in (inLn b c) s
      kids-in c (takeS i q w s)           = retag-in (seek (inTake i q w c) s) (seek-in (inTake i q w c) s)
      kids-in c (flatS op f ω d n q o ls) = race-in d n q (seek (inOuter op f ω d n q ls c) o) (lanes c op f ω d n q o [] ls)
                                              (seek-in (inOuter op f ω d n q ls c) o) (lanes-in c op f ω d n q o [] ls)
      kids-in c (connS k o b)             = source-in (seek (inSrc k b c) o) (seek (inBody k o c) b) (seek-in (inSrc k b c) o) (seek-in (inBody k o c) b)
      kids-in c (pend _ _)                = _
      kids-in c (coldS _ _)               = _
      kids-in c (ofS _ _ _)               = _
      kids-in c doneS                     = _
      kids-in c (joinS _ _ _ _)           = _

      lanes-in : ∀ {R Γ A B} (c : Ctx R Γ B) op (f : A → Obs C Γ B) ω d n q o pre ls
               → In (plug c (flatS op f ω d n q o (pre ʳ++ ls))) (lanes c op f ω d n q o pre ls)
      lanes-in c op f ω d n q o pre []         = _
      lanes-in c op f ω d n q o pre (s ∷ post) =
        first-in (retag (cutT (alive s)) (seek (inLanes op f ω d n q o pre post c) s)) (lanes c op f ω d n q o (s ∷ pre) post)
          (retag-in (seek (inLanes op f ω d n q o pre post c) s) (seek-in (inLanes op f ω d n q o pre post c) s)) (lanes-in c op f ω d n q o (s ∷ pre) post)

  search-in : ∀ {R} (t : St [] R) {Γ A c s m κ} → search top t ≡ just (found (Γ , A , c , s) m κ) → plug c s ≡ t
  search-in t e with seek top t | seek-in top t
  search-in t refl | just _ | h = h

  -- What a step does to the colds: one begun, or none moved.
  data Did {R} (k : Conf R) : Stepped R → Set₁ where
    cold : ∀ {Γ A} {c : Ctx R Γ A} {x p q} → k ≡ ⟨ c , pend (Tree.cold x) p , subscribing , q ⟩ → Did k (starting x p λ l → ⟨ c , coldS true l , absorbed , p ⟩)
    node : ∀ {st} → Kept (everyK k) st → Did k st

  step-keeps : ∀ {R} (k : Conf R) → Did k (step k)
  step-keeps ⟨ c , s , rising e , p ⟩ = node (rise-keeps c s e p)
  step-keeps ⟨ c , s , absorbed , p ⟩ with search top (plug c s) in fd
  ... | just (found (_ , _ , c′ , s′) m k) = node (subst (λ t → Kept (places [] t) (run c′ s′ m p)) (search-in (plug c s) fd) (run-keeps c′ s′ m p))
  ... | nothing                            = node _
  step-keeps ⟨ c , pend o q , subscribing , p ⟩ with begin-keeps c o q
  ... | cold x = cold refl
  ... | node h = node h
  step-keeps ⟨ c , coldS b l , subscribing , p ⟩ = node refl
  step-keeps ⟨ c , ofS i r xs , subscribing , p ⟩ = node refl
  step-keeps ⟨ c , doneS , subscribing , p ⟩ = node refl
  step-keeps ⟨ c , mapS f s , subscribing , p ⟩ = node refl
  step-keeps ⟨ c , scanS f z s , subscribing , p ⟩ = node refl
  step-keeps ⟨ c , cutS l a s , subscribing , p ⟩ = node refl
  step-keeps ⟨ c , lnS b s , subscribing , p ⟩ = node refl
  step-keeps ⟨ c , takeS i q w s , subscribing , p ⟩ = node refl
  step-keeps ⟨ c , flatS op f ω δ n q o ls , subscribing , p ⟩ = node refl
  step-keeps ⟨ c , connS k o b , subscribing , p ⟩ = node refl
  step-keeps ⟨ c , joinS j g x ib , subscribing , p ⟩ = node refl

------------------------------------------------------------------------
-- Two kinds of leaf searched alike

module Alike (C : Set → Set₁) {L L′ : Set → Set} (v : ∀ {A} → L A → L′ A)
             (d : ∀ {A} → L A → Maybe Key) (pk : ∀ {A} → L A → Maybe (Maybe A))
             (d′ : ∀ {A} → L′ A → Maybe Key) (pk′ : ∀ {A} → L′ A → Maybe (Maybe A)) where
  open Steady C {L} {L′} (λ {A} → v {A})
  open Places C L using (Place; places; placesL)
  private
    module E  = O.Engine C L (λ {A} → d {A}) (λ {A} → pk {A})
    module E′ = O.Engine C L′ (λ {A} → d′ {A}) (λ {A} → pk′ {A})
  open E using (⟨_,_,_,_⟩; rising; subscribing; absorbed; pend; coldS; ofS; doneS; mapS; scanS; cutS; lnS; takeS; flatS; connS; joinS;
                top; inMap; inScan; inCut; inLn; inTake; inOuter; inLanes; inSrc; inBody;
                CS; attAt; attached; free; cpAt; cutAt; overAt; nx; cp; still; shows; Out; Cand; Found; found;
                Mark; ofM; attM; bodyM; srcAttM; owedM; cpM; cutM; joinM; leafM)

  -- A leaf due alike, and showing alike when it is.
  Hears : Place → Set
  Hears (_ , _ , l) = d′ (v l) ≡ d l × (∀ {κ} → d l ≡ just κ → pk′ (v l) ≡ pk l)

  private
    cand : ∀ {R A} → Cand R A → E′.Cand R A
    cand (found f m κ , h , o) = E′.found (focus f) m κ , h , o

    cands : ∀ {R A} → Maybe (Cand R A) → Maybe (E′.Cand R A)
    cands = mapᴹ cand

    first-is : ∀ {R A} (x y : Maybe (Cand R A)) → E′.first (cands x) (cands y) ≡ cands (E.first x y)
    first-is nothing            y                   = refl
    first-is (just _)           nothing             = refl
    first-is (just (_ , h , _)) (just (_ , h′ , _)) with h′ <ᴷ h
    ... | true  = refl
    ... | false = refl

    retag-is : ∀ {R A B} {t t′ : Key → Out A → Key × Out B} → (∀ h o → t′ h o ≡ t h o) → ∀ (x : Maybe (Cand R A)) → E′.retag t′ (cands x) ≡ cands (E.retag t x)
    retag-is e nothing            = refl
    retag-is e (just (_ , h , o)) = cong (λ z → just (_ , z)) (e h o)

    mapT-is : ∀ {A B} (f : A → B) h o → E′.mapT f h o ≡ E.mapT f h o
    mapT-is f h still     = refl
    mapT-is f h (shows _) = refl

    scanT-is : ∀ {A B} (f : B → A → B) z h o → E′.scanT f z h o ≡ E.scanT f z h o
    scanT-is f z h still          = refl
    scanT-is f z h (shows (nx _)) = refl
    scanT-is f z h (shows cp)     = refl

    takeT-is : ∀ {A} i (q : A → Bool) w h o → E′.takeT i q w h o ≡ E.takeT i q w h o
    takeT-is i q free       h still          = refl
    takeT-is i q free       h (shows (nx _)) = refl
    takeT-is i q free       h (shows cp)     = refl
    takeT-is i q (cpAt _)   h o              = refl
    takeT-is i q (cutAt _)  h o              = refl
    takeT-is i q (overAt _) h o              = refl

    outerT-is : ∀ {A B : Set} n (q : List A) h o → E′.outerT {A} {B} n q h o ≡ E.outerT n q h o
    outerT-is n q h still          = refl
    outerT-is n q h (shows (nx _)) = refl
    outerT-is n q h (shows cp)     = refl

    laneT-is : ∀ {A B : Set} δ n (q : List A) h o → E′.laneT {A} {B} δ n q h o ≡ E.laneT δ n q h o
    laneT-is δ n []      h still          = refl
    laneT-is δ n []      h (shows (nx _)) = refl
    laneT-is δ n []      h (shows cp)     = refl
    laneT-is δ n (_ ∷ _) h still          = refl
    laneT-is δ n (_ ∷ _) h (shows (nx _)) = refl
    laneT-is δ n (_ ∷ _) h (shows cp)     = refl

    race-is : ∀ {R A B} δ n (q : List A) (x : Maybe (Cand R A)) (y : Maybe (Cand R B)) → E′.raceT δ n q (cands x) (cands y) ≡ cands (E.raceT δ n q x y)
    race-is δ n q nothing            nothing            = refl
    race-is δ n q nothing            (just (_ , k , o)) = cong (λ z → just (_ , z)) (laneT-is δ n q k o)
    race-is δ n q (just (_ , h , o)) nothing            = cong (λ z → just (_ , z)) (outerT-is n q h o)
    race-is δ n q (just (_ , h , o)) (just (_ , k , p)) with h <ᴷ k
    ... | true  = cong (λ z → just (_ , z)) (outerT-is n q h o)
    ... | false = cong (λ z → just (_ , z)) (laneT-is δ n q k p)

    source-is : ∀ {R A B} (x : Maybe (Cand R A)) (y : Maybe (Cand R B)) → E′.sourceT (cands x) (cands y) ≡ cands (E.sourceT x y)
    source-is nothing            y                  = refl
    source-is (just _)           nothing            = refl
    source-is (just (_ , h , _)) (just (_ , k , _)) with h <ᴷ k
    ... | true  = refl
    ... | false = refl

    ----------------------------------------------------------------------
    -- A node's own marks

    out-of : ∀ {R Γ A} (c : E.Ctx R Γ A) s m → (∀ {b l} → s ≡ coldS b l → pk′ (v l) ≡ pk l) → E′.outOf (ctx c) (st s) m ≡ E.outOf c s m
    out-of c (ofS i p xs) ofM h with E′.closed (ctx c) | E.closed c | closed-is c | xs
    ... | _ | true  | refl | _     = refl
    ... | _ | false | refl | []    = refl
    ... | _ | false | refl | _ ∷ _ = refl
    out-of c (takeS i q (cpAt p) s) cpM h rewrite closed-is c = refl
    out-of c (joinS j g x ((_ , e) ∷ ib)) joinM h rewrite closed-is c = refl
    out-of c (coldS b l) leafM h with pk′ (v l) | pk l | h refl
    ... | _ | just nothing  | refl = cong (λ x → if b ∧ not x then shows cp else still) (closed-is c)
    ... | _ | just (just a) | refl = cong (λ x → if b ∧ not x then shows (nx a) else still) (closed-is c)
    ... | _ | nothing       | refl = refl
    -- no other mark shows anything
    out-of c (pend o q) m h = refl
    out-of c (doneS) m h = refl
    out-of c (mapS f s) m h = refl
    out-of c (scanS f z s) m h = refl
    out-of c (cutS l a s) m h = refl
    out-of c (lnS b s) m h = refl
    out-of c (takeS i q free s) m h = refl
    out-of c (takeS i q (cutAt p) s) m h = refl
    out-of c (takeS i q (overAt p) s) m h = refl
    out-of c (flatS op f ω δ n q o ls) m h = refl
    out-of c (connS k o b) m h = refl
    out-of c (joinS j g x []) m h = refl
    out-of c (coldS b l) ofM h = refl
    out-of c (coldS b l) attM h = refl
    out-of c (coldS b l) bodyM h = refl
    out-of c (coldS b l) srcAttM h = refl
    out-of c (coldS b l) owedM h = refl
    out-of c (coldS b l) cpM h = refl
    out-of c (coldS b l) cutM h = refl
    out-of c (coldS b l) joinM h = refl
    out-of c (ofS i p xs) attM h = refl
    out-of c (ofS i p xs) bodyM h = refl
    out-of c (ofS i p xs) srcAttM h = refl
    out-of c (ofS i p xs) owedM h = refl
    out-of c (ofS i p xs) cpM h = refl
    out-of c (ofS i p xs) cutM h = refl
    out-of c (ofS i p xs) joinM h = refl
    out-of c (ofS i p xs) leafM h = refl
    out-of c (takeS i q (cpAt p) s) ofM h = refl
    out-of c (takeS i q (cpAt p) s) attM h = refl
    out-of c (takeS i q (cpAt p) s) bodyM h = refl
    out-of c (takeS i q (cpAt p) s) srcAttM h = refl
    out-of c (takeS i q (cpAt p) s) owedM h = refl
    out-of c (takeS i q (cpAt p) s) cutM h = refl
    out-of c (takeS i q (cpAt p) s) joinM h = refl
    out-of c (takeS i q (cpAt p) s) leafM h = refl
    out-of c (joinS j g x ((_ , _) ∷ ib)) ofM h = refl
    out-of c (joinS j g x ((_ , _) ∷ ib)) attM h = refl
    out-of c (joinS j g x ((_ , _) ∷ ib)) bodyM h = refl
    out-of c (joinS j g x ((_ , _) ∷ ib)) srcAttM h = refl
    out-of c (joinS j g x ((_ , _) ∷ ib)) owedM h = refl
    out-of c (joinS j g x ((_ , _) ∷ ib)) cpM h = refl
    out-of c (joinS j g x ((_ , _) ∷ ib)) cutM h = refl
    out-of c (joinS j g x ((_ , _) ∷ ib)) leafM h = refl

    own-is : ∀ {Γ A π} (s : E.St Γ A) → All Hears (places π s) → E′.own (st s) ≡ E.own s
    own-is (coldS b l) ((e , _) ∷ᴬ _) with d′ (v l) | d l
    own-is (coldS b l) ((refl , _) ∷ᴬ _) | just _  | just _  = refl
    own-is (coldS b l) ((refl , _) ∷ᴬ _) | nothing | nothing = refl
    own-is (pend o q)                 h = refl
    own-is (ofS i p [])               h = refl
    own-is (ofS i p (_ ∷ _))          h = refl
    own-is doneS                      h = refl
    own-is (mapS f s)                 h = refl
    own-is (scanS f z s)              h = refl
    own-is (cutS l attached s)        h = refl
    own-is (cutS l (attAt p) s)       h = refl
    own-is (lnS b s)                  h = refl
    own-is (takeS i q free s)         h = refl
    own-is (takeS i q (cpAt p) s)     h = refl
    own-is (takeS i q (cutAt p) s)    h = refl
    own-is (takeS i q (overAt p) s)   h = refl
    own-is (flatS op f ω δ n q o ls)  h = refl
    own-is (connS k o b)              h with CS.bodyAt k | CS.attSrc k | CS.owedAt k
    ... | just _  | just _  | just _  = refl
    ... | just _  | just _  | nothing = refl
    ... | just _  | nothing | just _  = refl
    ... | just _  | nothing | nothing = refl
    ... | nothing | just _  | just _  = refl
    ... | nothing | just _  | nothing = refl
    ... | nothing | nothing | just _  = refl
    ... | nothing | nothing | nothing = refl
    own-is (joinS j g x [])           h = refl
    own-is (joinS j g x ((_ , _) ∷ _)) h = refl

    best-is : ∀ {R Γ A} (c : E.Ctx R Γ A) s ms → (∀ {b l} → s ≡ coldS b l → ms ≡ [] ⊎ pk′ (v l) ≡ pk l)
            → E′.ownBest (ctx c) (st s) ms ≡ cands (E.ownBest c s ms)
    best-is c s []             h = refl
    best-is c s ((m , k) ∷ ms) h =
      trans (cong₂ (λ o x → E′.first (just (E′.found (focus (_ , _ , c , s)) m k , k , o)) x) (out-of c s m mine) (best-is c s ms (λ e → inj₂ (mine e))))
            (first-is (just (found (_ , _ , c , s) m k , k , E.outOf c s m)) (E.ownBest c s ms))
      where
        mine : ∀ {b l} → s ≡ coldS b l → pk′ (v l) ≡ pk l
        mine e with h e
        ... | inj₂ p = p

    -- A leaf with no key has no mark to show.
    shown : ∀ {Γ A π} (s : E.St Γ A) → All Hears (places π s) → ∀ {b l} → s ≡ coldS b l → E.own s ≡ [] ⊎ pk′ (v l) ≡ pk l
    shown (coldS b l) ((_ , h) ∷ᴬ _) refl with d l
    ... | just _  = inj₂ (h refl)
    ... | nothing = inj₁ refl

    mutual
      seek-is : ∀ {R Γ A π} (c : E.Ctx R Γ A) s → All Hears (places π s) → E′.seek (ctx c) (st s) ≡ cands (E.seek c s)
      seek-is c s h =
        trans (cong₂ E′.first (trans (cong (E′.ownBest (ctx c) (st s)) (own-is s h)) (best-is c s (E.own s) (shown s h))) (kids-is c s h))
              (first-is (E.ownBest c s (E.own s)) (E.kids c s))

      kids-is : ∀ {R Γ A π} (c : E.Ctx R Γ A) s → All Hears (places π s) → E′.kids (ctx c) (st s) ≡ cands (E.kids c s)
      kids-is c (mapS f s)      h = trans (cong (E′.retag _) (seek-is (inMap f c) s h)) (retag-is (mapT-is f) (E.seek (inMap f c) s))
      kids-is c (scanS f z s)   h = trans (cong (E′.retag _) (seek-is (inScan f z c) s h)) (retag-is (scanT-is f z) (E.seek (inScan f z c) s))
      kids-is c (cutS l a s)    h = trans (cong (E′.retag _) (seek-is (inCut l a c) s h)) (retag-is (λ _ _ → refl) (E.seek (inCut l a c) s))
      kids-is c (lnS b s)       h = seek-is (inLn b c) s h
      kids-is c (takeS i q w s) h = trans (cong (E′.retag _) (seek-is (inTake i q w c) s h)) (retag-is (takeT-is i q w) (E.seek (inTake i q w c) s))
      kids-is {π = π} c (flatS op f ω δ n q o ls) h =
        trans (cong₂ (E′.raceT δ n q) (seek-is (inOuter op f ω δ n q ls c) o (all-++ˡ (places (π ++ [ 0 ]) o) h))
                                      (lanes-is c op f ω δ n q o [] ls (all-++ʳ (places (π ++ [ 0 ]) o) h)))
              (race-is δ n q (E.seek (inOuter op f ω δ n q ls c) o) (E.lanes c op f ω δ n q o [] ls))
      kids-is {π = π} c (connS k o b) h =
        trans (cong₂ E′.sourceT (seek-is (inSrc k b c) o (all-++ˡ (places (π ++ [ 0 ]) o) h)) (seek-is (inBody k o c) b (all-++ʳ (places (π ++ [ 0 ]) o) h)))
              (source-is (E.seek (inSrc k b c) o) (E.seek (inBody k o c) b))
      kids-is c (pend _ _)      h = refl
      kids-is c (coldS _ _)     h = refl
      kids-is c (ofS _ _ _)     h = refl
      kids-is c doneS           h = refl
      kids-is c (joinS _ _ _ _) h = refl

      lanes-is : ∀ {R Γ A B π i} (c : E.Ctx R Γ B) op (f : A → Obs C Γ B) ω δ n q (o : E.St Γ A) pre ls → All Hears (placesL π i ls)
               → E′.lanes (ctx c) op f ω δ n q (st o) (sts pre) (sts ls) ≡ cands (E.lanes c op f ω δ n q o pre ls)
      lanes-is c op f ω δ n q o pre []         h = refl
      lanes-is {π = π} {i} c op f ω δ n q o pre (s ∷ post) h =
        trans (cong₂ E′.first
                (trans (cong₂ (λ a x → E′.retag (E′.cutT a) x) (alive-is s) (seek-is (inLanes op f ω δ n q o pre post c) s (all-++ˡ (places (π ++ [ i ]) s) h)))
                       (retag-is (λ _ _ → refl) (E.seek (inLanes op f ω δ n q o pre post c) s)))
                (lanes-is c op f ω δ n q o (s ∷ pre) post (all-++ʳ (places (π ++ [ i ]) s) h)))
              (first-is (E.retag (E.cutT (E.alive s)) (E.seek (inLanes op f ω δ n q o pre post c) s)) (E.lanes c op f ω δ n q o (s ∷ pre) post))

  -- A find, read.
  seen : ∀ {R} → Found R → E′.Found R
  seen (found f m κ) = E′.found (focus f) m κ

  -- The leaves of a run heard alike.
  Heard : ∀ {R} → E.Conf R → Set₁
  Heard ⟨ c , s , _ , _ ⟩ = All Hears (places [] (E.plug c s))

  search-is : ∀ {R Γ A} (c : E.Ctx R Γ A) s → All Hears (places [] (E.plug c s))
            → E′.search E′.top (E′.plug (ctx c) (st s)) ≡ mapᴹ seen (E.search top (E.plug c s))
  search-is c s h = trans (cong (λ t → E′.search E′.top t) (plug-is c s)) (trans (cong (mapᴹ proj₁) (seek-is top (E.plug c s) h)) (fst (E.seek top (E.plug c s))))
    where
      fst : ∀ {R A} (x : Maybe (Cand R A)) → mapᴹ proj₁ (cands x) ≡ mapᴹ seen (mapᴹ proj₁ x)
      fst nothing  = refl
      fst (just _) = refl

  next-is : ∀ {R} (k : E.Conf R) → Heard k → E′.next (conf k) ≡ E.next k
  next-is ⟨ c , s , m , p ⟩ h with E′.search E′.top (E′.plug (ctx c) (st s)) | E.search top (E.plug c s) | search-is c s h
  ... | _ | just _  | refl = refl
  ... | _ | nothing | refl = refl

  ready-is : ∀ {R} (k : E.Conf R) → Heard k → E′.ready (conf k) ≡ E.ready k
  ready-is ⟨ c , s , m , p ⟩ h with E′.search E′.top (E′.plug (ctx c) (st s)) | E.search top (E.plug c s) | search-is c s h
  ... | _ | nothing | refl = refl
  ... | _ | just (found (_ , _ , c′ , _) leafM k)   | refl = cong (λ π → just (π , k)) (dirs-is c′)
  ... | _ | just (found _ ofM _) | refl = refl
  ... | _ | just (found _ attM _) | refl = refl
  ... | _ | just (found _ bodyM _) | refl = refl
  ... | _ | just (found _ srcAttM _) | refl = refl
  ... | _ | just (found _ owedM _) | refl = refl
  ... | _ | just (found _ cpM _) | refl = refl
  ... | _ | just (found _ cutM _) | refl = refl
  ... | _ | just (found _ joinM _) | refl = refl

  step-is : ∀ {R} (k : E.Conf R) → Heard k → Like (E′.step (conf k)) (E.step k)
  step-is ⟨ c , s , rising e , p ⟩ h = rise-is c s e p
  step-is ⟨ c , s , absorbed , p ⟩ h with E′.search E′.top (E′.plug (ctx c) (st s)) | E.search top (E.plug c s) | search-is c s h
  ... | _ | just (found (_ , _ , c′ , s′) m k) | refl = run-is c′ s′ m p
  ... | _ | nothing                            | refl = quiet
  step-is ⟨ c , pend o q , subscribing , p ⟩ h = begin-is c o q
  step-is ⟨ c , coldS b l , subscribing , p ⟩ h = moved
  step-is ⟨ c , ofS i r xs , subscribing , p ⟩ h = moved
  step-is ⟨ c , doneS , subscribing , p ⟩ h = moved
  step-is ⟨ c , mapS f s , subscribing , p ⟩ h = moved
  step-is ⟨ c , scanS f z s , subscribing , p ⟩ h = moved
  step-is ⟨ c , cutS l a s , subscribing , p ⟩ h = moved
  step-is ⟨ c , lnS b s , subscribing , p ⟩ h = moved
  step-is ⟨ c , takeS i q w s , subscribing , p ⟩ h = moved
  step-is ⟨ c , flatS op f ω δ n q o ls , subscribing , p ⟩ h = moved
  step-is ⟨ c , connS k o b , subscribing , p ⟩ h = moved
  step-is ⟨ c , joinS j g x ib , subscribing , p ⟩ h = moved
