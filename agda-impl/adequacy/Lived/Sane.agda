{-# OPTIONS --safe --guardedness #-}

-- WHAT HOLDS OF A LIVE RUN'S LEAVES, each where it is in the tree.  Each
-- started cold has a cell of its own, with nothing waiting in it between
-- the loop's calls; its script is in the first frame of a subscription
-- still running (`Level`), and that one's alone, or ahead of the instant.
-- What is told as an instant ends is over once the instant is.
open import operation.driver.Scripted using (Memory; module Scripted)

module adequacy.Lived.Sane (V : Memory) (R : Set) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (map-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_; zipWith) renaming (map to all-map; lookup to all-look)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _<_; _≤_)
open import Data.Nat.Properties using (≤-refl; ≤-reflexive; ≤-trans; <-irrefl)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; ≢-sym)

open import denotation.Events using (Timeline)
open import denotation.Position using (Pos; Instant; instant; _∙_)
open import operation.Key using (after)
open import operation.Live using (Inbox; Leaf; made; told)
open import operation.driver.Pure using (Tape; over)
open import operation.driver.Scripted using (Script)
import operation.Places as Places
open import adequacy.Pushed.Nest using (Local)
open import adequacy.Pushed.Search using (Sinceᵀ)
open import adequacy.Lived.Word using (Stray; Ahead; strayed; ahead; Near; local-near; unnear; Told)

open Memory V using (Mem; at; size; read)
open Scripted V R using (Made; view)
open Places Timeline (Leaf Made) public using (Place; places; everyK)

------------------------------------------------------------------------
-- The leaves

-- A cold's first frame running: its cell, its leaf's path, and where it
-- was subscribed.
record Level : Set₁ where
  constructor level
  field
    {A}  : Set
    cell : Made A
    path : List ℕ
    from : Pos

home : Level → Place
home (level r π p) = π , _ , made r

-- An instant running, or none.
data Phase : Set where
  within  : Instant → Phase
  between : Phase

seen : Mem → (x : Place) → Tape (proj₁ (proj₂ x))
seen m (_ , _ , l) = view m l

ref : Place → Maybe ℕ
ref (_ , _ , made r) = just (at r)
ref (_ , _ , told _) = nothing

Apart : Maybe ℕ → Maybe ℕ → Set
Apart (just a) (just b) = a ≢ b
Apart _        _        = ⊤

data Stands (π : List ℕ) {A} (r : Made A) (t : Tape A) : Phase → List Level → Set₁ where
  first : ∀ {I Lv l} → l ∈ Lv → home l ≡ (π , A , made r) → Local (Level.from l) t → Stands π r t (within I) Lv
  later : ∀ {I Lv} → Ahead I t → Stands π r t (within I) Lv
  alone : ∀ {Lv} → Stray t → Stands π r t between Lv

-- A cell, by what is in it.
record Fits (φ : Phase) (Lv : List Level) (π : List ℕ) {A} (r : Made A) (w : List (Maybe A)) (s : Script A) : Set₁ where
  constructor fits
  field
    empty  : w ≡ [] ⊎ Script.left s ≡ over
    stands : Stands π r (Script.left s) φ Lv

Telling : Phase → ∀ {A} → Tape A → Set
Telling (within I) t = Told I t
Telling between    t = t ≡ over

data Each (φ : Phase) (Lv : List Level) (m : Mem) : Place → Set₁ where
  made : ∀ {π A} {r : Made A} → at r < size m → Fits φ Lv π r (Inbox.waiting (read r m)) (Inbox.own (read r m)) → Each φ Lv m (π , A , made r)
  told : ∀ {π A} {t : Tape A} → Telling φ t → Each φ Lv m (π , A , told t)

record Running (φ : Phase) (m : Mem) (ps : List Place) (l : Level) : Set₁ where
  constructor running
  field
    there′ : home l ∈ ps
    began  : Script.from (Inbox.own (read (Level.cell l) m)) ≡ Level.from l
    inside : ∀ {I} → φ ≡ within I → instant (Level.from l) ≡ I
    only   : All (λ x → Near (Level.from l) (seen m x) → x ≡ home l) ps

record Sane (φ : Phase) (Lv : List Level) (m : Mem) (ps : List Place) : Set₁ where
  constructor sane
  field
    apart  : AllPairs Apart (map ref ps)
    each   : All (Each φ Lv m) ps
    levels : All (Running φ m ps) Lv

------------------------------------------------------------------------
-- Lists

private
  swap : ∀ a b → Apart a b → Apart b a
  swap (just _) (just _) h = ≢-sym h
  swap (just _) nothing  h = tt
  swap nothing  (just _) h = tt
  swap nothing  nothing  h = tt

  all-in : ∀ {P : Place → Set₁} B {A z} → All P (B ++ A) → P z → All P (B ++ z ∷ A)
  all-in []      h        p = p ∷ h
  all-in (_ ∷ B) (x ∷ h)  p = x ∷ all-in B h p

  all-in₀ : ∀ {P : Place → Set} B {A z} → All P (B ++ A) → P z → All P (B ++ z ∷ A)
  all-in₀ []      h        p = p ∷ h
  all-in₀ (_ ∷ B) (x ∷ h)  p = x ∷ all-in₀ B h p

  all-at : ∀ {P : Place → Set₁} B {A z z′} → All P (B ++ z ∷ A) → P z′ → All P (B ++ z′ ∷ A)
  all-at []      (_ ∷ h)  p = p ∷ h
  all-at (_ ∷ B) (x ∷ h)  p = x ∷ all-at B h p

  one-in : ∀ B {A : List Place} {z} → z ∈ B ++ z ∷ A
  one-in []      = here refl
  one-in (_ ∷ B) = there (one-in B)

  in-in : ∀ B {A : List Place} {x z} → x ∈ B ++ A → x ∈ B ++ z ∷ A
  in-in []      i         = there i
  in-in (_ ∷ B) (here e)  = here e
  in-in (_ ∷ B) (there i) = there (in-in B i)

  apart-in : ∀ B {A z} → AllPairs Apart (map ref (B ++ A)) → All (λ y → Apart (ref y) (ref z)) (B ++ A) → AllPairs Apart (map ref (B ++ z ∷ A))
  apart-in []      {A} {z} h       hz = refs A hz ∷ h
    where
      refs : ∀ A → All (λ y → Apart (ref y) (ref z)) A → All (Apart (ref z)) (map ref A)
      refs []      []       = []
      refs (y ∷ A) (x ∷ hz) = swap (ref y) (ref z) x ∷ refs A hz
  apart-in (b ∷ B) {A} {z} (x ∷ h) (y ∷ hz) = more B x ∷ apart-in B h hz
    where
      more : ∀ B → All (Apart (ref b)) (map ref (B ++ A)) → All (Apart (ref b)) (map ref (B ++ z ∷ A))
      more []      h       = y ∷ h
      more (_ ∷ B) (x ∷ h) = x ∷ more B h

-- Of a place, every other's cell is another.
others : ∀ {ps x} → AllPairs Apart (map ref ps) → x ∈ ps → All (λ y → y ≡ x ⊎ Apart (ref x) (ref y)) ps
others {x ∷ ps} (h ∷ _) (here refl) = inj₁ refl ∷ go ps h
  where
    go : ∀ ps → All (Apart (ref x)) (map ref ps) → All (λ y → y ≡ x ⊎ Apart (ref x) (ref y)) ps
    go []       []      = []
    go (_ ∷ ps) (a ∷ h) = inj₂ a ∷ go ps h
others {y ∷ ps} {x} (h ∷ hs) (there i) = inj₂ (swap (ref y) (ref x) (at-in h i)) ∷ others hs i
  where
    at-in : ∀ {ps} → All (Apart (ref y)) (map ref ps) → x ∈ ps → Apart (ref y) (ref x)
    at-in (a ∷ h) (here refl) = a
    at-in (a ∷ h) (there i)   = at-in h i

------------------------------------------------------------------------
-- Memory changed

-- A cell written: every other as it was, this one with its script moved on
-- to `s`.
record Wrote {A} (r : Made A) (s : Script A) (m m′ : Mem) : Set₁ where
  constructor wrote
  field
    sized : size m′ ≡ size m
    else′ : ∀ {B} (r′ : Made B) → at r ≢ at r′ → read r′ m′ ≡ read r′ m
    empty : Inbox.waiting (read r m′) ≡ [] ⊎ Script.left s ≡ over
    own′  : Inbox.own (read r m′) ≡ s

wrote-then : ∀ {A} {r : Made A} {s s′ m m′ m″} → Wrote r s m m′ → Wrote r s′ m′ m″ → Wrote r s′ m m″
wrote-then (wrote z e _ _) (wrote z′ e′ w o) = wrote (trans z′ z) (λ r′ ne → trans (e′ r′ ne) (e r′ ne)) w o

rewrote : ∀ {φ Lv m m′ ps π A} {r : Made A} {s} → Sane φ Lv m ps → (π , A , made r) ∈ ps → Wrote r s m m′
        → Script.from s ≡ Script.from (Inbox.own (read r m)) → (∀ q → Near q (Script.left s) → Near q (Script.left (Inbox.own (read r m))))
        → Stands π r (Script.left s) φ Lv → Sane φ Lv m′ ps
rewrote {φ} {Lv} {m} {m′} {ps} {π} {A} {r} {s} (sane ap ea lv) mem (wrote sz el wa ow) fr nr st = sane ap (zipWith each′ (oth , ea)) (all-map lev lv)
  where
    oth = others ap mem

    each′ : ∀ {y} → (y ≡ (π , A , made r) ⊎ Apart (ref (π , A , made r)) (ref y)) × Each φ Lv m y → Each φ Lv m′ y
    each′ (inj₁ refl , made lt _) = made (subst (at r <_) (sym sz) lt) (subst (Fits φ Lv π r _) (sym ow) (fits wa st))
    each′ (inj₂ ne , made {r = r′} lt h) = made (subst (at r′ <_) (sym sz) lt) (subst (λ b → Fits φ Lv _ r′ (Inbox.waiting b) (Inbox.own b)) (sym (el r′ ne)) h)
    each′ (inj₂ ne , told h) = told h

    near : ∀ {q y} → (y ≡ (π , A , made r) ⊎ Apart (ref (π , A , made r)) (ref y)) → Near q (seen m′ y) → Near q (seen m y)
    near {q} (inj₁ refl) h = nr q (subst (λ s → Near q (Script.left s)) ow h)
    near {q} {_ , _ , made r′} (inj₂ ne) h = subst (λ b → Near q (Script.left (Inbox.own b))) (el r′ ne) h
    near {q} {_ , _ , told _}  (inj₂ ne) h = h

    lev : ∀ {l} → Running φ m ps l → Running φ m′ ps l
    lev {l} (running i b c o) = running i (trans (began {l} (all-look oth i)) b) c (zipWith (λ (x , f) h → f (near {Level.from l} x h)) (oth , o))
      where
        began : ∀ {l} → (home l ≡ (π , A , made r) ⊎ Apart (ref (π , A , made r)) (ref (home l)))
              → Script.from (Inbox.own (read (Level.cell l) m′)) ≡ Script.from (Inbox.own (read (Level.cell l) m))
        began (inj₁ refl)         = trans (cong Script.from ow) fr
        began {level r′ _ _} (inj₂ ne) = cong (λ b → Script.from (Inbox.own b)) (el r′ ne)

-- Memory grown, its cells as they were.
grown : ∀ {φ Lv m m′ ps} → Sane φ Lv m ps → size m ≤ size m′ → (∀ {A} (r : Made A) → at r < size m → read r m′ ≡ read r m) → Sane φ Lv m′ ps
grown {φ} {Lv} {m} {m′} {ps} (sane ap ea lv) le same = sane ap (all-map each′ ea) (all-map lev lv)
  where
    each′ : ∀ {y} → Each φ Lv m y → Each φ Lv m′ y
    each′ (made {r = r} lt h) = made (≤-trans lt le) (subst (λ b → Fits φ Lv _ r (Inbox.waiting b) (Inbox.own b)) (sym (same r lt)) h)
    each′ (told h)            = told h

    near : ∀ {q y} → Each φ Lv m y → Near q (seen m′ y) → Near q (seen m y)
    near {q} (made {r = r} lt _) h = subst (λ b → Near q (Script.left (Inbox.own b))) (same r lt) h
    near     (told _)            h = h

    sized : ∀ l → home l ∈ ps → at (Level.cell l) < size m
    sized l i with all-look ea i
    ... | made lt _ = lt

    lev : ∀ {l} → Running φ m ps l → Running φ m′ ps l
    lev {l} (running i b c o) = running i (trans (cong (λ b → Script.from (Inbox.own b)) (same (Level.cell l) (sized l i))) b) c
                                        (zipWith (λ (x , f) h → f (near {Level.from l} x h)) (ea , o))

------------------------------------------------------------------------
-- A leaf more

private
  add : ∀ {φ Lv m} l → ∀ {y} → Each φ Lv m y → Each φ (l ∷ Lv) m y
  add l (told h)                            = told h
  add l (made lt (fits w (first i e lc)))   = made lt (fits w (first (there i) e lc))
  add l (made lt (fits w (later a)))        = made lt (fits w (later a))
  add l (made lt (fits w (alone a)))        = made lt (fits w (alone a))

  widen : ∀ {φ m l z} B {A} → (Near (Level.from l) (seen m z) → ⊥) → Running φ m (B ++ A) l → Running φ m (B ++ z ∷ A) l
  widen B no (running i b c o) = running (in-in B i) b c (all-in B o (λ h → ⊥-elim (no h)))

-- A value to be told as the instant ends.
told-in : ∀ {I Lv m π A t} B {As} → Sane (within I) Lv m (B ++ As) → Told I t → (∀ {l} → l ∈ Lv → Near (Level.from l) t → ⊥)
        → Sane (within I) Lv m (B ++ (π , A , told t) ∷ As)
told-in {Lv = Lv} {m} {π} {A} {t} B {As} (sane ap ea lv) tl no =
  sane (apart-in B ap (all-map (λ {y} _ → loose (ref y)) ea)) (all-in B ea (told tl)) (wides Lv no lv)
  where
    loose : ∀ a → Apart a nothing
    loose (just _) = tt
    loose nothing  = tt
    wides : ∀ Lv → (∀ {l} → l ∈ Lv → Near (Level.from l) t → ⊥) → All (Running _ m (B ++ As)) Lv → All (Running _ m (B ++ (π , A , told t) ∷ As)) Lv
    wides []       no []       = []
    wides (_ ∷ Lv) no (h ∷ lv) = widen B (no (here refl)) h ∷ wides Lv (λ i → no (there i)) lv

-- A cold started, its first frame to run.
made-in : ∀ {I Lv m} (l : Level) B {As} → let open Level l in
          Sane (within I) Lv m (B ++ As) → All (λ x → Apart (ref x) (just (at cell))) (B ++ As) → at cell < size m
        → Inbox.waiting (read cell m) ≡ [] → Script.from (Inbox.own (read cell m)) ≡ from → instant from ≡ I
        → Local from (view m (made cell)) ⊎ Ahead I (view m (made cell))
        → All (λ x → Sinceᵀ (after from) (seen m x)) (B ++ As)
        → (∀ {l′} → l′ ∈ Lv → Near (Level.from l′) (view m (made cell)) → ⊥)
        → Sane (within I) (l ∷ Lv) m (B ++ home l ∷ As)
made-in {I} {Lv} {m} l B {As} (sane ap ea lv) fr lt wa bg at-I lf past no =
  sane (apart-in B ap fr) (all-in B (all-map (add l) ea) (made lt (fits (inj₁ wa) (stands lf)))) (new ∷ wides Lv no lv)
  where
    open Level l
    stands : Local from (view m (made cell)) ⊎ Ahead I (view m (made cell)) → Stands path cell (view m (made cell)) (within I) (l ∷ Lv)
    stands (inj₁ lc) = first (here refl) refl lc
    stands (inj₂ a)  = later a
    new : Running (within I) m (B ++ home l ∷ As) l
    new = running (one-in B) bg (λ { refl → at-I }) (all-in B (all-map {P = λ x → Sinceᵀ (after from) (seen m x)} (λ {x} s h → ⊥-elim (unnear from (seen m x) h s)) past) λ _ → refl)
    wides : ∀ Lv → (∀ {l′} → l′ ∈ Lv → Near (Level.from l′) (view m (made cell)) → ⊥) → All (Running _ m (B ++ As)) Lv → All (Running _ m (B ++ home l ∷ As)) Lv
    wides []       no []       = []
    wides (_ ∷ Lv) no (h ∷ lv) = widen B (no (here refl)) h ∷ wides Lv (λ i → no (there i)) lv

-- A value told on.
retold : ∀ {I m π A} {t t′ : Tape A} B {As} → Sane (within I) [] m (B ++ (π , A , told t) ∷ As) → Told I t′ → Sane (within I) [] m (B ++ (π , A , told t′) ∷ As)
retold {π = π} {A} {t} {t′} B {As} (sane ap ea []) tl =
  sane (subst (AllPairs Apart) (trans (map-++ ref B _) (sym (map-++ ref B _))) ap) (all-at B ea (told tl)) []

------------------------------------------------------------------------
-- An instant begun, and ended

-- A subscription returned: its cold is ahead.
returns : ∀ {I l Lv m ps} → Sane (within I) (l ∷ Lv) m ps → Sinceᵀ (after (Level.from l)) (view m (made (Level.cell l))) → Sane (within I) Lv m ps
returns {I} {l} {Lv} {m} (sane ap ea (_ ∷ lv)) past = sane ap (all-map out ea) lv
  where
    out : ∀ {y} → Each (within I) (l ∷ Lv) m y → Each (within I) Lv m y
    out (told h)                                   = told h
    out (made lt (fits w (later a)))               = made lt (fits w (later a))
    out (made lt (fits w (first (there i) e lc)))  = made lt (fits w (first i e lc))
    out (made lt (fits w (first (here refl) refl lc))) = ⊥-elim (unnear _ _ (local-near _ _ lc) past)

-- Every end told, the instant is over.
calmed : ∀ {I m ps} → Sane (within I) [] m ps → All (λ x → ∀ {A} {t : Tape A} → proj₂ x ≡ (A , told t) → t ≡ over) ps → Sane between [] m ps
calmed {I} {m} (sane ap ea _) ov = sane ap (zipWith out (ov , ea)) []
  where
    out : ∀ {y} → (∀ {A} {t : Tape A} → proj₂ y ≡ (A , told t) → t ≡ over) × Each (within I) [] m y → Each between [] m y
    out (o , told _)                       = told (o refl)
    out (o , made {r = r} lt (fits w (later a))) = made lt (fits w (alone (strayed {I} {t = Script.left (Inbox.own (read r m))} a)))
    out (o , made lt (fits w (first () _ _)))

-- One woken at `y`, all else is ahead.
woken : ∀ {m ps} y → Sane between [] m ps → All (λ x → Sinceᵀ (after y) (seen m x)) ps → y ≡ (instant y ∙ []) → Sane (within (instant y)) [] m ps
woken {m} y (sane ap ea _) past e = sane ap (zipWith out (past , ea)) []
  where
    out : ∀ {x} → Sinceᵀ (after y) (seen m x) × Each between [] m x → Each (within (instant y)) [] m x
    out (s , told refl)                  = told Told.over
    out (s , made lt (fits w (alone a))) = made lt (fits w (later (ahead y a s e)))
