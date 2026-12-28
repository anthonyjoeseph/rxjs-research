{-# OPTIONS --safe --guardedness #-}

-- A PROGRAM CUT, READ IN A GOOD ENVIRONMENT, IS LAWFUL AND FINITE.  The
-- cut's listing is never cut short and holds exactly its rows
-- (`simultaneous.Listing`).  A binder is good where its rows are lawful
-- and listed in full, as a cut program's reading is; so a reading of a
-- good environment is good, one binder at a time.
module simultaneous.CutEnv where

open import denotation.Laws.Worlds.Leaves using (of-inv)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (decidable-stable)
open import Data.Bool using (Bool)
open import Data.List using (List; []; _∷_; [_]; map; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there; any?)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

open import Tree using (Obs; mergeᶠ; switchᶠ; exhaustᶠ; flatMap; of)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ)
open import denotation.Position using (Pos; ix; last; sub; _⊕_; _≟ᵖ_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Ev; out; skip; pin; end; MapT; map-out; map-skip; map-pin; map-end; module Op; module Scan; module TakeWhile; module Connecting; EmissionSet; Den; DenEnv; hot; enter; Proper; Few; Truncate; Rejoin; shown; heard; ended; late)
open import denotation.Laws using (inv-cons)
open import denotation.Laws.Connect using () renaming (ok₀ to body-ok)
open import denotation.Laws.Cut using (cutev; inv-cutev; capprox-ev)
open import denotation.Laws.HotInv using (lawful-hot)
open import denotation.Laws.Reads using (Reads; cutev-reads)
open import denotation.Laws.Worlds using (InvAt; ok-in; ok-step; InvD; InvEnv; Lawful; proper-law; Hots; Ok; _∪ʰ_)
open import denotation.Laws.Instants using (Finite)
open import adequacy.Cursor using (JoinF)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact.Base using (Exact; complete; bind⁻)
open import quickcheck.Tabled.Exact using (truncate-exact; proper-exact; rejoin-exact; EnvRel; []; _∷_)
open import simultaneous.Listing using (listC; listC-is; JList; join-exact; listC-exact; listC-ok; Uncut; UncutEnv)

-- A program cut at `K` rows a leaf and `n` `defer`s deep.  Every fact of
-- `Held` is proved of the cuts, whose rows can be listed, and read off
-- them for the program.
data Cutoff : Set where
  upto : ℕ → ℕ → Cutoff

ev : Cutoff → ∀ {Γ A} → Obs Timeline Γ A → DenEnv Γ → Den A
ev (upto K n) o ρ = cutev K n o ρ

-- It reads each former by its operator.
ev-reads : ∀ m → Reads (ev m)
ev-reads (upto K n) = cutev-reads K n

------------------------------------------------------------------------
-- Finite readings

∈-stable : ∀ {k : Pos} {ks} → ¬ ¬ (k ∈ ks) → k ∈ ks
∈-stable {k} {ks} = decidable-stable (any? (k ≟ᵖ_) ks)

few : ∀ {A} {t : EmissionSet A} → Finite t → ∀ {v} → Few t v
few (ks , h) = ks , λ x _ → h x

-- Some of a finite reading's rows are finitely many.
fin-sub : ∀ {A B} {t : EmissionSet A} {u : EmissionSet B} → (∀ {k e} → u k e → Σ _ (t k)) → Finite t → Finite u
fin-sub f (ks , h) = ks , λ x → h (proj₂ (f x))

fin-tr : ∀ {A} {t : EmissionSet A} → Finite t → Finite (Truncate t)
fin-tr = fin-sub λ x → _ , proj₁ x

-- A finite reading waits on nothing without end: each row is reached.
full : ∀ {A} {t : EmissionSet A} → Finite t → ∀ {k e} → t k e → Truncate t k e
full F x = x , proj₁ F , λ y _ _ → proj₂ F y

-- A hot's rows, rejoined: one sub label under each, or a last child.
fin-rejoin : ∀ {A} p {t : EmissionSet A} → Finite t → Finite (Rejoin p t)
fin-rejoin p {t} (ks , h) = (p ⊕ [ last ]) ∷ map (_⊕ [ sub p ]) ks , go
  where
    go : ∀ {k e} → Rejoin p t k e → k ∈ ((p ⊕ [ last ]) ∷ map (_⊕ [ sub p ]) ks)
    go (shown x _ _) = there (∈-map⁺ (_⊕ [ sub p ]) (h x))
    go (heard x _)   = there (∈-map⁺ (_⊕ [ sub p ]) (h x))
    go (ended x _)   = there (∈-map⁺ (_⊕ [ sub p ]) (h x))
    go (late _ _)    = here refl

fin-hot : ∀ {A} p {t : EmissionSet A} → Finite t → Finite (enter (hot t) p)
fin-hot p F = fin-tr (fin-rejoin p F)

-- A map's event.
mev : ∀ {X Y : Set} → (X → Y) → Ev X → Ev Y
mev f (out x) = out (f x)
mev f skip    = skip
mev f (pin r) = pin r
mev f end     = end

-- A finite reading, mapped, shows each of its rows.
map-row : ∀ {X Y : Set} (f : X → Y) (d : Den X) p → Finite (enter d p) → ∀ {k e} → enter d p k e → enter (Op.map f d) p k (mev f e)
map-row f d p F {k} {e} x = full (fin-sub back F) (go e x)
  where
    go : ∀ {k} e → enter d p k e → MapT f (enter d p) k (mev f e)
    go (out _) y = map-out y
    go skip    y = map-skip y
    go (pin _) y = map-pin y
    go end     y = map-end y
    back : ∀ {k e} → MapT f (enter d p) k e → Σ _ (enter d p k)
    back (map-out y)  = _ , y
    back (map-skip y) = _ , y
    back (map-pin y)  = _ , y
    back (map-end y)  = _ , y

fin-map : ∀ {X Y : Set} (f : X → Y) (d : Den X) p → Finite (enter d p) → Finite (enter (Op.map f d) p)
fin-map f d p = fin-sub λ { (map-out y , _) → _ , y ; (map-skip y , _) → _ , y ; (map-pin y , _) → _ , y ; (map-end y , _) → _ , y }

-- A scan's rows are its input's,
acc-row : ∀ {A B} {f : B → A → B} {z : B} {t : EmissionSet A} {q b} → Scan.Acc f z t q b → Σ A λ a → t q (out a)
acc-row (Scan.acc₀ x _)    = _ , x
acc-row (Scan.acc _ x _ _) = _ , x

fin-scan : ∀ {A B} (f : B → A → B) (z : B) {t : EmissionSet A} → Finite t → Finite (Scan.ScanT f z t)
fin-scan f z {t} = fin-sub back
  where
    back : ∀ {k e} → Scan.ScanT f z t k e → Σ _ (t k)
    back (Scan.sval a)  = _ , proj₂ (acc-row a)
    back (Scan.sstep x) = _ , x
    back (Scan.spin x)  = _ , x
    back (Scan.send x)  = _ , x

-- a takeWhile's its input's, and their first and last children,
fin-take : ∀ {A} incl (keep : A → Bool) {t : EmissionSet A} → Finite t → Finite (TakeWhile.TakeT incl keep t)
fin-take incl keep {t} (ks , h) = ks ++ (map (_⊕ [ ix 0 ]) ks ++ map (_⊕ [ last ]) ks) , go
  where
    go : ∀ {k e} → TakeWhile.TakeT incl keep t k e → k ∈ (ks ++ (map (_⊕ [ ix 0 ]) ks ++ map (_⊕ [ last ]) ks))
    go (TakeWhile.pass x _ _)   = ∈-++⁺ˡ (h x)
    go (TakeWhile.fail x _ _ _) = ∈-++⁺ʳ ks (∈-++⁺ˡ (∈-map⁺ (_⊕ [ ix 0 ]) (h x)))
    go (TakeWhile.stop x _ _)   = ∈-++⁺ʳ ks (∈-++⁺ʳ (map (_⊕ [ ix 0 ]) ks) (∈-map⁺ (_⊕ [ last ]) (h x)))
    go (TakeWhile.step x _)     = ∈-++⁺ˡ (h x)
    go (TakeWhile.tend x _)     = ∈-++⁺ˡ (h x)
    go (TakeWhile.left x _ _)   = ∈-++⁺ˡ (h x)

-- and a connect's its body's, and the first children of its source's.
fin-conn : ∀ {A B} p {σ : EmissionSet A} {β : EmissionSet B} → Finite σ → Finite β → Finite (Connecting.ConnT p σ β)
fin-conn p {σ} {β} (ks , hs) (kb , hb) = kb ++ map (_⊕ [ ix 0 ]) ks , go
  where
    go : ∀ {k e} → Connecting.ConnT p σ β k e → k ∈ (kb ++ map (_⊕ [ ix 0 ]) ks)
    go (Connecting.body b)       = ∈-++⁺ˡ (hb b)
    go (Connecting.burst x _)    = ∈-++⁺ʳ kb (∈-map⁺ (_⊕ [ ix 0 ]) (hs x))
    go (Connecting.echo x _ _ _) = ∈-++⁺ʳ kb (∈-map⁺ (_⊕ [ ix 0 ]) (hs x))
    go (Connecting.kept x _ _ _) = ∈-++⁺ʳ kb (∈-map⁺ (_⊕ [ ix 0 ]) (hs x))

------------------------------------------------------------------------
-- Good environments

-- A reading listed in full.
InFull : ∀ {A} → EmissionSet A → Set
InFull {A} t = Σ (Tb.Listed A) λ l → Uncut l × Exact l t

in-full-fin : ∀ {A} {t : EmissionSet A} → InFull t → Finite t
in-full-fin (l , _ , ex) = map proj₁ (Tb.rows l) , λ x → ∈-map⁺ proj₁ (complete ex x)

ListedEnv : ∀ {Γ} → DenEnv Γ → Set₁
ListedEnv {Γ} ρ = Σ (All Tb.Listed Γ) λ ρL → EnvRel ρL ρ × UncutEnv ρL

GoodEnv : ∀ {Γ} → DenEnv Γ → Set₁
GoodEnv ρ = InvEnv (Hots ρ) ρ × ListedEnv ρ

GoodHot : ∀ {A} → EmissionSet A → Set
GoodHot t = Lawful t × InFull t

good-[] : GoodEnv []
good-[] = (λ ()) , [] , [] , tt

listed-cons : ∀ {Γ A} {t : EmissionSet A} {ρ : DenEnv Γ} → InFull t → ListedEnv ρ → ListedEnv (hot t ∷ ρ)
listed-cons (l , u , ex) (ρL , rel , un) = l ∷ ρL , ((λ p → truncate-exact (rejoin-exact (λ _ → ex) p)) ∷ rel) , u , un

good-cons : ∀ {Γ A} {t : EmissionSet A} {ρ : DenEnv Γ} → GoodHot t → GoodEnv ρ → GoodEnv (hot t ∷ ρ)
good-cons (L , F) (g , gL) = inv-cons L g , listed-cons F gL

------------------------------------------------------------------------
-- A cut program in one

inv-ev : ∀ m {Γ A} (o : Obs Timeline Γ A) (ρ : DenEnv Γ) → GoodEnv ρ → InvD (Hots ρ) (ev m o ρ)
inv-ev (upto K n) o ρ g = inv-cutev K n o ρ (proj₁ g)

-- under one more hot, whether listed or not,
inv-under : ∀ m {Γ A B} {t : EmissionSet A} (o : Obs Timeline (A ∷ Γ) B) (ρ : DenEnv Γ) → GoodEnv ρ → Lawful t → InvD (Hots ρ ∪ʰ t) (ev m o (hot t ∷ ρ))
inv-under (upto K n) {t = t} o ρ g L = inv-cutev K n o (hot t ∷ ρ) (inv-cons L (proj₁ g))

full-ev : ∀ m {Γ A} (o : Obs Timeline Γ A) (ρ : DenEnv Γ) → ListedEnv ρ → ∀ p → InFull (enter (ev m o ρ) p)
full-ev (upto K n) o ρ (ρL , rel , un) p with listC-ok K n o un p
... | l , e , u = l , u , subst (λ d → Exact l (enter d p)) (capprox-ev K n o ρ) (listC-exact K n o rel p e u)

fin-ev : ∀ m {Γ A} (o : Obs Timeline Γ A) (ρ : DenEnv Γ) → ListedEnv ρ → ∀ p → Finite (enter (ev m o ρ) p)
fin-ev m o ρ gL p = in-full-fin (full-ev m o ρ gL p)

-- What a reading keeps before its end is listed too, and good to share.
full-proper : ∀ m {Γ A} (o : Obs Timeline Γ A) (ρ : DenEnv Γ) → ListedEnv ρ → ∀ p → InFull (Proper (enter (ev m o ρ) p))
full-proper m o ρ gL p = let (l , u , ex) = full-ev m o ρ gL p in Tb.hotOf l , u , proper-exact (λ _ → ex) u

good-proper : ∀ m {Γ A} (o : Obs Timeline Γ A) (ρ : DenEnv Γ) → GoodEnv ρ → ∀ p → Ok (Hots ρ) p → GoodHot (Proper (enter (ev m o ρ) p))
good-proper m o ρ g p ok = proper-law (inv-ev m o ρ g p ok) , full-proper m o ρ (proj₂ g) p

-- Where a connect reads its body, once its source is shared.
ok-body : ∀ m {Γ A} (o : Obs Timeline Γ A) (ρ : DenEnv Γ) → GoodEnv ρ → ∀ p → Ok (Hots ρ) p → Ok (Hots ρ ∪ʰ Proper (enter (ev m o ρ) (p ⊕ [ ix 1 ]))) (p ⊕ [ ix 0 ])
ok-body m o ρ g p ok = body-ok {s = ev m o ρ} {F = λ h → h} (inv-ev m o ρ g) lawful-hot p ok

-- A joiner of cut programs is finite before it is truncated.
fin-join : ∀ m op {Γ A B} (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (ρ : DenEnv Γ) → ListedEnv ρ
         → ∀ p → Finite (JoinF op (λ a → ev m (f a) ρ) (enter (ev m s ρ) p))
fin-join (upto K n) op f s env (ρL , rel , un) p with listC-ok K n (flatMap op f s) un p
... | l , e , u with bind⁻ {m = listC K n s ρL p} (trans (sym (step op)) e)
  where
    step : ∀ op → listC K n (flatMap op f s) ρL p ≡ Tb.bind (listC K n s ρL p) (JList op (λ a → listC K n (f a) ρL))
    step (mergeᶠ nothing)  = listC-is K n (flatMap (mergeᶠ nothing) f s) ρL p
    step (mergeᶠ (just k)) = listC-is K n (flatMap (mergeᶠ (just k)) f s) ρL p
    step switchᶠ           = listC-is K n (flatMap switchᶠ f s) ρL p
    step exhaustᶠ          = listC-is K n (flatMap exhaustᶠ f s) ρL p
...   | o , eo , e₁ = map proj₁ (Tb.rows l) , λ x → ∈-map⁺ proj₁ (complete ex x)
  where
    ex : Exact l (JoinF op (λ a → cutev K n (f a) env) (enter (cutev K n s env) p))
    ex = join-exact op (λ a → cutev K n (f a) env) (λ a → listC K n (f a) ρL)
           (λ us → subst (λ d → Exact o (enter d p)) (capprox-ev K n s env) (listC-exact K n s rel p eo us))
           (λ a s′ {l′} el ul → subst (λ d → Exact l′ (enter d s′)) (capprox-ev K n (f a) env) (listC-exact K n (f a) rel s′ el ul)) e₁ u

-- A joiner over a list of cut programs, likewise.
fin-each : ∀ m op {Γ A B} (f : A → Obs Timeline Γ B) (xs : List A) (ρ : DenEnv Γ) → ListedEnv ρ
         → ∀ p → Finite (JoinF op (λ a → ev m (f a) ρ) (enter (Op.of xs) p))
fin-each (upto K n) op f xs = fin-join (upto K n) op f (of xs)

-- A value of a list at an open position opens the position its lane
-- subscribes at.
of-ok : ∀ {A H s} (xs : List A) → Ok H s → ∀ {q a} → enter (Op.of xs) s q (out a) → Ok H (q ⊕ [ ix 1 ])
of-ok {s = s} xs oks {q} o = ok-step q (ok-in oks (InvAt.world I o) (InvAt.real I o))
  where I = of-inv xs s oks
