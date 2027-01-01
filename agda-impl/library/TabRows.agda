{-# OPTIONS --safe --guardedness #-}

-- TABLES AS LISTS: whether one holds a row, an end or a value at a position
-- (`TabRows`), the last of some positions a test picks (`lastWith`), and a
-- table with the pins at some positions dropped (`unpinAt`).
module library.TabRows where

import Data.List as L
open import Data.List.Relation.Unary.Any using (here; there; any?) renaming (map to any-map)
import Data.Maybe as M
import quickcheck.Tabled as Tb
open import Data.List using (List; []; _∷_; _++_; [_]) renaming (map to mapL)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_) renaming (++⁺ to pw-++)
import Data.Maybe.Relation.Binary.Pointwise as MP
open import Data.Bool using (Bool; true; false; T; if_then_else_; not; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Maybe using (Maybe; just; nothing; maybe)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_; does; yes; no; Dec)
open import library.Attribution using (Live)
open import Tree using (Obs)
open import denotation.Position using (Pos; _≟ᵖ_; _<ᵖ_; ix; _⊕_; Label; _∙_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Ev; Unpinned; out; skip; end; pin; _≼_; _≺_)
open import denotation.Laws.Modulus using (≼-refl; ≼-trans; ≺→≼; ≺-ext)
open import quickcheck.Tabled.Exact.Base using (≟-true; any⁻; any⁺; ends⁺; ends⁻)
open import Relation.Nullary.Decidable using (dec-true)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl)
open import quickcheck.Tabled using (Row; rows; ends; anyᵇ; bind; Listed)
open import library.TableKit using (TR)
open import denotation.Up using (up)
open import library.TablePos using (Tab; _⊕ˡ_)
open import Level using (Level)

-- Two conditionals alike branch for branch.
if-≡ : ∀ {X : Set} {b b′ : Bool} {x y x′ y′ : X} → b ≡ b′ → (b ≡ true → x ≡ x′) → (b ≡ false → y ≡ y′)
     → (if b then x else y) ≡ (if b′ then x′ else y′)
if-≡ {b = true}  refl t _ = t refl
if-≡ {b = false} refl _ f = f refl

-- A position some row of a list equals is in it.
any-≟ : ∀ {xs k} → anyᵇ (λ k′ → does (k′ ≟ᵖ k)) xs ≡ true → k ∈ xs
any-≟ {k = k} h with any⁻ h
... | k′ , k′∈ , hk with ≟-true {k′} {k} hk
...   | refl = k′∈

-- The last of some that `h` picks: a queued lane is listed after the lane
-- it waited on.
lastWith : ∀ {ℓ} {X : Set ℓ} → (X → Bool) → List X → Maybe X
lastWith h []       = nothing
lastWith h (x ∷ xs) with lastWith h xs
... | just x′ = just x′
... | nothing = if h x then just x else nothing

lastWith-∈ : ∀ {ℓ} {X : Set ℓ} h (xs : List X) {x} → lastWith h xs ≡ just x → x ∈ xs
lastWith-∈ h (x ∷ xs) e with lastWith h xs in eq
lastWith-∈ h (x ∷ xs) refl | just x′ = there (lastWith-∈ h xs eq)
... | nothing with h x
lastWith-∈ h (x ∷ xs) refl | nothing | true = here refl

-- A row kept unless it is a pin at one of some positions.
keepRow : ∀ {X : Set} → List Pos → Row X → Bool
keepRow ks (k , pin _) = not (anyᵇ (λ k′ → does (k′ ≟ᵖ k)) ks)
keepRow ks _           = true

keep-un : ∀ {X : Set} ks {k} {e : Ev X} → Unpinned e → keepRow ks (k , e) ≡ true
keep-un ks {e = out _} _ = refl
keep-un ks {e = skip}  _ = refl
keep-un ks {e = end}   _ = refl
keep-un ks {e = pin _} ()

filt-sub : ∀ {X : Set} (g : X → Bool) (rs : List X) {x} → x ∈ L.filterᵇ g rs → x ∈ rs
filt-sub g (r ∷ rs) m with g r | m
... | true  | here eq  = here eq
... | true  | there m′ = there (filt-sub g rs m′)
... | false | m′       = there (filt-sub g rs m′)

filt-keep : ∀ {X : Set} (g : X → Bool) (rs : List X) {x} → x ∈ rs → g x ≡ true → x ∈ L.filterᵇ g rs
filt-keep g (r ∷ rs) (here refl) gx rewrite gx = here refl
filt-keep g (r ∷ rs) (there m) gx with g r
... | true  = there (filt-keep g rs m gx)
... | false = filt-keep g rs m gx

-- The pins' positions among some rows.
pinKeys : ∀ {X : Set} → List (Row X) → List Pos
pinKeys = L.concatMap λ { (k , pin _) → [ k ] ; _ → [] }

-- A position among the pins' is a pin's, and a pin's is among them.
pk→ : ∀ {X : Set} (rs : List (Row X)) {y} → y ∈ pinKeys rs → Σ Pos λ r → (y , pin r) ∈ rs
pk→ ((k , out _) ∷ rs) m = proj₁ (pk→ rs m) , there (proj₂ (pk→ rs m))
pk→ ((k , skip) ∷ rs)  m = proj₁ (pk→ rs m) , there (proj₂ (pk→ rs m))
pk→ ((k , end) ∷ rs)   m = proj₁ (pk→ rs m) , there (proj₂ (pk→ rs m))
pk→ ((k , pin r) ∷ rs) (here refl) = r , here refl
pk→ ((k , pin r) ∷ rs) (there m)   = proj₁ (pk→ rs m) , there (proj₂ (pk→ rs m))

pk← : ∀ {X : Set} (rs : List (Row X)) {y r} → (y , pin r) ∈ rs → y ∈ pinKeys rs
pk← ((k , pin r) ∷ rs) (here refl) = here refl
pk← ((k , pin _) ∷ rs) (there m)   = there (pk← rs m)
pk← ((k , out _) ∷ rs) (there m)   = pk← rs m
pk← ((k , skip) ∷ rs)  (there m)   = pk← rs m
pk← ((k , end) ∷ rs)   (there m)   = pk← rs m

-- A table without its pins at some positions.
unpinAt : ∀ {X : Set} → List Pos → Tb.Listed X → Tb.Listed X
unpinAt ks Lx = L.filterᵇ (keepRow ks) (rows Lx) Tb.⊣ Tb.short Lx

unpin-sub : ∀ {X : Set} ks (m : Maybe (Tb.Listed X)) {k e} → TR (Tb.bind m λ Lx → just (unpinAt ks Lx)) k e → TR m k e
unpin-sub ks (just Lx) (_ , refl , r) = Lx , refl , filt-sub (keepRow ks) (rows Lx) r
unpin-sub ks nothing   (_ , () , _)

unpin-keep : ∀ {X : Set} ks (m : Maybe (Tb.Listed X)) {k e} → TR m k e → Unpinned e → TR (Tb.bind m λ Lx → just (unpinAt ks Lx)) k e
unpin-keep ks (just Lx) (_ , refl , r) u = unpinAt ks Lx , refl , filt-keep (keepRow ks) (rows Lx) r (keep-un ks u)

filt-true : ∀ {X : Set} (g : X → Bool) (rs : List X) {x} → x ∈ L.filterᵇ g rs → g x ≡ true
filt-true g (r ∷ rs) m with g r in gr | m
... | true  | here refl = gr
... | true  | there m′  = filt-true g rs m′
... | false | m′        = filt-true g rs m′

not-any : ∀ {b} → b ≡ true → not b ≡ true → ⊥
not-any refl ()

keep-out : ∀ {X : Set} ks {k r} → ¬ k ∈ ks → keepRow {X} ks (k , pin r) ≡ true
keep-out ks {k} nk with anyᵇ (λ k′ → does (k′ ≟ᵖ k)) ks in a
... | true  = ⊥-elim (nk (any-≟ a))
... | false = refl

-- A pin the unpinned table keeps is at no position named; one at none is kept.
unpin-pin : ∀ {X : Set} ks (m : Maybe (Tb.Listed X)) {k r} → TR (Tb.bind m λ Lx → just (unpinAt ks Lx)) k (pin r) → ¬ k ∈ ks
unpin-pin ks (just Lx) {k} (_ , refl , x) k∈ =
  not-any (any⁺ {p = λ k′ → does (k′ ≟ᵖ k)} k∈ (dec-true (k ≟ᵖ k) refl)) (filt-true (keepRow ks) (rows Lx) x)
unpin-pin ks nothing (_ , () , _)

unpin-pin← : ∀ {X : Set} ks (m : Maybe (Tb.Listed X)) {k r} → TR m k (pin r) → ¬ k ∈ ks → TR (Tb.bind m λ Lx → just (unpinAt ks Lx)) k (pin r)
unpin-pin← {X} ks (just Lx) {k} {r} (_ , refl , x) nk = unpinAt ks Lx , refl , filt-keep (keepRow ks) (rows Lx) x (keep-out {X} ks {k} {r} nk)

≼-ˡ : ∀ x ys → x ≼ (x ⊕ˡ ys)
≼-ˡ x []       = ≼-refl {x}
≼-ˡ x (l ∷ ls) = ≼-trans {x} {x ⊕ [ l ]} {(x ⊕ [ l ]) ⊕ˡ ls} (≺→≼ {x} {x ⊕ [ l ]} (≺-ext x [])) (≼-ˡ (x ⊕ [ l ]) ls)

-- Tables read row by row, the same in every environment.
module TabRows where
  -- A table's ends.
  endsOf : ∀ {X : Set} → Maybe (Tb.Listed X) → List Pos
  endsOf nothing   = []
  endsOf (just Lx) = ends (rows Lx)

  endAt : ∀ {X : Set} → Maybe (Tb.Listed X) → Pos → Bool
  endAt m y = anyᵇ (λ k → does (k ≟ᵖ y)) (endsOf m)

  endAt-I : ∀ {X : Set} (m : Maybe (Tb.Listed X)) {y} → TR m y end → endAt m y ≡ true
  endAt-I nothing (_ , () , _)
  endAt-I (just Lx) {y} (_ , refl , m) = any⁺ {p = λ k → does (k ≟ᵖ y)} (ends⁺ m) (dec-true (y ≟ᵖ y) refl)

  -- An end listed among a table's ends is a row.
  ends-tr : ∀ {X : Set} (m : Maybe (Tb.Listed X)) {c} → c ∈ endsOf m → TR m c end
  ends-tr nothing   ()
  ends-tr (just Lx) c∈ = Lx , refl , ends⁻ {rs = rows Lx} c∈

  endAt-E : ∀ {X : Set} (m : Maybe (Tb.Listed X)) {y} → endAt m y ≡ true → TR m y end
  endAt-E m h = ends-tr m (any-≟ h)

  rowAt : ∀ {X : Set} → Maybe (Tb.Listed X) → Pos → Bool
  rowAt nothing   y = false
  rowAt (just Lx) y = anyᵇ (λ r → does (proj₁ r ≟ᵖ y)) (rows Lx)

  -- A table's end is among its ends.
  ends-in : ∀ {X : Set} (m : Maybe (Tb.Listed X)) {c} → TR m c end → c ∈ endsOf m
  ends-in nothing   (_ , () , _)
  ends-in (just Lx) (_ , refl , r) = ends⁺ r

  -- Every position among some is at or past `k`, or one is before it.
  allAfter : ∀ k (cs : List Pos) → (∀ {c} → c ∈ cs → k ≼ c) ⊎ Σ Pos λ c → c ∈ cs × c ≺ k
  allAfter k []       = inj₁ λ ()
  allAfter k (c ∷ cs) with c <ᵖ k in eq | allAfter k cs
  ... | true  | _                  = inj₂ (c , here refl , subst T (sym eq) tt)
  ... | false | inj₂ (c′ , m , lt) = inj₂ (c′ , there m , lt)
  ... | false | inj₁ h             = inj₁ λ { (here refl) lt → subst T eq lt ; (there m) → h m }

  -- A table is live at `k`, or ends before it.
  live? : ∀ {X : Set} (m : Maybe (Tb.Listed X)) k → Live (TR m) k ⊎ Σ Pos λ c → TR m c end × c ≺ k
  live? m k with allAfter k (endsOf m)
  ... | inj₁ h             = inj₁ λ x → h (ends-in m x)
  ... | inj₂ (c , c∈ , lt) = inj₂ (c , ends-tr m c∈ , lt)

  -- An event is a value.
  outᵇ : ∀ {X : Set} → Ev X → Bool
  outᵇ (out _) = true
  outᵇ _       = false

  -- A table holds a value at a position.
  outAt : ∀ {X : Set} → Maybe (Tb.Listed X) → Pos → Bool
  outAt nothing   y = false
  outAt (just Lx) y = anyᵇ (λ r → does (proj₁ r ≟ᵖ y) ∧ outᵇ (proj₂ r)) (rows Lx)

  -- A conjunction's halves.
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true} _ = refl

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true} h = h

  -- A row tested a value is one.
  outᵇ-t : ∀ {X : Set} {e : Ev X} → outᵇ e ≡ true → Σ X λ a → e ≡ out a
  outᵇ-t {e = out a} _ = a , refl
  outᵇ-t {e = skip}  ()
  outᵇ-t {e = end}   ()
  outᵇ-t {e = pin _} ()

  -- A table holds a value at a row exactly when it lists one there.
  outAt-t : ∀ {X : Set} {m : Maybe (Tb.Listed X)} {y x} → TR m y (out x) → outAt m y ≡ true
  outAt-t {y = y} (Lx , refl , r) =
    any⁺ {p = λ r′ → does (proj₁ r′ ≟ᵖ y) ∧ outᵇ (proj₂ r′)} r (cong (_∧ true) (dec-true (y ≟ᵖ y) refl))

  -- A table testing a value at a row lists one there.
  outAt-E : ∀ {X : Set} (m : Maybe (Tb.Listed X)) {y} → outAt m y ≡ true → Σ X λ x → TR m y (out x)
  outAt-E nothing ()
  outAt-E (just Lx) {y} h =
    let ((k , e′) , rm , hr) = any⁻ {p = λ r′ → does (proj₁ r′ ≟ᵖ y) ∧ outᵇ (proj₂ r′)} {rows Lx} h
        (a , ea) = outᵇ-t (∧-r {does (k ≟ᵖ y)} hr)
    in a , Lx , refl , subst (λ z → (y , z) ∈ rows Lx) ea (subst (λ z → (z , e′) ∈ rows Lx) (≟-true (∧-l hr)) rm)

  -- A subscription under a table's row at `l` where it lists one,
  -- else a fallback.
  pickAt : ∀ {X : Set} {Ad : Pos → Set} (m : Maybe (Tb.Listed X)) l (b : Bool) → (b ≡ true → Σ _ (TR m l))
         → (∀ {k e} → TR m k e → Ad (k ⊕ [ ix 1 ])) → Σ Pos Ad → Σ Pos Ad
  pickAt m l true  g ad d = l ⊕ [ ix 1 ] , ad (proj₂ (g refl))
  pickAt m l false g ad d = d

  pickAt-t : ∀ {X : Set} {Ad : Pos → Set} (m : Maybe (Tb.Listed X)) l {b g} {ad : ∀ {k e} → TR m k e → Ad (k ⊕ [ ix 1 ])} {d : Σ Pos Ad}
           → b ≡ true → proj₁ (pickAt m l b g ad d) ≡ l ⊕ [ ix 1 ]
  pickAt-t m l {true} refl = refl

  ups : ℕ → Pos → Pos
  ups zero    y = y
  ups (suc i) y = ups i (up y)

  -- An end among some rows.
  endIn : ∀ {X : Set} (rs : List (Row X)) c → Maybe ((c , end) ∈ rs)
  endIn []               c = nothing
  endIn ((k , end) ∷ rs) c with k ≟ᵖ c
  ... | yes refl = just (here refl)
  ... | no _     = M.map there (endIn rs c)
  endIn (_ ∷ rs)         c = M.map there (endIn rs c)

  -- A table's end at a row.
  endsAt : ∀ {X : Set} (m : Maybe (Tb.Listed X)) c → Maybe (TR m c end)
  endsAt nothing   c = nothing
  endsAt (just Lx) c = M.map (λ e → Lx , refl , e) (endIn (rows Lx) c)

-- Two tables alike at a row end there alike.
end-agree : ∀ {X : Set} (m m′ : Maybe (Tb.Listed X)) {y} → (TR m y end → TR m′ y end) → (TR m′ y end → TR m y end)
          → TabRows.endAt m y ≡ TabRows.endAt m′ y
end-agree m m′ to from = bool-ext (λ h → TabRows.endAt-I m′ (to (TabRows.endAt-E m h))) (λ h → TabRows.endAt-I m (from (TabRows.endAt-E m′ h)))
  where
    bool-ext : ∀ {b b′ : Bool} → (b ≡ true → b′ ≡ true) → (b′ ≡ true → b ≡ true) → b ≡ b′
    bool-ext {false} {false} _ _ = refl
    bool-ext {false} {true}  _ g = g refl
    bool-ext {true}  {false} t _ = sym (t refl)
    bool-ext {true}  {true}  _ _ = refl

-- The source's values, the same in every environment.
module Vals {Γ A} n (s : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) (p : Pos) where
  -- The source's tables.
  S : ℕ → Maybe (Tb.Listed A)
  S = Tab n s ρ p

  -- A value of the source at a cut, with its row.
  record ValAt (N : ℕ) : Set where
    constructor valAt
    field
      q   : Pos
      a   : A
      row : TR (S N) q (out a)

  -- A value's membership, one row further down.
  shiftV : ∀ {r} {rs : List (Row A)} → (Σ Pos λ q → Σ A λ a → (q , out a) ∈ rs) → Σ Pos λ q → Σ A λ a → (q , out a) ∈ (r ∷ rs)
  shiftV (q′ , a′ , m) = q′ , a′ , there m

  -- The values among some rows, each with its membership.
  valsIn : (rs : List (Row A)) → List (Σ Pos λ q → Σ A λ a → (q , out a) ∈ rs)
  valsIn []                 = []
  valsIn ((q , out a) ∷ rs) = (q , a , here refl) ∷ L.map shiftV (valsIn rs)
  valsIn (_ ∷ rs)           = L.map shiftV (valsIn rs)

  -- A listed value, at a cut whose table is listed.
  toVal : ∀ {N Lo} → S N ≡ just Lo → (Σ Pos λ q → Σ A λ a → (q , out a) ∈ rows Lo) → ValAt N
  toVal e (q , a , m) = valAt q a (_ , e , m)

  valsOf : ∀ N m → S N ≡ m → List (ValAt N)
  valsOf N nothing   _ = []
  valsOf N (just Lo) e = L.map (toVal e) (valsIn (rows Lo))

  -- The source's values at a cut.
  valsAt : ∀ N → List (ValAt N)
  valsAt N = valsOf N (S N) refl

  -- The source's value at a row.
  valAtPos : ∀ N → Pos → Maybe (ValAt N)
  valAtPos N q = lastWith (λ v → does (ValAt.q v ≟ᵖ q)) (valsAt N)

  -- A value of the source at a row.
  isVal : ℕ → Pos → Bool
  isVal N y = anyᵇ (λ v → does (ValAt.q v ≟ᵖ y)) (valsAt N)

  -- A value's marker at a row.
  isMarker : ℕ → Pos → Bool
  isMarker N y = anyᵇ (λ v → does ((ValAt.q v ⊕ [ ix 0 ]) ≟ᵖ y)) (valsAt N)
open TabRows using (endIn; endsAt)

-- An end among some rows is found.
mutual
  endIn-some : ∀ {X : Set} (rs : List (Row X)) {c} → (c , end) ∈ rs → Σ ((c , end) ∈ rs) λ m → endIn rs c ≡ just m
  endIn-some ((k , out _) ∷ rs) (here ())
  endIn-some ((k , out _) ∷ rs) (there m) = there-of rs m
  endIn-some ((k , skip) ∷ rs)  (here ())
  endIn-some ((k , skip) ∷ rs)  (there m) = there-of rs m
  endIn-some ((k , pin _) ∷ rs) (here ())
  endIn-some ((k , pin _) ∷ rs) (there m) = there-of rs m
  endIn-some ((k , end) ∷ rs) {c} m with k ≟ᵖ c
  ... | yes refl = here refl , refl
  endIn-some ((k , end) ∷ rs) (here refl) | no ne = ⊥-elim (ne refl)
  endIn-some ((k , end) ∷ rs) (there m)   | no ne = there-of rs m

  there-of : ∀ {X : Set} {r : Row X} (rs : List (Row X)) {c} → (c , end) ∈ rs → Σ ((c , end) ∈ (r ∷ rs)) λ m → M.map there (endIn rs c) ≡ just m
  there-of rs m = there (proj₁ (endIn-some rs m)) , cong (M.map there) (proj₂ (endIn-some rs m))

-- A table's end is found.
endsAt-some : ∀ {X : Set} {m : Maybe (Listed X)} {c} → TR m c end → Σ (TR m c end) λ x → endsAt m c ≡ just x
endsAt-some {X} {c = c} (Lx , refl , r) = (Lx , refl , proj₁ E) , cong (M.map g) (proj₂ E)
  where
    E = endIn-some (rows Lx) r
    g : (c , end) ∈ rows Lx → TR (just Lx) c end
    g e = Lx , refl , e

among : ∀ {X : Set} (rs : List (Pos × Ev X)) k → Dec (Σ (Ev X) λ e → (k , e) ∈ rs)
among []             k = no λ { (_ , ()) }
among ((q , e) ∷ rs) k with k ≟ᵖ q | among rs k
... | yes refl | _            = yes (e , here refl)
... | no _     | yes (e′ , m) = yes (e′ , there m)
... | no nq    | no nr        = no λ { (_ , here refl) → nq refl ; (e′ , there m) → nr (e′ , m) }

-- A table holds a row at a position, or does not.
row? : ∀ {X : Set} (m : Maybe (Tb.Listed X)) k → Dec (Σ (Ev X) λ e → TR m k e)
row? nothing  k = no λ { (_ , _ , () , _) }
row? (just L) k with among (rows L) k
... | yes (e , m) = yes (e , L , refl , m)
... | no nr       = no λ { (e , _ , refl , m) → nr (e , m) }

-- The last pick satisfies its test, is there when a member does, is
-- absent when none does; read through a map, and alike for tests alike
-- on the members.
lastWith-h : ∀ {ℓ} {X : Set ℓ} h (xs : List X) {x} → lastWith h xs ≡ just x → h x ≡ true
lastWith-h h (x ∷ xs) e with lastWith h xs in eq
lastWith-h h (x ∷ xs) refl | just x′ = lastWith-h h xs eq
... | nothing with h x in hx
lastWith-h h (x ∷ xs) refl | nothing | true = hx

lastWith-some : ∀ {ℓ} {X : Set ℓ} h (xs : List X) {x} → x ∈ xs → h x ≡ true → Σ X λ x′ → lastWith h xs ≡ just x′
lastWith-some h (y ∷ xs) m hx with lastWith h xs in eq
... | just x′ = x′ , refl
lastWith-some h (y ∷ xs) (here refl) hx | nothing rewrite hx = _ , refl
lastWith-some h (y ∷ xs) (there m) hx | nothing = ⊥-elim (nj (trans (sym eq) (proj₂ (lastWith-some h xs m hx))))
  where
    nj : ∀ {ℓ} {X : Set ℓ} {x : X} → nothing ≡ just x → ⊥
    nj ()

lastWith-none : ∀ {ℓ} {X : Set ℓ} h (xs : List X) → (∀ {x} → x ∈ xs → h x ≡ false) → lastWith h xs ≡ nothing
lastWith-none h []       _  = refl
lastWith-none h (x ∷ xs) hf rewrite lastWith-none h xs (λ m → hf (there m)) | hf (here refl) = refl

lastWith-map : ∀ {a b} {X : Set a} {Y : Set b} (h : Y → Bool) (g : X → Y) xs
             → lastWith h (L.map g xs) ≡ M.map g (lastWith (λ x → h (g x)) xs)
lastWith-map h g []       = refl
lastWith-map h g (x ∷ xs) with lastWith h (L.map g xs) | lastWith (λ x → h (g x)) xs | lastWith-map h g xs
... | just _  | just _  | e  = e
... | just _  | nothing | ()
... | nothing | just _  | ()
... | nothing | nothing | _ with h (g x)
...   | true  = refl
...   | false = refl

lastWith-cong : ∀ {ℓ} {X : Set ℓ} (h h′ : X → Bool) (xs : List X) → (∀ {x} → x ∈ xs → h x ≡ h′ x) → lastWith h xs ≡ lastWith h′ xs
lastWith-cong h h′ []       _  = refl
lastWith-cong h h′ (x ∷ xs) hh with lastWith h xs | lastWith h′ xs | lastWith-cong h h′ xs (λ m → hh (there m))
... | just _  | _ | refl = refl
... | nothing | _ | refl rewrite hh (here refl) = refl

-- A conditional on a known test.
if-t : ∀ {ℓ} {X : Set ℓ} {b} {x y : X} → b ≡ true → (if b then x else y) ≡ x
if-t refl = refl

if-f : ∀ {ℓ} {X : Set ℓ} {b} {x y : X} → b ≡ false → (if b then x else y) ≡ y
if-f refl = refl

false-if : ∀ {b} → (b ≡ true → ⊥) → b ≡ false
false-if {false} _ = refl
false-if {true}  h = ⊥-elim (h refl)

-- A table holds a row at a position exactly when it lists one there.
rowAt-I : ∀ {X : Set} (m : Maybe (Tb.Listed X)) {y e} → TR m y e → TabRows.rowAt m y ≡ true
rowAt-I nothing   (_ , () , _)
rowAt-I (just Lx) {y} (_ , refl , r) = any⁺ {p = λ r′ → does (proj₁ r′ ≟ᵖ y)} r (dec-true (y ≟ᵖ y) refl)

rowAt-E : ∀ {X : Set} (m : Maybe (Tb.Listed X)) {y} → TabRows.rowAt m y ≡ true → Σ (Ev X) (TR m y)
rowAt-E nothing ()
rowAt-E (just Lx) {y} h with any⁻ {p = λ r′ → does (proj₁ r′ ≟ᵖ y)} {rows Lx} h
... | (k , e) , m , hk with ≟-true {k} {y} hk
...   | refl = e , Lx , refl , m

-- A position lies under its parent.
up-⊑ : ∀ k → up k ⊑ k
up-⊑ (i ∙ ys) = go ys
  where
    cons : Label → Pos → Pos
    cons y (j ∙ ps) = j ∙ (y ∷ ps)
    go : ∀ ys → up (i ∙ ys) ⊑ (i ∙ ys)
    go []           = ⊑-refl (i ∙ [])
    go (y ∷ [])     = [ y ] , refl
    go (y ∷ z ∷ zs) = proj₁ (go (z ∷ zs)) , cong (cons y) (proj₂ (go (z ∷ zs)))

open MP using (just; nothing)

open TabRows using (endAt; rowAt; endsAt)

----------------------------------------------------------------------
-- Lists related element by element

module _ {a b r : Level} {X : Set a} {Y : Set b} {R : X → Y → Set r} where
  maybe-pw : ∀ {w q : Level} {W W′ : Set w} {Q : W → W′ → Set q} {m m′} {g : W → List X} {g′ : W′ → List Y}
           → MP.Pointwise Q m m′ → (∀ {v v′} → Q v v′ → Pointwise R (g v) (g′ v′)) → Pointwise R (maybe g [] m) (maybe g′ [] m′)
  maybe-pw (just q) k = k q
  maybe-pw nothing  _ = []

  maybe-same : ∀ {w : Level} {W : Set w} {g : W → List X} {g′ : W → List Y} m → (∀ v → Pointwise R (g v) (g′ v))
             → Pointwise R (maybe g [] m) (maybe g′ [] m)
  maybe-same (just v) k = k v
  maybe-same nothing  _ = []

-- One table's ends, read twice.
endsAt-≡ : ∀ {X : Set} {m m′ : Maybe (Tb.Listed X)} → m ≡ m′ → ∀ c → MP.Pointwise (λ _ _ → ⊤) (endsAt m c) (endsAt m′ c)
endsAt-≡ {m = m} refl c with endsAt m c
... | just _  = just tt
... | nothing = nothing

-- Two picks of a subscription off alike tables at alike rows, falling
-- back alike, pick alike, however each admits it.
pick-x : ∀ {X : Set} {Ad Ad′ : Pos → Set} {m m′ : Maybe (Tb.Listed X)} {l l′} → m ≡ m′ → l ≡ l′
       → ∀ {b b′ g g′} {ad : ∀ {k e} → TR m k e → Ad (k ⊕ [ ix 1 ])} {ad′ : ∀ {k e} → TR m′ k e → Ad′ (k ⊕ [ ix 1 ])} {d : Σ Pos Ad} {d′ : Σ Pos Ad′}
       → b ≡ b′ → proj₁ d ≡ proj₁ d′ → proj₁ (TabRows.pickAt m l b g ad d) ≡ proj₁ (TabRows.pickAt m′ l′ b′ g′ ad′ d′)
pick-x refl refl {true}  refl _ = refl
pick-x refl refl {false} refl e = e

open TabRows using (∧-l; ∧-r; outᵇ-t; outAt-t; outAt-E)

-- A table tests no value where it lists none.
outAt-f : ∀ {X : Set} {m : Maybe (Tb.Listed X)} {y e} → (∀ {e′} → TR m y e′ → e′ ≡ e) → (∀ {a} → ¬ e ≡ out a)
        → TabRows.outAt m y ≡ false
outAt-f {m = nothing} _ _ = refl
outAt-f {m = just Lx} {y} fn ne = false-if λ h →
  let ((k , e′) , rm , hr) = any⁻ {p = λ r′ → does (proj₁ r′ ≟ᵖ y) ∧ TabRows.outᵇ (proj₂ r′)} {rows Lx} h
      (a , ea) = outᵇ-t (∧-r {does (k ≟ᵖ y)} hr)
  in ne (trans (sym (fn (Lx , refl , subst (λ z → (z , e′) ∈ rows Lx) (≟-true (∧-l hr)) rm))) ea)

-- Two tables alike at a row test a value there alike.
out-agree : ∀ {X : Set} (m m′ : Maybe (Tb.Listed X)) {y} → (∀ {e} → TR m y e → TR m′ y e) → (∀ {e} → TR m′ y e → TR m y e)
          → TabRows.outAt m y ≡ TabRows.outAt m′ y
out-agree m m′ {y} to from with TabRows.outAt m y in eq | TabRows.outAt m′ y in eq′
... | true  | true  = refl
... | false | false = refl
... | true  | false = ⊥-elim (tf (trans (sym (outAt-t {m = m′} (to (proj₂ (outAt-E m eq))))) eq′))
  where tf : true ≡ false → ⊥
        tf ()
... | false | true  = ⊥-elim (tf (trans (sym (outAt-t {m = m} (from (proj₂ (outAt-E m′ eq′))))) eq))
  where tf : true ≡ false → ⊥
        tf ()
