{-# OPTIONS --safe --guardedness #-}

-- THE FLATMAP'S CORE (`flat-core`): the plain flatMap's record against
-- its elaboration's innermost layer, the lanes' flatMap (`core`).  The
-- plain side is the flatMap's own table without its source's pins
-- (`Pd`); `simultaneous.TableLayers` carries the elaborated side out
-- through the combined scan, the closer and the share, where they return.
--
-- The source is related once, at the share's subscription, in the
-- environment the share's trigger extends; its hot is the shared table
-- the lanes' flatMap reads.  The lanes are related wherever they are
-- subscribed alike, each in the environment the flatMap's four binders
-- extend, which no lane reads.
--
-- A lane is subscribed past its creator, so its pair is aligned from its
-- creator's.  `flat-core` owes that alignment, one story per operator:
-- merge, switch and exhaust subscribe each lane under its value's row, so
-- the source's `cuts` and `linked` at the row align it; only the bounded
-- merge queues a lane under an earlier lane's end, a run-dependent row.
module simultaneous.TableFlat where

open import Data.Bool using (Bool; true; false; T; if_then_else_; not; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there; any?) renaming (map to any-map)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe as M
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function using (_|>′_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_; does; yes; no)
open import simultaneous.Attribution using (Live)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; empty; of; flatMap; connect; connected)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; _<ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; Unpinned; out; skip; end; pin; _≼_; _≺_; module Joining)
open import denotation.Laws.Modulus using (≼-refl; ≼-trans; ≺→≼; ≺-ext; ≺-trans)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact.Base using (lanes-to; ≟-true; any⁻; any⁺; ends⁺; ends⁻; values⁺; complete)
open import Relation.Nullary.Decidable using (dec-true)
open import simultaneous.TableRows using (merge-lane-out; proper-in; rejoin-in; of-past; part-≺)
open import denotation.Laws.Worlds using (InvAt; PinBy; world-after)
open import quickcheck.Tabled using (Table; proper; Row; ends; anyᵇ; values; afterL; lanes; rejoin; mergeRows)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; listC-is; listC-exact; connected-is)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.TableCorr using (Rel; Side; Corr; nl-ev; OkAt; okAt)
open import simultaneous.TableKit using (TR)
open import simultaneous.Cut using (Cut)
open import simultaneous.CutParts using (merge-tr←; cc-tr←; sw-tr←; ex-tr←)
open import simultaneous.TableSide using (tab-side)
open import simultaneous.ListHot using (listHot; admits-body; admits-trig)
open import denotation.Up using (up; up-⊕)
open import simultaneous.TablePos using (Ren; wk; pin-ok; after-ok; pin-after-ok; Tab; Tab*; Run; _⊕ˡ_; Linked; linked-l; linked-r; linked-r*)
open import simultaneous.TableDen using (HotsLive; Aligned; AlignedAt; at-only; aligned-⊕; aligned-r*; den; den-ex; Admits; admits-step; admits-ix; admits-row; den-cons; HotD; DenOf; tab-func; tab-flat; tab-at)
open import simultaneous.TableFair using (LinkedOn; Seated)
open import simultaneous.TableEnv using (RestAt; Out; EnvR; maps; lw; lw*; unended; env-wk; Holds)

open import simultaneous.ElabUndone using (elab-undone)
open import simultaneous.LaneEndSched using (laneXt; laneL; laneX; readerR; module Share)
open import simultaneous.ListTR using (tr-in)
open import simultaneous.LaneEnd using (corr-end; module Lane)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; each; laneˢ; laneSrc; srcLane; closer; combined; watch)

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
unpinAt : ∀ {X : Set} → List Pos → Table X → Table X
unpinAt ks = L.filterᵇ (keepRow ks)

unpin-sub : ∀ {X : Set} ks (m : Table X) {k e} → TR (unpinAt ks m) k e → TR m k e
unpin-sub ks m x = filt-sub (keepRow ks) m x

unpin-keep : ∀ {X : Set} ks (m : Table X) {k e} → TR m k e → Unpinned e → TR (unpinAt ks m) k e
unpin-keep ks L r u = filt-keep (keepRow ks) L r (keep-un ks u)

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
unpin-pin : ∀ {X : Set} ks (m : Table X) {k r} → TR (unpinAt ks m) k (pin r) → ¬ k ∈ ks
unpin-pin ks L {k} x k∈ =
  not-any (any⁺ {p = λ k′ → does (k′ ≟ᵖ k)} k∈ (dec-true (k ≟ᵖ k) refl)) (filt-true (keepRow ks) L x)

unpin-pin← : ∀ {X : Set} ks (m : Table X) {k r} → TR m k (pin r) → ¬ k ∈ ks → TR (unpinAt ks m) k (pin r)
unpin-pin← {X} ks L {k} {r} x nk = filt-keep (keepRow ks) L x (keep-out {X} ks {k} {r} nk)

in-if : ∀ (b : Bool) {X : Set} (Q : X → Set) {x y} → (b ≡ true → Q x) → (b ≡ false → Q y) → Q (if b then x else y)
in-if true  Q t e = t refl
in-if false Q t e = e refl

≼-ˡ : ∀ x ys → x ≼ (x ⊕ˡ ys)
≼-ˡ x []       = ≼-refl {x}
≼-ˡ x (l ∷ ls) = ≼-trans {x} {x ⊕ [ l ]} {(x ⊕ [ l ]) ⊕ˡ ls} (≺→≼ {x} {x ⊕ [ l ]} (≺-ext x [])) (≼-ˡ (x ⊕ [ l ]) ls)

-- The latest of some positions and a floor lies past the floor.
max-ge : ∀ b xs → b ≼ L.foldr (λ x y → if x <ᵖ y then y else x) b xs
max-ge b []       = ≼-refl {b}
max-ge b (x ∷ xs) = in-if (x <ᵖ r) (λ v → b ≼ v) (λ _ → max-ge b xs)
                      (λ eq → ≼-trans {b} {r} {x} (max-ge b xs) (λ h → subst T eq h))
  where r = L.foldr (λ x y → if x <ᵖ y then y else x) b xs

-- Tables read row by row, the same in every environment.
module TabRows where
  -- A table's ends.
  endsOf : ∀ {X : Set} → Table X → List Pos
  endsOf = ends

  endAt : ∀ {X : Set} → Table X → Pos → Bool
  endAt m y = anyᵇ (λ k → does (k ≟ᵖ y)) (endsOf m)

  endAt-I : ∀ {X : Set} (m : Table X) {y} → TR m y end → endAt m y ≡ true
  endAt-I L {y} m = any⁺ {p = λ k → does (k ≟ᵖ y)} (ends⁺ m) (dec-true (y ≟ᵖ y) refl)

  -- An end listed among a table's ends is a row.
  ends-tr : ∀ {X : Set} (m : Table X) {c} → c ∈ endsOf m → TR m c end
  ends-tr L x = ends⁻ {rs = L} x

  endAt-E : ∀ {X : Set} (m : Table X) {y} → endAt m y ≡ true → TR m y end
  endAt-E m h = ends-tr m (any-≟ h)

  rowAt : ∀ {X : Set} → Table X → Pos → Bool
  rowAt L y = anyᵇ (λ r → does (proj₁ r ≟ᵖ y)) L

  -- A table's end is among its ends.
  ends-in : ∀ {X : Set} (m : Table X) {c} → TR m c end → c ∈ endsOf m
  ends-in _ x = ends⁺ x

  -- Every position among some is at or past `k`, or one is before it.
  allAfter : ∀ k (cs : List Pos) → (∀ {c} → c ∈ cs → k ≼ c) ⊎ Σ Pos λ c → c ∈ cs × c ≺ k
  allAfter k []       = inj₁ λ ()
  allAfter k (c ∷ cs) with c <ᵖ k in eq | allAfter k cs
  ... | true  | _                  = inj₂ (c , here refl , subst T (sym eq) tt)
  ... | false | inj₂ (c′ , m , lt) = inj₂ (c′ , there m , lt)
  ... | false | inj₁ h             = inj₁ λ { (here refl) lt → subst T eq lt ; (there m) → h m }

  -- A table is live at `k`, or ends before it.
  live? : ∀ {X : Set} (m : Table X) k → Live (TR m) k ⊎ Σ Pos λ c → TR m c end × c ≺ k
  live? m k with allAfter k (endsOf m)
  ... | inj₁ h             = inj₁ λ x → h (ends-in m x)
  ... | inj₂ (c , c∈ , lt) = inj₂ (c , ends-tr m c∈ , lt)

  -- An event is a value.
  outᵇ : ∀ {X : Set} → Ev X → Bool
  outᵇ (out _) = true
  outᵇ _       = false

  -- A table holds a value at a position.
  outAt : ∀ {X : Set} → Table X → Pos → Bool
  outAt L y = anyᵇ (λ r → does (proj₁ r ≟ᵖ y) ∧ outᵇ (proj₂ r)) L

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
  outAt-t : ∀ {X : Set} {m : Table X} {y x} → TR m y (out x) → outAt m y ≡ true
  outAt-t {y = y} r =
    any⁺ {p = λ r′ → does (proj₁ r′ ≟ᵖ y) ∧ outᵇ (proj₂ r′)} r (cong (_∧ true) (dec-true (y ≟ᵖ y) refl))

  -- A table testing a value at a row lists one there.
  outAt-E : ∀ {X : Set} (m : Table X) {y} → outAt m y ≡ true → Σ X λ x → TR m y (out x)
  outAt-E Lx {y} h =
    let ((k , e′) , rm , hr) = any⁻ {p = λ r′ → does (proj₁ r′ ≟ᵖ y) ∧ outᵇ (proj₂ r′)} {Lx} h
        (a , ea) = outᵇ-t (∧-r {does (k ≟ᵖ y)} hr)
    in a , subst (λ z → (y , z) ∈ Lx) ea (subst (λ z → (z , e′) ∈ Lx) (≟-true (∧-l hr)) rm)

  -- A subscription under a table's row at `l` where it lists one,
  -- else a fallback.
  pickAt : ∀ {X : Set} {Ad : Pos → Set} (m : Table X) l (b : Bool) → (b ≡ true → Σ _ (TR m l))
         → (∀ {k e} → TR m k e → Ad (k ⊕ [ ix 1 ])) → Σ Pos Ad → Σ Pos Ad
  pickAt m l true  g ad d = l ⊕ [ ix 1 ] , ad (proj₂ (g refl))
  pickAt m l false g ad d = d

  pickAt-t : ∀ {X : Set} {Ad : Pos → Set} (m : Table X) l {b g} {ad : ∀ {k e} → TR m k e → Ad (k ⊕ [ ix 1 ])} {d : Σ Pos Ad}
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
  endsAt : ∀ {X : Set} (m : Table X) c → Maybe (TR m c end)
  endsAt = endIn

-- The source's values, the same in every environment.
module Vals {Γ A} n (s : Obs Timeline Γ A) (ρ : ℕ → All Table Γ) (p : Pos) where
  -- The source's tables.
  S : ℕ → Table A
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

  -- A listed value, at its cut.
  toVal : ∀ {N} → (Σ Pos λ q → Σ A λ a → (q , out a) ∈ S N) → ValAt N
  toVal (q , a , m) = valAt q a m

  -- The source's values at a cut.
  valsAt : ∀ N → List (ValAt N)
  valsAt N = L.map toVal (valsIn (S N))

  -- The source's value at a row.
  valAtPos : ∀ N → Pos → Maybe (ValAt N)
  valAtPos N q = lastWith (λ v → does (ValAt.q v ≟ᵖ q)) (valsAt N)

  -- A value's marker at a row.
  isMarker : ℕ → Pos → Bool
  isMarker N y = anyᵇ (λ v → does ((ValAt.q v ⊕ [ ix 0 ]) ≟ᵖ y)) (valsAt N)

-- THE ELABORATED PARTS, their subscriptions and hots: everything a
-- flatMap's elaboration lists that no environment's record reaches.  Two
-- environments' flatMaps share these terms outright, so the closer's
-- table, opaque, compares by its arguments rather than by its listing.
module Elab {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Table Δ) (p* : Pos) where

  ----------------------------------------------------------------------
  -- The elaborated parts

  ρι⁴ : Ren Γ (⊤ ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ)
  ρι⁴ = wk (wk (wk (wk ρι)))

  s* : Obs Timeline (⊤ ∷ Δ) (IE A)
  s* = elab (wk ρι) s

  core : FlatOp → Obs Timeline (IE B ∷ IE A ∷ ⊤ ∷ Δ) (IE B)
  core op = flatMap op (λ a → laneˢ (λ k c → laneSrc ρι⁴ (f a) k c)) (each valuesOf (connected (there (here refl))))

  inner : FlatOp → Obs Timeline (IE B ∷ IE A ∷ ⊤ ∷ Δ) (IE B)
  inner op = connect (core op) (combined op (watch Γ (wk (wk (wk (wk ρι))))))

  body : FlatOp → Obs Timeline (IE A ∷ ⊤ ∷ Δ) (IE B)
  body op = connect closer (inner op)

  shared : Obs Timeline (⊤ ∷ Δ) (IE A)
  shared = flatMap (mergeᶠ (just 1)) (λ c → srcLane ρι s c) (of (true ∷ false ∷ []))

  ----------------------------------------------------------------------
  -- Their subscriptions and hots

  -- The share's body, the closer's body, the combined connect, and the
  -- lanes' flatMap.
  c₃ c₂ c₁ c₀ : Pos
  c₃ = p* ⊕ [ ix 0 ] ⊕ [ ix 0 ]
  c₂ = c₃ ⊕ [ ix 0 ]
  c₁ = c₂ ⊕ [ ix 1 ]
  c₀ = c₂ ⊕ [ ix 0 ]

  -- The source's elaborated subscription: queued behind the blocker,
  -- which ends on the trigger's end.
  sp* : Pos
  sp* = p* ⊕ˡ (ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ [])

  -- Each hot is opaque, as the closer's is: two applications of this
  -- module then meet at its name, never at its listing.
  opaque
    tt-tab : ℕ → Table ⊤
    tt-tab N = proper (listC (3 + N) n (empty {A = ⊤}) (ρ* N) (p* ⊕ [ ix 1 ]))

  ρ*s : ℕ → All Table (⊤ ∷ Δ)
  ρ*s N = tt-tab N ∷ ρ* N

  opaque
    sh-tab : ℕ → Table (IE A)
    sh-tab N = proper (listC (3 + N) n shared (ρ*s N) (p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]))

  ρ*h : ℕ → All Table (IE A ∷ ⊤ ∷ Δ)
  ρ*h N = sh-tab N ∷ ρ*s N

  opaque
    cl-tab : ℕ → Table (IE B)
    cl-tab N = proper (listC (3 + N) n closer (ρ*h N) (c₃ ⊕ [ ix 1 ]))

  ρ*c : ℕ → All Table (IE B ∷ IE A ∷ ⊤ ∷ Δ)
  ρ*c N = cl-tab N ∷ ρ*h N

module Flat {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Elab n f s ρι ρ* p* public

  -- Each hot listed off its lawful source, each body admissible.
  opaque
    unfolding tt-tab
    ttD : HotD (lw* env) tt-tab
    ttD = listHot n (empty {A = ⊤}) (lw* env) p* ad*

  Ds : DenOf ρ*s
  Ds = den-cons ttD

  opaque
    unfolding tt-tab ttD
    ad₄ : Admits Ds (p* ⊕ [ ix 0 ])
    ad₄ = admits-body n (empty {A = ⊤}) (lw* env) p* ad*

  opaque
    unfolding sh-tab
    shD : HotD Ds sh-tab
    shD = listHot n shared Ds (p* ⊕ [ ix 0 ]) ad₄

  Dh : DenOf ρ*h
  Dh = den-cons shD

  -- The elaborated source admissible under the trigger.
  opaque
    unfolding tt-tab ttD
    adS : Admits Ds sp*
    adS = admits-trig n (lw* env) p* ad*

  opaque
    unfolding sh-tab shD
    ad₃ : Admits Dh c₃
    ad₃ = admits-body n shared Ds (p* ⊕ [ ix 0 ]) ad₄

  opaque
    unfolding cl-tab
    clD : HotD Dh cl-tab
    clD = listHot n closer Dh c₃ ad₃

  Dc : DenOf ρ*c
  Dc = den-cons clD

  opaque
    unfolding cl-tab clD
    ad₂ : Admits Dc c₂
    ad₂ = admits-body n closer Dh c₃ ad₃

  ad₁ : Admits Dc c₁
  ad₁ = admits-step Dc ad₂

  open TabRows public
  open Vals n s ρ p public

  ----------------------------------------------------------------------
  -- The children's records

  -- The source, at the share's subscription, aligned at the cuts `Sp`.
  Src : (ℕ → Set) → Set₁
  Src Sp = Out n s ρ (wk ρι) ρ*s (maps env) Sp (lw env) Ds p sp*

  -- Each lane, wherever subscribed alike, whatever the four binders hold.
  Lanes : Set₁
  Lanes = ∀ a (t₁ : ℕ → Table ⊤) (t₂ : ℕ → Table (IE B)) (t₃ : ℕ → Table (IE A)) (t₄ : ℕ → Table ⊤)
        → (h₄ : HotD (lw* env) t₄) (h₃ : HotD (den-cons h₄) t₃) (h₂ : HotD (den-cons h₃) t₂) (h₁ : HotD (den-cons h₂) t₁)
        → Holds n (f a) ρ ρι⁴ (λ N → t₁ N ∷ t₂ N ∷ t₃ N ∷ t₄ N ∷ ρ* N) (env-wk (env-wk (env-wk (env-wk env h₄) h₃) h₂) h₁)

  -- The plain flatMap's tables.
  P : FlatOp → ℕ → _
  P op = Tab n (flatMap op f s) ρ p

  -- THE SOURCE'S PINS are not the lanes' flatMap's to show: it reads the
  -- source off a hot, which shows a pin as a skip.  The share shows them,
  -- so the layers inside it relate the plain flatMap without them.
  srcPins : ℕ → List Pos
  srcPins N = pinKeys (Tab n s ρ p N)

  Pd : FlatOp → ℕ → Table B
  Pd op N = unpinAt (srcPins N) (P op N)

  pd-sub : ∀ {op N k e} → TR (Pd op N) k e → TR (P op N) k e
  pd-sub {op} {N} = unpin-sub (srcPins N) (P op N)

  pd-keep : ∀ {op N k e} → TR (P op N) k e → Unpinned e → TR (Pd op N) k e
  pd-keep {op} {N} = unpin-keep (srcPins N) (P op N)

  -- One event at a position, none under another: each table is listed
  -- off its lawful emission set.
  pd-func : ∀ {op N y e e′} → TR (Pd op N) y e → TR (Pd op N) y e′ → e ≡ e′
  pd-func {op} {N} x x′ = tab-func n (flatMap op f s) (lw env) ad (pd-sub {op} {N} x) (pd-sub {op} {N} x′)

  pd-flat : ∀ {op N y e l ys e′} → TR (Pd op N) y e → TR (Pd op N) (y ⊕ (l ∷ ys)) e′ → ⊥
  pd-flat {op} {N} x x′ = tab-flat n (flatMap op f s) (lw env) ad (pd-sub {op} {N} x) (pd-sub {op} {N} x′)

  -- THE SOURCE'S PINS, each shown by the flatMap at its position.
  src-pk→ : ∀ {N y} → y ∈ srcPins N → Σ Pos λ r → Cut n s ρ p N y (pin r)
  src-pk→ {N} = pk→ (Tab n s ρ p N)

  src-pk← : ∀ {N y r} → Cut n s ρ p N y (pin r) → y ∈ srcPins N
  src-pk← {N} = pk← (Tab n s ρ p N)

  src-show : ∀ op {N y r} → Cut n s ρ p N y (pin r) → TR (P op N) y (pin r)
  src-show (mergeᶠ nothing)  x = merge-tr← n f s {ρ} p (Joining.opin x)
  src-show (mergeᶠ (just k)) x = cc-tr← n f s {ρ} p k (Joining.opin x)
  src-show switchᶠ           x = sw-tr← n f s {ρ} p (Joining.opin x)
  src-show exhaustᶠ          x = ex-tr← n f s {ρ} p (Joining.opin x)

  -- Each family's own facts: the unpinned flatMap's off the flatMap's.
  pd-side : ∀ op → Side (Pd op) p
  pd-side op = record
    { func      = λ {N} → pd-func {op} {N}
    ; flat      = λ {N} → pd-flat {op} {N}
    ; pin-in    = λ {N} x → pin-ok (3 + N) n (flatMap op f s) p (pd-sub {op} {N} x)
    ; after     = λ {N} x → after-ok (3 + N) n (flatMap op f s) p (pd-sub {op} {N} x)
    ; pin-after = λ {N} x → pin-after-ok (3 + N) n (flatMap op f s) p (pd-sub {op} {N} x) }

  core-side : ∀ op → Side (λ N → listC (3 + N) n (core op) (ρ*c N) c₁) c₁
  core-side op = tab-side n (core op) ρ*c Dc c₁ ad₁

  -- The source's values read by `each` at the share's reader.
  eachS : Obs Timeline (IE B ∷ IE A ∷ ⊤ ∷ Δ) A
  eachS = each valuesOf (connected (there (here refl)))

  EachT : ℕ → Table A
  EachT = Tab n eachS ρ*c c₁

  -- THE ELABORATED LANE'S SUBSCRIPTION is read off `each`'s value at the
  -- value's image, which `each` lists wherever the source is related: a
  -- lane is subscribed at every cut, its pair aligned only where the
  -- source's is.
  pickV : ℕ → Pos → Σ Pos (Admits Dc)
  pickV N l = pickAt (EachT N) l (outAt (EachT N) l) (λ h → _ , proj₂ (outAt-E (EachT N) h)) (admits-row n eachS Dc ad₁) (c₁ , ad₁)

  -- The lanes' flatMap related to the plain flatMap.
  Core : FlatOp → Set₁
  Core op = ∀ {Sp} → Src Sp → Lanes → Aligned (maps env) ρ Sp p p* → LinkedOn (maps env) ρ Sp p p*
          → Rel Sp (Pd op) (λ N → listC (3 + N) n (core op) (ρ*c N) c₁) (Run n (flatMap op f s) ρ p) (Run n (core op) ρ*c c₁) p c₁

  ----------------------------------------------------------------------
  -- The layers

  -- THE LANES' FLATMAP: the shared hot is the source's elaborated rows,
  -- each value read off by `each valuesOf` under its image; each value's
  -- elaborated lane is the plain lane's, run through `laneˢ`.  Its rows
  -- are the plain flatMap's values and ends, along the source's map for
  -- the source's rows and each lane's for its own.
  --
  -- A lane's record is had only from a cut: `Lanes` wants the lane's
  -- value and its pair's alignment, and both are read off the source's
  -- row `TR (Ps N) q (out a)` and `RestAt.cuts` at it.  So `φ` and
  -- `Put` are written per cut, each lane row through its own
  -- lane's record at that cut; `back` is what lets the erasure read them
  -- at the cut settling the image.

  ----------------------------------------------------------------------
  -- The lanes

  -- What the source's and lanes' records give, for every operator.
  module Parts {Sp} (Os : Src Sp) (Ls : Lanes) (lv : ∀ N ⦃ _ : OkAt Sp N ⦄ → HotsLive (maps env) N) where

    -- A lane's trigger, under its subscription.
    trig : Pos → ℕ → Table ⊤
    trig st N = proper (listC (3 + N) n (empty {A = ⊤}) (ρ*c N) (laneL st ⊕ [ ix 1 ]))

    -- A value's elaborated row: the shared hot's row of its image, read by
    -- the lanes' flatMap, and the value `each` lists from it.
    val* : ℕ → Pos → Pos
    val* N q = Rel.φ (Out.rel Os) N q ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])

    -- And its lane's subscription.
    st* : ℕ → Pos → Pos
    st* N q = proj₁ (pickV N (val* N q))

    stAd* : ∀ N q → Admits Dc (st* N q)
    stAd* N q = proj₂ (pickV N (val* N q))

    -- `laneˢ`'s path from an elaborated lane's subscription to the lane.
    laneXs : Pos → List Label
    laneXs st = ix 0 ∷ ix 1 ∷ laneXt st

    -- The share's subscription, and the shared flatMap's table there.
    shp : Pos
    shp = p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]

    shL : ℕ → Table (IE A)
    shL N = listC (3 + N) n shared (ρ*s N) shp

    -- An elaborated source value is the child's, which the share shows,
    -- and, quiet past its end, keeps.
    opaque
      unfolding sh-tab tt-tab ttD
      shared-row : ∀ {N k x′} → TR (Tab n s* ρ*s sp* N) k (out x′) → sp* ≺ k → (k , out x′) ∈ (sh-tab N)
      shared-row {N} {k} {x′} y sk = proper-in (shL N) r λ cm lt → noPin (InvAt.quiet (tab-at n shared Ds (admits-step Ds ad₄) N) cm r lt)
        where
          module SS = Share n (λ c → srcLane ρι s c) refl (lw* env) p* ad* N
          r : (k , out x′) ∈ shL N
          r = complete (listC-exact (3 + N) n shared (den-ex Ds N) shp)
                (SS.share-out (tr-in (3 + N) n s* {ρ*s N} (den-ex Ds N) sp* y) sk)
          noPin : ∀ {c} → PinBy c (out x′) → ⊥
          noPin (_ , () , _)

    -- A value the shared hot keeps past the lanes' flatMap's subscription
    -- is listed by `each` one lane down.
    opaque
      each-at : ∀ {N k x′ a} → (k , out x′) ∈ (sh-tab N) → c₁ ≺ k → valuesOf x′ ≡ a ∷ []
              → TR (Tab n eachS ρ*c c₁ N) (k ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) (out a)
      each-at {N} {k} {x′} {a} r ck rd =
        subst (_ ∈_) (sym (trans (listC-is (3 + N) n eachS (ρ*c N) c₁) (cong (λ o → Tb.mergeRows o (lanes (afterL ln) (values o))) (connected-is (3 + N) n (there (here refl)) c₁))))
          (merge-lane-out (rejoin c₁ (sh-tab N)) _ (lanes-to {ln = afterL ln} (values⁺ (rejoin-in c₁ (sh-tab N) r ck)))
            (subst (λ l → _ ∈ Tb.pastRows (k ⊕ [ sub c₁ ] ⊕ [ ix 1 ]) l) (sym (listC-is (3 + N) n (of (valuesOf x′)) (ρ*c N) (k ⊕ [ sub c₁ ] ⊕ [ ix 1 ])))
              (of-past (k ⊕ [ sub c₁ ] ⊕ [ ix 1 ]) (valuesOf x′) rd)))
        where
          ln : IE A → Pos → Table A
          ln x = listC (3 + N) n (of (valuesOf x)) (ρ*c N)

    -- The elaborated source's rows lie past its subscription.
    each-inv = λ N → tab-at n s* Ds adS N

    -- THE READER'S ROWS: each value of the source is the elaborated
    -- source's value at its image, which the shared flatMap keeps; the
    -- lanes' flatMap reads it under its subscription.
    each-row : ∀ {N q a} ⦃ _ : OkAt Sp N ⦄ → TR (S N) q (out a) → TR (Tab n eachS ρ*c c₁ N) (val* N q) (out a)
    each-row {N} {q} {a} x =
      [ (λ ((e′ , y , mt) , _) → proj₁ mt tt |>′ λ (x′ , eq , rd) →
           each-at (shared-row (subst (TR (Tab n s* ρ*s sp* N) (Rel.φ (Out.rel Os) N q)) eq y) (sk y))
             (≺-trans {c₁} {sp*} (part-≺ p* (ix 0 ∷ ix 0 ∷ ix 1 ∷ []) (last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []) refl) (sk y)) rd)
      , (λ sp → ⊥-elim (skip-out (proj₁ sp))) ]′ (Corr.row→ (Rel.corr (Out.rel Os) N) x tt)
      where
        skip-out : out a ≡ skip → ⊥
        skip-out ()
        sk : ∀ {e} → TR (Tab n s* ρ*s sp* N) (Rel.φ (Out.rel Os) N q) e → sp* ≺ Rel.φ (Out.rel Os) N q
        sk y = world-after (InvAt.world (each-inv N) y) (InvAt.real (each-inv N) y)

    -- Where the source is related, a value's lane is subscribed under its
    -- elaborated value.
    st*-val : ∀ {N q a} ⦃ _ : OkAt Sp N ⦄ → TR (S N) q (out a) → st* N q ≡ val* N q ⊕ [ ix 1 ]
    st*-val {N} {q} x = pickAt-t (EachT N) (val* N q) (outAt-t (each-row x))

    -- A lane's trigger, listed off its lawful source, and the lane's
    -- elaborated subscription admissible under it.
    listHotOf : ∀ st → Admits Dc st → HotD Dc (trig st)
    listHotOf st a = listHot n (empty {A = ⊤}) Dc (laneL st) (admits-ix Dc 1 (admits-ix Dc 0 a))

    -- The same, opaque: the listing runs over a closed program, so
    -- normalising it (a `with`'s context, a record's field type) costs
    -- most of a minute each time.
    opaque
      trigD : ∀ st → Admits Dc st → HotD Dc (trig st)
      trigD = listHotOf

    opaque
      unfolding trigD
      laneAdm : ∀ st (a : Admits Dc st) → Admits (den-cons (trigD st a)) (laneX st)
      laneAdm st a = admits-trig n Dc (laneL st) (admits-ix Dc 1 (admits-ix Dc 0 a))

    -- A lane's hots, opaque: the record's field type naming `trigD`
    -- exhausts the heap.
    opaque
      laneDen : ∀ st → Admits Dc st → DenOf (λ N′ → trig st N′ ∷ ρ*c N′)
      laneDen st a = den-cons (trigD st a)

    opaque
      unfolding laneDen

      -- A lane's record, its hots named opaquely.
      to-lane : ∀ {a′ st stE Sl} (adm* : Admits Dc stE)
              → Out n (f a′) ρ ρι⁴ (λ N′ → trig stE N′ ∷ ρ*c N′) (maps env) Sl (lw env) (den-cons (trigD stE adm*)) st (laneX stE)
              → Out n (f a′) ρ ρι⁴ (λ N′ → trig stE N′ ∷ ρ*c N′) (maps env) Sl (lw env) (laneDen stE adm*) st (laneX stE)
      to-lane adm* O = O

    -- A lane related at a cut: its value, its two subscriptions, its
    -- record.
    -- A value's elaborated lane's tables.
    tabE : A → Pos → ℕ → Table (IE B)
    tabE a stE = Tab* n ρι⁴ (f a) (λ N′ → trig stE N′ ∷ ρ*c N′) (laneX stE)

    record LaneRec (N : ℕ) : Set₁ where
      constructor laneRec
      field
        a   : A
        -- The row the lane is seated at: its value's, or the end that
        -- frees it, queued.
        seat : Pos
        stE : Pos
        -- The cuts the lane's pair is aligned at, among them this one
        -- wherever the source is related.
        Sl  : ℕ → Set
        ok  : ⦃ _ : OkAt Sp N ⦄ → OkAt Sl N
        alL : Aligned (maps env) ρ Sl (seat ⊕ [ ix 1 ]) (laneL stE)
        alX : Aligned (maps env) ρ Sl (seat ⊕ [ ix 1 ]) (laneX stE)
        lkX : LinkedOn (maps env) ρ Sl (seat ⊕ [ ix 1 ]) (laneX stE)
        adm : Admits (lw env) (seat ⊕ [ ix 1 ])
        adm* : Admits Dc stE
        lane : Out n (f a) ρ ρι⁴ (λ N′ → trig stE N′ ∷ ρ*c N′) (maps env) Sl (lw env) (laneDen stE adm*) (seat ⊕ [ ix 1 ]) (laneX stE)

      -- Its subscription, its seat's second child.
      st : Pos
      st = seat ⊕ [ ix 1 ]

      -- The lane's plain tables.
      tab : Table B
      tab = Tab n (f a) ρ st N

      -- Its elaborated tables.
      tab* : Table (IE B)
      tab* = tabE a stE N

      -- Its row's image as the lanes' flatMap shows it: read by
      -- `laneˢ`'s reader (a plain `connected`, which shows the hot's row
      -- under its subscription) and emitted where read by `counted`; an
      -- end at its `laneDone`'s, which follows the share's end, the
      -- lane's own.
      outImage endImage : Pos → Pos
      outImage y = Rel.φ (Out.rel lane) N y ⊕ [ sub (readerR stE) ]
      endImage y = (Rel.φ (Out.rel lane) N y ⊕ˡ (sub (readerR stE) ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ last ]

    -- A LANE'S MAP, as the lanes' flatMap shows its rows: an end at its
    -- `laneDone`'s, any other row where `laneˢ`'s reader reads it.
    lφ : ∀ {N} → LaneRec N → Pos → Pos
    lφ R y = if endAt (LaneRec.tab R) y then LaneRec.endImage R y else LaneRec.outImage R y

    -- A lane's put, of a skip or a pin of the lane: the lane's own,
    -- landing on a row of the elaborated lane, placed where `laneˢ`'s
    -- reader reads it or where the share's connect shows it; a pin's on
    -- an elaborated pin, where the share's connect shows it.
    lPut : ∀ {N} → LaneRec N → Pos → Pos → Set
    lPut {N} R y l = (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane R)) N y l′
                       × laneX (LaneRec.stE R) ≼ l′ × (l ≡ l′ ⊕ [ sub (readerR (LaneRec.stE R)) ] ⊎ l ≡ l′ ⊕ [ ix 0 ])
                       × Σ _ λ e* → TR (LaneRec.tab* R) l′ e* × (l ≡ l′ ⊕ [ sub (readerR (LaneRec.stE R)) ] → ¬ e* ≡ end)
                         × (∀ {r} → TR (LaneRec.tab R) y (pin r) → Σ Pos λ p′ → e* ≡ pin p′ × l ≡ l′ ⊕ [ ix 0 ]))
                     × endAt (LaneRec.tab R) y ≡ false
                     × (∀ {e} → TR (LaneRec.tab R) y e → e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r)

    -- A lane's elaborated tables, at any cut.
    ETab : ∀ {N} → LaneRec N → ℕ → Table (IE B)
    ETab R M = Tab n (laneˢ (λ k c′ → laneSrc ρι⁴ (f (LaneRec.a R)) k c′)) ρ*c (LaneRec.stE R) M

    -- Its end's image at any cut.
    endImageAt : ∀ {N} → LaneRec N → ℕ → Pos → Pos
    endImageAt R M y = (Rel.φ (Out.rel (LaneRec.lane R)) M y ⊕ˡ (sub (readerR (LaneRec.stE R)) ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ last ]

    -- THE ELABORATED LANE'S END: where `laneˢ` shows the lane's end, its
    -- `laneDone` taken by the take.
    lane-end-at : ∀ {N} (R : LaneRec N) M ⦃ _ : OkAt (LaneRec.Sl R) M ⦄ {c} → TR (Tab n (f (LaneRec.a R)) ρ (LaneRec.st R) M) c end
                → TR (ETab R M) (endImageAt R M c) end
    lane-end-at {N} R M {c} cx = Lane.lane-end n ρι⁴ (f (LaneRec.a R)) Dc (LaneRec.stE R) (LaneRec.adm* R) M
                     (λ h → elab-undone (3 + M) n ρι⁴ (f (LaneRec.a R)) (h ∷ den Dc M) (λ i → unended env M i))
                     {t = trig (LaneRec.stE R) M} {o′ = laneˢ (λ k c′ → laneSrc ρι⁴ (f (LaneRec.a R)) k c′)} {q = endImageAt R M c}
                     {e = Rel.φ (Out.rel (LaneRec.lane R)) M c} refl refl refl
                     (corr-end (Rel.corr (Out.rel (LaneRec.lane R)) M) cx)

    lane-end-image : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {c} → TR (LaneRec.tab R) c end
                   → TR (Tab n (laneˢ (λ k c′ → laneSrc ρι⁴ (f (LaneRec.a R)) k c′)) ρ*c (LaneRec.stE R) N) (LaneRec.endImage R c) end
    lane-end-image {N} R = lane-end-at R N

    -- A value's lane's facts, under its row: the source's facts at the
    -- row align the lane's pair, at every cut the source shows the same
    -- value's lane there.  Named, so two records of one lane compare by
    -- name.
    valAd : ∀ N {q a} → TR (S N) q (out a) → Admits (lw env) (q ⊕ [ ix 1 ])
    valAd N x = admits-row n s (lw env) ad x

    OkL : ℕ → Pos → ℕ → Set
    OkL N q M = OkAt Sp M × (Σ A λ a′ → TR (S M) q (out a′)) × st* M q ≡ st* N q

    valAlL : ∀ N q → Aligned (maps env) ρ (OkL N q) (q ⊕ [ ix 1 ]) (laneL (st* N q))
    valAlL N q i M ⦃ okAt (ok , (_ , x) , eq) ⦄ =
      subst (λ w → AlignedAt (maps env) ρ M (q ⊕ [ ix 1 ]) (laneL w)) (trans (sym (st*-val ⦃ ok ⦄ x)) eq)
        (λ j → aligned-r* {Ψ = maps env} {ρ = ρ} (aligned-⊕ {Ψ = maps env} {ρ = ρ} (at-only {Ψ = maps env} {ρ = ρ} (RestAt.cuts (Out.rest Os) M ⦃ ok ⦄ x tt)) (ix 1) (sub c₁) (λ ()))
           (ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ []) j M ⦃ okAt refl ⦄) i

    valAlX : ∀ N q → Aligned (maps env) ρ (OkL N q) (q ⊕ [ ix 1 ]) (laneX (st* N q))
    valAlX N q = aligned-r* {Ψ = maps env} {ρ = ρ} (valAlL N q) (laneXt (st* N q))

    -- A LANE SEATED, as whatever subscribes under its value's row is.
    val-seat : ∀ N q M ⦃ _ : OkAt (OkL N q) M ⦄ → Seated (maps env) ρ M (q ⊕ [ ix 1 ]) (laneX (st* N q))
    val-seat N q M ⦃ okAt (ok , (a′ , x) , eq) ⦄ =
      subst (λ w → Seated (maps env) ρ M (q ⊕ [ ix 1 ]) (laneX w)) (trans (sym (st*-val ⦃ ok ⦄ x)) eq)
        (RestAt.own-seat (Out.rest Os) M ⦃ ok ⦄ x tt (nl-ev (Rel.corr (Out.rel Os) M ⦃ ok ⦄) x (λ ())) (ix 1) [] (sub c₁)
          (ix 1 ∷ ix 0 ∷ ix 1 ∷ laneXs (val* M q ⊕ [ ix 1 ])))

    valLkX : ∀ N q → LinkedOn (maps env) ρ (OkL N q) (q ⊕ [ ix 1 ]) (laneX (st* N q))
    valLkX N q M ⦃ okAt (ok , (a′ , x) , eq) ⦄ =
      subst (λ w → Linked (q ⊕ [ ix 1 ]) (laneX w)) (trans (sym (st*-val ⦃ ok ⦄ x)) eq)
        (linked-r* (linked-r (linked-l (RestAt.linked (Out.rest Os) M ⦃ ok ⦄ x tt (nl-ev (Rel.corr (Out.rel Os) M ⦃ ok ⦄) x (λ ()))) (ix 1)) (sub c₁))
           (ix 1 ∷ ix 0 ∷ ix 1 ∷ laneXs (val* M q ⊕ [ ix 1 ])))
      , lv M ⦃ ok ⦄ , val-seat N q M ⦃ okAt (ok , (a′ , x) , eq) ⦄

    -- A value's lane, subscribed under its row.
    valRec : ∀ N → ValAt N → LaneRec N
    valRec N (valAt q a x) = laneRec a q (st* N q) (OkL N q) (λ ⦃ i ⦄ → okAt (i , (a , x) , refl))
      (valAlL N q) (valAlX N q) (valLkX N q) (valAd N x) (stAd* N q) (to-lane (stAd* N q) (
      Ls a (trig (st* N q)) cl-tab sh-tab tt-tab ttD shD clD (trigD (st* N q) (stAd* N q)) (q ⊕ [ ix 1 ]) (laneX (st* N q))
         (valAd N x) (laneAdm (st* N q) (stAd* N q)) (valAlX N q) (valLkX N q)))

    -- A queued lane's facts, under the end of the lane it waited on:
    -- that lane's facts at its end align the pair, the elaborated lane
    -- queued under the end's image, read off the elaborated lane's end.
    qStAt : ∀ {N} (R : LaneRec N) → ℕ → Pos → Σ Pos (Admits Dc)
    qStAt R M c = pickAt (ETab R M) (endImageAt R M c) (endAt (ETab R M) (endImageAt R M c)) (λ h → end , endAt-E (ETab R M) h)
                    (admits-row n (laneˢ (λ k c′ → laneSrc ρι⁴ (f (LaneRec.a R)) k c′)) Dc (LaneRec.adm* R)) (c₁ , ad₁)

    qSt : ∀ {N} (R : LaneRec N) → Pos → Pos
    qSt {N} R c = proj₁ (qStAt R N c)

    qAd* : ∀ {N} (R : LaneRec N) c → Admits Dc (qSt R c)
    qAd* {N} R c = proj₂ (qStAt R N c)

    qSt-end : ∀ {N} (R : LaneRec N) M ⦃ _ : OkAt (LaneRec.Sl R) M ⦄ {c} → TR (Tab n (f (LaneRec.a R)) ρ (LaneRec.st R) M) c end
            → proj₁ (qStAt R M c) ≡ endImageAt R M c ⊕ [ ix 1 ]
    qSt-end R M {c} cx = pickAt-t (ETab R M) (endImageAt R M c) (endAt-I (ETab R M) (lane-end-at R M cx))

    qAd : ∀ {N} (R : LaneRec N) {c} → TR (LaneRec.tab R) c end → Admits (lw env) (c ⊕ [ ix 1 ])
    qAd R cx = admits-row n (f (LaneRec.a R)) (lw env) (LaneRec.adm R) cx

    OkQ : ∀ {N} → LaneRec N → Pos → ℕ → Set
    OkQ {N} R c M = OkAt (LaneRec.Sl R) M × TR (Tab n (f (LaneRec.a R)) ρ (LaneRec.st R) M) c end × proj₁ (qStAt R M c) ≡ qSt R c

    qAlL : ∀ {N} (R : LaneRec N) c → Aligned (maps env) ρ (OkQ R c) (c ⊕ [ ix 1 ]) (laneL (qSt R c))
    qAlL R c i M ⦃ okAt (ok , cx , eq) ⦄ =
      subst (λ w → AlignedAt (maps env) ρ M (c ⊕ [ ix 1 ]) (laneL w)) (trans (sym (qSt-end R M ⦃ ok ⦄ cx)) eq)
        (λ j → aligned-r* {Ψ = maps env} {ρ = ρ} (aligned-⊕ {Ψ = maps env} {ρ = ρ} (at-only {Ψ = maps env} {ρ = ρ} (RestAt.cuts (Out.rest (LaneRec.lane R)) M ⦃ ok ⦄ cx tt))
             (ix 1) (sub (readerR (LaneRec.stE R))) (λ ()))
           (ix 1 ∷ ix 0 ∷ last ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ []) j M ⦃ okAt refl ⦄) i

    qAlX : ∀ {N} (R : LaneRec N) c → Aligned (maps env) ρ (OkQ R c) (c ⊕ [ ix 1 ]) (laneX (qSt R c))
    qAlX R c = aligned-r* {Ψ = maps env} {ρ = ρ} (qAlL R c) (laneXt (qSt R c))

    -- A queued lane, as whatever subscribes under the end it waited on is.
    q-seat : ∀ {N} (R : LaneRec N) c M ⦃ _ : OkAt (OkQ R c) M ⦄ → Seated (maps env) ρ M (c ⊕ [ ix 1 ]) (laneX (qSt R c))
    q-seat R c M ⦃ okAt (ok , cx , eq) ⦄ =
      subst (λ w → Seated (maps env) ρ M (c ⊕ [ ix 1 ]) (laneX w)) (trans (sym (qSt-end R M ⦃ ok ⦄ cx)) eq)
        (RestAt.own-seat (Out.rest (LaneRec.lane R)) M ⦃ ok ⦄ cx tt (nl-ev (Rel.corr (Out.rel (LaneRec.lane R)) M ⦃ ok ⦄) cx (λ ())) (ix 1) []
          (sub (readerR (LaneRec.stE R))) (ix 1 ∷ ix 0 ∷ last ∷ ix 1 ∷ laneXs (endImageAt R M c ⊕ [ ix 1 ])))

    qLkX : ∀ {N} (R : LaneRec N) c → LinkedOn (maps env) ρ (OkQ R c) (c ⊕ [ ix 1 ]) (laneX (qSt R c))
    qLkX R c M ⦃ okAt (ok , cx , eq) ⦄ =
      subst (λ w → Linked (c ⊕ [ ix 1 ]) (laneX w)) (trans (sym (qSt-end R M ⦃ ok ⦄ cx)) eq)
        (linked-r* (linked-r (linked-l (RestAt.linked (Out.rest (LaneRec.lane R)) M ⦃ ok ⦄ cx tt (nl-ev (Rel.corr (Out.rel (LaneRec.lane R)) M ⦃ ok ⦄) cx (λ ()))) (ix 1))
                     (sub (readerR (LaneRec.stE R))))
           (ix 1 ∷ ix 0 ∷ last ∷ ix 1 ∷ laneXs (endImageAt R M c ⊕ [ ix 1 ])))
      , proj₁ (proj₂ (LaneRec.lkX R M ⦃ ok ⦄)) , q-seat R c M ⦃ okAt (ok , cx , eq) ⦄

    -- A value's lane, queued under the end of the lane it waited on.
    queuedRec : ∀ N (R : LaneRec N) {c} → TR (LaneRec.tab R) c end → A → LaneRec N
    queuedRec N R {c} cx a = laneRec a c (qSt R c) (OkQ R c) (λ ⦃ i ⦄ → okAt (LaneRec.ok R ⦃ i ⦄ , cx , refl))
      (qAlL R c) (qAlX R c) (qLkX R c) (qAd R cx) (qAd* R c) (to-lane (qAd* R c) (
      Ls a (trig (qSt R c)) cl-tab sh-tab tt-tab ttD shD clD (trigD (qSt R c) (qAd* R c)) (c ⊕ [ ix 1 ]) (laneX (qSt R c))
         (qAd R cx) (laneAdm (qSt R c) (qAd* R c)) (qAlX R c) (qLkX R c)))

    -- The lane whose table holds a row at `y`: a lane's row need not lie
    -- under its subscription, read off a hot or in a cascade its timer
    -- made.
    holder : ∀ {N} → List (LaneRec N) → Pos → Maybe (LaneRec N)
    holder Rs y = lastWith (λ R → rowAt (LaneRec.tab R) y) Rs

    -- The lane among some that ends at `c`.
    waitedOn : ∀ {N} → List (LaneRec N) → ∀ c → Maybe (Σ (LaneRec N) λ R → TR (LaneRec.tab R) c end)
    waitedOn []       c = nothing
    waitedOn (R ∷ Rs) c with endsAt (LaneRec.tab R) c
    ... | just x  = just (R , x)
    ... | nothing = waitedOn Rs c

    -- Where `each` shows the shared hot's row at `l`: a value (a mark,
    -- the image of a plain skip) by its lane's outer skip, any other
    -- row where the share's reader does.
    srcAt : ℕ → Pos → Pos
    srcAt N l = if outAt (Tab n s* ρ*s sp* N) l then (l ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else l ⊕ [ sub c₁ ]

    -- A source row's image, read through the shared hot.
    srcφ : ℕ → Pos → Pos
    srcφ N k = srcAt N (Rel.φ (Out.rel Os) N k)

    -- Two labels stripped or one, the shared hot's row again.
    src-up : ∀ N l → up (srcAt N l) ≡ l ⊎ ups 2 (srcAt N l) ≡ l
    src-up N l = go (outAt (Tab n s* ρ*s sp* N) l)
      where
        go : ∀ b → up (if b then (l ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else l ⊕ [ sub c₁ ]) ≡ l
                 ⊎ ups 2 (if b then (l ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else l ⊕ [ sub c₁ ]) ≡ l
        go true  = inj₂ (trans (cong up (up-⊕ (l ⊕ [ sub c₁ ]) (ix 0))) (up-⊕ l (sub c₁)))
        go false = inj₁ (up-⊕ l (sub c₁))

    -- THE MERGES' MAP, given each cut's lanes.  A lane row is imaged
    -- through its lane's record at the cut, a lane's put also where
    -- `laneˢ`'s share shows the lane's row, so its pins; the skip a queue leaves past a
    -- lane's end at its end image's; a value's marker at the marker of its
    -- elaborated value; any source row through the shared hot, which
    -- ends where the source does.
    module Tabs (op : FlatOp) (lanes : ∀ N → List (LaneRec N)) where
      -- A row's image, given the lane holding it and the lane ending just
      -- above it.
      rowφ : ∀ N → Pos → Maybe (LaneRec N) → Maybe (LaneRec N) → Pos
      rowφ N y (just R) _        = lφ R y
      rowφ N y nothing  (just R) = LaneRec.endImage R (up y) ⊕ [ ix 0 ]
      rowφ N y nothing  nothing  = if isMarker N y then val* N (up y) ⊕ [ ix 0 ]
                                   else srcφ N y

      ends-above : ∀ {N} → Pos → List (LaneRec N) → Maybe (LaneRec N)
      ends-above y = lastWith (λ R → endAt (LaneRec.tab R) (up y))

      φ′ : ℕ → Pos → Pos
      φ′ N y = rowφ N y (holder (lanes N) y) (ends-above y (lanes N))

      -- A row is late as the lane holding it says, or else a source row
      -- as the source says.
      lateAt : ∀ N → Pos → Maybe (LaneRec N) → Set
      lateAt N y (just R) = Rel.Late (Out.rel (LaneRec.lane R)) N y
      lateAt N y nothing  = (Σ _ λ e → TR (S N) y e) × Rel.Late (Out.rel Os) N y

      Late′ : ℕ → Pos → Set
      Late′ N y = lateAt N y (holder (lanes N) y)

      -- A row is put as the lane holding it says, or else as the source
      -- says of its skip, or a queue's skip past a lane's end on its own
      -- image.
      putAt : ∀ N → Pos → Pos → Maybe (LaneRec N) → Set
      putAt N y l (just R) = lPut R y l
      putAt N y l nothing  = (Σ Pos λ l′ → TR (S N) y skip × Rel.Put (Out.rel Os) N y l′ × l ≡ srcAt N l′ × Σ _ (Cut n s* ρ*s sp* N l′))
                           ⊎ (T (M.is-just (ends-above y (lanes N))) × (Σ _ λ e → TR (P op N) y e) × l ≡ φ′ N y)

      Put′ : ℕ → Pos → Pos → Set
      Put′ N y l = putAt N y l (holder (lanes N) y)
