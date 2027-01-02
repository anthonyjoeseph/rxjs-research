{-# OPTIONS --safe --guardedness #-}

-- A GENERATABLE PROGRAM: the tree's primitives, with `Tm` wherever the
-- tree takes a function and a finite script wherever it takes a cold.
-- First-order, so it can be generated, printed and sent to another
-- runtime.  `toObs` is the only bridge to the tree, and the tree never
-- sees this module.  A `batch` stands only where the tree lets one
-- (`B`): rxjs has none, so a program compared with it holds none.
--
-- Contexts: `Γ` connects in scope, `Δᵍ` recursion variables bound but not
-- yet usable, `Δ` usable ones, `Θ` values (an element, inside a lane).
-- `μ` binds into `Δᵍ`, and `defer` is the one gate moving `Δᵍ` into `Δ`,
-- so an unguarded self-reference is a type error rather than a hang.
module quickcheck.Code where

open import Data.Empty using (⊥)
open import Data.Unit using (⊤)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; drop; take) renaming (map to mapL)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup) renaming (map to mapAll)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Nat.DivMod using (_%_)
open import Data.Nat.Properties using (m≤m+n)
open import Data.Nat.Show using () renaming (show to showℕ)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.String using (String; intersperse) renaming (_++_ to _⊕_)
open import Relation.Binary.PropositionalEquality using (refl)

import Tree as T
open import Tree using (ObsOf; LaterOf; renameLater)
open import denotation.Events using (From; Frame; From∞; done; quiet; at; emit; close; Timeline; fixed) renaming (ending to endingᵀ)
open import denotation.Position using (Time; tick)
open import library.Programs using (timely; Fixed; fixedˢ)
open import quickcheck.Ty using (Ty; boolᵗ; listᵗ; ⟦_⟧ᵀ; showᵀ)
open import quickcheck.Tm using (Vals; Tm; ⟦_⟧ᵗ; position; showTm)

-- A cold, as data: frames, each a gap of ticks after the one before (the
-- first after subscribe), then complete or not, or play the frames again,
-- forever, a tick after the last.  Gaps, so that every script rises.  A
-- looping script with no frames is silent.  One that `turns` answers by
-- when it is asked: subscribed at tick `n` it begins `n` frames along, the
-- frames before those played last.
record Script (t : Ty) : Set where
  constructor scripted
  field
    turns     : Bool
    frames    : List (ℕ × List ⟦ t ⟧ᵀ)
    completes : Bool
    loops     : Bool

pattern script fs c l = scripted false fs c l

data Code (B E : Set) (Γ Δᵍ Δ Θ : List Ty) : Ty → Set where
  cold      : ∀ {t} → Script t → Code B E Γ Δᵍ Δ Θ t
  -- told as the instant it is subscribed in ends, where `E` allows one
  ending    : ∀ {t} {allowed : E} → Tm Θ t → Code B E Γ Δᵍ Δ Θ t
  empty     : ∀ {t} → Code B E Γ Δᵍ Δ Θ t
  of        : ∀ {t} → List (Tm Θ t) → Code B E Γ Δᵍ Δ Θ t
  map       : ∀ {s t} → Tm (s ∷ Θ) t → Code B E Γ Δᵍ Δ Θ s → Code B E Γ Δᵍ Δ Θ t
  -- the element, then the accumulator
  scan      : ∀ {s t} → Tm (s ∷ t ∷ Θ) t → Tm Θ t → Code B E Γ Δᵍ Δ Θ s → Code B E Γ Δᵍ Δ Θ t
  -- whether inclusive, then the predicate
  takeWhile : ∀ {t} → Bool → Tm (t ∷ Θ) boolᵗ → Code B E Γ Δᵍ Δ Θ t → Code B E Γ Δᵍ Δ Θ t
  -- the lane, over the element
  flatMap   : ∀ {s t} → T.FlatOp → Code B E Γ Δᵍ Δ (s ∷ Θ) t → Code B E Γ Δᵍ Δ Θ s → Code B E Γ Δᵍ Δ Θ t
  -- the second subscribed once the first completes
  concat    : ∀ {t} → Code B E Γ Δᵍ Δ Θ t → Code B E Γ Δᵍ Δ Θ t → Code B E Γ Δᵍ Δ Θ t
  connect   : ∀ {s t} → Code B E Γ Δᵍ Δ Θ s → Code B E (s ∷ Γ) Δᵍ Δ Θ t → Code B E Γ Δᵍ Δ Θ t
  connected : ∀ {t} → t ∈ Γ → Code B E Γ Δᵍ Δ Θ t
  μ         : ∀ {t} → Code B E Γ (t ∷ Δᵍ) Δ Θ t → Code B E Γ Δᵍ Δ Θ t
  var       : ∀ {t} → t ∈ Δ → Code B E Γ Δᵍ Δ Θ t
  defer     : ∀ {t} → Code B E Γ [] (Δᵍ ++ Δ) Θ t → Code B E Γ Δᵍ Δ Θ t
  batch     : ∀ {t} {allowed : B} → Code B E Γ Δᵍ Δ Θ t → Code B E Γ Δᵍ Δ Θ (listᵗ t)

-- A whole program: one rxjs can run; one that may batch; and one that may
-- tell a value as an instant ends, which rxjs runs and no author writes.
Prog Batched Ending : Ty → Set
Prog    = Code ⊥ ⊥ [] [] [] []
Batched = Code ⊤ ⊥ [] [] [] []
Ending  = Code ⊥ ⊤ [] [] [] []

------------------------------------------------------------------------
-- To the tree

⟦_⟧ᴳ : List Ty → List Set
⟦_⟧ᴳ = mapL ⟦_⟧ᵀ

-- How a runtime realises a leaf: a scripted cold, or a value told as the
-- instant ends.
Leaf : Set → (Set → Set₁) → Set₁
Leaf E C = ∀ {t} → Script t ⊎ (E × ⟦ t ⟧ᵀ) → C ⟦ t ⟧ᵀ

-- A recursion variable means the recursive program, not yet unfolded.
Rec : Set → (Set → Set₁) → List Ty → List Ty → Set₁
Rec B C Γ = All λ t → LaterOf B C ⟦ Γ ⟧ᴳ ⟦ t ⟧ᵀ

private
  mem : ∀ {t Γ} → t ∈ Γ → ⟦ t ⟧ᵀ ∈ ⟦ Γ ⟧ᴳ
  mem (here refl) = here refl
  mem (there i)   = there (mem i)

-- FUEL: how many times any one `μ` may unfold along a path.  The
-- unfolded program is infinite, and Agda accepts a knot only when its
-- self-reference is guarded by a copattern, never when passed as an
-- argument; so a program is tested through a finite unfolding, cut at
-- `never`.  Every runtime is handed the SAME cut tree, so a comparison
-- between them is exact, and agreement up to the cut is all a finite
-- trace observes anyway.
mutual
  toObs : ∀ {B E C Γ Δᵍ Δ Θ t} → Leaf E C → ℕ → Code B E Γ Δᵍ Δ Θ t
        → Rec B C Γ Δᵍ → Rec B C Γ Δ → Vals Θ → ObsOf B C ⟦ Γ ⟧ᴳ ⟦ t ⟧ᵀ
  toObs leaf n (cold c)          g d θ = T.cold (leaf (inj₁ c))
  toObs leaf n (ending {allowed = e} x) g d θ = T.cold (leaf (inj₂ (e , ⟦ x ⟧ᵗ θ)))
  toObs leaf n empty           g d θ = T.empty
  toObs leaf n (of ts)           g d θ = T.of (mapL (λ x → ⟦ x ⟧ᵗ θ) ts)
  toObs leaf n (map f s)         g d θ = T.map (λ a → ⟦ f ⟧ᵗ (a ∷ θ)) (toObs leaf n s g d θ)
  toObs leaf n (scan f z s)      g d θ = T.scan (λ acc a → ⟦ f ⟧ᵗ (a ∷ acc ∷ θ)) (⟦ z ⟧ᵗ θ) (toObs leaf n s g d θ)
  toObs leaf n (takeWhile i p s) g d θ = T.takeWhile i (λ a → ⟦ p ⟧ᵗ (a ∷ θ)) (toObs leaf n s g d θ)
  toObs leaf n (flatMap op l s)  g d θ = T.flatMap op (λ a → toObs leaf n l g d (a ∷ θ)) (toObs leaf n s g d θ)
  toObs leaf n (concat s u)      g d θ = T.flatMap (T.mergeᶠ (just 1)) (λ b → if b then toObs leaf n s g d θ else toObs leaf n u g d θ) (T.of (true ∷ false ∷ []))
  toObs leaf n (connect s b)     g d θ = T.connect (toObs leaf n s g d θ) (toObs leaf n b (weaken g) (weaken d) θ)
  toObs leaf n (connected i)     g d θ = T.connected (mem i)
  toObs leaf n (μ c)             g d θ = toObs leaf n c (knot leaf n c g d θ ∷ g) d θ
  toObs leaf n (var i)           g d θ = LaterOf.force (lookup d i)
  toObs leaf n (defer c)         g d θ = T.defer (later leaf n c g d θ)
  toObs leaf n (batch {allowed = b} s) g d θ = T.batch-simultaneous {allowed = b} (toObs leaf n s g d θ)

  -- the recursive program, unfolded only when forced
  knot : ∀ {B E C Γ Δᵍ Δ Θ t} → Leaf E C → ℕ → Code B E Γ (t ∷ Δᵍ) Δ Θ t
       → Rec B C Γ Δᵍ → Rec B C Γ Δ → Vals Θ → LaterOf B C ⟦ Γ ⟧ᴳ ⟦ t ⟧ᵀ
  knot leaf zero    c g d θ .LaterOf.force = T.cold (leaf (inj₁ (script [] false false)))
  knot leaf (suc n) c g d θ .LaterOf.force = toObs leaf n c (knot leaf n c g d θ ∷ g) d θ

  later : ∀ {B E C Γ Δᵍ Δ Θ t} → Leaf E C → ℕ → Code B E Γ [] (Δᵍ ++ Δ) Θ t
        → Rec B C Γ Δᵍ → Rec B C Γ Δ → Vals Θ → LaterOf B C ⟦ Γ ⟧ᴳ ⟦ t ⟧ᵀ
  later leaf n c g d θ .LaterOf.force = toObs leaf n c [] (++⁺ g d) θ

  -- a recursion variable bound outside a `connect` is used inside it
  weaken : ∀ {B C Γ Δ s} → Rec B C Γ Δ → Rec B C (s ∷ Γ) Δ
  weaken = mapAll (renameLater there)

------------------------------------------------------------------------
-- A script as a timeline

-- `rs` is the whole script, played again when it loops.
mutual
  scriptML : ∀ {A} b → List (ℕ × List A) → List (ℕ × List A) → Bool → Bool → From A b
  scriptML b rs []              c     true  = again b rs
  scriptML b rs []              true  false = done
  scriptML b rs []              false false = quiet
  scriptML b rs ((g , xs) ∷ fs) c     l     = at (b + g) (m≤m+n b g) (burst rs xs fs c l)

  again : ∀ {A} b → List (ℕ × List A) → From A b
  again b []              = quiet
  again b ((g , xs) ∷ fs) = at (b + g) (m≤m+n b g) (burst ((g , xs) ∷ fs) xs fs false true)

  burst : ∀ {A t} → List (ℕ × List A) → List A → List (ℕ × List A) → Bool → Bool → Frame A t
  burst {t = t} rs []       fs c l = close λ where .From∞.force → scriptML (suc t) rs fs c l
  burst         rs (x ∷ xs) fs c l = emit x (burst rs xs fs c l)

turned : ∀ {X : Set} → Bool → Time → List X → List X
turned false n fs          = fs
turned true  n []          = []
turned true  n fs@(_ ∷ gs) = drop k fs ++ take k fs
  where k = n % suc (length gs)

-- What a script plays, subscribed at a tick.
plays : ∀ {t} → Script t → Time → From ⟦ t ⟧ᵀ 0
plays (scripted w fs c l) n = scriptML 0 (turned w n fs) (turned w n fs) c l

timeline : ∀ {E} → Leaf E Timeline
timeline (inj₁ s)       = fixed λ p → plays s (tick p)
timeline (inj₂ (_ , a)) = endingᵀ a

authored : Leaf ⊥ (Fixed timely)
authored (inj₁ s)        = fixedˢ (plays s)
authored (inj₂ (() , _))

------------------------------------------------------------------------
-- JSON, for the oracle: a node is an array headed by its constructor,
-- each binder's variable a position counted from the innermost.

private
  showFrames : ∀ t → List (ℕ × List ⟦ t ⟧ᵀ) → List String
  showFrames t []              = []
  showFrames t ((g , xs) ∷ fs) = ("[" ⊕ showℕ g ⊕ "," ⊕ showᵀ (listᵗ t) xs ⊕ "]") ∷ showFrames t fs

  showTms : ∀ {Θ t} → List (Tm Θ t) → List String
  showTms []       = []
  showTms (x ∷ xs) = showTm x ∷ showTms xs

  showOp : T.FlatOp → String
  showOp (T.mergeᶠ nothing)  = "[\"merge\"]"
  showOp (T.mergeᶠ (just n)) = "[\"merge\"," ⊕ showℕ n ⊕ "]"
  showOp T.switchᶠ           = "[\"switch\"]"
  showOp T.exhaustᶠ          = "[\"exhaust\"]"

  showBool : Bool → String
  showBool true  = "true"
  showBool false = "false"

showCode : ∀ {B E Γ Δᵍ Δ Θ} t → Code B E Γ Δᵍ Δ Θ t → String
showCode t (cold (scripted w fs c l)) = "[\"cold\",[" ⊕ intersperse "," (showFrames t fs) ⊕ "]," ⊕ showBool c ⊕ "," ⊕ showBool l ⊕ "," ⊕ showBool w ⊕ "]"
showCode t (ending x)           = "[\"ending\"," ⊕ showTm x ⊕ "]"
showCode t empty                = "[\"empty\"]"
showCode t (of xs)              = "[\"of\",[" ⊕ intersperse "," (showTms xs) ⊕ "]]"
showCode t (map {s} f c)        = "[\"map\"," ⊕ showTm f ⊕ "," ⊕ showCode s c ⊕ "]"
showCode t (scan {s} f z c)     = "[\"scan\"," ⊕ showTm f ⊕ "," ⊕ showTm z ⊕ "," ⊕ showCode s c ⊕ "]"
showCode t (takeWhile i p c)    = "[\"takeWhile\"," ⊕ showBool i ⊕ "," ⊕ showTm p ⊕ "," ⊕ showCode t c ⊕ "]"
showCode t (flatMap {s} op l c) = "[\"flatMap\"," ⊕ showOp op ⊕ "," ⊕ showCode t l ⊕ "," ⊕ showCode s c ⊕ "]"
showCode t (concat c u)           = "[\"concat\"," ⊕ showCode t c ⊕ "," ⊕ showCode t u ⊕ "]"
showCode t (connect {s} c b)    = "[\"connect\"," ⊕ showCode s c ⊕ "," ⊕ showCode t b ⊕ "]"
showCode t (connected i)        = "[\"connected\"," ⊕ showℕ (position i) ⊕ "]"
showCode t (μ c)                = "[\"mu\"," ⊕ showCode t c ⊕ "]"
showCode t (var i)              = "[\"var\"," ⊕ showℕ (position i) ⊕ "]"
showCode t (defer c)            = "[\"defer\"," ⊕ showCode t c ⊕ "]"
showCode _ (batch {t} c)        = "[\"batch\"," ⊕ showCode t c ⊕ "]"
