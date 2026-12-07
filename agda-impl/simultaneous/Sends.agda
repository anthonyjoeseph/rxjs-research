{-# OPTIONS --guardedness #-}

-- ONE LAW FOR WHAT A STREAM SENDS.  A sort of row is a property of a
-- row's position and shape that a quiet row always has, that a row
-- derived from one keeps, and that moves along the call tree's paths.
-- Each former turns rows of a sort into rows of that sort; an invariant
-- about what an elaborated program sends is an instance of the sort, not
-- a statement per former.
module simultaneous.Sends where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Relation.Nullary as Nl

open import denotation.Position using (Pos; _∙_; _⊕_; sub)
open import denotation.EmissionSet using (Ev; out; skip; end; pin)
open import denotation.Laws.Worlds using (W; W⁼; step; timer; join; here; inW; Disj; _⊑_; ⊑-snoc; ⊑-inside; ⊑-refl; ∙-inj)
open import denotation.Laws.Hush using (mono)
open import simultaneous.InstEmit using (InstEmit; instEmit; value; mark; Mark; begin; over; stop; outerOpen; outerClose; laneStart; burstEnd;
  outerDone; laneDone; subscribed; completed)
open import Data.Sum using (_⊎_)

-- A ROW'S SHAPE: what it shows, its payload erased.  `sh-none` is an
-- annotated source's gap row.
data Shape : Set where
  sh-skip sh-end sh-none : Shape
  sh-pin   : Pos → Shape
  sh-value : Pos → Shape
  sh-mark  : Mark → Pos → Shape

shape : ∀ {A} → Ev (InstEmit Pos A) → Shape
shape (out (instEmit (value _) n)) = sh-value n
shape (out (instEmit (mark m) n))  = sh-mark m n
shape skip                         = sh-skip
shape end                          = sh-end
shape (pin r)                      = sh-pin r

ashape : ∀ {R X} → Ev (R × Maybe (InstEmit Pos X)) → Shape
ashape (out (_ , just x))  = shape (out x)
ashape (out (_ , nothing)) = sh-none
ashape skip                = sh-skip
ashape end                 = sh-end
ashape (pin r)             = sh-pin r

-- A mark is a begin or not.
begin? : ∀ m → m ≡ begin ⊎ Nl.¬ (m ≡ begin)
begin? begin        = inj₁ refl
begin? over         = inj₂ λ ()
begin? stop         = inj₂ λ ()
begin? outerOpen    = inj₂ λ ()
begin? outerClose   = inj₂ λ ()
begin? laneStart    = inj₂ λ ()
begin? burstEnd     = inj₂ λ ()
begin? outerDone    = inj₂ λ ()
begin? (laneDone _) = inj₂ λ ()
begin? subscribed   = inj₂ λ ()
begin? completed    = inj₂ λ ()

-- The marks only the top level sends: its subscription's and its
-- completion's.  An elaborated program sends neither.
data Wrap : Mark → Set where
  w-sub  : Wrap subscribed
  w-done : Wrap completed

NoWrap : Shape → Set
NoWrap sh-skip       = ⊤
NoWrap sh-end        = ⊤
NoWrap sh-none       = ⊤
NoWrap (sh-pin _)    = ⊤
NoWrap (sh-value _)  = ⊤
NoWrap (sh-mark m _) = Nl.¬ Wrap m

-- WHAT A ROW CAN CAUSE ONE FORMER UP: itself; anything but a top-level
-- mark, from a value, an end or a gap; and from a mark other than a
-- begin, any mark but a top-level one.  A begin causes only itself.
data Derives : Shape → Shape → Set where
  d-same  : ∀ {s} → Derives s s
  d-value : ∀ {n s} → NoWrap s → Derives (sh-value n) s
  d-end   : ∀ {s} → NoWrap s → Derives sh-end s
  d-none  : ∀ {s} → NoWrap s → Derives sh-none s
  d-mark  : ∀ {m n m′ n′} → Nl.¬ (m ≡ begin) → Nl.¬ Wrap m′ → Derives (sh-mark m n) (sh-mark m′ n′)

-- A SORT OF ROW.  `Clear` marks the positions a row may move below:
-- a row derived under its cause, at a clear cause, keeps the sort.
record Sort : Set₁ where
  field
    Fit    : Pos → Shape → Set
    Clear  : Pos → Set
    fit-skip : ∀ {y} → Fit y sh-skip
    fit-pin  : ∀ {y r} → Fit y (sh-pin r)
    derive : ∀ {y s′ s} → Fit y s′ → Derives s′ s → Fit y s
    up     : ∀ {y y′ s} → Fit y′ s → y ⊑ y′ → Fit y s
    down   : ∀ {w y s} → Clear w → Fit w s → w ⊑ y → Fit y s

-- NOTHING SENT AT THE TOP LEVEL is a sort.
plain-sort : Sort
plain-sort = record
  { Fit    = λ _ s → NoWrap s
  ; Clear  = λ _ → ⊤
  ; fit-skip = tt
  ; fit-pin  = tt
  ; derive = der
  ; up     = λ f _ → f
  ; down   = λ _ f _ → f }
  where
    der : ∀ {s′ s} → NoWrap s′ → Derives s′ s → NoWrap s
    der f d-same        = f
    der _ (d-value nw)  = nw
    der _ (d-end nw)    = nw
    der _ (d-none nw)   = nw
    der _ (d-mark _ nw) = nw

-- An annotated row's top-level marks are its source's.
plain-ann : ∀ {R X} {t : Pos → Ev (R × Maybe (InstEmit Pos X)) → Set}
          → (∀ {y r m n} → t y (out (r , just (instEmit (mark m) n))) → Nl.¬ Wrap m)
          → ∀ {y} e → t y e → NoWrap (ashape e)
plain-ann pl (out (_ , just (instEmit (mark _) _)))  a = pl a
plain-ann pl (out (_ , just (instEmit (value _) _))) a = tt
plain-ann pl (out (_ , nothing))                     a = tt
plain-ann pl skip                                    a = tt
plain-ann pl end                                     a = tt
plain-ann pl (pin _)                                 a = tt

------------------------------------------------------------------------
-- A stream's own world: its steps and timers, and its joins at its own
-- rows, read under no hot row at all.

-- A position above an instant's root is that root.
root-⊑ : ∀ {h i} → h ⊑ (i ∙ []) → (i ∙ []) ⊑ h
root-⊑ {_ ∙ []} (_ , eq) with ∙-inj eq
... | refl , _ = [] , refl
root-⊑ {_ ∙ (_ ∷ _)} (_ , eq) with ∙-inj eq
... | _ , ()

-- NO HOT ROW LIES ABOVE A ROW OF A STREAM'S OWN WORLD unless it lies
-- above the subscription: the first own row below it would be a world
-- row below a hot row.
mutual
  own-clear : ∀ {H p h y} → Disj H p → H h → Nl.¬ (h ⊑ p) → W (λ _ → ⊥) p y → h ⊑ y → ⊥
  own-clear dj hh nh (step {x} {l} x′ pl) hy with ⊑-snoc x hy
  ... | inj₁ hx   = own-clear⁼ dj hh nh x′ hx
  ... | inj₂ refl = dj hh (mono (step x′ pl)) (⊑-inside {x ⊕ [ l ]} (⊑-refl (x ⊕ [ l ])))
  own-clear dj hh nh (timer t x′ lt pl) hy = dj hh (mono (timer t x′ lt pl)) (⊑-inside (root-⊑ hy))
  own-clear dj hh nh (join (inj₁ ()) x′ lt) hy
  own-clear dj hh nh (join {h′} {e} (inj₂ w′) x′ lt) hy with ⊑-snoc h′ hy
  ... | inj₁ hx   = own-clear dj hh nh w′ hx
  ... | inj₂ refl = dj hh (mono (join (inj₂ w′) x′ lt)) (⊑-inside {h′ ⊕ [ sub e ]} (⊑-refl (h′ ⊕ [ sub e ])))

  own-clear⁼ : ∀ {H p h y} → Disj H p → H h → Nl.¬ (h ⊑ p) → W⁼ (λ _ → ⊥) p y → h ⊑ y → ⊥
  own-clear⁼ dj hh nh here    hy = nh hy
  own-clear⁼ dj hh nh (inW w) hy = own-clear dj hh nh w hy

-- A world inside a world is inside it.
mutual
  w-in : ∀ {H p q y} → W⁼ H p q → W H q y → W H p y
  w-in pq (step x pl)           = step (w⁼-in pq x) pl
  w-in pq (timer t x lt pl)     = timer t (w⁼-in pq x) lt pl
  w-in pq (join (inj₁ hh) x lt) = join (inj₁ hh) (w⁼-in pq x) lt
  w-in pq (join (inj₂ w) x lt)  = join (inj₂ (w-in pq w)) (w⁼-in pq x) lt

  w⁼-in : ∀ {H p q y} → W⁼ H p q → W⁼ H q y → W⁼ H p y
  w⁼-in pq here    = pq
  w⁼-in pq (inW w) = inW (w-in pq w)
