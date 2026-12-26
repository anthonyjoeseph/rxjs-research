{-# OPTIONS --safe --guardedness #-}

-- WHAT A PROGRAM READS: the environment's entries it reaches through
-- `connected`, outside the connects it opens itself.  The invariant holds
-- under any hots that keep it for every entry read, and an elaborated
-- program reads only its binders.
module simultaneous.InvReads where

open import Data.Bool using (true; false)
import Data.List as L
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (lookup; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (refl; sym; subst)

open import Tree using (Obs; Later; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
import Tree
open import denotation.Position using (root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Den; hot; enter; DenEnv; approx; ⟦_⟧)
open import denotation.Laws.Worlds using (InvD; InvAt; Lawful; _∪ʰ_; inv-widen)
open import denotation.Laws.Worlds.Leaves using (empty-inv; of-inv; spin-inv; map-inv; scan-inv; defer-inv; lim-inv)
open import denotation.Laws.Connect using (connect-inv)
open import denotation.Laws.TakeInv using (takeWhile-inv)
open import denotation.Laws.HotInv using (lawful-hot)
open import denotation.Laws.ColdInv using (cold-inv)
open import denotation.Laws.FlatInv using (flatMap-inv)
open import denotation.Laws.Cut using (capprox; Step; capprox-is; coldN-inv; spinN-inv)
open import simultaneous.SObs using (lone; ext; val; cdone; tick; Part; lanePart; burstPart; outerB; laneB; closeB;
  module Elaborate)
open import simultaneous.HeldComb using (ev)
open import simultaneous.WorldInst using (w-map; w-map⁼)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone
  using (IE; AIE; elab; srcLane; laneSrc; laneˢ; blockˢ; concatˢ; closer; piece; framed; render; branch; own; fed; combined;
  watch; trackers; drops; annotate)

------------------------------------------------------------------------
-- What a program reads

Vars : List Set → Set₁
Vars Γ = ∀ {X} → X ∈ Γ → Set

-- A connect's own hot is read freely.
extᵛ : ∀ {A Γ} → Vars Γ → Vars (A ∷ Γ)
extᵛ U (here _)  = ⊤
extᵛ U (there i) = U i

-- Every entry the `n`th approximant reads satisfies `U`.
Reads : ℕ → ∀ {Γ A} → Vars Γ → Obs Timeline Γ A → Set
Reads n       U (cold c)          = ⊤
Reads n       U empty             = ⊤
Reads n       U (of xs)           = ⊤
Reads n       U (map f s)         = Reads n U s
Reads n       U (scan f z s)      = Reads n U s
Reads n       U (takeWhile i k s) = Reads n U s
Reads n       U (flatMap op f s)  = Reads n U s × (∀ a → Reads n U (f a))
Reads n       U (connect s b)     = Reads n U s × Reads n (extᵛ U) b
Reads n       U (connected i)     = U i
Reads zero    U (defer l)         = ⊤
Reads (suc n) U (defer l)         = Reads n U (Later.force l)

------------------------------------------------------------------------
-- The invariant, under the hots the read entries keep it under

private
  cons-reads : ∀ {Γ A H} {t : EmissionSet A} {ρ : DenEnv Γ} (U : Vars Γ) → Lawful t
             → (∀ {X} (i : X ∈ Γ) → U i → InvD H (lookup ρ i))
             → ∀ {X} (i : X ∈ A ∷ Γ) → extᵛ U i → InvD (H ∪ʰ t) (lookup (hot t ∷ ρ) i)
  cons-reads U L g (here refl) _ = lawful-hot L
  cons-reads {t = t} {ρ} U L g (there i) u = inv-widen {t = t} {d = lookup ρ i} (g i u)

inv-approxʳ : ∀ {Γ A H} n (o : Obs Timeline Γ A) (ρ : DenEnv Γ) (U : Vars Γ) → Reads n U o
            → (∀ {X} (i : X ∈ Γ) → U i → InvD H (lookup ρ i)) → InvD H (approx n o ρ)
inv-approxʳ n       (cold c)          ρ U r g = cold-inv c
inv-approxʳ n       empty             ρ U r g = empty-inv
inv-approxʳ n       (of xs)           ρ U r g = of-inv xs
inv-approxʳ n       (map f s)         ρ U r g = map-inv f {approx n s ρ} (inv-approxʳ n s ρ U r g)
inv-approxʳ n       (scan f z s)      ρ U r g = scan-inv f z {approx n s ρ} (inv-approxʳ n s ρ U r g)
inv-approxʳ n       (takeWhile i k s) ρ U r g = takeWhile-inv i k {approx n s ρ} (inv-approxʳ n s ρ U r g)
inv-approxʳ n       (flatMap op f s)  ρ U (r , rf) g = flatMap-inv op (inv-approxʳ n s ρ U r g) λ a → inv-approxʳ n (f a) ρ U (rf a) g
inv-approxʳ n       (connect s b)     ρ U (r , rb) g =
  connect-inv {s = approx n s ρ} {F = λ h → approx n b (h ∷ ρ)} (inv-approxʳ n s ρ U r g)
    λ {t} L → inv-approxʳ n b (hot t ∷ ρ) (extᵛ U) rb (cons-reads {t = t} {ρ} U L g)
inv-approxʳ n       (connected i)     ρ U r g = g i r
inv-approxʳ zero    (defer l)         ρ U r g = spin-inv
inv-approxʳ (suc n) (defer l)         ρ U r g = defer-inv (inv-approxʳ n (Later.force l) ρ U r g)

-- The cut approximant alike.
opaque
  inv-capproxʳ : ∀ {Γ A H} N n (o : Obs Timeline Γ A) (ρ : DenEnv Γ) (U : Vars Γ) → Reads n U o
               → (∀ {X} (i : X ∈ Γ) → U i → InvD H (lookup ρ i)) → InvD H (capprox N n o ρ)

  -- One former deep.
  inv-step : ∀ {Γ A H} N n (o : Obs Timeline Γ A) (ρ : DenEnv Γ) (U : Vars Γ) → Reads n U o
               → (∀ {X} (i : X ∈ Γ) → U i → InvD H (lookup ρ i)) → InvD H (Step N n o ρ)

  inv-capproxʳ {H = H} N n o ρ U r g = subst (InvD H) (sym (capprox-is N n o ρ)) (inv-step N n o ρ U r g)

  inv-step N n       (cold c)          ρ U r g = coldN-inv N c
  inv-step N n       empty             ρ U r g = empty-inv
  inv-step N n       (of xs)           ρ U r g = of-inv xs
  inv-step N n       (map f s)         ρ U r g = map-inv f {capprox N n s ρ} (inv-capproxʳ N n s ρ U r g)
  inv-step N n       (scan f z s)      ρ U r g = scan-inv f z {capprox N n s ρ} (inv-capproxʳ N n s ρ U r g)
  inv-step N n       (takeWhile i k s) ρ U r g = takeWhile-inv i k {capprox N n s ρ} (inv-capproxʳ N n s ρ U r g)
  inv-step N n       (flatMap op f s)  ρ U (r , rf) g =
    flatMap-inv op (inv-capproxʳ N n s ρ U r g) λ a → inv-capproxʳ N n (f a) ρ U (rf a) g
  inv-step N n       (connect s b)     ρ U (r , rb) g =
    connect-inv {s = capprox N n s ρ} {F = λ h → capprox N n b (h ∷ ρ)} (inv-capproxʳ N n s ρ U r g)
      λ {t} L → inv-capproxʳ N n b (hot t ∷ ρ) (extᵛ U) rb (cons-reads {t = t} {ρ} U L g)
  inv-step N n       (connected i)     ρ U r g = g i r
  inv-step N zero    (defer l)         ρ U r g = spinN-inv N
  inv-step N (suc n) (defer l)         ρ U r g = defer-inv (inv-capproxʳ N n (Later.force l) ρ U r g)

inv-⟦⟧ʳ : ∀ {Γ A H} (o : Obs Timeline Γ A) (ρ : DenEnv Γ) (U : Vars Γ) → (∀ n → Reads n U o)
        → (∀ {X} (i : X ∈ Γ) → U i → InvD H (lookup ρ i)) → InvD H (⟦ o ⟧ ρ)
inv-⟦⟧ʳ (cold c)          ρ U r g = cold-inv c
inv-⟦⟧ʳ empty             ρ U r g = empty-inv
inv-⟦⟧ʳ (of xs)           ρ U r g = of-inv xs
inv-⟦⟧ʳ (map f s)         ρ U r g = map-inv f {⟦ s ⟧ ρ} (inv-⟦⟧ʳ s ρ U r g)
inv-⟦⟧ʳ (scan f z s)      ρ U r g = scan-inv f z {⟦ s ⟧ ρ} (inv-⟦⟧ʳ s ρ U r g)
inv-⟦⟧ʳ (takeWhile i k s) ρ U r g = takeWhile-inv i k {⟦ s ⟧ ρ} (inv-⟦⟧ʳ s ρ U r g)
inv-⟦⟧ʳ (flatMap op f s)  ρ U r g =
  flatMap-inv op (inv-⟦⟧ʳ s ρ U (λ n → proj₁ (r n)) g) λ a → inv-⟦⟧ʳ (f a) ρ U (λ n → proj₂ (r n) a) g
inv-⟦⟧ʳ (connect s b)     ρ U r g =
  connect-inv {s = ⟦ s ⟧ ρ} {F = λ h → ⟦ b ⟧ (h ∷ ρ)} (inv-⟦⟧ʳ s ρ U (λ n → proj₁ (r n)) g)
    λ {t} L → inv-⟦⟧ʳ b (hot t ∷ ρ) (extᵛ U) (λ n → proj₂ (r n)) (cons-reads {t = t} {ρ} U L g)
inv-⟦⟧ʳ (connected i)     ρ U r g = g i (r zero)
inv-⟦⟧ʳ (defer l)         ρ U r g = lim-inv {c = λ n → approx n (defer l) ρ} λ n → inv-approxʳ n (defer l) ρ U (r n) g

-- Either reading.
inv-evʳ : ∀ m {Γ A H} (o : Obs Timeline Γ A) (ρ : DenEnv Γ) (U : Vars Γ) → (∀ n → Reads n U o)
        → (∀ {X} (i : X ∈ Γ) → U i → InvD H (lookup ρ i)) → InvD H (ev m o ρ)
inv-evʳ nothing  o ρ U r g = inv-⟦⟧ʳ o ρ U r g
inv-evʳ (just n) o ρ U r g = inv-approxʳ n o ρ U (r n) g

-- The same hots, spelt two ways.
inv-iff : ∀ {A H H′} {d : Den A} → (∀ {h} → H h → H′ h) → (∀ {h} → H′ h → H h) → InvD H d → InvD H′ d
inv-iff {H = H} {H′} {d} f g I p (rp , dj) = record
  { world  = λ x → w-map f (InvAt.world J x)
  ; real   = InvAt.real J
  ; func   = InvAt.func J
  ; flat   = InvAt.flat J
  ; burst  = λ c y cy → let (w , ww , i , i′) = InvAt.burst J c y cy in w , w-map⁼ f ww , i , i′
  ; under  = λ q y pl w le → InvAt.under J q y pl (w-map⁼ g w) le
  ; quiet  = InvAt.quiet J
  ; pinned = λ x → let (ww , i) = InvAt.pinned J x in w-map⁼ f ww , i
  }
  where
    J : InvAt H p (enter d p)
    J = I p (rp , λ hh w i → dj (f hh) (w-map f w) i)

------------------------------------------------------------------------
-- An elaborated program reads only its binders

private
  concat-r : ∀ {n Γ X} {U : Vars Γ} {s t : Obs Timeline Γ X} → Reads n U s → Reads n U t → Reads n U (concatˢ s t)
  concat-r rs rt = tt , λ { true → rs ; false → rt }

  merge-r : ∀ {n Γ X} {U : Vars Γ} {s t : Obs Timeline Γ X} → Reads n U s → Reads n U t → Reads n U (Tree.merge s t)
  merge-r rs rt = tt , λ { true → rs ; false → rt }

  render-r : ∀ {n Γ A} {U : Vars Γ} x → Reads n U (render {Γ} {A} x)
  render-r (false , val a) = tt
  render-r (true  , val a) = tt , λ _ → tt
  render-r (true  , cdone) = tt
  render-r (false , cdone) = tt
  render-r (true  , tick)  = tt
  render-r (false , tick)  = tt

  piece-r : ∀ {n Θ B} {U : Vars Θ} k i → Reads n (extᵛ {IE B} U) (piece {Θ} {B} k i)
  piece-r lanePart  0                   = tt
  piece-r burstPart 0                   = tt
  piece-r lanePart  1                   = tt
  piece-r burstPart 1                   = tt
  piece-r lanePart  2                   = tt
  piece-r burstPart 2                   = tt
  piece-r lanePart  (suc (suc (suc _))) = tt
  piece-r burstPart (suc (suc (suc _))) = tt

  closer-r : ∀ {n Δ A B} {U : Vars Δ} → Reads n (extᵛ {IE A} U) (closer {Δ} {A} {B})
  closer-r = concat-r (tt , λ _ → tt) tt

  branch-r : ∀ {n Δ A B} {U : Vars Δ} b → Reads n (extᵛ (extᵛ (extᵛ U))) (branch {Δ} {A} {B} b)
  branch-r outerB = tt
  branch-r laneB  = tt
  branch-r closeB = tt

  combined-r : ∀ {n Δ A B} {U : Vars Δ} op {tk} → Reads n (extᵛ (extᵛ (extᵛ U))) tk → Reads n (extᵛ (extᵛ (extᵛ U))) (combined {Δ} {A} {B} op tk)
  combined-r op rtk = (tt , λ { true → rtk ; false → concat-r (tt , λ b → branch-r b) tt }) , λ _ → tt

  ext-h : ∀ {A Γ Δ} {U : Vars Δ} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → (∀ {X} (i : X ∈ Γ) → U (ρ (∈-map⁺ AIE i)))
        → ∀ {X} (i : X ∈ A ∷ Γ) → extᵛ U (ext ρ (∈-map⁺ AIE i))
  ext-h ρ h (here refl) = tt
  ext-h ρ h (there i)   = h i

-- The watch reads the binders it is handed.
trackers-r : ∀ {n Δ} {U : Vars Δ} Γ i (r : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → (∀ {X} (j : X ∈ Γ) → U (r (∈-map⁺ AIE j)))
           → Reads n U (trackers Γ i r)
trackers-r []      i r h = tt
trackers-r (X ∷ Γ) i r h = merge-r (h (here refl)) (trackers-r Γ (suc i) (λ j → r (there j)) (λ j → h (there j)))

drops-r : ∀ {n Δ} {U : Vars Δ} Γ i (r : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → (∀ {X} (j : X ∈ Γ) → U (r (∈-map⁺ AIE j)))
        → Reads n U (drops Γ i r)
drops-r []      i r h = tt
drops-r (X ∷ Γ) i r h = merge-r (concat-r (h (here refl) , λ _ → tt) tt) (drops-r Γ (suc i) (λ j → r (there j)) (λ j → h (there j)))

watch-r : ∀ {n Δ} {U : Vars Δ} Γ (r : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → (∀ {X} (j : X ∈ Γ) → U (r (∈-map⁺ AIE j)))
        → Reads n U (watch Γ r)
watch-r Γ r h = merge-r (trackers-r Γ 0 r h) (drops-r Γ 0 r h)

-- A lane reads what its parts read.
lane-r : ∀ {n Θ B} {U : Vars Θ} (x : Part → _ → Obs Timeline (⊤ ∷ Θ) (IE B)) → (∀ k c → Reads n (extᵛ U) (x k c))
       → Reads n U (laneˢ x)
lane-r {n} {U = U} x rx = tt , λ k → tt , ((tt , rx k) , (tt , λ i → piece-r {n} {U = extᵛ U} k i))

-- An annotated source reads what the source reads.
ann-reads : ∀ {n Γ X} {U : Vars Γ} {s : Obs Timeline Γ (IE X)} → Reads n U s → Reads n U (annotate s)
ann-reads r = r , concat-r tt tt

mutual
  elab-reads : ∀ n {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (o : Obs Timeline Γ A) (U : Vars Δ)
             → (∀ {X} (i : X ∈ Γ) → U (ρ (∈-map⁺ AIE i))) → Reads n U (elab ρ o)
  elab-reads n       ρ (cold c)          U h = merge-r (concat-r tt tt) tt , render-r
  elab-reads n       ρ empty             U h = tt
  elab-reads n       ρ (of xs)           U h = tt
  elab-reads n       ρ (map f s)         U h = elab-reads n ρ s U h
  elab-reads n       ρ (scan f z s)      U h = elab-reads n ρ s U h
  elab-reads n       ρ (takeWhile i k s) U h = elab-reads n ρ s U h
  elab-reads n {Γ}   ρ (flatMap op f s)  U h =
    tt , ((tt , src-reads n ρ s U h) ,
          (closer-r {n} {U = extᵛ U} ,
           (((tt , λ _ → tt) ,
             λ a → lane-r {n} {U = extᵛ (extᵛ (extᵛ U))} (λ k c → laneSrc (λ i → there (there (there (there (ρ i))))) (f a) k c)
                     λ k c → lsrc-reads n (λ i → there (there (there (there (ρ i))))) (f a) (extᵛ (extᵛ (extᵛ U))) h k c) ,
            combined-r {n} {U = extᵛ U} op {watch Γ (λ i → there (there (there (there (ρ i)))))}
              (watch-r {n} {U = extᵛ (extᵛ (extᵛ (extᵛ U)))} Γ (λ i → there (there (there (there (ρ i))))) h))))
  elab-reads n       ρ (connect s b)     U h = ann-reads {s = elab ρ s} (elab-reads n ρ s U h) , elab-reads n (ext ρ) b (extᵛ U) (ext-h ρ h)
  elab-reads n       ρ (connected i)     U h = h i , λ _ → tt , λ _ → tt
  elab-reads zero    ρ (defer l)         U h = tt
  elab-reads (suc n) ρ (defer l)         U h = elab-reads n ρ (Later.force l) U h

  -- A flatMap's outer: the trigger's lane, or the elaborated outer.
  src-reads : ∀ n {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (U : Vars Δ)
            → (∀ {X} (i : X ∈ Γ) → U (ρ (∈-map⁺ AIE i))) → ∀ c → Reads n (extᵛ U) (srcLane ρ s c)
  src-reads n ρ s U h true  = tt , λ _ → tt
  src-reads n ρ s U h false = elab-reads n (λ i → there (ρ i)) s (extᵛ U) h

  -- A lane's part: its block, the elaborated lane, or nothing.
  lsrc-reads : ∀ n {Γ Θ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ ⊤ ∷ Θ) (o : Obs Timeline Γ A) (U : Vars Θ)
             → (∀ {X} (i : X ∈ Γ) → extᵛ U (ρ (∈-map⁺ AIE i))) → ∀ k c → Reads n (extᵛ U) (laneSrc ρ o k c)
  lsrc-reads n ρ o U h k         true  = tt , λ _ → tt
  lsrc-reads n ρ o U h lanePart  false = elab-reads n ρ o (extᵛ U) h
  lsrc-reads n ρ o U h burstPart false = tt
