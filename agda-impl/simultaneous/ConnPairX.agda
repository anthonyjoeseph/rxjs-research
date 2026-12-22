{-# OPTIONS --guardedness #-}

-- A CONNECT'S PARTNERS CUT ALIKE WHAT ITS PARTS' DO.  `ConnPair.Pair`
-- partners the connect's boundaries; here each pair carries more (`Z`),
-- as its part's pair does: a body boundary's from the body's (`βZ`), a
-- source boundary's from the source's (`σZ`), and the burst, held by the
-- connect itself, from the connect's own position (`pZ`).
module simultaneous.ConnPairX where

open import Level using (Level)
open import Data.Bool using (T; not)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List using ([_])
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; inside; ix; _⊕_)
open import denotation.EmissionSet using (Ev; end; EmissionSet; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺→≼)
open import denotation.Laws.Worlds using (_⊑_)
open import simultaneous.Horizon using (Tag; free; held; module Cuts)
open import simultaneous.HorizonCorr using (Btw; PB; PA; Own; OwnPut; module Inter)
open import simultaneous.HorizonConn using (Mark; mark; mark-q; module ConnPair)

module ConnPairX {A B X Y : Set} (N : ℕ) (p p* : Pos)
  (σ : ℕ → EmissionSet A) (β : ℕ → EmissionSet B) (Bdσ Bdβ : ℕ → Pos → Tag → Set)
  (Bσ : Cuts.Bounded σ Bdσ) (Bβ : Cuts.Bounded β Bdβ)
  (σ-out : ∀ {N b g} → Bdσ N b g → b ≺ p ⊎ (p ⊕ [ ix 1 ]) ≺ b)
  (σ-held : ∀ {N b q} → Bdσ N b (held q) → T (inside (p ⊕ [ ix 1 ]) b) → (p ⊕ [ ix 1 ]) ≼ q)
  (β-after : ∀ {N c} → β N c end → p ≺ c)
  (gap-sb : ∀ {N b g y e} → Bdσ N b g → β N y e → ¬ y ⊑ b)
  (gap-bs : ∀ {N b g k e} → Bdβ N b g → σ N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ b)
  (σ* : ℕ → EmissionSet X) (β* : ℕ → EmissionSet Y) (Bdσ* Bdβ* : ℕ → Pos → Tag → Set)
  (Bσ* : Cuts.Bounded σ* Bdσ*) (Bβ* : Cuts.Bounded β* Bdβ*)
  (σ-out* : ∀ {N b g} → Bdσ* N b g → b ≺ p* ⊎ (p* ⊕ [ ix 1 ]) ≺ b)
  (σ-held* : ∀ {N b q} → Bdσ* N b (held q) → T (inside (p* ⊕ [ ix 1 ]) b) → (p* ⊕ [ ix 1 ]) ≼ q)
  (β-after* : ∀ {N c} → β* N c end → p* ≺ c)
  (gap-sb* : ∀ {N b g y e} → Bdσ* N b g → β* N y e → ¬ y ⊑ b)
  (gap-bs* : ∀ {N b g k e} → Bdβ* N b g → σ* N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ b)
  (Env : Pos → Set) (EnvPut : Pos → Pos → Set)
  (φσ φβ φc : Pos → Pos) (Lσ Lβ Lc : Pos → Set) (Pσ Pβ Pc : Pos → Pos → Set)
  where
  open ConnPair N p p* σ β Bdσ Bdβ Bσ Bβ σ-out σ-held β-after gap-sb gap-bs σ* β* Bdσ* Bdβ* Bσ* Bβ* σ-out* σ-held* β-after* gap-sb* gap-bs*
    Env EnvPut φσ φβ φc Lσ Lβ Lc Pσ Pβ Pc

  module PairX {ℓσ ℓβ ℓ : Level}
    (Xσ : Pos → Pos → Set ℓσ) (Cσ : IS.BCorrX Xσ) (Xβ : Pos → Pos → Set ℓβ) (Cβ : IB.BCorrX Xβ) (Z : Pos → Pos → Set ℓ)
    (βcut : ∀ {z z*} → Xβ z z* → SrcCut z z*)
    (βZ : ∀ {z z*} → Xβ z z* → Z z z*)
    (σZ : ∀ {z z*} → Mark (Bdσ N) z → Mark (Bdσ* N) z* → IS.Between z z* → Xσ z z* → Z z z*)
    (pZ : Z p p*)
    (φc-body : ∀ {k e} → β N k e → φc k ≡ φβ k)
    (φc-echo : ∀ {k e} → σ N k e → φc (k ⊕ [ ix 0 ]) ≡ φσ k ⊕ [ ix 0 ])
    (φc-env : ∀ {k} → Env k → φc k ≡ φσ k)
    (late-body : ∀ {k} → Lβ k → Lc k)
    (late-echo : ∀ {k} → Lσ k → Lc (k ⊕ [ ix 0 ]))
    (put-split : ∀ {k e l} → P.Cc N k e → Pc k l
               → (Σ (Ev B) λ e′ → β N k e′ × Pβ k l)
               ⊎ (Σ Pos λ j → Σ (Ev A) λ e′ → Σ Pos λ l₀ → σ N j e′ × k ≡ j ⊕ [ ix 0 ] × Pσ j l₀ × l ≡ l₀ ⊕ [ ix 0 ]))
    (img : ∀ {k} → Own (P.Cc N) Lc k → Σ (Ev Y) (E.Cc N (φc k)))
    (put-row : ∀ {k e l} → P.Cc N k e → Pc k l → Σ (Ev Y) (E.Cc N l))
    (gap-src  : ∀ {b g y e} → Bdσ N b g → P.Cc N y e → ¬ y ⊑ b)
    (gap-src* : ∀ {b g y e} → Bdσ* N b g → E.Cc N y e → ¬ y ⊑ b)
    (held-src  : ∀ {b q y e} → Bdσ N b (held q) → P.Cc N y e → ¬ y ⊑ q)
    (held-src* : ∀ {b q y e} → Bdσ* N b (held q) → E.Cc N y e → ¬ y ⊑ q)
    (held-body  : ∀ {b q y e} → Bdβ N b (held q) → P.Cc N y e → ¬ y ⊑ q)
    (held-body* : ∀ {b q y e} → Bdβ* N b (held q) → E.Cc N y e → ¬ y ⊑ q)
    (body-src : ∀ {z z*} → Mark (Bdσ N) z → Mark (Bdσ* N) z* → IS.Between z z* → Btw (Own (β N) Lβ) φβ z z*)
    (body-src-put : ∀ {z z*} → Mark (Bdσ N) z → Mark (Bdσ* N) z* → IS.PutBefore z z* → PB (OwnPut (β N) Pβ) z z*)
    (body-src-put← : ∀ {z z*} → Mark (Bdσ N) z → Mark (Bdσ* N) z* → IS.PutAfter z z* → PA (OwnPut (β N) Pβ) z z*)
    (home→ : ∀ {b b* g g*} → Bdσ N b g → Bdσ* N b* g* → IS.Between b b* → T (inside r b) → T (inside r* b*))
    (home← : ∀ {b b* g g*} → Bdσ N b g → Bdσ* N b* g* → IS.Between b b* → T (inside r* b*) → T (inside r b))
    (end→ : ∀ {c} → β N c end → ¬ Lβ c × β* N (φβ c) end)
    (end← : ∀ {c*} → β* N c* end → Σ Pos λ c → β N c end × ¬ Lβ c × c* ≡ φβ c)
    (rows-after  : ∀ {k e} → P.Cc N k e → p ≺ k)
    (rows-after* : ∀ {k e} → E.Cc N k e → p* ≺ k)
    (env-p : Btw Env φc p p*)
    where
    open Pair (IS.forget Cσ) (IB.weakenX βcut Cβ) φc-body φc-echo φc-env late-body late-echo put-split img put-row
      gap-src gap-src* held-src held-src* held-body held-body* body-src body-src-put body-src-put← home→ home← end→ end←
      rows-after rows-after* env-p
      using (liftβ; liftσ; putC; putC←; at-p; al→; al←; nin→; nin←; gapc; gapc*)
    open Inter.BCorrX Cσ renaming (to to toσ; from to fromσ)
    open Inter.BCorrX Cβ renaming (to to toβ; from to fromβ)

    tagβ→ : ∀ {b b* g g*} → Bdβ N b g → Bdβ* N b* g* → IB.TagToX Xβ g g* → IC.TagToX Z g g*
    tagβ→ _  _   IB.plain-free        = IC.plain-free
    tagβ→ bd bd* (IB.both-held btw x) = IC.both-held (liftβ btw (βcut x) (held-body bd) (held-body* bd*)) (βZ x)

    tagβ← : ∀ {b b* g g*} → Bdβ N b g → Bdβ* N b* g* → IB.TagFromX Xβ g g* → IC.TagFromX Z g g*
    tagβ← _  _   IB.elab-free         = IC.elab-free
    tagβ← bd bd* (IB.both-held btw x) = IC.both-held (liftβ btw (βcut x) (held-body bd) (held-body* bd*)) (βZ x)

    to : ∀ {b g} → P.CBd N b g → Σ Pos λ b* → Σ Tag λ g* → E.CBd N b* g* × IC.Between b b* × IC.PutAfter b b* × Z b b* × IC.TagToX Z g g*
    to (P.bodyB bd) with toβ bd
    ... | b* , g* , bd* , btw , pa , x , tt =
      b* , g* , E.bodyB bd* , liftβ btw (βcut x) (gapc (P.bodyB bd)) (gapc* (E.bodyB bd*))
      , putC← pa (proj₂ (proj₂ (βcut x))) (gapc (P.bodyB bd)) , βZ x , tagβ→ bd bd* tt
    to (P.burstB bd ins) with toσ bd
    ... | b* , g* , bd* , btw , pa , x , _ =
      b* , held p* , E.burstB bd* (home→ bd bd* btw ins) , liftσ (mark bd) (mark bd*) btw (gap-src bd) (gap-src* bd*)
      , putC← (body-src-put← (mark bd) (mark bd*) pa) pa (gap-src bd) , σZ (mark bd) (mark bd*) btw x , IC.both-held at-p pZ
    to (P.echoB bd nin al) with toσ bd
    ... | b* , free , bd* , btw , pa , x , _ =
      b* , free , E.echoB bd* (nin→ bd bd* btw nin) (al→ (body-src (mark bd) (mark bd*) btw) (gap-src* bd*) al)
      , liftσ (mark bd) (mark bd*) btw (gap-src bd) (gap-src* bd*)
      , putC← (body-src-put← (mark bd) (mark bd*) pa) pa (gap-src bd) , σZ (mark bd) (mark bd*) btw x , IC.plain-free
    ... | b* , held q* , bd* , btw , pa , x , _ =
      b* , held q* , E.keptB bd* (nin→ bd bd* btw nin)
        (E.alive-down {N} {b*} {q*} (≺→≼ {q*} {b*} (E.BS.held-in {N} {b*} {q*} bd*)) (al→ (body-src (mark bd) (mark bd*) btw) (gap-src* bd*) al))
      , liftσ (mark bd) (mark bd*) btw (gap-src bd) (gap-src* bd*)
      , putC← (body-src-put← (mark bd) (mark bd*) pa) pa (gap-src bd) , σZ (mark bd) (mark bd*) btw x , IC.plain-free
    to (P.keptB bd nin alq) with toσ bd
    ... | b* , _ , bd* , btw , pa , x , IS.both-held btwq xq =
      b* , _ , E.keptB bd* (nin→ bd bd* btw nin) (al→ (body-src (mark-q bd) (mark-q bd*) btwq) (held-src* bd*) alq)
      , liftσ (mark bd) (mark bd*) btw (gap-src bd) (gap-src* bd*)
      , putC← (body-src-put← (mark bd) (mark bd*) pa) pa (gap-src bd) , σZ (mark bd) (mark bd*) btw x
      , IC.both-held (liftσ (mark-q bd) (mark-q bd*) btwq (held-src bd) (held-src* bd*)) (σZ (mark-q bd) (mark-q bd*) btwq xq)

    from : ∀ {b* g*} → E.CBd N b* g* → Σ Pos λ b → Σ Tag λ g → P.CBd N b g × IC.Between b b* × IC.PutBefore b b* × Z b b* × IC.TagFromX Z g g*
    from (E.bodyB bd*) with fromβ bd*
    ... | b , g , bd , btw , pb , x , tf =
      b , g , P.bodyB bd , liftβ btw (βcut x) (gapc (P.bodyB bd)) (gapc* (E.bodyB bd*))
      , putC pb (proj₁ (proj₂ (βcut x))) (gapc* (E.bodyB bd*)) , βZ x , tagβ← bd bd* tf
    from (E.burstB bd* ins*) with fromσ bd*
    ... | b , g , bd , btw , pb , x , _ =
      b , held p , P.burstB bd (home← bd bd* btw ins*) , liftσ (mark bd) (mark bd*) btw (gap-src bd) (gap-src* bd*)
      , putC (body-src-put (mark bd) (mark bd*) pb) pb (gap-src* bd*) , σZ (mark bd) (mark bd*) btw x , IC.both-held at-p pZ
    from (E.echoB bd* nin* al*) with fromσ bd*
    ... | b , free , bd , btw , pb , x , _ =
      b , free , P.echoB bd (nin← bd bd* btw nin*) (al← (body-src (mark bd) (mark bd*) btw) (gap-src bd) al*)
      , liftσ (mark bd) (mark bd*) btw (gap-src bd) (gap-src* bd*)
      , putC (body-src-put (mark bd) (mark bd*) pb) pb (gap-src* bd*) , σZ (mark bd) (mark bd*) btw x , IC.elab-free
    ... | b , held q , bd , btw , pb , x , _ =
      b , held q , P.keptB bd (nin← bd bd* btw nin*)
        (P.alive-down {N} {b} {q} (≺→≼ {q} {b} (P.BS.held-in {N} {b} {q} bd)) (al← (body-src (mark bd) (mark bd*) btw) (gap-src bd) al*))
      , liftσ (mark bd) (mark bd*) btw (gap-src bd) (gap-src* bd*)
      , putC (body-src-put (mark bd) (mark bd*) pb) pb (gap-src* bd*) , σZ (mark bd) (mark bd*) btw x , IC.elab-free
    from (E.keptB bd* nin* alq*) with fromσ bd*
    ... | b , _ , bd , btw , pb , x , IS.both-held btwq xq =
      b , _ , P.keptB bd (nin← bd bd* btw nin*) (al← (body-src (mark-q bd) (mark-q bd*) btwq) (held-src bd) alq*)
      , liftσ (mark bd) (mark bd*) btw (gap-src bd) (gap-src* bd*)
      , putC (body-src-put (mark bd) (mark bd*) pb) pb (gap-src* bd*) , σZ (mark bd) (mark bd*) btw x
      , IC.both-held (liftσ (mark-q bd) (mark-q bd*) btwq (held-src bd) (held-src* bd*)) (σZ (mark-q bd) (mark-q bd*) btwq xq)

    conn-corrX : IC.BCorrX Z
    conn-corrX = record { to = to ; from = from }
