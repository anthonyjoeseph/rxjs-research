{-# OPTIONS --safe --guardedness #-}

-- RESEARCH SCRATCH: CLEAR TOGETHER, WITH NO PARTNERS.  Today a plain
-- program's boundaries are matched to its elaboration's one by one
-- (`simultaneous.HorizonCorr.Inter.BCorr`).  This asks whether the
-- weaker fact a consumer reads off that matching, a row and its image
-- clear together (`_⇔_` of the two `Clr`), passes through a former by
-- itself.
--
-- A TAKE: yes (`Take.kept`, `Take.made`).  A take drops a boundary only
-- where it drops every row past it, so a surviving row is clear of what
-- the take keeps exactly when clear of all its source's
-- (`TakeClear.clear-kept`); nothing compares a failing value with a
-- boundary across the two sides.
--
-- A CONNECT: only with a crossing (`Conn.body`, `Conn.echo`).  A body's
-- row must lie before the source's boundaries, and a source's row
-- before the body's, on both sides alike (`cross-body`, `cross-echo`).
-- Neither child's own fact says that: each speaks of its own rows.  So
-- the fact has to be stated over rows a term does not own, which is
-- what a matching of boundaries supplies.
module scratch.Together where

open import Data.Bool using (Bool; T; not)
open import Data.List using ([]; [_])
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import denotation.Position using (Pos; ix; inside; _⊕_)
open import denotation.EmissionSet using (Ev; EmissionSet; Unpinned; _≺_; _≼_; module Connecting)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≼-or-≻; ≼-≺-≺; ≺-≼-≺; ≺→≼)
open import denotation.Laws.Worlds using (_⊑_)
open import simultaneous.Horizon using (Tag; free; held; module TakeClear; module ConnBd; past-child; not-T)

infix 1 _⇔_
_⇔_ : Set → Set → Set
A ⇔ B = (A → B) × (B → A)

-- Before every boundary.
Clr : (Pos → Tag → Set) → Pos → Set
Clr Bd k = ∀ {b g} → Bd b g → k ≺ b

-- A row no boundary lies under is clear exactly when its child is.
child→ : ∀ {Bd : Pos → Tag → Set} {q} l → (∀ {b g} → Bd b g → ¬ q ⊑ b) → Clr Bd q → Clr Bd (q ⊕ [ l ])
child→ l gap cl bd = past-child l (cl bd) (gap bd)

child← : ∀ {Bd : Pos → Tag → Set} {q} l → Clr Bd (q ⊕ [ l ]) → Clr Bd q
child← {q = q} l cl {b} bd = ≺-trans {q} {q ⊕ [ l ]} {b} (≺-ext q []) (cl bd)

------------------------------------------------------------------------
-- A take

module Take {A A* : Set} (incl : Bool) (keep : A → Bool) (keep* : A* → Bool)
  (c : ℕ → EmissionSet A) (c* : ℕ → EmissionSet A*) (Bd Bd* : ℕ → Pos → Tag → Set)
  (held-in : ∀ {N b q} → Bd N b (held q) → q ≺ b) (held-in* : ∀ {N b q} → Bd* N b (held q) → q ≺ b)
  (N : ℕ) (φ : Pos → Pos) where

  module P = TakeClear incl keep c Bd held-in
  module Q = TakeClear incl keep* c* Bd* held-in*

  -- The source's own rows.
  Src : Pos → Set
  Src k = Σ (Ev A) λ e → c N k e × Unpinned e

  module _
    -- the source's rows are clear with their images
    (src  : ∀ {k} → Src k → Clr (Bd N) k ⇔ Clr (Bd* N) (φ k))
    -- rows alone: no failure before a row, none before its image; and back
    (nf   : ∀ {k} → Src k → ¬ P.Fl N k → ¬ Q.Fl N (φ k))
    -- no boundary lies under a row, or under its image
    (gap  : ∀ {k b g} → Src k → Bd N b g → ¬ k ⊑ b)
    (gap* : ∀ {k b g} → Src k → Bd* N b g → ¬ φ k ⊑ b)
    where

    -- A row the take passes.
    kept : ∀ {k} → Src k → ¬ P.Fl N k → Clr (P.Bd′ N) k ⇔ Clr (Q.Bd′ N) (φ k)
    kept s nF = (λ cl bd* → proj₁ (src s) (P.clear-kept nF cl) (proj₁ bd*))
              , (λ cl* bd → proj₂ (src s) (Q.clear-kept (nf s nF) cl*) (proj₁ bd))

    -- A row the take makes under the first failing value.
    made : ∀ {q} l l* → Src q → ¬ P.Fl N q → Clr (P.Bd′ N) (q ⊕ [ l ]) ⇔ Clr (Q.Bd′ N) (φ q ⊕ [ l* ])
    made {q} l l* s nF =
        (λ cl bd* → past-child l* (proj₁ (src s) (P.clear-first cl nF (≺-ext q [])) (proj₁ bd*)) (gap* s (proj₁ bd*)))
      , (λ cl* bd → past-child l (proj₂ (src s) (Q.clear-first cl* (nf s nF) (≺-ext (φ q) [])) (proj₁ bd)) (gap s (proj₁ bd)))

------------------------------------------------------------------------
-- A connect's source side, in one program

module SrcSide {A B : Set} (p : Pos) (σ : EmissionSet A) (β : EmissionSet B) (Bdσ : Pos → Tag → Set)
  (held-in : ∀ {b q} → Bdσ b (held q) → q ≺ b) where

  r : Pos
  r = p ⊕ [ ix 1 ]

  Al : Pos → Set
  Al = Connecting.Alive p σ β

  -- The source's boundaries a connect keeps (`ConnBd.CBd`, less the body's).
  data SrcB : Pos → Tag → Set where
    burstB : ∀ {b g} → Bdσ b g → T (inside r b) → SrcB b (held p)
    echoB  : ∀ {b} → Bdσ b free → T (not (inside r b)) → Al b → SrcB b free
    keptB  : ∀ {b q} → Bdσ b (held q) → T (not (inside r b)) → Al q → SrcB b (held q)

  alive-down : ∀ {z w} → w ≼ z → Al z → Al w
  alive-down {z} {w} wz al {c} x = ≼-≺-≺ {w} {z} {c} wz (al x)

  -- A boundary at or before a row the body is alive at is kept.
  keeps : ∀ {b k} g → Bdσ b g → b ≼ k → Al k → Σ Tag (SrcB b)
  keeps {b} {k} free bd bk al with T? (inside r b)
  ... | yes ins = held p , burstB bd ins
  ... | no ni   = free , echoB bd (not-T ni) (alive-down {k} {b} bk al)
  keeps {b} {k} (held q) bd bk al with T? (inside r b)
  ... | yes ins = held p , burstB bd ins
  ... | no ni   = held q , keptB bd (not-T ni) (alive-down {k} {q} (≺→≼ {q} {k} (≺-≼-≺ {q} {b} {k} (held-in bd) bk)) al)

  under : ∀ {b g} → SrcB b g → Σ Tag (Bdσ b)
  under (burstB bd _)  = _ , bd
  under (echoB bd _ _) = _ , bd
  under (keptB bd _ _) = _ , bd

  -- A step the connect echoes is clear of what the connect keeps of its
  -- source exactly when the source's row is clear of all of it.
  echo→ : ∀ k → Al k → Clr SrcB (k ⊕ [ ix 0 ]) → Clr Bdσ k
  echo→ k al cl {b} {g} bd with ≼-or-≻ b k
  ... | inj₂ kb = kb
  ... | inj₁ bk = ≺-trans {k} {k ⊕ [ ix 0 ]} {b} (≺-ext k []) (cl (proj₂ (keeps {b} {k} g bd bk al)))

  echo← : ∀ k → (∀ {b g} → Bdσ b g → ¬ k ⊑ b) → Clr Bdσ k → Clr SrcB (k ⊕ [ ix 0 ])
  echo← k gap cl sb = let (_ , bd) = under sb in past-child (ix 0) (cl bd) (gap bd)

------------------------------------------------------------------------
-- A connect

module Conn {A B A* B* : Set} (p p* : Pos)
  (σ : ℕ → EmissionSet A) (β : ℕ → EmissionSet B) (σ* : ℕ → EmissionSet A*) (β* : ℕ → EmissionSet B*)
  (Bdσ Bdβ Bdσ* Bdβ* : ℕ → Pos → Tag → Set)
  (hin : ∀ {N b q} → Bdσ N b (held q) → q ≺ b) (hin* : ∀ {N b q} → Bdσ* N b (held q) → q ≺ b)
  (N : ℕ) (φβ φσ : Pos → Pos) where

  module P  = ConnBd p σ β Bdσ Bdβ
  module Q  = ConnBd p* σ* β* Bdσ* Bdβ*
  module S  = SrcSide p (σ N) (β N) (Bdσ N) (hin {N})
  module S* = SrcSide p* (σ* N) (β* N) (Bdσ* N) (hin* {N})

  -- The connect's boundaries are its body's and what it keeps of its source.
  split : ∀ {b g} → P.CBd N b g → Bdβ N b g ⊎ S.SrcB b g
  split (P.bodyB bd)       = inj₁ bd
  split (P.burstB bd ins)  = inj₂ (S.burstB bd ins)
  split (P.echoB bd ni al) = inj₂ (S.echoB bd ni al)
  split (P.keptB bd ni al) = inj₂ (S.keptB bd ni al)

  split* : ∀ {b g} → Q.CBd N b g → Bdβ* N b g ⊎ S*.SrcB b g
  split* (Q.bodyB bd)       = inj₁ bd
  split* (Q.burstB bd ins)  = inj₂ (S*.burstB bd ins)
  split* (Q.echoB bd ni al) = inj₂ (S*.echoB bd ni al)
  split* (Q.keptB bd ni al) = inj₂ (S*.keptB bd ni al)

  join : ∀ {b g} → S.SrcB b g → P.CBd N b g
  join (S.burstB bd ins)  = P.burstB bd ins
  join (S.echoB bd ni al) = P.echoB bd ni al
  join (S.keptB bd ni al) = P.keptB bd ni al

  join* : ∀ {b g} → S*.SrcB b g → Q.CBd N b g
  join* (S*.burstB bd ins)  = Q.burstB bd ins
  join* (S*.echoB bd ni al) = Q.echoB bd ni al
  join* (S*.keptB bd ni al) = Q.keptB bd ni al

  BodyRow SrcRow : Pos → Set
  BodyRow k = Σ (Ev B) λ e → β N k e × Unpinned e
  SrcRow k  = Σ (Ev A) λ e → σ N k e × Unpinned e

  -- A BODY'S ROW.  Its own fact carries the body's boundaries; the
  -- source's need the crossing.
  module _
    (tβ : ∀ {k} → BodyRow k → Clr (Bdβ N) k ⇔ Clr (Bdβ* N) (φβ k))
    (cross-body : ∀ {k} → BodyRow k → Clr S.SrcB k ⇔ Clr S*.SrcB (φβ k))
    where

    body : ∀ {k} → BodyRow k → Clr (P.CBd N) k ⇔ Clr (Q.CBd N) (φβ k)
    body {k} x = to , from
      where
        to : Clr (P.CBd N) k → Clr (Q.CBd N) (φβ k)
        to cl bd* with split* bd*
        ... | inj₁ y = proj₁ (tβ x) (λ bd → cl (P.bodyB bd)) y
        ... | inj₂ y = proj₁ (cross-body x) (λ sb → cl (join sb)) y

        from : Clr (Q.CBd N) (φβ k) → Clr (P.CBd N) k
        from cl* bd with split bd
        ... | inj₁ y = proj₂ (tβ x) (λ bd* → cl* (Q.bodyB bd*)) y
        ... | inj₂ y = proj₂ (cross-body x) (λ sb → cl* (join* sb)) y

  -- A STEP THE CONNECT ECHOES.  The source's own fact carries what the
  -- connect keeps of the source; the body's boundaries need the crossing.
  module _
    (tσ : ∀ {k} → SrcRow k → Clr (Bdσ N) k ⇔ Clr (Bdσ* N) (φσ k))
    (al→ : ∀ {k} → SrcRow k → S.Al k → S*.Al (φσ k))
    (gap  : ∀ {k b g} → SrcRow k → Bdσ N b g → ¬ k ⊑ b)
    (gap* : ∀ {k b g} → SrcRow k → Bdσ* N b g → ¬ φσ k ⊑ b)
    (cross-echo : ∀ {k} → SrcRow k → Clr (Bdβ N) (k ⊕ [ ix 0 ]) ⇔ Clr (Bdβ* N) (φσ k ⊕ [ ix 0 ]))
    where

    echo : ∀ {k} → SrcRow k → S.Al k → Clr (P.CBd N) (k ⊕ [ ix 0 ]) ⇔ Clr (Q.CBd N) (φσ k ⊕ [ ix 0 ])
    echo {k} x al = to , from
      where
        to : Clr (P.CBd N) (k ⊕ [ ix 0 ]) → Clr (Q.CBd N) (φσ k ⊕ [ ix 0 ])
        to cl bd* with split* bd*
        ... | inj₁ y = proj₁ (cross-echo x) (λ bd → cl (P.bodyB bd)) y
        ... | inj₂ y = S*.echo← (φσ k) (gap* x) (proj₁ (tσ x) (S.echo→ k al (λ sb → cl (join sb)))) y

        from : Clr (Q.CBd N) (φσ k ⊕ [ ix 0 ]) → Clr (P.CBd N) (k ⊕ [ ix 0 ])
        from cl* bd with split bd
        ... | inj₁ y = proj₂ (cross-echo x) (λ bd* → cl* (Q.bodyB bd*)) y
        ... | inj₂ y = S.echo← k (gap x) (proj₂ (tσ x) (S*.echo→ (φσ k) (al→ x al) (λ sb → cl* (join* sb)))) y

------------------------------------------------------------------------
-- A minimum boundary

-- The rows in scope lie before `f` as their images lie before `f*`.
Btw : (Pos → Set) → (Pos → Pos) → Pos → Pos → Set
Btw Row φ f f* = ∀ {k} → Row k → k ≺ f ⇔ φ k ≺ f*

-- Two pairs whose lesser boundaries fall in different pairs: the two
-- lesser ones are between the same rows.
least : ∀ {Row φ f₁ f₁* f₂ f₂*} → Btw Row φ f₁ f₁* → Btw Row φ f₂ f₂* → f₁ ≼ f₂ → f₂* ≼ f₁* → Btw Row φ f₁ f₂*
least {φ = φ} {f₁} {f₁*} {f₂} {f₂*} b₁ b₂ le le* {k} x =
    (λ lt → proj₁ (b₂ x) (≺-≼-≺ {k} {f₁} {f₂} lt le))
  , (λ lt → proj₂ (b₁ x) (≺-≼-≺ {φ k} {f₂*} {f₁*} lt le*))
