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
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; inside; ix; _⊕_)
open import denotation.EmissionSet using (Ev; end; EmissionSet; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺→≼)
open import denotation.Laws.Worlds using (_⊑_)
open import simultaneous.Horizon using (Tag; free; held; module Cuts; not-T; T-not)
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

  -- Partners in the burst together.
  Home : Pos → Pos → Set
  Home b b* = (T (inside r b) → T (inside r* b*)) × (T (inside r* b*) → T (inside r b))

  -- What a source boundary waits on: itself, or its holder.
  anchor : Pos → Tag → Pos
  anchor b free     = b
  anchor b (held q) = q

  -- A source boundary the connect keeps: in its burst, or past it while
  -- its body is alive at what the boundary waits on.
  Kept : Pos → Tag → Set
  Kept b g = T (inside r b) ⊎ (T (not (inside r b)) × P.Al N (anchor b g))

  -- THE SOURCE'S PARTNERS, as the connect needs them: of the boundaries it
  -- keeps, in the burst together, and their tags corresponding out of it.
  -- The burst re-tags its boundaries held by the connect, so a source tag
  -- inside it is never read.
  record SrcCorr {ℓ : Level} (Xσ : Pos → Pos → Set ℓ) : Set ℓ where
    field
      to   : ∀ {b g} → Bdσ N b g → Kept b g → Σ Pos λ b* → Σ Tag λ g* → Bdσ* N b* g* × IS.Between b b* × IS.PutAfter b b* × Xσ b b* × Home b b*
                                  × (T (not (inside r b)) → IS.TagToX Xσ g g*)
      from : ∀ {b* g*} → Bdσ* N b* g* → Σ Pos λ b → Σ Tag λ g → Bdσ N b g × IS.Between b b* × IS.PutBefore b b* × Xσ b b* × Home b b*
                                  × (T (not (inside r* b*)) → IS.TagFromX Xσ g g*)

  -- AN ANNOTATED SOURCE'S PARTNERS ARE THE UNANNOTATED'S (`Bde`, along its
  -- own images `φe` and placements `Pe`), where the annotation orders a
  -- pair as its source does, keeps what the connect keeps, and re-tags
  -- only its burst.
  module Annotated {ℓ : Level} (Xσ : Pos → Pos → Set ℓ) (Bde : Pos → Tag → Set) (φe : Pos → Pos) (Pe : Pos → Pos → Set) where
    module SE = Inter (Own (σ N) Lσ) φe (OwnPut (σ N) Pe) (Bdσ N) Bde

    src-corr : SE.BCorrX Xσ
             → (∀ {z z*} → Mark Bde z* → SE.Between z z* → IS.Between z z*)
             → (∀ {z z*} → Mark Bde z* → SE.Between z z* → SE.PutBefore z z* → IS.PutBefore z z*)
             → (∀ {z z*} → Mark Bde z* → SE.Between z z* → SE.PutAfter z z* → IS.PutAfter z z*)
             → (∀ {b b*} → Xσ b b* → Home b b*)
             → (∀ {b g b* g₀} → Bdσ N b g → Kept b g → Bde b* g₀ → SE.Between b b* → Σ Tag λ g* → Bdσ* N b* g* × (T (not (inside r* b*)) → g* ≡ g₀))
             → (∀ {b* g*} → Bdσ* N b* g* → Σ Tag λ g₀ → Bde b* g₀ × (T (not (inside r* b*)) → g* ≡ g₀))
             → SrcCorr Xσ
    src-corr C btw pb pa home ann-to ann-from = record
      { to   = λ bd kp → let (b* , g₀ , bd* , bt , ap , x , tg) = SE.BCorrX.to C bd
                             (g* , ab , eq) = ann-to bd kp bd* bt
                             m* = mark bd* ; h = home x
                         in b* , g* , ab , btw m* bt , pa m* bt ap , x , h , λ nin → tagTo bd* tg (eq (not-T (λ i → T-not nin (proj₂ h i))))
      ; from = λ ab → let (_ , bd* , eq) = ann-from ab
                          (b , g , bd , bt , bp , x , tg) = SE.BCorrX.from C bd*
                          m* = mark bd*
                      in b , g , bd , btw m* bt , pb m* bt bp , x , home x , λ nin* → tagFrom bd* tg (eq nin*) }
      where
        tagTo : ∀ {b* g g₀ g*} → Bde b* g₀ → SE.TagToX Xσ g g₀ → g* ≡ g₀ → IS.TagToX Xσ g g*
        tagTo _   SE.plain-free        _    = IS.plain-free
        tagTo bd* (SE.both-held bt x)  refl = IS.both-held (btw (mark-q bd*) bt) x

        tagFrom : ∀ {b* g g₀ g*} → Bde b* g₀ → SE.TagFromX Xσ g g₀ → g* ≡ g₀ → IS.TagFromX Xσ g g*
        tagFrom _   SE.elab-free        refl = IS.elab-free
        tagFrom bd* (SE.both-held bt x) refl = IS.both-held (btw (mark-q bd*) bt) x

  module PairX {ℓσ ℓβ ℓ : Level}
    (Xσ : Pos → Pos → Set ℓσ) (Cσ : SrcCorr Xσ) (Xβ : Pos → Pos → Set ℓβ) (Cβ : IB.BCorrX Xβ) (Z : Pos → Pos → Set ℓ)
    (βcut : ∀ {z z*} → Xβ z z* → SrcCut z z*)
    (βZ : ∀ {z z*} → Xβ z z* → Z z z*)
    (σZ : ∀ {z z*} → Mark (Bdσ N) z → Mark (Bdσ* N) z* → IS.Between z z* → Xσ z z* → Z z z*)
    (pZ : Z p p*)
    (φc-body : ∀ {k e} → β N k e → φc k ≡ φβ k)
    (φc-echo : ∀ {k e} → σ N k e → φc (k ⊕ [ ix 0 ]) ≡ φσ k ⊕ [ ix 0 ])
    (φc-env : ∀ {k} → Env k → φc k ≡ φσ k)
    (late-body : ∀ {k e} → β N k e → Lβ k → Lc k)
    (late-echo : ∀ {k e} → σ N k e → Lσ k → Lc (k ⊕ [ ix 0 ]))
    (put-split : ∀ {k e l} → P.Cc N k e → Pc k l
               → (Σ (Ev B) λ e′ → β N k e′ × Pβ k l)
               ⊎ (Σ Pos λ j → Σ (Ev A) λ e′ → Σ Pos λ l₀ → σ N j e′ × k ≡ j ⊕ [ ix 0 ] × Pσ j l₀ × l ≡ l₀ ⊕ [ ix 0 ]))
    (img-off : ∀ {k z*} → Own (P.Cc N) Lc k → Mark (E.CBd N) z* → ¬ φc k ⊑ z*)
    (img-after : ∀ {k} → Own (P.Cc N) Lc k → p* ≼ φc k)
    (put-off : ∀ {k e l z*} → P.Cc N k e → Pc k l → Mark (E.CBd N) z* → ¬ l ⊑ z*)
    (gap-src  : ∀ {b g y e} → Bdσ N b g → P.Cc N y e → ¬ y ⊑ b)
    (gap-src* : ∀ {b g y e} → Bdσ* N b g → E.Cc N y e → ¬ y ⊑ b)
    (held-src  : ∀ {b q y e} → Bdσ N b (held q) → P.Cc N y e → ¬ y ⊑ q)
    (held-src* : ∀ {b q y e} → Bdσ* N b (held q) → E.Cc N y e → ¬ y ⊑ q)
    (held-body  : ∀ {b q y e} → Bdβ N b (held q) → P.Cc N y e → ¬ y ⊑ q)
    (body-src : ∀ {z z*} → Mark (Bdσ N) z → Mark (Bdσ* N) z* → IS.Between z z* → Btw (Own (β N) Lβ) φβ z z*)
    (body-src-put : ∀ {z z*} → Mark (Bdσ N) z → Mark (Bdσ* N) z* → IS.PutBefore z z* → PB (OwnPut (β N) Pβ) z z*)
    (body-src-put← : ∀ {z z*} → Mark (Bdσ N) z → Mark (Bdσ* N) z* → IS.PutAfter z z* → PA (OwnPut (β N) Pβ) z z*)
    (end→ : ∀ {c} → β N c end → ¬ Lβ c × β* N (φβ c) end)
    (end← : ∀ {c*} → β* N c* end → Σ Pos λ c → β N c end × ¬ Lβ c × c* ≡ φβ c)
    (rows-after  : ∀ {k e} → P.Cc N k e → p ≺ k)
    (env-p : Btw Env φc p p*)
    where
    open Pair φc-body φc-echo φc-env late-body late-echo put-split img-off img-after put-off body-src end→ end← rows-after env-p
      using (liftβ; liftσ; putC; putC←; at-p; al→; al←; gapc)
    open SrcCorr Cσ renaming (to to toσ; from to fromσ)
    open Inter.BCorrX Cβ renaming (to to toβ; from to fromβ)

    -- Partners out of the burst together.
    nin→ : ∀ {b b*} → Home b b* → T (not (inside r b)) → T (not (inside r* b*))
    nin→ h nin = not-T (λ i → T-not nin (proj₂ h i))

    nin← : ∀ {b b*} → Home b b* → T (not (inside r* b*)) → T (not (inside r b))
    nin← h nin* = not-T (λ i → T-not nin* (proj₁ h i))

    tagβ→ : ∀ {b b* g g*} → Bdβ N b g → Bdβ* N b* g* → IB.TagToX Xβ g g* → IC.TagToX Z g g*
    tagβ→ _  _   IB.plain-free        = IC.plain-free
    tagβ→ bd bd* (IB.both-held btw x) = IC.both-held (liftβ btw (βcut x) (held-body bd) (mark-q (E.bodyB bd*))) (βZ x)

    tagβ← : ∀ {b b* g g*} → Bdβ N b g → Bdβ* N b* g* → IB.TagFromX Xβ g g* → IC.TagFromX Z g g*
    tagβ← _  _   IB.elab-free         = IC.elab-free
    tagβ← bd bd* (IB.both-held btw x) = IC.both-held (liftβ btw (βcut x) (held-body bd) (mark-q (E.bodyB bd*))) (βZ x)

    to : ∀ {b g} → P.CBd N b g → Σ Pos λ b* → Σ Tag λ g* → E.CBd N b* g* × IC.Between b b* × IC.PutAfter b b* × Z b b* × IC.TagToX Z g g*
    to (P.bodyB bd) with toβ bd
    ... | b* , g* , bd* , btw , pa , x , tt =
      b* , g* , E.bodyB bd* , liftβ btw (βcut x) (gapc (P.bodyB bd)) (mark (E.bodyB bd*))
      , putC← pa (proj₂ (proj₂ (βcut x))) (gapc (P.bodyB bd)) , βZ x , tagβ→ bd bd* tt
    to (P.burstB bd ins) with toσ bd (inj₁ ins)
    ... | b* , g* , bd* , btw , pa , x , h , _ =
      let c* = E.burstB bd* (proj₁ h ins) in
      b* , held p* , c* , liftσ (mark bd) (mark bd*) btw (gap-src bd) (mark c*)
      , putC← (body-src-put← (mark bd) (mark bd*) pa) pa (gap-src bd) , σZ (mark bd) (mark bd*) btw x , IC.both-held at-p pZ
    to (P.echoB bd nin al) with toσ bd (inj₂ (nin , al))
    ... | b* , free , bd* , btw , pa , x , h , _ =
      let c* = E.echoB bd* (nin→ h nin) (al→ (body-src (mark bd) (mark bd*) btw) (gap-src* bd*) al) in
      b* , free , c* , liftσ (mark bd) (mark bd*) btw (gap-src bd) (mark c*)
      , putC← (body-src-put← (mark bd) (mark bd*) pa) pa (gap-src bd) , σZ (mark bd) (mark bd*) btw x , IC.plain-free
    ... | b* , held q* , bd* , btw , pa , x , h , _ =
      let c* = E.keptB bd* (nin→ h nin)
                 (E.alive-down {N} {b*} {q*} (≺→≼ {q*} {b*} (E.BS.held-in {N} {b*} {q*} bd*)) (al→ (body-src (mark bd) (mark bd*) btw) (gap-src* bd*) al)) in
      b* , held q* , c* , liftσ (mark bd) (mark bd*) btw (gap-src bd) (mark c*)
      , putC← (body-src-put← (mark bd) (mark bd*) pa) pa (gap-src bd) , σZ (mark bd) (mark bd*) btw x , IC.plain-free
    to (P.keptB bd nin alq) with toσ bd (inj₂ (nin , alq))
    ... | b* , _ , bd* , btw , pa , x , h , tg with tg nin
    ...   | IS.both-held btwq xq =
      let c* = E.keptB bd* (nin→ h nin) (al→ (body-src (mark-q bd) (mark-q bd*) btwq) (held-src* bd*) alq) in
      b* , _ , c* , liftσ (mark bd) (mark bd*) btw (gap-src bd) (mark c*)
      , putC← (body-src-put← (mark bd) (mark bd*) pa) pa (gap-src bd) , σZ (mark bd) (mark bd*) btw x
      , IC.both-held (liftσ (mark-q bd) (mark-q bd*) btwq (held-src bd) (mark-q c*)) (σZ (mark-q bd) (mark-q bd*) btwq xq)

    from : ∀ {b* g*} → E.CBd N b* g* → Σ Pos λ b → Σ Tag λ g → P.CBd N b g × IC.Between b b* × IC.PutBefore b b* × Z b b* × IC.TagFromX Z g g*
    from c*@(E.bodyB bd*) with fromβ bd*
    ... | b , g , bd , btw , pb , x , tf =
      b , g , P.bodyB bd , liftβ btw (βcut x) (gapc (P.bodyB bd)) (mark c*)
      , putC pb (proj₁ (proj₂ (βcut x))) (mark c*) , βZ x , tagβ← bd bd* tf
    from c*@(E.burstB bd* ins*) with fromσ bd*
    ... | b , g , bd , btw , pb , x , h , _ =
      b , held p , P.burstB bd (proj₂ h ins*) , liftσ (mark bd) (mark bd*) btw (gap-src bd) (mark c*)
      , putC (body-src-put (mark bd) (mark bd*) pb) pb (mark c*) , σZ (mark bd) (mark bd*) btw x , IC.both-held at-p pZ
    from c*@(E.echoB bd* nin* al*) with fromσ bd*
    ... | b , free , bd , btw , pb , x , h , _ =
      b , free , P.echoB bd (nin← h nin*) (al← (body-src (mark bd) (mark bd*) btw) (gap-src bd) al*)
      , liftσ (mark bd) (mark bd*) btw (gap-src bd) (mark c*)
      , putC (body-src-put (mark bd) (mark bd*) pb) pb (mark c*) , σZ (mark bd) (mark bd*) btw x , IC.elab-free
    ... | b , held q , bd , btw , pb , x , h , _ =
      b , held q , P.keptB bd (nin← h nin*)
        (P.alive-down {N} {b} {q} (≺→≼ {q} {b} (P.BS.held-in {N} {b} {q} bd)) (al← (body-src (mark bd) (mark bd*) btw) (gap-src bd) al*))
      , liftσ (mark bd) (mark bd*) btw (gap-src bd) (mark c*)
      , putC (body-src-put (mark bd) (mark bd*) pb) pb (mark c*) , σZ (mark bd) (mark bd*) btw x , IC.elab-free
    from c*@(E.keptB bd* nin* alq*) with fromσ bd*
    ... | b , _ , bd , btw , pb , x , h , tg with tg nin*
    ...   | IS.both-held btwq xq =
      b , _ , P.keptB bd (nin← h nin*) (al← (body-src (mark-q bd) (mark-q bd*) btwq) (held-src bd) alq*)
      , liftσ (mark bd) (mark bd*) btw (gap-src bd) (mark c*)
      , putC (body-src-put (mark bd) (mark bd*) pb) pb (mark c*) , σZ (mark bd) (mark bd*) btw x
      , IC.both-held (liftσ (mark-q bd) (mark-q bd*) btwq (held-src bd) (mark-q c*)) (σZ (mark-q bd) (mark-q bd*) btwq xq)

    conn-corrX : IC.BCorrX Z
    conn-corrX = record { to = to ; from = from }
