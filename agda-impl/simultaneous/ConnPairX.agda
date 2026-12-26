{-# OPTIONS --safe --guardedness #-}

-- A CONNECT'S PARTNERS CUT ALIKE WHAT ITS PARTS' DO.  `Pair`
-- partners the connect's boundaries; here each pair carries more (`Z`),
-- as its part's pair does: a body boundary's from the body's (`βZ`), a
-- source boundary's from the source's (`σZ`), and the burst, held by the
-- connect itself, from the connect's own position (`pZ`).
module simultaneous.ConnPairX where

open import Level using (Level)
open import Data.Bool using (T; not)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; inside)
open import denotation.Laws.Modulus using (≺→≼)
open import denotation.Laws.Worlds using (_⊑_)
open import simultaneous.Horizon using (Tag; free; held; not-T; T-not)
open import simultaneous.HorizonCorr using (Btw; PB; PA; PW; Own; OwnPut; module Inter)
open import simultaneous.HorizonConn using (Mark; mark; mark-q; ConnParts; module ConnParts; PairOwes; module PairOwes; module ConnPair; module Pair)

module ConnPairX {A B X Y : Set} (Π : ConnParts A B X Y) where
  open ConnParts Π
  open ConnPair Π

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
  -- inside it is never read.  What the partners cut besides is `Sees`.
  record SrcCorr {ℓ : Level} (Xσ : Pos → Pos → Set ℓ) (Sees : Pos → Pos → Set) : Set ℓ where
    field
      to   : ∀ {b g} → Bdσ N b g → Kept b g → Σ Pos λ b* → Σ Tag λ g* → Bdσ* N b* g* × IS.Between b b* × IS.Placed b b* × Sees b b* × Xσ b b* × Home b b*
                                  × (T (not (inside r b)) → IS.TagToX (λ z z* → Xσ z z* × Sees z z*) g g*)
      from : ∀ {b* g*} → Bdσ* N b* g* → Σ Pos λ b → Σ Tag λ g → Bdσ N b g × IS.Between b b* × IS.Placed b b* × Sees b b* × Xσ b b* × Home b b*
                                  × (T (not (inside r* b*)) → IS.TagFromX (λ z z* → Xσ z z* × Sees z z*) g g*)

  -- AN ANNOTATED SOURCE'S PARTNERS ARE THE UNANNOTATED'S (`Bde`, along its
  -- own images `φe` and placements `Pe`), where the annotation orders a
  -- pair as its source does, keeps what the connect keeps, and re-tags
  -- only its burst.
  module Annotated {ℓ : Level} (Xσ : Pos → Pos → Set ℓ) (Bde : Pos → Tag → Set) (φe : Pos → Pos) (Pe : Pos → Pos → Set) where
    module SE = Inter (Own (σ N) Lσ) φe (OwnPut (σ N) Pe) (Bdσ N) Bde

    -- As the unannotated source orders its own partners.
    SrcSees : Pos → Pos → Set
    SrcSees z z* = Mark Bde z* × SE.Between z z* × SE.Placed z z*

    src-corr : SE.BCorrX Xσ
             → (∀ {z z*} → Mark Bde z* → SE.Between z z* → IS.Between z z*)
             → (∀ {z z*} → Mark Bde z* → SE.Between z z* → SE.PutBefore z z* → IS.PutBefore z z*)
             → (∀ {z z*} → Mark Bde z* → SE.Between z z* → SE.PutAfter z z* → IS.PutAfter z z*)
             → (∀ {b b*} → Xσ b b* → Home b b*)
             → (∀ {b g b* g₀} → Bdσ N b g → Kept b g → Bde b* g₀ → SE.Between b b* → Σ Tag λ g* → Bdσ* N b* g* × (T (not (inside r* b*)) → g* ≡ g₀))
             → (∀ {b* g*} → Bdσ* N b* g* → Σ Tag λ g₀ → Bde b* g₀ × (T (not (inside r* b*)) → g* ≡ g₀))
             → SrcCorr Xσ SrcSees
    src-corr C btw pb pa home ann-to ann-from = record
      { to   = λ bd kp → let (b* , g₀ , bd* , bt , ap , x , tg) = SE.BCorrX.to C bd
                             (g* , ab , eq) = ann-to bd kp bd* bt
                             m* = mark bd* ; h = home x
                         in b* , g* , ab , btw m* bt , (pb m* bt (proj₁ ap) , pa m* bt (proj₂ ap)) , (m* , bt , ap) , x , h , λ nin → tagTo bd* tg (eq (not-T (λ i → T-not nin (proj₂ h i))))
      ; from = λ ab → let (_ , bd* , eq) = ann-from ab
                          (b , g , bd , bt , bp , x , tg) = SE.BCorrX.from C bd*
                          m* = mark bd*
                      in b , g , bd , btw m* bt , (pb m* bt (proj₁ bp) , pa m* bt (proj₂ bp)) , (m* , bt , bp) , x , home x , λ nin* → tagFrom bd* tg (eq nin*) }
      where
        tagTo : ∀ {b* g g₀ g*} → Bde b* g₀ → SE.TagToX Xσ g g₀ → g* ≡ g₀ → IS.TagToX (λ z z* → Xσ z z* × SrcSees z z*) g g*
        tagTo _   SE.plain-free        _    = IS.plain-free
        tagTo bd* (SE.both-held bt pw x)  refl =
          IS.both-held (btw (mark-q bd*) bt) (pb (mark-q bd*) bt (proj₁ pw) , pa (mark-q bd*) bt (proj₂ pw)) (x , mark-q bd* , bt , pw)

        tagFrom : ∀ {b* g g₀ g*} → Bde b* g₀ → SE.TagFromX Xσ g g₀ → g* ≡ g₀ → IS.TagFromX (λ z z* → Xσ z z* × SrcSees z z*) g g*
        tagFrom _   SE.elab-free        refl = IS.elab-free
        tagFrom bd* (SE.both-held bt pw x) refl =
          IS.both-held (btw (mark-q bd*) bt) (pb (mark-q bd*) bt (proj₁ pw) , pa (mark-q bd*) bt (proj₂ pw)) (x , mark-q bd* , bt , pw)

  module PairX {ℓσ ℓβ ℓ : Level}
    (Xσ : Pos → Pos → Set ℓσ) (Sees : Pos → Pos → Set) (Cσ : SrcCorr Xσ Sees) (Xβ : Pos → Pos → Set ℓβ) (Cβ : IB.BCorrX Xβ) (Z : Pos → Pos → Set ℓ)
    (βcut : ∀ {z z*} → Xβ z z* → SrcCut z z*)
    (βZ : ∀ {z z*} → Xβ z z* → Z z z*)
    (σZ : ∀ {z z*} → Mark (Bdσ N) z → Mark (Bdσ* N) z* → IS.Between z z* → Xσ z z* → Z z z*)
    (pZ : Z p p*)
    (O : PairOwes Π)
    (gap-src  : ∀ {b g y e} → Bdσ N b g → P.Cc N y e → ¬ y ⊑ b)
    (gap-src* : ∀ {b g y e} → Bdσ* N b g → E.Cc N y e → ¬ y ⊑ b)
    (held-src  : ∀ {b q y e} → Bdσ N b (held q) → P.Cc N y e → ¬ y ⊑ q)
    (held-src* : ∀ {b q y e} → Bdσ* N b (held q) → E.Cc N y e → ¬ y ⊑ q)
    (held-body  : ∀ {b q y e} → Bdβ N b (held q) → P.Cc N y e → ¬ y ⊑ q)
    -- the body's rows and its placements cut each source mark pair alike
    (body-src : ∀ {z z*} → Mark (Bdσ N) z → Mark (Bdσ* N) z* → Xσ z z* → Btw (Own (β N) Lβ) φβ z z*)
    (body-src-put : ∀ {z z*} → Mark (Bdσ N) z → Mark (Bdσ* N) z* → Xσ z z* → Sees z z* → PB (OwnPut (β N) Pβ) z z*)
    (body-src-put← : ∀ {z z*} → Mark (Bdσ N) z → Mark (Bdσ* N) z* → Xσ z z* → Sees z z* → PA (OwnPut (β N) Pβ) z z*)
    where
    open Pair Π O using (lift; liftβ; putC; putC←; at-p; at-p-put; al→; al←; gapc)
    open SrcCorr Cσ renaming (to to toσ; from to fromσ)
    open Inter.BCorrX Cβ renaming (to to toβ; from to fromβ)

    -- Placements, both ways.
    placed : ∀ {z z*} → PW (OwnPut (β N) Pβ) z z* → PW SrcPut z z* → (∀ {y e} → P.Cc N y e → ¬ y ⊑ z) → Mark (E.CBd N) z* → IC.Placed z z*
    placed (bb , ba) (sb , sa) ng m* = putC bb sb m* , putC← ba sa ng

    body-both : ∀ {z z*} → Mark (Bdσ N) z → Mark (Bdσ* N) z* → Xσ z z* → Sees z z* → PW (OwnPut (β N) Pβ) z z*
    body-both m m* x s = body-src-put m m* x s , body-src-put← m m* x s

    -- Partners out of the burst together.
    nin→ : ∀ {b b*} → Home b b* → T (not (inside r b)) → T (not (inside r* b*))
    nin→ h nin = not-T (λ i → T-not nin (proj₂ h i))

    nin← : ∀ {b b*} → Home b b* → T (not (inside r* b*)) → T (not (inside r b))
    nin← h nin* = not-T (λ i → T-not nin* (proj₁ h i))

    tagβ→ : ∀ {b b* g g*} → Bdβ N b g → Bdβ* N b* g* → IB.TagToX Xβ g g* → IC.TagToX Z g g*
    tagβ→ _  _   IB.plain-free        = IC.plain-free
    tagβ→ bd bd* (IB.both-held btw pw x) =
      IC.both-held (liftβ btw (βcut x) (held-body bd) (mark-q (E.bodyB bd*))) (placed pw (proj₂ (βcut x)) (held-body bd) (mark-q (E.bodyB bd*))) (βZ x)

    tagβ← : ∀ {b b* g g*} → Bdβ N b g → Bdβ* N b* g* → IB.TagFromX Xβ g g* → IC.TagFromX Z g g*
    tagβ← _  _   IB.elab-free         = IC.elab-free
    tagβ← bd bd* (IB.both-held btw pw x) =
      IC.both-held (liftβ btw (βcut x) (held-body bd) (mark-q (E.bodyB bd*))) (placed pw (proj₂ (βcut x)) (held-body bd) (mark-q (E.bodyB bd*))) (βZ x)

    to : ∀ {b g} → P.CBd N b g → Σ Pos λ b* → Σ Tag λ g* → E.CBd N b* g* × IC.Between b b* × IC.Placed b b* × Z b b* × IC.TagToX Z g g*
    to (P.bodyB bd) with toβ bd
    ... | b* , g* , bd* , btw , pa , x , tt =
      b* , g* , E.bodyB bd* , liftβ btw (βcut x) (gapc (P.bodyB bd)) (mark (E.bodyB bd*))
      , placed pa (proj₂ (βcut x)) (gapc (P.bodyB bd)) (mark (E.bodyB bd*)) , βZ x , tagβ→ bd bd* tt
    to (P.burstB bd ins) with toσ bd (inj₁ ins)
    ... | b* , g* , bd* , btw , pa , dir , x , h , _ =
      let c* = E.burstB bd* (proj₁ h ins) in
      b* , held p* , c* , lift (body-src (mark bd) (mark bd*) x) btw (gap-src bd) (mark c*)
      , placed (body-both (mark bd) (mark bd*) x dir) pa (gap-src bd) (mark c*) , σZ (mark bd) (mark bd*) btw x , IC.both-held at-p at-p-put pZ
    to (P.echoB bd nin al) with toσ bd (inj₂ (nin , al))
    ... | b* , free , bd* , btw , pa , dir , x , h , _ =
      let c* = E.echoB bd* (nin→ h nin) (al→ (body-src (mark bd) (mark bd*) x) (gap-src* bd*) al) in
      b* , free , c* , lift (body-src (mark bd) (mark bd*) x) btw (gap-src bd) (mark c*)
      , placed (body-both (mark bd) (mark bd*) x dir) pa (gap-src bd) (mark c*) , σZ (mark bd) (mark bd*) btw x , IC.plain-free
    ... | b* , held q* , bd* , btw , pa , dir , x , h , _ =
      let c* = E.keptB bd* (nin→ h nin)
                 (E.alive-down {N} {b*} {q*} (≺→≼ {q*} {b*} (E.BS.held-in {N} {b*} {q*} bd*)) (al→ (body-src (mark bd) (mark bd*) x) (gap-src* bd*) al)) in
      b* , held q* , c* , lift (body-src (mark bd) (mark bd*) x) btw (gap-src bd) (mark c*)
      , placed (body-both (mark bd) (mark bd*) x dir) pa (gap-src bd) (mark c*) , σZ (mark bd) (mark bd*) btw x , IC.plain-free
    to (P.keptB bd nin alq) with toσ bd (inj₂ (nin , alq))
    ... | b* , _ , bd* , btw , pa , dir , x , h , tg with tg nin
    ...   | IS.both-held btwq pwq (xq , dq) =
      let c* = E.keptB bd* (nin→ h nin) (al→ (body-src (mark-q bd) (mark-q bd*) xq) (held-src* bd*) alq) in
      b* , _ , c* , lift (body-src (mark bd) (mark bd*) x) btw (gap-src bd) (mark c*)
      , placed (body-both (mark bd) (mark bd*) x dir) pa (gap-src bd) (mark c*) , σZ (mark bd) (mark bd*) btw x
      , IC.both-held (lift (body-src (mark-q bd) (mark-q bd*) xq) btwq (held-src bd) (mark-q c*))
                     (placed (body-both (mark-q bd) (mark-q bd*) xq dq) pwq (held-src bd) (mark-q c*)) (σZ (mark-q bd) (mark-q bd*) btwq xq)

    from : ∀ {b* g*} → E.CBd N b* g* → Σ Pos λ b → Σ Tag λ g → P.CBd N b g × IC.Between b b* × IC.Placed b b* × Z b b* × IC.TagFromX Z g g*
    from c*@(E.bodyB bd*) with fromβ bd*
    ... | b , g , bd , btw , pb , x , tf =
      b , g , P.bodyB bd , liftβ btw (βcut x) (gapc (P.bodyB bd)) (mark c*)
      , placed pb (proj₂ (βcut x)) (gapc (P.bodyB bd)) (mark c*) , βZ x , tagβ← bd bd* tf
    from c*@(E.burstB bd* ins*) with fromσ bd*
    ... | b , g , bd , btw , pb , dir , x , h , _ =
      b , held p , P.burstB bd (proj₂ h ins*) , lift (body-src (mark bd) (mark bd*) x) btw (gap-src bd) (mark c*)
      , placed (body-both (mark bd) (mark bd*) x dir) pb (gap-src bd) (mark c*) , σZ (mark bd) (mark bd*) btw x , IC.both-held at-p at-p-put pZ
    from c*@(E.echoB bd* nin* al*) with fromσ bd*
    ... | b , free , bd , btw , pb , dir , x , h , _ =
      b , free , P.echoB bd (nin← h nin*) (al← (body-src (mark bd) (mark bd*) x) (gap-src bd) al*)
      , lift (body-src (mark bd) (mark bd*) x) btw (gap-src bd) (mark c*)
      , placed (body-both (mark bd) (mark bd*) x dir) pb (gap-src bd) (mark c*) , σZ (mark bd) (mark bd*) btw x , IC.elab-free
    ... | b , held q , bd , btw , pb , dir , x , h , _ =
      b , held q , P.keptB bd (nin← h nin*)
        (P.alive-down {N} {b} {q} (≺→≼ {q} {b} (P.BS.held-in {N} {b} {q} bd)) (al← (body-src (mark bd) (mark bd*) x) (gap-src bd) al*))
      , lift (body-src (mark bd) (mark bd*) x) btw (gap-src bd) (mark c*)
      , placed (body-both (mark bd) (mark bd*) x dir) pb (gap-src bd) (mark c*) , σZ (mark bd) (mark bd*) btw x , IC.elab-free
    from c*@(E.keptB bd* nin* alq*) with fromσ bd*
    ... | b , _ , bd , btw , pb , dir , x , h , tg with tg nin*
    ...   | IS.both-held btwq pwq (xq , dq) =
      b , _ , P.keptB bd (nin← h nin*) (al← (body-src (mark-q bd) (mark-q bd*) xq) (held-src bd) alq*)
      , lift (body-src (mark bd) (mark bd*) x) btw (gap-src bd) (mark c*)
      , placed (body-both (mark bd) (mark bd*) x dir) pb (gap-src bd) (mark c*) , σZ (mark bd) (mark bd*) btw x
      , IC.both-held (lift (body-src (mark-q bd) (mark-q bd*) xq) btwq (held-src bd) (mark-q c*))
                     (placed (body-both (mark-q bd) (mark-q bd*) xq dq) pwq (held-src bd) (mark-q c*)) (σZ (mark-q bd) (mark-q bd*) btwq xq)

    conn-corrX : IC.BCorrX Z
    conn-corrX = record { to = to ; from = from }
