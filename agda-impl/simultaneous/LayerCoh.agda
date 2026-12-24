{-# OPTIONS --guardedness #-}

-- THE FLATMAP'S MAP IS ITS LANES' (`flat-coh`): the flatMap's record reads
-- as the lanes' flatMap's re-emitted and the source's pins put (`Over`),
-- so where those two are alike the flatMap's is.  The reading is stated
-- once over the layers' own names, and compared over variables, so no
-- fact about two flatMaps ever unfolds either.
module simultaneous.LayerCoh where

open import Data.Bool using (Bool; if_then_else_)
open import Data.List using ([_]; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.EmissionSet using (Ev; pin)
open import denotation.Events using (Timeline)
open import denotation.Position using (Pos; ix; last; _⊕_)
import quickcheck.Tabled as Tb
open import simultaneous.LayerRest using (flat-rel)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (Rel; Same; same; φ≡; nl→; lt→; put→)
open import simultaneous.TablePos using (Ren; Tab; _⊕ˡ_)
open import simultaneous.TableDen using (Admits; Aligned)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (Coh; EnvR; Full; Out; lw; lw*; maps)
open import simultaneous.TableFlat using (module Flat; module TabRows)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableLayers using (module Layers; module FlatRel; src-coh; core-coh)
open TabRows using (endAt)

-- What the layers add to the lanes' flatMap's map: where its end lies and
-- goes, where its rows are re-emitted, and where the source's pins are.
record Frame : Set₁ where
  field
    atEnd  : ℕ → Pos → Bool
    endImg : ℕ → Pos
    emit   : Pos → Pos
    Listed : ℕ → Pos → Set
    Pinned : ℕ → Pos → Set

-- The layers' puts: the lanes' put re-emitted or shown one label up, and
-- a source pin's.
PutAt : ∀ {A B Sp P₁ Q₁ p c P₂ Q₂ o} → Frame → Rel {B} Sp P₁ Q₁ p c → Rel {A} Sp P₂ Q₂ p o → ℕ → Pos → Pos → Set
PutAt F Rc Ro N k l = (Σ Pos λ l′ → Rel.Put Rc N k l′ × (l ≡ Frame.emit F l′ ⊎ l ≡ l′ ⊕ [ ix 0 ]))
                    ⊎ Frame.Pinned F N k × (Σ Pos λ l′ → Rel.Put Ro N k l′ × l ≡ l′ ⊕ [ ix 0 ])

-- A record as the layers over a lanes' record and a source's.
record Over {A B Sp P Q p p* P₁ Q₁ c P₂ Q₂ o} (F : Frame) (R : Rel {B} Sp P Q p p*) (Rc : Rel {B} Sp P₁ Q₁ p c) (Ro : Rel {A} Sp P₂ Q₂ p o) : Set where
  open Frame F
  field
    φ-at  : ∀ N k → Rel.φ R N k ≡ (if atEnd N k then endImg N else emit (Rel.φ Rc N k))
    late⇒ : ∀ {N k} → Rel.Late R N k → Listed N k × Rel.Late Rc N k
    late⇐ : ∀ {N k} → Listed N k × Rel.Late Rc N k → Rel.Late R N k
    put⇒  : ∀ {N k l} → Rel.Put R N k l → PutAt F Rc Ro N k l
    put⇐  : ∀ {N k l} → PutAt F Rc Ro N k l → Rel.Put R N k l

over-same : ∀ {A B Sp P Q p p* P₁ Q₁ c P₂ Q₂ o Sp′ P′ Q′ p′ p*′ P₁′ Q₁′ c′ P₂′ Q₂′ o′ F}
              {R : Rel {B} Sp P Q p p*} {Rc : Rel {B} Sp P₁ Q₁ p c} {Ro : Rel {A} Sp P₂ Q₂ p o}
              {R′ : Rel {B} Sp′ P′ Q′ p′ p*′} {Rc′ : Rel {B} Sp′ P₁′ Q₁′ p′ c′} {Ro′ : Rel {A} Sp′ P₂′ Q₂′ p′ o′}
          → Over F R Rc Ro → Over F R′ Rc′ Ro′ → ∀ {N y} → Same Rc Rc′ N y → Same Ro Ro′ N y → Same R R′ N y
over-same {F = F} {R} {Rc} {Ro} {R′} {Rc′} {Ro′} O O′ {N} {y} cc sc = same φe nle lte pte
  where
    φe : Rel.φ R N y ≡ Rel.φ R′ N y
    φe = trans (Over.φ-at O N y) (trans (cong (λ z → if Frame.atEnd F N y then Frame.endImg F N else Frame.emit F z) (φ≡ cc)) (sym (Over.φ-at O′ N y)))

    nle : (Rel.Late R N y → _) → Rel.Late R′ N y → _
    nle nl lt = let r , l = Over.late⇒ O′ lt in nl→ cc (λ lt₀ → nl (Over.late⇐ O (r , lt₀))) l

    lte : Rel.Late R N y → Rel.Late R′ N y
    lte l = let r , lc = Over.late⇒ O l in Over.late⇐ O′ (r , lt→ cc lc)

    through : ∀ {l} → PutAt F Rc Ro N y l → PutAt F Rc′ Ro′ N y l
    through (inj₁ (l′ , pu , e))      = inj₁ (l′ , put→ cc pu , e)
    through (inj₂ (rt , l′ , pu , e)) = inj₂ (rt , l′ , put→ sc pu , e)

    pte : ∀ {l} → Rel.Put R N y l → Rel.Put R′ N y l
    pte pu = Over.put⇐ O′ (through (Over.put⇒ O pu))

-- THE FLATMAP'S RECORD READ OVER ITS LANES' AND ITS SOURCE'S.
module Read {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (Fs : Full n s) (Ff : ∀ a → Full n (f a)) (Ffc : ∀ a → Coh n (f a) (Ff a))
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) {Sp} (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
  open FlatRel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* env p p* ad ad* al lk using (Os; Ls; Lc; Rc) public
  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (Pd)
  open Layers n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (module CombTab; reEmit)

  frame : Frame
  frame = record
    { atEnd  = λ N k → endAt (Pd op N) k
    ; endImg = λ N → CombTab.aEnd op Os Ls Lc al lk N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ [])
    ; emit   = reEmit
    ; Listed = λ N k → Σ (Ev B) λ e → TR (Pd op N) k e
    ; Pinned = λ N k → Σ Pos λ r → TR (Tab n s ρ p N) k (pin r) }

  RR = Out.rel (flat-rel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* env p p* ad ad* al lk)
  Ro = Out.rel Os

  -- Field by field, each at a type of its own: compared as one record, the
  -- two maps would compare their proofs too.
  φ-read : ∀ N k → Rel.φ RR N k ≡ (if Frame.atEnd frame N k then Frame.endImg frame N else Frame.emit frame (Rel.φ Rc N k))
  φ-read _ _ = refl

  late-read : ∀ {N k} → Rel.Late RR N k → Frame.Listed frame N k × Rel.Late Rc N k
  late-read x = x

  late-back : ∀ {N k} → Frame.Listed frame N k × Rel.Late Rc N k → Rel.Late RR N k
  late-back x = x

  put-read : ∀ {N k l} → Rel.Put RR N k l → PutAt frame Rc Ro N k l
  put-read x = x

  put-back : ∀ {N k l} → PutAt frame Rc Ro N k l → Rel.Put RR N k l
  put-back x = x

  read : Over frame RR Rc Ro
  read = record { φ-at = φ-read ; late⇒ = late-read ; late⇐ = late-back ; put⇒ = put-read ; put⇐ = put-back }

-- A flatMap's map is its lanes' flatMap's, re-emitted by the combined
-- scan: coherent where the lanes' flatMap is.
flat-coh : ∀ {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
           (Fs : Full n s) (Ff : ∀ a → Full n (f a)) (Ffc : ∀ a → Coh n (f a) (Ff a))
         → Coh n s Fs → Coh n (flatMap op f s) (flat-rel n op f s Fs Ff Ffc)
flat-coh n op f s Fs Ff Ffc cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y =
  over-same X.read across cc sc
  where
    module X  = Read n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E  p p* a  a*  al  lk
    module X′ = Read n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′
    -- The layers add the same under either environment.
    across : Over X.frame X′.RR X′.Rc X′.Ro
    across = X′.read
    cc = core-coh n op f s Fs Ff Ffc cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y
    sc = src-coh n op f s Fs Ff Ffc cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y
