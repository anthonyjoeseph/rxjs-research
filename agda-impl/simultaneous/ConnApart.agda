{-# OPTIONS --safe --guardedness #-}

-- A CONNECT'S BODY AND ITS SOURCE LIE APART: no body row leads a source
-- row's first child, nor the child it (`conn-apart`); a source position
-- leads a body row only through a source row the body reads
-- (`conn-through`).
module simultaneous.ConnApart where

open import Data.List using ([_]; _∷_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Nat using (_+_)
open import Data.Product using (proj₁; Σ; _×_; _,_)
open import Data.Empty using (⊥)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; sub; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Ev; enter)
open import denotation.Laws.Worlds using (_⊑_; InvAt; ok-step; W; W⁼; Hots; here; plain-ix; inW; step)
open import denotation.Laws.Cut using (capprox; inv-capprox)
import denotation.Laws.Connect as Cn
open import quickcheck.Tabled using (Table)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableDen using (HotD; hev; hlist; DenOf; den; den-ex; tab-at; den-ok; Admits; den-cons)
open import simultaneous.Cut using (Cut)
open import simultaneous.ListTR using (tr-in)
open import simultaneous.Budget using (defers; leaves)

-- WHERE THE SOURCE'S WORLD LEADS A BODY ROW, a source row's lane does: the
-- position leads the source row whose lane the body row lies in.
conn-through : ∀ {Γ A B} (ρ : All Table Γ) (D : DenOf ρ) n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) p (a : Admits D p)
               {t : Table A} (hD : HotD D t) (a′ : Admits (den-cons hD) (p ⊕ [ ix 0 ]))
               (σrow : ∀ {h e} → hev hD h e → enter (capprox (3 + leaves n) (defers n) s (den D)) (p ⊕ [ ix 1 ]) h e)
               → ∀ {q y e} → W⁼ (Hots (den D)) (p ⊕ [ ix 1 ]) q → Cut n b (t ∷ ρ) (p ⊕ [ ix 0 ]) y e → q ⊑ y
               → Σ Pos λ h → Σ Pos λ v → Σ (Ev A) λ e₀ → TR t h e₀ × q ⊑ h × (h ⊕ [ sub v ]) ⊑ y
conn-through ρ D n s b p a hD a′ σrow w x le
  with Cn.Apart.source-leads (hev hD) p (proj₁ a)
         (λ z → InvAt.world (inv-capprox (3 + leaves n) (defers n) s (den D) (den-ok D) (p ⊕ [ ix 1 ]) (ok-step p (proj₁ a))) (σrow z))
         w (inW (InvAt.world (tab-at n b (den-cons hD) a′) x)) le
... | h , v , (e₀ , σh) , qh , hy = h , v , e₀ , hlist hD σh , qh , hy

-- A BODY ROW AND A SOURCE ROW'S FIRST CHILD LIE APART: the body's world
-- leads no source position, and a source position leads the body only
-- through a joined source row, which would lie under another's plain
-- child.
conn-apart : ∀ {Γ A B} (ρ : All Table Γ) (D : DenOf ρ) n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) p (a : Admits D p)
           {t : Table A} (hD : HotD D t) (a′ : Admits (den-cons hD) (p ⊕ [ ix 0 ]))
           (σrow : ∀ {h e} → hev hD h e → enter (capprox (3 + leaves n) (defers n) s (den D)) (p ⊕ [ ix 1 ]) h e)
           → ∀ {y e k e₀} → Cut n b (t ∷ ρ) (p ⊕ [ ix 0 ]) y e → Cut n s ρ (p ⊕ [ ix 1 ]) k e₀
           → ¬ y ⊑ (k ⊕ [ ix 0 ]) × ¬ (k ⊕ [ ix 0 ]) ⊑ y
conn-apart ρ D n s b p a {t} hD a′ σrow {y} {e} {k} {e₀} x z =
  (λ le → Cn.Apart.body-leads (hev hD) p (proj₁ a) σw (inW yw) (inW kw₀) le)
  , (λ le → through (Cn.Apart.source-leads (hev hD) p (proj₁ a) σw (inW kw₀) (inW yw) le))
  where
    I : InvAt (Hots (den D)) (p ⊕ [ ix 1 ]) (enter (capprox (3 + leaves n) (defers n) s (den D)) (p ⊕ [ ix 1 ]))
    I = inv-capprox (3 + leaves n) (defers n) s (den D) (den-ok D) (p ⊕ [ ix 1 ]) (ok-step p (proj₁ a))

    σw : ∀ {h e} → hev hD h e → W (Hots (den D)) (p ⊕ [ ix 1 ]) h
    σw z′ = InvAt.world I (σrow z′)

    yw : W (Hots (den (den-cons hD))) (p ⊕ [ ix 0 ]) y
    yw = InvAt.world (tab-at n b (den-cons hD) a′) x

    kx : enter (capprox (3 + leaves n) (defers n) s (den D)) (p ⊕ [ ix 1 ]) k e₀
    kx = tr-in (3 + leaves n) (defers n) s (den-ex D) (p ⊕ [ ix 1 ]) z

    kw₀ : W (Hots (den D)) (p ⊕ [ ix 1 ]) (k ⊕ [ ix 0 ])
    kw₀ = step (inW (InvAt.world I kx)) plain-ix

    through : ∀ {w} → Cn.Apart.Through (hev hD) p (proj₁ a) σw (k ⊕ [ ix 0 ]) w → ⊥
    through (_ , _ , (_ , σh) , kh , _) = InvAt.under I kx (σrow σh) plain-ix here kh
