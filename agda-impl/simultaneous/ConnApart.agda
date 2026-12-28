{-# OPTIONS --safe --guardedness #-}

-- A CONNECT'S BODY AND ITS SOURCE LIE APART: no body row leads a source
-- row's first child, nor the child it (`conn-apart`); a source position
-- leads a body row only through a source row the body reads
-- (`conn-through`).
module simultaneous.ConnApart where

open import Data.List using ([_]; _∷_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Empty using (⊥)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; sub; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Ev; enter)
open import denotation.Laws.Worlds using (_⊑_; InvAt; ok-step; W; W⁼; Hots; here; plain-ix; inW; step)
open import denotation.Laws.Cut using (capprox; inv-capprox)
import denotation.Laws.Connect as Cn
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableKit using (Rows)
open import simultaneous.TableDen using (HotD; hev; hlist; DenOf; den; den-ex; tab-at; den-ok; Admits; admits-at; den-cons)
open import simultaneous.Cut using (Cut)
open import simultaneous.ListTR using (tr-in)

-- WHERE THE SOURCE'S WORLD LEADS A BODY ROW, a source row's lane does: the
-- position leads the source row whose lane the body row lies in.
conn-through : ∀ {Γ A B} (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) p (a : Admits D p)
               {t : ℕ → Tb.Listed A} (hD : HotD D t) (u′ : ∀ N → UncutEnv (t N ∷ ρ N)) (a′ : Admits (den-cons hD) (p ⊕ [ ix 0 ]))
               (σrow : ∀ N {h e} → hev hD N h e → enter (capprox (3 + N) n s (den D N)) (p ⊕ [ ix 1 ]) h e)
               → ∀ {N q y e} → W⁼ (Hots (den D N)) (p ⊕ [ ix 1 ]) q → Cut n b (λ M → t M ∷ ρ M) (p ⊕ [ ix 0 ]) N y e → q ⊑ y
               → Σ Pos λ h → Σ Pos λ v → Σ (Ev A) λ e₀ → Rows (t N) h e₀ × q ⊑ h × (h ⊕ [ sub v ]) ⊑ y
conn-through ρ uρ D n s b p a hD u′ a′ σrow {N} w x le
  with Cn.Apart.source-leads (hev hD N) p (admits-at D a N)
         (λ z → InvAt.world (inv-capprox (3 + N) n s (den D N) (den-ok D N) (p ⊕ [ ix 1 ]) (ok-step p (admits-at D a N))) (σrow N z))
         w (inW (InvAt.world (tab-at n b u′ (den-cons hD) a′ N) x)) le
... | h , v , (e₀ , σh) , qh , hy = h , v , e₀ , hlist hD N σh , qh , hy

-- A BODY ROW AND A SOURCE ROW'S FIRST CHILD LIE APART: the body's world
-- leads no source position, and a source position leads the body only
-- through a joined source row, which would lie under another's plain
-- child.
conn-apart : ∀ {Γ A B} (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) p (a : Admits D p)
           {t : ℕ → Tb.Listed A} (hD : HotD D t) (u′ : ∀ N → UncutEnv (t N ∷ ρ N)) (a′ : Admits (den-cons hD) (p ⊕ [ ix 0 ]))
           (σrow : ∀ N {h e} → hev hD N h e → enter (capprox (3 + N) n s (den D N)) (p ⊕ [ ix 1 ]) h e)
           → ∀ {N y e k e₀} → Cut n b (λ M → t M ∷ ρ M) (p ⊕ [ ix 0 ]) N y e → Cut n s ρ (p ⊕ [ ix 1 ]) N k e₀
           → ¬ y ⊑ (k ⊕ [ ix 0 ]) × ¬ (k ⊕ [ ix 0 ]) ⊑ y
conn-apart ρ uρ D n s b p a {t} hD u′ a′ σrow {N} {y} {e} {k} {e₀} x z =
  (λ le → Cn.Apart.body-leads (hev hD N) p (admits-at D a N) σw (inW yw) (inW kw₀) le)
  , (λ le → through (Cn.Apart.source-leads (hev hD N) p (admits-at D a N) σw (inW kw₀) (inW yw) le))
  where
    I : InvAt (Hots (den D N)) (p ⊕ [ ix 1 ]) (enter (capprox (3 + N) n s (den D N)) (p ⊕ [ ix 1 ]))
    I = inv-capprox (3 + N) n s (den D N) (den-ok D N) (p ⊕ [ ix 1 ]) (ok-step p (admits-at D a N))

    σw : ∀ {h e} → hev hD N h e → W (Hots (den D N)) (p ⊕ [ ix 1 ]) h
    σw z′ = InvAt.world I (σrow N z′)

    yw : W (Hots (den (den-cons hD) N)) (p ⊕ [ ix 0 ]) y
    yw = InvAt.world (tab-at n b u′ (den-cons hD) a′ N) x

    kx : enter (capprox (3 + N) n s (den D N)) (p ⊕ [ ix 1 ]) k e₀
    kx = tr-in (3 + N) n s (den-ex D N) (uρ N) (p ⊕ [ ix 1 ]) z

    kw₀ : W (Hots (den D N)) (p ⊕ [ ix 1 ]) (k ⊕ [ ix 0 ])
    kw₀ = step (inW (InvAt.world I kx)) plain-ix

    through : ∀ {w} → Cn.Apart.Through (hev hD N) p (admits-at D a N) σw (k ⊕ [ ix 0 ]) w → ⊥
    through (_ , _ , (_ , σh) , kh , _) = InvAt.under I kx (σrow N σh) plain-ix here kh
