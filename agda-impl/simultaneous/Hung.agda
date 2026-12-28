{-# OPTIONS --safe --guardedness #-}

-- WHAT IS ORDERED AGAINST EACH HOT'S HANGS as its image is (`Hung`): a
-- seated subscription and its descendants (`hung-seat`), and the rows
-- and puts of a stream whose subscription is seated (`hung-row`,
-- `hung-put`), no hang lying under anything a subscription reaches
-- (`mark-lead`, `hang-lead`).
module simultaneous.Hung where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using ([_,_]′)
open import Function using (mk⇔)
open import Relation.Binary.PropositionalEquality using (refl; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; ix)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Unpinned; _≺_)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-≼; Hots; W⁼)
open import denotation.Laws.Modulus using (≼-≺-≺)
import quickcheck.Tabled as Tb
open import simultaneous.Horizon using (Tag; module Cuts)
open import simultaneous.HorizonConn using (Mark)
open import simultaneous.PosDown using (bh-btw; ext⇔)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.SrcSeen using (SrcShown)
open import simultaneous.TableCorr using (Rel; OkAt)
open import simultaneous.TableDen using (Admits; DenOf; dbd; den; drow; dsettles; reader-lead)
open import denotation.Laws.Ticks using (w-mono⁼)
open import simultaneous.TableEnv using (EnvR; RestAt; World; cut-from; cut-to; hang-mark; hot-at; lw; maps)
open import simultaneous.TableFair using (Hung; Meet; Seated; fair-ord; watch; wcut)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (asPut; asRoot; asRow; hang; Order; Ren; _⊕ˡ_; ord-down; ⊑-⊕ˡ)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE)

-- A creator ordered against a pair, seen from the pair.
bh-meet : ∀ {z z* u u*} → Order asRoot z z* u u* → Meet asRow u u* z z*
bh-meet {z} {z*} {u} {u*} o@(_ , _ , b , d) = let (f , g) = bh-btw {z} {z*} {u} {u*} o in mk⇔ f g , b , d

-- No mark of a hot's lies under a position another subscription reaches.
mark-lead : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {q} → Admits D q → ∀ {X : Set} (i : X ∈ Γ) {N z} → Mark (dbd D i N) z
          → ∀ {w} → W⁼ (Hots (den D N)) q w → ¬ w ⊑ z
mark-lead D a i {N} {z} (b , g , bd , at) v le = reader-lead D a i bd {N} v (⊑-trans le zb)
  where
    zb : z ⊑ b
    zb = [ (λ eq → subst (z ⊑_) eq (⊑-refl z)) , (λ { refl → Cuts.Settles.held-under (dsettles D i) bd }) ]′ at

module _ {Γ Δ} {ρ : ℕ → All Tb.Listed Γ} {ρι : Ren Γ Δ} {ρ* : ℕ → All Tb.Listed Δ} (env : EnvR ρ ρι ρ*) where

  hang-lead : ∀ {q} → Admits (lw env) q → ∀ N {X} (i : X ∈ Γ) {z z*} → hang (maps env i N) z z* → ∀ {w} → W⁼ (Hots (den (lw env) N)) q w → ¬ w ⊑ z
  hang-lead a N i h = mark-lead (lw env) a i (hang-mark env i N h)

  module _ N {f f*} (s : Seated (maps env) ρ N f f*) where

    hung-seat : ∀ zs zs* → Hung (maps env) N asRow (f ⊕ˡ zs) (f* ⊕ˡ zs*)
    hung-seat zs zs* i {z} {z*} h = bh-meet (ord-down {asRoot} {z} {z*} {f} {f*} zs zs* (fair-ord (watch s i h)))

    module _ {A Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {p p*} {R : Rel Sp P Q H H* p p*} (Rs : RestAt (maps env) ρ f f* R)
             ⦃ _ : OkAt Sp N ⦄ where

      hung-row : ∀ {k e} → TR (P N) k e → Unpinned e → ¬ Rel.Late R N k → ∀ zs zs* → Hung (maps env) N asRow (k ⊕ˡ zs) (Rel.φ R N k ⊕ˡ zs*)
      hung-row {k} x un nl zs zs* i {z} {z*} h =
        bh-meet (ord-down {asRoot} {z} {z*} {k} {Rel.φ R N k} zs zs* (RestAt.twin Rs N (watch s i h) x un nl))

      hung-put : Admits (lw env) f → ∀ {k e l} → TR (P N) k e → Rel.Put R N k l → W⁼ (Hots (den (lw env) N)) f k
               → ∀ zs zs* → Hung (maps env) N asPut (k ⊕ˡ zs) (l ⊕ˡ zs*)
      hung-put af {k} {l = l} x pl wk zs zs* i {z} {z*} h =
        mk⇔ (λ lt → let (a₁ , off) = RestAt.put-to Rs N (cut-to (maps env) ρ N ec) F x pl (proj₂ ek lt) in proj₁ (ext⇔ zs* off) a₁)
            (λ lt → proj₁ ek (back (≼-≺-≺ {l} {l ⊕ˡ zs*} {z*} (⊑-≼ (⊑-⊕ˡ l zs*)) lt)))
        where
          ec = wcut s i h
          F  = watch s i h
          ek = ext⇔ zs (hang-lead af N i h wk)
          unreached : World ρ N f z → ⊥
          unreached w = hang-lead af N i h (w-mono⁼ (hot-at ρ (λ j r → drow (lw env) j r)) w) (⊑-refl z)
          back : l ≺ z* → k ≺ z
          back lt = [ proj₁ , ⊥-elim ]′ (RestAt.put-from Rs N unreached (cut-from (maps env) ρ N ec) F x pl lt)

      -- And so does each pin shown past a core, one label under its put.
      hung-shown : Admits (lw env) f → (∀ {k e} → TR (P N) k e → W⁼ (Hots (den (lw env) N)) f k)
                 → ∀ {X} {L* : EmissionSet X} {k l} → SrcShown (TR (P N)) L* (Rel.Put R N) k l → Hung (maps env) N asPut k l
      hung-shown af w ((_ , x) , _ , pl , refl , _) = hung-put af x pl (w x) [] [ ix 0 ]
