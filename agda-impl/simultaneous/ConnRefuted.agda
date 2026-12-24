{-# OPTIONS --guardedness #-}

-- THE BODY'S ORDER FIELD REFUTED, at a body that reads its source: a source
-- row is another part's as `Fair` says it, and no row the body shows can
-- lie under one.  A body that is the reader of its source's hot shows
-- nothing else.
module simultaneous.ConnRefuted where

open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; sub; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Unpinned)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (ext)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableKit using (Rows)
open import quickcheck.Tabled using (hotOf)
open import simultaneous.TableCorr using (Rel; OkAt)
open import simultaneous.TablePos using (Ren; ord-down; twin-sym; linked-r*; twin-ext; lane-up; ns-ix; _⊕ˡ_; ⊕-ˡ)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn; Fair; fair)
open import simultaneous.TableEnv using (RestAt; Out; EnvR; maps; lw; lw*; rel-twin)
open import simultaneous.TableHot using (module ConnEnv)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnFair using (module ConnFair)

module Refute {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp)
  (Ob : Out n b (ConnEnv.ρ′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (ConnEnv.uρ′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (ext ρι)
            (ConnEnv.ρ*′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (ConnEnv.uρ*′ n s ρ uρ ρι ρ* uρ* env p p* a a*)
            (ConnEnv.Ψ′ n s ρ uρ ρι ρ* uρ* env p p* a a* Rs) Sp
            (ConnEnv.D′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (ConnEnv.D*′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]))
  (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open Conn n s b ρ uρ ρι ρ* uρ* env p p* a a* using (P; Q; isBody; module ConnTab)
  open ConnTab Rs Ob al lk

  open ConnFair n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk using (zs; p-off)

  -- SOURCE ROWS AND ALL, WITH NO HOT IN SCOPE: a source row unpinned and
  -- not late is fair to the body.
  src-other : ∀ N ⦃ _ : OkAt Sp N ⦄ → (∀ {X} (i : X ∈ Γ) {h e} → Rows (lookup (ρ N) i) h e → ⊥)
            → ∀ {j e} → σc N j e → Unpinned e → ¬ Rel.Late RS N j
            → Fair (Ψ′ Rs) ρ′ N (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]) true j (φσ N j)
  src-other N none {j} x un nl = fair
    (twin-sym (ord-down {true} [] (zs N j) (RestAt.twin (Out.rest Rs) N (ct-sib-fair N {0} (λ ())) x un nl)))
    (linked-r* (RestAt.linked (Out.rest Rs) N x un nl) (zs N j))
    (λ { (here refl) {h} r u′ nl′ nh → twin-ext [] (zs N j) [] (zs N h)
           (rel-twin (Out.rest Rs) N x (src-row N r) un u′ nl nl′ (λ { refl → nh (⊑-refl j) }))
       ; (there i) r _ _ _ → ⊥-elim (none i r) })
    (λ { _ (here refl) {h} {e} {v} {ys} r eq → ⊥-elim (flat-lane {v = v} {ys} r eq) ; _ (there i) r _ → ⊥-elim (none i r) })
    (λ { _ (here refl) {h} {e} {v} {ys} r eq _ → ⊥-elim (flat-lane {v = v} {ys} r eq) ; _ (there i) r _ _ → ⊥-elim (none i r) })
    (λ { _ (here refl) {h} {e} {v} {ys} r eq → ⊥-elim (off0 {v = v} {ys} r eq) ; _ (there i) r _ → ⊥-elim (none i r) })
    (λ { _ (here refl) {h} {e} {v} {ys} r eq _ _ → ⊥-elim (off0 {v = v} {ys} r eq) ; _ (there i) r _ _ _ → ⊥-elim (none i r) })
    where
      flat-lane : ∀ {h e v ys} → Rows (hotOf (σ N)) h e → j ≡ h ⊕ˡ (sub v ∷ ys) → ⊥
      flat-lane {h} {v = v} {ys} r eq = Rel.flat RS (src-row N r) (subst (λ z → σc N z _) (trans eq (sym (⊕-ˡ h (sub v ∷ ys)))) x)

      off0 : ∀ {h e v ys} → Rows (hotOf (σ N)) h e → (p ⊕ [ ix 0 ]) ≡ h ⊕ˡ (sub v ∷ ys) → ⊥
      off0 {h} {v = v} {ys} r eq with lane-up p (ix 0 ∷ []) {h} {v} {ys} ns-ix eq
      ... | ys′ , eq′ = p-off N {ys = ys′} r eq′

  -- SO NO BODY ROW LIES UNDER A SOURCE ROW.
  no-reading : ∀ N ⦃ _ : OkAt Sp N ⦄ → (∀ {X} (i : X ∈ Γ) {h e} → Rows (lookup (ρ N) i) h e → ⊥)
             → ∀ {j e y e′} → σc N j e → Unpinned e → ¬ Rel.Late RS N j
             → βc N y e′ → Unpinned e′ → ¬ Rel.Late Rb N y → j ⊑ y → ⊥
  no-reading N none x un nl bx ub nb jy =
    proj₁ (proj₂ (proj₂ (RestAt.twin (Out.rest Ob) N (src-other N none x un nl) bx ub nb))) jy
