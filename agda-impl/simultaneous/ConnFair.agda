{-# OPTIONS --guardedness #-}

-- A PAIR FAIR TO A CONNECT IS FAIR TO ITS BODY, in the scope the
-- source's hot extends: ordered against the source's rows as the source
-- orders it (the source's `twin`), and read off none of them.  Each
-- reader of a lane the connect lies under is fair to the connect (its
-- `LinkedOn`), so is carried over too; the body's subscription is seated
-- so, which its link carries.  Stated over the source's record alone, so
-- the body is subscribed with it.
module simultaneous.ConnFair where

open import Data.List using (List; []; _∷_; [_])
import Data.List
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (true; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; cong; trans)
open import Relation.Nullary using (¬_)
open import Data.Unit using (tt)
open import Data.Maybe using (Maybe)

open import Data.List.Properties using (∷-injective)
open import Tree using (Obs)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; _⊕_; _∙_; instant; path)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; end; skip; pin; Unpinned)
open import denotation.Laws.Modulus using (≺-ext; ≺-≼-≺)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (Rel; module Rel; OkAt; Corr; module Corr)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.TablePos using (Ren; ψ; Tab; Order; _⊕ˡ_; ⊕ˡ-⊕; ⊑-⊕ˡ; ord-down; late; ns-ix; linked-l; linked-r)
open import simultaneous.TableDen using (Admits; Maps; HotsLive)
open import simultaneous.TableFair using (Below; LinkedOn; Fair; fair; fair-dn; fair-ord; SeatedAt; seat-at; seat-of; seat-dn)
open import simultaneous.TableEnv using (RestAt; Out; EnvR; maps; lw; lw*)
open import simultaneous.TableHot using (annZs; module ConnEnv)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

-- A LIST PAST A LABEL: the label in its head, or its head a prefix of
-- what precedes the label.
app-split : ∀ {A : Set} (as zs bs : List A) {x ys} → as Data.List.++ zs ≡ bs Data.List.++ (x ∷ ys)
          → (Σ (List A) λ ys′ → as ≡ bs Data.List.++ (x ∷ ys′)) ⊎ Σ (List A) λ ws → bs ≡ as Data.List.++ ws
app-split []       zs bs       eq = inj₂ (bs , refl)
app-split (a ∷ as) zs []       eq = inj₁ (as , cong (_∷ as) (proj₁ (∷-injective eq)))
app-split (a ∷ as) zs (b ∷ bs) eq with ∷-injective eq
... | refl , eq′ with app-split as zs bs eq′
...   | inj₁ (ys′ , e) = inj₁ (ys′ , cong (b ∷_) e)
...   | inj₂ (ws , e)  = inj₂ (ws , cong (b ∷_) e)

-- A DESCENDANT IN A LANE: the position in the lane, or over its row.
lane-or-over : ∀ y zs {h v ys} → y ⊕ˡ zs ≡ h ⊕ˡ (sub v ∷ ys) → (Σ (List Label) λ ys′ → y ≡ h ⊕ˡ (sub v ∷ ys′)) ⊎ y ⊑ h
lane-or-over (i ∙ yp) zs {j ∙ hp} {v} {ys} eq = go (trans (sym (⊕ˡ-⊕ (i ∙ yp) zs)) (trans eq (⊕ˡ-⊕ (j ∙ hp) (sub v ∷ ys))))
  where
    go : (i ∙ (yp Data.List.++ zs)) ≡ (j ∙ (hp Data.List.++ (sub v ∷ ys)))
       → (Σ (List Label) λ ys′ → (i ∙ yp) ≡ (j ∙ hp) ⊕ˡ (sub v ∷ ys′)) ⊎ (i ∙ yp) ⊑ (j ∙ hp)
    go q with cong instant q | app-split yp zs hp (cong path q)
    ... | refl | inj₁ (ys′ , e) = inj₁ (ys′ , trans (cong (i ∙_) e) (sym (⊕ˡ-⊕ (i ∙ hp) (sub v ∷ ys′))))
    ... | refl | inj₂ (ws , e)  = inj₂ (ws , cong (i ∙_) e)

-- NOTHING FAIR TO A RECORD'S ANCHOR LIES AT OR UNDER ONE OF ITS ROWS: a
-- row, under any labels, is fair to the pair, so neither over the other.
fair-off : ∀ {Γ A} {Ψ : Maps Γ} {ρ f f* Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {s s*} {R : Rel Sp P Q s s*}
         → RestAt Ψ ρ f f* R → ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair Ψ ρ N f f* true u u* → ∀ {k e} → TR (P N) k e → ∀ zs → ¬ u ≡ k ⊕ˡ zs
fair-off {R = R} Rr N F {k} x zs refl = go x
  where
    C = Rel.corr R N
    pa = RestAt.fair-apart Rr N F

    put-off : ∀ {e l} → TR _ k e → Rel.Put R N k l → ⊥
    put-off y pt = proj₂ (proj₂ (proj₂ (fair-ord (proj₂ pa zs [] y pt tt)))) (⊑-refl (k ⊕ˡ zs))

    unp-off : ∀ {e} → TR _ k e → Unpinned e → ⊥
    unp-off y un with Corr.row→ C y un
    ... | inj₁ (_ , nl)  = proj₁ (proj₂ (proj₂ (fair-ord (proj₁ pa zs [] y un nl tt)))) (⊑-refl (k ⊕ˡ zs))
    ... | inj₂ (_ , _ , pa′) = put-off y (proj₂ (proj₂ (proj₂ (proj₁ pa′))))

    go : ∀ {e} → TR _ k e → ⊥
    go {pin r} y = put-off y (proj₁ (proj₂ (proj₂ (proj₂ (proj₁ (Corr.pin→ C y))))))
    go {out a} y = unp-off y tt
    go {skip}  y = unp-off y tt
    go {end}   y = unp-off y tt

-- A pair seen is seen by the reader of each lane it lies in.
reads-fair : ∀ {Γ} {Ψ : Maps Γ} {ρ N q q* c u u*} → Fair Ψ ρ N q q* c u u* → T c → ∀ {X} (i : X ∈ Γ) {h e x ys x* ys*}
           → Rows (lookup (ρ N) i) h e → u ≡ h ⊕ˡ (sub x ∷ ys) → u* ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ys*) → Fair Ψ ρ N q q* true x x*
reads-fair (fair _ _ _ _ rf _ _) = rf

-- THE CONNECT'S PAIRS, from its source's record and its link.
module ConnFair {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp) (lk : LinkedOn (maps env) ρ Sp p p*) where

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*

  -- The annotation's labels under a source row's image.
  zs : ℕ → Pos → List _
  zs N = annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p*

  -- Ordered against the connect's anchor, so against the source's.
  to-src : ∀ {N c u u*} → Fair (maps env) ρ N p p* c u u* → Fair (maps env) ρ N (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) c u u*
  to-src = fair-dn (ix 1 ∷ []) (ix 1 ∷ ix 1 ∷ []) ns-ix

  -- The connect lies under no row of its source's hot: each lies past it.
  p-off : ∀ N {h e v ys} → Rows (hotOf (σ N)) h e → p ≡ h ⊕ˡ (sub v ∷ ys) → ⊥
  p-off N {h} {v = v} {ys} r eq =
    ⊑-≼ (subst (h ⊑_) (sym eq) (⊑-⊕ˡ h (sub v ∷ ys))) (≺-≼-≺ {p} {p ⊕ [ ix 1 ]} {h} (≺-ext p []) (Rel.after (Out.rel Rs) (src-row N r)))

  as-true : ∀ {N c u u*} → T c → Fair (maps env) ρ N p p* c u u* → Fair (maps env) ρ N p p* true u u*
  as-true {c = true} _ F = F

  -- A PAIR SEEN FROM A SUBSCRIPTION IS SEEN SO IN THE BODY'S SCOPE, the
  -- subscription under no source row's lane, the pair and each reader of
  -- a lane the subscription lies under fair to the connect: ordered
  -- against a source row as the source orders it, and read off none.
  fair-ext : ∀ N ⦃ _ : OkAt Sp N ⦄ {s s* c u u*} → Fair (maps env) ρ N s s* c u u* → Fair (maps env) ρ N p p* c u u*
           → (∀ {X} (i : X ∈ Γ) {h e v ys v* ys*} → Rows (lookup (ρ N) i) h e → s ≡ h ⊕ˡ (sub v ∷ ys)
              → s* ≡ ψ (maps env i N) h ⊕ˡ (sub v* ∷ ys*) → Fair (maps env) ρ N p p* true v v*)
           → (∀ {h e v ys} → Rows (hotOf (σ N)) h e → s ≡ h ⊕ˡ (sub v ∷ ys) → ⊥)
           → Fair (Ψ′ Rs) ρ′ N s s* c u u*
  fair-ext N {s} {s*} {c} {u} {u*} (fair o td al rd rf la lf) G L ns = fair o td al′ rd′ rf′ la′ lf′
    where
      off : ∀ {h e x ys} → T c → Rows (hotOf (σ N)) h e → u ≡ h ⊕ˡ (sub x ∷ ys) → ⊥
      off {x = x} {ys} tb r = fair-off (Out.rest Rs) N (to-src (as-true tb G)) (src-row N r) (sub x ∷ ys)

      G5 : T c → ∀ {X} (i : X ∈ Γ) {h e x ys x* ys*} → Rows (lookup (ρ N) i) h e → u ≡ h ⊕ˡ (sub x ∷ ys)
         → u* ≡ ψ (maps env i N) h ⊕ˡ (sub x* ∷ ys*) → Fair (maps env) ρ N p p* true x x*
      G5 = reads-fair G

      al′ : ∀ {X} (i : X ∈ A ∷ Γ) {h e} → Rows (lookup (ρ′ N) i) h e → Unpinned e → ¬ late (Ψ′ Rs i N) h → ¬ h ⊑ u
          → Order c u u* h (ψ (Ψ′ Rs i N) h)
      al′ (here refl) {h} r un nl _ = ord-down {c} {u} {u*} [] (zs N h) (RestAt.twin (Out.rest Rs) N (to-src G) (src-row N r) un nl)
      al′ (there i) r un nl nu = al i r un nl nu

      rd′ : T c → ∀ {X} (i : X ∈ A ∷ Γ) {h e x ys} → Rows (lookup (ρ′ N) i) h e → u ≡ h ⊕ˡ (sub x ∷ ys)
          → Σ Pos λ x* → Σ (List Label) λ ys* → u* ≡ ψ (Ψ′ Rs i N) h ⊕ˡ (sub x* ∷ ys*)
      rd′ tb (here refl) {h} {e} {x} {ys} r eq = ⊥-elim (off {h} {e} {x} {ys} tb r eq)
      rd′ tb (there i) {h} {e} {x} {ys} r eq = rd tb i {h} {e} {x} {ys} r eq

      rf′ : T c → ∀ {X} (i : X ∈ A ∷ Γ) {h e x ys x* ys*} → Rows (lookup (ρ′ N) i) h e → u ≡ h ⊕ˡ (sub x ∷ ys)
          → u* ≡ ψ (Ψ′ Rs i N) h ⊕ˡ (sub x* ∷ ys*) → Fair (Ψ′ Rs) ρ′ N s s* true x x*
      rf′ tb (here refl) {h} {e} {x} {ys} r eq _ = ⊥-elim (off {h} {e} {x} {ys} tb r eq)
      rf′ tb (there i) {h} {e} {x} {ys} {x*} {ys*} r eq e* =
        fair-ext N (rf tb i {h} {e} {x} {ys} {x*} {ys*} r eq e*) (G5 tb i {h} {e} {x} {ys} {x*} {ys*} r eq e*)
          (λ {X} j {h′} {e′} {v} {ys′} {v*} {ys*′} → L {X} j {h′} {e′} {v} {ys′} {v*} {ys*′}) (λ {h′} {e′} {v} {ys′} → ns {h′} {e′} {v} {ys′})

      la′ : T c → ∀ {X} (i : X ∈ A ∷ Γ) {h e v ys} → Rows (lookup (ρ′ N) i) h e → s ≡ h ⊕ˡ (sub v ∷ ys)
          → Σ Pos λ v* → Σ (List Label) λ ys* → s* ≡ ψ (Ψ′ Rs i N) h ⊕ˡ (sub v* ∷ ys*)
      la′ tb (here refl) {h} {e} {v} {ys} r eq = ⊥-elim (ns {h} {e} {v} {ys} r eq)
      la′ tb (there i) {h} {e} {v} {ys} r eq = la tb i {h} {e} {v} {ys} r eq

      lf′ : T c → ∀ {X} (i : X ∈ A ∷ Γ) {h e v ys v* ys*} → Rows (lookup (ρ′ N) i) h e → s ≡ h ⊕ˡ (sub v ∷ ys)
          → s* ≡ ψ (Ψ′ Rs i N) h ⊕ˡ (sub v* ∷ ys*) → ¬ Below u v → Fair (Ψ′ Rs) ρ′ N u u* true v v*
      lf′ tb (here refl) {h} {e} {v} {ys} r eq _ _ = ⊥-elim (ns {h} {e} {v} {ys} r eq)
      lf′ tb (there i) {h} {e} {v} {ys} {v*} {ys*} r eq e* nu =
        fair-ext N (lf tb i {h} {e} {v} {ys} {v*} {ys*} r eq e* nu) (L i {h} {e} {v} {ys} {v*} {ys*} r eq e*)
          (λ {X} j {h′} {e′} {x} {ys′} {x*} {ys*′} r′ eq′ e*′ → G5 tb j {h′} {e′} {x} {ys′} {x*} {ys*′} r′ eq′ e*′)
          (λ {h′} {e′} {x} {ys′} r′ eq′ → off {h′} {e′} {x} {ys′} tb r′ eq′)

  -- A PAIR FAIR TO THE CONNECT IS FAIR TO ITS BODY.
  fair-up : ∀ N ⦃ _ : OkAt Sp N ⦄ {c u u*} → Fair (maps env) ρ N p p* c u u* → Fair (Ψ′ Rs) ρ′ N (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]) c u u*
  fair-up N F = fair-dn (ix 0 ∷ []) (ix 0 ∷ []) ns-ix
    (fair-ext N F F (λ {X} i {h} {e} {v} {ys} {v*} {ys*} r eq e* → seat-at (seat-of lk N) i {h} {e} {v} {ys} {v*} {ys*} r eq e*)
      (λ {h} {e} {v} {ys} → p-off N {h} {e} {v} {ys}))

  -- THE CONNECT SEATED IN THE BODY'S SCOPE: under no source row, and
  -- each reader of its lanes seen as before, carried over.
  ext-seat : ∀ N ⦃ _ : OkAt Sp N ⦄ → SeatedAt (Ψ′ Rs) ρ′ N p p*
  ext-seat N (here refl) {h} {e} {v} {ys} r eq = ⊥-elim (p-off N {h} {e} {v} {ys} r eq)
  ext-seat N (there j) {h} {e} {v} {ys} r eq with seat-of lk N j {h} {e} {v} {ys} r eq
  ... | v* , ys* , e* , F = v* , ys* , e* , fair-ext N F F (λ {X} i {h′} {e′} {v′} {ys′} {v*′} {ys*′} r′ eq′ e*′ → seat-at (seat-of lk N) i {h′} {e′} {v′} {ys′} {v*′} {ys*′} r′ eq′ e*′)
      (λ {h′} {e′} {v′} {ys′} → p-off N {h′} {e′} {v′} {ys′})

  -- So the body's subscription, one label down.
  body-seat : ∀ N ⦃ _ : OkAt Sp N ⦄ → SeatedAt (Ψ′ Rs) ρ′ N (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  body-seat N = seat-dn (ix 0 ∷ []) (ix 0 ∷ []) ns-ix (ext-seat N)

  -- THE BODY IS LINKED WHERE THE CONNECT IS: the new hot is its
  -- source's, related at the connect's cuts, and the body seated.
  body-lk : LinkedOn (Ψ′ Rs) ρ′ Sp (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  body-lk N ⦃ o ⦄ = linked-r (linked-l (proj₁ (lk N)) (ix 0)) (ix 0) , live′ , body-seat N
    where
      live′ : HotsLive (Ψ′ Rs) N
      live′ (here refl) = o
      live′ (there j)   = proj₁ (proj₂ (lk N)) j
