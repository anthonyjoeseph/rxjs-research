{-# OPTIONS --safe --guardedness #-}

-- A BINDER'S DROP SHOWS ITS ZERO ROUTES in its hot's end instant, through
-- the drops' merges: the drop is a concat of `each (const [])` over the
-- hot and the zero routes (`simultaneous.CatDone`), its item one `sub`
-- under the hot's end, read where the drops read that binder.
module simultaneous.DropShows where

open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (lookup)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _+_; z≤n)
open import Data.Nat.Properties using (+-suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; connected; of; mergeᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Den; Proper; module Op; hot; enter; DenEnv; out; end; Few; Truncate; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; ok-step; ok-in; W⁼; inW; step; plain-ix) renaming (here to here⁼)
open import simultaneous.Sends using (w⁼-in)
open import denotation.Laws.Worlds.Leaves using (of-inv)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.HeldComb using (ev)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.HeldConnEv using (shows-ev)
open import simultaneous.CatDone using (module CatBase; module CatDone)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TrackShows using (pos; Jt; conn-ev; module Two)
open import simultaneous.DenRows using (merge-out; each-one; of-mem; module Cat)
open import simultaneous.CombSent using (tf-true; tf-false)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; Routes; drops; concatˢ; each)

-- Where a binder's drop sends its item, its hot ending at `y`: one `sub`
-- under the end, down the concat's second lane.
Zd : ∀ {X : Set} {Γ : List Set} → X ∈ Γ → Pos → Pos → Pos
Zd j s y = ((y ⊕ [ sub ((Jt j s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

zd-inst : ∀ {X : Set} {Γ : List Set} (j : X ∈ Γ) s y → instantOf (Zd j s y) ≡ instantOf y
zd-inst j s y = trans (inst-⊕ (y′ ⊕ [ ix 1 ]) [ ix 0 ]) (trans (inst-⊕ y′ [ ix 1 ]) (inst-⊕ y [ sub ((Jt j s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ]))
  where y′ = y ⊕ [ sub ((Jt j s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ]

zd-after : ∀ {X : Set} {Γ : List Set} (j : X ∈ Γ) s y → y ≺ Zd j s y
zd-after j s y = ≺-trans {y} {y′} {Zd j s y} (≺-ext y []) (≺-trans {y′} {y′ ⊕ [ ix 1 ]} {Zd j s y} (≺-ext y′ []) (≺-ext (y′ ⊕ [ ix 1 ]) []))
  where y′ = y ⊕ [ sub ((Jt j s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ]

module Drp (m : Maybe ℕ) {Δ} (env : DenEnv Δ) (g : GoodEnv env) where

  -- The drops at `X ∷ Γ`: the binder's own, and the rest's.
  Side : ∀ {X} Γ → ℕ → (∀ {Y} → Y ∈ L.map AIE (X ∷ Γ) → Y ∈ Δ) → Bool → Obs Timeline Δ (ℕ × Routes)
  Side Γ i ρ b = if b then concatˢ (each (λ _ → []) (connected (ρ (here refl)))) (of ((i , (root , 0)) ∷ []))
                 else drops Γ (suc i) (λ j → ρ (there j))

  private
    drp-op′ : ∀ m′ {X} Γ i (ρ : ∀ {Y} → Y ∈ L.map AIE (X ∷ Γ) → Y ∈ Δ)
            → ev m′ (drops (X ∷ Γ) i ρ) env ≡ Op.flatMap (mergeᶠ nothing) (λ b → ev m′ (Side Γ i ρ b) env) (Op.of (true ∷ false ∷ []))
    drp-op′ nothing  Γ i ρ = refl
    drp-op′ (just _) Γ i ρ = refl

  drp-op : ∀ {X} Γ i (ρ : ∀ {Y} → Y ∈ L.map AIE (X ∷ Γ) → Y ∈ Δ)
         → ev m (drops (X ∷ Γ) i ρ) env ≡ Op.flatMap (mergeᶠ nothing) (λ b → ev m (Side Γ i ρ b) env) (Op.of (true ∷ false ∷ []))
  drp-op = drp-op′ m

  -- A binder's own drop: a concat of `each (const [])` over its hot and
  -- its zero routes.
  module Own {X} Γ i (ρ : ∀ {Y} → Y ∈ L.map AIE (X ∷ Γ) → Y ∈ Δ) (T₀ : EmissionSet (AIE X))
             (hs₀ : lookup env (ρ (here refl)) ≡ hot (Proper T₀)) (L₀ : Lawful (Proper T₀)) where
    PT = Proper T₀
    v : ℕ × Routes
    v = i , (root , 0)

    Ec : Obs Timeline Δ (ℕ × Routes)
    Ec = each (λ _ → []) (connected (ρ (here refl)))

    G : Bool → Den (ℕ × Routes)
    G b = ev m (if b then Ec else of (v ∷ [])) env

    cat-op′ : ∀ m′ → ev m′ (concatˢ Ec (of (v ∷ []))) env ≡ Op.flatMap (mergeᶠ (just 1)) (λ b → ev m′ (if b then Ec else of (v ∷ [])) env) (Op.of (true ∷ false ∷ []))
    cat-op′ nothing  = refl
    cat-op′ (just _) = refl

    each-op′ : ∀ m′ → ev m′ Ec env ≡ Op.flatMap (mergeᶠ nothing) (λ (_ : AIE X) → Op.of []) (ev m′ (connected (ρ (here refl))) env)
    each-op′ nothing  = refl
    each-op′ (just _) = refl

    first-op : G true ≡ Op.flatMap (mergeᶠ nothing) (λ (_ : AIE X) → Op.of []) (hot PT)
    first-op = trans (each-op′ m) (cong (Op.flatMap (mergeᶠ nothing) (λ _ → Op.of [])) (trans (conn-ev m (ρ (here refl)) env) hs₀))

    second-op′ : ∀ m′ → ev m′ (of (v ∷ [])) env ≡ Op.of (v ∷ [])
    second-op′ nothing  = refl
    second-op′ (just _) = refl

    module OwnCB (J : Pos) =
      CatBase (λ (_ : AIE X) → []) (λ _ → z≤n) (λ _ → ⊤) v (λ _ ()) PT L₀ J
              (ev m (Side Γ i ρ true) env) G (cat-op′ m) first-op (second-op′ m)

    module OwnCD (J : Pos) (past : ∀ zs {k} → PT k end → (J ⊕ zs) ≺ k) =
      CatDone (λ (_ : AIE X) → []) (λ _ → z≤n) (λ _ → ⊤) v (λ _ ()) PT L₀ J past
              (ev m (Side Γ i ρ true) env) G (cat-op′ m) first-op (second-op′ m)

    -- The drop's one item: its zero routes, under the binder's end.
    own-row : ∀ J {q x} → enter (ev m (Side Γ i ρ true) env) J q (out x) → x ≡ v
    own-row J {q} {x} l with Cat.cat-out G J (subst (λ d → enter d J q (out x)) (cat-op′ m) l)
    ... | inj₁ l′ with each-one (λ _ → []) (hot PT) _ (subst (λ d → enter d _ q (out x)) first-op l′)
    ...   | _ , _ , _ , ()
    own-row J {q} {x} l | inj₂ (_ , l′) with of-mem _ 0 (v ∷ []) (proj₁ (subst (λ d → enter d _ q (out x)) (second-op′ m) l′))
    ...   | here e = e
    ...   | there ()

  -- THE DROP'S ITEM, where its binder's hot ends past where the drop
  -- reads, below a position the drops have few rows before.
  shown-drp : ∀ Γ i (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (T : ∀ {X} → X ∈ Γ → EmissionSet (AIE X))
            → (∀ {X} (j : X ∈ Γ) → lookup env (ρ (∈-map⁺ AIE j)) ≡ hot (Proper (T j)))
            → (∀ {X} (j : X ∈ Γ) → Lawful (Proper (T j)))
            → ∀ {X} (j : X ∈ Γ) s → Ok (Hots env) s
            → ∀ {y} → Proper (T j) y end → Few (Proper (T j)) y → (∀ zs {k} → Proper (T j) k end → (Jt j s ⊕ zs) ≺ k)
            → ∀ {q} → Few (enter (ev m (drops Γ i ρ) env) s) q → Zd j s y ≼ q
            → ¬ ¬ enter (ev m (drops Γ i ρ) env) s (Zd j s y) (out (pos j + i , (root , 0)))
  shown-drp [] i ρ T hs LT () s oks ry fy past fq zq
  shown-drp (X ∷ Γ) i ρ T hs LT (there j) s oks {y} ry fy past {q} fq zq κ =
    shown-drp Γ (suc i) (λ j′ → ρ (there j′)) (λ j′ → T (there j′)) (λ j′ → hs (there j′)) (λ j′ → LT (there j′))
              j (MG.Oq false ⊕ [ ix 1 ]) (MG.okL false) ry fy past (MG.down fq′ false) zq λ r →
      MG.lift fq′ false r tt zq λ t →
        κ (subst (λ x → enter (ev m (drops (X ∷ Γ) i ρ) env) s (Zd j (MG.Oq false ⊕ [ ix 1 ]) y) (out (x , (root , 0)))) (+-suc (pos j) i)
             (subst (λ d → enter d s (Zd j (MG.Oq false ⊕ [ ix 1 ]) y) (out (pos j + suc i , (root , 0)))) (sym (drp-op Γ i ρ)) t))
    where
      module MG = Two (λ b → ev m (Side Γ i ρ b) env) (λ b → inv-ev m (Side Γ i ρ b) env g) (λ b → shows-ev m (Side Γ i ρ b) env g) s oks
      fq′ : Few (Truncate MG.MJ.JoinT) q
      fq′ = subst (λ d → Few (enter d s) q) (drp-op Γ i ρ) fq
  shown-drp (X ∷ Γ) i ρ T hs LT (here refl) s oks {y} ry fy past {q} fq zq κ =
    MG.lift fq′ true row tt zq λ t → κ (subst (λ d → enter d s (Zd {Γ = X ∷ Γ} (here refl) s y) (out v)) (sym (drp-op Γ i ρ)) t)
    where
      module MG = Two (λ b → ev m (Side Γ i ρ b) env) (λ b → inv-ev m (Side Γ i ρ b) env g) (λ b → shows-ev m (Side Γ i ρ b) env g) s oks

      fq′ : Few (Truncate MG.MJ.JoinT) q
      fq′ = subst (λ d → Few (enter d s) q) (drp-op Γ i ρ) fq

      J : Pos
      J = (s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]

      open Own Γ i ρ (T (here refl)) (hs (here refl)) (LT (here refl))
      module CD = OwnCD J past

      Io : InvAt (Hots env) J (enter (Op.of (true ∷ false ∷ [])) J)
      Io = of-inv (true ∷ false ∷ []) J (MG.okL true)

      I-D₀ : InvAt (Hots env) CD.s₁ (enter CD.D₀ CD.s₁)
      I-D₀ = subst (λ d → InvAt (Hots env) CD.s₁ (enter d CD.s₁)) first-op
        (inv-ev m Ec env g CD.s₁ (ok-step CD.q₀ (ok-in (MG.okL true) (InvAt.world Io CD.o₀) (InvAt.real Io CD.o₀))))

      module FE = OwnCD.FirstEnd J past
        ry fy (InvAt.flat I-D₀)

      row : enter (ev m (Side Γ i ρ true) env) J (Zd {Γ = X ∷ Γ} (here refl) s y) (out v)
      row = proj₁ (proj₂ (proj₂ FE.item-row))

  -- EVERY ROW OF A BINDER, AND ANYTHING UNDER IT, LIES BEFORE ITS DROP,
  -- when the drops read the binder before its end; the drop lies under
  -- that end.
  drop-under : ∀ Γ i (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (T : ∀ {X} → X ∈ Γ → EmissionSet (AIE X))
             → (∀ {X} (j : X ∈ Γ) → lookup env (ρ (∈-map⁺ AIE j)) ≡ hot (Proper (T j)))
             → (∀ {X} (j : X ∈ Γ) → Lawful (Proper (T j)))
             → ∀ s {q x} → enter (ev m (drops Γ i ρ) env) s q (out x)
             → Σ Set λ X → Σ (X ∈ Γ) λ j → proj₁ x ≡ pos j + i
               × ((∀ zs {k} → Proper (T j) k end → (Jt j s ⊕ zs) ≺ k) → ∀ {y a} → Proper (T j) y (out a) → ∀ zs → (y ⊕ zs) ≺ q)
               × ((∀ zs {k} → Proper (T j) k end → (Jt j s ⊕ zs) ≺ k)
                  → Σ Pos λ w → Σ Pos λ yE → Proper (T j) yE end × q ≡ yE ⊕ (sub w ∷ ix 1 ∷ ix 0 ∷ []))
               × ((Σ Pos λ w → Σ Pos λ yE → Proper (T j) yE end × q ≡ yE ⊕ (sub w ∷ ix 1 ∷ ix 0 ∷ [])) ⊎ W⁼ (λ _ → ⊥) s q)
  drop-under [] i ρ T hs LT s r = ⊥-elim (none m r)
    where
      none : ∀ m′ {s q x} → enter (ev m′ (drops [] i ρ) env) s q (out x) → ⊥
      none nothing  (() , _)
      none (just _) (() , _)
  drop-under (X ∷ Γ) i ρ T hs LT s {q} {x} r
    with merge-out (λ b → ev m (Side Γ i ρ b) env) (Op.of (true ∷ false ∷ [])) s (subst (λ d → enter d s q (out x)) (drp-op Γ i ρ) r)
  ... | _ , true , oq , l , _ with tf-true oq
  ...   | refl = X , here refl , cong proj₁ (own-row _ l) , (λ past ry zs → OwnCD.under-done _ past ry l tt zs)
                 , (λ past → let (yE , rE , eq) = OwnCD.done-at _ past l tt in _ , yE , rE , eq)
                 , [ (λ (yE , rE , eq) → inj₁ (_ , yE , rE , eq)) , (λ w → inj₂ (w⁼-in (inW (step (inW (step here⁼ plain-ix)) plain-ix)) w)) ]′
                     (OwnCB.item-own _ l tt)
    where open Own Γ i ρ (T (here refl)) (hs (here refl)) (LT (here refl))
  drop-under (X ∷ Γ) i ρ T hs LT s {q} {x} r | _ , false , oq , l , _ with tf-false oq
  ... | refl with drop-under Γ (suc i) (λ j → ρ (there j)) (λ j → T (there j)) (λ j → hs (there j)) (λ j → LT (there j)) _ l
  ...   | Y , j , e , u , d , o = Y , there j , trans e (+-suc (pos j) i) , u , d
                                , [ inj₁ , (λ w → inj₂ (w⁼-in (inW (step (inW (step here⁼ plain-ix)) plain-ix)) w)) ]′ o
