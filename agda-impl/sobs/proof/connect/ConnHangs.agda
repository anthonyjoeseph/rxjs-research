{-# OPTIONS --safe --guardedness #-}

-- THE NEW HOT'S HANGS ARE ITS IMAGE'S (`src-hangs→`, `src-hangs←`): its
-- source's own partners, as the source's record pairs them
-- (`RestAt.bcorr-env`).
module sobs.proof.connect.ConnHangs where

open import Data.Bool using (T)
open import Data.List using ([_])
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_)
open import Function using (Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; inside; _⊕_)
open import denotation.Laws.Modulus using (≺-absurd)
open import denotation.Events using (Timeline)
import denotation.Laws.Worlds as W
import quickcheck.Tabled as Tb
open import sobs.proof.connect.ConnFair using (module ConnFair)
open import library.Horizon using (Tag)
open import library.HorizonConn using (Mark; mark; mark-q; mark-gap)
open import library.HorizonCorr using (module Inter; Own; OwnPut)
open import library.HorizonTree using (bd)
open import sobs.proof.common.Hung using (hung-seat)
open import library.Listing using (UncutEnv)
open import library.SibPos using (sib-in; sib-out)
open import library.OkAt using (OkAt)
open import sobs.proof.common.RelRecord using (Rel)
open import library.TableDen using (Admits; Aligned; dbd)
open import library.HotWorld using (HangFrom; HangTo)
open import sobs.proof.common.TableEnv using (EnvR; Out; Rest; RestAt; lw; lw*; maps)
open import sobs.implementation.InstEmit using (IE)
open import library.TableFair using (BdFair; EnvCut; LinkedOn; Meet; good; seat-of)
open import sobs.proof.connect.TableHot using (SrcHang; module ConnEnv)
open import library.TableKit using (TR)
open import library.TablePos using (asRow; hang; Tab)
open import sobs.proof.common.ElabTab using (Ren; TabE)

-- PARTNERS ORDERED AGAINST BOTH SIBLINGS OF A SUBSCRIPTION LIE UNDER IT
-- TOGETHER.
home-by : ∀ c c* {b b*} → Meet asRow (c ⊕ [ ix 0 ]) (c* ⊕ [ ix 0 ]) b b* → Meet asRow (c ⊕ [ ix 2 ]) (c* ⊕ [ ix 2 ]) b b*
        → T (inside (c ⊕ [ ix 1 ]) b) → T (inside (c* ⊕ [ ix 1 ]) b*)
home-by c c* {b} {b*} (o₀ , _ , u₀) (o₂ , _ , u₂) ins with sib-out c b ins
... | a₀ , b₂ = sib-in c* b* (Equivalence.to o₀ a₀) u₀ (λ lt → ≺-absurd {b} {c ⊕ [ ix 2 ]} b₂ (Equivalence.from o₂ lt)) u₂

meet-swap : ∀ {u u* y y*} → Meet asRow u u* y y* → Meet asRow u* u y* y
meet-swap (o , a , c) = mk⇔ (Equivalence.from o) (Equivalence.to o) , c , a

module ConnHangs {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (sᵉ : Obs Timeline Δ (IE A)) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp} (Rs : ConnEnv.Src n s ρ uρ ρι sᵉ ρ* uρ* env p p* a a* Sp) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where

  open ConnEnv n s ρ uρ ρι sᵉ ρ* uρ* env p p* a a* using (HB)
  open ConnFair n s ρ uρ ρι sᵉ ρ* uρ* env p p* a a* Rs lk using (A1; A1*; to-src; ct-sib-fair)

  private
    RS : Rel Sp (Tab n s ρ A1) (TabE n sᵉ ρ* A1*) (bd n s ρ uρ (dbd (lw env)) A1) (bd n sᵉ ρ* uρ* (dbd (lw* env)) A1*) A1 A1*
    RS = Out.rel Rs

    RR : Rest (maps env) ρ RS
    RR = Out.rest Rs

  -- The source's own partners.
  module SR (N : ℕ) = Inter (Own (TR (Tab n s ρ A1 N)) (Rel.Late RS N)) (Rel.φ RS N) (OwnPut (TR (Tab n s ρ A1 N)) (Rel.Put RS N)) (Rel.Bd RS N) (Rel.Bd* RS N)

  SrcFair : ℕ → Pos → Pos → Set₁
  SrcFair N z z* = BdFair (maps env) ρ N A1 A1* (TR (Tab n s ρ A1 N)) (Rel.φ RS N) (Rel.Late RS N) z z*

  -- PARTNERS IN THE SOURCE'S OWN SCOPE TOGETHER: fair to its
  -- subscription's siblings, so under it together.
  src-home : ∀ {N b b*} ⦃ _ : OkAt Sp N ⦄ → SrcFair N b b* → (T (inside A1 b) → T (inside A1* b*)) × (T (inside A1* b*) → T (inside A1 b))
  src-home {N} {b} {b*} bf = home-by p p* (sib 0 (λ ())) (sib 2 (λ ())) , home-by p* p (meet-swap (sib 0 (λ ()))) (meet-swap (sib 2 (λ ())))
    where
      sib : ∀ i → ¬ i ≡ 1 → Meet asRow (p ⊕ [ ix i ]) (p* ⊕ [ ix i ]) b b*
      sib i ne = BdFair.ords bf (ct-sib-fair N ne) (hung-seat env N (seat-of lk N) [ ix i ] [ ix i ])

  ----------------------------------------------------------------------
  -- The pairs

  -- The source's partners hang the hot.
  own-hang : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → SR.Between N z z* → SR.Placed N z z* → EnvCut (maps env) ρ N z z* × SrcFair N z z*
           → Mark (HB N) z → Mark (Rel.Bd* RS N) z* → SrcHang (maps env) ρ p p* RS HB N z z*
  own-hang ⦃ ok ⦄ bt (pb , pa) (ec , bf) m m* = record
    { ok = ok ; cuts = ec ; below = BdFair.below bf ; ords = λ {b} F H → BdFair.ords bf {b} (to-src F) H
    ; apart = λ F B W → BdFair.apart bf (good F B W)
    ; btw = bt ; before = pb ; after = λ x pl _ → pa ((_ , x) , pl) ; marked = m
    ; off* = λ y → mark-gap (Rel.bounded* RS) y m* }

  ----------------------------------------------------------------------
  -- Both ways

  private
    Hang : ℕ → Pos → Pos → Set₁
    Hang N = SrcHang (maps env) ρ p p* RS HB N

    X : ℕ → Pos → Pos → Set₁
    X N z z* = EnvCut (maps env) ρ N z z* × SrcFair N z z*

  src-hangs→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {b g} → HB N b g → Σ Pos λ b* → Σ Tag λ g* → Rel.Bd* RS N b* g* × Hang N b b* × HangTo (Hang N) g g*
  src-hangs→ N x with Inter.BCorrX.to (RestAt.bcorr-env RR N) x
  ... | b* , g* , bd* , bt , pw , ex , tg = b* , g* , bd* , own-hang bt pw ex (mark x) (mark bd*) , tag x bd* tg
    where
      tag : ∀ {g g*} → HB N _ g → Rel.Bd* RS N b* g* → SR.TagToX N (X N) g g* → HangTo (Hang N) g g*
      tag _  _   SR.plain-free           = HangTo.plain-free
      tag bb bb* (SR.both-held bt pw ex) = HangTo.both-held (own-hang bt pw ex (mark-q bb) (mark-q bb*))

  src-hangs← : ∀ N ⦃ _ : OkAt Sp N ⦄ {b* g*} → Rel.Bd* RS N b* g* → Σ Pos λ b → Σ Tag λ g → HB N b g × Hang N b b* × HangFrom (Hang N) g g*
  src-hangs← N x* with Inter.BCorrX.from (RestAt.bcorr-env RR N) x*
  ... | b , g , x , bt , pw , ex , tg = b , g , x , own-hang bt pw ex (mark x) (mark x*) , tag x x* tg
    where
      tag : ∀ {g g*} → HB N b g → Rel.Bd* RS N _ g* → SR.TagFromX N (X N) g g* → HangFrom (Hang N) g g*
      tag _  _   SR.elab-free            = HangFrom.elab-free
      tag bb bb* (SR.both-held bt pw ex) = HangFrom.both-held (own-hang bt pw ex (mark-q bb) (mark-q bb*))

-- The same, at the new hot's boundaries in the body's scope.
module _ {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (sᵉ : Obs Timeline Δ (IE A)) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp} (Rs : ConnEnv.Src n s ρ uρ ρι sᵉ ρ* uρ* env p p* a a* Sp) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) N (o : OkAt Sp N) where
  open ConnEnv n s ρ uρ ρι sᵉ ρ* uρ* env p p* a a* using (D′; D*′; Ψ′; hD-bd; hD*-bd)

  new-hangs→ : ∀ {b g} → dbd D′ (here refl) N b g
             → Σ Pos λ b* → Σ Tag λ g* → dbd D*′ (here refl) N b* g* × hang (Ψ′ Rs (here refl) N) b b* × HangTo (hang (Ψ′ Rs (here refl) N)) g g*
  new-hangs→ {b} {g} bd₁ =
    let (b* , g* , bd* , h) = ConnHangs.src-hangs→ n s ρ uρ ρι sᵉ ρ* uρ* env p p* a a* Rs al lk N ⦃ o ⦄ (subst (λ B → B N b g) hD-bd bd₁)
    in b* , g* , subst (λ B → B N b* g*) (sym hD*-bd) bd* , h

  new-hangs← : ∀ {b* g*} → dbd D*′ (here refl) N b* g*
             → Σ Pos λ b → Σ Tag λ g → dbd D′ (here refl) N b g × hang (Ψ′ Rs (here refl) N) b b* × HangFrom (hang (Ψ′ Rs (here refl) N)) g g*
  new-hangs← {b*} {g*} bd* =
    let (b , g , bd₁ , h) = ConnHangs.src-hangs← n s ρ uρ ρι sᵉ ρ* uρ* env p p* a a* Rs al lk N ⦃ o ⦄ (subst (λ B → B N b* g*) hD*-bd bd*)
    in b , g , subst (λ B → B N b g) (sym hD-bd) bd₁ , h
