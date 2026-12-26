{-# OPTIONS --safe --guardedness #-}

-- THE NEW HOT'S HANGS ARE ITS IMAGE'S (`src-hangs→`, `src-hangs←`).  The
-- source's record pairs its boundaries (`RestAt.bcorr-env`), the
-- annotation keeps each with its tag (`ann-of`, `ann-src`), and a
-- pair lies in the two bursts together (`src-home`), where each hot is
-- hung again, held by its own subscription: those two pair as well
-- (`burst-hang`).
module simultaneous.ConnHangs where

open import Data.Bool using (T; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (_∷_; [_]; [])
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (_≺_; _≼_)
open import denotation.Laws.Modulus using (≺-absurd; ≺-irrefl; ≺-≼-≺; ≼-≺-≺; ≺-trans; ≼-trans; ≺→≼; ≺-ext)
open import denotation.Laws.Worlds using (module InvAt; world-after; ⊑-refl; ⊑-≼; ⊑-trans; ⊑-snoc⁺; ⊑-inside; inside-⊑; inW; step; plain-ix; not-up; real-snoc)
import denotation.Laws.Worlds as W
import quickcheck.Tabled as Tb
open import simultaneous.AnnBd using (annotate-bd; annotate-to)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.CutAlike using (env-cut)
open import simultaneous.Horizon using (Tag; held; module ConnBd)
open import simultaneous.HorizonConn using (Mark; mark; mark-q; mark-gap)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut)
open import simultaneous.HorizonTree using (bd; bdP)
open import simultaneous.HotTag using (burstH; keepH)
open import simultaneous.Hung using (hung-seat)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.OwnSib using (past-behind)
open import simultaneous.Placed using (module Placing)
open import simultaneous.SibPos using (sib-in; sib-out)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; OkAt)
open import simultaneous.TableDen using (Admits; Aligned; admits-step; alignedAt-⊕; dbd; tab-at; under-w)
open import simultaneous.TableEnv using (EnvR; HangFrom; HangTo; Out; Rest; RestAt; SameBd; lw; lw*; maps)
open import simultaneous.TableFair using (BdFair; EnvCut; Fair; LinkedOn; Meet; fair-dn; fair-ext; fair-ord; fair-rt; good; ord-meet; seat-dn; seat-of; clears; puts; seat-root)
open import simultaneous.TableHot using (SrcHang; module ConnEnv)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TableKit using (TR)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TablePos using (hang; Order; Ren; Tab; Tab*; asRoot; asRow; linked-l; linked-r; ord-down)
open import simultaneous.TreeBounded using (env-lead; tree-placed)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate)

-- PARTNERS ORDERED AGAINST BOTH SIBLINGS OF A SUBSCRIPTION LIE UNDER IT
-- TOGETHER.
home-by : ∀ c c* {b b*} → Meet asRow (c ⊕ [ ix 0 ]) (c* ⊕ [ ix 0 ]) b b* → Meet asRow (c ⊕ [ ix 2 ]) (c* ⊕ [ ix 2 ]) b b*
        → T (inside (c ⊕ [ ix 1 ]) b) → T (inside (c* ⊕ [ ix 1 ]) b*)
home-by c c* {b} {b*} (o₀ , _ , u₀) (o₂ , _ , u₂) ins with sib-out c b ins
... | a₀ , b₂ = sib-in c* b* (Equivalence.to o₀ a₀) u₀ (λ lt → ≺-absurd {b} {c ⊕ [ ix 2 ]} b₂ (Equivalence.from o₂ lt)) u₂

meet-swap : ∀ {u u* y y*} → Meet asRow u u* y y* → Meet asRow u* u y* y
meet-swap (o , a , c) = mk⇔ (Equivalence.from o) (Equivalence.to o) , c , a

module ConnHangs {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a* using (HB)
  open ConnFair n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk using (A1; A1*; to-src; ct-sib-fair)

  private
    RS : Rel Sp (Tab n s ρ A1) (Tab* n ρι s ρ* A1*) A1 A1*
    RS = Out.rel Rs

    RR : Rest (maps env) ρ RS
    RR = Out.rest Rs

    B1* : Pos
    B1* = p* ⊕ [ ix 1 ]

    -- The plain source's tree's boundaries.
    Bd : ℕ → Pos → Tag → Set
    Bd = bdP n s ρ uρ (dbd (lw env)) A1

  -- The source's own partners.
  module SR (N : ℕ) = Inter (Own (TR (Tab n s ρ A1 N)) (Rel.Late RS N)) (Rel.φ RS N) (OwnPut (TR (Tab n s ρ A1 N)) (Rel.Put RS N)) (Rel.Bd RS N) (Rel.Bd* RS N)

  SrcFair : ℕ → Pos → Pos → Set₁
  SrcFair N z z* = BdFair (maps env) ρ N A1 A1* (TR (Tab n s ρ A1 N)) (Rel.φ RS N) (Rel.Late RS N) z z*

  -- The annotated source's hangs: its tree's.
  AnnBd* : ℕ → Pos → Tag → Set
  AnnBd* = bd n (annotate (elab ρι s)) ρ* uρ* (dbd (lw* env)) B1*

  -- AN ANNOTATED BOUNDARY IS ITS ELABORATED SOURCE'S, its tag kept, or
  -- held in the burst by the annotation.
  ann-src : ∀ {N b* g*} → AnnBd* N b* g* → Σ Tag λ g₀ → Rel.Bd* RS N b* g₀ × (g* ≡ g₀ ⊎ g* ≡ held B1* × T (inside A1* b*))
  ann-src x = let (g₀ , y , tg) = annotate-bd n (elab ρι s) ρ* uρ* (dbd (lw* env)) B1* x in g₀ , SameBd.from (Out.bd-pin* Rs) y , tg

  -- AN ELABORATED SOURCE BOUNDARY IS ANNOTATED, its tag kept.
  ann-of : ∀ {N b* g₀} → Rel.Bd* RS N b* g₀ → AnnBd* N b* g₀
  ann-of bd* = annotate-to n (elab ρι s) ρ* uρ* (dbd (lw* env)) B1* (SameBd.to (Out.bd-pin* Rs) bd*)

  -- PARTNERS IN THE SOURCE'S OWN SCOPE TOGETHER: fair to its
  -- subscription's siblings, so under it together.
  src-home : ∀ {N b b*} ⦃ _ : OkAt Sp N ⦄ → SrcFair N b b* → (T (inside A1 b) → T (inside B1* b*)) × (T (inside B1* b*) → T (inside A1 b))
  src-home {N} {b} {b*} bf = home-by p p* (sib 0 (λ ())) (sib 2 (λ ())) , home-by p* p (meet-swap (sib 0 (λ ()))) (meet-swap (sib 2 (λ ())))
    where
      sib : ∀ i → ¬ i ≡ 1 → Meet asRow (p ⊕ [ ix i ]) (p* ⊕ [ ix i ]) b b*
      sib i ne = BdFair.ords bf (ct-sib-fair N ne) (hung-seat env N (seat-of lk N) [ ix i ] [ ix i ])

  -- An elaborated source boundary under the annotation is in its burst:
  -- the source's own in its source's world, and no scope boundary under
  -- the connect.
  src-deep : ∀ {N b* g} → Rel.Bd* RS N b* g → T (inside B1* b*) → T (inside A1* b*)
  src-deep {N} {b*} bd* ins with tree-placed false n (elab ρι s) ρ* uρ* (lw* env) A1* (admits-step (lw* env) (admits-step (lw* env) a*)) (SameBd.to (Out.bd-pin* Rs) bd*)
  ... | inj₂ sc = ⊥-elim (env-lead (lw* env) a* sc (inW (step W.here plain-ix)) (inside-⊑ B1* b* ins))
  ... | inj₁ own with under-w (inW (Placing.Own.world own)) (inside-⊑ B1* b* ins)
  ...   | inj₁ le                       = ⊑-inside le
  ...   | inj₂ (inj₁ w)                 = ⊥-elim (not-up (real-snoc p* plain-ix (proj₁ (proj₁ a*))) w (⊑-refl B1*))
  ...   | inj₂ (inj₂ (h , _ , hh , ph , _)) = ⊥-elim (proj₂ (proj₁ a*) (N , hh) (step W.here plain-ix) (⊑-inside ph))

  ----------------------------------------------------------------------
  -- The pairs

  -- The source's partners hang the hot.
  own-hang : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → SR.Between N z z* → SR.Placed N z z* → EnvCut (maps env) ρ N z z* × SrcFair N z z*
           → Mark (HB N) z → Mark (Rel.Bd* RS N) z* → SrcHang (maps env) ρ p p* RS HB N z z*
  own-hang ⦃ ok ⦄ bt (pb , pa) (ec , bf) m m* = record
    { ok = ok ; cuts = ec ; below = BdFair.below bf ; ords = λ {b} F H → BdFair.ords bf {b} (to-src F) H
    ; apart = λ F B W → BdFair.apart bf (good F (fair-ext [] [ ix 1 ] B) W)
    ; btw = bt ; before = pb ; after = λ x pl _ → pa ((_ , x) , pl) ; marked = m
    ; off* = λ y → mark-gap (Rel.bounded* RS) y m* }

  -- Every source row lies past both subscriptions, sharing the instant of
  -- one where its image shares the other's: the connect's own, which its
  -- later sibling holds apart.
  sub-behind : ∀ {N y} ⦃ _ : OkAt Sp N ⦄ → Own (TR (Tab n s ρ A1 N)) (Rel.Late RS N) y → Order asRoot A1 B1* y (Rel.φ RS N y)
  sub-behind {N} {y} (_ , x , un , nl) =
    mk⇔ (λ _ → lt*) (λ _ → lt)
    , mk⇔ (λ e → trans (inst-⊕ p* [ ix 1 ]) (Equivalence.to i (trans (sym (inst-⊕ p [ ix 1 ])) e)))
          (λ e → trans (inst-⊕ p [ ix 1 ]) (Equivalence.from i (trans (sym (inst-⊕ p* [ ix 1 ])) e)))
    , (λ le → ⊑-≼ le lt) , (λ le → ⊑-≼ le lt*)
    where
      module I = InvAt (tab-at n s uρ (lw env) (admits-step (lw env) a) N)

      lt : A1 ≺ y
      lt = world-after (I.world x) (I.real x)

      lt* : B1* ≺ Rel.φ RS N y
      lt* = ≺-≼-≺ {B1*} {A1*} {Rel.φ RS N y} (≺-ext B1* []) (Rel.after-φ RS x un nl)

      i : instantOf p ≡ instantOf y ⇔ instantOf p* ≡ instantOf (Rel.φ RS N y)
      i = proj₁ (proj₂ (past-behind {p} {p*} {y} {Rel.φ RS N y} (RestAt.twin RR N (ct-sib-fair N {2} (λ ())) x un nl)
            (≺-trans {p} {A1} {y} (≺-ext p []) lt) (≺-trans {p*} {B1*} {Rel.φ RS N y} (≺-ext p* []) lt*)))

  -- AND THE TWO SUBSCRIPTIONS DO, where the hot has a burst.
  burst-hang : ∀ {N b g} ⦃ _ : OkAt Sp N ⦄ → Bd N b g → T (inside A1 b) → SrcHang (maps env) ρ p p* RS HB N A1 B1*
  burst-hang {N} ⦃ ok ⦄ bd ins = record
    { ok     = ok
    ; cuts   = env-cut (maps env) ρ N (alignedAt-⊕ {Ψ = maps env} {ρ = ρ} (λ i → al i N) (ix 1) (ix 1) (λ ()))
        (puts (clears (seat-dn [ ix 1 ] [ ix 1 ] (seat-of lk N))) refl)
    ; below  = λ {y} o l ls l* ls* → seat-root (seat-dn [ ix 1 ] [ ix 1 ] (seat-of lk N)) (linked-r (linked-l (proj₁ (lk N)) (ix 1)) (ix 1))
        (ord-down {asRoot} {A1} {B1*} {y} {Rel.φ RS N y} (l ∷ ls) (l* ∷ ls*) (sub-behind o))
        (λ {c} {u} {u*} F → ord-down {c} {u} {u*} {y} {Rel.φ RS N y} (l ∷ ls) (l* ∷ ls*) (twin-at o (fair-dn [] [ ix 1 ] F)))
    ; ords   = λ {b} {u} {u*} F _ → ord-meet {b} (ord-down {b} {u} {u*} {p} {p*} [ ix 1 ] [ ix 1 ] (fair-ord F))
    ; apart  = λ _ B _ → fair-rt B
    ; btw    = λ {k} (_ , x , un , nl) → (λ lt → ⊥-elim (≺-irrefl {A1} (≼-≺-≺ {A1} {k} {A1} (Rel.after RS x) lt)))
                                     , (λ lt → ⊥-elim (far {Rel.φ RS N k} (Rel.after-φ RS x un nl) lt))
    ; before = λ {k} ((_ , x) , _) lt → ⊥-elim (≺-irrefl {A1} (≼-≺-≺ {A1} {k} {A1} (Rel.after RS x) lt))
    ; after  = λ {_} {_} {l} _ _ y lt → ⊥-elim (far {l} (Rel.after* RS y) lt)
    ; marked = mark-q (burstH bd ins)
    ; off*   = λ {l} y le → ≺-irrefl {B1*} (≺-≼-≺ {B1*} {A1*} {B1*} (≺-ext B1* []) (≼-trans {A1*} {l} {B1*} (Rel.after* RS y) (⊑-≼ le))) }
    where
      far : ∀ {l} → A1* ≼ l → l ≺ B1* → ⊥
      far {l} le lt = ≺-irrefl {B1*} (≺-≼-≺ {B1*} {A1*} {B1*} (≺-ext B1* []) (≺→≼ {A1*} {B1*} (≼-≺-≺ {A1*} {l} {B1*} le lt)))

      twin-at : ∀ {y} → Own (TR (Tab n s ρ A1 N)) (Rel.Late RS N) y → ∀ {c u u*} → Fair (maps env) ρ N A1 A1* c u u* → Order c u u* y (Rel.φ RS N y)
      twin-at (_ , x , un , nl) F = RestAt.twin RR N F x un nl

  ----------------------------------------------------------------------
  -- Both ways

  private
    Hang : ℕ → Pos → Pos → Set₁
    Hang N = SrcHang (maps env) ρ p p* RS HB N

    X : ℕ → Pos → Pos → Set₁
    X N z z* = EnvCut (maps env) ρ N z z* × SrcFair N z z*

  src-hangs→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {b g} → HB N b g → Σ Pos λ b* → Σ Tag λ g* → AnnBd* N b* g* × Hang N b b* × HangTo (Hang N) g g*
  src-hangs→ N (keepH x) with Inter.BCorrX.to (RestAt.bcorr-env RR N) (SameBd.from (Out.bd-pin Rs) x)
  ... | b* , g* , bd* , bt , pw , ex , tg = b* , g* , ann-of bd* , own-hang bt pw ex (mark (keepH x)) (mark bd*) , tag x bd* tg
    where
      tag : ∀ {g g*} → Bd N _ g → Rel.Bd* RS N b* g* → SR.TagToX N (X N) g g* → HangTo (Hang N) g g*
      tag _  _   SR.plain-free           = HangTo.plain-free
      tag bd bd* (SR.both-held bt pw ex) = HangTo.both-held (own-hang bt pw ex (mark-q (keepH bd)) (mark-q bd*))
  src-hangs→ N (burstH x ins) with Inter.BCorrX.to (RestAt.bcorr-env RR N) (SameBd.from (Out.bd-pin Rs) x)
  ... | b* , g* , bd* , bt , pw , ex , _ =
    b* , held B1* , ConnBd.burstB (SameBd.to (Out.bd-pin* Rs) bd*) (src-deep bd* (proj₁ (src-home (proj₂ ex)) ins))
    , own-hang bt pw ex (mark (keepH x)) (mark bd*) , HangTo.both-held (burst-hang x ins)

  src-hangs← : ∀ N ⦃ _ : OkAt Sp N ⦄ {b* g*} → AnnBd* N b* g* → Σ Pos λ b → Σ Tag λ g → HB N b g × Hang N b b* × HangFrom (Hang N) g g*
  src-hangs← N {b*} x* = go (ann-src x*)
    where
      tag : ∀ {b g g*} → Rel.Bd RS N b g → Rel.Bd* RS N b* g* → SR.TagFromX N (X N) g g* → HangFrom (Hang N) g g*
      tag _  _   SR.elab-free            = HangFrom.elab-free
      tag bd bd* (SR.both-held bt pw ex) = HangFrom.both-held (own-hang bt pw ex (mark-q (keepH (SameBd.to (Out.bd-pin Rs) bd))) (mark-q bd*))

      go : ∀ {g*} → (Σ Tag λ g₀ → Rel.Bd* RS N b* g₀ × (g* ≡ g₀ ⊎ g* ≡ held B1* × T (inside A1* b*)))
         → Σ Pos λ b → Σ Tag λ g → HB N b g × Hang N b b* × HangFrom (Hang N) g g*
      go (g₀ , bd* , tg) with Inter.BCorrX.from (RestAt.bcorr-env RR N) bd*
      ... | b , g , bd , bt , pw , ex , tx = at tg
        where
          x = SameBd.to (Out.bd-pin Rs) bd
          H = own-hang bt pw ex (mark (keepH x)) (mark bd*)

          at : ∀ {g*} → g* ≡ g₀ ⊎ g* ≡ held B1* × T (inside A1* b*) → Σ Pos λ b → Σ Tag λ g → HB N b g × Hang N b b* × HangFrom (Hang N) g g*
          at (inj₁ refl)         = b , g , keepH x , H , tag bd bd* tx
          at (inj₂ (refl , ins)) = b , held A1 , burstH x home , H , HangFrom.both-held (burst-hang x home)
            where home = proj₂ (src-home (proj₂ ex)) (⊑-inside (⊑-trans (⊑-snoc⁺ B1*) (inside-⊑ A1* b* ins)))

-- The same, at the new hot's boundaries in the body's scope.
module _ {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) N (o : OkAt Sp N) where
  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a* using (D′; D*′; Ψ′; hD-bd; hD*-bd)

  new-hangs→ : ∀ {b g} → dbd D′ (here refl) N b g
             → Σ Pos λ b* → Σ Tag λ g* → dbd D*′ (here refl) N b* g* × hang (Ψ′ Rs (here refl) N) b b* × HangTo (hang (Ψ′ Rs (here refl) N)) g g*
  new-hangs→ {b} {g} bd₁ =
    let (b* , g* , bd* , h) = ConnHangs.src-hangs→ n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al lk N ⦃ o ⦄ (subst (λ B → B N b g) hD-bd bd₁)
    in b* , g* , subst (λ B → B N b* g*) (sym hD*-bd) bd* , h

  new-hangs← : ∀ {b* g*} → dbd D*′ (here refl) N b* g*
             → Σ Pos λ b → Σ Tag λ g → dbd D′ (here refl) N b g × hang (Ψ′ Rs (here refl) N) b b* × HangFrom (hang (Ψ′ Rs (here refl) N)) g g*
  new-hangs← {b*} {g*} bd* =
    let (b , g , bd₁ , h) = ConnHangs.src-hangs← n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al lk N ⦃ o ⦄ (subst (λ B → B N b* g*) hD*-bd bd*)
    in b , g , subst (λ B → B N b g) (sym hD-bd) bd₁ , h
