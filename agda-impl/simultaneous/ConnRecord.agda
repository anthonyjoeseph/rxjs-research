{-# OPTIONS --guardedness #-}

-- THE CONNECT'S RECORD, assembled (`ConnRec.ct-rel`): its rows' and
-- hangs' facts (`ConnTable`), its hangs across cuts (`ConnStable`), and
-- its pair, the body's and the source's boundaries partnered as one
-- connect's.
module simultaneous.ConnRecord where

open import Data.List using (_∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Data.Unit using (⊤; tt)
open import Data.Sum using (inj₁; [_,_]; [_,_]′)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Timeline)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (ext)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (Rel; module Rel; OkAt; across-of; steady-of; Corr)
open import simultaneous.TableKit using (TR)
open import simultaneous.HorizonConn using (Mark; PairOwes; module PairOwes)
open import simultaneous.HorizonCorr using (module Inter; module Sub; Own; OwnPut; Btw; PB; PA)
open import simultaneous.TablePos using (Ren)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (Out; EnvR; maps; lw; lw*)
open import simultaneous.TableFlat using (module TabRows)
open import simultaneous.TableHot using (module ConnEnv)
open TabRows using (endAt; endAt-I; endAt-E)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnStable using (module ConnStab)

module ConnRec {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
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
  open ConnStab n s b ρ uρ ρι ρ* uρ* env p p* a a* Rs Ob al lk using (stable)

  postulate
    ct-corr        : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p p* (φ′ N) (Put′ N) (Late′ N) (TR (P N)) (TR (Q N))

  postulate
    ct-body-src : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → CP.IS.Between N z z*
                → Btw (Own (βc N) (Rel.Late Rb N)) (Rel.φ Rb N) z z*
    ct-body-src-put : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → CP.IS.PutBefore N z z*
                    → PB (OwnPut (βc N) (Rel.Put Rb N)) z z*
    ct-body-src-put← : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → CP.IS.PutAfter N z z*
                     → PA (OwnPut (βc N) (Rel.Put Rb N)) z z*

  postulate
    -- THE BODY'S PARTNERS CUT THE SOURCE'S PINS ALIKE, as they cut its
    -- hot.  The hot drops the pins past the source's end
    -- (`simultaneous.HotRows`), so the body's own record
    -- (`RestAt.bcorr-env`) says nothing of them; a connect still keeps
    -- them, placed where the source puts them.
    ct-body-pins : ∀ N ⦃ _ : OkAt Sp N ⦄ → CP.IB.BCorrX N (BodyX N)

  ct-body-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → CP.IB.BCorrX N (CP.SrcCut N)
  ct-body-bcorr N = Inter.weakenX _ _ _ _ _ (λ {z} {z*} → body-cut {N} {z} {z*}) (ct-body-pins N)

  -- What the parts owe the pair, at a cut.
  ct-owes : ∀ N ⦃ _ : OkAt Sp N ⦄ → PairOwes (conn-parts N)
  PairOwes.φc-body    (ct-owes N) {k} {e} = ct-φc-body {N} {k} {e}
  PairOwes.φc-echo    (ct-owes N) {k} {e} = ct-φc-echo {N} {k} {e}
  PairOwes.φc-env     (ct-owes N) = λ ()
  PairOwes.late-body  (ct-owes N) {k} {e} = ct-late-body {N} {k} {e}
  PairOwes.late-echo  (ct-owes N) {k} {e} = ct-late-echo {N} {k} {e}
  PairOwes.put-split  (ct-owes N) {k} {e} {l} = ct-put-split {N} {k} {e} {l}
  PairOwes.img-off    (ct-owes N) {k} {z*} = ct-img-off {N} {k} {z*}
  PairOwes.img-after  (ct-owes N) {k} = ct-img-after {N} {k}
  PairOwes.put-off    (ct-owes N) {k} {e} {l} {z*} = ct-put-off {N} {k} {e} {l} {z*}
  PairOwes.body-src   (ct-owes N) {z} {z*} = ct-body-src {N} {z} {z*}
  PairOwes.end→       (ct-owes N) {c} = ct-end→ {N} {c}
  PairOwes.end←       (ct-owes N) {c*} = ct-end← {N} {c*}
  PairOwes.rows-after (ct-owes N) {k} {e} = ct-rows-after {N} {k} {e}
  PairOwes.env-p      (ct-owes N) = λ ()

  ct-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (P N)) (Late′ N)) (φ′ N) (OwnPut (TR (P N)) (Put′ N)) (ct-bd N) (ct-bd* N)
  ct-bcorr N = Sub.restrict
    (λ { (e , x , un , nl) → inj₁ (e , ct-conn→ x , un , nl) })
    (λ { ((e , x) , pl) → inj₁ ((e , ct-conn→ x) , pl) })
    (CP.IC.forget N (CX.PairX.conn-corrX N (SrcX N) (ct-src-bcorr N) (CP.SrcCut N) (ct-body-bcorr N) (λ _ _ → ⊤) (λ x → x) (λ _ → tt) (λ _ _ _ _ → tt) tt (ct-owes N)
      (λ {b} {g} {y} {e} → ct-gap-src {N} {b} {g} {y} {e})
      (λ {b} {g} {y} {e} → ct-gap-src* {N} {b} {g} {y} {e})
      (λ {b} {q} {y} {e} → ct-held-src {N} {b} {q} {y} {e})
      (λ {b} {q} {y} {e} → ct-held-src* {N} {b} {q} {y} {e})
      (λ {b} {q} {y} {e} → ct-held-body {N} {b} {q} {y} {e})
      (λ {z} {z*} → ct-body-src-put {N} {z} {z*})
      (λ {z} {z*} → ct-body-src-put← {N} {z} {z*})))

  ct-rel : Rel Sp P Q p p*
  ct-rel = record
    { φ = φ′ ; Put = Put′ ; Late = Late′ ; corr = ct-corr ; bk = bk′ ; in-bk = ct-in-bk ; pb-few = ct-pb-few
    ; func = ct-func ; func* = ct-func* ; flat = ct-flat ; flat* = ct-flat*
    ; pin-in = ct-pin-in ; pin-in* = ct-pin-in* ; got = ct-got ; got* = ct-got*
    ; after = ct-after ; after* = ct-after* ; after-φ = ct-after-φ ; pin-after* = ct-pin-after*
    ; Bd = ct-bd ; Bd* = ct-bd* ; bounded = ct-bounded ; bounded* = ct-bounded* ; bcorr = ct-bcorr ; across = across-of ct-bcorr stable ; steady = steady-of stable }
