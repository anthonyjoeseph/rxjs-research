{-# OPTIONS --safe --guardedness #-}

-- THE CONNECT'S RECORD, assembled (`ConnRec.ct-rel`): its rows' and
-- hangs' facts (`ConnTable`), its rows' correspondence (`ConnCorr`), its
-- hangs across cuts (`ConnStable`), and
-- its pair, the body's and the source's boundaries partnered as one
-- connect's.
module simultaneous.ConnRecord where

open import Data.List using ([_]; [])
open import Data.Product using (_,_; proj₂)
open import Data.Unit using (⊤; tt)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl)

open import denotation.EmissionSet using (_≺_; _≼_; module Connecting)
open import denotation.Laws.Modulus using (≺→≼; ≺-≼-≺; ≺-trans; ≺-ext)
open import denotation.Position using (ix; _⊕_)
open import simultaneous.TablePos using (Tab*; Tab)
open import simultaneous.TableCorr using (Rel; module Rel; OkAt; across-of; steady-of)
open import simultaneous.TableKit using (TR)
open import simultaneous.HorizonConn using (PairOwes; module PairOwes)
open import simultaneous.HorizonCorr using (module Inter; module Sub; Own; OwnPut)
open import simultaneous.TableEnv using (Heard)
open import simultaneous.TableFlat using (module TabRows; ≼-ˡ)
open import simultaneous.TableHot using (annZs; module ConnEnv)
open TabRows using (endAt; endAt-I; endAt-E)
open import simultaneous.ConnPos using (src-past; if-t→)
open import simultaneous.ConnCx using (ConnCx; module ConnCx)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnPast using (module ConnPas)
open import simultaneous.ConnStable using (module ConnStab)
open import simultaneous.ConnCorr using (module ConnCor)

module ConnRec {Γ A B} (cx : ConnCx Γ A B) where

  open ConnCx cx

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open Conn n s b ρ uρ ρι ρ* uρ* env p p* a a* using (P; Q; isBody; module ConnTab)
  open ConnTab Rs Ob al lk
  open ConnStab cx using (stable)
  open ConnPas cx using (ct-body-src; ct-body-src-put; ct-body-src-put←; ct-body-pins)
  open ConnCor cx using (ct-corr)

  ct-body-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → CP.IB.BCorrX N (CP.SrcCut N)
  ct-body-bcorr N = Inter.weakenX _ _ _ _ _ (λ {z} {z*} → body-cut {N} {z} {z*}) (ct-body-pins N)

  src-put-after : ∀ {N j l₀} ⦃ _ : OkAt Sp N ⦄ → Pσ N j l₀ → (p* ⊕ [ ix 0 ]) ≺ l₀
  src-put-after {N} {j} (inj₁ (refl , (_ , x , un , nl))) =
    ≺-≼-≺ {p* ⊕ [ ix 0 ]} {Rel.φ RS N j} {φσ N j} (src-past {p*} {Rel.φ RS N j} (Rel.after-φ RS x un nl)) (≼-ˡ (Rel.φ RS N j) (annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* j))
  src-put-after {N} (inj₂ (inj₁ (_ , _ , l , (_ , _ , y) , _ , refl))) =
    ≺-≼-≺ {p* ⊕ [ ix 0 ]} {l} (src-past {p*} {l} (Rel.after* RS y)) (≼-ˡ l (annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l))
  src-put-after (inj₂ (inj₂ (_ , _ , l , _ , _ , y , refl)))       = ≺-≼-≺ {p* ⊕ [ ix 0 ]} {l} (src-past {p*} {l} (Rel.after* RS y)) (≼-ˡ l [ ix 0 ])

  echo-after : ∀ {N j e l} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Put′ N (j ⊕ [ ix 0 ]) l → p* ≼ l
  echo-after x pl with echo-put x pl
  ... | _ , _ , l₀ , _ , _ , pσ , refl =
    ≺→≼ {p*} {l₀ ⊕ [ ix 0 ]} (≺-trans {p*} {p* ⊕ [ ix 0 ]} {l₀ ⊕ [ ix 0 ]} (≺-ext p* []) (≺-≼-≺ {p* ⊕ [ ix 0 ]} {l₀} (src-put-after pσ) (≼-ˡ l₀ [ ix 0 ])))

  -- A PLACEMENT LIES PAST THE CONNECT: a body row's is an elaborated row,
  -- an echo's lies under its source row's.
  ct-put-after : ∀ {N k e l} ⦃ _ : OkAt Sp N ⦄ → CB.Cc N k e → Put′ N k l → p* ≼ l
  ct-put-after (Connecting.body x) pl       = ct-after* (ct-conn*← (Connecting.body (proj₂ (proj₂ (if-t→ (body-true x) pl)))))
  ct-put-after (Connecting.burst x _) pl    = echo-after x pl
  ct-put-after (Connecting.echo x _ _ _) pl = echo-after x pl
  ct-put-after (Connecting.kept x _ _ _) pl = echo-after x pl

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
  PairOwes.end→       (ct-owes N) {c} = ct-end→ {N} {c}
  PairOwes.end←       (ct-owes N) {c*} = ct-end← {N} {c*}
  PairOwes.rows-after (ct-owes N) {k} {e} = ct-rows-after {N} {k} {e}
  PairOwes.env-p      (ct-owes N) = λ ()
  PairOwes.put-after  (ct-owes N) {k} {e} {l} = ct-put-after {N} {k} {e} {l}
  PairOwes.env-put-p  (ct-owes N) = (λ ()) , (λ ())

  ct-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (P N)) (Late′ N)) (φ′ N) (OwnPut (TR (P N)) (Put′ N)) (ct-bd N) (ct-bd* N)
  ct-bcorr N = Sub.restrict
    (λ { (e , x , un , nl) → inj₁ (e , ct-conn→ x , un , nl) })
    (λ { ((e , x) , pl) → inj₁ ((e , ct-conn→ x) , pl) })
    (CP.IC.forget N (CX.PairX.conn-corrX N (SrcX N) (SE.SrcSees N) (ct-src-bcorr N) (CP.SrcCut N) (ct-body-bcorr N) (λ _ _ → ⊤) (λ x → x) (λ _ → tt) (λ _ _ _ _ → tt) tt (ct-owes N)
      (λ {b} {g} {y} {e} → ct-gap-src {N} {b} {g} {y} {e})
      (λ {b} {g} {y} {e} → ct-gap-src* {N} {b} {g} {y} {e})
      (λ {b} {q} {y} {e} → ct-held-src {N} {b} {q} {y} {e})
      (λ {b} {q} {y} {e} → ct-held-src* {N} {b} {q} {y} {e})
      (λ {b} {q} {y} {e} → ct-held-body {N} {b} {q} {y} {e})
      (λ {z} {z*} → ct-body-src {N} {z} {z*})
      (λ {z} {z*} → ct-body-src-put {N} {z} {z*})
      (λ {z} {z*} → ct-body-src-put← {N} {z} {z*})))

  ct-rel : Rel Sp P Q p p*
  ct-rel = record
    { φ = φ′ ; Put = Put′ ; Late = Late′ ; Hd = Heard ρι ρ* ; corr = ct-corr ; bk = bk′ ; in-bk = ct-in-bk ; pb-few = ct-pb-few
    ; func = ct-func ; func* = ct-func* ; flat = ct-flat ; flat* = ct-flat*
    ; pin-in = ct-pin-in ; pin-in* = ct-pin-in* ; got = ct-got ; got* = ct-got*
    ; after = ct-after ; after* = ct-after* ; after-φ = ct-after-φ ; pin-after* = ct-pin-after*
    ; Bd = ct-bd ; Bd* = ct-bd* ; bounded = ct-bounded ; bounded* = ct-bounded* ; bcorr = ct-bcorr ; across = across-of ct-bcorr stable ; steady = steady-of stable }
