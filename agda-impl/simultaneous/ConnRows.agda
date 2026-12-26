{-# OPTIONS --guardedness #-}

-- THE CONNECT'S ROWS ORDERED, from its children's.  A live connect row
-- is a live body row at its image, or a live source row's first child at
-- the image's (`OwnC`); a put row likewise (`PutC`).  Each order fact is
-- the body's for the one and the source's, one label down, for the
-- other, and across the two is `ConnPast`'s: a source row's descendant
-- seen from the body.
module simultaneous.ConnRows where

open import Data.List using ([]; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; subst; subst₂; sym)
open import Relation.Nullary using (¬_; yes; no)

open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; inside; cascade; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (pin; Unpinned; _≺_; module Connecting)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≼-≺-≺; ≺-absurd; ≼-split)
open import denotation.Laws.Count using (⊑?)
open import denotation.Laws.Worlds using (W; module InvAt; inW; step; here; plain-ix; shrink; shrink⁼; _⊑_; ⊑-refl; ⊑-≼; ⊑-trans; ⊑-snoc; ⊑-snoc⁺; ⊕-injˡ; inside-⊑; flat-under)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; module Rel; OkAt)
open import simultaneous.HorizonCorr using (Own; ix0-first)
open import simultaneous.TableKit using (TR)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TablePos using (asRow; asPut; asRoot; Linked; linked-l; linked-r; linked-r*; Order; Ahead; _⊕ˡ_; ⊕ˡ-++; ⊑-⊕ˡ;
  inst-ˡ; apart-ext; ord-down; ahead-up; twin-sym; other)
open import simultaneous.TableDen using (admits-step; dlist; tab-at; transfer⁼; w-mono)
open import simultaneous.TableFair using (abroad; Abroad; Prior; Good; good; Parts; Seated; roots; fair-ord; fair-to; fair-dn; fair-wk; seat-wk; Watches;
  watch)
open import simultaneous.TableEnv using (rel-twin; RestAt; EnvTo; EnvFrom; HotAt; World; at-hot; maps; lw; lw*)
open import simultaneous.TableHot using (reader*; SrcHang; module ConnEnv)
open import simultaneous.PosDown using (tw-as; as-sym; as-ext; Aside; tw-ah; bh-btw; ext⇔; past-dn)
open import simultaneous.ConnPos using (if-t→)
open import simultaneous.ConnCx using (ConnCx; module ConnCx)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.ConnPast using (module ConnPas)
open import simultaneous.ConnStable using (module ConnStab)
open import simultaneous.ConnCorr using (module ConnCor)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (elab; annotate)

module ConnRow {Γ A B} (cx : ConnCx Γ A B) where

  open ConnCx cx

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open Conn n s b ρ uρ ρι ρ* uρ* env p p* a a* using (P; Q; module ConnTab)
  open ConnTab Rs Ob al lk
  open ConnFair n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk using (A0; A0*; A1; A1*; zs; ez; up; to-src; fair-up; ct-sib-fair; src-good; body-good; under-view; abroad-at)
  open ConnPas cx
    using (RB; RR; zs*; Fair₀; Fair₁; live-row; SParts; row₀; row₁; put₀; put₁; from-body; hot-to; hot-from; ct-apart-bs*; pin-past)
  open ConnStab cx using (img-⊑; burst→; kept-row; echo-un; pσ-row; pin-inj)
  open ConnCor cx using (OwnC; bodyC; echoC; put-body)

  -- A PUT CONNECT ROW, by part.
  data PutC (N : ℕ) : Pos → Pos → Set where
    bodyP : ∀ {k e l e*} → βc N k e → Rel.Put Rb N k l → βc* N l e* → PutC N k l
    echoP : ∀ {j e l₀} → σc N j e → Pσ N j l₀ → PutC N (j ⊕ [ ix 0 ]) (l₀ ⊕ [ ix 0 ])

  put-c : ∀ {N k e l} → TR (P N) k e → Put′ N k l → PutC N k l
  put-c {N} {k} {l = l} x pu with ct-conn→ x
  ... | Connecting.body bx       = let (pl , _ , y) = if-t→ (body-true bx) pu in bodyP bx pl y
  ... | Connecting.burst sx _    = let (_ , ps , eq) = echo-un sx pu in subst (PutC N k) (sym eq) (echoP sx ps)
  ... | Connecting.echo sx _ _ _ = let (_ , ps , eq) = echo-un sx pu in subst (PutC N k) (sym eq) (echoP sx ps)
  ... | Connecting.kept sx _ _ _ = let (_ , ps , eq) = echo-un sx pu in subst (PutC N k) (sym eq) (echoP sx ps)

  -- Two labels down a source row's image, whichever way it is written.
  img-walk : ∀ N j us → Rel.φ RS N j ⊕ˡ (sub (reader* p*) ∷ (ez N j ++ us)) ≡ φσ N j ⊕ˡ us
  img-walk N j us = ⊕ˡ-++ (Rel.φ RS N j) (zs N j) us

  ----------------------------------------------------------------------
  -- Each live row linked, seated, and in its lanes

  o-linked : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l} → OwnC N k l → Linked k l
  o-linked N (bodyC x un nl)     = RestAt.linked RB N x un nl
  o-linked N (echoC {j} x un nl) = linked-r (linked-l (linked-r* (RestAt.linked RR N x un nl) (zs N j)) (ix 0)) (ix 0)

  o-seat : ∀ N ⦃ _ : OkAt Sp N ⦄ {y m} → OwnC N y m → ∀ l ls l* ls* → Seated (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (m ⊕ˡ (l* ∷ ls*))
  o-seat N (bodyC x un nl) l ls l* ls* = seat-wk (RestAt.own-seat RB N x un nl l ls l* ls*)
  o-seat N (echoC {j} x un nl) l ls l* ls* =
    subst (Seated (maps env) ρ N (j ⊕ˡ (ix 0 ∷ l ∷ ls))) (img-walk N j (ix 0 ∷ l* ∷ ls*))
      (RestAt.own-seat RR N x un nl (ix 0) (l ∷ ls) (sub (reader* p*)) (ez N j ++ ix 0 ∷ l* ∷ ls*))

  -- What made a row's put is seen from what subscribes under the row: a
  -- put row that is no pin is late, and has no image.
  p-roots : ∀ N ⦃ _ : OkAt Sp N ⦄ {y y′ m m′} → OwnC N y m → PutC N y′ m′ → y ≡ y′ → ∀ l ls l* ls* → ∀ {t c r r*} → instantOf y′ ≡ cascade t r c → instantOf m′ ≡ cascade t r* c
          → Fair₀ N (y ⊕ˡ (l ∷ ls)) (m ⊕ˡ (l* ∷ ls*)) asRoot r r*
  p-roots N (bodyC x un nl) (bodyP x′ pl _) refl l ls l* ls* = λ e e* → fair-wk (RestAt.put-roots RB N x un nl x′ pl l ls l* ls* e e*)
  p-roots N (bodyC x _ _) (echoP {j} sx _) refl _ _ _ _ = ⊥-elim (proj₁ (ct-apart-bs x sx) (⊑-refl (j ⊕ [ ix 0 ])))
  p-roots N (echoC {j} x _ _) (bodyP x′ _ _) refl _ _ _ _ = ⊥-elim (proj₁ (ct-apart-bs x′ x) (⊑-refl (j ⊕ [ ix 0 ])))
  p-roots N (echoC {j} x un nl) (echoP {j′} sx ps) eq l ls l* ls* with ⊕-injˡ j j′ eq
  p-roots N o@(echoC {j} _ _ _) (echoP _ (inj₁ (refl , _))) _ l ls l* ls* | refl = λ e e* →
    roots (o-seat N o l ls l* ls*) (trans (inst-ˡ (j ⊕ [ ix 0 ]) (l ∷ ls)) e) (trans (inst-ˡ (φσ N j ⊕ [ ix 0 ]) (l* ∷ ls*)) e*)
  p-roots N (echoC _ _ nl) (echoP _ (inj₂ (inj₁ (_ , lt , _)))) _ _ _ _ _ | refl = ⊥-elim (nl lt)
  p-roots N (echoC {j} x un nl) (echoP _ (inj₂ (inj₂ (_ , x′ , l₀ , _ , pl , _ , refl)))) _ l ls l* ls* | refl = λ e e* →
    subst (λ w* → Fair₀ N (j ⊕ˡ (ix 0 ∷ l ∷ ls)) w* asRoot _ _) (img-walk N j (ix 0 ∷ l* ∷ ls*))
      (RestAt.put-roots RR N x un nl x′ pl (ix 0) (l ∷ ls) (sub (reader* p*)) (ez N j ++ ix 0 ∷ l* ∷ ls*)
        (trans (sym (inst-⊕ j [ ix 0 ])) e) (trans (sym (trans (inst-⊕ (l₀ ⊕ [ ix 0 ]) [ ix 0 ]) (inst-⊕ l₀ [ ix 0 ]))) e*))

  ----------------------------------------------------------------------
  -- The rows apart

  -- Two source rows' first children, apart as the rows' images are.
  echo-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {j j′ e e′} → σc N j e → σc N j′ e′ → Unpinned e → Unpinned e′ → ¬ Rel.Late RS N j → ¬ Rel.Late RS N j′ → ¬ j ≡ j′
             → ¬ (φσ N j ⊕ [ ix 0 ]) ⊑ (φσ N j′ ⊕ [ ix 0 ])
  echo-apart N {j} {j′} x x′ un un′ nl nl′ ne =
    subst₂ (λ u v → ¬ u ⊑ v) (⊕ˡ-++ (Rel.φ RS N j) (zs N j) (ix 0 ∷ [])) (⊕ˡ-++ (Rel.φ RS N j′) (zs N j′) (ix 0 ∷ []))
      (apart-ext (zs N j ++ ix 0 ∷ []) (zs N j′ ++ ix 0 ∷ [])
        (RestAt.apart RR N x x′ un un′ nl nl′ ne) (RestAt.apart RR N x′ x un′ un nl′ nl (λ e → ne (sym e))))

  -- An elaborated body row and an annotated source row's image apart.
  img-off : ∀ N ⦃ _ : OkAt Sp N ⦄ {l e* j e} → βc* N l e* → σc N j e → Unpinned e → ¬ Rel.Late RS N j → ¬ l ⊑ (φσ N j ⊕ [ ix 0 ])
  img-off N y x un nl = proj₁ (ct-apart-bs* y (proj₁ (proj₂ (φσ-row x un nl))))

  o-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′ l′} → OwnC N k l → OwnC N k′ l′ → ¬ k ≡ k′ → ¬ l ⊑ l′
  o-apart N (bodyC x un nl) (bodyC x′ un′ nl′) ne = RestAt.apart RB N x x′ un un′ nl nl′ ne
  o-apart N (bodyC x un nl) (echoC x′ un′ nl′) _ = proj₂ (off (put-body x′ (inj₁ (refl , (_ , x′ , un′ , nl′))) x un nl))
    where
      off : ∀ {u u* y y*} → Ahead u u* y y* → ¬ u* ⊑ y* × ¬ y* ⊑ u*
      off (_ , c , d , _) = c , d
  o-apart N (echoC x un nl) (bodyC x′ un′ nl′) _ = proj₁ (proj₂ (put-body x (inj₁ (refl , (_ , x , un , nl))) x′ un′ nl′))
  o-apart N (echoC x un nl) (echoC x′ un′ nl′) ne = echo-apart N x x′ un un′ nl nl′ (λ e → ne (cong (_⊕ [ ix 0 ]) e))

  p-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′ l′} → PutC N k l → OwnC N k′ l′ → k ≺ k′ → ¬ l ⊑ l′ ⊎ l ≡ l′
  p-apart N (bodyP x pl _) (bodyC x′ un nl) lt = RestAt.put-apart RB N x pl x′ un nl lt
  p-apart N (bodyP _ _ y) (echoC x un nl) _ = inj₁ (img-off N y x un nl)
  p-apart N (echoP sx ps) (bodyC x un nl) _ = inj₁ (proj₁ (proj₂ (put-body sx ps x un nl)))
  p-apart N (echoP {l₀ = l₀} sx ps) (echoC {j′} x un nl) _ with l₀ ≟ᵖ φσ N j′
  ... | yes refl = inj₂ refl
  ... | no ne    = inj₁ λ le → under (⊑-snoc (φσ N j′) le)
    where
      under : (l₀ ⊕ [ ix 0 ]) ⊑ φσ N j′ ⊎ l₀ ⊕ [ ix 0 ] ≡ φσ N j′ ⊕ [ ix 0 ] → ⊥
      under (inj₁ u)  = flat-under (tab-at n (annotate (elab ρι s)) uρ* (lw* env) (admits-step (lw* env) a*) N) (proj₂ (pσ-row sx ps)) (proj₁ (proj₂ (φσ-row x un nl))) u
      under (inj₂ eq) = ne (⊕-injˡ l₀ (φσ N j′) eq)

  -- A body row lies before a source row's first child where its image
  -- lies before where the child is put.
  past-echo : ∀ N ⦃ _ : OkAt Sp N ⦄ {j e l₀ k e₀} → σc N j e → Pσ N j l₀ → βc N k e₀ → Unpinned e₀ → ¬ Rel.Late Rb N k
            → k ≺ (j ⊕ [ ix 0 ]) → Rel.φ Rb N k ≺ (l₀ ⊕ [ ix 0 ])
  past-echo N {j} {l₀ = l₀} {k} sx ps x un nl lt =
    let (o , off , _) = put-body sx ps x un nl
    in other {l₀ ⊕ [ ix 0 ]} {Rel.φ Rb N k} off (λ h → ≺-absurd {k} {j ⊕ [ ix 0 ]} lt (Equivalence.from o h))

  ----------------------------------------------------------------------
  -- A pair fair to the connect, against its rows

  -- An order against a source row, down its descendants.
  echo-dn : ∀ N {c u u* j} zs′ zs″ → Order c u u* j (Rel.φ RS N j) → Order c u u* (j ⊕ˡ zs′) (φσ N j ⊕ˡ zs″)
  echo-dn N {c} {u} {u*} {j} zs′ zs″ o = ord-down {c} {u} {u*} zs′ zs″ (ord-down {c} {u} {u*} [] (zs N j) o)

  o-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {c u u*} → Fair₀ N A1 A1* c u u* → Fair₀ N A0 A0* c u u* → ∀ {k l} → OwnC N k l → Order c u u* k l
  o-twin N G F (bodyC x un nl) = RestAt.twin RB N (up N G F) x un nl
  o-twin N {c} {u} {u*} G _ (echoC {j} x un nl) = echo-dn N {c} {u} {u*} {j} [ ix 0 ] [ ix 0 ] (RestAt.twin RR N G x un nl)

  c-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {c u u*} → Fair₀ N p p* c u u* → ∀ {k l} → OwnC N k l → Order c u u* k l
  c-twin N F = o-twin N (to-src F) (fair-dn (ix 0 ∷ []) (ix 0 ∷ []) F)

  -- A source row's first child put, against what the source orders its
  -- put against.
  put-dn : ∀ N ⦃ _ : OkAt Sp N ⦄ {j l u u*} ws → Aside j l u u* → Aside (j ⊕ [ ix 0 ]) (l ⊕ˡ ws ⊕ [ ix 0 ]) u u*
  put-dn N {j} {l} {u} {u*} ws A = as-ext {j ⊕ [ ix 0 ]} {l ⊕ˡ ws} {u} {u*} [] [ ix 0 ] [] [] (as-ext {j} {l} {u} {u*} [ ix 0 ] ws [] [] A)

  p-ahead : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair₀ N p p* asRow u u* → ∀ {k l} → PutC N k l → Aside k l u u*
  p-ahead N F (bodyP x pl _) = RestAt.put-ahead RB N (fair-up N F) x pl
  p-ahead N {u} {u*} F (echoP {j} _ (inj₁ (refl , (_ , x , un , nl)))) =
    as-sym {u} {u*} {j ⊕ [ ix 0 ]} {φσ N j ⊕ [ ix 0 ]} (tw-as {u} {u*} {j ⊕ [ ix 0 ]} {φσ N j ⊕ [ ix 0 ]} (c-twin N F (echoC x un nl)))
  p-ahead N {u} {u*} F (echoP {j} _ (inj₂ (inj₁ (x , _ , l , (pl , _) , _ , refl)))) =
    put-dn N {j} {l} {u} {u*} (zs* N l) (RestAt.put-ahead RR N (to-src F) x pl)
  p-ahead N {u} {u*} F (echoP {j} _ (inj₂ (inj₂ (_ , x , l , _ , pl , _ , refl)))) =
    put-dn N {j} {l} {u} {u*} [ ix 0 ] (RestAt.put-ahead RR N (to-src F) x pl)

  ----------------------------------------------------------------------
  -- A put row carrying no image, against a live one's image

  echo-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {j l₀ j′ e′} → Pσ N j l₀ → σc N j′ e′ → Unpinned e′ → ¬ Rel.Late RS N j′ → ¬ j ⊕ [ ix 0 ] ≡ j′ ⊕ [ ix 0 ]
            → Aside (j ⊕ [ ix 0 ]) (l₀ ⊕ [ ix 0 ]) (j′ ⊕ [ ix 0 ]) (φσ N j′ ⊕ [ ix 0 ])
  echo-twin N {j} {l₀} {j′} ps x′ un′ nl′ ne = up-img (go ps)
    where
      Im : Pos → Set
      Im l = Aside (j ⊕ [ ix 0 ]) (l ⊕ [ ix 0 ]) j′ (Rel.φ RS N j′)

      up-img : Im l₀ → Aside (j ⊕ [ ix 0 ]) (l₀ ⊕ [ ix 0 ]) (j′ ⊕ [ ix 0 ]) (φσ N j′ ⊕ [ ix 0 ])
      up-img A = as-ext {j ⊕ [ ix 0 ]} {l₀ ⊕ [ ix 0 ]} {j′ ⊕ [ ix 0 ]} {φσ N j′} [] [] [] [ ix 0 ]
        (as-ext {j ⊕ [ ix 0 ]} {l₀ ⊕ [ ix 0 ]} {j′} {Rel.φ RS N j′} [] [] [ ix 0 ] (zs N j′) A)

      put : ∀ {l e} ws → σc N j e → ¬ Own (σc N) (Rel.Late RS N) j → Rel.Put RS N j l → Im (l ⊕ˡ ws)
      put {l} ws x nw pl = put-dn N {j} {l} {j′} {Rel.φ RS N j′} ws (RestAt.put-twin RR N x nw pl x′ un′ nl′)

      go : ∀ {l} → Pσ N j l → Im l
      go (inj₁ (refl , (_ , x , un , nl))) = put-dn N {j} {Rel.φ RS N j} {j′} {Rel.φ RS N j′} (zs N j)
        (tw-as {j} {Rel.φ RS N j} {j′} {Rel.φ RS N j′} (rel-twin RR N x x′ un un′ nl nl′ (λ e → ne (cong (_⊕ [ ix 0 ]) e))))
      go (inj₂ (inj₁ (x , lt , l , (pl , _) , _ , refl))) = put {l} (zs* N l) x (λ (_ , _ , _ , nl) → nl lt) pl
      go (inj₂ (inj₂ (_ , x , l , _ , pl , _ , refl)))    = put {l} [ ix 0 ] x (λ (_ , y , un , _) → subst Unpinned (Rel.func RS y x) un) pl

  p-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′ l′} → PutC N k l → ¬ Own (βc N) (Rel.Late Rb N) k → ¬ k ≡ k′ → OwnC N k′ l′ → Aside k l k′ l′
  p-twin N (bodyP x pl _) nw _ (bodyC x′ un nl)            = RestAt.put-twin RB N x nw pl x′ un nl
  p-twin N (bodyP x pl _) _ _ (echoC x′ un nl)             = RestAt.put-ahead RB N (row₁ N (from-body N) x′ un nl tt [] []) x pl
  p-twin N (echoP {j} {l₀ = l₀} sx ps) _ _ (bodyC {k} x un nl) =
    let (o , a , c , d) = put-body sx ps x un nl
    in o , (λ h → proj₂ (ct-apart-bs x sx) h) , d , a , c
  p-twin N (echoP _ ps) _ ne (echoC x un nl)               = echo-twin N ps x un nl ne

  ----------------------------------------------------------------------
  -- A creator's pair, against its puts, each way

  -- A source row lies in the connect's world; so what the body reaches.
  src-in : ∀ N {j e} → σc N j e → W (HotAt ρ N) p j
  src-in N x = shrink (w-mono (λ hh → let (_ , i , _ , r) = dlist (lw env) {N} hh in at-hot ρ i r) (InvAt.world (tab-at n s uρ (lw env) (admits-step (lw env) a) N) x))

  body-in : ∀ N {w} → World ρ′ N A0 w → World ρ N p w
  body-in N = transfer⁼ (λ { (inj₁ (_ , r)) → inj₂ (src-in N (src-row N r)) ; (inj₂ h) → inj₁ h }) (inW (step here plain-ix))

  own-to : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Fair₀ N p p* asRoot z z* → ∀ {j e} → σc N j e → Unpinned e → ¬ Rel.Late RS N j → j ≺ z → Rel.φ RS N j ≺ z* × ¬ Rel.φ RS N j ⊑ z*
  own-to N F x un nl lt = let B = RestAt.twin RR N (to-src F) x un nl in proj₁ (bh-btw B) lt , proj₂ (proj₂ (proj₂ B))

  own-from : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Fair₀ N p p* asRoot z z* → ∀ {j e} → σc N j e → Unpinned e → ¬ Rel.Late RS N j → Rel.φ RS N j ≺ z* → j ≺ z × ¬ j ⊑ z
  own-from N F x un nl lt = let B = RestAt.twin RR N (to-src F) x un nl in proj₂ (bh-btw B) lt , proj₁ (proj₂ (proj₂ B))

  p-to : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → EnvTo (maps env) ρ N z z* → Fair₀ N p p* asRoot z z* → ∀ {k l} → PutC N k l → k ≺ z → l ≺ z* × ¬ l ⊑ z*
  p-to N ec F (bodyP x pl _) lt =
    RestAt.put-to RB N (hot-to N (λ (_ , x₀ , un , nl) → own-to N F x₀ un nl) (λ y pt _ → RestAt.put-to RR N ec (to-src F) y pt) ec) (fair-up N F) x pl lt
  p-to N {z} {z*} ec F (echoP {j} {l₀ = l₀} _ ps) lt = past-dn {l₀} [ ix 0 ] (go ps)
    where
      jz : j ≺ z
      jz = ≺-trans {j} {j ⊕ [ ix 0 ]} {z} (≺-ext j []) lt

      go : ∀ {l′} → Pσ N j l′ → l′ ≺ z* × ¬ l′ ⊑ z*
      go (inj₁ (refl , (_ , x , un , nl)))                      = past-dn {Rel.φ RS N j} (zs N j) (own-to N F x un nl jz)
      go (inj₂ (inj₁ (x , _ , l , (pl , _) , _ , refl)))        = past-dn {l} (zs* N l) (RestAt.put-to RR N ec (to-src F) x pl jz)
      go (inj₂ (inj₂ (_ , x , l , _ , pl , _ , refl)))          = past-dn {l} [ ix 0 ] (RestAt.put-to RR N ec (to-src F) x pl jz)

  -- What the connect reaches, the creator exempt.
  p-from : ∀ N ⦃ _ : OkAt Sp N ⦄ {X z z*} → (World ρ N p z → X) → EnvFrom X (maps env) ρ N z z* → Fair₀ N p p* asRoot z z* → ∀ {k l} → PutC N k l → l ≺ z* → Prior k z ⊎ X
  p-from N {X} {z} {z*} wd ec F pc lt = go pc lt
    where
      src-wd : World ρ N A1 z → X
      src-wd w = wd (inW (shrink⁼ w))

      src : ∀ {j e l} → σc N j e → Rel.Put RS N j l → l ≺ z* → Prior j z ⊎ X
      src x pl = RestAt.put-from RR N src-wd ec (to-src F) x pl

      -- One label down a source row.
      down₀ : ∀ {j} → Prior j z ⊎ X → Prior (j ⊕ [ ix 0 ]) z ⊎ X
      down₀ (inj₂ h)     = inj₂ h
      down₀ {j} (inj₁ h) = inj₁ (past-dn {j} [ ix 0 ] h)

      up-to : ∀ {l} ws → (l ⊕ˡ ws) ≺ z* → l ≺ z*
      up-to {l} ws h = ≼-≺-≺ {l} {l ⊕ˡ ws} {z*} (⊑-≼ (⊑-⊕ˡ l ws)) h

      echo : ∀ {j l₀} → Pσ N j l₀ → l₀ ≺ z* → Prior (j ⊕ [ ix 0 ]) z ⊎ X
      echo {j} (inj₁ (refl , (_ , x , un , nl))) h =
        inj₁ (past-dn {j} [ ix 0 ] (own-from N F x un nl (up-to {Rel.φ RS N j} (zs N j) h)))
      echo (inj₂ (inj₁ (x , _ , l , (pl , _) , _ , refl))) h = down₀ (src x pl (up-to {l} (zs* N l) h))
      echo (inj₂ (inj₂ (_ , x , l , _ , pl , _ , refl))) h   = down₀ (src x pl (up-to {l} [ ix 0 ] h))

      go : ∀ {k l} → PutC N k l → l ≺ z* → Prior k z ⊎ X
      go (bodyP x pl _) h =
        RestAt.put-from RB N (λ w → wd (body-in N w)) (hot-from N (λ (_ , x₀ , un , nl) h′ → proj₁ (own-from N F x₀ un nl h′)) (λ y pt _ → src y pt) ec) (fair-up N F) x pl h
      go (echoP {l₀ = l₀} _ ps) h = echo ps (up-to {l₀} [ ix 0 ] h)

  ----------------------------------------------------------------------
  -- The connect's rows seen as another part's

  -- The source's rows' first children and their puts', with their
  -- descendants, seen from a pair.
  EParts : ℕ → Pos → Pos → (Pos → Set) → Set₁
  EParts N w w* K =
      (∀ {j e} zs′ zs″ → σc N j e → Unpinned e → ¬ Rel.Late RS N j → K j → Fair₀ N w w* asRow (j ⊕ˡ (ix 0 ∷ zs′)) (φσ N j ⊕ˡ (ix 0 ∷ zs″)))
    × (∀ {j e l₀} zs′ zs″ → σc N j e → Pσ N j l₀ → K j → Fair₀ N w w* asPut (j ⊕ˡ (ix 0 ∷ zs′)) (l₀ ⊕ˡ (ix 0 ∷ zs″)))

  -- As the source sees them.
  src-parts : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w* K} → SParts N w w* K → EParts N w w* K
  src-parts N PS = (λ zs′ zs″ x un nl k → row₀ N PS x un nl k (ix 0 ∷ zs′) (ix 0 ∷ zs″)) , (λ zs′ zs″ _ ps k → put₀ N PS ps k (ix 0 ∷ zs′) (ix 0 ∷ zs″))

  BParts : ℕ → Pos → Pos → (Pos → Set) → Set₁
  BParts N w w* K = Parts (Ψ′ Rs) ρ′ Rb N w w* K

  o-part : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} {K K′ : Pos → Set} → (∀ {j} → K (j ⊕ [ ix 0 ]) → K′ j) → BParts N w w* K → EParts N w w* K′
         → ∀ {k l} → OwnC N k l → K k → ∀ zs′ zs″ → Fair₀ N w w* asRow (k ⊕ˡ zs′) (l ⊕ˡ zs″)
  o-part N _ PB _ (bodyC x un nl) k zs′ zs″ = fair-wk (proj₁ PB zs′ zs″ x un nl k)
  o-part N t _ G (echoC x un nl) k zs′ zs″  = proj₁ G zs′ zs″ x un nl (t k)

  p-part : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} {K K′ : Pos → Set} → (∀ {j} → K (j ⊕ [ ix 0 ]) → K′ j) → BParts N w w* K → EParts N w w* K′
         → ∀ {k l} → PutC N k l → K k → ∀ zs′ zs″ → Fair₀ N w w* asPut (k ⊕ˡ zs′) (l ⊕ˡ zs″)
  p-part N _ PB _ (bodyP x pl _) k zs′ zs″ = fair-wk (proj₂ PB zs′ zs″ x pl k)
  p-part N t _ G (echoP sx ps) k zs′ zs″   = proj₂ G zs′ zs″ sx ps (t k)

  ----------------------------------------------------------------------
  -- A body row and a source row's first child, each seen from the other

  -- A pair fair to the body: seen from any subscription under a body
  -- row.
  seen-under : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → βc N y e → Unpinned e → ¬ Rel.Late Rb N y → ∀ {c u u*} → Fair₁ N A0 A0* c u u*
             → ∀ l ls l* ls* → Fair₁ N (y ⊕ˡ (l ∷ ls)) (Rel.φ Rb N y ⊕ˡ (l* ∷ ls*)) c u u*
  seen-under N {y} x un nl {c} {u} {u*} F l ls l* ls* =
    fair-to (λ {m} {v} {v*} G → ord-down {m} {v} {v*} (l ∷ ls) (l* ∷ ls*) (RestAt.twin RB N G x un nl))
      (ord-down {c} {u} {u*} (l ∷ ls) (l* ∷ ls*) (RestAt.twin RB N F x un nl)) F

  body-echo : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → βc N y e → Unpinned e → ¬ Rel.Late Rb N y → ∀ l ls l* ls*
            → EParts N (y ⊕ˡ (l ∷ ls)) (Rel.φ Rb N y ⊕ˡ (l* ∷ ls*)) (λ _ → ⊤)
  body-echo N {y} bx un nl l ls l* ls* =
      (λ zs′ zs″ x u₀ nl₀ _ → fair-wk (seen-under N bx un nl (row₁ N (from-body N) x u₀ nl₀ tt zs′ zs″) l ls l* ls*))
    , (λ zs′ zs″ x ps _ → fair-wk (seen-under N bx un nl (put₁ N (from-body N) ps tt zs′ zs″) l ls l* ls*))

  -- And, the row live, is another part's from the body, and the body
  -- from it.
  echo-good : ∀ N ⦃ _ : OkAt Sp N ⦄ {j e} → σc N j e → Unpinned e → ¬ Rel.Late RS N j → ∀ ls ls*
            → Good (Ψ′ Rs) ρ′ N A0 A0* (j ⊕ˡ (ix 0 ∷ ls)) (φσ N j ⊕ˡ (ix 0 ∷ ls*))
  echo-good N {j} x un nl ls ls* = good (row₁ N (from-body N) x un nl tt ls ls*) (up N sib back) seen
    where
      Und : Pos → Set₁
      Und = Abroad (Ψ′ Rs) ρ′ N (j ⊕ˡ (ix 0 ∷ ls))

      seen : Und (φσ N j ⊕ˡ (ix 0 ∷ ls*))
      seen = subst Und (img-walk N j (ix 0 ∷ ls*))
        (abroad-at N (under-view N x un nl (ix 0) ls (sub (reader* p*)) (ez N j ++ ix 0 ∷ ls*))
          (λ H → SrcHang.below H (_ , x , un , nl) (ix 0) ls (sub (reader* p*)) (ez N j ++ ix 0 ∷ ls*))
          (abroad (RestAt.own-seat RR N x un nl (ix 0) ls (sub (reader* p*)) (ez N j ++ ix 0 ∷ ls*))))

      sib : Fair₀ N A1 A1* asRow A0 A0*
      sib = ct-sib-fair N {0} (λ ())

      dn : ∀ {m u u*} → Order m u u* j (Rel.φ RS N j) → Order m u u* (j ⊕ˡ (ix 0 ∷ ls)) (φσ N j ⊕ˡ (ix 0 ∷ ls*))
      dn {m} {u} {u*} = echo-dn N {m} {u} {u*} {j} (ix 0 ∷ ls) (ix 0 ∷ ls*)

      back : Fair₀ N (j ⊕ˡ (ix 0 ∷ ls)) (φσ N j ⊕ˡ (ix 0 ∷ ls*)) asRow A0 A0*
      back = fair-to (λ {m} {v} {v*} G → dn {m} {v} {v*} (RestAt.twin RR N G x un nl)) (dn {asRow} {A0} {A0*} (RestAt.twin RR N sib x un nl)) sib

  -- THE CONNECT'S ROWS SEEN FROM UNDER ONE OF THEM.
  below-body : ∀ N ⦃ _ : OkAt Sp N ⦄ {y m} → OwnC N y m → ∀ l ls l* ls* → BParts N (y ⊕ˡ (l ∷ ls)) (m ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
  below-body N (bodyC x un nl) l ls l* ls* = RestAt.fair-below RB N x un nl l ls l* ls*
  below-body N (echoC x un nl) l ls l* ls* =
    let PB = RestAt.fair-apart RB N (echo-good N x un nl (l ∷ ls) (l* ∷ ls*))
    in (λ zs′ zs″ x′ un′ nl′ _ → proj₁ PB zs′ zs″ x′ un′ nl′ tt) , (λ zs′ zs″ x′ pl _ → proj₂ PB zs′ zs″ x′ pl tt)

  below-echo : ∀ N ⦃ _ : OkAt Sp N ⦄ {y m} → OwnC N y m → ∀ l ls l* ls* → EParts N (y ⊕ˡ (l ∷ ls)) (m ⊕ˡ (l* ∷ ls*)) (λ j → ¬ j ⊕ [ ix 0 ] ≡ y)
  below-echo N (bodyC x un nl) l ls l* ls* =
    let G = body-echo N x un nl l ls l* ls*
    in (λ zs′ zs″ x′ un′ nl′ _ → proj₁ G zs′ zs″ x′ un′ nl′ tt) , (λ zs′ zs″ x′ ps _ → proj₂ G zs′ zs″ x′ ps tt)
  below-echo N (echoC {j} x un nl) l ls l* ls* =
    (λ zs′ zs″ x′ un′ nl′ ne → proj₁ G zs′ zs″ x′ un′ nl′ (λ e → ne (cong (_⊕ [ ix 0 ]) e)))
    , (λ zs′ zs″ x′ ps ne → proj₂ G zs′ zs″ x′ ps (λ e → ne (cong (_⊕ [ ix 0 ]) e)))
    where
      G : EParts N (j ⊕ˡ (ix 0 ∷ l ∷ ls)) (φσ N j ⊕ˡ (ix 0 ∷ l* ∷ ls*)) (λ k → ¬ k ≡ j)
      G = src-parts N (subst (λ w* → SParts N (j ⊕ˡ (ix 0 ∷ l ∷ ls)) w* (λ k → ¬ k ≡ j)) (img-walk N j (ix 0 ∷ l* ∷ ls*))
            (RestAt.fair-below RR N x un nl (ix 0) (l ∷ ls) (sub (reader* p*)) (ez N j ++ ix 0 ∷ l* ∷ ls*)))

  -- From a pair the connect is another part of.
  apart-body : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Good (maps env) ρ N p p* w w* → BParts N w w* (λ _ → ⊤)
  apart-body N G = RestAt.fair-apart RB N (body-good N G)

  apart-echo : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Good (maps env) ρ N p p* w w* → EParts N w w* (λ _ → ⊤)
  apart-echo N G = src-parts N (RestAt.fair-apart RR N (src-good N G))

  ----------------------------------------------------------------------
  -- Pinned rows

  -- The body's pin is the elaborated connect's.
  pin-is : ∀ {N l p′ e*} → TR (Q N) l (pin p′) → βc* N l e* → βc* N l (pin p′)
  pin-is {N} {l} y y₁ = subst (βc* N l) (sym (ct-func* y (ct-conn*← (Connecting.body y₁)))) y₁

  -- A row of the source's burst is put in the elaborated one, pinned
  -- there to the elaborated connect.
  burst-pin : ∀ N ⦃ _ : OkAt Sp N ⦄ {j e l₀ p′} → σc N j e → T (inside A1 j) → Pσ N j l₀ → TR (Q N) (l₀ ⊕ [ ix 0 ]) (pin p′) → p′ ≡ p*
  burst-pin N x ins ps y = pin-inj (ct-func* y (ct-conn*← (Connecting.burst (proj₂ (pσ-row x ps)) (burst→ x ps ins))))

  -- A source pin the connect keeps: put where the source puts it, at
  -- the source's elaborated pin.
  KeptPin : ℕ → Pos → Pos → Set
  KeptPin N j p′ = Σ Pos λ l → Rel.Put RS N j l × σe N l (pin p′)

  kept-pin : ∀ N ⦃ _ : OkAt Sp N ⦄ {j q l₀ p′} → σc N j (pin q) → CB.Al N q → T (not (inside A1 j)) → Pσ N j l₀ → TR (Q N) (l₀ ⊕ [ ix 0 ]) (pin p′)
           → KeptPin N j p′
  kept-pin N x al₀ nins (inj₁ (_ , (_ , x′ , un , _))) y = ⊥-elim (subst Unpinned (Rel.func RS x′ x) un)
  kept-pin N x al₀ nins (inj₂ (inj₁ (x′ , _))) y = ⊥-elim (subst Unpinned (Rel.func RS x′ x) tt)
  kept-pin N x al₀ nins (inj₂ (inj₂ (_ , x′ , l₁ , q* , pl , y₁ , refl))) y =
    l₁ , pl , subst (λ q₀ → σe N l₁ (pin q₀)) (pin-inj (sym (ct-func* y (kept-row x al₀ nins pl y₁)))) y₁

  c-pin-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair₀ N p p* asRow u u* → ∀ {k r l p′} → TR (P N) k (pin r) → Put′ N k l → TR (Q N) l (pin p′) → u* ≺ p′ → u ≺ r
  c-pin-fair N F x pu y lt with ct-conn→ x
  ... | Connecting.body bx =
    let (pl , _ , y₁) = if-t→ (body-true bx) pu in RestAt.pin-fair RB N (fair-up N F) bx pl (pin-is y y₁) lt
  c-pin-fair N {u* = u*} F x pu y lt | Connecting.burst sx ins with echo-un sx pu
  ... | _ , ps , refl = Equivalence.from (proj₁ (fair-ord F)) (subst (u* ≺_) (burst-pin N sx ins ps y) lt)
  c-pin-fair N F x pu y lt | Connecting.kept sx al₀ nins _ with echo-un sx pu
  ... | _ , ps , refl = let (_ , pl , y₁) = kept-pin N sx al₀ nins ps y in RestAt.pin-fair RR N (to-src F) sx pl y₁ lt

  -- A live row before the elaborated pin's connect lies before the pin's.
  body-pin-own : ∀ N ⦃ _ : OkAt Sp N ⦄ {y m} → OwnC N y m → ∀ {k r l p′} → βc N k (pin r) → Rel.Put Rb N k l → βc* N l (pin p′) → m ≺ p′ → y ≺ r
  body-pin-own N (bodyC x un nl) bx pl y lt = RestAt.pin-own RB N x un nl bx pl y lt
  body-pin-own N (echoC x un nl) bx pl y lt = RestAt.pin-fair RB N (row₁ N (from-body N) x un nl tt [] []) bx pl y lt

  kept-pin-own : ∀ N ⦃ _ : OkAt Sp N ⦄ {y m} → OwnC N y m → ∀ {j r l p′} → σc N j (pin r) → Rel.Put RS N j l → σe N l (pin p′) → m ≺ p′ → y ≺ r
  kept-pin-own N (bodyC x un nl) sx pl y lt = pin-past N x un nl sx pl y lt
  kept-pin-own N (echoC {j₁} x un nl) {j} {r} {p′ = p′} sx pl y lt = ix0-first {j₁} {r} below off
    where
      below : j₁ ≺ r
      below = RestAt.pin-own RR N x un nl sx pl y
        (≼-≺-≺ {Rel.φ RS N j₁} {φσ N j₁ ⊕ [ ix 0 ]} {p′} (⊑-≼ (⊑-trans (img-⊑ N j₁) (⊑-snoc⁺ (φσ N j₁)))) lt)

      off : ¬ (j₁ ⊕ [ ix 0 ]) ⊑ r
      off u = flat-under (tab-at n s uρ (lw env) (admits-step (lw env) a) N) x sx (⊑-trans u (inside-⊑ r j (Rel.pin-in RS sx)))

  c-pin-own : ∀ N ⦃ _ : OkAt Sp N ⦄ {y m} → OwnC N y m → ¬ m ≺ p* → ∀ {k r l p′} → TR (P N) k (pin r) → Put′ N k l → TR (Q N) l (pin p′) → m ≺ p′ → y ≺ r
  c-pin-own N o _ x pu y lt with ct-conn→ x
  ... | Connecting.body bx = let (pl , _ , y₁) = if-t→ (body-true bx) pu in body-pin-own N o bx pl (pin-is y y₁) lt
  c-pin-own N {m = m} o np x pu y lt | Connecting.burst sx ins with echo-un sx pu
  ... | _ , ps , refl = ⊥-elim (np (subst (m ≺_) (burst-pin N sx ins ps y) lt))
  c-pin-own N o _ x pu y lt | Connecting.kept sx al₀ nins _ with echo-un sx pu
  ... | _ , ps , refl = let (_ , pl , y₁) = kept-pin N sx al₀ nins ps y in kept-pin-own N o sx pl y₁ lt
