{-# OPTIONS --safe --guardedness #-}

-- THE CONNECT'S ROWS ORDERED, from its children's.  A live connect row
-- is a live body row at its image, or a live source row's first child at
-- the image's (`OwnC`); a put row likewise (`PutC`).  Each order fact is
-- the body's for the one and the source's, one label down, for the
-- other, and across the two is `ConnPast`'s: a source row's descendant
-- seen from the body.
module simultaneous.ConnRows where

open import Data.List using ([]; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Bool using (T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; subst; subst₂; sym)
open import Relation.Nullary using (¬_; yes; no)

open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; inside; cascade; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (pin; Unpinned; _≺_; module Connecting)
open import denotation.Laws.Modulus using (≼-≺-≺; ≺-absurd)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼; ⊑-trans; ⊑-snoc; ⊑-snoc⁺; ⊕-injˡ; inside-⊑; flat-under)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; module Rel)
open import simultaneous.OwnRows using (Own)
open import simultaneous.PosUnder using (ix0-first)
open import simultaneous.TableKit using (TR)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TablePos using (asRow; asPut; asRoot; Linked; linked-l; linked-r; linked-r*; Order; Ahead; _⊕ˡ_; ⊕ˡ-++; inst-ˡ; apart-ext; ord-down; other)
open import simultaneous.TableDen using (admits-step; tab-at)
open import simultaneous.TableFair using (abroad; Abroad; Good; good; Parts; Seated; roots; fair-ord; fair-to; fair-dn; fair-wk; seat-wk)
open import simultaneous.TableEnv using (rel-twin; RestAt; maps; lw; lw*)
open import simultaneous.TableHot using (reader*; module ConnEnv)
open import simultaneous.PosDown using (tw-as; as-sym; as-ext; Aside)
open import simultaneous.ConnPos using (if-t→)
open import simultaneous.ConnCx using (ConnCx; module ConnCx)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.ConnPast using (module ConnPas)
open import simultaneous.ConnEcho using (module ConnEch)
open import simultaneous.ConnCorr using (module ConnCor)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (elab; annotate)

module ConnRow {Γ A B} (cx : ConnCx Γ A B) where

  open ConnCx cx

  open ConnEnv n s ρ ρι ρ* env p p* a a*
  open Conn n s b ρ ρι ρ* env p p* a a* using (P; Q; module ConnTab)
  open ConnTab Rs Ob al lk
  open ConnFair n s ρ ρι ρ* env p p* a a* Rs lk using (A0; A0*; A1; A1*; zs; ez; up; to-src; fair-up; ct-sib-fair; src-good; body-good; under-view; abroad-at)
  open ConnPas cx
    using (RB; RR; zs*; Fair₀; Fair₁; live-row; SParts; row₀; row₁; put₀; put₁; from-body; ct-apart-bs*; pin-past; Alive)
  open ConnEch cx using (img-⊑; burst→; kept-row; echo-un; pσ-row; pin-inj)
  open ConnCor cx using (OwnC; bodyC; echoC; put-body)

  -- A PUT CONNECT ROW, by part.
  data PutC : Pos → Pos → Set where
    bodyP : ∀ {k e l e*} → βc k e → Rel.Put Rb k l → βc* l e* → PutC k l
    echoP : ∀ {j e l₀} → σc j e → Pσ j l₀ → PutC (j ⊕ [ ix 0 ]) (l₀ ⊕ [ ix 0 ])

  put-c : ∀ {k e l} → TR P k e → Put′ k l → PutC k l
  put-c {k} {l = l} x pu with ct-conn→ x
  ... | Connecting.body bx       = let (pl , _ , y) = if-t→ (body-true bx) pu in bodyP bx pl y
  ... | Connecting.burst sx _    = let (_ , ps , eq) = echo-un sx pu in subst (PutC k) (sym eq) (echoP sx ps)
  ... | Connecting.echo sx _ _ _ = let (_ , ps , eq) = echo-un sx pu in subst (PutC k) (sym eq) (echoP sx ps)
  ... | Connecting.kept sx _ _ _ = let (_ , ps , eq) = echo-un sx pu in subst (PutC k) (sym eq) (echoP sx ps)

  -- Two labels down a source row's image, whichever way it is written.
  img-walk : ∀ j us → Rel.φ RS j ⊕ˡ (sub (reader* p*) ∷ (ez j ++ us)) ≡ φσ j ⊕ˡ us
  img-walk j us = ⊕ˡ-++ (Rel.φ RS j) (zs j) us

  ----------------------------------------------------------------------
  -- Each live row linked, seated, and in its lanes

  o-linked : ∀ {k l} → OwnC k l → Linked k l
  o-linked (bodyC x un nl)     = RestAt.linked RB x un nl
  o-linked (echoC {j} x un nl) = linked-r (linked-l (linked-r* (RestAt.linked RR x un nl) (zs j)) (ix 0)) (ix 0)

  o-seat : ∀ {y m} → OwnC y m → ∀ l ls l* ls* → Seated (maps env) ρ (y ⊕ˡ (l ∷ ls)) (m ⊕ˡ (l* ∷ ls*))
  o-seat (bodyC x un nl) l ls l* ls* = seat-wk (RestAt.own-seat RB x un nl l ls l* ls*)
  o-seat (echoC {j} x un nl) l ls l* ls* =
    subst (Seated (maps env) ρ (j ⊕ˡ (ix 0 ∷ l ∷ ls))) (img-walk j (ix 0 ∷ l* ∷ ls*))
      (RestAt.own-seat RR x un nl (ix 0) (l ∷ ls) (sub (reader* p*)) (ez j ++ ix 0 ∷ l* ∷ ls*))

  -- What made a row's put is seen from what subscribes under the row: a
  -- put row that is no pin is late, and has no image.
  p-roots : ∀ {y y′ m m′} → OwnC y m → PutC y′ m′ → y ≡ y′ → ∀ l ls l* ls* → ∀ {t c r r*} → instantOf y′ ≡ cascade t r c → instantOf m′ ≡ cascade t r* c
          → Fair₀ (y ⊕ˡ (l ∷ ls)) (m ⊕ˡ (l* ∷ ls*)) asRoot r r*
  p-roots (bodyC x un nl) (bodyP x′ pl _) refl l ls l* ls* = λ e e* → fair-wk (RestAt.put-roots RB x un nl x′ pl l ls l* ls* e e*)
  p-roots (bodyC x _ _) (echoP {j} sx _) refl _ _ _ _ = ⊥-elim (proj₁ (ct-apart-bs x sx) (⊑-refl (j ⊕ [ ix 0 ])))
  p-roots (echoC {j} x _ _) (bodyP x′ _ _) refl _ _ _ _ = ⊥-elim (proj₁ (ct-apart-bs x′ x) (⊑-refl (j ⊕ [ ix 0 ])))
  p-roots (echoC {j} x un nl) (echoP {j′} sx ps) eq l ls l* ls* with ⊕-injˡ j j′ eq
  p-roots o@(echoC {j} _ _ _) (echoP _ (inj₁ (refl , _))) _ l ls l* ls* | refl = λ e e* →
    roots (o-seat o l ls l* ls*) (trans (inst-ˡ (j ⊕ [ ix 0 ]) (l ∷ ls)) e) (trans (inst-ˡ (φσ j ⊕ [ ix 0 ]) (l* ∷ ls*)) e*)
  p-roots (echoC _ _ nl) (echoP _ (inj₂ (inj₁ (_ , lt , _)))) _ _ _ _ _ | refl = ⊥-elim (nl lt)
  p-roots (echoC {j} x un nl) (echoP _ (inj₂ (inj₂ (_ , x′ , l₀ , _ , pl , _ , refl)))) _ l ls l* ls* | refl = λ e e* →
    subst (λ w* → Fair₀ (j ⊕ˡ (ix 0 ∷ l ∷ ls)) w* asRoot _ _) (img-walk j (ix 0 ∷ l* ∷ ls*))
      (RestAt.put-roots RR x un nl x′ pl (ix 0) (l ∷ ls) (sub (reader* p*)) (ez j ++ ix 0 ∷ l* ∷ ls*)
        (trans (sym (inst-⊕ j [ ix 0 ])) e) (trans (sym (trans (inst-⊕ (l₀ ⊕ [ ix 0 ]) [ ix 0 ]) (inst-⊕ l₀ [ ix 0 ]))) e*))

  ----------------------------------------------------------------------
  -- The rows apart

  -- Two source rows' first children, apart as the rows' images are.
  echo-apart : ∀ {j j′ e e′} → σc j e → σc j′ e′ → Unpinned e → Unpinned e′ → ¬ Rel.Late RS j → ¬ Rel.Late RS j′ → ¬ j ≡ j′
             → ¬ (φσ j ⊕ [ ix 0 ]) ⊑ (φσ j′ ⊕ [ ix 0 ])
  echo-apart {j} {j′} x x′ un un′ nl nl′ ne =
    subst₂ (λ u v → ¬ u ⊑ v) (⊕ˡ-++ (Rel.φ RS j) (zs j) (ix 0 ∷ [])) (⊕ˡ-++ (Rel.φ RS j′) (zs j′) (ix 0 ∷ []))
      (apart-ext (zs j ++ ix 0 ∷ []) (zs j′ ++ ix 0 ∷ [])
        (RestAt.apart RR x x′ un un′ nl nl′ ne) (RestAt.apart RR x′ x un′ un nl′ nl (λ e → ne (sym e))))

  -- An elaborated body row and an annotated source row's image apart.
  img-off : ∀ {l e* j e} → βc* l e* → σc j e → Unpinned e → ¬ Rel.Late RS j → ¬ l ⊑ (φσ j ⊕ [ ix 0 ])
  img-off y x un nl = proj₁ (ct-apart-bs* y (proj₁ (proj₂ (φσ-row x un nl))))

  o-apart : ∀ {k l k′ l′} → OwnC k l → OwnC k′ l′ → ¬ k ≡ k′ → ¬ l ⊑ l′
  o-apart (bodyC x un nl) (bodyC x′ un′ nl′) ne = RestAt.apart RB x x′ un un′ nl nl′ ne
  o-apart (bodyC x un nl) (echoC x′ un′ nl′) _ = proj₂ (off (put-body x′ (inj₁ (refl , (_ , x′ , un′ , nl′))) x un nl))
    where
      off : ∀ {u u* y y*} → Ahead u u* y y* → ¬ u* ⊑ y* × ¬ y* ⊑ u*
      off (_ , c , d , _) = c , d
  o-apart (echoC x un nl) (bodyC x′ un′ nl′) _ = proj₁ (proj₂ (put-body x (inj₁ (refl , (_ , x , un , nl))) x′ un′ nl′))
  o-apart (echoC x un nl) (echoC x′ un′ nl′) ne = echo-apart x x′ un un′ nl nl′ (λ e → ne (cong (_⊕ [ ix 0 ]) e))

  p-apart : ∀ {k l k′ l′} → PutC k l → OwnC k′ l′ → k ≺ k′ → ¬ l ⊑ l′ ⊎ l ≡ l′
  p-apart (bodyP x pl _) (bodyC x′ un nl) lt = RestAt.put-apart RB x pl x′ un nl lt
  p-apart (bodyP _ _ y) (echoC x un nl) _ = inj₁ (img-off y x un nl)
  p-apart (echoP sx ps) (bodyC x un nl) _ = inj₁ (proj₁ (proj₂ (put-body sx ps x un nl)))
  p-apart (echoP {l₀ = l₀} sx ps) (echoC {j′} x un nl) _ with l₀ ≟ᵖ φσ j′
  ... | yes refl = inj₂ refl
  ... | no ne    = inj₁ λ le → under (⊑-snoc (φσ j′) le)
    where
      under : (l₀ ⊕ [ ix 0 ]) ⊑ φσ j′ ⊎ l₀ ⊕ [ ix 0 ] ≡ φσ j′ ⊕ [ ix 0 ] → ⊥
      under (inj₁ u)  = flat-under (tab-at n (annotate (elab ρι s)) (lw* env) (admits-step (lw* env) a*)) (proj₂ (pσ-row sx ps)) (proj₁ (proj₂ (φσ-row x un nl))) u
      under (inj₂ eq) = ne (⊕-injˡ l₀ (φσ j′) eq)

  -- A body row lies before a source row's first child where its image
  -- lies before where the child is put.
  past-echo : ∀ {j e l₀ k e₀} → σc j e → Pσ j l₀ → βc k e₀ → Unpinned e₀ → ¬ Rel.Late Rb k
            → k ≺ (j ⊕ [ ix 0 ]) → Rel.φ Rb k ≺ (l₀ ⊕ [ ix 0 ])
  past-echo {j} {l₀ = l₀} {k} sx ps x un nl lt =
    let (o , off , _) = put-body sx ps x un nl
    in other {l₀ ⊕ [ ix 0 ]} {Rel.φ Rb k} off (λ h → ≺-absurd {k} {j ⊕ [ ix 0 ]} lt (Equivalence.from o h))

  ----------------------------------------------------------------------
  -- A pair fair to the connect, against its rows

  -- An order against a source row, down its descendants.
  echo-dn : ∀ {c u u* j} zs′ zs″ → Order c u u* j (Rel.φ RS j) → Order c u u* (j ⊕ˡ zs′) (φσ j ⊕ˡ zs″)
  echo-dn {c} {u} {u*} {j} zs′ zs″ o = ord-down {c} {u} {u*} zs′ zs″ (ord-down {c} {u} {u*} [] (zs j) o)

  o-twin : ∀ {c u u*} → Fair₀ A1 A1* c u u* → Fair₀ A0 A0* c u u* → ∀ {k l} → OwnC k l → Order c u u* k l
  o-twin G F (bodyC x un nl) = RestAt.twin RB (up G F) x un nl
  o-twin {c} {u} {u*} G _ (echoC {j} x un nl) = echo-dn {c} {u} {u*} {j} [ ix 0 ] [ ix 0 ] (RestAt.twin RR G x un nl)

  c-twin : ∀ {c u u*} → Fair₀ p p* c u u* → ∀ {k l} → OwnC k l → Order c u u* k l
  c-twin F = o-twin (to-src F) (fair-dn (ix 0 ∷ []) (ix 0 ∷ []) F)

  -- A source row's first child put, against what the source orders its
  -- put against.
  put-dn : ∀ {j l u u*} ws → Aside j l u u* → Aside (j ⊕ [ ix 0 ]) (l ⊕ˡ ws ⊕ [ ix 0 ]) u u*
  put-dn {j} {l} {u} {u*} ws A = as-ext {j ⊕ [ ix 0 ]} {l ⊕ˡ ws} {u} {u*} [] [ ix 0 ] [] [] (as-ext {j} {l} {u} {u*} [ ix 0 ] ws [] [] A)

  p-ahead : ∀ {u u*} → Fair₀ p p* asRow u u* → ∀ {k l} → PutC k l → Aside k l u u*
  p-ahead F (bodyP x pl _) = RestAt.put-ahead RB (fair-up F) x pl
  p-ahead {u} {u*} F (echoP {j} _ (inj₁ (refl , (_ , x , un , nl)))) =
    as-sym {u} {u*} {j ⊕ [ ix 0 ]} {φσ j ⊕ [ ix 0 ]} (tw-as {u} {u*} {j ⊕ [ ix 0 ]} {φσ j ⊕ [ ix 0 ]} (c-twin F (echoC x un nl)))
  p-ahead {u} {u*} F (echoP {j} _ (inj₂ (inj₁ (x , _ , l , (pl , _) , _ , refl)))) =
    put-dn {j} {l} {u} {u*} (zs* l) (RestAt.put-ahead RR (to-src F) x pl)
  p-ahead {u} {u*} F (echoP {j} _ (inj₂ (inj₂ (_ , x , l , _ , pl , _ , refl)))) =
    put-dn {j} {l} {u} {u*} [ ix 0 ] (RestAt.put-ahead RR (to-src F) x pl)

  ----------------------------------------------------------------------
  -- A put row carrying no image, against a live one's image

  echo-twin : ∀ {j l₀ j′ e′} → Pσ j l₀ → σc j′ e′ → Unpinned e′ → ¬ Rel.Late RS j′ → ¬ j ⊕ [ ix 0 ] ≡ j′ ⊕ [ ix 0 ]
            → Aside (j ⊕ [ ix 0 ]) (l₀ ⊕ [ ix 0 ]) (j′ ⊕ [ ix 0 ]) (φσ j′ ⊕ [ ix 0 ])
  echo-twin {j} {l₀} {j′} ps x′ un′ nl′ ne = up-img (go ps)
    where
      Im : Pos → Set
      Im l = Aside (j ⊕ [ ix 0 ]) (l ⊕ [ ix 0 ]) j′ (Rel.φ RS j′)

      up-img : Im l₀ → Aside (j ⊕ [ ix 0 ]) (l₀ ⊕ [ ix 0 ]) (j′ ⊕ [ ix 0 ]) (φσ j′ ⊕ [ ix 0 ])
      up-img A = as-ext {j ⊕ [ ix 0 ]} {l₀ ⊕ [ ix 0 ]} {j′ ⊕ [ ix 0 ]} {φσ j′} [] [] [] [ ix 0 ]
        (as-ext {j ⊕ [ ix 0 ]} {l₀ ⊕ [ ix 0 ]} {j′} {Rel.φ RS j′} [] [] [ ix 0 ] (zs j′) A)

      put : ∀ {l e} ws → σc j e → ¬ Own σc (Rel.Late RS) j → Rel.Put RS j l → Im (l ⊕ˡ ws)
      put {l} ws x nw pl = put-dn {j} {l} {j′} {Rel.φ RS j′} ws (RestAt.put-twin RR x nw pl x′ un′ nl′)

      go : ∀ {l} → Pσ j l → Im l
      go (inj₁ (refl , (_ , x , un , nl))) = put-dn {j} {Rel.φ RS j} {j′} {Rel.φ RS j′} (zs j)
        (tw-as {j} {Rel.φ RS j} {j′} {Rel.φ RS j′} (rel-twin RR x x′ un un′ nl nl′ (λ e → ne (cong (_⊕ [ ix 0 ]) e))))
      go (inj₂ (inj₁ (x , lt , l , (pl , _) , _ , refl))) = put {l} (zs* l) x (λ (_ , _ , _ , nl) → nl lt) pl
      go (inj₂ (inj₂ (_ , x , l , _ , pl , _ , refl)))    = put {l} [ ix 0 ] x (λ (_ , y , un , _) → subst Unpinned (Rel.func RS y x) un) pl

  p-twin : ∀ {k l k′ l′} → PutC k l → ¬ Own βc (Rel.Late Rb) k → ¬ k ≡ k′ → OwnC k′ l′ → Aside k l k′ l′
  p-twin (bodyP x pl _) nw _ (bodyC x′ un nl)            = RestAt.put-twin RB x nw pl x′ un nl
  p-twin (bodyP x pl _) _ _ (echoC x′ un nl)             = RestAt.put-ahead RB (row₁ from-body x′ un nl tt [] []) x pl
  p-twin (echoP {j} {l₀ = l₀} sx ps) _ _ (bodyC {k} x un nl) =
    let (o , a , c , d) = put-body sx ps x un nl
    in o , (λ h → proj₂ (ct-apart-bs x sx) h) , d , a , c
  p-twin (echoP _ ps) _ ne (echoC x un nl)               = echo-twin ps x un nl ne

  ----------------------------------------------------------------------
  -- The connect's rows seen as another part's

  -- The source's rows' first children and their puts', with their
  -- descendants, seen from a pair.
  EParts : Pos → Pos → (Pos → Set) → Set₁
  EParts w w* K =
      (∀ {j e} zs′ zs″ → σc j e → Unpinned e → ¬ Rel.Late RS j → K j → Fair₀ w w* asRow (j ⊕ˡ (ix 0 ∷ zs′)) (φσ j ⊕ˡ (ix 0 ∷ zs″)))
    × (∀ {j e l₀} zs′ zs″ → σc j e → Pσ j l₀ → K j → Fair₀ w w* asPut (j ⊕ˡ (ix 0 ∷ zs′)) (l₀ ⊕ˡ (ix 0 ∷ zs″)))

  -- As the source sees them.
  src-parts : ∀ {w w* K} → SParts w w* K → EParts w w* K
  src-parts PS = (λ zs′ zs″ x un nl k → row₀ PS x un nl k (ix 0 ∷ zs′) (ix 0 ∷ zs″)) , (λ zs′ zs″ _ ps k → put₀ PS ps k (ix 0 ∷ zs′) (ix 0 ∷ zs″))

  BParts : Pos → Pos → (Pos → Set) → Set₁
  BParts w w* K = Parts (Ψ′ Rs) ρ′ Rb w w* K

  o-part : ∀ {w w*} {K K′ : Pos → Set} → (∀ {j} → K (j ⊕ [ ix 0 ]) → K′ j) → BParts w w* K → EParts w w* K′
         → ∀ {k l} → OwnC k l → K k → ∀ zs′ zs″ → Fair₀ w w* asRow (k ⊕ˡ zs′) (l ⊕ˡ zs″)
  o-part _ PB _ (bodyC x un nl) k zs′ zs″ = fair-wk (proj₁ PB zs′ zs″ x un nl k)
  o-part t _ G (echoC x un nl) k zs′ zs″  = proj₁ G zs′ zs″ x un nl (t k)

  p-part : ∀ {w w*} {K K′ : Pos → Set} → (∀ {j} → K (j ⊕ [ ix 0 ]) → K′ j) → BParts w w* K → EParts w w* K′
         → ∀ {k l} → PutC k l → K k → ∀ zs′ zs″ → Fair₀ w w* asPut (k ⊕ˡ zs′) (l ⊕ˡ zs″)
  p-part _ PB _ (bodyP x pl _) k zs′ zs″ = fair-wk (proj₂ PB zs′ zs″ x pl k)
  p-part t _ G (echoP sx ps) k zs′ zs″   = proj₂ G zs′ zs″ sx ps (t k)

  ----------------------------------------------------------------------
  -- A body row and a source row's first child, each seen from the other

  -- A pair fair to the body: seen from any subscription under a body
  -- row.
  seen-under : ∀ {y e} → βc y e → Unpinned e → ¬ Rel.Late Rb y → ∀ {c u u*} → Fair₁ A0 A0* c u u*
             → ∀ l ls l* ls* → Fair₁ (y ⊕ˡ (l ∷ ls)) (Rel.φ Rb y ⊕ˡ (l* ∷ ls*)) c u u*
  seen-under {y} x un nl {c} {u} {u*} F l ls l* ls* =
    fair-to (λ {m} {v} {v*} G → ord-down {m} {v} {v*} (l ∷ ls) (l* ∷ ls*) (RestAt.twin RB G x un nl))
      (ord-down {c} {u} {u*} (l ∷ ls) (l* ∷ ls*) (RestAt.twin RB F x un nl)) F

  body-echo : ∀ {y e} → βc y e → Unpinned e → ¬ Rel.Late Rb y → ∀ l ls l* ls*
            → EParts (y ⊕ˡ (l ∷ ls)) (Rel.φ Rb y ⊕ˡ (l* ∷ ls*)) (λ _ → ⊤)
  body-echo {y} bx un nl l ls l* ls* =
      (λ zs′ zs″ x u₀ nl₀ _ → fair-wk (seen-under bx un nl (row₁ from-body x u₀ nl₀ tt zs′ zs″) l ls l* ls*))
    , (λ zs′ zs″ x ps _ → fair-wk (seen-under bx un nl (put₁ from-body ps tt zs′ zs″) l ls l* ls*))

  -- And, the row live, is another part's from the body, and the body
  -- from it.
  echo-good : ∀ {j e} → σc j e → Unpinned e → ¬ Rel.Late RS j → ∀ ls ls*
            → Good (Ψ′ Rs) ρ′ A0 A0* (j ⊕ˡ (ix 0 ∷ ls)) (φσ j ⊕ˡ (ix 0 ∷ ls*))
  echo-good {j} x un nl ls ls* = good (row₁ from-body x un nl tt ls ls*) (up sib back) seen
    where
      Und : Pos → Set₁
      Und = Abroad (Ψ′ Rs) ρ′ (j ⊕ˡ (ix 0 ∷ ls))

      seen : Und (φσ j ⊕ˡ (ix 0 ∷ ls*))
      seen = subst Und (img-walk j (ix 0 ∷ ls*))
        (abroad-at (under-view x un nl (ix 0) ls (sub (reader* p*)) (ez j ++ ix 0 ∷ ls*))
          (abroad (RestAt.own-seat RR x un nl (ix 0) ls (sub (reader* p*)) (ez j ++ ix 0 ∷ ls*))))

      sib : Fair₀ A1 A1* asRow A0 A0*
      sib = ct-sib-fair {0} (λ ())

      dn : ∀ {m u u*} → Order m u u* j (Rel.φ RS j) → Order m u u* (j ⊕ˡ (ix 0 ∷ ls)) (φσ j ⊕ˡ (ix 0 ∷ ls*))
      dn {m} {u} {u*} = echo-dn {m} {u} {u*} {j} (ix 0 ∷ ls) (ix 0 ∷ ls*)

      back : Fair₀ (j ⊕ˡ (ix 0 ∷ ls)) (φσ j ⊕ˡ (ix 0 ∷ ls*)) asRow A0 A0*
      back = fair-to (λ {m} {v} {v*} G → dn {m} {v} {v*} (RestAt.twin RR G x un nl)) (dn {asRow} {A0} {A0*} (RestAt.twin RR sib x un nl)) sib

  -- THE CONNECT'S ROWS SEEN FROM UNDER ONE OF THEM.
  below-body : ∀ {y m} → OwnC y m → ∀ l ls l* ls* → BParts (y ⊕ˡ (l ∷ ls)) (m ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
  below-body (bodyC x un nl) l ls l* ls* = RestAt.fair-below RB x un nl l ls l* ls*
  below-body (echoC x un nl) l ls l* ls* =
    let PB = RestAt.fair-apart RB (echo-good x un nl (l ∷ ls) (l* ∷ ls*))
    in (λ zs′ zs″ x′ un′ nl′ _ → proj₁ PB zs′ zs″ x′ un′ nl′ tt) , (λ zs′ zs″ x′ pl _ → proj₂ PB zs′ zs″ x′ pl tt)

  below-echo : ∀ {y m} → OwnC y m → ∀ l ls l* ls* → EParts (y ⊕ˡ (l ∷ ls)) (m ⊕ˡ (l* ∷ ls*)) (λ j → ¬ j ⊕ [ ix 0 ] ≡ y)
  below-echo (bodyC x un nl) l ls l* ls* =
    let G = body-echo x un nl l ls l* ls*
    in (λ zs′ zs″ x′ un′ nl′ _ → proj₁ G zs′ zs″ x′ un′ nl′ tt) , (λ zs′ zs″ x′ ps _ → proj₂ G zs′ zs″ x′ ps tt)
  below-echo (echoC {j} x un nl) l ls l* ls* =
    (λ zs′ zs″ x′ un′ nl′ ne → proj₁ G zs′ zs″ x′ un′ nl′ (λ e → ne (cong (_⊕ [ ix 0 ]) e)))
    , (λ zs′ zs″ x′ ps ne → proj₂ G zs′ zs″ x′ ps (λ e → ne (cong (_⊕ [ ix 0 ]) e)))
    where
      G : EParts (j ⊕ˡ (ix 0 ∷ l ∷ ls)) (φσ j ⊕ˡ (ix 0 ∷ l* ∷ ls*)) (λ k → ¬ k ≡ j)
      G = src-parts (subst (λ w* → SParts (j ⊕ˡ (ix 0 ∷ l ∷ ls)) w* (λ k → ¬ k ≡ j)) (img-walk j (ix 0 ∷ l* ∷ ls*))
            (RestAt.fair-below RR x un nl (ix 0) (l ∷ ls) (sub (reader* p*)) (ez j ++ ix 0 ∷ l* ∷ ls*)))

  -- From a pair the connect is another part of.
  apart-body : ∀ {w w*} → Good (maps env) ρ p p* w w* → BParts w w* (λ _ → ⊤)
  apart-body G = RestAt.fair-apart RB (body-good G)

  apart-echo : ∀ {w w*} → Good (maps env) ρ p p* w w* → EParts w w* (λ _ → ⊤)
  apart-echo G = src-parts (RestAt.fair-apart RR (src-good G))

  ----------------------------------------------------------------------
  -- Pinned rows

  -- The body's pin is the elaborated connect's.
  pin-is : ∀ {l p′ e*} → TR Q l (pin p′) → βc* l e* → βc* l (pin p′)
  pin-is {l} y y₁ = subst (βc* l) (sym (ct-func* y (ct-conn*← (Connecting.body y₁)))) y₁

  -- A row of the source's burst is put in the elaborated one, pinned
  -- there to the elaborated connect.
  burst-pin : ∀ {j e l₀ p′} → σc j e → T (inside A1 j) → Pσ j l₀ → TR Q (l₀ ⊕ [ ix 0 ]) (pin p′) → p′ ≡ p*
  burst-pin x ins ps y = pin-inj (ct-func* y (ct-conn*← (Connecting.burst (proj₂ (pσ-row x ps)) (burst→ x ps ins))))

  -- A source pin the connect keeps: put where the source puts it, at
  -- the source's elaborated pin.
  KeptPin : Pos → Pos → Set
  KeptPin j p′ = Σ Pos λ l → Rel.Put RS j l × σe l (pin p′)

  kept-pin : ∀ {j q l₀ p′} → σc j (pin q) → Alive q → T (not (inside A1 j)) → Pσ j l₀ → TR Q (l₀ ⊕ [ ix 0 ]) (pin p′)
           → KeptPin j p′
  kept-pin x al₀ nins (inj₁ (_ , (_ , x′ , un , _))) y = ⊥-elim (subst Unpinned (Rel.func RS x′ x) un)
  kept-pin x al₀ nins (inj₂ (inj₁ (x′ , _))) y = ⊥-elim (subst Unpinned (Rel.func RS x′ x) tt)
  kept-pin x al₀ nins (inj₂ (inj₂ (_ , x′ , l₁ , q* , pl , y₁ , refl))) y =
    l₁ , pl , subst (λ q₀ → σe l₁ (pin q₀)) (pin-inj (sym (ct-func* y (kept-row x al₀ nins pl y₁)))) y₁

  c-pin-fair : ∀ {u u*} → Fair₀ p p* asRow u u* → ∀ {k r l p′} → TR P k (pin r) → Put′ k l → TR Q l (pin p′) → u* ≺ p′ → u ≺ r
  c-pin-fair F x pu y lt with ct-conn→ x
  ... | Connecting.body bx =
    let (pl , _ , y₁) = if-t→ (body-true bx) pu in RestAt.pin-fair RB (fair-up F) bx pl (pin-is y y₁) lt
  c-pin-fair {u* = u*} F x pu y lt | Connecting.burst sx ins with echo-un sx pu
  ... | _ , ps , refl = Equivalence.from (proj₁ (fair-ord F)) (subst (u* ≺_) (burst-pin sx ins ps y) lt)
  c-pin-fair F x pu y lt | Connecting.kept sx al₀ nins _ with echo-un sx pu
  ... | _ , ps , refl = let (_ , pl , y₁) = kept-pin sx al₀ nins ps y in RestAt.pin-fair RR (to-src F) sx pl y₁ lt

  -- A live row before the elaborated pin's connect lies before the pin's.
  body-pin-own : ∀ {y m} → OwnC y m → ∀ {k r l p′} → βc k (pin r) → Rel.Put Rb k l → βc* l (pin p′) → m ≺ p′ → y ≺ r
  body-pin-own (bodyC x un nl) bx pl y lt = RestAt.pin-own RB x un nl bx pl y lt
  body-pin-own (echoC x un nl) bx pl y lt = RestAt.pin-fair RB (row₁ from-body x un nl tt [] []) bx pl y lt

  kept-pin-own : ∀ {y m} → OwnC y m → ∀ {j r l p′} → σc j (pin r) → Rel.Put RS j l → σe l (pin p′) → m ≺ p′ → y ≺ r
  kept-pin-own (bodyC x un nl) sx pl y lt = pin-past x un nl sx pl y lt
  kept-pin-own (echoC {j₁} x un nl) {j} {r} {p′ = p′} sx pl y lt = ix0-first {j₁} {r} below off
    where
      below : j₁ ≺ r
      below = RestAt.pin-own RR x un nl sx pl y
        (≼-≺-≺ {Rel.φ RS j₁} {φσ j₁ ⊕ [ ix 0 ]} {p′} (⊑-≼ (⊑-trans (img-⊑ j₁) (⊑-snoc⁺ (φσ j₁)))) lt)

      off : ¬ (j₁ ⊕ [ ix 0 ]) ⊑ r
      off u = flat-under (tab-at n s (lw env) (admits-step (lw env) a)) x sx (⊑-trans u (inside-⊑ r j (Rel.pin-in RS sx)))

  c-pin-own : ∀ {y m} → OwnC y m → ¬ m ≺ p* → ∀ {k r l p′} → TR P k (pin r) → Put′ k l → TR Q l (pin p′) → m ≺ p′ → y ≺ r
  c-pin-own o _ x pu y lt with ct-conn→ x
  ... | Connecting.body bx = let (pl , _ , y₁) = if-t→ (body-true bx) pu in body-pin-own o bx pl (pin-is y y₁) lt
  c-pin-own {m = m} o np x pu y lt | Connecting.burst sx ins with echo-un sx pu
  ... | _ , ps , refl = ⊥-elim (np (subst (m ≺_) (burst-pin sx ins ps y) lt))
  c-pin-own o _ x pu y lt | Connecting.kept sx al₀ nins _ with echo-un sx pu
  ... | _ , ps , refl = let (_ , pl , y₁) = kept-pin sx al₀ nins ps y in kept-pin-own o sx pl y₁ lt
