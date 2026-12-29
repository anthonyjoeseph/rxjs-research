{-# OPTIONS --safe --guardedness #-}

-- THE FLATMAP'S ORDER FACTS THROUGH ITS LAYERS (`flatmap-out`): the
-- lanes' flatMap's (`core-order`) carried out through the combined
-- scan (`CombRest`), the closer and the share, each layer's record anchored at the
-- flatMap's own subscription; and the flatMap's case (`flat-rel`),
-- assembled from them.
module simultaneous.LayerRest where

open import Data.Bool using (T)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Empty using (⊥-elim)
open import Data.Unit using (tt)
import Data.List as L
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Position using (cascade; Pos; ix; root; _⊕_; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import simultaneous.SObs using (lone; module Elaborate)
open import denotation.EmissionSet using (Ev; Unpinned; pin; out; end; _≺_)
open import denotation.Laws.Worlds using (_⊑_; ⊕-identityʳ)
import denotation.Laws.Worlds as Wd
open import denotation.Laws.Reads using (row-is; capprox-reads) renaming (module Reads to EvReads)
import denotation.EmissionSet as ES
open import denotation.Laws.Modulus using (≺-≼-≺; ≺-trans; ≺-irrefl; ≺-ext)
open import denotation.Laws.Count using (⊑?)
open import quickcheck.Tabled using (Table)
open import simultaneous.OwnRows using (Own)
open import simultaneous.TableCorr using (Rel)
open import simultaneous.TableKit using (TR; M) renaming (ends to end-m)
open import simultaneous.TablePos using (asRow; asPut; asRoot; Ren; alike; cut; cut-put; Lvl; shownᵇ; _⊕ˡ_; ⊕-ˡ; ord-ext; Ahead; Placed)
open import simultaneous.TableDen using (Admits; Aligned)
open import simultaneous.TableFair using (fair-ord; LinkedOn; Fair; Parts)
open import simultaneous.PosDown using (as-ext; Aside; before-lane; lvl-sub*; pl-sub*)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TableEnv using (rel-pre; RestAt; Out; out; Full; EnvR; maps; lw; lw*; ahead-back; PutPast)
open import simultaneous.TableFlat using (module Flat; ≼-ˡ; module TabRows)
open import simultaneous.CombEnd using (as-over; module CombEnd)
open import simultaneous.CombRest using (Layer)
open import simultaneous.TableLayers using (module FlatRel)
open import simultaneous.CloseRest using (module CloseRest)
open import simultaneous.TableShare using (module Sharer)
open import simultaneous.ShareRows using (module ShareRows)
open import simultaneous.SharePin using (module SharePin)
open TabRows using (endAt; endAt-E)
open import simultaneous.MergeCorr using (dec)
open import simultaneous.Budget using (Tab)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; closer; closing; laneˢ; laneSrc)

module LayerRest {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad* using (Pd; P; Src; Lanes; srcPins; pd-keep; src-show; sp*; ρ*s; shared; Ds; ad₄; shD; Dh; Dc; core; inner; body; ρ*c; ρ*h; c₁; c₂; c₃; sh-tab; cl-tab; pd-sub; ρι⁴; ad₁)
  open Sharer n f s ρ ρι ρ* env p p* ad ad* using (module ShareTab)
  open CombEnd n f s ρ ρι ρ* env p p* ad ad* using (srcZs; fair-src; good-src)

  ----------------------------------------------------------------------
  -- THE SHARE (`ShareRest`) shows the closer's rows where they are and
  -- returns the source's pins, put one label under the source's puts; a
  -- row's facts are the closer's, a source pin's the source's.
  module ShareRest (op : FlatOp) (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    module SH = ShareTab op Os Ls al lk
    R = SH.R
    Rs = Layer.rest (CloseRest.Of.layer n f s ρ ρι ρ* env p p* ad ad* op Os Ls al lk)
    R′ = SH.rel′
    SR = Out.rest Os
    RO = Out.rel Os

    open ShareRows n f s ρ ρι ρ* env p p* ad ad* op using (sr-row; src-pin)
    open SharePin.Of n f s ρ ρι ρ* env p p* ad ad* op Os Ls al lk using (src-below; src-past; src-apart)

    -- A row the elaborated flatMap shows at a put of the closer's is the
    -- closer's there, alike.
    sr-row← : ∀ {k l e′} → Rel.Put R k l → TR SH.Q′ l e′ → TR (Tab n (body op) ρ*h c₃) l e′
    sr-row← (_ , _ , refl , _ , y) z = sr-row y z

    sh-un : ∀ {X : Set} {e : Ev X} → T (shownᵇ e) → Unpinned e
    sh-un {e = out _} _ = tt
    sh-un {e = end}   _ = tt

    nl-pd : ∀ {k e} → TR (P op) k e → Unpinned e → ¬ SH.Late′ k → ¬ Rel.Late R k
    nl-pd = SH.nl-pd

    -- A source pin's put lies past every earlier shown row's image: the
    -- row one label down is seen from under the pin, and nothing of the
    -- row's lies over the pin.
    sr-pin-past : ∀ {k e k′ r l′ e′} → TR (P op) k e → T (shownᵇ e) → ¬ SH.Late′ k → TR (Tab n s ρ p) k′ (pin r)
                → Rel.Put RO k′ l′ → TR SH.Q′ (l′ ⊕ [ ix 0 ]) e′ → k ≺ k′ → Rel.φ R k ≺ (l′ ⊕ [ ix 0 ])
    sr-pin-past {k} {e} {k′} {r} {l′} x sh nl xs pu _ lt = dec (⊑? k k′) under apart
      where
        F : ∀ l ls → Ahead k′ (l′ ⊕ [ ix 0 ]) (k ⊕ˡ (l ∷ ls)) (Rel.φ R k ⊕ˡ (ix 0 ∷ []))
        F l ls = fair-ord (src-below (pd-keep {op} x (sh-un sh)) (sh-un sh) (nl-pd x (sh-un sh) nl) xs pu (λ eq → ≺-irrefl {k} (subst (k ≺_) eq lt)) l ls (ix 0) [] [] [])

        under : k ⊑ k′ → Rel.φ R k ≺ (l′ ⊕ [ ix 0 ])
        under ([] , eq)     = ⊥-elim (≺-irrefl {k} (subst (k ≺_) (trans eq (⊕-identityʳ k)) lt))
        under (l ∷ ls , eq) = ⊥-elim (proj₂ (proj₂ (proj₂ (F l ls))) ([] , trans eq (trans (⊕-ˡ k (l ∷ ls)) (sym (⊕-identityʳ (k ⊕ˡ (l ∷ ls)))))))

        apart : ¬ k ⊑ k′ → Rel.φ R k ≺ (l′ ⊕ [ ix 0 ])
        apart nk = ≺-trans {Rel.φ R k} {Rel.φ R k ⊕ [ ix 0 ]} {l′ ⊕ [ ix 0 ]} (≺-ext (Rel.φ R k) [])
          (proj₁ (ahead-back (F (ix 0) []) (ord-ext (ix 0 ∷ []) [] nk lt)))

    -- The closer's pairs are the share's, a source pin's put the source's.
    partsTo : ∀ {w w*} {K : Pos → Set}
            → (∀ {k r l′} zs zs* → TR (Tab n s ρ p) k (pin r) → Rel.Put RO k l′ → K k → Fair (maps env) ρ w w* asPut (k ⊕ˡ zs) ((l′ ⊕ [ ix 0 ]) ⊕ˡ zs*))
            → Parts (maps env) ρ R w w* K → Parts (maps env) ρ R′ w w* K
    partsTo {w} {w*} sc (f₁ , f₂) = f₁′ , f₂′
      where
        f₁′ : ∀ {k e} zs zs* → TR (P op) k e → Unpinned e → ¬ SH.Late′ k → _ → Fair (maps env) ρ w w* asRow (k ⊕ˡ zs) (Rel.φ R k ⊕ˡ zs*)
        f₁′ zs zs* x u nl kk = f₁ zs zs* (pd-keep {op} x u) u (nl-pd x u nl) kk

        f₂′ : ∀ {k e l} zs zs* → TR (P op) k e → SH.Put′ k l → _ → Fair (maps env) ρ w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*)
        f₂′ zs zs* x (inj₁ (pu , w)) kk = f₂ zs zs* (SH.row-pd x w) pu kk
        f₂′ zs zs* x (inj₂ ((r , xs) , l′ , pu , refl , _)) kk = sc zs zs* xs pu kk

    share-order : RestAt (maps env) ρ p p* R′
    share-order = record
      { linked = λ x u nl → RestAt.linked Rs (pd-keep {op} x u) u (nl-pd x u nl)
      ; cuts = λ x sh → RestAt.cuts Rs (pd-keep {op} x (sh-un sh)) sh
      ; seen = λ {q} {q*} al′ ct qp → let A = RestAt.seen Rs al′ ct qp in
          alike (λ x u nl → cut A (pd-keep {op} x u) u (nl-pd x u nl)) (λ x pp → seenPut al′ ct qp x pp)
                (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p} {k = k} {v = v} {ys = ys} qp (Rel.after R′ x) eq))
      ; apart = λ x x′ u u′ nl nl′ ne → RestAt.apart Rs (pd-keep {op} x u) (pd-keep {op} x′ u′) u u′ (nl-pd x u nl) (nl-pd x′ u′ nl′) ne
      ; put-apart = λ x pt x′ u′ nl′ lt → putApart x pt x′ u′ nl′ lt
      ; put-past = putPast
      ; twin = λ F x u nl → RestAt.twin Rs F (pd-keep {op} x u) u (nl-pd x u nl)
      ; put-ahead = λ F x pt → putAhead F x pt
      ; put-twin = λ x nw pt x′ un nl → putTwin x nw pt x′ un nl
      ; pin-fair = λ F x pt y lt → pinFair F x pt y lt
      ; pin-own = λ xy un nl x pt y lt → pinOwn xy un nl x pt y lt
      ; fair-below = λ x un nl l ls l* ls* →
          partsTo (λ zs zs* xs pu kk → src-below (pd-keep {op} x un) un (nl-pd x un nl) xs pu kk l ls l* ls* zs zs*)
            (RestAt.fair-below Rs (pd-keep {op} x un) un (nl-pd x un nl) l ls l* ls*)
      ; fair-apart = λ G → partsTo (λ zs zs* xs pu _ → proj₂ (RestAt.fair-apart SR (good-src G)) zs (ix 0 ∷ zs*) xs pu tt) (RestAt.fair-apart Rs G)
      ; own-seat = λ x un nl → RestAt.own-seat Rs (pd-keep {op} x un) un (nl-pd x un nl)
      ; put-roots = λ x un nl x′ pt → putRoots x un nl x′ pt }
      where
        -- a body's put as the closer places it, a source pin's as the
        -- source does
        putPast : PutPast R′
        putPast x sh nl x′ (inj₁ (pu , w) , e′ , y) lt =
          RestAt.put-past Rs (pd-keep {op} x (sh-un sh)) sh (nl-pd x (sh-un sh) nl) (SH.row-pd x′ w) (pu , e′ , sr-row← pu y) lt
        putPast x sh nl x′ (inj₂ ((r , xs) , l′ , pu , refl , w) , e′ , y) lt = sr-pin-past x sh nl xs pu y lt

        seenPut : ∀ {q q*} → Aligned (maps env) ρ q q* → Lvl q q* p p* → q ≺ p
                → ∀ {k e l} → TR (P op) k e → SH.Put′ k l × Σ _ (TR SH.Q′ l) → Placed q q* k l
        seenPut al′ ct qp x (inj₁ (pu , w) , e′ , y) = cut-put (RestAt.seen Rs al′ ct qp) (SH.row-pd x w) (pu , e′ , sr-row← pu y)
        seenPut {q} {q*} al′ ct qp x (inj₂ ((r , xs) , l′ , pu , refl , w) , e′ , y) =
          pl-sub* (cut-put (RestAt.seen SR al′ cs qp) xs (pu , w)) (≺-≼-≺ {q*} {sp*} {l′} qs* (Rel.after* RO (proj₂ w))) (ix 0 ∷ [])
          where
            qp* : q* ≺ p*
            qp* = proj₁ ct qp
            qs* : q* ≺ sp*
            qs* = ≺-≼-≺ {q*} {p*} {sp*} qp* (≼-ˡ p* srcZs)
            cs : Lvl q q* p sp*
            cs = lvl-sub* ct qp* srcZs

        putApart : ∀ {k e l k′ e′} → TR (P op) k e → SH.Put′ k l → TR (P op) k′ e′ → Unpinned e′
                 → ¬ SH.Late′ k′ → k ≺ k′ → ¬ l ⊑ Rel.φ R k′ ⊎ l ≡ Rel.φ R k′
        putApart x (inj₁ (pu , w)) x′ u′ nl′ lt = RestAt.put-apart Rs (SH.row-pd x w) pu (pd-keep {op} x′ u′) u′ (nl-pd x′ u′ nl′) lt
        putApart x (inj₂ ((r , xs) , l′ , pu , refl , _)) x′ u′ nl′ lt = inj₁ (src-apart (pd-keep {op} x′ u′) u′ (nl-pd x′ u′ nl′) xs pu lt)

        putAhead : ∀ {u u*} → Fair (maps env) ρ p p* asRow u u* → ∀ {k e l} → TR (P op) k e → SH.Put′ k l → Aside k l u u*
        putAhead F x (inj₁ (pu , w)) = RestAt.put-ahead Rs F (SH.row-pd x w) pu
        putAhead {u} {u*} F {k} x (inj₂ ((r , xs) , l′ , pu , refl , _)) = as-ext {k} {l′} {u} {u*} [] (ix 0 ∷ []) [] [] (RestAt.put-ahead SR (fair-src F) xs pu)

        -- a source pin's put is ahead of everything under any other row
        putTwin : ∀ {k e l k′ e′} → TR (P op) k e → ¬ Own (TR (P op)) SH.Late′ k → SH.Put′ k l → TR (P op) k′ e′ → Unpinned e′
                → ¬ SH.Late′ k′ → Aside k l k′ (Rel.φ R k′)
        putTwin x nw (inj₁ (pu , w)) x′ un nl =
          RestAt.put-twin Rs (SH.row-pd x w) (λ (e₁ , x₁ , un₁ , nl₁) → nw (e₁ , pd-sub {op} x₁ , un₁ , λ (_ , lt) → nl₁ lt)) pu
            (pd-keep {op} x′ un) un (nl-pd x′ un nl)
        putTwin {k} {k′ = k′} x nw (inj₂ ((r , xs) , l′ , pu , refl , _)) x′ un nl =
          as-over {k} {l′ ⊕ [ ix 0 ]} {k′} {Rel.φ R k′} (rel-pre R′ x x′ ne)
            (λ l ls l* ls* → fair-ord (src-below (pd-keep {op} x′ un) un (nl-pd x′ un nl) xs pu ne l ls l* ls* [] []))
          where
            ne : ¬ k ≡ k′
            ne refl = nw (_ , x′ , un , nl)

        pin-r : ∀ {X : Set} {a b : Pos} → _≡_ {A = Ev X} (pin a) (pin b) → a ≡ b
        pin-r refl = refl

        pinOwn : ∀ {y e} → TR (P op) y e → Unpinned e → ¬ SH.Late′ y → ∀ {k r l p′} → TR (P op) k (pin r) → SH.Put′ k l
               → TR SH.Q′ l (pin p′) → Rel.φ R y ≺ p′ → y ≺ r
        pinOwn xy un nl x (inj₁ (pu , w)) y lt = RestAt.pin-own Rs (pd-keep {op} xy un) un (nl-pd xy un nl) (SH.row-pd x w) pu (sr-row← pu y) lt
        pinOwn {y₀} xy un nl x (inj₂ ((r′ , xs) , l′ , pu , refl , w)) y lt =
          subst (y₀ ≺_) (sym (pin-r (Rel.func R′ x (src-show op xs)))) (src-past (pd-keep {op} xy un) un (nl-pd xy un nl) xs pu (src-pin (proj₂ w) y) lt)

        putRoots : ∀ {y e e′ m} → TR (P op) y e → Unpinned e → ¬ SH.Late′ y → TR (P op) y e′ → SH.Put′ y m
                 → ∀ l ls l* ls* → ∀ {t c r r*} → instantOf y ≡ cascade t r c → instantOf m ≡ cascade t r* c
                 → Fair (maps env) ρ (y ⊕ˡ (l ∷ ls)) (Rel.φ R y ⊕ˡ (l* ∷ ls*)) asRoot r r*
        putRoots x un nl x′ (inj₁ (pu , w)) = RestAt.put-roots Rs (pd-keep {op} x un) un (nl-pd x un nl) (SH.row-pd x′ w) pu
        putRoots x un nl x′ (inj₂ ((r , xs) , _)) = ⊥-elim (unshown (Rel.func R′ x (src-show op xs)) un)
          where
            unshown : ∀ {X : Set} {e : Ev X} → e ≡ pin r → ¬ Unpinned e
            unshown refl ()

        pinFair : ∀ {u u*} → Fair (maps env) ρ p p* asRow u u* → ∀ {k r l p′} → TR (P op) k (pin r) → SH.Put′ k l
                → TR SH.Q′ l (pin p′) → u* ≺ p′ → u ≺ r
        pinFair F x (inj₁ (pu , w)) y lt = RestAt.pin-fair Rs F (SH.row-pd x w) pu (sr-row← pu y) lt
        pinFair {u} F x (inj₂ ((r′ , xs) , l′ , pu , refl , w)) y lt =
          subst (u ≺_) (sym (pin-r (Rel.func R′ x (src-show op xs)))) (RestAt.pin-fair SR (fair-src F) xs pu (src-pin (proj₂ w) y) lt)

  ----------------------------------------------------------------------
  -- THE FLATMAP'S LAYER: the lanes' flatMap's order facts carried out
  -- through the combined scan, the closer and the share.
  flatmap-out : ∀ op (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
              → Out n (flatMap op f s) ρ ρι ρ* (maps env) (lw env) (lw* env) p p*
  flatmap-out op Os Ls al lk = out (ShareRest.R′ op Os Ls al lk) (ShareRest.share-order op Os Ls al lk) (λ h → h)

flat-rel : ∀ {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
         → Full n s → (∀ a → Full n (f a)) → Full n (flatMap op f s)
flat-rel n op f s Fs Ff ρ ρι ρ* env p p* ad ad* al lk =
  LayerRest.flatmap-out n f s ρ ρι ρ* env p p* ad ad* op Os Ls al lk
  where open FlatRel n op f s Fs Ff ρ ρι ρ* env p p* ad ad* al lk
