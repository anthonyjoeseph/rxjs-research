{-# OPTIONS --safe --guardedness #-}

-- THE FLATMAP'S ORDER FACTS THROUGH ITS LAYERS (`flatmap-out`): the
-- lanes' flatMap's (`core-order`) carried out through the body
-- (`BodyTab`) and the share, each layer's record anchored at the flatMap's
-- own subscription; and the flatMap's case (`flat-rel`), assembled from
-- them.
module simultaneous.LayerRest where

open import Data.Bool using (T)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Empty using (⊥-elim)
open import Data.Unit using (tt)
open import Function using (Equivalence; mk⇔)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Position using (cascade; Pos; Label; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Ev; Unpinned; pin; out; end; _≺_)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-snoc; ⊕-identityʳ)
open import denotation.Laws.Modulus using (≺-≼-≺; ≺-trans; ≺-irrefl; ≺-ext)
open import denotation.Laws.Count using (⊑?)
import quickcheck.Tabled as Tb
open import library.HorizonCorr using (Own)
open import library.Listing using (listC; UncutEnv)
open import library.OkAt using (OkAt)
open import simultaneous.RelRecord using (Rel)
open import library.TableKit using (TR)
open import library.TablePos using (asRow; asPut; asRoot; Tab; alike; cut; cut-put; Lvl; shownᵇ; _⊕ˡ_; ⊕-ˡ; ord-ext; ord-back; Ahead; Placed)
open import simultaneous.ElabTab using (Ren)
open import library.TableDen using (Admits; Aligned; AlignedAt)
open import library.TableFair using (Prior; fair-ord; LinkedOn; Fair; Good; good; there′; back; beyond; fair-dn; fair-ext)
open import simultaneous.RelParts using (Parts)
open import library.PosDown using (as-ext; Aside; before-lane; lvl-sub*; pl-sub*; past-dn)
open import library.Readings using (instantOf)
open import simultaneous.TableEnv using (rel-pre; RestAt; World; EnvTo; EnvFrom; Out; out; Full; Coh; EnvR; maps; lw; lw*; ahead-back;
  PutPast)
open import simultaneous.TableFlat using (module Flat; ≼-ˡ)
open import simultaneous.BodyRows using (module BodyRows)
open import simultaneous.TableLayers using (module FlatRel)
open import simultaneous.TableShare using (module Sharer)
open import simultaneous.ShareRows using (module ShareRows)
open import simultaneous.SharePin using (module SharePin)
open import simultaneous.MergeCorr using (dec)
open import simultaneous.SObs using (module Elaborate)

open Elaborate {C = Timeline} ending using (elab)

-- Two pairs aside down a walk are aside, neither over the other above it.
as-back : ∀ {k m y y*} ys ys* → ¬ k ⊑ y → ¬ y ⊑ k → ¬ m ⊑ y* → ¬ y* ⊑ m → Aside k m (y ⊕ˡ ys) (y* ⊕ˡ ys*) → Aside k m y y*
as-back {k} {m} {y} {y*} ys ys* a b c d (o , _) =
  mk⇔ (λ h → ord-back [] ys* c d (Equivalence.to o (ord-ext [] ys a h))) (λ h → ord-back [] ys a b (Equivalence.from o (ord-ext [] ys* c h)))
  , a , b , c , d

-- A pair ahead of everything under a row is aside from the row.
as-over : ∀ {k m y y*} → ¬ k ⊑ y → (∀ l ls l* ls* → Ahead k m (y ⊕ˡ (l ∷ ls)) (y* ⊕ˡ (l* ∷ ls*))) → Aside k m y y*
as-over {k} {m} {y} {y*} na F = as-back (ix 0 ∷ []) (ix 0 ∷ []) na nb c d (o , a′ , b′ , c′ , d′)
  where
    under : ∀ {z x} zs → z ≡ x ⊕ zs → z ≡ x ⊕ˡ zs
    under {x = x} zs e = trans e (⊕-ˡ x zs)

    F₀ = F (ix 0) [] (ix 0) []
    o  = proj₁ F₀
    c′ = proj₁ (proj₂ F₀)
    d′ = proj₁ (proj₂ (proj₂ F₀))
    b′ = proj₂ (proj₂ (proj₂ F₀))

    nb : ¬ y ⊑ k
    nb ([] , e)     = na ([] , sym (trans (⊕-identityʳ k) (trans e (⊕-identityʳ y))))
    nb (l ∷ ls , e) = proj₂ (proj₂ (proj₂ (F l ls (ix 0) []))) (subst ((y ⊕ˡ (l ∷ ls)) ⊑_) (sym (under (l ∷ ls) e)) (⊑-refl (y ⊕ˡ (l ∷ ls))))

    c : ¬ m ⊑ y*
    c h = c′ (⊑-trans h ([ ix 0 ] , refl))

    d : ¬ y* ⊑ m
    d ([] , e)     = c ([] , sym (trans (⊕-identityʳ m) (trans e (⊕-identityʳ y*))))
    d (l ∷ ls , e) = proj₁ (proj₂ (proj₂ (F (ix 0) [] l ls))) (subst ((y* ⊕ˡ (l ∷ ls)) ⊑_) (sym (under (l ∷ ls) e)) (⊑-refl (y* ⊕ˡ (l ∷ ls))))

    a′ : ¬ k ⊑ (y ⊕ [ ix 0 ])
    a′ h = [ na , (λ e → b′ (subst ((y ⊕ [ ix 0 ]) ⊑_) (sym e) (⊑-refl (y ⊕ [ ix 0 ])))) ]′ (⊑-snoc y {ix 0} h)

module LayerRest {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (Pd; P; Src; Lanes; LanesCoh; pd-keep; src-show; sp*; body; ρ*h; c₃; pd-sub)
  open Sharer n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (module ShareTab)

  ----------------------------------------------------------------------
  -- The source's subscription, down the share's connect.
  srcZs : List Label
  srcZs = ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []

  fair-src : ∀ N {b u u*} → Fair (maps env) ρ N p p* b u u* → Fair (maps env) ρ N p sp* b u u*
  fair-src N = fair-dn {Ψ = maps env} {ρ = ρ} {N = N} {p = p} {p* = p*} [] srcZs

  good-src : ∀ N {w w*} → Good (maps env) ρ N p p* w w* → Good (maps env) ρ N p sp* w w*
  good-src N G = good (fair-src N (there′ G)) (fair-ext [] srcZs (back G)) (beyond G)

  ----------------------------------------------------------------------
  -- THE SHARE (`ShareRest`) shows the body's rows where they are and
  -- returns the source's pins, put one label under the source's puts; a
  -- row's facts are the body's, a source pin's the source's.
  module ShareRest {Sp} (op : FlatOp) (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    module SH = ShareTab op Os Ls Lc al lk
    R = SH.R
    Rs = SH.BO.order
    R′ = SH.rel′
    SR = Out.rest Os
    RO = Out.rel Os

    open ShareRows n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op using (sr-row; src-pin)
    open BodyRows n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op using (core-body)
    open SharePin.Of n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op Os Ls Lc al lk using (src-below; src-past; src-apart)

    -- A row the elaborated flatMap shows at a put of the body's is the
    -- body's there, alike.
    sr-row← : ∀ N {k l e′} → Rel.Put R N k l → TR (SH.Q′ N) l e′ → TR (listC (3 + N) n (body op) (ρ*h N) c₃) l e′
    sr-row← N (_ , _ , y) z = sr-row (core-body y) z

    sh-un : ∀ {X : Set} {e : Ev X} → T (shownᵇ e) → Unpinned e
    sh-un {e = out _} _ = tt
    sh-un {e = end}   _ = tt

    nl-pd : ∀ {N k e} → TR (P op N) k e → Unpinned e → ¬ SH.Late′ N k → ¬ Rel.Late R N k
    nl-pd = SH.nl-pd

    -- A source pin's put lies past every earlier shown row's image: the
    -- row one label down is seen from under the pin, and nothing of the
    -- row's lies over the pin.
    sr-pin-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ r l′ e′} → TR (P op N) k e → T (shownᵇ e) → ¬ SH.Late′ N k → TR (Tab n s ρ p N) k′ (pin r)
                → Rel.Put RO N k′ l′ → TR (SH.Q′ N) (l′ ⊕ [ ix 0 ]) e′ → k ≺ k′ → Rel.φ R N k ≺ (l′ ⊕ [ ix 0 ])
    sr-pin-past N {k} {e} {k′} {r} {l′} x sh nl xs pu _ lt = dec (⊑? k k′) under apart
      where
        F : ∀ l ls → Ahead k′ (l′ ⊕ [ ix 0 ]) (k ⊕ˡ (l ∷ ls)) (Rel.φ R N k ⊕ˡ (ix 0 ∷ []))
        F l ls = fair-ord (src-below N (pd-keep {op} {N} x (sh-un sh)) (sh-un sh) (nl-pd {N} x (sh-un sh) nl) xs pu (λ eq → ≺-irrefl {k} (subst (k ≺_) eq lt)) l ls (ix 0) [] [] [])

        under : k ⊑ k′ → Rel.φ R N k ≺ (l′ ⊕ [ ix 0 ])
        under ([] , eq)     = ⊥-elim (≺-irrefl {k} (subst (k ≺_) (trans eq (⊕-identityʳ k)) lt))
        under (l ∷ ls , eq) = ⊥-elim (proj₂ (proj₂ (proj₂ (F l ls))) ([] , trans eq (trans (⊕-ˡ k (l ∷ ls)) (sym (⊕-identityʳ (k ⊕ˡ (l ∷ ls)))))))

        apart : ¬ k ⊑ k′ → Rel.φ R N k ≺ (l′ ⊕ [ ix 0 ])
        apart nk = ≺-trans {Rel.φ R N k} {Rel.φ R N k ⊕ [ ix 0 ]} {l′ ⊕ [ ix 0 ]} (≺-ext (Rel.φ R N k) [])
          (proj₁ (ahead-back (F (ix 0) []) (ord-ext (ix 0 ∷ []) [] nk lt)))

    -- The body's pairs are the share's, a source pin's put the source's.
    partsTo : ∀ {N w w*} {K : Pos → Set}
            → (∀ {k r l′} zs zs* → TR (Tab n s ρ p N) k (pin r) → Rel.Put RO N k l′ → K k → Fair (maps env) ρ N w w* asPut (k ⊕ˡ zs) ((l′ ⊕ [ ix 0 ]) ⊕ˡ zs*))
            → Parts (maps env) ρ R N w w* K → Parts (maps env) ρ R′ N w w* K
    partsTo {N} {w} {w*} sc (f₁ , f₂) = f₁′ , f₂′
      where
        f₁′ : ∀ {k e} zs zs* → TR (P op N) k e → Unpinned e → ¬ SH.Late′ N k → _ → Fair (maps env) ρ N w w* asRow (k ⊕ˡ zs) (Rel.φ R N k ⊕ˡ zs*)
        f₁′ zs zs* x u nl kk = f₁ zs zs* (pd-keep {op} {N} x u) u (nl-pd {N} x u nl) kk

        f₂′ : ∀ {k e l} zs zs* → TR (P op N) k e → SH.Put′ N k l → _ → Fair (maps env) ρ N w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*)
        f₂′ zs zs* x (inj₁ (pu , w)) kk = f₂ zs zs* (SH.row-pd {N} x w) pu kk
        f₂′ zs zs* x (inj₂ ((r , xs) , l′ , pu , refl , _)) kk = sc zs zs* xs pu kk

    share-order : RestAt (maps env) ρ p p* R′
    share-order = record
      { linked = λ N x u nl → RestAt.linked Rs N (pd-keep {op} {N} x u) u (nl-pd {N} x u nl)
      ; cuts = λ N x sh → RestAt.cuts Rs N (pd-keep {op} {N} x (sh-un sh)) sh
      ; seen = λ N {q} {q*} al′ ct qp → let A = RestAt.seen Rs N al′ ct qp in
          alike (λ x u nl → cut A (pd-keep {op} {N} x u) u (nl-pd {N} x u nl)) (λ x pp → seenPut N al′ ct qp x pp)
                (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p} {k = k} {v = v} {ys = ys} qp (Rel.after R′ x) eq))
      ; bcorr-env = SH.sr-bcorr-env
      ; apart = λ N x x′ u u′ nl nl′ ne → RestAt.apart Rs N (pd-keep {op} {N} x u) (pd-keep {op} {N} x′ u′) u u′ (nl-pd {N} x u nl) (nl-pd {N} x′ u′ nl′) ne
      ; put-apart = λ N x pt x′ u′ nl′ lt → putApart N x pt x′ u′ nl′ lt
      ; put-past = putPast
      ; twin = λ N F x u nl → RestAt.twin Rs N F (pd-keep {op} {N} x u) u (nl-pd {N} x u nl)
      ; put-ahead = λ N F x pt → putAhead N F x pt
      ; put-twin = λ N x nw pt x′ un nl → putTwin N x nw pt x′ un nl
      ; put-to = λ N ec F x pt lt → putTo N ec F x pt lt
      ; put-from = λ N wd ec F x pt lt → putFrom N wd ec F x pt lt
      ; pin-fair = λ N F x pt y lt → pinFair N F x pt y lt
      ; pin-own = λ N xy un nl x pt y lt → pinOwn N xy un nl x pt y lt
      ; fair-below = λ N x un nl l ls l* ls* →
          partsTo (λ zs zs* xs pu kk → src-below N (pd-keep {op} {N} x un) un (nl-pd {N} x un nl) xs pu kk l ls l* ls* zs zs*)
            (RestAt.fair-below Rs N (pd-keep {op} {N} x un) un (nl-pd {N} x un nl) l ls l* ls*)
      ; fair-apart = λ N G → partsTo (λ zs zs* xs pu _ → proj₂ (RestAt.fair-apart SR N (good-src N G)) zs (ix 0 ∷ zs*) xs pu tt) (RestAt.fair-apart Rs N G)
      ; own-seat = λ N x un nl → RestAt.own-seat Rs N (pd-keep {op} {N} x un) un (nl-pd {N} x un nl)
      ; put-roots = λ N x un nl x′ pt → putRoots N x un nl x′ pt }
      where
        -- a body's put as the body places it, a source pin's as the
        -- source does
        putPast : ∀ N ⦃ _ : OkAt Sp N ⦄ → PutPast R′ N
        putPast N x sh nl x′ (inj₁ (pu , w) , e′ , y) lt =
          RestAt.put-past Rs N (pd-keep {op} {N} x (sh-un sh)) sh (nl-pd {N} x (sh-un sh) nl) (SH.row-pd {N} x′ w) (pu , e′ , sr-row← N pu y) lt
        putPast N x sh nl x′ (inj₂ ((r , xs) , l′ , pu , refl , w) , e′ , y) lt = sr-pin-past N x sh nl xs pu y lt

        seenPut : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt (maps env) ρ N q q* → Lvl q q* p p* → q ≺ p
                → ∀ {k e l} → TR (P op N) k e → SH.Put′ N k l × Σ _ (TR (SH.Q′ N) l) → Placed q q* k l
        seenPut N al′ ct qp x (inj₁ (pu , w) , e′ , y) = cut-put (RestAt.seen Rs N al′ ct qp) (SH.row-pd {N} x w) (pu , e′ , sr-row← N pu y)
        seenPut N {q} {q*} al′ ct qp x (inj₂ ((r , xs) , l′ , pu , refl , w) , e′ , y) =
          pl-sub* (cut-put (RestAt.seen SR N al′ cs qp) xs (pu , w)) (≺-≼-≺ {q*} {sp*} {l′} qs* (Rel.after* RO (proj₂ w))) (ix 0 ∷ [])
          where
            qp* : q* ≺ p*
            qp* = proj₁ ct qp
            qs* : q* ≺ sp*
            qs* = ≺-≼-≺ {q*} {p*} {sp*} qp* (≼-ˡ p* srcZs)
            cs : Lvl q q* p sp*
            cs = lvl-sub* ct qp* srcZs

        putApart : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (P op N) k e → SH.Put′ N k l → TR (P op N) k′ e′ → Unpinned e′
                 → ¬ SH.Late′ N k′ → k ≺ k′ → ¬ l ⊑ Rel.φ R N k′ ⊎ l ≡ Rel.φ R N k′
        putApart N x (inj₁ (pu , w)) x′ u′ nl′ lt = RestAt.put-apart Rs N (SH.row-pd {N} x w) pu (pd-keep {op} {N} x′ u′) u′ (nl-pd {N} x′ u′ nl′) lt
        putApart N x (inj₂ ((r , xs) , l′ , pu , refl , _)) x′ u′ nl′ lt = inj₁ (src-apart N (pd-keep {op} {N} x′ u′) u′ (nl-pd {N} x′ u′ nl′) xs pu lt)

        putAhead : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair (maps env) ρ N p p* asRow u u* → ∀ {k e l} → TR (P op N) k e → SH.Put′ N k l → Aside k l u u*
        putAhead N F x (inj₁ (pu , w)) = RestAt.put-ahead Rs N F (SH.row-pd {N} x w) pu
        putAhead N {u} {u*} F {k} x (inj₂ ((r , xs) , l′ , pu , refl , _)) = as-ext {k} {l′} {u} {u*} [] (ix 0 ∷ []) [] [] (RestAt.put-ahead SR N (fair-src N F) xs pu)

        -- a source pin's put is ahead of everything under any other row
        putTwin : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (P op N) k e → ¬ Own (TR (P op N)) (SH.Late′ N) k → SH.Put′ N k l → TR (P op N) k′ e′ → Unpinned e′
                → ¬ SH.Late′ N k′ → Aside k l k′ (Rel.φ R N k′)
        putTwin N x nw (inj₁ (pu , w)) x′ un nl =
          RestAt.put-twin Rs N (SH.row-pd {N} x w) (λ (e₁ , x₁ , un₁ , nl₁) → nw (e₁ , pd-sub {op} {N} x₁ , un₁ , λ (_ , lt) → nl₁ lt)) pu
            (pd-keep {op} {N} x′ un) un (nl-pd {N} x′ un nl)
        putTwin N {k} {k′ = k′} x nw (inj₂ ((r , xs) , l′ , pu , refl , _)) x′ un nl =
          as-over {k} {l′ ⊕ [ ix 0 ]} {k′} {Rel.φ R N k′} (rel-pre R′ {N} x x′ ne)
            (λ l ls l* ls* → fair-ord (src-below N (pd-keep {op} {N} x′ un) un (nl-pd {N} x′ un nl) xs pu ne l ls l* ls* [] []))
          where
            ne : ¬ k ≡ k′
            ne refl = nw (_ , x′ , un , nl)

        putTo : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → EnvTo (maps env) ρ N z z* → Fair (maps env) ρ N p p* asRoot z z* → ∀ {k e l} → TR (P op N) k e → SH.Put′ N k l
              → k ≺ z → l ≺ z* × ¬ l ⊑ z*
        putTo N ec F x (inj₁ (pu , w)) lt = RestAt.put-to Rs N ec F (SH.row-pd {N} x w) pu lt
        putTo N ec F x (inj₂ ((r , xs) , l′ , pu , refl , _)) lt = past-dn {l′} (ix 0 ∷ []) (RestAt.put-to SR N ec (fair-src N F) xs pu lt)

        putFrom : ∀ N ⦃ _ : OkAt Sp N ⦄ {X z z*} → (World ρ N p z → X) → EnvFrom X (maps env) ρ N z z* → Fair (maps env) ρ N p p* asRoot z z*
                → ∀ {k e l} → TR (P op N) k e → SH.Put′ N k l → l ≺ z* → Prior k z ⊎ X
        putFrom N wd ec F x (inj₁ (pu , w)) lt = RestAt.put-from Rs N wd ec F (SH.row-pd {N} x w) pu lt
        putFrom N {z* = z*} wd ec F x (inj₂ ((r , xs) , l′ , pu , refl , _)) lt =
          RestAt.put-from SR N wd ec (fair-src N F) xs pu (≺-trans {l′} {l′ ⊕ [ ix 0 ]} {z*} (≺-ext l′ []) lt)

        pin-r : ∀ {X : Set} {a b : Pos} → _≡_ {A = Ev X} (pin a) (pin b) → a ≡ b
        pin-r refl = refl

        pinOwn : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (P op N) y e → Unpinned e → ¬ SH.Late′ N y → ∀ {k r l p′} → TR (P op N) k (pin r) → SH.Put′ N k l
               → TR (SH.Q′ N) l (pin p′) → Rel.φ R N y ≺ p′ → y ≺ r
        pinOwn N xy un nl x (inj₁ (pu , w)) y lt = RestAt.pin-own Rs N (pd-keep {op} {N} xy un) un (nl-pd {N} xy un nl) (SH.row-pd {N} x w) pu (sr-row← N pu y) lt
        pinOwn N {y₀} xy un nl x (inj₂ ((r′ , xs) , l′ , pu , refl , w)) y lt =
          subst (y₀ ≺_) (sym (pin-r (Rel.func R′ x (src-show op xs)))) (src-past N (pd-keep {op} {N} xy un) un (nl-pd {N} xy un nl) xs pu (src-pin (proj₂ w) y) lt)

        putRoots : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e e′ m} → TR (P op N) y e → Unpinned e → ¬ SH.Late′ N y → TR (P op N) y e′ → SH.Put′ N y m
                 → ∀ l ls l* ls* → ∀ {t c r r*} → instantOf y ≡ cascade t r c → instantOf m ≡ cascade t r* c
                 → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*)) asRoot r r*
        putRoots N x un nl x′ (inj₁ (pu , w)) = RestAt.put-roots Rs N (pd-keep {op} {N} x un) un (nl-pd {N} x un nl) (SH.row-pd {N} x′ w) pu
        putRoots N x un nl x′ (inj₂ ((r , xs) , _)) = ⊥-elim (unshown (Rel.func R′ x (src-show op xs)) un)
          where
            unshown : ∀ {X : Set} {e : Ev X} → e ≡ pin r → ¬ Unpinned e
            unshown refl ()

        pinFair : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair (maps env) ρ N p p* asRow u u* → ∀ {k r l p′} → TR (P op N) k (pin r) → SH.Put′ N k l
                → TR (SH.Q′ N) l (pin p′) → u* ≺ p′ → u ≺ r
        pinFair N F x (inj₁ (pu , w)) y lt = RestAt.pin-fair Rs N F (SH.row-pd {N} x w) pu (sr-row← N pu y) lt
        pinFair N {u} F x (inj₂ ((r′ , xs) , l′ , pu , refl , w)) y lt =
          subst (u ≺_) (sym (pin-r (Rel.func R′ x (src-show op xs)))) (RestAt.pin-fair SR N (fair-src N F) xs pu (src-pin (proj₂ w) y) lt)

  ----------------------------------------------------------------------
  -- THE FLATMAP'S LAYER: the lanes' flatMap's order facts carried out
  -- through the body and the share.
  --
  -- Closed into the subterm's record here, where the hangs are spelled one
  -- way: at `Full`'s own telescope the hidden-argument parameters come
  -- wrapped, and the two trees' hangs would be compared by unfolding both.
  flatmap-out : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
              → Out n (flatMap op f s) (elab ρι (flatMap op f s)) ρ uρ ρι ρ* uρ* (maps env) Sp (lw env) (lw* env) p p*
  flatmap-out op Os Ls Lc al lk = out (ShareRest.R′ op Os Ls Lc al lk) (ShareRest.share-order op Os Ls Lc al lk) (λ h → h)

flat-rel : ∀ {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
         → Full n s → (Ff : ∀ a → Full n (f a)) → (∀ a → Coh n (f a) (Ff a)) → Full n (flatMap op f s)
flat-rel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* env p p* ad ad* al lk =
  LayerRest.flatmap-out n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op Os Ls Lc al lk
  where open FlatRel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* env p p* ad ad* al lk
