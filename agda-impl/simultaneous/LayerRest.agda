{-# OPTIONS --guardedness #-}

-- THE FLATMAP'S ORDER FACTS THROUGH ITS LAYERS (`flatmap-layer`): the
-- lanes' flatMap's (`core-order`) carried out through the combined
-- scan (`CombRest`), the closer and the share, each layer's record anchored at the
-- flatMap's own subscription; and the flatMap's case (`flat-rel`),
-- assembled from them.
module simultaneous.LayerRest where

open import Data.Bool using (true; false; T; if_then_else_)
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Properties using (∷-injectiveˡ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Relation.Unary.Any using (any?; here; there)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
import Data.List as L
open import Data.Nat using (ℕ; _+_)
open import Data.Maybe using (Maybe; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; flatMap; mergeᶠ; of)
open import denotation.Position using (cascade; Pos; Label; ix; sub; last; root; _⊕_; _≟ᵖ_; _<ᵖ_)
open import denotation.Events using (Timeline; fresh; <ᵖ-part; <ᵖ-ix)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (valuesOf)
open import denotation.EmissionSet using (Ev; Unpinned; pin; out; skip; end; _≺_; _≼_)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊕-cancelˡ; ⊕-assoc; ⊕-identityʳ; InvAt; world-after; W; W⁼; InvD; Hots; ⊕-injˡ;
  ⊕-injʳ; self; up; plain; plain-ix; anc-lin; anc-trans; world-anc; world-anc⁼; shrink;
  ⊑-inside)
import denotation.Laws.Worlds as Wd
open import simultaneous.InvReads using (lane-r; lsrc-reads)
open import denotation.Laws.Cut using (listed-cut)
open import denotation.Laws.Reads using (row-is; after-is; capprox-reads) renaming (module Reads to EvReads)
open import denotation.Laws.Worlds.Leaves using (of-end)
import denotation.EmissionSet as ES
open import quickcheck.Tabled.Exact.Base using (complete; sound)
open import simultaneous.LaneEndSched using (tr-in)
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-≺-≺; ≺→≼; ≼-trans; ≺-trans; ≺-irrefl; ≺-ext)
open import denotation.Laws.Count using (⊑?)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (listC; listC-ok; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr)
open import simultaneous.TableKit using (TR; M) renaming (ends to end-m)
open import simultaneous.Horizon using (Tag; free; held)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut)
open import simultaneous.HorizonTree using (EnvB; module FlatW)
open import simultaneous.TreeBounded using (env-elim; env-in)
open import simultaneous.TablePos using (⊕ˡ-++; asRow; asPut; asRoot; inst-ˡ; Ren; Tab; Tab*; wk; Alike; alike; cut; cut-put; Linked;
  linked-r*; Lvl; Order; shownᵇ; _⊕ˡ_; ⊑-⊕ˡ; ⊑-cmp; ⊕-ˡ; apart-ext; ord-ext; ord-down;
  ahead-up; Ahead; Placed)
open import simultaneous.TableDen using (tab-at; den-ex; den; den-ok; admits-at; w-mono; HotD; admits-step; Maps; Admits; Aligned; AlignedAt; alignedAt-r*; dbd)
open import simultaneous.TableFair using (EnvCut; fair-dn; fair-ord; BdFair; bdFair; Good; good; there′; back; beyond; fair-ext; Seated; LinkedOn; Fair; Parts)
open import simultaneous.PosDown using (before-lane; lvl-sub*; pl-sub*; past-dn)
open import simultaneous.LayerEnds using (core-under-at; each-ended-at; module EachTail; module ConcatUnder)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TableEnv using (RestAt; World; EnvTo; EnvFrom; Out; out; same-bd; Full; Coh; EnvR; maps; lw; lw*; 
  ahead-back; flat-ap; img-row; PutPast; HangTo; HangFrom; plain-free; elab-free;
  both-held; hangs→; hangs←)
open import simultaneous.TableFlat using (module Flat; ≼-ˡ; module TabRows; unpin-pin←; in-if)
open import simultaneous.TableRows using (proper⊆; part-≺)
open import simultaneous.MergeEach using (rejoined-end; rejoin-end)
open import denotation.Laws.BoundedInv using (end-uniq)
open import simultaneous.CombEnd using (module CombEnd)
open import simultaneous.CombRest using (Layer; module CombRest)
open import simultaneous.TableLayers using (module Layers; module FlatRel; fbd-same)
open TabRows using (endAt; endAt-E)
open import simultaneous.MergeCorr using (dec)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; closer; closing; laneˢ; laneSrc)

module LayerRest {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (Pd; P; Src; Lanes; LanesCoh; srcPins; pd-keep; src-show; sp*; ρ*s; uρ*s; shared; Ds; ad₄; shD; Dh; uρ*h; Dc; core; inner; body; ρ*c; ρ*h; c₁; c₂; c₃; sh-tab; cl-tab; uρ*c; pd-sub; core-flat; ρι⁴; ad₁)
  open Layers n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (module CloseTab; module ShareTab)
  open CombEnd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (srcZs; fair-src; good-src)

  ----------------------------------------------------------------------
  -- THE CLOSER (`CloseRest`) keeps the combined run's map, puts and late
  -- rows; only its elaborated table and hangs differ, the combined run's
  -- rows where they were, its hangs those a plain one partners.
  module CloseRest {Sp} (op : FlatOp) (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    module CZ = CloseTab op Os Ls Lc al lk
    R = CZ.R
    Rs = Layer.rest (CombRest.Of.layer n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op Os Ls Lc al lk)
    R′ = CZ.rel′

    postulate
      -- a put landing on a row of the closer's body lands on the
      -- combined run's row there, alike
      cz-row← : ∀ N {k l e′} → Rel.Put R N k l → TR (listC (3 + N) n (body op) (ρ*h N) c₃) l e′ → TR (listC (3 + N) n (inner op) (ρ*c N) c₂) l e′

    -- The combined run's pairs cut alike, read against the closer's hangs.
    X : ℕ → Pos → Pos → Set₁
    X N z z* = EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N p p* (TR (Pd op N)) (Rel.φ R N) (Rel.Late R N) z z*

    module I  (N : ℕ) = Inter (Own (TR (Pd op N)) (Rel.Late R N)) (Rel.φ R N) (OwnPut (TR (Pd op N)) (Rel.Put R N)) (Rel.Bd R N) (Rel.Bd* R N)
    module Iz (N : ℕ) = Inter (Own (TR (Pd op N)) (Rel.Late R N)) (Rel.φ R N) (OwnPut (TR (Pd op N)) (Rel.Put R N)) (Rel.Bd R N) (CZ.cz-bd* N)

    tagTo : ∀ {N g g*} → I.TagToX N (X N) g g* → Iz.TagToX N (X N) g g*
    tagTo (I.plain-free)      = Iz.plain-free
    tagTo (I.both-held btw x) = Iz.both-held btw x

    tagFrom : ∀ {N g g* g′} → I.TagFromX N (X N) g g* → g′ ≡ g* ⊎ g′ ≡ free → Iz.TagFromX N (X N) g g′
    tagFrom _                   (inj₂ refl) = Iz.elab-free
    tagFrom I.elab-free         (inj₁ refl) = Iz.elab-free
    tagFrom (I.both-held btw x) (inj₁ refl) = Iz.both-held btw x

    -- The combined run's correspondence, its elaborated hangs the
    -- closer's: those a plain one partners, and only those, save freed.
    corrX : ∀ N ⦃ _ : OkAt Sp N ⦄ → I.BCorrX N (X N) → Iz.BCorrX N (X N)
    corrX N C = record { to = to′ ; from = from′ }
      where
        to′ : ∀ {b g} → Rel.Bd R N b g → Σ Pos λ b* → Σ Tag λ g* → CZ.cz-bd* N b* g* × Iz.Between N b b* × Iz.PutAfter N b b* × X N b b* × Iz.TagToX N (X N) g g*
        to′ bd = let (b* , g* , bd* , btw , pa , x , tg) = I.BCorrX.to C bd in b* , g* , CZ.cz-keeps N bd bd* btw , btw , pa , x , tagTo tg

        from′ : ∀ {b* g′} → CZ.cz-bd* N b* g′ → Σ Pos λ b → Σ Tag λ g → Rel.Bd R N b g × Iz.Between N b b* × Iz.PutBefore N b b* × X N b b* × Iz.TagFromX N (X N) g g′
        from′ {b*} {g′} bdz = let (g* , bd* , eq) = CZ.cz-only N bdz in let (b , g , bd , btw , pb , x , tf) = I.BCorrX.from C bd* in b , g , bd , btw , pb , x , tagFrom tf eq

    close-order : RestAt (maps env) ρ p p* R′
    close-order = record
      { linked = RestAt.linked Rs
      ; cuts = RestAt.cuts Rs
      ; seen = λ N ⦃ ok ⦄ al′ ct qp → let A = RestAt.seen Rs N ⦃ ok ⦄ al′ ct qp in
          alike (Alike.cut A) (λ x (pu , e′ , y) → Alike.cut-put A x (pu , e′ , cz-row← N pu y)) (λ {k} {e} {v} {ys} → Alike.lane A {k} {e} {v} {ys})
      ; bcorr-env = λ N ⦃ ok ⦄ → corrX N ⦃ ok ⦄ (RestAt.bcorr-env Rs N ⦃ ok ⦄)
      ; apart = RestAt.apart Rs
      ; put-apart = RestAt.put-apart Rs
      ; put-past = λ N ⦃ ok ⦄ x sh nl x′ (pu , e′ , y) lt → RestAt.put-past Rs N ⦃ ok ⦄ x sh nl x′ (pu , e′ , cz-row← N pu y) lt
      ; twin = RestAt.twin Rs
      ; put-ahead = RestAt.put-ahead Rs
      ; put-to = RestAt.put-to Rs
      ; put-from = RestAt.put-from Rs
      ; pin-fair = λ N ⦃ ok ⦄ F x pu y lt → RestAt.pin-fair Rs N ⦃ ok ⦄ F x pu (cz-row← N pu y) lt
      ; fair-below = RestAt.fair-below Rs
      ; fair-apart = RestAt.fair-apart Rs
      ; pin-own = λ N ⦃ ok ⦄ xy un nl x pu y lt → RestAt.pin-own Rs N ⦃ ok ⦄ xy un nl x pu (cz-row← N pu y) lt
      ; own-seat = RestAt.own-seat Rs
      ; put-roots = RestAt.put-roots Rs }

    layer : Layer (maps env) ρ Sp (Pd op) (λ N → listC (3 + N) n (body op) (ρ*h N) c₃) p p* c₃
    layer = record { rel = R′ ; rest = close-order }

  ----------------------------------------------------------------------
  -- THE SHARE (`ShareRest`) shows the closer's rows where they are and
  -- returns the source's pins, put one label under the source's puts; a
  -- row's facts are the closer's, a source pin's the source's.
  module ShareRest {Sp} (op : FlatOp) (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    module SH = ShareTab op Os Ls Lc al lk
    R = SH.R
    Rs = Layer.rest (CloseRest.layer op Os Ls Lc al lk)
    R′ = SH.rel′
    SR = Out.rest Os
    RO = Out.rel Os

    postulate
      -- a row the elaborated flatMap shows at a put of the closer's is
      -- the closer's there, alike
      sr-row←       : ∀ N {k l e′} → Rel.Put R N k l → TR (SH.Q′ N) l e′ → TR (listC (3 + N) n (body op) (ρ*h N) c₃) l e′
      -- a row the elaborated flatMap shows under a put of the source's
      -- stands for the elaborated source's at the put, a pin the same pin
      sr-src-row←   : ∀ N {k l′ e′} → Rel.Put RO N k l′ → TR (SH.Q′ N) (l′ ⊕ [ ix 0 ]) e′
                    → Σ _ λ e″ → TR (Tab* n (wk ρι) s ρ*s sp* N) l′ e″ × (∀ {p′} → e′ ≡ pin p′ → e″ ≡ pin p′)
      -- the closer puts nothing at a source pin, which it never shows
      sr-pin-noput  : ∀ N {k l} → k ∈ srcPins N → ¬ Rel.Put R N k l
      -- a source pin's put lies under the share's source connect, apart
      -- from every image of the closer's
      sr-src-apart  : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r l′ k′ e′} → TR (Tab n s ρ p N) k (pin r) → Rel.Put RO N k l′ → TR (P op N) k′ e′ → Unpinned e′
                    → ¬ SH.Late′ N k′ → k ≺ k′ → ¬ (l′ ⊕ [ ix 0 ]) ⊑ Rel.φ R N k′ ⊎ (l′ ⊕ [ ix 0 ]) ≡ Rel.φ R N k′
      -- a source pin's put is seen as another part's from under every
      -- other shown row of the flatMap
      sr-src-below  : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e k r l′} → TR (P op N) y e → Unpinned e → ¬ SH.Late′ N y
                    → TR (Tab n s ρ p N) k (pin r) → Rel.Put RO N k l′ → ¬ k ≡ y → ∀ l ls l* ls* zs zs*
                    → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*)) asPut (k ⊕ˡ zs) ((l′ ⊕ [ ix 0 ]) ⊕ˡ zs*)
      -- a row of the flatMap cuts a source pin's connect as its image does
      sr-src-pin    : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e k r l′ p′} → TR (P op N) y e → Unpinned e → ¬ SH.Late′ N y
                    → TR (Tab n s ρ p N) k (pin r) → Rel.Put RO N k l′ → TR (Tab* n (wk ρι) s ρ*s sp* N) l′ (pin p′) → Rel.φ R N y ≺ p′ → y ≺ r

    sh-un : ∀ {X : Set} {e : Ev X} → T (shownᵇ e) → Unpinned e
    sh-un {e = out _} _ = tt
    sh-un {e = end}   _ = tt

    -- A source pin's put lies past every earlier shown row's image: the
    -- row one label down is seen from under the pin, and nothing of the
    -- row's lies over the pin.
    sr-pin-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ r l′ e′} → TR (P op N) k e → T (shownᵇ e) → ¬ SH.Late′ N k → TR (Tab n s ρ p N) k′ (pin r)
                → Rel.Put RO N k′ l′ → TR (SH.Q′ N) (l′ ⊕ [ ix 0 ]) e′ → k ≺ k′ → Rel.φ R N k ≺ (l′ ⊕ [ ix 0 ])
    sr-pin-past N {k} {e} {k′} {r} {l′} x sh nl xs pu _ lt = dec (⊑? k k′) under apart
      where
        F : ∀ l ls → Ahead k′ (l′ ⊕ [ ix 0 ]) (k ⊕ˡ (l ∷ ls)) (Rel.φ R N k ⊕ˡ (ix 0 ∷ []))
        F l ls = fair-ord (sr-src-below N x (sh-un sh) nl xs pu (λ eq → ≺-irrefl {k} (subst (k ≺_) eq lt)) l ls (ix 0) [] [] [])

        under : k ⊑ k′ → Rel.φ R N k ≺ (l′ ⊕ [ ix 0 ])
        under ([] , eq)     = ⊥-elim (≺-irrefl {k} (subst (k ≺_) (trans eq (⊕-identityʳ k)) lt))
        under (l ∷ ls , eq) = ⊥-elim (proj₂ (proj₂ (proj₂ (F l ls))) ([] , trans eq (trans (⊕-ˡ k (l ∷ ls)) (sym (⊕-identityʳ (k ⊕ˡ (l ∷ ls)))))))

        apart : ¬ k ⊑ k′ → Rel.φ R N k ≺ (l′ ⊕ [ ix 0 ])
        apart nk = ≺-trans {Rel.φ R N k} {Rel.φ R N k ⊕ [ ix 0 ]} {l′ ⊕ [ ix 0 ]} (≺-ext (Rel.φ R N k) [])
          (proj₁ (ahead-back (F (ix 0) []) (ord-ext (ix 0 ∷ []) [] nk lt)))

    nl-pd : ∀ {N k e} → TR (P op N) k e → Unpinned e → ¬ SH.Late′ N k → ¬ Rel.Late R N k
    nl-pd = SH.nl-pd

    -- A row the closer puts at is the closer's.
    rowPd : ∀ {N k e l} → TR (P op N) k e → Rel.Put R N k l → TR (Pd op N) k e
    rowPd {N} {e = out _} x _  = pd-keep {op} {N} x tt
    rowPd {N} {e = skip}  x _  = pd-keep {op} {N} x tt
    rowPd {N} {e = end}   x _  = pd-keep {op} {N} x tt
    rowPd {N} {k} {pin r} x pu =
      dec (any? (k ≟ᵖ_) (srcPins N)) (λ m → ⊥-elim (sr-pin-noput N m pu)) (λ nm → unpin-pin← (srcPins N) (P op N) x nm)

    -- The closer's pairs are the share's, a source pin's put the source's.
    partsTo : ∀ {N w w*} {K : Pos → Set}
            → (∀ {k r l′} zs zs* → TR (Tab n s ρ p N) k (pin r) → Rel.Put RO N k l′ → K k → Fair (maps env) ρ N w w* asPut (k ⊕ˡ zs) ((l′ ⊕ [ ix 0 ]) ⊕ˡ zs*))
            → Parts (maps env) ρ R N w w* K → Parts (maps env) ρ R′ N w w* K
    partsTo {N} {w} {w*} sc (f₁ , f₂) = f₁′ , f₂′
      where
        f₁′ : ∀ {k e} zs zs* → TR (P op N) k e → Unpinned e → ¬ SH.Late′ N k → _ → Fair (maps env) ρ N w w* asRow (k ⊕ˡ zs) (Rel.φ R N k ⊕ˡ zs*)
        f₁′ zs zs* x u nl kk = f₁ zs zs* (pd-keep {op} {N} x u) u (nl-pd {N} x u nl) kk

        f₂′ : ∀ {k e l} zs zs* → TR (P op N) k e → SH.Put′ N k l → _ → Fair (maps env) ρ N w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*)
        f₂′ zs zs* x (inj₁ pu) kk = f₂ zs zs* (rowPd {N} x pu) pu kk
        f₂′ zs zs* x (inj₂ ((r , xs) , l′ , pu , refl)) kk = sc zs zs* xs pu kk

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
      ; put-ahead = λ N F nu x pt → putAhead N F nu x pt
      ; put-to = λ N ec F x pt lt → putTo N ec F x pt lt
      ; put-from = λ N wd ec F x pt lt → putFrom N wd ec F x pt lt
      ; pin-fair = λ N F x pt y lt → pinFair N F x pt y lt
      ; pin-own = λ N xy un nl x pt y lt → pinOwn N xy un nl x pt y lt
      ; fair-below = λ N x un nl l ls l* ls* →
          partsTo (λ zs zs* xs pu kk → sr-src-below N x un nl xs pu kk l ls l* ls* zs zs*)
            (RestAt.fair-below Rs N (pd-keep {op} {N} x un) un (nl-pd {N} x un nl) l ls l* ls*)
      ; fair-apart = λ N G → partsTo (λ zs zs* xs pu _ → proj₂ (RestAt.fair-apart SR N (good-src N G)) zs (ix 0 ∷ zs*) xs pu tt) (RestAt.fair-apart Rs N G)
      ; own-seat = λ N x un nl → RestAt.own-seat Rs N (pd-keep {op} {N} x un) un (nl-pd {N} x un nl)
      ; put-roots = λ N x un nl x′ pt → putRoots N x un nl x′ pt }
      where
        -- a body's put as the closer places it, a source pin's as the
        -- source does
        putPast : ∀ N ⦃ _ : OkAt Sp N ⦄ → PutPast R′ N
        putPast N x sh nl x′ (inj₁ pu , e′ , y) lt =
          RestAt.put-past Rs N (pd-keep {op} {N} x (sh-un sh)) sh (nl-pd {N} x (sh-un sh) nl) (rowPd {N} x′ pu) (pu , e′ , sr-row← N pu y) lt
        putPast N x sh nl x′ (inj₂ ((r , xs) , l′ , pu , refl) , e′ , y) lt = sr-pin-past N x sh nl xs pu y lt

        seenPut : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt (maps env) ρ N q q* → Lvl q q* p p* → q ≺ p
                → ∀ {k e l} → TR (P op N) k e → SH.Put′ N k l × Σ _ (TR (SH.Q′ N) l) → Placed q q* k l
        seenPut N al′ ct qp x (inj₁ pu , e′ , y) = cut-put (RestAt.seen Rs N al′ ct qp) (rowPd {N} x pu) (pu , e′ , sr-row← N pu y)
        seenPut N {q} {q*} al′ ct qp x (inj₂ ((r , xs) , l′ , pu , refl) , e′ , y) =
          pl-sub* (cut-put (RestAt.seen SR N al′ cs qp) xs (pu , proj₁ y′ , proj₁ (proj₂ y′))) (≺-≼-≺ {q*} {sp*} {l′} qs* (Rel.after* RO (proj₁ (proj₂ y′)))) (ix 0 ∷ [])
          where
            y′ = sr-src-row← N pu y
            qp* : q* ≺ p*
            qp* = proj₁ ct qp
            qs* : q* ≺ sp*
            qs* = ≺-≼-≺ {q*} {p*} {sp*} qp* (≼-ˡ p* srcZs)
            cs : Lvl q q* p sp*
            cs = lvl-sub* ct qp* srcZs

        putApart : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (P op N) k e → SH.Put′ N k l → TR (P op N) k′ e′ → Unpinned e′
                 → ¬ SH.Late′ N k′ → k ≺ k′ → ¬ l ⊑ Rel.φ R N k′ ⊎ l ≡ Rel.φ R N k′
        putApart N x (inj₁ pu) x′ u′ nl′ lt = RestAt.put-apart Rs N (rowPd {N} x pu) pu (pd-keep {op} {N} x′ u′) u′ (nl-pd {N} x′ u′ nl′) lt
        putApart N x (inj₂ ((r , xs) , l′ , pu , refl)) x′ u′ nl′ lt = sr-src-apart N xs pu x′ u′ nl′ lt

        putAhead : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair (maps env) ρ N p p* asRow u u* → ∀ {k e l} → ¬ u ⊑ k → TR (P op N) k e → SH.Put′ N k l → Ahead k l u u*
        putAhead N F nu x (inj₁ pu) = RestAt.put-ahead Rs N F nu (rowPd {N} x pu) pu
        putAhead N F nu x (inj₂ ((r , xs) , l′ , pu , refl)) = ahead-up (ix 0 ∷ []) (RestAt.put-ahead SR N (fair-src N F) nu xs pu)

        putTo : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → EnvTo (maps env) ρ N z z* → Fair (maps env) ρ N p p* asRoot z z* → ∀ {k e l} → TR (P op N) k e → SH.Put′ N k l
              → k ≺ z → l ≺ z* × ¬ l ⊑ z*
        putTo N ec F x (inj₁ pu) lt = RestAt.put-to Rs N ec F (rowPd {N} x pu) pu lt
        putTo N ec F x (inj₂ ((r , xs) , l′ , pu , refl)) lt = past-dn {l′} (ix 0 ∷ []) (RestAt.put-to SR N ec (fair-src N F) xs pu lt)

        putFrom : ∀ N ⦃ _ : OkAt Sp N ⦄ {X z z*} → (World ρ N p z → X) → EnvFrom X (maps env) ρ N z z* → Fair (maps env) ρ N p p* asRoot z z*
                → ∀ {k e l} → TR (P op N) k e → SH.Put′ N k l → l ≺ z* → k ≺ z ⊎ X
        putFrom N wd ec F x (inj₁ pu) lt = RestAt.put-from Rs N wd ec F (rowPd {N} x pu) pu lt
        putFrom N {z* = z*} wd ec F x (inj₂ ((r , xs) , l′ , pu , refl)) lt =
          RestAt.put-from SR N wd ec (fair-src N F) xs pu (≺-trans {l′} {l′ ⊕ [ ix 0 ]} {z*} (≺-ext l′ []) lt)

        pin-r : ∀ {X : Set} {a b : Pos} → _≡_ {A = Ev X} (pin a) (pin b) → a ≡ b
        pin-r refl = refl

        srcPin : ∀ N {k l′ p′} → Rel.Put RO N k l′ → TR (SH.Q′ N) (l′ ⊕ [ ix 0 ]) (pin p′) → TR (Tab* n (wk ρι) s ρ*s sp* N) l′ (pin p′)
        srcPin N pu y = let (e″ , r , eq) = sr-src-row← N pu y in subst (TR (Tab* n (wk ρι) s ρ*s sp* N) _) (eq refl) r

        pinOwn : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (P op N) y e → Unpinned e → ¬ SH.Late′ N y → ∀ {k r l p′} → TR (P op N) k (pin r) → SH.Put′ N k l
               → TR (SH.Q′ N) l (pin p′) → Rel.φ R N y ≺ p′ → y ≺ r
        pinOwn N xy un nl x (inj₁ pu) y lt = RestAt.pin-own Rs N (pd-keep {op} {N} xy un) un (nl-pd {N} xy un nl) (rowPd {N} x pu) pu (sr-row← N pu y) lt
        pinOwn N {y₀} xy un nl x (inj₂ ((r′ , xs) , l′ , pu , refl)) y lt =
          subst (y₀ ≺_) (sym (pin-r (Rel.func R′ x (src-show op xs)))) (sr-src-pin N xy un nl xs pu (srcPin N pu y) lt)

        putRoots : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e e′ m} → TR (P op N) y e → Unpinned e → ¬ SH.Late′ N y → TR (P op N) y e′ → SH.Put′ N y m
                 → ∀ l ls l* ls* → ∀ {t c r r*} → instantOf y ≡ cascade t r c → instantOf m ≡ cascade t r* c
                 → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*)) asRoot r r*
        putRoots N x un nl x′ (inj₁ pu) = RestAt.put-roots Rs N (pd-keep {op} {N} x un) un (nl-pd {N} x un nl) (rowPd {N} x′ pu) pu
        putRoots N x un nl x′ (inj₂ ((r , xs) , _)) = ⊥-elim (unshown (Rel.func R′ x (src-show op xs)) un)
          where
            unshown : ∀ {X : Set} {e : Ev X} → e ≡ pin r → ¬ Unpinned e
            unshown refl ()

        pinFair : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair (maps env) ρ N p p* asRow u u* → ∀ {k r l p′} → TR (P op N) k (pin r) → SH.Put′ N k l
                → TR (SH.Q′ N) l (pin p′) → u* ≺ p′ → u ≺ r
        pinFair N F x (inj₁ pu) y lt = RestAt.pin-fair Rs N F (rowPd {N} x pu) pu (sr-row← N pu y) lt
        pinFair N {u} F x (inj₂ ((r′ , xs) , l′ , pu , refl)) y lt =
          subst (u ≺_) (sym (pin-r (Rel.func R′ x (src-show op xs)))) (RestAt.pin-fair SR N (fair-src N F) xs pu (srcPin N pu y) lt)

    layer : Layer (maps env) ρ Sp (P op) (Tab* n ρι (flatMap op f s) ρ* p*) p p* p*
    layer = record { rel = R′ ; rest = share-order }

  ----------------------------------------------------------------------
  -- THE FLATMAP'S LAYER: the lanes' flatMap's order facts carried out
  -- through the combined scan, the closer and the share.
  flatmap-layer : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                → Layer (maps env) ρ Sp (P op) (Tab* n ρι (flatMap op f s) ρ* p*) p p* p*
  flatmap-layer op Os Ls Lc al lk =
    ShareRest.layer op Os Ls Lc al lk

flat-rel : ∀ {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
         → Full n s → (Ff : ∀ a → Full n (f a)) → (∀ a → Coh n (f a) (Ff a)) → Full n (flatMap op f s)
flat-rel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* env p p* ad ad* al lk =
  out (Layer.rel Lf) (Layer.rest Lf) (fbd-same (G.core-pin op Os Ls Lc al lk)) same-bd (λ h → h)
  where open FlatRel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* env p p* ad ad* al lk
        Lf = LayerRest.flatmap-layer n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op Os Ls Lc al lk
