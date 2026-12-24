{-# OPTIONS --guardedness #-}

-- THE CONNECT'S BODY AND ITS SOURCE, each seen past the other.  A source
-- row or its put is another part's from under every other source row, so,
-- with the source's hot in scope, from the body (`row-up`, `put-up`): it
-- lies in no other row's lane, and beside its own readers' only.  A
-- source boundary likewise (`bd-up`).  So the body's rows and placements
-- cut each source boundary pair alike (`ct-body-src`), and the body's
-- boundaries cut the source's pins alike (`ct-body-pins`).  A body row
-- lies before a source pin's connect where its image lies before the
-- elaborated pin's (`pin-past`): between the two it would lie in the lane
-- of a source row under the connect.
module simultaneous.ConnPast where

open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl; trans; subst; subst₂; sym)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; cascade; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; Unpinned; end; pin; skip; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺-ext; ≺-≼-≺; ≺-trans; ≼-≺-≺; ≺-irrefl; ≺-absurd; ≼-or-≻; ≼-split; ≺→≼; ≼-trans)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼; ⊑-trans; ⊑-snoc⁺; inside-⊑; InvAt; Hots; W⁼; inW)
open import denotation.Laws.Count using (⊑?)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (Rel; module Rel; OkAt; Corr)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.Horizon using (Tag; held; sub-between; module Cuts)
open import simultaneous.TreeBounded using (conn-through; conn-apart)
open import simultaneous.HorizonConn using (Mark; mark; mark-q)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut; Btw; PB; PA; ix0-first)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TablePos using (asRow; asPut; asRoot; inst-ˡ; Ren; late; ψ; π; Tab; Tab*; Order; Twin; Ahead; _⊕ˡ_; ⊕ˡ-++; ⊕-ˡ; ⊑-⊕ˡ; ⊑-cmp; lane-inj; twin-sym; other)
open import simultaneous.TableDen using (Aligned; Admits; admits-step; row-free; tab-at; under-w; den; dlist; reader-lead; hbd)
open import simultaneous.TableFair using (LinkedOn; BdFair; Fair; Fresh; Free; Parts; Live; fair-ord; fair-read; fair-root; fair-tf; roots; seat-of)
open import simultaneous.TableEnv using (RestAt; Out; SameBd; EnvR; EnvCut; maps; lw; lw*; own-lane)
open import simultaneous.TableHot using (annZs; endZs; reader*; module ConnEnv)
open import simultaneous.CutAlike using (env-cut-put)
open import simultaneous.PosDown using (lane-dn; lane-or-over; ix-lane)
open import simultaneous.ConnCx using (ConnCx; module ConnCx)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.TableFlat using (module TabRows)
open TabRows using (endAt)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (elab; annotate)

module ConnPas {Γ A B} (cx : ConnCx Γ A B) where

  open ConnCx cx

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open Conn n s b ρ uρ ρι ρ* uρ* env p p* a a* using (module ConnTab)
  open ConnTab Rs Ob al lk
  open ConnFair n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk using (A0; A0*; A1; A1*; LiveS; zs; ψσ; Seen; mkSeen; Makers; extend; ct-body-src-good)

  -- The children's order facts.
  RB = Out.rest Ob
  RR = Out.rest Rs

  -- What a source row's image is annotated with past its reader.
  ez : ℕ → Pos → List Label
  ez N j = endZs (endAt (Tab n s ρ (p ⊕ [ ix 1 ]) N) j)

  -- An elaborated source row, down the annotation.
  zs* : ℕ → Pos → List Label
  zs* N l = annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l

  Fair₀ Fair₁ : ℕ → Pos → Pos → _ → Pos → Pos → Set₁
  Fair₀ = Fair (maps env) ρ
  Fair₁ = Fair (Ψ′ Rs) ρ′

  -- A live source row is the source's; a pinned or a late one is not live.
  live-row : ∀ {N j} → LiveS N j → Own (σc N) (Rel.Late RS N) j
  live-row {N} (e , r , un , nl) = e , src-row N r , un , nl

  pin-dead : ∀ {N k j r} → σc N k (pin r) → LiveS N j → ¬ k ≡ j
  pin-dead {N} x l refl = let (_ , x′ , un , _) = live-row l in subst Unpinned (Rel.func RS x′ x) un

  late-dead : ∀ {N k j} → Rel.Late RS N k → LiveS N j → ¬ k ≡ j
  late-dead lt l refl = proj₂ (proj₂ (proj₂ l)) lt

  ----------------------------------------------------------------------
  -- Another source row, seen from under a live one's lane

  below-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {j j′ e} → σc N j e → Unpinned e → ¬ Rel.Late RS N j → LiveS N j′ → ¬ j ≡ j′ → ∀ y y* ws ws*
            → Fair₀ N (j′ ⊕ [ sub y ]) (ψσ N j′ ⊕ [ sub y* ]) asRow (j ⊕ˡ ws) (ψσ N j ⊕ˡ ws*)
  below-src N {j} {j′} x un nl l ne y y* ws ws* = let (_ , x′ , un′ , nl′) = live-row l in
    subst₂ (λ f u → Fair₀ N (j′ ⊕ [ sub y ]) f asRow (j ⊕ˡ ws) u)
      (⊕ˡ-++ (Rel.φ RS N j′) (zs N j′) [ sub y* ]) (⊕ˡ-++ (Rel.φ RS N j) (zs N j) ws*)
      (proj₁ (RestAt.fair-below RR N x′ un′ nl′ (sub y) [] (sub (reader* p*)) (ez N j′ ++ [ sub y* ])) ws (zs N j ++ ws*) x un nl ne)

  below-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {k j′ e l} → σc N k e → Rel.Put RS N k l → LiveS N j′ → ¬ k ≡ j′ → ∀ y y* ws ws*
            → Fair₀ N (j′ ⊕ [ sub y ]) (ψσ N j′ ⊕ [ sub y* ]) asPut (k ⊕ˡ ws) (l ⊕ˡ ws*)
  below-put N {k} {j′} {e} {l} x pl lv ne y y* ws ws* = let (_ , x′ , un′ , nl′) = live-row lv in
    subst (λ f → Fair₀ N (j′ ⊕ [ sub y ]) f asPut (k ⊕ˡ ws) (l ⊕ˡ ws*)) (⊕ˡ-++ (Rel.φ RS N j′) (zs N j′) [ sub y* ])
      (proj₂ (RestAt.fair-below RR N x′ un′ nl′ (sub y) [] (sub (reader* p*)) (ez N j′ ++ [ sub y* ])) ws ws* x pl ne)

  -- The reader of a lane a live source row lies in is another part's from
  -- the row's own readers, whichever descendant's image names it.
  own-reader : ∀ N ⦃ _ : OkAt Sp N ⦄ {j e} → σc N j e → Unpinned e → ¬ Rel.Late RS N j → ∀ {X} (i : X ∈ Γ) {h v ys v* ys*} ws*
             → Live (maps env) ρ N i h → j ≡ h ⊕ˡ (sub v ∷ ys) → ψσ N j ⊕ˡ ws* ≡ ψ (maps env i N) h ⊕ˡ (sub v* ∷ ys*)
             → ∀ y y* → Fair₀ N (j ⊕ [ sub y ]) (ψσ N j ⊕ [ sub y* ]) asRow v v*
  own-reader N {j} x un nl i {h} {v} {ys} {v*} {ys*} ws* l eqj e* y y* with own-lane RR N x un nl i {h} {v} {ys} l eqj
  ... | w* , us , e₀ , G , _ =
    subst₂ (λ f w → Fair₀ N (j ⊕ [ sub y ]) f asRow v w) (⊕ˡ-++ (Rel.φ RS N j) (zs N j) [ sub y* ])
      (lane-inj (ψ (maps env i N) h) {w*} {v*} {(us ++ zs N j) ++ ws*} {ys*}
        (trans (sym (lane-dn {ψσ N j} {ψ (maps env i N) h} {w*} {us ++ zs N j} ws* (lane-dn {Rel.φ RS N j} {ψ (maps env i N) h} {w*} {us} (zs N j) e₀))) e*))
      (G (sub y) [] (sub (reader* p*)) (ez N j ++ [ sub y* ]))

  ----------------------------------------------------------------------
  -- Seen with the source's hot in scope

  -- What made a live source row's instant, from the row's own readers.
  own-make : ∀ N ⦃ _ : OkAt Sp N ⦄ {j e} → σc N j e → Unpinned e → ¬ Rel.Late RS N j → ∀ {t l r r*}
           → instantOf j ≡ cascade t r l → instantOf (ψσ N j) ≡ cascade t r* l → ∀ y y* → Fair₀ N (j ⊕ [ sub y ]) (ψσ N j ⊕ [ sub y* ]) asRoot r r*
  own-make N {j} x un nl {r = r} {r*} e e* y y* =
    subst (λ f → Fair₀ N (j ⊕ [ sub y ]) f asRoot r r*) (⊕ˡ-++ (Rel.φ RS N j) (zs N j) [ sub y* ])
      (roots (RestAt.own-seat RR N x un nl (sub y) [] (sub (reader* p*)) (ez N j ++ [ sub y* ])) (trans (inst-⊕ j [ sub y ]) e)
        (trans (inst-ˡ (Rel.φ RS N j) (sub (reader* p*) ∷ ez N j ++ [ sub y* ])) (trans (sym (inst-ˡ (Rel.φ RS N j) (zs N j))) e*)))

  -- A SOURCE ROW'S PLAIN DESCENDANT: beside its own row's lanes, and
  -- another part's from every other's.
  row-up : ∀ N ⦃ _ : OkAt Sp N ⦄ {f f* j e c} → σc N j e → Unpinned e → ¬ Rel.Late RS N j → ∀ ws ws*
         → Fair₀ N f f* asRow (j ⊕ˡ (ix c ∷ ws)) (ψσ N j ⊕ˡ (ix c ∷ ws*)) → Fair₁ N f f* asRow (j ⊕ˡ (ix c ∷ ws)) (ψσ N j ⊕ˡ (ix c ∷ ws*))
  row-up N {f} {f*} {j} {e} {c} x un nl ws ws* F = extend N F ords rds mks
    where
      ords : ∀ {j′} → LiveS N j′ → ¬ (j ⊕ˡ (ix c ∷ ws)) ⊑ j′ → ∀ y y* → Order asRow (j ⊕ˡ (ix c ∷ ws)) (ψσ N j ⊕ˡ (ix c ∷ ws*)) (j′ ⊕ [ sub y ]) (ψσ N j′ ⊕ [ sub y* ])
      ords {j′} l _ y y* with j ≟ᵖ j′
      ... | yes refl = ix-lane j (ψσ N j) ws ws*
      ... | no ne    = fair-ord (below-src N x un nl l ne y y* (ix c ∷ ws) (ix c ∷ ws*))

      rds : ∀ {X} (i : X ∈ Γ) {h v ys v* ys*} → Live (maps env) ρ N i h → j ⊕ˡ (ix c ∷ ws) ≡ h ⊕ˡ (sub v ∷ ys)
          → ψσ N j ⊕ˡ (ix c ∷ ws*) ≡ ψ (maps env i N) h ⊕ˡ (sub v* ∷ ys*) → Seen N asRow v v*
      rds i {h} {v} {ys} {v*} {ys*} l@(_ , r , _) e₁ e* with lane-or-over j (ix c ∷ ws) {h} {v} {ys} e₁
      ... | inj₂ jh          = ⊥-elim (row-free n s uρ (lw env) (admits-step (lw env) a) N x i r jh)
      ... | inj₁ (ys′ , eqj) = mkSeen go
        where
          go : ∀ {j′} → LiveS N j′ → ∀ y y* → Fair₀ N (j′ ⊕ [ sub y ]) (ψσ N j′ ⊕ [ sub y* ]) asRow v v*
          go {j′} lj y y* with j ≟ᵖ j′
          ... | yes refl = own-reader N x un nl i {h} {v} {ys′} {v*} {ys*} (ix c ∷ ws*) l eqj e* y y*
          ... | no ne    = fair-read (below-src N x un nl lj ne y y* (ix c ∷ ws) (ix c ∷ ws*)) i {h} {v} {ys} {v*} {ys*} l e₁ e*

      mks : Makers N (j ⊕ˡ (ix c ∷ ws)) (ψσ N j ⊕ˡ (ix c ∷ ws*))
      mks {r = r} {r*} e₁ e* = mkSeen go
        where
          go : ∀ {j′} → LiveS N j′ → ∀ y y* → Fair₀ N (j′ ⊕ [ sub y ]) (ψσ N j′ ⊕ [ sub y* ]) asRoot r r*
          go {j′} lj y y* with j ≟ᵖ j′
          ... | yes refl = own-make N x un nl (trans (sym (inst-ˡ j (ix c ∷ ws))) e₁) (trans (sym (inst-ˡ (ψσ N j) (ix c ∷ ws*))) e*) y y*
          ... | no ne    = fair-root (below-src N x un nl lj ne y y* (ix c ∷ ws) (ix c ∷ ws*)) e₁ e*

  -- A SOURCE ROW'S PUT, the row not live: another part's from every lane.
  put-up : ∀ N ⦃ _ : OkAt Sp N ⦄ {f f* k e l} → σc N k e → Rel.Put RS N k l → (∀ {j} → LiveS N j → ¬ k ≡ j) → ∀ ws ws*
         → Fair₀ N f f* asPut (k ⊕ˡ ws) (l ⊕ˡ ws*) → Fair₁ N f f* asPut (k ⊕ˡ ws) (l ⊕ˡ ws*)
  put-up N x pl ne ws ws* F = extend N F (λ lv _ y y* → fair-ord (below-put N x pl lv (ne lv) y y* ws ws*))
    (λ i {h} {v} {ys} {v*} {ys*} l e e* → mkSeen λ lv y y* → fair-read (below-put N x pl lv (ne lv) y y* ws ws*) i {h} {v} {ys} {v*} {ys*} l e e*)
    (λ e e* → mkSeen λ lv y y* → fair-root (below-put N x pl lv (ne lv) y y* ws ws*) e e*)

  -- A SOURCE BOUNDARY'S PAIR: over a live row, in the row's lanes alone.
  bd-up : ∀ N ⦃ _ : OkAt Sp N ⦄ {f f* z z*} → BdFair (maps env) ρ N A1 A1* (σc N) (Rel.φ RS N) (Rel.Late RS N) z z*
        → Fair₀ N f f* asRow z z* → Fair₁ N f f* asRow z z*
  bd-up N {f} {f*} {z} {z*} bf F = extend N F (λ l nz y y* → fair-ord (bel l nz y y*)) rds mks
    where
      bel : ∀ {j} → LiveS N j → ¬ z ⊑ j → ∀ y y* → Fair₀ N (j ⊕ [ sub y ]) (ψσ N j ⊕ [ sub y* ]) asRow z z*
      bel {j} l nz y y* = subst (λ f → Fair₀ N (j ⊕ [ sub y ]) f asRow z z*) (⊕ˡ-++ (Rel.φ RS N j) (zs N j) [ sub y* ])
        (BdFair.below bf (live-row l) nz (sub y) [] (sub (reader* p*)) (ez N j ++ [ sub y* ]))

      rds : ∀ {X} (i : X ∈ Γ) {h v ys v* ys*} → Live (maps env) ρ N i h → z ≡ h ⊕ˡ (sub v ∷ ys)
          → z* ≡ ψ (maps env i N) h ⊕ˡ (sub v* ∷ ys*) → Seen N asRow v v*
      rds i {h} {v} {ys} {v*} {ys*} l e e* = mkSeen go
        where
          go : ∀ {j} → LiveS N j → ∀ y y* → Fair₀ N (j ⊕ [ sub y ]) (ψσ N j ⊕ [ sub y* ]) asRow v v*
          go {j} lj y y* with ⊑? z j
          ... | no nz = fair-read (bel lj nz y y*) i {h} {v} {ys} {v*} {ys*} l e e*
          ... | yes zj@(us , eqj) with live-row lj
          ...   | (_ , x , un , nl) with BdFair.over bf (_ , x , un , nl) zj
          ...     | us* , eqφ =
            own-reader N x un nl i {h} {v} {ys ++ us} {v*} {(ys* ++ us*) ++ zs N j} [] l
              (trans eqj (trans (⊕-ˡ z us) (lane-dn {z} {h} {v} {ys} us e)))
              (lane-dn {Rel.φ RS N j} {ψ (maps env i N) h} {v*} {ys* ++ us*} (zs N j) (trans eqφ (trans (⊕-ˡ z* us*) (lane-dn {z*} {ψ (maps env i N) h} {v*} {ys*} us* e*)))) y y*

      mks : Makers N z z*
      mks {r = r} {r*} e e* = mkSeen go
        where
          go : ∀ {j} → LiveS N j → ∀ y y* → Fair₀ N (j ⊕ [ sub y ]) (ψσ N j ⊕ [ sub y* ]) asRoot r r*
          go {j} lj y y* with ⊑? z j
          ... | no nz = fair-root (bel lj nz y y*) e e*
          ... | yes zj@(us , eqj) with live-row lj
          ...   | (_ , x , un , nl) with BdFair.over bf (_ , x , un , nl) zj
          ...     | us* , eqφ = own-make N x un nl (trans (cong instantOf eqj) (trans (inst-⊕ z us) e))
            (trans (inst-ˡ (Rel.φ RS N j) (zs N j)) (trans (cong instantOf eqφ) (trans (inst-⊕ z* us*) e*))) y y*

  ----------------------------------------------------------------------
  -- The source's parts seen from a pair, down the annotation

  SParts : ℕ → Pos → Pos → (Pos → Set) → Set₁
  SParts N w w* K = Parts (maps env) ρ RS N w w* K

  row₀ : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w* K} → SParts N w w* K → ∀ {j e} → σc N j e → Unpinned e → ¬ Rel.Late RS N j → K j → ∀ ws ws*
       → Fair₀ N w w* asRow (j ⊕ˡ ws) (φσ N j ⊕ˡ ws*)
  row₀ N {w} {w*} PS {j} x un nl kj ws ws* = subst (Fair₀ N w w* asRow (j ⊕ˡ ws)) (⊕ˡ-++ (Rel.φ RS N j) (zs N j) ws*) (proj₁ PS ws (zs N j ++ ws*) x un nl kj)

  row₁ : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w* K} → SParts N w w* K → ∀ {j e c} → σc N j e → Unpinned e → ¬ Rel.Late RS N j → K j → ∀ ws ws*
       → Fair₁ N w w* asRow (j ⊕ˡ (ix c ∷ ws)) (φσ N j ⊕ˡ (ix c ∷ ws*))
  row₁ N PS {c = c} x un nl kj ws ws* = row-up N x un nl ws ws* (row₀ N PS x un nl kj (ix c ∷ ws) (ix c ∷ ws*))

  put₀ : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w* K} → SParts N w w* K → ∀ {j l₀} → Pσ N j l₀ → K j → ∀ ws ws*
       → Fair₀ N w w* asPut (j ⊕ˡ ws) (l₀ ⊕ˡ ws*)
  put₀ N PS (inj₁ (refl , (_ , x , un , nl))) kj ws ws* = fair-tf (row₀ N PS x un nl kj ws ws*)
  put₀ N {w} {w*} PS {j} (inj₂ (inj₁ (x , _ , l , (pl , _) , _ , refl))) kj ws ws* =
    subst (Fair₀ N w w* asPut (j ⊕ˡ ws)) (⊕ˡ-++ l (zs* N l) ws*) (proj₂ PS ws (zs* N l ++ ws*) x pl kj)
  put₀ N PS (inj₂ (inj₂ (_ , x , _ , _ , pl , _ , refl))) kj ws ws* = proj₂ PS ws (ix 0 ∷ ws*) x pl kj

  put₁ : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w* K} → SParts N w w* K → ∀ {j l₀ c} → Pσ N j l₀ → K j → ∀ ws ws*
       → Fair₁ N w w* asPut (j ⊕ˡ (ix c ∷ ws)) (l₀ ⊕ˡ (ix c ∷ ws*))
  put₁ N PS (inj₁ (refl , (_ , x , un , nl))) kj ws ws* = fair-tf (row₁ N PS x un nl kj ws ws*)
  put₁ N {w} {w*} PS {j} {c = c} (inj₂ (inj₁ (x , lt , l , (pl , _) , _ , refl))) kj ws ws* =
    subst (Fair₁ N w w* asPut (j ⊕ˡ (ix c ∷ ws))) (⊕ˡ-++ l (zs* N l) (ix c ∷ ws*))
      (put-up N x pl (late-dead lt) (ix c ∷ ws) (zs* N l ++ (ix c ∷ ws*)) (proj₂ PS (ix c ∷ ws) (zs* N l ++ (ix c ∷ ws*)) x pl kj))
  put₁ N PS {c = c} (inj₂ (inj₂ (_ , x , _ , _ , pl , _ , refl))) kj ws ws* =
    put-up N x pl (pin-dead x) (ix c ∷ ws) (ix 0 ∷ ix c ∷ ws*) (proj₂ PS (ix c ∷ ws) (ix 0 ∷ ix c ∷ ws*) x pl kj)

  -- The source's parts, seen from the body's subscription.
  from-body : ∀ N ⦃ _ : OkAt Sp N ⦄ → SParts N A0 A0* (λ _ → ⊤)
  from-body N = RestAt.fair-apart RR N (ct-body-src-good N)

  ----------------------------------------------------------------------
  -- The body's rows and placements cut a source boundary pair alike

  -- A mark lies under its boundary.
  mark-under : ∀ {N z} → Mark (Rel.Bd RS N) z → Σ Pos λ b₁ → Σ Tag λ g → Rel.Bd RS N b₁ g × z ⊑ b₁
  mark-under (b₁ , g , bd , inj₁ refl) = b₁ , g , bd , ⊑-refl b₁
  mark-under (b₁ , _ , bd , inj₂ refl) = b₁ , _ , bd , Cuts.Bounded.held-under (Rel.bounded RS) bd

  -- Seen from the body's subscription.
  src-seen : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → SrcX N z z* → Fair₁ N A0 A0* asRow z z*
  src-seen N (mkSrcX _ bf) = bd-up N bf (BdFair.apart bf (ct-body-src-good N))

  -- A BODY ROW UNDER A SOURCE MARK lies in a hot row's lane, the hot row
  -- under the mark: the mark is in no world of the body's, nor over it.
  mark-hot : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (Rel.Bd RS N) z → SrcX N z z* → ∀ {k e} → βc N k e → z ⊑ k
           → Σ Set λ X → Σ (X ∈ A ∷ Γ) λ i → Σ Pos λ h → Σ (Ev X) λ e′ → Σ Pos λ v → Σ (List Label) λ ys
           → Rows (lookup (ρ′ N) i) h e′ × z ⊑ h × k ≡ h ⊕ˡ (sub v ∷ ys)
  mark-hot N {z} {z*} m sX {k} x zk with under-w (inW (InvAt.world (tab-at n b uρ′ D′ body-ad N) x)) zk
  ... | inj₁ fk with fair-ord (src-seen N sX) | ⊑-cmp zk fk
  ...   | (_ , _ , zf , _) | inj₁ u = ⊥-elim (zf u)
  ...   | (_ , _ , _ , fz , _) | inj₂ u = ⊥-elim (fz u)
  mark-hot N {z} {z*} m sX {k} x zk | inj₂ (inj₁ w) with mark-under {N} {z} m
  ... | b₁ , g , bd , zb = ⊥-elim (reader-lead D′ body-ad (here refl) {N} {b₁} {g} (subst (λ B₁ → B₁ N b₁ g) (sym hD-bd) (SameBd.to (Out.bd-pin Rs) bd)) {N} {z} w zb)
  mark-hot N {z} {z*} m sX {k} x zk | inj₂ (inj₂ (h , v , hh , zh , us , eq)) with dlist D′ {N} hh
  ... | X , i , e′ , r = X , i , h , e′ , v , us , r , zh , trans eq (⊕-ˡ (h ⊕ [ sub v ]) us)

  -- A LIVE HOT ROW UNDER A SOURCE MARK: its image under the mark's.
  hot-over : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → SrcX N z z* → ∀ {X} (i : X ∈ A ∷ Γ) {h} → Live (Ψ′ Rs) ρ′ N i h → z ⊑ h → z* ⊑ ψ (Ψ′ Rs i N) h
  hot-over N (mkSrcX _ bf) (here refl) {h} l zh = ⊑-trans (BdFair.over bf (live-row l) zh) (⊑-⊕ˡ (Rel.φ RS N h) (zs N h))
  hot-over N (mkSrcX _ bf) (there i) l zh = BdFair.hots bf i l zh

  -- So a live body row under the mark is imaged under the mark's image.
  body-over : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (Rel.Bd RS N) z → SrcX N z z* → ∀ {k e} → βc N k e → Unpinned e → ¬ Rel.Late Rb N k → z ⊑ k → z* ⊑ Rel.φ Rb N k
  body-over N {z} {z*} m sX x un nl zk with mark-hot N {z} {z*} m sX x zk
  ... | _ , i , h , _ , v , ys , r , zh , eq with RestAt.lanes RB N x un nl i {h} {_} {v} {ys} r eq
  ...   | l , u = ⊑-trans (hot-over N {z} {z*} sX i l zh) u

  ct-body-src : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → SrcX N z z* → Btw (Own (βc N) (Rel.Late Rb N)) (Rel.φ Rb N) z z*
  ct-body-src {N} {z} {z*} m _ sX {k} (_ , x , un , nl) with ⊑? z k
  ... | no nz  = let (o , _) = twin-sym (RestAt.twin RB N (src-seen N sX) (inj₁ nz) x un nl) in Equivalence.to o , Equivalence.from o
  ... | yes zk = (λ lt → ⊥-elim (≺-irrefl {k} (≺-≼-≺ {k} {z} {k} lt (⊑-≼ zk))))
               , (λ lt → ⊥-elim (≺-irrefl {Rel.φ Rb N k} (≺-≼-≺ {Rel.φ Rb N k} {z*} {Rel.φ Rb N k} lt (⊑-≼ (body-over N {z} {z*} m sX x un nl zk)))))

  ct-body-src-put : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → SrcX N z z* → PB (OwnPut (βc N) (Rel.Put Rb N)) z z*
  ct-body-src-put {N} {z} {z*} m _ sX {k} ((_ , x) , pl) lt =
    Equivalence.to (proj₁ (RestAt.put-ahead RB N (src-seen N sX) (λ zk → ≺-irrefl {k} (≺-≼-≺ {k} {z} {k} lt (⊑-≼ zk))) x pl)) lt

  -- Where a late hot row under the mark is put: not before the mark's
  -- image, as the mark's partner orders the source's and the scope's.
  hot-put-over : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → SrcX N z z* → CP.IS.PutAfter N z z* → ∀ {X} (i : X ∈ A ∷ Γ) {h e l₀} → Rows (lookup (ρ′ N) i) h e
               → late (Ψ′ Rs i N) h → π (Ψ′ Rs i N) h l₀ → z ⊑ h → ¬ l₀ ≺ z*
  hot-put-over N {z} sX pa (here refl) {h} r lt pt zh lz =
    ≺-irrefl {h} (≺-≼-≺ {h} {z} {h} (pa (inj₁ ((skip , x) , inj₂ (inj₁ (x , lt , pt)))) lz) (⊑-≼ zh))
    where
      x : σc N h skip
      x = subst (σc N h) (proj₁ (Corr.late-put (Rel.corr RS N) lt (src-row N r))) (src-row N r)
  hot-put-over N {z} {z*} (mkSrcX ec _) _ (there i) {h} r _ pt zh lz = ≺-irrefl {h} (≺-≼-≺ {h} {z} {h} (env-cut-put (maps env) ρ N ec i r pt lz) (⊑-≼ zh))

  ct-body-src-put← : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → SrcX N z z* → CP.IS.PutAfter N z z*
                   → PA (OwnPut (βc N) (Rel.Put Rb N)) z z*
  ct-body-src-put← {N} {z} {z*} m _ sX pa {k} {l} ((_ , x) , pl) lt with ⊑? z k
  ... | no nz  = Equivalence.from (proj₁ (RestAt.put-ahead RB N (src-seen N sX) nz x pl)) lt
  ... | yes zk with mark-hot N {z} {z*} m sX x zk
  ...   | _ , i , h , _ , v , ys , r , zh , eq with RestAt.put-lanes RB N x pl i {h} {_} {v} {ys} r eq
  ...     | inj₁ (lv , u) = ⊥-elim (≺-irrefl {l} (≺-≼-≺ {l} {z*} {l} lt (⊑-≼ (⊑-trans (hot-over N {z} {z*} sX i lv zh) u))))
  ...     | inj₂ (lat , l₀ , pt , u) = ⊥-elim (hot-put-over N {z} {z*} sX pa i r lat pt zh (≼-≺-≺ {l₀} {l} {z*} (⊑-≼ u) lt))

  ----------------------------------------------------------------------
  -- The body's partners cut the source's pins alike

  pin-orders : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → (∀ {k e} → σc N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ z)
             → BdFair (Ψ′ Rs) ρ′ N A0 A0* (βc N) (Rel.φ Rb N) (Rel.Late Rb N) z z* → PB (PinPut N) z z* × PA (PinPut N) z z*
  pin-orders N {z} {z*} gap bf = (λ {k} {l} pp lt → let (o , _) = ord pp in ≺-trans {l} {l ⊕ [ ix 0 ]} {z*} (≺-ext l []) (Equivalence.to o (ix0-first {k} {z} lt (gap (proj₁ (proj₂ pp))))))
                               , (λ {k} {l} pp lt → let (o , nz , _) = ord pp in ≺-trans {k} {k ⊕ [ ix 0 ]} {z} (≺-ext k []) (Equivalence.from o (ix0-first {l} {z*} lt nz)))
    where
      ord : ∀ {k l} → PinPut N k l → Ahead (k ⊕ [ ix 0 ]) (l ⊕ [ ix 0 ]) z z*
      ord (r , x , pσ) = BdFair.ords bf (put₁ N (from-body N) pσ tt [] []) (inj₁ (gap x))

  ct-body-pins : ∀ N ⦃ _ : OkAt Sp N ⦄ → CP.IB.BCorrX N (BodyX N)
  ct-body-pins N = record
    { to   = λ bd → let (b* , g* , bd* , btw , pa , x , tg) = Inter.BCorrX.to C bd in b* , g* , bd* , btw , pa , bodyX (gap-b bd) x , tagTo bd tg
    ; from = λ bd* → let (b₁ , g , bd , btw , pb , x , tg) = Inter.BCorrX.from C bd* in b₁ , g , bd , btw , pb , bodyX (gap-b bd) x , tagFrom bd tg }
    where
      C = RestAt.bcorr-env RB N
      module IB = CP.IB N

      X₀ : Pos → Pos → Set₁
      X₀ z z* = EnvCut (Ψ′ Rs) ρ′ N z z* × BdFair (Ψ′ Rs) ρ′ N A0 A0* (βc N) (Rel.φ Rb N) (Rel.Late Rb N) z z*

      gap-b : ∀ {b₁ g} → Rel.Bd Rb N b₁ g → ∀ {k e} → σc N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ b₁
      gap-b bd x = ct-gap-bs bd x

      bodyX : ∀ {z z*} → (∀ {k e} → σc N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ z) → X₀ z z* → BodyX N z z*
      bodyX {z} {z*} gap (ec , bf) = mkBodyX ec bf (proj₁ (pin-orders N {z} {z*} gap bf)) (proj₂ (pin-orders N {z} {z*} gap bf))

      gap-q : ∀ {b₁ q} → Rel.Bd Rb N b₁ (held q) → ∀ {k e} → σc N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ q
      gap-q bd x le = ct-gap-bs bd x (⊑-trans le (Cuts.Bounded.held-under (Rel.bounded Rb) bd))

      tagTo : ∀ {b₁ g g*} → Rel.Bd Rb N b₁ g → IB.TagToX X₀ g g* → IB.TagToX (BodyX N) g g*
      tagTo _  IB.plain-free        = IB.plain-free
      tagTo bd (IB.both-held btw x) = IB.both-held btw (bodyX (gap-q bd) x)

      tagFrom : ∀ {b₁ g g*} → Rel.Bd Rb N b₁ g → IB.TagFromX X₀ g g* → IB.TagFromX (BodyX N) g g*
      tagFrom _  IB.elab-free         = IB.elab-free
      tagFrom bd (IB.both-held btw x) = IB.both-held btw (bodyX (gap-q bd) x)

  ----------------------------------------------------------------------
  -- The body's rows against the source's pins

  -- An elaborated body row leads no annotated source row's first child.
  ct-apart-bs* : ∀ {N y e k e₀} → βc* N y e → σc* N k e₀ → ¬ y ⊑ (k ⊕ [ ix 0 ]) × ¬ (k ⊕ [ ix 0 ]) ⊑ y
  ct-apart-bs* = conn-apart ρ* uρ* (lw* env) n (annotate (elab ρι s)) (elab (ext ρι) b) p* a* hD* uρ*′ body-ad* hD*-row

  -- A body row where a source pin is put: ordered as its image is.
  pin-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e j q l} → βc N k e → Unpinned e → ¬ Rel.Late Rb N k → σc N j (pin q) → Rel.Put RS N j l
          → Ahead (j ⊕ [ ix 0 ]) (l ⊕ [ ix 0 ]) k (Rel.φ Rb N k)
  pin-put N {j = j} {l = l} xb un nl x pl =
    RestAt.twin RB N (put-up N x pl (pin-dead x) [ ix 0 ] [ ix 0 ] (proj₂ (from-body N) [ ix 0 ] [ ix 0 ] x pl tt)) (inj₁ (proj₂ (ct-apart-bs xb x))) xb un nl

  -- So where the pin is put before the image, the pin lies before the row.
  pin-before-body : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e j q l} → βc N k e → Unpinned e → ¬ Rel.Late Rb N k → σc N j (pin q) → Rel.Put RS N j l
                  → l ≺ Rel.φ Rb N k → j ≺ k
  pin-before-body N {k} {j = j} {l = l} xb un nl x pl lt =
    let (o , nlk , _) = pin-put N xb un nl x pl
    in ≺-trans {j} {j ⊕ [ ix 0 ]} {k} (≺-ext j []) (Equivalence.from o (ix0-first {l} {Rel.φ Rb N k} lt nlk))

  -- A BODY ROW IMAGED BEFORE AN ELABORATED PIN'S CONNECT LIES BEFORE THE
  -- PIN'S OWN.
  pin-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e j q l q*} → βc N k e → Unpinned e → ¬ Rel.Late Rb N k → σc N j (pin q) → Rel.Put RS N j l → σe N l (pin q*)
           → Rel.φ Rb N k ≺ q* → k ≺ q
  pin-past N {k} {j = j} {q} {l} {q*} xb un nl x pl y lt with ≼-or-≻ q k
  ... | inj₂ kq = kq
  ... | inj₁ qk = ⊥-elim (in-lane (conn-through ρ uρ (lw env) n s b p a hD uρ′ body-ad hD-row (proj₁ (InvAt.pinned (tab-at n s uρ (lw env) (admits-step (lw env) a) N) x)) xb qk′))
    where
      -- the row lies before where the pin is, so under its connect
      kj : k ≺ (j ⊕ [ ix 0 ])
      kj = let (o , nlk , _ , njk) = pin-put N xb un nl x pl
               lk′ = ≺-≼-≺ {Rel.φ Rb N k} {q*} {l ⊕ [ ix 0 ]} lt (⊑-≼ (⊑-trans (inside-⊑ q* l (Rel.pin-in* RS y)) (⊑-snoc⁺ l)))
           in other {j ⊕ [ ix 0 ]} {k} (proj₂ (ct-apart-bs xb x)) (λ jk → ≺-absurd {Rel.φ Rb N k} {l ⊕ [ ix 0 ]} lk′ (Equivalence.to o jk))

      qk′ : q ⊑ k
      qk′ = sub-between {q} {j ⊕ [ ix 0 ]} {k} (⊑-trans (inside-⊑ q j (Rel.pin-in RS x)) (⊑-snoc⁺ j)) qk (≺→≼ {k} {j ⊕ [ ix 0 ]} kj)

      in-lane : ¬ (Σ Pos λ h → Σ Pos λ v → Σ (Ev A) λ e₀ → Rows (hotOf (σ N)) h e₀ × q ⊑ h × (h ⊕ [ sub v ]) ⊑ k)
      in-lane (h , v , _ , r , qh , ys , eq) with RestAt.lanes RB N xb un nl (here refl) {h} {_} {v} {ys} r (trans eq (⊕-ˡ (h ⊕ [ sub v ]) ys))
      ... | lv , u with live-row lv
      ...   | (_ , xh , unh , nlh) = ≺-irrefl {h} (≺-≼-≺ {h} {q} {h}
                (RestAt.pin-own RR N xh unh nlh x pl y (≼-≺-≺ {Rel.φ RS N h} {Rel.φ Rb N k} {q*} (⊑-≼ (⊑-trans (⊑-⊕ˡ (Rel.φ RS N h) (zs N h)) u)) lt)) (⊑-≼ qh))

  -- THE BODY IS ALIVE AT AN ELABORATED PIN'S CONNECT where it is at the
  -- pin's own: no elaborated end falls before it.
  pin-alive : ∀ N ⦃ _ : OkAt Sp N ⦄ {j q l q*} → σc N j (pin q) → Rel.Put RS N j l → σe N l (pin q*) → CB.Al N q → CB*.Al N q*
  pin-alive N {j} {q} {l} {q*} x pl y al₀ {c*} yc with ct-end← yc
  ... | c , xc , nl , refl with ≼-or-≻ (Rel.φ Rb N c) q*
  ...   | inj₂ lt = lt
  ...   | inj₁ le with ≼-split {Rel.φ Rb N c} {q*} le
  ...     | inj₁ lt = ⊥-elim (≺-absurd {q} {c} (al₀ xc) (pin-past N xc tt nl x pl y lt))
  ...     | inj₂ eq = ⊥-elim (proj₁ (ct-apart-bs* yc (proj₂ (pin-echo y)))
                        (subst (_⊑ (l ⊕ [ ix 0 ] ⊕ [ ix 0 ])) (sym eq) (⊑-trans (inside-⊑ q* l (Rel.pin-in* RS y)) (⊑-trans (⊑-snoc⁺ l) (⊑-snoc⁺ (l ⊕ [ ix 0 ]))))))
