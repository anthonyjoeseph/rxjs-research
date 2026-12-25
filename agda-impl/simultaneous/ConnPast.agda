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
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence; mk⇔; _⇔_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; subst; subst₂; sym)
open import Relation.Nullary using (¬_; yes; no)

open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; cascade; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; Unpinned; skip; pin; _≺_)
open import denotation.Laws.Modulus using (≺-ext; ≺-≼-≺; ≺-trans; ≼-≺-≺; ≺-irrefl; ≺-absurd; ≼-or-≻; ≼-split; ≺→≼)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼; ⊑-trans; ⊑-snoc⁺; inside-⊑; InvAt)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.TableCorr using (Rel; module Rel; OkAt; off*-mark)
open import simultaneous.TableKit using (Rows)
open import simultaneous.Horizon using (held; sub-between; module Cuts)
open import simultaneous.TreeBounded using (conn-through; conn-apart)
open import simultaneous.HorizonConn using (Mark)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut; Btw; PB; PA; ix0-first)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TablePos using (asRow; asPut; asRoot; inst-ˡ; ψ; Tab*; Order; Ahead; _⊕ˡ_; ⊕ˡ-++; ⊕-ˡ; ⊑-⊕ˡ; lane-inj; other)
open import simultaneous.TableDen using (admits-step; row-free; tab-at)
open import simultaneous.TableFair using (EnvCut; BdFair; Fair; Meet; Seated; Parts; Live; fair-ord; fair-read; fair-root; fair-tf; roots)
open import simultaneous.TableEnv using (RestAt; Out; EnvTo; EnvFrom; World; cut-to; cut-from; maps; lw; lw*; own-lane)
open import simultaneous.TableHot using (annZs; reader*; module ConnEnv)
open import simultaneous.PosDown using (bh-btw; ext⇔; lane-dn; lane-or-over; ix-lane)
open import simultaneous.ConnCx using (ConnCx; module ConnCx)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnFair using (module ConnFair)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (elab; annotate)

module ConnPas {Γ A B} (cx : ConnCx Γ A B) where

  open ConnCx cx

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open Conn n s b ρ uρ ρι ρ* uρ* env p p* a a* using (module ConnTab)
  open ConnTab Rs Ob al lk
  open ConnFair n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk using (A0; A0*; A1; A1*; LiveS; zs; ez; ψσ; Seen; mkSeen; Makers; extend; ct-body-src-good; bd-up; SrcCuts; src-cuts-old; src-cuts-own)

  -- The children's order facts.
  RB = Out.rest Ob
  RR = Out.rest Rs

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
  ... | w* , us , e₀ , G =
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
      ords : ∀ {j′} → LiveS N j′ → ∀ y y* → Order asRow (j ⊕ˡ (ix c ∷ ws)) (ψσ N j ⊕ˡ (ix c ∷ ws*)) (j′ ⊕ [ sub y ]) (ψσ N j′ ⊕ [ sub y* ])
      ords {j′} l y y* with j ≟ᵖ j′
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
  put-up N x pl ne ws ws* F = extend N F (λ lv y y* → fair-ord (below-put N x pl lv (ne lv) y y* ws ws*))
    (λ i {h} {v} {ys} {v*} {ys*} l e e* → mkSeen λ lv y y* → fair-read (below-put N x pl lv (ne lv) y y* ws ws*) i {h} {v} {ys} {v*} {ys*} l e e*)
    (λ e e* → mkSeen λ lv y y* → fair-root (below-put N x pl lv (ne lv) y y* ws ws*) e e*)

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

  -- Seen from the body's subscription.
  src-seen : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → SrcX N z z* → Fair₁ N A0 A0* asRoot z z*
  src-seen N (mkSrcX _ bf) = bd-up N (BdFair.below bf) (BdFair.apart bf (ct-body-src-good N))

  -- THE BODY'S SCOPE CUT ONE WAY, from the source's rows and placements
  -- cut so and the rest of the scope.
  hot-to : ∀ N {z z*} → (∀ {k} → Own (σc N) (Rel.Late RS N) k → k ≺ z → Rel.φ RS N k ≺ z* × ¬ Rel.φ RS N k ⊑ z*)
         → (∀ {k e l e′} → σc N k e → Rel.Put RS N k l → σe N l e′ → k ≺ z → l ≺ z* × ¬ l ⊑ z*)
         → EnvTo (maps env) ρ N z z* → EnvTo (Ψ′ Rs) ρ′ N z z*
  hot-to N f g ec =
    ( (λ {k} o lt → let (a₁ , off) = f (live-row o) lt in proj₁ (ext⇔ (zs N k) off) a₁)
    , (λ { ((_ , r) , (l , (pl , _ , y) , _ , refl)) lt → let (a₁ , off) = g (src-row N r) pl y lt in proj₁ (ext⇔ (zs* N l) off) a₁ }) )
    , ec

  hot-from : ∀ N {X z z*} → (∀ {k} → Own (σc N) (Rel.Late RS N) k → Rel.φ RS N k ≺ z* → k ≺ z)
           → (∀ {k e l e′} → σc N k e → Rel.Put RS N k l → σe N l e′ → l ≺ z* → k ≺ z ⊎ X)
           → EnvFrom X (maps env) ρ N z z* → EnvFrom X (Ψ′ Rs) ρ′ N z z*
  hot-from N {_} {z} {z*} f g ec =
    ( (λ {k} o lt → f (live-row o) (≼-≺-≺ {Rel.φ RS N k} {ψσ N k} {z*} (⊑-≼ (⊑-⊕ˡ (Rel.φ RS N k) (zs N k))) lt))
    , (λ { ((_ , r) , (l , (pl , _ , y) , _ , refl)) lt → g (src-row N r) pl y (≼-≺-≺ {l} {l ⊕ˡ zs* N l} {z*} (⊑-≼ (⊑-⊕ˡ l (zs* N l))) lt) }) )
    , ec

  ct-body-src : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → SrcX N z z* → Btw (Own (βc N) (Rel.Late Rb N)) (Rel.φ Rb N) z z*
  ct-body-src {N} _ _ sX (_ , x , un , nl) = bh-btw (RestAt.twin RB N (src-seen N sX) x un nl)

  ct-body-src-put : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → SrcX N z z* → SE.SrcSees N z z*
                  → PB (OwnPut (βc N) (Rel.Put Rb N)) z z*
  ct-body-src-put {N} _ _ sX@(mkSrcX ec _) (m , btw , pb , _) ((_ , x) , pl) lt =
    proj₁ (RestAt.put-to RB N
      (hot-to N (λ o h → proj₁ (btw o) h , off*-mark RS o m) (λ y pt y* h → pb ((_ , y) , pt) h , src-row-off y* m) (cut-to (maps env) ρ N ec))
      (src-seen N sX) x pl lt)

  -- The body reaches no mark of the source's.
  unreached : ∀ {N z} → Mark (Rel.Bd RS N) z → ¬ World ρ′ N A0 z
  unreached {z = z} (_ , _ , bd , inj₁ refl) w = ct-gap-at bd w (⊑-refl z)
  unreached (_ , _ , bd , inj₂ refl) w = ct-gap-at bd w (Cuts.Bounded.held-under (Rel.bounded RS) bd)

  ct-body-src-put← : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → SrcX N z z* → SE.SrcSees N z z*
                   → PA (OwnPut (βc N) (Rel.Put Rb N)) z z*
  ct-body-src-put← {N} {z} mk _ sX@(mkSrcX ec _) (_ , btw , _ , pa) ((_ , x) , pl) lt =
    [ (λ h → h) , ⊥-elim ]′ (RestAt.put-from RB N (unreached mk)
      (hot-from N (λ o → proj₂ (btw o)) (λ y pt _ h → inj₁ (pa ((_ , y) , pt) h)) (cut-from (maps env) ρ N ec)) (src-seen N sX) x pl lt)

  ----------------------------------------------------------------------
  -- The body's partners cut the source's pins alike

  -- A hang cutting the source's rows and puts cuts its pins' echoes.
  hung-pin : ∀ N {k l z z*} → SrcCuts N z z* → PinPut N k l → (k ⊕ [ ix 0 ]) ≺ z ⇔ (l ⊕ [ ix 0 ]) ≺ z*
  hung-pin N _ (r , x , inj₁ (_ , (_ , x′ , un , _))) = ⊥-elim (subst Unpinned (Rel.func RS x′ x) un)
  hung-pin N _ (r , x , inj₂ (inj₁ (x′ , _))) = ⊥-elim (skip-pin (Rel.func RS x′ x))
    where
      skip-pin : ∀ {q} → ¬ skip ≡ pin q
      skip-pin ()
  hung-pin N {k} {z = z} {z*} (_ , g , gap) (r , x , inj₂ (inj₂ (_ , _ , l₀ , _ , pl , y , refl))) = mk⇔
    (λ lt → let (a₁ , off) = proj₁ (g x pl y) (≺-trans {k} {k ⊕ [ ix 0 ]} {z} (≺-ext k []) lt) in proj₁ (ext⇔ {l₀} {z*} (ix 0 ∷ ix 0 ∷ []) off) a₁)
    (λ lt → proj₁ (ext⇔ {k} {z} [ ix 0 ] (gap x)) (proj₂ (g x pl y) (≼-≺-≺ {l₀} {l₀ ⊕ˡ (ix 0 ∷ ix 0 ∷ [])} {z*} (⊑-≼ (⊑-⊕ˡ l₀ (ix 0 ∷ ix 0 ∷ []))) lt)))

  pin-orders : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → (∀ {k e} → σc N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ z) → (∀ {k l} → PinPut N k l → ¬ (l ⊕ [ ix 0 ]) ⊑ z*)
             → BdFair (Ψ′ Rs) ρ′ N A0 A0* (βc N) (Rel.φ Rb N) (Rel.Late Rb N) z z* → PB (PinPut N) z z* × PA (PinPut N) z z*
  pin-orders N {z} {z*} gap gap* bf = (λ {k} {l} pp lt → let o = ord pp in ≺-trans {l} {l ⊕ [ ix 0 ]} {z*} (≺-ext l []) (Equivalence.to o (ix0-first {k} {z} lt (gap (proj₁ (proj₂ pp))))))
                               , (λ {k} {l} pp lt → let o = ord pp in ≺-trans {k} {k ⊕ [ ix 0 ]} {z} (≺-ext k []) (Equivalence.from o (ix0-first {l} {z*} lt (gap* pp))))
    where
      ord : ∀ {k l} → PinPut N k l → Meet asPut (k ⊕ [ ix 0 ]) (l ⊕ [ ix 0 ]) z z*
      ord pp@(r , x , pσ) = BdFair.ords bf (put₁ N (from-body N) pσ tt [] []) λ { (here refl) H → hung-pin N (src-cuts-own N H) pp ; (there i) h → hung-pin N (src-cuts-old N i h) pp }

  ct-body-pins : ∀ N ⦃ _ : OkAt Sp N ⦄ → CP.IB.BCorrX N (BodyX N)
  ct-body-pins N = record
    { to   = λ bd → let (b* , g* , bd* , btw , pa , x , tg) = Inter.BCorrX.to C bd in b* , g* , bd* , btw , pa , bodyX (gap-b bd) (gap-b* bd*) x , tagTo bd bd* tg
    ; from = λ bd* → let (b₁ , g , bd , btw , pb , x , tg) = Inter.BCorrX.from C bd* in b₁ , g , bd , btw , pb , bodyX (gap-b bd) (gap-b* bd*) x , tagFrom bd bd* tg }
    where
      C = RestAt.bcorr-env RB N
      module IB = CP.IB N

      X₀ : Pos → Pos → Set₁
      X₀ z z* = EnvCut (Ψ′ Rs) ρ′ N z z* × BdFair (Ψ′ Rs) ρ′ N A0 A0* (βc N) (Rel.φ Rb N) (Rel.Late Rb N) z z*

      gap-b : ∀ {b₁ g} → Rel.Bd Rb N b₁ g → ∀ {k e} → σc N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ b₁
      gap-b bd x = ct-gap-bs bd x

      gap-b* : ∀ {b* g} → Rel.Bd* Rb N b* g → ∀ {k l} → PinPut N k l → ¬ (l ⊕ [ ix 0 ]) ⊑ b*
      gap-b* bd (_ , x , pσ) = ct-src-put-body x pσ bd

      bodyX : ∀ {z z*} → (∀ {k e} → σc N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ z) → (∀ {k l} → PinPut N k l → ¬ (l ⊕ [ ix 0 ]) ⊑ z*) → X₀ z z* → BodyX N z z*
      bodyX {z} {z*} gap gap* (ec , bf) = let (pb , pa) = pin-orders N {z} {z*} gap gap* bf in mkBodyX ec bf pb pa

      gap-q : ∀ {b₁ q} → Rel.Bd Rb N b₁ (held q) → ∀ {k e} → σc N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ q
      gap-q bd x le = ct-gap-bs bd x (⊑-trans le (Cuts.Bounded.held-under (Rel.bounded Rb) bd))

      gap-q* : ∀ {b* q} → Rel.Bd* Rb N b* (held q) → ∀ {k l} → PinPut N k l → ¬ (l ⊕ [ ix 0 ]) ⊑ q
      gap-q* bd pp le = gap-b* bd pp (⊑-trans le (Cuts.Bounded.held-under (Rel.bounded* Rb) bd))

      tagTo : ∀ {b₁ b* g g*} → Rel.Bd Rb N b₁ g → Rel.Bd* Rb N b* g* → IB.TagToX X₀ g g* → IB.TagToX (BodyX N) g g*
      tagTo _  _   IB.plain-free        = IB.plain-free
      tagTo bd bd* (IB.both-held btw pw x) = IB.both-held btw pw (bodyX (gap-q bd) (gap-q* bd*) x)

      tagFrom : ∀ {b₁ b* g g*} → Rel.Bd Rb N b₁ g → Rel.Bd* Rb N b* g* → IB.TagFromX X₀ g g* → IB.TagFromX (BodyX N) g g*
      tagFrom _  _   IB.elab-free         = IB.elab-free
      tagFrom bd bd* (IB.both-held btw pw x) = IB.both-held btw pw (bodyX (gap-q bd) (gap-q* bd*) x)

  ----------------------------------------------------------------------
  -- The body's rows against the source's pins

  -- An elaborated body row leads no annotated source row's first child.
  ct-apart-bs* : ∀ {N y e k e₀} → βc* N y e → σc* N k e₀ → ¬ y ⊑ (k ⊕ [ ix 0 ]) × ¬ (k ⊕ [ ix 0 ]) ⊑ y
  ct-apart-bs* = conn-apart ρ* uρ* (lw* env) n (annotate (elab ρι s)) (elab (ext ρι) b) p* a* hD* uρ*′ body-ad* hD*-row

  -- A body row where a source pin is put: ordered as its image is.
  pin-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e j q l} → βc N k e → Unpinned e → ¬ Rel.Late Rb N k → σc N j (pin q) → Rel.Put RS N j l
          → Ahead (j ⊕ [ ix 0 ]) (l ⊕ [ ix 0 ]) k (Rel.φ Rb N k)
  pin-put N {j = j} {l = l} xb un nl x pl =
    RestAt.twin RB N (put-up N x pl (pin-dead x) [ ix 0 ] [ ix 0 ] (proj₂ (from-body N) [ ix 0 ] [ ix 0 ] x pl tt)) xb un nl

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
      in-lane (h , v , _ , r , qh , ys , eq₀)
        with Seated.held (RestAt.own-seat RB N xb un nl (ix 0) [] (ix 0) []) (here refl) {h} {_} {v} {ys ++ [ ix 0 ]} [] r
               (lane-dn {k} {h} {v} {ys} [ ix 0 ] (trans eq₀ (⊕-ˡ (h ⊕ [ sub v ]) ys)))
      ... | lv with live-row lv | own-lane RB N xb un nl (here refl) {h} {v} {ys} lv (trans eq₀ (⊕-ˡ (h ⊕ [ sub v ]) ys))
      ...   | (_ , xh , unh , nlh) | v* , ys* , e* , _ = let u = subst (ψσ N h ⊑_) (sym e*) (⊑-⊕ˡ (ψσ N h) (sub v* ∷ ys*)) in ≺-irrefl {h} (≺-≼-≺ {h} {q} {h}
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
