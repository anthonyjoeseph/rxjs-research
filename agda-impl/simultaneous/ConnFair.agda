{-# OPTIONS --guardedness #-}

-- THE CONNECT'S PAIRS WITH ITS SOURCE'S HOT IN SCOPE.  The body reads
-- one hot more than the connect does, so whatever is seen without it
-- must be seen with it: a pair fair to the source is ordered against
-- each live source row by the source's own `twin`, under any labels
-- (`twin-src`), so lies in no lane of one, and its readers likewise
-- (`Seen`, `extend`, `up`).  So the body's subscription is seated, and
-- linked (`body-lk`).
module simultaneous.ConnFair where

open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool.Properties using (T-≡)
open import Data.List.Relation.Unary.All using (lookup)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; ix; sub; cascade; _⊕_; _≟ᵖ_)
open import denotation.EmissionSet using (EmissionSet; Unpinned; out; skip; pin; _≺_)
import denotation.EmissionSet as ES
open import denotation.Events using (Timeline; <ᵖ-part)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-≼; inW; module InvAt)
open import denotation.Laws.Modulus using (≼-≺-≺; ≺-≼-≺; ≺-irrefl)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Corr; module Rel)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.PosDown using (Aside; as-ext; lane-dn; lane-or-over; before-lane; ext⇔; bh-btw)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TablePos using (Ren; ψ; π; hang; Tab; Tab*; after-ok; Linked; linked-r*; inst-ˡ; ⊕ˡ-++; ⊕ˡ-⊕; Mode; asRow;
  asRead; asPut; asRoot; Order; _⊕ˡ_; ⊑-⊕ˡ; lane-inj; ord-down; linked-l; linked-r)
open import simultaneous.TableDen using (Admits; HotsLive; Maps; row-free; admits-at; admits-step; tab-at; w-mono⁼; drow)
open import simultaneous.TableFair using (LinkedOn; Live; Fair; fair; mkClears; mkLanes; clear; under; fair-dn;
  fair-to; fair-ord; fair-ext; fair-read; fair-root; Seated; seated; clears; in-lane; roots;
  fair-link; Cue; Reads; hots; lanes; over; seat-at; cued; held; seat-of; seat-dn; Good; good; there′; back; beyond; watch; wcut; Watches; EnvCut; Hid; Prior; puts;
  Abroad; mkAbroad; abroad; hangs; makers; readers)
open import simultaneous.TableEnv using (Rest; RestAt; Out; own-lane; EnvR; maps; lw; lw*; World; cut-to; cut-from; hot-at)
open import simultaneous.Hung using (hang-lead)
open import simultaneous.RowOut using (hot-gap)
open import simultaneous.HorizonCorr using (Own; Btw)
open import simultaneous.TableFlat using (module TabRows)
open import simultaneous.TableHot using (annZs; endZs; reader*; SeenBelow; SrcHang; module ConnEnv)
open import simultaneous.SibFair using (sib-fair; sib-apart)

open TabRows using (endAt)

-- An order holds the second pair over the first in no case.
ord-over : ∀ b {u u* y y*} → Order b u u* y y* → ¬ y ⊑ u
ord-over asRow  (_ , _ , _ , over , _) = over
ord-over asRead (_ , _ , _ , over , _) = over
ord-over asPut  (_ , _ , _ , over)     = over
ord-over asRoot (_ , _ , over , _)     = over

-- A shown or put row is one of its hot's.
cue-row : ∀ {Γ X} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {N} {i : X ∈ Γ} {h m} → Cue Ψ ρ N i h m → Σ _ (Rows (lookup (ρ N) i) h)
cue-row (inj₁ ((e , r , _) , _)) = e , r
cue-row (inj₂ (r , _))           = r

-- THE CONNECT'S PAIRS, from its source's record and its link.
module ConnFair {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp) (lk : LinkedOn (maps env) ρ Sp p p*) where

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*

  A0 A0* A1 A1* : Pos
  A0  = p ⊕ [ ix 0 ]
  A0* = p* ⊕ [ ix 0 ]
  A1  = p ⊕ [ ix 1 ]
  A1* = p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]

  -- A live row of the source's hot, its image there, and the labels from
  -- the source's own image to it.
  LiveS : ℕ → Pos → Set
  LiveS N j = Live (Ψ′ Rs) ρ′ N (here refl) j

  zs : ℕ → Pos → L.List Label
  zs N = annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p*

  -- What a source row's image is annotated with past its reader.
  ez : ℕ → Pos → L.List Label
  ez N j = endZs (endAt (Tab n s ρ (p ⊕ [ ix 1 ]) N) j)

  ψσ : ℕ → Pos → Pos
  ψσ N j = Rel.φ (Out.rel Rs) N j ⊕ˡ zs N j

  -- FAIR TO THE SOURCE, ORDERED AGAINST EACH OF ITS ROWS' LANES.
  twin-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u* j} → Fair (maps env) ρ N A1 A1* b u u* → LiveS N j
           → ∀ x x* → Order b u u* (j ⊕ [ sub x ]) (ψσ N j ⊕ [ sub x* ])
  twin-src N {b} {u} {u*} {j} F (e , r , un , nl) x x* =
    ord-down {b} {u} {u*} {j} {ψσ N j} [ sub x ] [ sub x* ]
      (ord-down {b} {u} {u*} {j} {Rel.φ (Out.rel Rs) N j} [] (zs N j) (RestAt.twin (Out.rest Rs) N F (src-row N r) un nl))

  -- Against each source row put and carrying no image, as the source's
  -- record orders its puts.
  src-aside : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u* h m} → Fair (maps env) ρ N A1 A1* asRow u u* → Hid (hotOf (σ N)) (srcMap Rs N) h m → Aside h m u u*
  src-aside N {u} {u*} {h} F ((_ , r) , _ , (l , (pl , _) , _ , refl)) =
    as-ext {h} {l} {u} {u*} [] (annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l) [] [] (RestAt.put-ahead (Out.rest Rs) N F (src-row N r) pl)

  -- And against each live one's image.
  own-aside : ∀ N ⦃ _ : OkAt Sp N ⦄ {j e h m} → TR (Tab n s ρ A1 N) j e → Unpinned e → ¬ Rel.Late (Out.rel Rs) N j → Hid (hotOf (σ N)) (srcMap Rs N) h m
            → Aside h m j (Rel.φ (Out.rel Rs) N j)
  own-aside N {j} {h = h} x un nl ((_ , r) , _ , (l , (pl , _) , hid , refl)) =
    as-ext {h} {l} {j} {Rel.φ (Out.rel Rs) N j} [] (annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l) [] []
      (RestAt.put-twin (Out.rest Rs) N (src-row N r) (λ (_ , r′ , un′ , nl′) → nl′ (hid r′ un′)) pl x un nl)

  -- A READER, OR WHAT MADE A ROW, ANOTHER PART'S FROM EVERY LANE of the
  -- source's hot.
  record Seen (N : ℕ) (m : Mode) (x x* : Pos) : Set₁ where
    constructor mkSeen
    field sees : ∀ {j} → LiveS N j → ∀ y y* → Fair (maps env) ρ N (j ⊕ [ sub y ]) (ψσ N j ⊕ [ sub y* ]) m x x*
  open Seen

  -- Each reader of a pair's lanes so seen, and each of its creators.
  Readers : ℕ → Pos → Pos → Set₁
  Readers N u u* = ∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live (maps env) ρ N i h → u ≡ h ⊕ˡ (sub x ∷ ys) → u* ≡ ψ (maps env i N) h ⊕ˡ (sub x* ∷ ys*) → Seen N asRead x x*

  Makers : ℕ → Pos → Pos → Set₁
  Makers N u u* = ∀ {t l r r*} → instantOf u ≡ cascade t r l → instantOf u* ≡ cascade t r* l → Seen N asRoot r r*

  seen-read : ∀ N {m x x*} → Seen N m x x* → Readers N x x*
  seen-read N S i {h} {z} {ys} {z*} {ys*} l e e* = mkSeen λ lj y y* → fair-read (sees S lj y y*) i {h} {z} {ys} {z*} {ys*} l e e*

  seen-make : ∀ N {m x x*} → Seen N m x x* → Makers N x x*
  seen-make N S e e* = mkSeen λ lj y y* → fair-root (sees S lj y y*) e e*

  -- A pair ordered against each lane of the source's hot lies in none.
  no-lane : ∀ N {b u u* j v ys} → (∀ x x* → Order b u u* (j ⊕ [ sub x ]) (ψσ N j ⊕ [ sub x* ])) → ¬ u ≡ j ⊕ˡ (sub v ∷ ys)
  no-lane N {b} {u} {u*} {j} {v} {ys} o refl = ord-over b {u} {u*} {j ⊕ [ sub v ]} {ψσ N j ⊕ [ sub v ]} (o v v) (⊑-⊕ˡ (j ⊕ [ sub v ]) ys)

  -- SEEN WITH THE SOURCE'S HOT IN SCOPE, the pair ordered against its
  -- puts and its lanes and each reader and creator seen from them.
  extend : ∀ N {f f* b u u*} → Fair (maps env) ρ N f f* b u u*
         → (b ≡ asRow → ∀ {h m} → Hid (hotOf (σ N)) (srcMap Rs N) h m → Aside h m u u*)
         → (∀ {j} → LiveS N j → ∀ x x* → Order b u u* (j ⊕ [ sub x ]) (ψσ N j ⊕ [ sub x* ]))
         → Readers N u u* → Makers N u u*
         → Fair (Ψ′ Rs) ρ′ N f f* b u u*
  extend N {f} {f*} {b} {u} {u*} (fair o td cl la rf ra) pts ords rds mks = fair o td (mkClears pt′ cl′) (mkLanes la′) rf′ ra′
    where
      pt′ : b ≡ asRow → ∀ {X} (i : X ∈ A ∷ Γ) {h m} → Hid (lookup (ρ′ N) i) (Ψ′ Rs i N) h m → Aside h m u u*
      pt′ e (here refl) = pts e
      pt′ e (there i)   = puts cl e i

      cl′ : ∀ {X} (i : X ∈ A ∷ Γ) {h} → Live (Ψ′ Rs) ρ′ N i h → (∀ v ys → ¬ u ≡ h ⊕ˡ (sub v ∷ ys))
          → ∀ x x* → Order b u u* (h ⊕ [ sub x ]) (ψ (Ψ′ Rs i N) h ⊕ [ sub x* ])
      cl′ (here refl) l _  = ords l
      cl′ (there i)   l nl = clear cl i l nl

      la′ : ∀ {X} (i : X ∈ A ∷ Γ) {h x ys} → Live (Ψ′ Rs) ρ′ N i h → u ≡ h ⊕ˡ (sub x ∷ ys)
          → Σ Pos λ x* → Σ (L.List Label) λ ys* → u* ≡ ψ (Ψ′ Rs i N) h ⊕ˡ (sub x* ∷ ys*)
      la′ (here refl) {h} {x} {ys} l e = ⊥-elim (no-lane N {b} {u} {u*} {h} {x} {ys} (ords l) e)
      la′ (there i)   {h} {x} {ys} l e = under la i {h} {x} {ys} l e

      rf′ : ∀ {X} (i : X ∈ A ∷ Γ) {h x ys x* ys*} → Live (Ψ′ Rs) ρ′ N i h → u ≡ h ⊕ˡ (sub x ∷ ys)
          → u* ≡ ψ (Ψ′ Rs i N) h ⊕ˡ (sub x* ∷ ys*) → Fair (Ψ′ Rs) ρ′ N f f* asRead x x*
      rf′ (here refl) {h} {x} {ys} l e _ = ⊥-elim (no-lane N {b} {u} {u*} {h} {x} {ys} (ords l) e)
      rf′ (there i) {h} {x} {ys} {x*} {ys*} l e e* =
        let S = rds i {h} {x} {ys} {x*} {ys*} l e e*
        in extend N (rf i {h} {x} {ys} {x*} {ys*} l e e*) (λ ()) (λ lj y y* → fair-ord (sees S lj y y*))
             (λ k {h′} {z} {zs} {z*} {zs*} → seen-read N S k {h′} {z} {zs} {z*} {zs*}) (seen-make N S)

      ra′ : ∀ {t l r r*} → instantOf u ≡ cascade t r l → instantOf u* ≡ cascade t r* l → Fair (Ψ′ Rs) ρ′ N f f* asRoot r r*
      ra′ e e* =
        let S = mks e e*
        in extend N (ra e e*) (λ ()) (λ lj y y* → fair-ord (sees S lj y y*))
             (λ k {h′} {z} {zs} {z*} {zs*} → seen-read N S k {h′} {z} {zs} {z*} {zs*}) (seen-make N S)

  -- What is fair to the source is seen so.
  seen-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {m x x*} → Fair (maps env) ρ N A1 A1* m x x* → Seen N m x x*
  seen-src N F = mkSeen λ l y y* → fair-to (λ G → twin-src N G l y y*) (twin-src N F l y y*) F

  -- SO WHAT IS FAIR TO THE SOURCE IS SEEN AS IT WAS, FROM ANYWHERE.
  up : ∀ N ⦃ _ : OkAt Sp N ⦄ {f f* b u u*} → Fair (maps env) ρ N A1 A1* b u u* → Fair (maps env) ρ N f f* b u u* → Fair (Ψ′ Rs) ρ′ N f f* b u u*
  up N G F = extend N F (λ { refl → src-aside N G }) (twin-src N G)
    (λ i {h} {x} {ys} {x*} {ys*} l e e* → seen-src N (fair-read G i {h} {x} {ys} {x*} {ys*} l e e*))
    (λ e e* → seen-src N (fair-root G e e*))

  -- Seen from the connect, so from its source, and from its body.
  to-src : ∀ {N b u u*} → Fair (maps env) ρ N p p* b u u* → Fair (maps env) ρ N A1 A1* b u u*
  to-src = fair-dn (ix 1 ∷ []) (ix 1 ∷ ix 1 ∷ [])

  fair-up : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u*} → Fair (maps env) ρ N p p* b u u* → Fair (Ψ′ Rs) ρ′ N A0 A0* b u u*
  fair-up N F = up N (to-src F) (fair-dn (ix 0 ∷ []) (ix 0 ∷ []) F)

  -- THE CONNECT'S OTHER SUBSCRIPTIONS, seen from its source; the source
  -- seen from its body.
  ct-sib-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {i} → ¬ i ≡ 1 → Fair (maps env) ρ N A1 A1* asRow (p ⊕ [ ix i ]) (p* ⊕ [ ix i ])
  ct-sib-fair N {i} ne = sib-fair (proj₁ (lk N)) (seat-of lk N) {1} {i} (λ e → ne (sym′ e)) [] [ ix 1 ]
    where
      sym′ : ∀ {i j : ℕ} → i ≡ j → j ≡ i
      sym′ refl = refl

  ct-body-src-good : ∀ N ⦃ _ : OkAt Sp N ⦄ → Good (maps env) ρ N A1 A1* A0 A0*
  ct-body-src-good N = good (ct-sib-fair N (λ ()))
    (fair-ext [] [ ix 1 ] (sib-fair (proj₁ (lk N)) (seat-of lk N) {0} {1} (λ ()) [] []))
    (abroad (seat-dn [ ix 0 ] [ ix 0 ] (seat-of lk N)))

  -- Another part from the connect is one from its source and its body.
  src-good : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Good (maps env) ρ N p p* w w* → Good (maps env) ρ N A1 A1* w w*
  src-good N G = good (to-src (there′ G)) (fair-ext (ix 1 ∷ []) (ix 1 ∷ ix 1 ∷ []) (back G)) (beyond G)

  -- The source seated, as the connect is.
  src-seat : ∀ N ⦃ _ : OkAt Sp N ⦄ → Seated (maps env) ρ N A1 A1*
  src-seat N = seat-dn [ ix 1 ] (ix 1 ∷ ix 1 ∷ []) (seat-of lk N)

  -- A SOURCE BOUNDARY'S PAIR, seen as a creator from every live row's
  -- lanes.
  bd-up : ∀ N ⦃ _ : OkAt Sp N ⦄ {f f* z z*} → SeenBelow (maps env) ρ N (TR (Tab n s ρ A1 N)) (Rel.φ (Out.rel Rs) N) (Rel.Late (Out.rel Rs) N) z z*
        → Fair (maps env) ρ N f f* asRoot z z* → Fair (Ψ′ Rs) ρ′ N f f* asRoot z z*
  bd-up N {z = z} {z*} bl F = extend N F (λ ()) (λ l y y* → fair-ord (bel l y y*))
    (λ i {h} {v} {ys} {v*} {ys*} l e e* → mkSeen λ lj y y* → fair-read (bel lj y y*) i {h} {v} {ys} {v*} {ys*} l e e*)
    (λ e e* → mkSeen λ lj y y* → fair-root (bel lj y y*) e e*)
    where
      bel : ∀ {j} → LiveS N j → ∀ y y* → Fair (maps env) ρ N (j ⊕ [ sub y ]) (ψσ N j ⊕ [ sub y* ]) asRoot z z*
      bel {j} (e , r , un , nl) y y* = subst (λ f → Fair (maps env) ρ N (j ⊕ [ sub y ]) f asRoot z z*) (⊕ˡ-++ (Rel.φ (Out.rel Rs) N j) (zs N j) [ sub y* ])
        (bl (e , src-row N r , un , nl) (sub y) [] (sub (reader* p*)) (ez N j L.++ [ sub y* ]))

  ----------------------------------------------------------------------
  -- The source's own rows, seen from the body

  RS : Rest (maps env) ρ (Out.rel Rs)
  RS = Out.rest Rs

  srcT : ℕ → EmissionSet A
  srcT N = TR (Tab n s ρ A1 N)

  -- What made a source row's instant and its image's, or its put's.
  MadeS : ℕ → Pos → Pos → Pos → Pos → Set
  MadeS N j r l r* = Σ ℕ λ t → Σ Label λ c → instantOf j ≡ cascade t r c × instantOf l ≡ cascade t r* c

  -- WHAT A PAIR SEES OF THE SOURCE'S ROWS: what made each and its image,
  -- or its put; and the readers of the lanes it lies in, whichever
  -- descendant's image names them.
  record SrcView (N : ℕ) (w w* : Pos) : Set₁ where
    no-eta-equality
    pattern
    constructor mkView
    field
      row-mk : ∀ {j e r r*} → srcT N j e → Unpinned e → ¬ Rel.Late (Out.rel Rs) N j → MadeS N j r (Rel.φ (Out.rel Rs) N j) r* → Fair (maps env) ρ N w w* asRoot r r*
      put-mk : ∀ {j e l r r*} → srcT N j e → Rel.Put (Out.rel Rs) N j l → MadeS N j r l r* → Fair (maps env) ρ N w w* asRoot r r*
      row-rd : ∀ {j e} ws → srcT N j e → Unpinned e → ¬ Rel.Late (Out.rel Rs) N j → Reads (maps env) ρ N w w* j (Rel.φ (Out.rel Rs) N j ⊕ˡ ws)
      put-rd : ∀ {j e l} ws → srcT N j e → Rel.Put (Out.rel Rs) N j l → ¬ Own (srcT N) (Rel.Late (Out.rel Rs) N) j → Reads (maps env) ρ N w w* j (l ⊕ˡ ws)

  -- One another part of the source.
  good-view : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Good (maps env) ρ N A1 A1* w w* → SrcView N w w*
  good-view N G = mkView
    (λ x un nl (_ , _ , e , e*) → fair-root (proj₁ FA [] [] x un nl _) e e*)
    (λ x pl (_ , _ , e , e*) → fair-root (proj₂ FA [] [] x pl _) e e*)
    (λ ws x un nl i {h} {v} {ys} {v*} {ys*} lv eq eq* → fair-read (proj₁ FA [] ws x un nl _) i {h} {v} {ys} {v*} {ys*} lv eq eq*)
    (λ ws x pl _ i {h} {v} {ys} {v*} {ys*} lv eq eq* → fair-read (proj₂ FA [] ws x pl _) i {h} {v} {ys} {v*} {ys*} lv eq eq*)
    where FA = RestAt.fair-apart RS N G

  -- One under a live source row: the row itself as whatever subscribes
  -- there is seated, another as it is seen from there.
  under-view : ∀ N ⦃ _ : OkAt Sp N ⦄ {j e} → srcT N j e → Unpinned e → ¬ Rel.Late (Out.rel Rs) N j → ∀ l ls l* ls*
             → SrcView N (j ⊕ˡ (l ∷ ls)) (Rel.φ (Out.rel Rs) N j ⊕ˡ (l* ∷ ls*))
  under-view N {j} m un nl l ls l* ls* = mkView rm pm rr pr
    where
      Fr : Mode → Pos → Pos → Set₁
      Fr = Fair (maps env) ρ N (j ⊕ˡ (l ∷ ls)) (Rel.φ (Out.rel Rs) N j ⊕ˡ (l* ∷ ls*))

      FB = RestAt.fair-below RS N m un nl l ls l* ls*

      rm : ∀ {k e r r*} → srcT N k e → Unpinned e → ¬ Rel.Late (Out.rel Rs) N k → MadeS N k r (Rel.φ (Out.rel Rs) N k) r* → Fr asRoot r r*
      rm {k} x un₁ nl₁ (t , c , e , e*) with k ≟ᵖ j
      ... | yes refl = roots (RestAt.own-seat RS N m un nl l ls l* ls*) (trans (inst-ˡ j (l ∷ ls)) e) (trans (inst-ˡ (Rel.φ (Out.rel Rs) N j) (l* ∷ ls*)) e*)
      ... | no ne    = fair-root (proj₁ FB [] [] x un₁ nl₁ ne) e e*

      pm : ∀ {k e g r r*} → srcT N k e → Rel.Put (Out.rel Rs) N k g → MadeS N k r g r* → Fr asRoot r r*
      pm {k} x pl (t , c , e , e*) with k ≟ᵖ j
      ... | yes refl = RestAt.put-roots RS N m un nl x pl l ls l* ls* e e*
      ... | no ne    = fair-root (proj₂ FB [] [] x pl ne) e e*

      rr : ∀ {k e} ws → srcT N k e → Unpinned e → ¬ Rel.Late (Out.rel Rs) N k → ∀ {X} (i : X ∈ Γ) {h v ys v* ys*} → Live (maps env) ρ N i h → k ≡ h ⊕ˡ (sub v ∷ ys)
         → Rel.φ (Out.rel Rs) N k ⊕ˡ ws ≡ ψ (maps env i N) h ⊕ˡ (sub v* ∷ ys*) → Fr asRead v v*
      rr {k} ws x un₁ nl₁ i {h} {v} {ys} {v*} {ys*} lv eq eq* with k ≟ᵖ j
      ... | no ne = fair-read (proj₁ FB [] ws x un₁ nl₁ ne) i {h} {v} {ys} {v*} {ys*} lv eq eq*
      ... | yes refl with own-lane RS N m un nl i {h} {v} {ys} lv eq
      ...   | w* , us , e₀ , G =
        subst (Fr asRead v) (lane-inj (ψ (maps env i N) h) {w*} {v*} {us L.++ ws} {ys*} (trans (sym (lane-dn {Rel.φ (Out.rel Rs) N j} {ψ (maps env i N) h} {w*} {us} ws e₀)) eq*))
          (G l ls l* ls*)

      pr : ∀ {k e g} ws → srcT N k e → Rel.Put (Out.rel Rs) N k g → ¬ Own (srcT N) (Rel.Late (Out.rel Rs) N) k → Reads (maps env) ρ N (j ⊕ˡ (l ∷ ls)) (Rel.φ (Out.rel Rs) N j ⊕ˡ (l* ∷ ls*)) k (g ⊕ˡ ws)
      pr ws x pl nw i {h} {v} {ys} {v*} {ys*} lv eq eq* =
        fair-read (proj₂ FB [] ws x pl (λ { refl → nw (_ , m , un , nl) })) i {h} {v} {ys} {v*} {ys*} lv eq eq*

  -- SEEN FROM EVERY LANE OF THE SOURCE'S HOT: a live row's maker and a
  -- put's, and the readers of the lanes each lies in.
  lane-view : ∀ N ⦃ _ : OkAt Sp N ⦄ {j} → LiveS N j → ∀ y y* → SrcView N (j ⊕ [ sub y ]) (ψσ N j ⊕ [ sub y* ])
  lane-view N {j} (_ , r , un , nl) y y* = subst (SrcView N (j ⊕ [ sub y ])) (⊕ˡ-++ (Rel.φ (Out.rel Rs) N j) (zs N j) [ sub y* ])
    (under-view N (src-row N r) un nl (sub y) [] (sub (reader* p*)) (ez N j L.++ [ sub y* ]))

  row-made : ∀ N ⦃ _ : OkAt Sp N ⦄ {j e r r*} → srcT N j e → Unpinned e → ¬ Rel.Late (Out.rel Rs) N j
           → MadeS N j r (Rel.φ (Out.rel Rs) N j) r* → Seen N asRoot r r*
  row-made N x un nl mk = mkSeen λ l y y* → SrcView.row-mk (lane-view N l y y*) x un nl mk

  put-made : ∀ N ⦃ _ : OkAt Sp N ⦄ {j e l r r*} → srcT N j e → Rel.Put (Out.rel Rs) N j l → MadeS N j r l r* → Seen N asRoot r r*
  put-made N x pl mk = mkSeen λ l y y* → SrcView.put-mk (lane-view N l y y*) x pl mk

  row-read : ∀ N ⦃ _ : OkAt Sp N ⦄ {j e} ws → srcT N j e → Unpinned e → ¬ Rel.Late (Out.rel Rs) N j → Readers N j (Rel.φ (Out.rel Rs) N j ⊕ˡ ws)
  row-read N ws x un nl i {h} {v} {ys} {v*} {ys*} lv eq eq* = mkSeen λ l y y* → SrcView.row-rd (lane-view N l y y*) ws x un nl i {h} {v} {ys} {v*} {ys*} lv eq eq*

  put-read : ∀ N ⦃ _ : OkAt Sp N ⦄ {j e l} ws → srcT N j e → Rel.Put (Out.rel Rs) N j l → ¬ Own (srcT N) (Rel.Late (Out.rel Rs) N) j → Readers N j (l ⊕ˡ ws)
  put-read N ws x pl nw i {h} {v} {ys} {v*} {ys*} lv eq eq* = mkSeen λ l y y* → SrcView.put-rd (lane-view N l y y*) ws x pl nw i {h} {v} {ys} {v*} {ys*} lv eq eq*

  -- So a reader or a maker is seen as it was, from anywhere.
  made-up : ∀ N {f f* b r r*} → ¬ b ≡ asRow → Fair (maps env) ρ N f f* b r r* → Seen N b r r* → Fair (Ψ′ Rs) ρ′ N f f* b r r*
  made-up N nr F S = extend N F (λ e → ⊥-elim (nr e)) (λ lj y y* → fair-ord (sees S lj y y*))
    (λ i {h} {x} {ys} {x*} {ys*} → seen-read N S i {h} {x} {ys} {x*} {ys*}) (seen-make N S)

  -- What made a source row's instant, or its put's, so seen.
  src-mk : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → SrcView N w w* → ∀ {j m} → Cue (Ψ′ Rs) ρ′ N (here refl) j m
         → ∀ {t c r r*} → instantOf j ≡ cascade t r c → instantOf m ≡ cascade t r* c → Fair (Ψ′ Rs) ρ′ N w w* asRoot r r*
  src-mk N V {j} (inj₁ ((_ , r , un , nl) , refl)) {t} {c} e e* =
    let mk = t , c , e , trans (sym (inst-ˡ (Rel.φ (Out.rel Rs) N j) (zs N j))) e*
    in made-up N (λ ()) (SrcView.row-mk V (src-row N r) un nl mk) (row-made N (src-row N r) un nl mk)
  src-mk N V {j} (inj₂ ((_ , r) , (l , (pl , _) , _ , refl))) {t} {c} e e* =
    let mk = t , c , e , trans (sym (inst-ˡ l (annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l))) e*
    in made-up N (λ ()) (SrcView.put-mk V (src-row N r) pl mk) (put-made N (src-row N r) pl mk)

  src-linked : ∀ N ⦃ _ : OkAt Sp N ⦄ {j m} → Cue (Ψ′ Rs) ρ′ N (here refl) j m → Linked j m
  src-linked N {j} (inj₁ ((_ , r , un , nl) , refl)) = linked-r* (RestAt.linked RS N (src-row N r) un nl) (zs N j)
  src-linked N (inj₂ ((_ , r) , (l , (pl , _) , _ , refl))) =
    linked-r* (fair-link (proj₂ (RestAt.fair-apart RS N (ct-body-src-good N)) [] [] (src-row N r) pl _)) (annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l)

  -- No source row lies in another's lane; in an old hot's, whatever sees
  -- the source's rows sees its reader.
  src-lanes : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → SrcView N w w* → ∀ {j m} → Cue (Ψ′ Rs) ρ′ N (here refl) j m → Reads (Ψ′ Rs) ρ′ N w w* j m
  src-lanes N V {j} c (here refl) {h} {v} {ys} (_ , r , _) eq _ =
    ⊥-elim (Rel.flat (Out.rel Rs) (src-row N r) (subst (λ z → srcT N z (proj₁ cr)) (trans eq (⊕ˡ-⊕ h (sub v ∷ ys))) (src-row N (proj₂ cr)))) where cr = cue-row {Ψ = Ψ′ Rs} {ρ = ρ′} {N} {here refl} c
  src-lanes N V {j} (inj₁ ((_ , r , un , nl) , refl)) (there i) {h} {v} {ys} {v*} {ys*} lv eq eq* =
    made-up N (λ ()) (SrcView.row-rd V (zs N j) (src-row N r) un nl i {h} {v} {ys} {v*} {ys*} lv eq eq*)
      (row-read N (zs N j) (src-row N r) un nl i {h} {v} {ys} {v*} {ys*} lv eq eq*)
  src-lanes N V {j} (inj₂ ((_ , r) , (l , (pl , _) , hid , refl))) (there i) {h} {v} {ys} {v*} {ys*} lv eq eq* =
    made-up N (λ ()) (SrcView.put-rd V ws (src-row N r) pl nw i {h} {v} {ys} {v*} {ys*} lv eq eq*)
      (put-read N ws (src-row N r) pl nw i {h} {v} {ys} {v*} {ys*} lv eq eq*)
    where
      ws = annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l
      nw : ¬ Own (srcT N) (Rel.Late (Out.rel Rs) N) j
      nw (_ , r′ , un′ , nl′) = nl′ (hid r′ un′)

  -- THE HOTS SEEN from a pair that sees the source's rows and hangs, and
  -- the hots in scope: an old hot row lies in no lane of the source's, no
  -- source row leading it.
  abroad-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → SrcView N w w* → (∀ {z z*} → hang (srcMap Rs N) z z* → Fair (maps env) ρ N w w* asRoot z z*)
            → Abroad (maps env) ρ N w w* → Abroad (Ψ′ Rs) ρ′ N w w*
  abroad-at N {w} {w*} V hs Ab = mkAbroad ha mk rd
    where
      ha : Watches (Ψ′ Rs) ρ′ N w w*
      ha (here refl) H = bd-up N (SrcHang.below H) (hs H)
      ha (there i)   h = up N (watch (src-seat N) i h) (hangs Ab i h)

      mk : ∀ {X} (i : X ∈ A ∷ Γ) {h m} → Cue (Ψ′ Rs) ρ′ N i h m → ∀ {t l r r*} → instantOf h ≡ cascade t r l → instantOf m ≡ cascade t r* l → Fair (Ψ′ Rs) ρ′ N w w* asRoot r r*
      mk (here refl) c      = src-mk N V c
      mk (there i)   c e e* = up N (proj₂ (hots (src-seat N) i c) e e*) (makers Ab i c e e*)

      rd : ∀ {X} (i : X ∈ A ∷ Γ) {h m} → Cue (Ψ′ Rs) ρ′ N i h m → Reads (Ψ′ Rs) ρ′ N w w* h m
      rd (here refl) c j {h} {x} {ys} {x*} {ys*} = src-lanes N V c j {h} {x} {ys} {x*} {ys*}
      rd (there i) c (here refl) {h} {x} {ys} (_ , r , _) eq _ =
        ⊥-elim (row-free n s uρ (lw env) (admits-step (lw env) a) N (src-row N r) i {N} (proj₂ (cue-row {Ψ = maps env} {ρ = ρ} {N} {i} c)) (subst (h ⊑_) (sym eq) (⊑-⊕ˡ h (sub x ∷ ys))))
      rd (there i) c (there j) {h} {x} {ys} {x*} {ys*} l e e* =
        up N (lanes (src-seat N) i c j {h} {x} {ys} {x*} {ys*} l e e*) (readers Ab i c j {h} {x} {ys} {x*} {ys*} l e e*)

  -- From one the source is another part of.
  abroad-up : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Good (maps env) ρ N A1 A1* w w* → Fair (maps env) ρ N w w* asRow A1 (p* ⊕ [ ix 1 ])
            → Abroad (Ψ′ Rs) ρ′ N w w*
  abroad-up N G B = abroad-at N (good-view N G) (λ H → SrcHang.apart H (there′ G) B (beyond G)) (beyond G)

  body-good : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Good (maps env) ρ N p p* w w* → Good (Ψ′ Rs) ρ′ N A0 A0* w w*
  body-good N G = good (fair-up N (there′ G)) (up N (ct-sib-fair N (λ ())) (fair-ext [ ix 0 ] [ ix 0 ] (back G))) (abroad-up N (src-good N G) (fair-ext [ ix 1 ] [ ix 1 ] (back G)))

  -- Each source row is shown, or put: a late one, or a pin.
  src-cued : ∀ N ⦃ _ : OkAt Sp N ⦄ {j e} → Rows (hotOf (σ N)) j e → Σ Pos (Cue (Ψ′ Rs) ρ′ N (here refl) j)
  src-cued N {j} {pin r} m with Corr.pin→ (Rel.corr (Out.rel Rs) N) (src-row N m)
  ... | (l , q , y , pl , _) , _ = _ , inj₂ ((_ , m) , l , (pl , _ , y) , (λ z un → ⊥-elim (subst Unpinned (Rel.func (Out.rel Rs) z (src-row N m)) un)) , refl)
  src-cued N {j} {out v} m with Corr.row→ (Rel.corr (Out.rel Rs) N) (src-row N m) _
  ... | inj₁ (_ , nl) = _ , inj₁ ((_ , m , _ , nl) , refl)
  ... | inj₂ (() , _)
  src-cued N {j} {ES.end} m with Corr.row→ (Rel.corr (Out.rel Rs) N) (src-row N m) _
  ... | inj₁ (_ , nl) = _ , inj₁ ((_ , m , _ , nl) , refl)
  ... | inj₂ (() , _)
  src-cued N {j} {skip} m with Corr.row→ (Rel.corr (Out.rel Rs) N) (src-row N m) _
  ... | inj₁ (_ , nl) = _ , inj₁ ((_ , m , _ , nl) , refl)
  ... | inj₂ (_ , lt , (l , _ , y , pl) , _) = _ , inj₂ ((_ , m) , l , (pl , _ , y) , (λ _ _ → lt) , refl)

  -- No source row's lane holds the body, before the whole source and
  -- leading none of its rows.
  src-held : ∀ N ⦃ _ : OkAt Sp N ⦄ {j e v ys} ws → Rows (hotOf (σ N)) j e → ¬ A0 ⊕ˡ ws ≡ j ⊕ˡ (sub v ∷ ys)
  src-held N {j} {_} {v} {ys} ws m eq with lane-or-over A0 ws {j} {v} {ys} eq
  ... | inj₁ (ys′ , e) = before-lane {A0} {A1} {j} {v} {ys′} (Equivalence.from T-≡ (<ᵖ-part p {ix 0} {ix 1} [] [] refl)) (after-ok (3 + N) n s {ρ N} A1 (src-row N m)) e
  ... | inj₂ le        = sib-apart (admits-at (lw env) a N) (λ ()) (inW (InvAt.world (tab-at n s uρ (lw env) (admits-step (lw env) a) N) (src-row N m))) le

  -- THE SOURCE'S HOT CUT BY A PAIR: off its rows' and its puts' images,
  -- as each is ordered.
  HotCut : ℕ → Pos → Pos → Set
  HotCut N z z* = Btw (Own (Rows (hotOf (σ N))) (Rel.Late (Out.rel Rs) N)) (ψσ N) z z*
                × (∀ {k l} → Hid (hotOf (σ N)) (srcMap Rs N) k l → k ≺ z → Prior l z*) × (∀ {k l} → Hid (hotOf (σ N)) (srcMap Rs N) k l → l ≺ z* → Prior k z)

  -- Its source's rows and puts cut so, the pair's plain side over none.
  SrcCuts : ℕ → Pos → Pos → Set
  SrcCuts N z z* = (∀ {k} → Own (srcT N) (Rel.Late (Out.rel Rs) N) k → (k ≺ z → Rel.φ (Out.rel Rs) N k ≺ z*) × (Rel.φ (Out.rel Rs) N k ≺ z* → k ≺ z) × ¬ Rel.φ (Out.rel Rs) N k ⊑ z*)
                 × (∀ {k e l e′} → srcT N k e → Rel.Put (Out.rel Rs) N k l → TR (Tab* n ρι s ρ* A1* N) l e′ → (k ≺ z → l ≺ z* × ¬ l ⊑ z*) × (l ≺ z* → k ≺ z))
                 × (∀ {k e} → srcT N k e → ¬ k ⊑ z)

  hot-cut : ∀ N {z z*} → SrcCuts N z z* → HotCut N z z*
  hot-cut N {z} {z*} (f , g , up′) =
    (λ {k} o → let (to , from , off) = f (own o); e = ext⇔ (zs N k) off in (λ lt → proj₁ e (to lt)) , (λ lt → from (proj₂ e lt)))
    , (λ { ((_ , r) , _ , (l , (pl , _ , y) , _ , refl)) lt → let (a₁ , off) = proj₁ (g (src-row N r) pl y) lt in proj₁ (ext⇔ (zs* l) off) a₁ , (λ le → off (⊑-trans (⊑-⊕ˡ l (zs* l)) le)) })
    , (λ { ((_ , r) , _ , (l , (pl , _ , y) , _ , refl)) lt → proj₂ (g (src-row N r) pl y) (≼-≺-≺ {l} {l ⊕ˡ zs* l} {z*} (⊑-≼ (⊑-⊕ˡ l (zs* l))) lt) , up′ (src-row N r) })
    where
      zs* : Pos → L.List Label
      zs* l = annZs (Tab* n ρι s ρ* A1* N) p* l
      own : ∀ {k} → Own (Rows (hotOf (σ N))) (Rel.Late (Out.rel Rs) N) k → Own (srcT N) (Rel.Late (Out.rel Rs) N) k
      own (e , r , un , nl) = e , src-row N r , un , nl

  -- By an old hot's hang, which the source sees; and by its own.
  src-cuts-old : ∀ N ⦃ _ : OkAt Sp N ⦄ {X} (i : X ∈ Γ) {z z*} → hang (maps env i N) z z* → SrcCuts N z z*
  src-cuts-old N i {z} {z*} h =
    (λ {k} (_ , x , un , nl) → let o = RestAt.twin RS N F x un nl ; b = bh-btw {z} {z*} {k} {Rel.φ (Out.rel Rs) N k} o in proj₁ b , proj₂ b , proj₂ (proj₂ (proj₂ o)))
    , (λ x pl _ → RestAt.put-to RS N (cut-to (maps env) ρ N ec) F x pl
                , λ lt → [ proj₁ , ⊥-elim ]′ (RestAt.put-from RS N unreached (cut-from (maps env) ρ N ec) F x pl lt))
    , λ x → hang-lead env (admits-step (lw env) a) N i h (inW (InvAt.world (tab-at n s uρ (lw env) (admits-step (lw env) a) N) x))
    where
      F  = watch (src-seat N) i h
      ec = wcut (src-seat N) i h
      unreached : World ρ N A1 z → ⊥
      unreached w = hang-lead env (admits-step (lw env) a) N i h (w-mono⁼ (hot-at ρ (λ j r → drow (lw env) j r)) w) (⊑-refl z)

  src-cuts-own : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → hang (srcMap Rs N) z z* → SrcCuts N z z*
  src-cuts-own N {z} {z*} H =
    (λ o → proj₁ (SrcHang.btw H o) , proj₂ (SrcHang.btw H o) , row-off o)
    , (λ x pl y → (λ lt → SrcHang.before H ((_ , x) , pl) lt , SrcHang.off* H y) , SrcHang.after H x pl y)
    , hot-gap n s uρ (lw env) (admits-step (lw env) a) (SrcHang.marked H)
    where
      row-off : ∀ {k} → Own (srcT N) (Rel.Late (Out.rel Rs) N) k → ¬ Rel.φ (Out.rel Rs) N k ⊑ z*
      row-off (_ , x , un , nl) with Corr.row→ (Rel.corr (Out.rel Rs) N) x un
      ... | inj₁ ((_ , y , _) , _) = SrcHang.off* H y
      ... | inj₂ (_ , lt , _)      = ⊥-elim (nl lt)

  -- THE BODY'S SUBSCRIPTION, SEATED WITH THE SOURCE'S HOT IN SCOPE: in
  -- no lane of the source's, its readers carried, and each source row's
  -- maker seen.
  body-seat : ∀ N ⦃ _ : OkAt Sp N ⦄ → Seated (Ψ′ Rs) ρ′ N A0 A0*
  body-seat N = seated (mkClears pt cl) il (λ e e* → up N (fair-root F e e*) (roots s0 e e*)) (λ i c → lk′ i c , makers Ab i c) (readers Ab) ov cu he
    (hangs Ab) wc
    where
      F  = ct-sib-fair N (λ ())
      s0 = seat-dn [ ix 0 ] [ ix 0 ] (seat-of lk N)
      Ab = abroad-up N (ct-body-src-good N) (sib-fair (proj₁ (lk N)) (seat-of lk N) {0} {1} (λ ()) [] [])

      lk′ : ∀ {X} (i : X ∈ A ∷ Γ) {h m} → Cue (Ψ′ Rs) ρ′ N i h m → Linked h m
      lk′ (here refl) c = src-linked N c
      lk′ (there i)   c = proj₁ (hots s0 i c)

      pt : asRow ≡ asRow → ∀ {X} (i : X ∈ A ∷ Γ) {h m} → Hid (lookup (ρ′ N) i) (Ψ′ Rs i N) h m → Aside h m A0 A0*
      pt _ (here refl) = src-aside N F
      pt _ (there i)   = puts (clears s0) refl i

      ords : ∀ {j} → LiveS N j → ∀ x x* → Order asRow A0 A0* (j ⊕ [ sub x ]) (ψσ N j ⊕ [ sub x* ])
      ords = twin-src N F

      cl : ∀ {X} (i : X ∈ A ∷ Γ) {h} → Live (Ψ′ Rs) ρ′ N i h → (∀ v ys → ¬ A0 ≡ h ⊕ˡ (sub v ∷ ys))
         → ∀ x x* → Order asRow A0 A0* (h ⊕ [ sub x ]) (ψ (Ψ′ Rs i N) h ⊕ [ sub x* ])
      cl (here refl) l _  = ords l
      cl (there i)   l nl = clear (clears s0) i l nl

      il : ∀ {X} (i : X ∈ A ∷ Γ) {h v ys} → Live (Ψ′ Rs) ρ′ N i h → A0 ≡ h ⊕ˡ (sub v ∷ ys)
         → Σ Pos λ v* → Σ (L.List Label) λ ys* → (A0* ≡ ψ (Ψ′ Rs i N) h ⊕ˡ (sub v* ∷ ys*)) × Fair (Ψ′ Rs) ρ′ N A0 A0* asRead v v*
      il (here refl) {h} {v} {ys} l e = ⊥-elim (no-lane N {asRow} {A0} {A0*} {h} {v} {ys} (ords l) e)
      il (there i) {h} {v} {ys} l e with in-lane s0 i {h} {v} {ys} l e
      ... | v* , ys* , e* , G =
        let F′ = fair-read F i {h} {v} {ys} {v*} {ys*} l e e* in v* , ys* , e* , up N F′ G

      ov : ∀ {X} (i : X ∈ A ∷ Γ) {h} → Live (Ψ′ Rs) ρ′ N i h → h ⊑ A0 → Σ Pos λ v → Σ (L.List Label) λ ys → A0 ≡ h ⊕ˡ (sub v ∷ ys)
      ov (here refl) {h} (_ , r , _) le =
        ⊥-elim (≺-irrefl {A0} (≺-≼-≺ {A0} {h} {A0} (≺-≼-≺ {A0} {A1} {h} (Equivalence.from T-≡ (<ᵖ-part p {ix 0} {ix 1} [] [] refl)) (after-ok (3 + N) n s {ρ N} A1 (src-row N r))) (⊑-≼ le)))
      ov (there i) {h} l le = over s0 i {h} l le

      cu : ∀ {X} (i : X ∈ A ∷ Γ) {h e} → Rows (lookup (ρ′ N) i) h e → Σ Pos (Cue (Ψ′ Rs) ρ′ N i h)
      cu (here refl) = src-cued N
      cu (there i)   = cued s0 i

      he : ∀ {X} (i : X ∈ A ∷ Γ) {h e v ys} ws → Rows (lookup (ρ′ N) i) h e → A0 ⊕ˡ ws ≡ h ⊕ˡ (sub v ∷ ys) → Live (Ψ′ Rs) ρ′ N i h
      he (here refl) {h} {_} {v} {ys} ws r e = ⊥-elim (src-held N {h} {_} {v} {ys} ws r e)
      he (there i)   {h} {_} {v} {ys} ws r e = held s0 i {h} {_} {v} {ys} ws r e

      wc : ∀ {X} (i : X ∈ A ∷ Γ) {z z*} → hang (Ψ′ Rs i N) z z* → EnvCut (Ψ′ Rs) ρ′ N z z*
      wc (here refl) H = hot-cut N (src-cuts-own N H) , SrcHang.cuts H
      wc (there i)   h = hot-cut N (src-cuts-old N i h) , wcut (src-seat N) i h

  -- THE BODY IS LINKED WHERE THE CONNECT IS: the new hot is its
  -- source's, related at the connect's cuts, and the body seated.
  body-lk : LinkedOn (Ψ′ Rs) ρ′ Sp A0 A0*
  body-lk N ⦃ o ⦄ = linked-r (linked-l (proj₁ (lk N)) (ix 0)) (ix 0) , live′ , body-seat N
    where
      live′ : HotsLive (Ψ′ Rs) N
      live′ (here refl) = o
      live′ (there j)   = proj₁ (proj₂ (lk N)) j
