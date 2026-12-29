{-# OPTIONS --safe --guardedness #-}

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
open import Data.Empty using (⊥-elim)
open import Data.Bool.Properties using (T-≡)
open import Data.List.Relation.Unary.All using (lookup)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; ix; sub; cascade; _⊕_; _≟ᵖ_)
open import denotation.EmissionSet using (EmissionSet; Unpinned; out; skip; pin)
import denotation.EmissionSet as ES
open import denotation.Events using (Timeline; <ᵖ-part)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼; inW; module InvAt)
open import denotation.Laws.Modulus using (≺-≼-≺; ≺-irrefl)
open import quickcheck.Tabled using (Table; proper)
open import simultaneous.TableCorr using (Corr; module Rel)
open import simultaneous.TableKit using (TR)
open import simultaneous.PosDown using (Aside; as-ext; lane-dn; lane-or-over; before-lane)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TablePos using (Ren; ψ; Tab*; after-ok; Linked; linked-r*; inst-ˡ; ⊕ˡ-++; ⊕ˡ-⊕; Mode; asRow; asRead; asPut; asRoot; Order; _⊕ˡ_; ⊑-⊕ˡ; lane-inj; ord-down; linked-l; linked-r)
open import simultaneous.TableDen using (Admits; Maps; row-free; admits-step; tab-at)
open import simultaneous.TableFair using (LinkedOn; Live; Fair; fair; mkClears; mkLanes; clear; under; fair-dn; fair-to; fair-ord; fair-ext; fair-read; fair-root; Seated; seated; clears; in-lane; roots; fair-link; Cue; Reads; hots; lanes; over; cued; held; seat-of; seat-dn; Good; good; there′; back; beyond; Hid; puts; Abroad; mkAbroad; abroad; makers; readers)
open import simultaneous.TableEnv using (Rest; RestAt; Out; own-lane; EnvR; maps; lw; lw*)
open import simultaneous.OwnRows using (Own)
open import simultaneous.TableFlat using (module TabRows)
open import simultaneous.TableHot using (annZs; endZs; reader*; module ConnEnv)
open import simultaneous.SibFair using (sib-fair; sib-apart)
open import simultaneous.Budget using (Tab; defers; leaves)

open TabRows using (endAt)

-- An order holds the second pair over the first in no case.
ord-over : ∀ b {u u* y y*} → Order b u u* y y* → ¬ y ⊑ u
ord-over asRow  (_ , _ , _ , over , _) = over
ord-over asRead (_ , _ , _ , over , _) = over
ord-over asPut  (_ , _ , _ , over)     = over
ord-over asRoot (_ , _ , over , _)     = over

-- A shown or put row is one of its hot's.
cue-row : ∀ {Γ X} {Ψ : Maps Γ} {ρ : All Table Γ} {i : X ∈ Γ} {h m} → Cue Ψ ρ i h m → Σ _ (TR (lookup ρ i) h)
cue-row (inj₁ ((e , r , _) , _)) = e , r
cue-row (inj₂ (r , _))           = r

-- THE CONNECT'S PAIRS, from its source's record and its link.
module ConnFair {Γ A} n (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  (Rs : ConnEnv.Src n s ρ ρι ρ* env p p* a a*) (lk : LinkedOn (maps env) ρ p p*) where

  open ConnEnv n s ρ ρι ρ* env p p* a a*

  A0 A0* A1 A1* : Pos
  A0  = p ⊕ [ ix 0 ]
  A0* = p* ⊕ [ ix 0 ]
  A1  = p ⊕ [ ix 1 ]
  A1* = p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]

  -- A live row of the source's hot, its image there, and the labels from
  -- the source's own image to it.
  LiveS : Pos → Set
  LiveS j = Live (Ψ′ Rs) ρ′ (here refl) j

  zs : Pos → L.List Label
  zs = annZs (Tab n s ρ (p ⊕ [ ix 1 ])) p*

  -- What a source row's image is annotated with past its reader.
  ez : Pos → L.List Label
  ez j = endZs (endAt (Tab n s ρ (p ⊕ [ ix 1 ])) j)

  ψσ : Pos → Pos
  ψσ j = Rel.φ (Out.rel Rs) j ⊕ˡ zs j

  -- FAIR TO THE SOURCE, ORDERED AGAINST EACH OF ITS ROWS' LANES.
  twin-src : ∀ {b u u* j} → Fair (maps env) ρ A1 A1* b u u* → LiveS j
           → ∀ x x* → Order b u u* (j ⊕ [ sub x ]) (ψσ j ⊕ [ sub x* ])
  twin-src {b} {u} {u*} {j} F (e , r , un , nl) x x* =
    ord-down {b} {u} {u*} {j} {ψσ j} [ sub x ] [ sub x* ]
      (ord-down {b} {u} {u*} {j} {Rel.φ (Out.rel Rs) j} [] (zs j) (RestAt.twin (Out.rest Rs) F (src-row r) un nl))

  -- Against each source row put and carrying no image, as the source's
  -- record orders its puts.
  src-aside : ∀ {u u* h m} → Fair (maps env) ρ A1 A1* asRow u u* → Hid (proper σ) (srcMap Rs) h m → Aside h m u u*
  src-aside {u} {u*} {h} F ((_ , r) , _ , (l , (pl , _) , _ , refl)) =
    as-ext {h} {l} {u} {u*} [] (annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) p* l) [] [] (RestAt.put-ahead (Out.rest Rs) F (src-row r) pl)

  -- And against each live one's image.
  own-aside : ∀ {j e h m} → TR (Tab n s ρ A1) j e → Unpinned e → ¬ Rel.Late (Out.rel Rs) j → Hid (proper σ) (srcMap Rs) h m
            → Aside h m j (Rel.φ (Out.rel Rs) j)
  own-aside {j} {h = h} x un nl ((_ , r) , _ , (l , (pl , _) , hid , refl)) =
    as-ext {h} {l} {j} {Rel.φ (Out.rel Rs) j} [] (annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) p* l) [] []
      (RestAt.put-twin (Out.rest Rs) (src-row r) (λ (_ , r′ , un′ , nl′) → nl′ (hid r′ un′)) pl x un nl)

  -- A READER, OR WHAT MADE A ROW, ANOTHER PART'S FROM EVERY LANE of the
  -- source's hot.
  record Seen (m : Mode) (x x* : Pos) : Set₁ where
    constructor mkSeen
    field sees : ∀ {j} → LiveS j → ∀ y y* → Fair (maps env) ρ (j ⊕ [ sub y ]) (ψσ j ⊕ [ sub y* ]) m x x*
  open Seen

  -- Each reader of a pair's lanes so seen, and each of its creators.
  Readers : Pos → Pos → Set₁
  Readers u u* = ∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live (maps env) ρ i h → u ≡ h ⊕ˡ (sub x ∷ ys) → u* ≡ ψ (maps env i) h ⊕ˡ (sub x* ∷ ys*) → Seen asRead x x*

  Makers : Pos → Pos → Set₁
  Makers u u* = ∀ {t l r r*} → instantOf u ≡ cascade t r l → instantOf u* ≡ cascade t r* l → Seen asRoot r r*

  seen-read : ∀ {m x x*} → Seen m x x* → Readers x x*
  seen-read S i {h} {z} {ys} {z*} {ys*} l e e* = mkSeen λ lj y y* → fair-read (sees S lj y y*) i {h} {z} {ys} {z*} {ys*} l e e*

  seen-make : ∀ {m x x*} → Seen m x x* → Makers x x*
  seen-make S e e* = mkSeen λ lj y y* → fair-root (sees S lj y y*) e e*

  -- A pair ordered against each lane of the source's hot lies in none.
  no-lane : ∀ {b u u* j v ys} → (∀ x x* → Order b u u* (j ⊕ [ sub x ]) (ψσ j ⊕ [ sub x* ])) → ¬ u ≡ j ⊕ˡ (sub v ∷ ys)
  no-lane {b} {u} {u*} {j} {v} {ys} o refl = ord-over b {u} {u*} {j ⊕ [ sub v ]} {ψσ j ⊕ [ sub v ]} (o v v) (⊑-⊕ˡ (j ⊕ [ sub v ]) ys)

  -- SEEN WITH THE SOURCE'S HOT IN SCOPE, the pair ordered against its
  -- puts and its lanes and each reader and creator seen from them.
  extend : ∀ {f f* b u u*} → Fair (maps env) ρ f f* b u u*
         → (b ≡ asRow → ∀ {h m} → Hid (proper σ) (srcMap Rs) h m → Aside h m u u*)
         → (∀ {j} → LiveS j → ∀ x x* → Order b u u* (j ⊕ [ sub x ]) (ψσ j ⊕ [ sub x* ]))
         → Readers u u* → Makers u u*
         → Fair (Ψ′ Rs) ρ′ f f* b u u*
  extend {f} {f*} {b} {u} {u*} (fair o td cl la rf ra) pts ords rds mks = fair o td (mkClears pt′ cl′) (mkLanes la′) rf′ ra′
    where
      pt′ : b ≡ asRow → ∀ {X} (i : X ∈ A ∷ Γ) {h m} → Hid (lookup ρ′ i) (Ψ′ Rs i) h m → Aside h m u u*
      pt′ e (here refl) = pts e
      pt′ e (there i)   = puts cl e i

      cl′ : ∀ {X} (i : X ∈ A ∷ Γ) {h} → Live (Ψ′ Rs) ρ′ i h → (∀ v ys → ¬ u ≡ h ⊕ˡ (sub v ∷ ys))
          → ∀ x x* → Order b u u* (h ⊕ [ sub x ]) (ψ (Ψ′ Rs i) h ⊕ [ sub x* ])
      cl′ (here refl) l _  = ords l
      cl′ (there i)   l nl = clear cl i l nl

      la′ : ∀ {X} (i : X ∈ A ∷ Γ) {h x ys} → Live (Ψ′ Rs) ρ′ i h → u ≡ h ⊕ˡ (sub x ∷ ys)
          → Σ Pos λ x* → Σ (L.List Label) λ ys* → u* ≡ ψ (Ψ′ Rs i) h ⊕ˡ (sub x* ∷ ys*)
      la′ (here refl) {h} {x} {ys} l e = ⊥-elim (no-lane {b} {u} {u*} {h} {x} {ys} (ords l) e)
      la′ (there i)   {h} {x} {ys} l e = under la i {h} {x} {ys} l e

      rf′ : ∀ {X} (i : X ∈ A ∷ Γ) {h x ys x* ys*} → Live (Ψ′ Rs) ρ′ i h → u ≡ h ⊕ˡ (sub x ∷ ys)
          → u* ≡ ψ (Ψ′ Rs i) h ⊕ˡ (sub x* ∷ ys*) → Fair (Ψ′ Rs) ρ′ f f* asRead x x*
      rf′ (here refl) {h} {x} {ys} l e _ = ⊥-elim (no-lane {b} {u} {u*} {h} {x} {ys} (ords l) e)
      rf′ (there i) {h} {x} {ys} {x*} {ys*} l e e* =
        let S = rds i {h} {x} {ys} {x*} {ys*} l e e*
        in extend (rf i {h} {x} {ys} {x*} {ys*} l e e*) (λ ()) (λ lj y y* → fair-ord (sees S lj y y*))
             (λ k {h′} {z} {zs} {z*} {zs*} → seen-read S k {h′} {z} {zs} {z*} {zs*}) (seen-make S)

      ra′ : ∀ {t l r r*} → instantOf u ≡ cascade t r l → instantOf u* ≡ cascade t r* l → Fair (Ψ′ Rs) ρ′ f f* asRoot r r*
      ra′ e e* =
        let S = mks e e*
        in extend (ra e e*) (λ ()) (λ lj y y* → fair-ord (sees S lj y y*))
             (λ k {h′} {z} {zs} {z*} {zs*} → seen-read S k {h′} {z} {zs} {z*} {zs*}) (seen-make S)

  -- What is fair to the source is seen so.
  seen-src : ∀ {m x x*} → Fair (maps env) ρ A1 A1* m x x* → Seen m x x*
  seen-src F = mkSeen λ l y y* → fair-to (λ G → twin-src G l y y*) (twin-src F l y y*) F

  -- SO WHAT IS FAIR TO THE SOURCE IS SEEN AS IT WAS, FROM ANYWHERE.
  up : ∀ {f f* b u u*} → Fair (maps env) ρ A1 A1* b u u* → Fair (maps env) ρ f f* b u u* → Fair (Ψ′ Rs) ρ′ f f* b u u*
  up G F = extend F (λ { refl → src-aside G}) (twin-src G)
    (λ i {h} {x} {ys} {x*} {ys*} l e e* → seen-src (fair-read G i {h} {x} {ys} {x*} {ys*} l e e*))
    (λ e e* → seen-src (fair-root G e e*))

  -- Seen from the connect, so from its source, and from its body.
  to-src : ∀ {b u u*} → Fair (maps env) ρ p p* b u u* → Fair (maps env) ρ A1 A1* b u u*
  to-src = fair-dn (ix 1 ∷ []) (ix 1 ∷ ix 1 ∷ [])

  fair-up : ∀ {b u u*} → Fair (maps env) ρ p p* b u u* → Fair (Ψ′ Rs) ρ′ A0 A0* b u u*
  fair-up F = up (to-src F) (fair-dn (ix 0 ∷ []) (ix 0 ∷ []) F)

  -- THE CONNECT'S OTHER SUBSCRIPTIONS, seen from its source; the source
  -- seen from its body.
  ct-sib-fair : ∀ {i} → ¬ i ≡ 1 → Fair (maps env) ρ A1 A1* asRow (p ⊕ [ ix i ]) (p* ⊕ [ ix i ])
  ct-sib-fair {i} ne = sib-fair (proj₁ lk) (seat-of lk) {1} {i} (λ e → ne (sym′ e)) [] [ ix 1 ]
    where
      sym′ : ∀ {i j : ℕ} → i ≡ j → j ≡ i
      sym′ refl = refl

  ct-body-src-good : Good (maps env) ρ A1 A1* A0 A0*
  ct-body-src-good = good (ct-sib-fair (λ ()))
    (fair-ext [] [ ix 1 ] (sib-fair (proj₁ lk) (seat-of lk) {0} {1} (λ ()) [] []))
    (abroad (seat-dn [ ix 0 ] [ ix 0 ] (seat-of lk)))

  -- Another part from the connect is one from its source and its body.
  src-good : ∀ {w w*} → Good (maps env) ρ p p* w w* → Good (maps env) ρ A1 A1* w w*
  src-good G = good (to-src (there′ G)) (fair-ext (ix 1 ∷ []) (ix 1 ∷ ix 1 ∷ []) (back G)) (beyond G)

  -- The source seated, as the connect is.
  src-seat : Seated (maps env) ρ A1 A1*
  src-seat = seat-dn [ ix 1 ] (ix 1 ∷ ix 1 ∷ []) (seat-of lk)

  ----------------------------------------------------------------------
  -- The source's own rows, seen from the body

  RS : Rest (maps env) ρ (Out.rel Rs)
  RS = Out.rest Rs

  srcT : EmissionSet A
  srcT = TR (Tab n s ρ A1)

  -- What made a source row's instant and its image's, or its put's.
  MadeS : Pos → Pos → Pos → Pos → Set
  MadeS j r l r* = Σ ℕ λ t → Σ Label λ c → instantOf j ≡ cascade t r c × instantOf l ≡ cascade t r* c

  -- WHAT A PAIR SEES OF THE SOURCE'S ROWS: what made each and its image,
  -- or its put; and the readers of the lanes it lies in, whichever
  -- descendant's image names them.
  record SrcView (w w* : Pos) : Set₁ where
    no-eta-equality
    pattern
    constructor mkView
    field
      row-mk : ∀ {j e r r*} → srcT j e → Unpinned e → ¬ Rel.Late (Out.rel Rs) j → MadeS j r (Rel.φ (Out.rel Rs) j) r* → Fair (maps env) ρ w w* asRoot r r*
      put-mk : ∀ {j e l r r*} → srcT j e → Rel.Put (Out.rel Rs) j l → MadeS j r l r* → Fair (maps env) ρ w w* asRoot r r*
      row-rd : ∀ {j e} ws → srcT j e → Unpinned e → ¬ Rel.Late (Out.rel Rs) j → Reads (maps env) ρ w w* j (Rel.φ (Out.rel Rs) j ⊕ˡ ws)
      put-rd : ∀ {j e l} ws → srcT j e → Rel.Put (Out.rel Rs) j l → ¬ Own srcT (Rel.Late (Out.rel Rs)) j → Reads (maps env) ρ w w* j (l ⊕ˡ ws)

  -- One another part of the source.
  good-view : ∀ {w w*} → Good (maps env) ρ A1 A1* w w* → SrcView w w*
  good-view G = mkView
    (λ x un nl (_ , _ , e , e*) → fair-root (proj₁ FA [] [] x un nl _) e e*)
    (λ x pl (_ , _ , e , e*) → fair-root (proj₂ FA [] [] x pl _) e e*)
    (λ ws x un nl i {h} {v} {ys} {v*} {ys*} lv eq eq* → fair-read (proj₁ FA [] ws x un nl _) i {h} {v} {ys} {v*} {ys*} lv eq eq*)
    (λ ws x pl _ i {h} {v} {ys} {v*} {ys*} lv eq eq* → fair-read (proj₂ FA [] ws x pl _) i {h} {v} {ys} {v*} {ys*} lv eq eq*)
    where FA = RestAt.fair-apart RS G

  -- One under a live source row: the row itself as whatever subscribes
  -- there is seated, another as it is seen from there.
  under-view : ∀ {j e} → srcT j e → Unpinned e → ¬ Rel.Late (Out.rel Rs) j → ∀ l ls l* ls*
             → SrcView (j ⊕ˡ (l ∷ ls)) (Rel.φ (Out.rel Rs) j ⊕ˡ (l* ∷ ls*))
  under-view {j} m un nl l ls l* ls* = mkView rm pm rr pr
    where
      Fr : Mode → Pos → Pos → Set₁
      Fr = Fair (maps env) ρ (j ⊕ˡ (l ∷ ls)) (Rel.φ (Out.rel Rs) j ⊕ˡ (l* ∷ ls*))

      FB = RestAt.fair-below RS m un nl l ls l* ls*

      rm : ∀ {k e r r*} → srcT k e → Unpinned e → ¬ Rel.Late (Out.rel Rs) k → MadeS k r (Rel.φ (Out.rel Rs) k) r* → Fr asRoot r r*
      rm {k} x un₁ nl₁ (t , c , e , e*) with k ≟ᵖ j
      ... | yes refl = roots (RestAt.own-seat RS m un nl l ls l* ls*) (trans (inst-ˡ j (l ∷ ls)) e) (trans (inst-ˡ (Rel.φ (Out.rel Rs) j) (l* ∷ ls*)) e*)
      ... | no ne    = fair-root (proj₁ FB [] [] x un₁ nl₁ ne) e e*

      pm : ∀ {k e g r r*} → srcT k e → Rel.Put (Out.rel Rs) k g → MadeS k r g r* → Fr asRoot r r*
      pm {k} x pl (t , c , e , e*) with k ≟ᵖ j
      ... | yes refl = RestAt.put-roots RS m un nl x pl l ls l* ls* e e*
      ... | no ne    = fair-root (proj₂ FB [] [] x pl ne) e e*

      rr : ∀ {k e} ws → srcT k e → Unpinned e → ¬ Rel.Late (Out.rel Rs) k → ∀ {X} (i : X ∈ Γ) {h v ys v* ys*} → Live (maps env) ρ i h → k ≡ h ⊕ˡ (sub v ∷ ys)
         → Rel.φ (Out.rel Rs) k ⊕ˡ ws ≡ ψ (maps env i) h ⊕ˡ (sub v* ∷ ys*) → Fr asRead v v*
      rr {k} ws x un₁ nl₁ i {h} {v} {ys} {v*} {ys*} lv eq eq* with k ≟ᵖ j
      ... | no ne = fair-read (proj₁ FB [] ws x un₁ nl₁ ne) i {h} {v} {ys} {v*} {ys*} lv eq eq*
      ... | yes refl with own-lane RS m un nl i {h} {v} {ys} lv eq
      ...   | w* , us , e₀ , G =
        subst (Fr asRead v) (lane-inj (ψ (maps env i) h) {w*} {v*} {us L.++ ws} {ys*} (trans (sym (lane-dn {Rel.φ (Out.rel Rs) j} {ψ (maps env i) h} {w*} {us} ws e₀)) eq*))
          (G l ls l* ls*)

      pr : ∀ {k e g} ws → srcT k e → Rel.Put (Out.rel Rs) k g → ¬ Own srcT (Rel.Late (Out.rel Rs)) k → Reads (maps env) ρ (j ⊕ˡ (l ∷ ls)) (Rel.φ (Out.rel Rs) j ⊕ˡ (l* ∷ ls*)) k (g ⊕ˡ ws)
      pr ws x pl nw i {h} {v} {ys} {v*} {ys*} lv eq eq* =
        fair-read (proj₂ FB [] ws x pl (λ { refl → nw (_ , m , un , nl) })) i {h} {v} {ys} {v*} {ys*} lv eq eq*

  -- SEEN FROM EVERY LANE OF THE SOURCE'S HOT: a live row's maker and a
  -- put's, and the readers of the lanes each lies in.
  lane-view : ∀ {j} → LiveS j → ∀ y y* → SrcView (j ⊕ [ sub y ]) (ψσ j ⊕ [ sub y* ])
  lane-view {j} (_ , r , un , nl) y y* = subst (SrcView (j ⊕ [ sub y ])) (⊕ˡ-++ (Rel.φ (Out.rel Rs) j) (zs j) [ sub y* ])
    (under-view (src-row r) un nl (sub y) [] (sub (reader* p*)) (ez j L.++ [ sub y* ]))

  row-made : ∀ {j e r r*} → srcT j e → Unpinned e → ¬ Rel.Late (Out.rel Rs) j
           → MadeS j r (Rel.φ (Out.rel Rs) j) r* → Seen asRoot r r*
  row-made x un nl mk = mkSeen λ l y y* → SrcView.row-mk (lane-view l y y*) x un nl mk

  put-made : ∀ {j e l r r*} → srcT j e → Rel.Put (Out.rel Rs) j l → MadeS j r l r* → Seen asRoot r r*
  put-made x pl mk = mkSeen λ l y y* → SrcView.put-mk (lane-view l y y*) x pl mk

  row-read : ∀ {j e} ws → srcT j e → Unpinned e → ¬ Rel.Late (Out.rel Rs) j → Readers j (Rel.φ (Out.rel Rs) j ⊕ˡ ws)
  row-read ws x un nl i {h} {v} {ys} {v*} {ys*} lv eq eq* = mkSeen λ l y y* → SrcView.row-rd (lane-view l y y*) ws x un nl i {h} {v} {ys} {v*} {ys*} lv eq eq*

  put-read : ∀ {j e l} ws → srcT j e → Rel.Put (Out.rel Rs) j l → ¬ Own srcT (Rel.Late (Out.rel Rs)) j → Readers j (l ⊕ˡ ws)
  put-read ws x pl nw i {h} {v} {ys} {v*} {ys*} lv eq eq* = mkSeen λ l y y* → SrcView.put-rd (lane-view l y y*) ws x pl nw i {h} {v} {ys} {v*} {ys*} lv eq eq*

  -- So a reader or a maker is seen as it was, from anywhere.
  made-up : ∀ {f f* b r r*} → ¬ b ≡ asRow → Fair (maps env) ρ f f* b r r* → Seen b r r* → Fair (Ψ′ Rs) ρ′ f f* b r r*
  made-up nr F S = extend F (λ e → ⊥-elim (nr e)) (λ lj y y* → fair-ord (sees S lj y y*))
    (λ i {h} {x} {ys} {x*} {ys*} → seen-read S i {h} {x} {ys} {x*} {ys*}) (seen-make S)

  -- What made a source row's instant, or its put's, so seen.
  src-mk : ∀ {w w*} → SrcView w w* → ∀ {j m} → Cue (Ψ′ Rs) ρ′ (here refl) j m
         → ∀ {t c r r*} → instantOf j ≡ cascade t r c → instantOf m ≡ cascade t r* c → Fair (Ψ′ Rs) ρ′ w w* asRoot r r*
  src-mk V {j} (inj₁ ((_ , r , un , nl) , refl)) {t} {c} e e* =
    let mk = t , c , e , trans (sym (inst-ˡ (Rel.φ (Out.rel Rs) j) (zs j))) e*
    in made-up (λ ()) (SrcView.row-mk V (src-row r) un nl mk) (row-made (src-row r) un nl mk)
  src-mk V {j} (inj₂ ((_ , r) , (l , (pl , _) , _ , refl))) {t} {c} e e* =
    let mk = t , c , e , trans (sym (inst-ˡ l (annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) p* l))) e*
    in made-up (λ ()) (SrcView.put-mk V (src-row r) pl mk) (put-made (src-row r) pl mk)

  src-linked : ∀ {j m} → Cue (Ψ′ Rs) ρ′ (here refl) j m → Linked j m
  src-linked {j} (inj₁ ((_ , r , un , nl) , refl)) = linked-r* (RestAt.linked RS (src-row r) un nl) (zs j)
  src-linked (inj₂ ((_ , r) , (l , (pl , _) , _ , refl))) =
    linked-r* (fair-link (proj₂ (RestAt.fair-apart RS ct-body-src-good) [] [] (src-row r) pl _)) (annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) p* l)

  -- No source row lies in another's lane; in an old hot's, whatever sees
  -- the source's rows sees its reader.
  src-lanes : ∀ {w w*} → SrcView w w* → ∀ {j m} → Cue (Ψ′ Rs) ρ′ (here refl) j m → Reads (Ψ′ Rs) ρ′ w w* j m
  src-lanes V {j} c (here refl) {h} {v} {ys} (_ , r , _) eq _ =
    ⊥-elim (Rel.flat (Out.rel Rs) (src-row r) (subst (λ z → srcT z (proj₁ cr)) (trans eq (⊕ˡ-⊕ h (sub v ∷ ys))) (src-row (proj₂ cr)))) where cr = cue-row {Ψ = Ψ′ Rs} {ρ = ρ′} {here refl} c
  src-lanes V {j} (inj₁ ((_ , r , un , nl) , refl)) (there i) {h} {v} {ys} {v*} {ys*} lv eq eq* =
    made-up (λ ()) (SrcView.row-rd V (zs j) (src-row r) un nl i {h} {v} {ys} {v*} {ys*} lv eq eq*)
      (row-read (zs j) (src-row r) un nl i {h} {v} {ys} {v*} {ys*} lv eq eq*)
  src-lanes V {j} (inj₂ ((_ , r) , (l , (pl , _) , hid , refl))) (there i) {h} {v} {ys} {v*} {ys*} lv eq eq* =
    made-up (λ ()) (SrcView.put-rd V ws (src-row r) pl nw i {h} {v} {ys} {v*} {ys*} lv eq eq*)
      (put-read ws (src-row r) pl nw i {h} {v} {ys} {v*} {ys*} lv eq eq*)
    where
      ws = annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) p* l
      nw : ¬ Own srcT (Rel.Late (Out.rel Rs)) j
      nw (_ , r′ , un′ , nl′) = nl′ (hid r′ un′)

  -- THE HOTS SEEN from a pair that sees the source's rows and the hots
  -- in scope: an old hot row lies in no lane of the source's, no source
  -- row leading it.
  abroad-at : ∀ {w w*} → SrcView w w* → Abroad (maps env) ρ w w* → Abroad (Ψ′ Rs) ρ′ w w*
  abroad-at {w} {w*} V Ab = mkAbroad mk rd
    where
      mk : ∀ {X} (i : X ∈ A ∷ Γ) {h m} → Cue (Ψ′ Rs) ρ′ i h m → ∀ {t l r r*} → instantOf h ≡ cascade t r l → instantOf m ≡ cascade t r* l → Fair (Ψ′ Rs) ρ′ w w* asRoot r r*
      mk (here refl) c      = src-mk V c
      mk (there i)   c e e* = up (proj₂ (hots src-seat i c) e e*) (makers Ab i c e e*)

      rd : ∀ {X} (i : X ∈ A ∷ Γ) {h m} → Cue (Ψ′ Rs) ρ′ i h m → Reads (Ψ′ Rs) ρ′ w w* h m
      rd (here refl) c j {h} {x} {ys} {x*} {ys*} = src-lanes V c j {h} {x} {ys} {x*} {ys*}
      rd (there i) c (here refl) {h} {x} {ys} (_ , r , _) eq _ =
        ⊥-elim (row-free n s (lw env) (admits-step (lw env) a) (src-row r) i (proj₂ (cue-row {Ψ = maps env} {ρ = ρ} {i} c)) (subst (h ⊑_) (sym eq) (⊑-⊕ˡ h (sub x ∷ ys))))
      rd (there i) c (there j) {h} {x} {ys} {x*} {ys*} l e e* =
        up (lanes src-seat i c j {h} {x} {ys} {x*} {ys*} l e e*) (readers Ab i c j {h} {x} {ys} {x*} {ys*} l e e*)

  -- From one the source is another part of.
  abroad-up : ∀ {w w*} → Good (maps env) ρ A1 A1* w w* → Abroad (Ψ′ Rs) ρ′ w w*
  abroad-up G = abroad-at (good-view G) (beyond G)

  body-good : ∀ {w w*} → Good (maps env) ρ p p* w w* → Good (Ψ′ Rs) ρ′ A0 A0* w w*
  body-good G = good (fair-up (there′ G)) (up (ct-sib-fair (λ ())) (fair-ext [ ix 0 ] [ ix 0 ] (back G))) (abroad-up (src-good G))

  -- Each source row is shown, or put: a late one, or a pin.
  src-cued : ∀ {j e} → TR (proper σ) j e → Σ Pos (Cue (Ψ′ Rs) ρ′ (here refl) j)
  src-cued {j} {pin r} m with Corr.pin→ (Rel.corr (Out.rel Rs)) (src-row m)
  ... | (l , q , y , pl , _) , _ = _ , inj₂ ((_ , m) , l , (pl , _ , y) , (λ z un → ⊥-elim (subst Unpinned (Rel.func (Out.rel Rs) z (src-row m)) un)) , refl)
  src-cued {j} {out v} m with Corr.row→ (Rel.corr (Out.rel Rs)) (src-row m) _
  ... | inj₁ (_ , nl) = _ , inj₁ ((_ , m , _ , nl) , refl)
  ... | inj₂ (() , _)
  src-cued {j} {ES.end} m with Corr.row→ (Rel.corr (Out.rel Rs)) (src-row m) _
  ... | inj₁ (_ , nl) = _ , inj₁ ((_ , m , _ , nl) , refl)
  ... | inj₂ (() , _)
  src-cued {j} {skip} m with Corr.row→ (Rel.corr (Out.rel Rs)) (src-row m) _
  ... | inj₁ (_ , nl) = _ , inj₁ ((_ , m , _ , nl) , refl)
  ... | inj₂ (_ , lt , (l , _ , y , pl) , _) = _ , inj₂ ((_ , m) , l , (pl , _ , y) , (λ _ _ → lt) , refl)

  -- No source row's lane holds the body, before the whole source and
  -- leading none of its rows.
  src-held : ∀ {j e v ys} ws → TR (proper σ) j e → ¬ A0 ⊕ˡ ws ≡ j ⊕ˡ (sub v ∷ ys)
  src-held {j} {_} {v} {ys} ws m eq with lane-or-over A0 ws {j} {v} {ys} eq
  ... | inj₁ (ys′ , e) = before-lane {A0} {A1} {j} {v} {ys′} (Equivalence.from T-≡ (<ᵖ-part p {ix 0} {ix 1} [] [] refl)) (after-ok (3 + leaves n) (defers n) s A1 (src-row m)) e
  ... | inj₂ le        = sib-apart (proj₁ a) (λ ()) (inW (InvAt.world (tab-at n s (lw env) (admits-step (lw env) a)) (src-row m))) le

  -- THE BODY'S SUBSCRIPTION, SEATED WITH THE SOURCE'S HOT IN SCOPE: in
  -- no lane of the source's, its readers carried, and each source row's
  -- maker seen.
  body-seat : Seated (Ψ′ Rs) ρ′ A0 A0*
  body-seat = seated (mkClears pt cl) il (λ e e* → up (fair-root F e e*) (roots s0 e e*)) (λ i c → lk′ i c , makers Ab i c) (readers Ab) ov cu he
    where
      F  = ct-sib-fair (λ ())
      s0 = seat-dn [ ix 0 ] [ ix 0 ] (seat-of lk)
      Ab = abroad-up ct-body-src-good

      lk′ : ∀ {X} (i : X ∈ A ∷ Γ) {h m} → Cue (Ψ′ Rs) ρ′ i h m → Linked h m
      lk′ (here refl) c = src-linked c
      lk′ (there i)   c = proj₁ (hots s0 i c)

      pt : asRow ≡ asRow → ∀ {X} (i : X ∈ A ∷ Γ) {h m} → Hid (lookup ρ′ i) (Ψ′ Rs i) h m → Aside h m A0 A0*
      pt _ (here refl) = src-aside F
      pt _ (there i)   = puts (clears s0) refl i

      ords : ∀ {j} → LiveS j → ∀ x x* → Order asRow A0 A0* (j ⊕ [ sub x ]) (ψσ j ⊕ [ sub x* ])
      ords = twin-src F

      cl : ∀ {X} (i : X ∈ A ∷ Γ) {h} → Live (Ψ′ Rs) ρ′ i h → (∀ v ys → ¬ A0 ≡ h ⊕ˡ (sub v ∷ ys))
         → ∀ x x* → Order asRow A0 A0* (h ⊕ [ sub x ]) (ψ (Ψ′ Rs i) h ⊕ [ sub x* ])
      cl (here refl) l _  = ords l
      cl (there i)   l nl = clear (clears s0) i l nl

      il : ∀ {X} (i : X ∈ A ∷ Γ) {h v ys} → Live (Ψ′ Rs) ρ′ i h → A0 ≡ h ⊕ˡ (sub v ∷ ys)
         → Σ Pos λ v* → Σ (L.List Label) λ ys* → (A0* ≡ ψ (Ψ′ Rs i) h ⊕ˡ (sub v* ∷ ys*)) × Fair (Ψ′ Rs) ρ′ A0 A0* asRead v v*
      il (here refl) {h} {v} {ys} l e = ⊥-elim (no-lane {asRow} {A0} {A0*} {h} {v} {ys} (ords l) e)
      il (there i) {h} {v} {ys} l e with in-lane s0 i {h} {v} {ys} l e
      ... | v* , ys* , e* , G =
        let F′ = fair-read F i {h} {v} {ys} {v*} {ys*} l e e* in v* , ys* , e* , up F′ G

      ov : ∀ {X} (i : X ∈ A ∷ Γ) {h} → Live (Ψ′ Rs) ρ′ i h → h ⊑ A0 → Σ Pos λ v → Σ (L.List Label) λ ys → A0 ≡ h ⊕ˡ (sub v ∷ ys)
      ov (here refl) {h} (_ , r , _) le =
        ⊥-elim (≺-irrefl {A0} (≺-≼-≺ {A0} {h} {A0} (≺-≼-≺ {A0} {A1} {h} (Equivalence.from T-≡ (<ᵖ-part p {ix 0} {ix 1} [] [] refl)) (after-ok (3 + leaves n) (defers n) s A1 (src-row r))) (⊑-≼ le)))
      ov (there i) {h} l le = over s0 i {h} l le

      cu : ∀ {X} (i : X ∈ A ∷ Γ) {h e} → TR (lookup ρ′ i) h e → Σ Pos (Cue (Ψ′ Rs) ρ′ i h)
      cu (here refl) = src-cued
      cu (there i)   = cued s0 i

      he : ∀ {X} (i : X ∈ A ∷ Γ) {h e v ys} ws → TR (lookup ρ′ i) h e → A0 ⊕ˡ ws ≡ h ⊕ˡ (sub v ∷ ys) → Live (Ψ′ Rs) ρ′ i h
      he (here refl) {h} {_} {v} {ys} ws r e = ⊥-elim (src-held {h} {_} {v} {ys} ws r e)
      he (there i)   {h} {_} {v} {ys} ws r e = held s0 i {h} {_} {v} {ys} ws r e

  -- THE BODY IS LINKED AS THE CONNECT IS, and seated.
  body-lk : LinkedOn (Ψ′ Rs) ρ′ A0 A0*
  body-lk = linked-r (linked-l (proj₁ lk) (ix 0)) (ix 0) , body-seat
