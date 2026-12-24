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
open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Data.Unit using (tt)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; ix; sub; cascade; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-snoc⁺)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; module Rel)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TablePos using (Ren; ψ; Tab; Mode; asRow; asPut; asRoot; Order; _⊕ˡ_; ⊑-⊕ˡ; ord-down; linked-l; linked-r)
open import simultaneous.TableDen using (Admits; HotsLive)
open import simultaneous.TableFair using (LinkedOn; Live; Fair; fair; mkClears; mkLanes; clear; under; Fresh; mkFresh; leads; fair-dn;
  fair-to; fair-ord; fair-ext; fair-read; fair-fresh; fair-root; Seated; seated; clears; in-lane; free; roots; Off; Loose; leading; made;
  seat-of; seat-dn; Good; good; there′; back; fresh′; Free)
open import simultaneous.TableEnv using (RestAt; Out; EnvR; maps; lw; lw*)
open import simultaneous.TableHot using (annZs; module ConnEnv)
open import simultaneous.ConnPos using (child-off)
open import simultaneous.SibFair using (sib-fair)

-- An order holds the second pair over the first in no case.
ord-over : ∀ b {u u* y y*} → Order b u u* y y* → ¬ y ⊑ u
ord-over asRow  (_ , _ , _ , over , _) = over
ord-over asPut  (_ , _ , _ , over)     = over
ord-over asRoot (_ , _ , over , _)     = over

off-from : ∀ {b u z} → ¬ u ⊑ z → Off b u z
off-from {asRow}  nu = nu
off-from {asPut}  nu = nu
off-from {asRoot} _  = tt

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

  ψσ : ℕ → Pos → Pos
  ψσ N j = Rel.φ (Out.rel Rs) N j ⊕ˡ zs N j

  -- FAIR TO THE SOURCE, ORDERED AGAINST EACH OF ITS ROWS' LANES.
  twin-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u* j} → Fair (maps env) ρ N A1 A1* b u u* → LiveS N j → Free (maps env) ρ N b u j
           → ∀ x x* → Order b u u* (j ⊕ [ sub x ]) (ψσ N j ⊕ [ sub x* ])
  twin-src N {b} {u} {u*} {j} F (e , r , un , nl) fr x x* =
    ord-down {b} {u} {u*} {j} {ψσ N j} [ sub x ] [ sub x* ]
      (ord-down {b} {u} {u*} {j} {Rel.φ (Out.rel Rs) N j} [] (zs N j) (RestAt.twin (Out.rest Rs) N F fr (src-row N r) un nl))

  -- A READER, OR WHAT MADE A ROW, ANOTHER PART'S FROM EVERY LANE of the
  -- source's hot.
  record Seen (N : ℕ) (m : Mode) (x x* : Pos) : Set₁ where
    constructor mkSeen
    field sees : ∀ {j} → LiveS N j → ∀ y y* → Fair (maps env) ρ N (j ⊕ [ sub y ]) (ψσ N j ⊕ [ sub y* ]) m x x*
  open Seen

  -- Each reader of a pair's lanes so seen, and each of its creators.
  Readers : ℕ → Pos → Pos → Set₁
  Readers N u u* = ∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live (maps env) ρ N i h → u ≡ h ⊕ˡ (sub x ∷ ys) → u* ≡ ψ (maps env i N) h ⊕ˡ (sub x* ∷ ys*) → Seen N asRow x x*

  Makers : ℕ → Pos → Pos → Set₁
  Makers N u u* = ∀ {t l r r*} → instantOf u ≡ cascade t r l → instantOf u* ≡ cascade t r* l → Seen N asRoot r r*

  seen-read : ∀ N {m x x*} → Seen N m x x* → Readers N x x*
  seen-read N S i {h} {z} {ys} {z*} {ys*} l e e* = mkSeen λ lj y y* → fair-read (sees S lj y y*) i {h} {z} {ys} {z*} {ys*} l e e*

  seen-make : ∀ N {m x x*} → Seen N m x x* → Makers N x x*
  seen-make N S e e* = mkSeen λ lj y y* → fair-root (sees S lj y y*) e e*

  seen-nu : ∀ N {x x* j} → Seen N asRow x x* → LiveS N j → ¬ x ⊑ j
  seen-nu N {x} {x*} {j} S l le =
    let (_ , _ , nu , _) = fair-ord (sees S l j j) in nu (⊑-trans {x} {j} {j ⊕ [ sub j ]} le (⊑-snoc⁺ j))

  seen-fresh : ∀ N {x x*} → Seen N asRow x x* → Fresh (maps env) ρ N x → Fresh (Ψ′ Rs) ρ′ N x
  seen-fresh N {x} S fr = mkFresh go
    where
      go : ∀ {X} (i : X ∈ A ∷ Γ) {h} → Live (Ψ′ Rs) ρ′ N i h → ¬ x ⊑ h
      go (here refl) l = seen-nu N S l
      go (there i)   l = leads fr i l

  -- A pair ordered against each lane of the source's hot lies in none.
  no-lane : ∀ N {b u u* j v ys} → (Off b u j → ∀ x x* → Order b u u* (j ⊕ [ sub x ]) (ψσ N j ⊕ [ sub x* ])) → ¬ u ≡ j ⊕ˡ (sub v ∷ ys)
  no-lane N {b} {u} {u*} {j} {v} {ys} o refl = ord-over b {u} {u*} {j ⊕ [ sub v ]} {ψσ N j ⊕ [ sub v ]} (o (off-from {b} (child-off j {sub v} {ys})) v v) (⊑-⊕ˡ (j ⊕ [ sub v ]) ys)

  -- SEEN WITH THE SOURCE'S HOT IN SCOPE, the pair ordered against its
  -- lanes and each reader and creator seen from them.
  extend : ∀ N {f f* b u u*} → Fair (maps env) ρ N f f* b u u*
         → (∀ {j} → LiveS N j → Off b u j → ∀ x x* → Order b u u* (j ⊕ [ sub x ]) (ψσ N j ⊕ [ sub x* ]))
         → Readers N u u* → Makers N u u*
         → Fair (Ψ′ Rs) ρ′ N f f* b u u*
  extend N {f} {f*} {b} {u} {u*} (fair o td cl la rf rs ra) ords rds mks = fair o td (mkClears cl′) (mkLanes la′) rf′ rs′ ra′
    where
      cl′ : ∀ {X} (i : X ∈ A ∷ Γ) {h} → Live (Ψ′ Rs) ρ′ N i h → (∀ v ys → ¬ u ≡ h ⊕ˡ (sub v ∷ ys)) → Off b u h
          → ∀ x x* → Order b u u* (h ⊕ [ sub x ]) (ψ (Ψ′ Rs i N) h ⊕ [ sub x* ])
      cl′ (here refl) l _  nu = ords l nu
      cl′ (there i)   l nl nu = clear cl i l nl nu

      la′ : ∀ {X} (i : X ∈ A ∷ Γ) {h x ys} → Live (Ψ′ Rs) ρ′ N i h → u ≡ h ⊕ˡ (sub x ∷ ys)
          → Σ Pos λ x* → Σ (L.List Label) λ ys* → u* ≡ ψ (Ψ′ Rs i N) h ⊕ˡ (sub x* ∷ ys*)
      la′ (here refl) {h} {x} {ys} l e = ⊥-elim (no-lane N {b} {u} {u*} {h} {x} {ys} (ords l) e)
      la′ (there i)   {h} {x} {ys} l e = under la i {h} {x} {ys} l e

      rf′ : ∀ {X} (i : X ∈ A ∷ Γ) {h x ys x* ys*} → Live (Ψ′ Rs) ρ′ N i h → u ≡ h ⊕ˡ (sub x ∷ ys)
          → u* ≡ ψ (Ψ′ Rs i N) h ⊕ˡ (sub x* ∷ ys*) → Fair (Ψ′ Rs) ρ′ N f f* asRow x x*
      rf′ (here refl) {h} {x} {ys} l e _ = ⊥-elim (no-lane N {b} {u} {u*} {h} {x} {ys} (ords l) e)
      rf′ (there i) {h} {x} {ys} {x*} {ys*} l e e* =
        let S = rds i {h} {x} {ys} {x*} {ys*} l e e*
        in extend N (rf i {h} {x} {ys} {x*} {ys*} l e e*) (λ lj _ y y* → fair-ord (sees S lj y y*))
             (λ k {h′} {z} {zs} {z*} {zs*} → seen-read N S k {h′} {z} {zs} {z*} {zs*}) (seen-make N S)

      rs′ : ∀ {X} (i : X ∈ A ∷ Γ) {h x ys} → Live (Ψ′ Rs) ρ′ N i h → u ≡ h ⊕ˡ (sub x ∷ ys) → Fresh (Ψ′ Rs) ρ′ N x
      rs′ (here refl) {h} {x} {ys} l e = ⊥-elim (no-lane N {b} {u} {u*} {h} {x} {ys} (ords l) e)
      rs′ (there i) {h} {x} {ys} l e =
        let (x* , ys* , e*) = under la i {h} {x} {ys} l e
        in seen-fresh N (rds i {h} {x} {ys} {x*} {ys*} l e e*) (rs i {h} {x} {ys} l e)

      ra′ : ∀ {t l r r*} → instantOf u ≡ cascade t r l → instantOf u* ≡ cascade t r* l → Fair (Ψ′ Rs) ρ′ N f f* asRoot r r*
      ra′ e e* =
        let S = mks e e*
        in extend N (ra e e*) (λ lj _ y y* → fair-ord (sees S lj y y*))
             (λ k {h′} {z} {zs} {z*} {zs*} → seen-read N S k {h′} {z} {zs} {z*} {zs*}) (seen-make N S)

  -- A reader fair to the source, leading no hot row, is seen so; and a
  -- creator.
  seen-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {m x x*} → Fair (maps env) ρ N A1 A1* m x x* → Loose (maps env) ρ N m x → Seen N m x x*
  seen-src N F fr = mkSeen λ l y y* → fair-to (λ G fr′ → twin-src N G l (inj₂ fr′) y y*) (twin-src N F l (inj₂ fr) y y*) F

  -- SO WHAT IS FAIR TO THE SOURCE IS SEEN AS IT WAS, FROM ANYWHERE.
  up : ∀ N ⦃ _ : OkAt Sp N ⦄ {f f* b u u*} → Fair (maps env) ρ N A1 A1* b u u* → Fair (maps env) ρ N f f* b u u* → Fair (Ψ′ Rs) ρ′ N f f* b u u*
  up N G F = extend N F (λ l nu → twin-src N G l (inj₁ nu))
    (λ i {h} {x} {ys} {x*} {ys*} l e e* → seen-src N (fair-read G i {h} {x} {ys} {x*} {ys*} l e e*) (leading (fair-fresh G i {h} {x} {ys} l e)))
    (λ e e* → seen-src N (fair-root G e e*) made)

  fresh-up : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair (maps env) ρ N A1 A1* asRow u u* → Fresh (maps env) ρ N u → Fresh (Ψ′ Rs) ρ′ N u
  fresh-up N F fr = seen-fresh N (seen-src N F (leading fr)) fr

  free-up : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u* z} → Fair (maps env) ρ N A1 A1* b u u* → Free (maps env) ρ N b u z → Free (Ψ′ Rs) ρ′ N b u z
  free-up N _ (inj₁ nu)           = inj₁ nu
  free-up N F (inj₂ (leading fr)) = inj₂ (leading (fresh-up N F fr))
  free-up N _ (inj₂ made)         = inj₂ made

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
    (fair-ext [] [ ix 1 ] (free (seat-dn [ ix 1 ] [ ix 1 ] (seat-of lk N))) (sib-fair (proj₁ (lk N)) (seat-of lk N) {0} {1} (λ ()) [] []))
    (free (seat-dn [ ix 0 ] [ ix 0 ] (seat-of lk N)))

  -- Another part from the connect is one from its source and its body.
  src-good : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Good (maps env) ρ N p p* w w* → Good (maps env) ρ N A1 A1* w w*
  src-good N G = good (to-src (there′ G)) (fair-ext (ix 1 ∷ []) (ix 1 ∷ ix 1 ∷ []) (free (seat-of lk N)) (back G)) (fresh′ G)

  body-good : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Good (maps env) ρ N p p* w w* → Good (Ψ′ Rs) ρ′ N A0 A0* w w*
  body-good N G = good (fair-up N (there′ G)) (up N (ct-sib-fair N (λ ())) (fair-ext [ ix 0 ] [ ix 0 ] (free (seat-of lk N)) (back G)))
    (fresh-up N (to-src (there′ G)) (fresh′ G))

  -- A SUBSCRIPTION FAIR TO THE SOURCE, SEATED, IS SEATED WITH ITS HOT IN
  -- SCOPE: in no lane of the source's, its readers carried.
  seat-up : ∀ N ⦃ _ : OkAt Sp N ⦄ {y y*} → Fair (maps env) ρ N A1 A1* asRow y y* → Seated (maps env) ρ N y y* → Seated (Ψ′ Rs) ρ′ N y y*
  seat-up N {y} {y*} F s = seated (mkClears cl) il (fresh-up N F (free s))
    (λ e e* → up N (fair-root F e e*) (roots s e e*))
    where
      ords : ∀ {j} → LiveS N j → ¬ y ⊑ j → ∀ x x* → Order asRow y y* (j ⊕ [ sub x ]) (ψσ N j ⊕ [ sub x* ])
      ords l nu = twin-src N F l (inj₁ nu)

      cl : ∀ {X} (i : X ∈ A ∷ Γ) {h} → Live (Ψ′ Rs) ρ′ N i h → (∀ v ys → ¬ y ≡ h ⊕ˡ (sub v ∷ ys)) → ¬ y ⊑ h
         → ∀ x x* → Order asRow y y* (h ⊕ [ sub x ]) (ψ (Ψ′ Rs i N) h ⊕ [ sub x* ])
      cl (here refl) l _  nu = ords l nu
      cl (there i)   l nl nu = clear (clears s) i l nl nu

      il : ∀ {X} (i : X ∈ A ∷ Γ) {h v ys} → Live (Ψ′ Rs) ρ′ N i h → y ≡ h ⊕ˡ (sub v ∷ ys)
         → Σ Pos λ v* → Σ (L.List Label) λ ys* → (y* ≡ ψ (Ψ′ Rs i N) h ⊕ˡ (sub v* ∷ ys*)) × Fair (Ψ′ Rs) ρ′ N y y* asRow v v* × Fresh (Ψ′ Rs) ρ′ N v
      il (here refl) {h} {v} {ys} l e = ⊥-elim (no-lane N {asRow} {y} {y*} {h} {v} {ys} (ords l) e)
      il (there i) {h} {v} {ys} l e with in-lane s i {h} {v} {ys} l e
      ... | v* , ys* , e* , G , fr =
        let F′ = fair-read F i {h} {v} {ys} {v*} {ys*} l e e* in v* , ys* , e* , up N F′ G , fresh-up N F′ fr

  -- So the body's subscription.
  body-seat : ∀ N ⦃ _ : OkAt Sp N ⦄ → Seated (Ψ′ Rs) ρ′ N A0 A0*
  body-seat N = seat-up N (ct-sib-fair N (λ ())) (seat-dn [ ix 0 ] [ ix 0 ] (seat-of lk N))

  -- THE BODY IS LINKED WHERE THE CONNECT IS: the new hot is its
  -- source's, related at the connect's cuts, and the body seated.
  body-lk : LinkedOn (Ψ′ Rs) ρ′ Sp A0 A0*
  body-lk N ⦃ o ⦄ = linked-r (linked-l (proj₁ (lk N)) (ix 0)) (ix 0) , live′ , body-seat N
    where
      live′ : HotsLive (Ψ′ Rs) N
      live′ (here refl) = o
      live′ (there j)   = proj₁ (proj₂ (lk N)) j
