{-# OPTIONS --guardedness #-}

-- A PAIR SEEN AS ANOTHER PART'S.  What the parts of a stream keep of a
-- pair standing outside them: it is ordered against their subscription
-- and against every reader's lane as its image is, and so is each reader
-- whose lane it lies in.  Lanes are the unit, never their rows: a row of
-- a hot may lead a position another of its readers makes, so a pair is
-- ordered against what is subscribed under a row, not against the row.
module simultaneous.TableFair where

open import Data.Bool using (Bool; true; false; T)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (there)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; Label; root; _≟ᵖ_; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Unpinned)
open import denotation.Laws.Worlds using (_⊑_)
open import denotation.Laws.Modulus using (≼-refl)
import quickcheck.Tabled as Tb
open import simultaneous.PosDown using (lane-dn; lane-or-over; tw-ah)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; OkAt)
open import simultaneous.TableDen using (HotsLive; Maps; Tied)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.TablePos using (Linked; Order; Twin; _⊕ˡ_; lane-inj; late; linked-l*; linked-r*; ord-down; twin-ext; ψ;
  ⊑ˡ-up)
open import simultaneous.HorizonCorr using (Own)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

-- A hot's rows that carry an image at a cut.
Live : ∀ {Γ X} → Maps Γ → (ℕ → All Tb.Listed Γ) → ℕ → X ∈ Γ → Pos → Set
Live Ψ ρ N i = Own (Rows (lookup (ρ N) i)) (late (Ψ i N))

-- Leading no hot row.
record Fresh {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (N : ℕ) (w : Pos) : Set₁ where
  constructor mkFresh
  field leads : ∀ {X} (i : X ∈ Γ) {h} → Live Ψ ρ N i h → ¬ w ⊑ h
open Fresh public

-- Ordered against every reader's lane as its image is, but those under a
-- row it lies in a lane of or leads.
record Clears {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (N : ℕ) (b : Bool) (u u* : Pos) : Set₁ where
  constructor mkClears
  field clear : ∀ {X} (i : X ∈ Γ) {h} → Live Ψ ρ N i h → (∀ x ys → ¬ u ≡ h ⊕ˡ (sub x ∷ ys)) → ¬ u ⊑ h
              → ∀ x x* → Order b u u* (h ⊕ [ sub x ]) (ψ (Ψ i N) h ⊕ [ sub x* ])
open Clears public

-- Under each lane's image where it is under the lane.
record Lanes {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (N : ℕ) (u u* : Pos) : Set₁ where
  constructor mkLanes
  field under : ∀ {X} (i : X ∈ Γ) {h x ys} → Live Ψ ρ N i h → u ≡ h ⊕ˡ (sub x ∷ ys)
              → Σ Pos λ x* → Σ (List Label) λ ys* → u* ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ys*)
open Lanes public

-- A PAIR SEEN FROM A SUBSCRIPTION AS ANOTHER PART'S, at a cut: tied,
-- ordered against the subscription and every lane it lies in none of as
-- its image is; and where it lies in one, the lane's reader so seen too.
-- A placement (`b` false) is ordered forward only.
data Fair {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (N : ℕ) (p p* : Pos) (b : Bool) (u u* : Pos) : Set₁ where
  fair : Order b u u* p p*
       → Tied b u u*
       → Clears Ψ ρ N b u u*
       → Lanes Ψ ρ N u u*
       → (∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live Ψ ρ N i h → u ≡ h ⊕ˡ (sub x ∷ ys) → u* ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ys*)
          → Fair Ψ ρ N p p* true x x*)
       → (∀ {X} (i : X ∈ Γ) {h x ys} → Live Ψ ρ N i h → u ≡ h ⊕ˡ (sub x ∷ ys) → Fresh Ψ ρ N x)
       → Fair Ψ ρ N p p* b u u*

module _ {Γ} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {N : ℕ} where

  fair-ord : ∀ {p p* b u u*} → Fair Ψ ρ N p p* b u u* → Order b u u* p p*
  fair-ord (fair o _ _ _ _ _) = o

  fair-read : ∀ {p p* b u u*} → Fair Ψ ρ N p p* b u u* → ∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live Ψ ρ N i h → u ≡ h ⊕ˡ (sub x ∷ ys)
            → u* ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ys*) → Fair Ψ ρ N p p* true x x*
  fair-read (fair _ _ _ _ rf _) = rf

  fair-fresh : ∀ {p p* b u u*} → Fair Ψ ρ N p p* b u u* → ∀ {X} (i : X ∈ Γ) {h x ys} → Live Ψ ρ N i h → u ≡ h ⊕ˡ (sub x ∷ ys) → Fresh Ψ ρ N x
  fair-fresh (fair _ _ _ _ _ rs) = rs

  -- Seen from another subscription, where each reader of its lanes is.
  fair-to : ∀ {p p* q q*} → (∀ {x x*} → Fair Ψ ρ N p p* true x x* → Fresh Ψ ρ N x → Twin x x* q q*)
          → ∀ {b u u*} → Order b u u* q q* → Fair Ψ ρ N p p* b u u* → Fair Ψ ρ N q q* b u u*
  fair-to c o (fair _ td cl la rf rs) =
    fair o td cl la (λ i {h} {x} {ys} {x*} {ys*} l e e* → fair-to c (c (rf i {h} {x} {ys} {x*} {ys*} l e e*) (rs i {h} {x} {ys} l e)) (rf i {h} {x} {ys} {x*} {ys*} l e e*)) rs

  -- Seen alike from one down any walk.
  fair-dn : ∀ {p p*} zs zs* → ∀ {b u u*} → Fair Ψ ρ N p p* b u u* → Fair Ψ ρ N (p ⊕ˡ zs) (p* ⊕ˡ zs*) b u u*
  fair-dn zs zs* {b} {u} {u*} F =
    fair-to (λ {x} {x*} G _ → ord-down {true} {x} {x*} zs zs* (fair-ord G)) (ord-down {b} {u} {u*} zs zs* (fair-ord F)) F

  -- A pair fair as a row is fair as a placement.
  fair-tf : ∀ {p p* u u*} → Fair Ψ ρ N p p* true u u* → Fair Ψ ρ N p p* false u u*
  fair-tf {u* = u*} (fair o td cl la rf rs) = fair (tw-ah o) (u* , td , ≼-refl {u*}) (mkClears λ i l nl nu x x* → tw-ah (clear cl i l nl nu x x*)) la rf rs

  -- What leads no hot row keeps its lanes down any walk.
  clears-ext : ∀ {u u*} zs zs* → Fresh Ψ ρ N u → Clears Ψ ρ N true u u* → Clears Ψ ρ N true (u ⊕ˡ zs) (u* ⊕ˡ zs*)
  clears-ext {u} zs zs* fr cl = mkClears λ i {h} l nl _ x x* → twin-ext zs zs* [] [] (clear cl i l (λ v ys e → nl v (ys L.++ zs) (lane-dn {u} {h} {v} {ys} zs e)) (leads fr i l) x x*)

  -- A lane its descendant lies in is one of its own.
  lane-back : ∀ {u} zs → Fresh Ψ ρ N u → ∀ {X} (i : X ∈ Γ) {h x ys} → Live Ψ ρ N i h → u ⊕ˡ zs ≡ h ⊕ˡ (sub x ∷ ys)
            → Σ (List Label) λ ys′ → u ≡ h ⊕ˡ (sub x ∷ ys′)
  lane-back {u} zs fr i {h} {x} {ys} l e with lane-or-over u zs {h} {x} {ys} e
  ... | inj₁ r  = r
  ... | inj₂ le = ⊥-elim (leads fr i l le)

  lanes-ext : ∀ {u u*} zs zs* → Fresh Ψ ρ N u → Lanes Ψ ρ N u u* → Lanes Ψ ρ N (u ⊕ˡ zs) (u* ⊕ˡ zs*)
  under (lanes-ext {u} {u*} zs zs* fr la) i {h} {x} {ys} l e with lane-back zs fr i {h} {x} {ys} l e
  ... | ys′ , e′ with under la i {h} {x} {ys′} l e′
  ...   | x* , ys* , e* = x* , ys* L.++ zs* , lane-dn {u*} {ψ (Ψ i N) h} {x*} {ys*} zs* e*

  fresh-ext : ∀ {u} zs → Fresh Ψ ρ N u → Fresh Ψ ρ N (u ⊕ˡ zs)
  fresh-ext zs fr = mkFresh λ i l u → leads fr i l (⊑ˡ-up zs u)

  -- A descendant's reader, named by its image, is the pair's own.
  lane-same : ∀ {u u*} zs* → Lanes Ψ ρ N u u* → ∀ {X} (i : X ∈ Γ) {h x ys′ x* ys*} → Live Ψ ρ N i h → u ≡ h ⊕ˡ (sub x ∷ ys′)
            → u* ⊕ˡ zs* ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ys*) → Σ (List Label) λ ws → u* ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ws)
  lane-same {u} {u*} zs* la i {h} {x} {ys′} {x*} {ys*} l e e* with under la i {h} {x} {ys′} l e
  ... | w* , ws* , ew = ws* , subst (λ a → u* ≡ ψ (Ψ i N) h ⊕ˡ (sub a ∷ ws*)) (lane-inj (ψ (Ψ i N) h) {w*} {x*} {ws* L.++ zs*} {ys*} (trans (sym (lane-dn {u*} {ψ (Ψ i N) h} {w*} {ws*} zs* ew)) e*)) ew

  -- Down any walk a pair leading no hot row is seen as it is.
  fair-ext : ∀ {p p* u u*} zs zs* → Fresh Ψ ρ N u → Fair Ψ ρ N p p* true u u* → Fair Ψ ρ N p p* true (u ⊕ˡ zs) (u* ⊕ˡ zs*)
  fair-ext {p} {p*} {u} {u*} zs zs* fr (fair o td cl la rf rs) =
    fair (twin-ext zs zs* [] [] o) (linked-l* (linked-r* td zs*) zs) (clears-ext zs zs* fr cl) (lanes-ext {u} {u*} zs zs* fr la) rf′ rs′
    where
      rf′ : ∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live Ψ ρ N i h → u ⊕ˡ zs ≡ h ⊕ˡ (sub x ∷ ys) → u* ⊕ˡ zs* ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ys*)
          → Fair Ψ ρ N p p* true x x*
      rf′ i {h} {x} {ys} {x*} {ys*} l e e* with lane-back zs fr i {h} {x} {ys} l e
      ... | ys′ , e′ with lane-same zs* la i {h} {x} {ys′} {x*} {ys*} l e′ e*
      ...   | ws , ew = rf i {h} {x} {ys′} {x*} {ws} l e′ ew
      rs′ : ∀ {X} (i : X ∈ Γ) {h x ys} → Live Ψ ρ N i h → u ⊕ˡ zs ≡ h ⊕ˡ (sub x ∷ ys) → Fresh Ψ ρ N x
      rs′ i {h} {x} {ys} l e with lane-back zs fr i {h} {x} {ys} l e
      ... | ys′ , e′ = rs i {h} {x} {ys′} l e′

-- Seen with a hot fewer.
fresh-wk : ∀ {Γ X} {Ψ : Maps (X ∷ Γ)} {t : ℕ → Tb.Listed X} {ρ : ℕ → All Tb.Listed Γ} {N x}
         → Fresh Ψ (λ N′ → t N′ ∷ ρ N′) N x → Fresh (λ i → Ψ (there i)) ρ N x
fresh-wk f = mkFresh λ i → leads f (there i)

fair-wk : ∀ {Γ X} {Ψ : Maps (X ∷ Γ)} {t : ℕ → Tb.Listed X} {ρ : ℕ → All Tb.Listed Γ} {N p p* b u u*}
        → Fair Ψ (λ N′ → t N′ ∷ ρ N′) N p p* b u u* → Fair (λ i → Ψ (there i)) ρ N p p* b u u*
fair-wk (fair o td cl la rf rs) =
  fair o td (mkClears λ i {h} → clear cl (there i) {h}) (mkLanes λ i {h} {x} {ys} → under la (there i) {h} {x} {ys})
    (λ i {h} {x} {ys} {x*} {ys*} l e e* → fair-wk (rf (there i) {h} {x} {ys} {x*} {ys*} l e e*))
    (λ i {h} {x} {ys} l e → fresh-wk (rs (there i) {h} {x} {ys} l e))

------------------------------------------------------------------------
-- A subscription among the lanes

-- A SUBSCRIPTION SEES EACH READER WHOSE LANE IT LIES UNDER as another
-- part's, is ordered against every other lane as its image is, and leads
-- no hot row.
record Seated {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (N : ℕ) (y y* : Pos) : Set₁ where
  constructor seated
  field
    clears : Clears Ψ ρ N true y y*
    in-lane : ∀ {X} (i : X ∈ Γ) {h v ys} → Live Ψ ρ N i h → y ≡ h ⊕ˡ (sub v ∷ ys)
            → Σ Pos λ v* → Σ (List Label) λ ys* → (y* ≡ ψ (Ψ i N) h ⊕ˡ (sub v* ∷ ys*)) × Fair Ψ ρ N y y* true v v* × Fresh Ψ ρ N v
    free : Fresh Ψ ρ N y
open Seated public

module _ {Γ} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {N : ℕ} where

  seat-lanes : ∀ {y y*} → Seated Ψ ρ N y y* → Lanes Ψ ρ N y y*
  seat-lanes s = mkLanes λ i {h} {x} {ys} l e → let (v* , ys* , e* , _) = in-lane s i {h} {x} {ys} l e in v* , ys* , e*

  -- So down any walk.
  seat-dn : ∀ {y y*} zs zs* → Seated Ψ ρ N y y* → Seated Ψ ρ N (y ⊕ˡ zs) (y* ⊕ˡ zs*)
  seat-dn {y} {y*} zs zs* s = seated (clears-ext zs zs* (free s) (clears s)) il (fresh-ext zs (free s))
    where
      il : ∀ {X} (i : X ∈ Γ) {h v ys} → Live Ψ ρ N i h → y ⊕ˡ zs ≡ h ⊕ˡ (sub v ∷ ys)
         → Σ Pos λ v* → Σ (List Label) λ ys* → (y* ⊕ˡ zs* ≡ ψ (Ψ i N) h ⊕ˡ (sub v* ∷ ys*)) × Fair Ψ ρ N (y ⊕ˡ zs) (y* ⊕ˡ zs*) true v v* × Fresh Ψ ρ N v
      il i {h} {v} {ys} l e with lane-back zs (free s) i {h} {v} {ys} l e
      ... | ys′ , e′ with in-lane s i {h} {v} {ys′} l e′
      ...   | v* , ys* , e* , F , fr = v* , ys* L.++ zs* , lane-dn {y*} {ψ (Ψ i N) h} {v*} {ys*} zs* e* , fair-dn zs zs* F , fr

  -- The reader of a lane, given its image.
  seat-at : ∀ {y y*} → Seated Ψ ρ N y y* → ∀ {X} (i : X ∈ Γ) {h v ys v* ys*} → Live Ψ ρ N i h
          → y ≡ h ⊕ˡ (sub v ∷ ys) → y* ≡ ψ (Ψ i N) h ⊕ˡ (sub v* ∷ ys*) → Fair Ψ ρ N y y* true v v*
  seat-at {y} {y*} s i {h} {v} {ys} {v*} {ys*} l e e* with in-lane s i {h} {v} {ys} l e
  ... | w* , ws* , ew , F , _ = subst (Fair Ψ ρ N y y* true v) (lane-inj (ψ (Ψ i N) h) {w*} {v*} {ws*} {ys*} (trans (sym ew) e*)) F

  -- A SEATED SUBSCRIPTION SEEN FROM ANOTHER, twin to it and to each
  -- reader it sees.
  seat-view : ∀ {y y* w w*} → Seated Ψ ρ N y y* → Linked y y* → Twin y y* w w*
            → (∀ {x x*} → Fair Ψ ρ N y y* true x x* → Fresh Ψ ρ N x → Twin x x* w w*) → Fair Ψ ρ N w w* true y y*
  seat-view {y} {y*} {w} {w*} s lk tw c = fair tw lk (clears s) (seat-lanes s) rf fr
    where
      fr : ∀ {X} (i : X ∈ Γ) {h x ys} → Live Ψ ρ N i h → y ≡ h ⊕ˡ (sub x ∷ ys) → Fresh Ψ ρ N x
      fr i {h} {x} {ys} l e with in-lane s i {h} {x} {ys} l e
      ... | _ , _ , _ , _ , f = f
      rf : ∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live Ψ ρ N i h → y ≡ h ⊕ˡ (sub x ∷ ys) → y* ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ys*) → Fair Ψ ρ N w w* true x x*
      rf i {h} {x} {ys} {x*} {ys*} l e e* =
        let F = seat-at s i {h} {x} {ys} {x*} {ys*} l e e*
        in fair-to c (c F (fr i {h} {x} {ys} l e)) F

-- Seated with a hot fewer.
seat-wk : ∀ {Γ X} {Ψ : Maps (X ∷ Γ)} {t : ℕ → Tb.Listed X} {ρ : ℕ → All Tb.Listed Γ} {N y y*}
        → Seated Ψ (λ N′ → t N′ ∷ ρ N′) N y y* → Seated (λ i → Ψ (there i)) ρ N y y*
seat-wk {Γ} {Ψ = Ψ} {t} {ρ} {N} {y} {y*} s = seated (mkClears λ i {h} → clear (clears s) (there i) {h}) il (fresh-wk (free s))
  where
    il : ∀ {X} (i : X ∈ Γ) {h v ys} → Live (λ i → Ψ (there i)) ρ N i h → y ≡ h ⊕ˡ (sub v ∷ ys)
       → Σ Pos λ v* → Σ (List Label) λ ys* → (y* ≡ ψ (Ψ (there i) N) h ⊕ˡ (sub v* ∷ ys*)) × Fair (λ i → Ψ (there i)) ρ N y y* true v v* × Fresh (λ i → Ψ (there i)) ρ N v
    il i {h} {v} {ys} l e with in-lane s (there i) {h} {v} {ys} l e
    ... | v* , ys* , e* , F , fr = v* , ys* , e* , fair-wk F , fresh-wk fr

-- Linked, every hot in scope related, and seated, at the cuts a
-- subscription is aligned at: a lane's pair is read off its source's
-- row, so it is linked only where that row is, and a reader is related
-- only where its hot's source is.
LinkedOn : ∀ {Γ} → Maps Γ → (ℕ → All Tb.Listed Γ) → (ℕ → Set) → Pos → Pos → Set₁
LinkedOn Ψ ρ Sp y y* = ∀ N ⦃ _ : OkAt Sp N ⦄ → Linked y y* × HotsLive Ψ N × Seated Ψ ρ N y y*

lv-of : ∀ {Γ} {Ψ : Maps Γ} {ρ Sp y y*} → LinkedOn Ψ ρ Sp y y* → ∀ N ⦃ _ : OkAt Sp N ⦄ → HotsLive Ψ N
lv-of lk N = proj₁ (proj₂ (lk N))

seat-of : ∀ {Γ} {Ψ : Maps Γ} {ρ Sp y y*} → LinkedOn Ψ ρ Sp y y* → ∀ N ⦃ _ : OkAt Sp N ⦄ → Seated Ψ ρ N y y*
seat-of lk N = proj₂ (proj₂ (lk N))

-- Down any walk.
linked-on : ∀ {Γ} {Ψ : Maps Γ} {ρ Sp y y*} zs zs* → LinkedOn Ψ ρ Sp y y* → LinkedOn Ψ ρ Sp (y ⊕ˡ zs) (y* ⊕ˡ zs*)
linked-on zs zs* lk N = linked-l* (linked-r* (proj₁ (lk N)) zs*) zs , proj₁ (proj₂ (lk N)) , seat-dn zs zs* (proj₂ (proj₂ (lk N)))

------------------------------------------------------------------------
-- Two subscriptions, each another part's from the other

record Good {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (N : ℕ) (f f* w w* : Pos) : Set₁ where
  constructor good
  field
    there′ : Fair Ψ ρ N f f* true w w*
    back   : Fair Ψ ρ N w w* true f f*
    fresh′ : Fresh Ψ ρ N w
open Good public

-- Outside a position, or, as a row, leading no hot row.
Free : ∀ {Γ} → Maps Γ → (ℕ → All Tb.Listed Γ) → ℕ → Bool → Pos → Pos → Set₁
Free Ψ ρ N b u z = ¬ u ⊑ z ⊎ (T b × Fresh Ψ ρ N u)

-- Free with a hot fewer.
free-wk : ∀ {Γ X} {Ψ : Maps (X ∷ Γ)} {t : ℕ → Tb.Listed X} {ρ : ℕ → All Tb.Listed Γ} {N b u z}
        → Free Ψ (λ N′ → t N′ ∷ ρ N′) N b u z → Free (λ i → Ψ (there i)) ρ N b u z
free-wk (inj₁ nu)       = inj₁ nu
free-wk (inj₂ (t , fr)) = inj₂ (t , fresh-wk fr)

-- A stream's live rows and its puts, and their descendants, seen from a
-- subscription as another part's: those it keeps.
Parts : ∀ {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) {Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {p p*}
      → Rel Sp P Q p p* → ℕ → Pos → Pos → (Pos → Set) → Set₁
Parts Ψ ρ {P = P} R N w w* Keep =
    (∀ {k e} zs zs* → TR (P N) k e → Unpinned e → ¬ Rel.Late R N k → Keep k → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (Rel.φ R N k ⊕ˡ zs*))
  × (∀ {k e l} zs zs* → TR (P N) k e → Rel.Put R N k l → Keep k → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*))

-- A PAIR ITSELF: linked, ordered against the hots' lanes, and in them,
-- as its image is.
Self : ∀ {Γ} → Maps Γ → (ℕ → All Tb.Listed Γ) → ℕ → Pos → Pos → Set₁
Self Ψ ρ N z z* = Linked z z* × Clears Ψ ρ N true z z* × Lanes Ψ ρ N z z*

self-wk : ∀ {Γ X} {Ψ : Maps (X ∷ Γ)} {t : ℕ → Tb.Listed X} {ρ : ℕ → All Tb.Listed Γ} {N z z*}
        → Self Ψ (λ N′ → t N′ ∷ ρ N′) N z z* → Self (λ i → Ψ (there i)) ρ N z z*
self-wk (l , cl , la) = l , mkClears (λ i {h} → clear cl (there i) {h}) , mkLanes (λ i {h} {x} {ys} → under la (there i) {h} {x} {ys})

-- A BOUNDARY'S PAIR SEEN AS ANOTHER PART'S, as the stream's rows are:
-- over each live row its image leads, or fair to every subscription
-- under it (a connect's burst holds over its own rows); ordered against
-- every pair fair to the stream as a row and its image are; fair to
-- every subscription the stream is another part of; its image over the
-- image of each hot row it leads; and itself linked, ordered against the
-- lanes and in them as its image is.
record BdFair {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (N : ℕ) (p p* : Pos) (L : EmissionSet A) (φ : Pos → Pos) (Late : Pos → Set) (z z* : Pos) : Set₁ where
  constructor bdFair
  field
    over  : ∀ {y} → Own L Late y → z ⊑ y → z* ⊑ φ y
    below : ∀ {y} → Own L Late y → ¬ z ⊑ y → ∀ l ls l* ls* → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ y ⊕ˡ (l* ∷ ls*)) true z z*
    ords  : ∀ {b u u*} → Fair Ψ ρ N p p* b u u* → Free Ψ ρ N b u z → Order b u u* z z*
    apart : ∀ {w w*} → Good Ψ ρ N p p* w w* → Fair Ψ ρ N w w* true z z*
    hots  : ∀ {X} (i : X ∈ Γ) {h} → Live Ψ ρ N i h → z ⊑ h → z* ⊑ ψ (Ψ i N) h
    self  : Self Ψ ρ N z z*
