{-# OPTIONS --safe --guardedness #-}

-- A PAIR SEEN AS ANOTHER PART'S.  What the parts of a stream keep of a
-- pair standing outside them: it is ordered against their subscription
-- and against every reader's lane as its image is, and so is each reader
-- whose lane it lies in.  Lanes are the unit, never their rows: a row of
-- a hot may lead a position another of its readers makes, so a pair is
-- ordered against what is subscribed under a row, not against the row.
module simultaneous.TableFair where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (there)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; Label; root; _≟ᵖ_; sub; _⊕_; cascade)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Unpinned; _≺_)
open import denotation.Laws.Worlds using (_⊑_; ⊑-cmp; ⊑-trans; ⊑-≼; ⊑-snoc⁺)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-≼-≺)
open import quickcheck.Tabled using (Table)
open import simultaneous.PosDown using (Aside; as-ext; lane-dn; lane-or-over; tw-ah; tw-bh)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel)
open import simultaneous.TableDen using (Maps)
open import simultaneous.TableKit using (TR)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TablePos using (HotMap; Mode; asRow; asRead; asPut; asRoot; inst-ˡ; Linked; Order; _⊕ˡ_; lane-inj; late; linked-l*; linked-r*; ord-down; twin-ext; ⊑-⊕ˡ; ψ; π; ⊕ˡ-++; ≺-ˡ)
open import simultaneous.OwnRows using (Own)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

-- A hot's rows that carry an image.
Live : ∀ {Γ X} → Maps Γ → All Table Γ → X ∈ Γ → Pos → Set
Live Ψ ρ i = Own (TR (lookup ρ i)) (late (Ψ i))

-- A hot's row that carries none, where it is put.
Hid : ∀ {X : Set} → Table X → HotMap → Pos → Pos → Set
Hid L h k l = Σ _ (TR L k) × ¬ Own (TR L) (late h) k × π h k l

-- Leading no hot row.
record Fresh {Γ} (Ψ : Maps Γ) (ρ : All Table Γ) (w : Pos) : Set₁ where
  constructor mkFresh
  field leads : ∀ {X} (i : X ∈ Γ) {h} → Live Ψ ρ i h → ¬ w ⊑ h
open Fresh public

-- Ordered against every reader's lane as its image is, but those under a
-- row it lies in a lane of; so a row leads no hot row (`clears-lead`).
-- And a row, against each hot row that is put and not shown: no lane
-- hangs off one, and nothing else tells where it is put.
record Clears {Γ} (Ψ : Maps Γ) (ρ : All Table Γ) (b : Mode) (u u* : Pos) : Set₁ where
  constructor mkClears
  field
    puts  : b ≡ asRow → ∀ {X} (i : X ∈ Γ) {h m} → Hid (lookup ρ i) (Ψ i) h m → Aside h m u u*
    clear : ∀ {X} (i : X ∈ Γ) {h} → Live Ψ ρ i h → (∀ x ys → ¬ u ≡ h ⊕ˡ (sub x ∷ ys))
              → ∀ x x* → Order b u u* (h ⊕ [ sub x ]) (ψ (Ψ i) h ⊕ [ sub x* ])
open Clears public

-- Under each lane's image where it is under the lane.
record Lanes {Γ} (Ψ : Maps Γ) (ρ : All Table Γ) (u u* : Pos) : Set₁ where
  constructor mkLanes
  field under : ∀ {X} (i : X ∈ Γ) {h x ys} → Live Ψ ρ i h → u ≡ h ⊕ˡ (sub x ∷ ys)
              → Σ Pos λ x* → Σ (List Label) λ ys* → u* ≡ ψ (Ψ i) h ⊕ˡ (sub x* ∷ ys*)
open Lanes public

-- A PAIR SEEN FROM A SUBSCRIPTION AS ANOTHER PART'S: linked,
-- ordered against the subscription and every lane it lies in none of as
-- its image is; and so seen too, where it lies in a lane, the lane's
-- reader, and, a step of a timer, what made the timer.  Position order is
-- by tick, then by what made the step: unlinked, a pair at ticks 10 and
-- 20 past a cold's subscription would be fair to the cold, whose row at
-- tick 15 lies after the one and before the other; its creators unseen,
-- so would the cold's own rows.
--
-- REFUTED: ad6252fe `no-later-row`, the creators unseen: no stream with a
--   row past its subscription's instant keeps every such pair
data Fair {Γ} (Ψ : Maps Γ) (ρ : All Table Γ) (p p* : Pos) (b : Mode) (u u* : Pos) : Set₁ where
  fair : Order b u u* p p*
       → Linked u u*
       → Clears Ψ ρ b u u*
       → Lanes Ψ ρ u u*
       → (∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live Ψ ρ i h → u ≡ h ⊕ˡ (sub x ∷ ys) → u* ≡ ψ (Ψ i) h ⊕ˡ (sub x* ∷ ys*)
          → Fair Ψ ρ p p* asRead x x*)
       → (∀ {t l r r*} → instantOf u ≡ cascade t r l → instantOf u* ≡ cascade t r* l → Fair Ψ ρ p p* asRoot r r*)
       → Fair Ψ ρ p p* b u u*

-- WHAT ONE SUBSCRIPTION SEES, ORDERED AGAINST ANOTHER.
Sees : ∀ {Γ} → Maps Γ → All Table Γ → Pos → Pos → Pos → Pos → Set₁
Sees Ψ ρ p p* q q* = ∀ {m x x*} → Fair Ψ ρ p p* m x x* → Order m x x* q q*

module _ {Γ} {Ψ : Maps Γ} {ρ : All Table Γ} where

  fair-ord : ∀ {p p* b u u*} → Fair Ψ ρ p p* b u u* → Order b u u* p p*
  fair-ord (fair o _ _ _ _ _) = o

  fair-link : ∀ {p p* b u u*} → Fair Ψ ρ p p* b u u* → Linked u u*
  fair-link (fair _ td _ _ _ _) = td

  fair-lanes : ∀ {p p* b u u*} → Fair Ψ ρ p p* b u u* → Lanes Ψ ρ u u*
  fair-lanes (fair _ _ _ la _ _) = la

  fair-read : ∀ {p p* b u u*} → Fair Ψ ρ p p* b u u* → ∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live Ψ ρ i h → u ≡ h ⊕ˡ (sub x ∷ ys)
            → u* ≡ ψ (Ψ i) h ⊕ˡ (sub x* ∷ ys*) → Fair Ψ ρ p p* asRead x x*
  fair-read (fair _ _ _ _ rf _) = rf

  -- A row ordered so leads no hot row.
  clears-lead : ∀ {u u*} → Clears Ψ ρ asRow u u* → Fresh Ψ ρ u
  clears-lead {u} cl = mkFresh λ i {h} l le →
    proj₁ (proj₂ (proj₂ (clear cl i l (λ v ys e → ≺-irrefl {h} (≺-≼-≺ {h} {u} {h} (subst (h ≺_) (sym e) (≺-ˡ h (sub v) ys)) (⊑-≼ le))) root root))) (⊑-trans le (⊑-snoc⁺ h))

  fair-root : ∀ {p p* b u u*} → Fair Ψ ρ p p* b u u* → ∀ {t l r r*} → instantOf u ≡ cascade t r l → instantOf u* ≡ cascade t r* l
            → Fair Ψ ρ p p* asRoot r r*
  fair-root (fair _ _ _ _ _ ra) = ra

  -- Seen from another subscription, where each reader of its lanes is.
  fair-to : ∀ {p p* q q*} → Sees Ψ ρ p p* q q*
          → ∀ {b u u*} → Order b u u* q q* → Fair Ψ ρ p p* b u u* → Fair Ψ ρ q q* b u u*
  fair-to c o (fair _ td cl la rf ra) =
    fair o td cl la (λ i {h} {x} {ys} {x*} {ys*} l e e* → fair-to c (c (rf i {h} {x} {ys} {x*} {ys*} l e e*)) (rf i {h} {x} {ys} {x*} {ys*} l e e*))
      (λ e e* → fair-to c (c (ra e e*)) (ra e e*))

  -- Seen alike from one down any walk.
  fair-dn : ∀ {p p*} zs zs* → ∀ {b u u*} → Fair Ψ ρ p p* b u u* → Fair Ψ ρ (p ⊕ˡ zs) (p* ⊕ˡ zs*) b u u*
  fair-dn zs zs* {b} {u} {u*} F =
    fair-to (λ {m} {x} {x*} G → ord-down {m} {x} {x*} zs zs* (fair-ord G)) (ord-down {b} {u} {u*} zs zs* (fair-ord F)) F

  -- A pair fair as a row is fair as a placement.
  fair-tf : ∀ {p p* u u*} → Fair Ψ ρ p p* asRow u u* → Fair Ψ ρ p p* asPut u u*
  fair-tf (fair o td cl la rf ra) = fair (tw-ah o) td (mkClears (λ ()) λ i l nl x x* → tw-ah (clear cl i l nl x x*)) la rf ra

  -- As a reader.
  fair-rd : ∀ {p p* u u*} → Fair Ψ ρ p p* asRow u u* → Fair Ψ ρ p p* asRead u u*
  fair-rd (fair o td cl la rf ra) = fair o td (mkClears (λ ()) (clear cl)) la rf ra

  -- A row keeps its lanes down any walk.
  clears-ext : ∀ {u u*} zs zs* → Clears Ψ ρ asRow u u* → Clears Ψ ρ asRow (u ⊕ˡ zs) (u* ⊕ˡ zs*)
  clears-ext {u} {u*} zs zs* cl = mkClears (λ e i {h} {m} p → as-ext {h} {m} {u} {u*} [] [] zs zs* (puts cl e i p)) λ i {h} l nl x x* → twin-ext zs zs* [] [] (clear cl i l (λ v ys e → nl v (ys L.++ zs) (lane-dn {u} {h} {v} {ys} zs e)) x x*)

  -- A lane its descendant lies in is one of its own.
  lane-back : ∀ {u} zs → Fresh Ψ ρ u → ∀ {X} (i : X ∈ Γ) {h x ys} → Live Ψ ρ i h → u ⊕ˡ zs ≡ h ⊕ˡ (sub x ∷ ys)
            → Σ (List Label) λ ys′ → u ≡ h ⊕ˡ (sub x ∷ ys′)
  lane-back {u} zs fr i {h} {x} {ys} l e with lane-or-over u zs {h} {x} {ys} e
  ... | inj₁ r  = r
  ... | inj₂ le = ⊥-elim (leads fr i l le)

  lanes-ext : ∀ {u u*} zs zs* → Fresh Ψ ρ u → Lanes Ψ ρ u u* → Lanes Ψ ρ (u ⊕ˡ zs) (u* ⊕ˡ zs*)
  under (lanes-ext {u} {u*} zs zs* fr la) i {h} {x} {ys} l e with lane-back zs fr i {h} {x} {ys} l e
  ... | ys′ , e′ with under la i {h} {x} {ys′} l e′
  ...   | x* , ys* , e* = x* , ys* L.++ zs* , lane-dn {u*} {ψ (Ψ i) h} {x*} {ys*} zs* e*

  -- A descendant's reader, named by its image, is the pair's own.
  lane-same : ∀ {u u*} zs* → Lanes Ψ ρ u u* → ∀ {X} (i : X ∈ Γ) {h x ys′ x* ys*} → Live Ψ ρ i h → u ≡ h ⊕ˡ (sub x ∷ ys′)
            → u* ⊕ˡ zs* ≡ ψ (Ψ i) h ⊕ˡ (sub x* ∷ ys*) → Σ (List Label) λ ws → u* ≡ ψ (Ψ i) h ⊕ˡ (sub x* ∷ ws)
  lane-same {u} {u*} zs* la i {h} {x} {ys′} {x*} {ys*} l e e* with under la i {h} {x} {ys′} l e
  ... | w* , ws* , ew = ws* , subst (λ a → u* ≡ ψ (Ψ i) h ⊕ˡ (sub a ∷ ws*)) (lane-inj (ψ (Ψ i) h) {w*} {x*} {ws* L.++ zs*} {ys*} (trans (sym (lane-dn {u*} {ψ (Ψ i) h} {w*} {ws*} zs* ew)) e*)) ew

  -- Down any walk a row is seen as it is.
  fair-ext : ∀ {p p* u u*} zs zs* → Fair Ψ ρ p p* asRow u u* → Fair Ψ ρ p p* asRow (u ⊕ˡ zs) (u* ⊕ˡ zs*)
  fair-ext {p} {p*} {u} {u*} zs zs* (fair o td cl la rf ra) =
    fair (twin-ext zs zs* [] [] o) (linked-l* (linked-r* td zs*) zs) (clears-ext zs zs* cl) (lanes-ext {u} {u*} zs zs* fr la) rf′
      (λ e e* → ra (trans (sym (inst-ˡ u zs)) e) (trans (sym (inst-ˡ u* zs*)) e*))
    where
      fr = clears-lead cl
      rf′ : ∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live Ψ ρ i h → u ⊕ˡ zs ≡ h ⊕ˡ (sub x ∷ ys) → u* ⊕ˡ zs* ≡ ψ (Ψ i) h ⊕ˡ (sub x* ∷ ys*)
          → Fair Ψ ρ p p* asRead x x*
      rf′ i {h} {x} {ys} {x*} {ys*} l e e* with lane-back zs fr i {h} {x} {ys} l e
      ... | ys′ , e′ with lane-same zs* la i {h} {x} {ys′} {x*} {ys*} l e′ e*
      ...   | ws , ew = rf i {h} {x} {ys′} {x*} {ws} l e′ ew

-- Seen with a hot fewer.
fair-wk : ∀ {Γ X} {Ψ : Maps (X ∷ Γ)} {t : Table X} {ρ : All Table Γ} {p p* b u u*}
        → Fair Ψ (t ∷ ρ) p p* b u u* → Fair (λ i → Ψ (there i)) ρ p p* b u u*
fair-wk (fair o td cl la rf ra) =
  fair o td (mkClears (λ e i → puts cl e (there i)) λ i {h} → clear cl (there i) {h}) (mkLanes λ i {h} {x} {ys} → under la (there i) {h} {x} {ys})
    (λ i {h} {x} {ys} {x*} {ys*} l e e* → fair-wk (rf (there i) {h} {x} {ys} {x*} {ys*} l e e*))
    (λ e e* → fair-wk (ra e e*))

------------------------------------------------------------------------
-- A subscription among the lanes

-- A hot row and where it is shown or put.
Cue : ∀ {Γ X} → Maps Γ → All Table Γ → X ∈ Γ → Pos → Pos → Set
Cue Ψ ρ i h m = (Live Ψ ρ i h × m ≡ ψ (Ψ i) h) ⊎ (Σ _ (TR (lookup ρ i) h) × π (Ψ i) h m)

-- THE READERS OF A PAIR'S LANES, seen from a subscription as rows.
Reads : ∀ {Γ} → Maps Γ → All Table Γ → Pos → Pos → Pos → Pos → Set₁
Reads {Γ} Ψ ρ y y* u u* = ∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live Ψ ρ i h → u ≡ h ⊕ˡ (sub x ∷ ys) → u* ≡ ψ (Ψ i) h ⊕ˡ (sub x* ∷ ys*)
                      → Fair Ψ ρ y y* asRead x x*

-- A SUBSCRIPTION SEES EACH READER WHOSE LANE IT LIES UNDER as another
-- part's, is ordered against every other lane as its image is; and so
-- sees whatever made its instant, and whatever made
-- each hot row's: a timer created here is ordered against a hot row of
-- one tick by what made each.  Every hot row is shown or put, and one
-- whose lane holds something under it is shown.  And it sees the readers
-- of the lanes each hot row lies in; and it lies under a live hot row
-- only in one of its lanes.
record Seated {Γ} (Ψ : Maps Γ) (ρ : All Table Γ) (y y* : Pos) : Set₁ where
  constructor seated
  field
    clears : Clears Ψ ρ asRow y y*
    in-lane : ∀ {X} (i : X ∈ Γ) {h v ys} → Live Ψ ρ i h → y ≡ h ⊕ˡ (sub v ∷ ys)
            → Σ Pos λ v* → Σ (List Label) λ ys* → (y* ≡ ψ (Ψ i) h ⊕ˡ (sub v* ∷ ys*)) × Fair Ψ ρ y y* asRead v v*
    roots : ∀ {t l r r*} → instantOf y ≡ cascade t r l → instantOf y* ≡ cascade t r* l → Fair Ψ ρ y y* asRoot r r*
    hots  : ∀ {X} (i : X ∈ Γ) {h m} → Cue Ψ ρ i h m
          → Linked h m × (∀ {t l r r*} → instantOf h ≡ cascade t r l → instantOf m ≡ cascade t r* l → Fair Ψ ρ y y* asRoot r r*)
    lanes : ∀ {X} (i : X ∈ Γ) {h m} → Cue Ψ ρ i h m → Reads Ψ ρ y y* h m
    over  : ∀ {X} (i : X ∈ Γ) {h} → Live Ψ ρ i h → h ⊑ y → Σ Pos λ v → Σ (List Label) λ ys → y ≡ h ⊕ˡ (sub v ∷ ys)
    cued  : ∀ {X} (i : X ∈ Γ) {h e} → TR (lookup ρ i) h e → Σ Pos (Cue Ψ ρ i h)
    held  : ∀ {X} (i : X ∈ Γ) {h e v ys} zs → TR (lookup ρ i) h e → y ⊕ˡ zs ≡ h ⊕ˡ (sub v ∷ ys) → Live Ψ ρ i h
open Seated public

free : ∀ {Γ} {Ψ : Maps Γ} {ρ : All Table Γ} {y y*} → Seated Ψ ρ y y* → Fresh Ψ ρ y
free s = clears-lead (clears s)

module _ {Γ} {Ψ : Maps Γ} {ρ : All Table Γ} where

  seat-lanes : ∀ {y y*} → Seated Ψ ρ y y* → Lanes Ψ ρ y y*
  seat-lanes s = mkLanes λ i {h} {x} {ys} l e → let (v* , ys* , e* , _) = in-lane s i {h} {x} {ys} l e in v* , ys* , e*

  -- So down any walk.
  seat-dn : ∀ {y y*} zs zs* → Seated Ψ ρ y y* → Seated Ψ ρ (y ⊕ˡ zs) (y* ⊕ˡ zs*)
  seat-dn {y} {y*} zs zs* s = seated (clears-ext zs zs* (clears s)) il
    (λ e e* → fair-dn zs zs* (roots s (trans (sym (inst-ˡ y zs)) e) (trans (sym (inst-ˡ y* zs*)) e*)))
    (λ i c → proj₁ (hots s i c) , λ e e* → fair-dn zs zs* (proj₂ (hots s i c) e e*))
    (λ i c j {h} {x} {ys} {x*} {ys*} l e e* → fair-dn zs zs* (lanes s i c j {h} {x} {ys} {x*} {ys*} l e e*)) ov (cued s)
    (λ i {h} {_} {v} {ys} ws r e → held s i {h} {_} {v} {ys} (zs L.++ ws) r (trans (⊕ˡ-++ y zs ws) e))
    where
      ov : ∀ {X} (i : X ∈ Γ) {h} → Live Ψ ρ i h → h ⊑ (y ⊕ˡ zs) → Σ Pos λ v → Σ (List Label) λ ys → y ⊕ˡ zs ≡ h ⊕ˡ (sub v ∷ ys)
      ov i {h} l le with ⊑-cmp h y {y ⊕ˡ zs} le (⊑-⊕ˡ y zs)
      ... | inj₂ yh = ⊥-elim (leads (free s) i l yh)
      ... | inj₁ hy = let (v , ys , e) = over s i l hy in v , ys L.++ zs , lane-dn {y} {h} {v} {ys} zs e

      il : ∀ {X} (i : X ∈ Γ) {h v ys} → Live Ψ ρ i h → y ⊕ˡ zs ≡ h ⊕ˡ (sub v ∷ ys)
         → Σ Pos λ v* → Σ (List Label) λ ys* → (y* ⊕ˡ zs* ≡ ψ (Ψ i) h ⊕ˡ (sub v* ∷ ys*)) × Fair Ψ ρ (y ⊕ˡ zs) (y* ⊕ˡ zs*) asRead v v*
      il i {h} {v} {ys} l e with lane-back zs (free s) i {h} {v} {ys} l e
      ... | ys′ , e′ with in-lane s i {h} {v} {ys′} l e′
      ...   | v* , ys* , e* , F = v* , ys* L.++ zs* , lane-dn {y*} {ψ (Ψ i) h} {v*} {ys*} zs* e* , fair-dn zs zs* F

  -- The reader of a lane, given its image.
  seat-at : ∀ {y y*} → Seated Ψ ρ y y* → ∀ {X} (i : X ∈ Γ) {h v ys v* ys*} → Live Ψ ρ i h
          → y ≡ h ⊕ˡ (sub v ∷ ys) → y* ≡ ψ (Ψ i) h ⊕ˡ (sub v* ∷ ys*) → Fair Ψ ρ y y* asRead v v*
  seat-at {y} {y*} s i {h} {v} {ys} {v*} {ys*} l e e* with in-lane s i {h} {v} {ys} l e
  ... | w* , ws* , ew , F = subst (Fair Ψ ρ y y* asRead v) (lane-inj (ψ (Ψ i) h) {w*} {v*} {ws*} {ys*} (trans (sym ew) e*)) F

  -- A SEATED SUBSCRIPTION SEEN FROM ANOTHER, ordered against it and
  -- against each reader it sees.
  seat-as : ∀ {b y y* w w*} → Seated Ψ ρ y y* → Linked y y* → Clears Ψ ρ b y y* → Order b y y* w w*
          → Sees Ψ ρ y y* w w* → Fair Ψ ρ w w* b y y*
  seat-as {_} {y} {y*} {w} {w*} s lk cl tw c = fair tw lk cl (seat-lanes s) rf
    (λ e e* → fair-to c (c (roots s e e*)) (roots s e e*))
    where
      rf : ∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live Ψ ρ i h → y ≡ h ⊕ˡ (sub x ∷ ys) → y* ≡ ψ (Ψ i) h ⊕ˡ (sub x* ∷ ys*) → Fair Ψ ρ w w* asRead x x*
      rf i {h} {x} {ys} {x*} {ys*} l e e* =
        let F = seat-at s i {h} {x} {ys} {x*} {ys*} l e e*
        in fair-to c (c F) F

  seat-root : ∀ {y y* w w*} → Seated Ψ ρ y y* → Linked y y* → Order asRoot y y* w w*
            → Sees Ψ ρ y y* w w* → Fair Ψ ρ w w* asRoot y y*
  seat-root s lk = seat-as s lk (mkClears (λ ()) λ i l nl x x* → tw-bh (clear (clears s) i l nl x x*))

-- Seated with a hot fewer.
seat-wk : ∀ {Γ X} {Ψ : Maps (X ∷ Γ)} {t : Table X} {ρ : All Table Γ} {y y*}
        → Seated Ψ (t ∷ ρ) y y* → Seated (λ i → Ψ (there i)) ρ y y*
seat-wk {Γ} {Ψ = Ψ} {t} {ρ} {y} {y*} s = seated (mkClears (λ e i → puts (clears s) e (there i)) λ i {h} → clear (clears s) (there i) {h}) il (λ e e* → fair-wk (roots s e e*))
  (λ i c → proj₁ (hots s (there i) c) , λ e e* → fair-wk (proj₂ (hots s (there i) c) e e*))
  (λ i c j {h} {x} {ys} {x*} {ys*} l e e* → fair-wk (lanes s (there i) c (there j) {h} {x} {ys} {x*} {ys*} l e e*))
  (λ i {h} → over s (there i) {h}) (λ i → cued s (there i))
  (λ i {h} {_} {v} {ys} → held s (there i) {h} {_} {v} {ys})
  where
    il : ∀ {X} (i : X ∈ Γ) {h v ys} → Live (λ i → Ψ (there i)) ρ i h → y ≡ h ⊕ˡ (sub v ∷ ys)
       → Σ Pos λ v* → Σ (List Label) λ ys* → (y* ≡ ψ (Ψ (there i)) h ⊕ˡ (sub v* ∷ ys*)) × Fair (λ i → Ψ (there i)) ρ y y* asRead v v*
    il i {h} {v} {ys} l e with in-lane s (there i) {h} {v} {ys} l e
    ... | v* , ys* , e* , F = v* , ys* , e* , fair-wk F

-- Linked and seated.
LinkedOn : ∀ {Γ} → Maps Γ → All Table Γ → Pos → Pos → Set₁
LinkedOn Ψ ρ y y* = Linked y y* × Seated Ψ ρ y y*

seat-of : ∀ {Γ} {Ψ : Maps Γ} {ρ y y*} → LinkedOn Ψ ρ y y* → Seated Ψ ρ y y*
seat-of = proj₂

-- Down any walk.
linked-on : ∀ {Γ} {Ψ : Maps Γ} {ρ y y*} zs zs* → LinkedOn Ψ ρ y y* → LinkedOn Ψ ρ (y ⊕ˡ zs) (y* ⊕ˡ zs*)
linked-on zs zs* lk = linked-l* (linked-r* (proj₁ lk) zs*) zs , seat-dn zs zs* (proj₂ lk)

-- WHAT A SUBSCRIPTION SEES OF THE HOTS IN SCOPE: what made each hot
-- row's instant, and the readers of the lanes it lies in.
record Abroad {Γ} (Ψ : Maps Γ) (ρ : All Table Γ) (w w* : Pos) : Set₁ where
  constructor mkAbroad
  field
    makers  : ∀ {X} (i : X ∈ Γ) {h m} → Cue Ψ ρ i h m → ∀ {t l r r*} → instantOf h ≡ cascade t r l → instantOf m ≡ cascade t r* l → Fair Ψ ρ w w* asRoot r r*
    readers : ∀ {X} (i : X ∈ Γ) {h m} → Cue Ψ ρ i h m → Reads Ψ ρ w w* h m
open Abroad public

abroad : ∀ {Γ} {Ψ : Maps Γ} {ρ : All Table Γ} {w w*} → Seated Ψ ρ w w* → Abroad Ψ ρ w w*
abroad s = mkAbroad (λ i c → proj₂ (hots s i c)) (lanes s)

abroad-dn : ∀ {Γ} {Ψ : Maps Γ} {ρ : All Table Γ} {w w*} zs zs* → Abroad Ψ ρ w w* → Abroad Ψ ρ (w ⊕ˡ zs) (w* ⊕ˡ zs*)
abroad-dn zs zs* A = mkAbroad (λ i c e e* → fair-dn zs zs* (makers A i c e e*))
  (λ i c j {h} {x} {ys} {x*} {ys*} l e e* → fair-dn zs zs* (readers A i c j {h} {x} {ys} {x*} {ys*} l e e*))

------------------------------------------------------------------------
-- Two subscriptions, each another part's from the other, the second
-- seeing the hots too

record Good {Γ} (Ψ : Maps Γ) (ρ : All Table Γ) (f f* w w* : Pos) : Set₁ where
  constructor good
  field
    there′ : Fair Ψ ρ f f* asRow w w*
    back   : Fair Ψ ρ w w* asRow f f*
    beyond : Abroad Ψ ρ w w*
open Good public

-- A stream's live rows and its puts, and their descendants, seen from a
-- subscription as another part's: those it keeps.
PartsOf : ∀ {Γ A} (Ψ : Maps Γ) (ρ : All Table Γ) → EmissionSet A → (Pos → Pos) → (Pos → Pos → Set) → (Pos → Set)
        → Pos → Pos → (Pos → Set) → Set₁
PartsOf Ψ ρ t φ Put Late w w* Keep =
    (∀ {k e} zs zs* → t k e → Unpinned e → ¬ Late k → Keep k → Fair Ψ ρ w w* asRow (k ⊕ˡ zs) (φ k ⊕ˡ zs*))
  × (∀ {k e l} zs zs* → t k e → Put k l → Keep k → Fair Ψ ρ w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*))

Parts : ∀ {Γ A} (Ψ : Maps Γ) (ρ : All Table Γ) {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set} {p p*}
      → Rel P Q H H* p p* → Pos → Pos → (Pos → Set) → Set₁
Parts Ψ ρ {P = P} R = PartsOf Ψ ρ (TR P) (Rel.φ R) (Rel.Put R) (Rel.Late R)
