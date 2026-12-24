{-# OPTIONS --guardedness #-}

module simultaneous.TableFair where

open import Data.Bool using (Bool; true; false; T)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; Label; _∙_; root; _≟ᵖ_; _⊕_; cascade; sub; instant; path; fired; _▸_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Unpinned; _≺_; _≼_)
import denotation.EmissionSet as ES
open import denotation.Laws.Modulus using (≺-≼-≺)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-snoc; W; W⁼; step; timer; join; here; inW; plain-ix; plain-last;
  Plain)
import denotation.Laws.Connect as Cn
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact using (_∷_)
import quickcheck.Tabled.Exact as Ex
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TableCorr using (Rel; OkAt)
open import simultaneous.TableKit using (Rows; TR)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; reader; joinStep)
open import simultaneous.TablePos using (Alike; HotMap; Linked; NoSub; Order; _⊕ˡ_; lane; lane-inj; lane-up; late; lt-up; ord-down; shownᵇ; snoc-split; twin-sym; ψ; ⊑-cmp; ⊑-⊕ˡ; ⊕ˡ-++; ⊕ˡ-⊕)
open import simultaneous.TableDen using (AlignedAt; HotsLive; Maps; Tied)

-- A POSITION UNDER A SUBSCRIPTION THROUGH READERS' LANES AND TIMERS:
-- under it, in the lane of a reader so under it, or at a timer's instant
-- one so under it made.  Read off the labels alone, so a scope with more
-- hots excludes no less.
data Below (u : Pos) : Pos → Set where
  b-at   : ∀ {x} → u ⊑ x → Below u x
  b-via  : ∀ {x h r ys} → x ≡ h ⊕ˡ (sub r ∷ ys) → Below u r → Below u x
  b-fire : ∀ {x t e l} → instantOf x ≡ cascade t e l → Below u e → Below u x

-- Under what lies below, below.
below-⊑ : ∀ {u x y} → Below u x → x ⊑ y → Below u y
below-⊑ (b-at ux) xy = b-at (⊑-trans ux xy)
below-⊑ (b-via {h = h} {r} {ys} refl br) (zs , refl) =
  b-via {h = h} {r} {ys L.++ zs} (trans (sym (⊕ˡ-⊕ (h ⊕ˡ (sub r ∷ ys)) zs)) (sym (⊕ˡ-++ h (sub r ∷ ys) zs))) br
below-⊑ (b-fire {x = x} ie be) (zs , refl) = b-fire (trans (inst-⊕ x zs) ie) be

below-trans : ∀ {u x y} → Below u x → Below x y → Below u y
below-trans bux (b-at xy)       = below-⊑ bux xy
below-trans bux (b-via {h = h} {r} {ys} eq bxr) = b-via {h = h} {r} {ys} eq (below-trans bux bxr)
below-trans bux (b-fire ie bxe) = b-fire ie (below-trans bux bxe)

-- A subscription's world lies below it.
mutual
  world-below : ∀ {H p x} → W⁼ H p x → Below p x
  world-below {p = p} here = b-at (⊑-refl p)
  world-below (inW w)      = world-below′ w

  world-below′ : ∀ {H p x} → W H p x → Below p x
  world-below′ (step {l = l} w _) = below-⊑ (world-below w) (l ∷ [] , refl)
  world-below′ (timer _ w _ _)    = b-fire refl (world-below w)
  world-below′ (join {h = h} {e} _ w _) = b-via {h = h} {e} {[]} refl (world-below w)

-- A plain label names no lane.
ns-plain : ∀ {l} → Plain l → NoSub (l ∷ [])
ns-plain plain-ix   (here ())
ns-plain plain-last (here ())
ns-plain _          (there ())

nil-++ : ∀ {A : Set} (as : List A) {x xs} → ¬ [] ≡ as L.++ (x ∷ xs)
nil-++ []      ()
nil-++ (_ ∷ _) ()

-- A timer's first position lies in no lane.
fire-lane : ∀ t e l h {v ys} → ¬ (fired t e ▸ l) ≡ h ⊕ˡ (sub v ∷ ys)
fire-lane t e l (j ∙ hp) {v} {ys} eq = nil-++ hp (cong path (trans eq (⊕ˡ-⊕ (j ∙ hp) (sub v ∷ ys))))

-- A JOIN'S LANE, OR ONE ITS ROW LIES IN.
join-split : ∀ h′ e h v ys → h′ ⊕ [ sub e ] ≡ h ⊕ˡ (sub v ∷ ys) → (e ≡ v) ⊎ Σ (List Label) λ ys′ → h′ ≡ h ⊕ˡ (sub v ∷ ys′)
join-split (i ∙ hp′) e (j ∙ hp) v ys eq = go (trans eq (⊕ˡ-⊕ (j ∙ hp) (sub v ∷ ys)))
  where
    go : (i ∙ (hp′ L.++ (sub e ∷ []))) ≡ (j ∙ (hp L.++ (sub v ∷ ys))) → (e ≡ v) ⊎ Σ (List Label) λ ys′ → (i ∙ hp′) ≡ (j ∙ hp) ⊕ˡ (sub v ∷ ys′)
    go q with cong instant q | snoc-split hp′ hp (cong path q)
    ... | refl | inj₁ (_ , refl) = inj₁ refl
    ... | refl | inj₂ (ys′ , e′) = inj₂ (ys′ , trans (cong (i ∙_) e′) (sym (⊕ˡ-⊕ (i ∙ hp) (sub v ∷ ys′))))

-- A LANE A POSITION OF A WORLD LIES IN: the position under the
-- subscription, the lane's reader below it, or a hot row it joined in
-- the lane.
WorldLane : (Pos → Set) → Pos → Pos → Pos → Pos → Set
WorldLane H p y h v = p ⊑ y ⊎ Below p v ⊎ (Σ Pos λ h′ → H h′ × Σ (List Label) λ ys′ → h′ ≡ h ⊕ˡ (sub v ∷ ys′))

mutual
  world-lane : ∀ {H p y} → W⁼ H p y → ∀ {h v ys} → y ≡ h ⊕ˡ (sub v ∷ ys) → WorldLane H p y h v
  world-lane {p = p} here _ = inj₁ (⊑-refl p)
  world-lane (inW w) {h} {v} {ys} eq = world-lane′ w {h} {v} {ys} eq

  world-lane′ : ∀ {H p y} → W H p y → ∀ {h v ys} → y ≡ h ⊕ˡ (sub v ∷ ys) → WorldLane H p y h v
  world-lane′ (step {x = x} {l} w pl) {h} {v} {ys} eq with lane-up x (l ∷ []) {h} {v} {ys} (ns-plain pl) eq
  ... | ys′ , eq′ with world-lane w {h} {v} {ys′} eq′
  ...   | inj₁ px = inj₁ (⊑-trans px (l ∷ [] , refl))
  ...   | inj₂ o  = inj₂ o
  world-lane′ (timer {e = e} {l} t _ _ _) {h} {v} {ys} eq = ⊥-elim (fire-lane t e l h {v} {ys} eq)
  world-lane′ (join {h = h′} {e} hw w _) {h} {v} {ys} eq with join-split h′ e h v ys eq
  ... | inj₁ refl = inj₂ (inj₁ (world-below w))
  ... | inj₂ (ys′ , e′) with hw
  ...   | inj₁ hh = inj₂ (inj₂ (h′ , hh , ys′ , e′))
  ...   | inj₂ w′ with world-lane′ w′ {h} {v} {ys′} e′
  ...     | inj₁ px = inj₁ (⊑-trans px (sub e ∷ [] , refl))
  ...     | inj₂ o  = inj₂ o

-- A PAIR SEEN FROM A SUBSCRIPTION AS ANOTHER PART'S, at a cut: tied,
-- ordered against the subscription and every hot row not over it as
-- their images are, and a row read off a hot read there by a reader
-- whose subscription is so seen too.  A placement (`b` false) is ordered
-- forward only, and read nowhere it need be.
data Fair {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (N : ℕ) (p p* : Pos) (b : Bool) (u u* : Pos) : Set₁ where
  fair : Order b u u* p p*
       → Tied b u u*
       → (∀ {X} (i : X ∈ Γ) {h e} → Rows (lookup (ρ N) i) h e → Unpinned e → ¬ late (Ψ i N) h → ¬ h ⊑ u → Order b u u* h (ψ (Ψ i N) h))
       → (T b → ∀ {X} (i : X ∈ Γ) {h e x ys} → Rows (lookup (ρ N) i) h e → u ≡ h ⊕ˡ (sub x ∷ ys)
          → Σ Pos λ x* → Σ (List Label) λ ys* → u* ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ys*))
       → (T b → ∀ {X} (i : X ∈ Γ) {h e x ys x* ys*} → Rows (lookup (ρ N) i) h e → u ≡ h ⊕ˡ (sub x ∷ ys)
          → u* ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ys*) → Fair Ψ ρ N p p* true x x*)
       → (T b → ∀ {X} (i : X ∈ Γ) {h e v ys} → Rows (lookup (ρ N) i) h e → p ≡ h ⊕ˡ (sub v ∷ ys)
          → Σ Pos λ v* → Σ (List Label) λ ys* → p* ≡ ψ (Ψ i N) h ⊕ˡ (sub v* ∷ ys*))
       → (T b → ∀ {X} (i : X ∈ Γ) {h e v ys v* ys*} → Rows (lookup (ρ N) i) h e → p ≡ h ⊕ˡ (sub v ∷ ys)
          → p* ≡ ψ (Ψ i N) h ⊕ˡ (sub v* ∷ ys*) → ¬ Below u v → Fair Ψ ρ N u u* true v v*)
       → Fair Ψ ρ N p p* b u u*

-- A subscription under a lane, its image under the lane's image.
LaneAt : ∀ {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (N : ℕ) (q q* : Pos) → Set₁
LaneAt {Γ} Ψ ρ N q q* = ∀ {X} (i : X ∈ Γ) {h e v ys} → Rows (lookup (ρ N) i) h e → q ≡ h ⊕ˡ (sub v ∷ ys)
  → Σ Pos λ v* → Σ (List Label) λ ys* → q* ≡ ψ (Ψ i N) h ⊕ˡ (sub v* ∷ ys*)

-- A subscription cut alike lies under each lane's image.
lane-of : ∀ {Γ} {Ψ : Maps Γ} {ρ N q q*} → AlignedAt Ψ ρ N q q* → LaneAt Ψ ρ N q q*
lane-of al i {h} {e} {v} {ys} r eq = lane (al i) {h} {e} {v} {ys} r eq

-- A lane image carried down a path.
lane-cat : ∀ {q* y} zs* → (Σ Pos λ v* → Σ (List Label) λ ys* → q* ≡ y ⊕ˡ (sub v* ∷ ys*))
         → Σ Pos λ v* → Σ (List Label) λ ys* → q* ⊕ˡ zs* ≡ y ⊕ˡ (sub v* ∷ ys*)
lane-cat {y = y} zs* (v* , ys* , e*) = v* , ys* L.++ zs* , trans (cong (_⊕ˡ zs*) e*) (sym (⊕ˡ-++ y (sub v* ∷ ys*) zs*))

-- A CUT ALIKE, DOWN ANY PATH: under no row, a lane its descendant lies
-- in is a lane of the cut's own.
lane-ext : ∀ {X : Set} {h : HotMap} {t : EmissionSet X} {q q*} → Alike h t q q* → (∀ {k e} → t k e → ¬ q ⊑ k)
         → ∀ zs zs* {k e v ys} → t k e → q ⊕ˡ zs ≡ k ⊕ˡ (sub v ∷ ys)
         → Σ Pos λ v* → Σ (List Label) λ ys* → q* ⊕ˡ zs* ≡ ψ h k ⊕ˡ (sub v* ∷ ys*)
lane-ext {q = q} a fr zs zs* {k} {e} {v} {ys} x eq
  with ⊑-cmp {q} {k ⊕ [ sub v ]} {k ⊕ˡ (sub v ∷ ys)} (subst (q ⊑_) eq (⊑-⊕ˡ q zs)) (⊑-⊕ˡ (k ⊕ [ sub v ]) ys)
... | inj₂ (ws , qe) = lane-cat zs* (lane a {k} {e} {v} {ws} x (trans qe (sym (⊕ˡ-⊕ (k ⊕ [ sub v ]) ws))))
... | inj₁ le with ⊑-snoc k le
...   | inj₁ qk = ⊥-elim (fr x qk)
...   | inj₂ qe = lane-cat zs* (lane a {k} {e} {v} {[]} x qe)

-- So the lanes of a cut alike under no hot row, down any path.
lane-of-ext : ∀ {Γ} {Ψ : Maps Γ} {ρ N q q*} → AlignedAt Ψ ρ N q q* → (∀ {X} (i : X ∈ Γ) {k e} → Rows (lookup (ρ N) i) k e → ¬ q ⊑ k)
            → ∀ zs zs* → LaneAt Ψ ρ N (q ⊕ˡ zs) (q* ⊕ˡ zs*)
lane-of-ext al fr zs zs* i {h} {e} {v} {ys} r eq = lane-ext (al i) (fr i) zs zs* {h} {e} {v} {ys} r eq

-- A cut before a row is in none of its lanes.
before-lane : ∀ {q p k v ys} → q ≺ p → p ≼ k → ¬ q ≡ k ⊕ˡ (sub v ∷ ys)
before-lane {q} {p} {k} {v} {ys} qp pk refl = lt-up {q} {k} (≺-≼-≺ {q} {p} {k} qp pk) (⊑-⊕ˡ k (sub v ∷ ys))

-- The reader of each lane a subscription lies under, seen from a pair
-- not over it.
LaneFair : ∀ {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (N : ℕ) (q q* u u* : Pos) → Set₁
LaneFair {Γ} Ψ ρ N q q* u u* = ∀ {X} (i : X ∈ Γ) {h e v ys v* ys*} → Rows (lookup (ρ N) i) h e → q ≡ h ⊕ˡ (sub v ∷ ys)
  → q* ≡ ψ (Ψ i N) h ⊕ˡ (sub v* ∷ ys*) → ¬ Below u v → Fair Ψ ρ N u u* true v v*

-- A subscription no reader of a pair's lanes lies under.
LaneFree : ∀ {Γ} → (ℕ → All Tb.Listed Γ) → ℕ → Pos → Pos → Set₁
LaneFree {Γ} ρ N w z = ∀ {X} (i : X ∈ Γ) {h e x ys} → Rows (lookup (ρ N) i) h e → z ≡ h ⊕ˡ (sub x ∷ ys) → ¬ Below w x

-- Seen with a hot fewer.
fair-wk : ∀ {Γ X} {Ψ : Maps (X ∷ Γ)} {t : ℕ → Tb.Listed X} {ρ : ℕ → All Tb.Listed Γ} {N p p* b u u*}
        → Fair Ψ (λ N′ → t N′ ∷ ρ N′) N p p* b u u* → Fair (λ i → Ψ (there i)) ρ N p p* b u u*
fair-wk (fair o td al rd rf la lf) = fair o td (λ i → al (there i)) (λ tb i {h} {e} {x} {ys} r eq → rd tb (there i) {h} {e} {x} {ys} r eq)
  (λ tb i {h} {e} {x} {ys} {x*} {ys*} r eq e* → fair-wk (rf tb (there i) {h} {e} {x} {ys} {x*} {ys*} r eq e*))
  (λ tb i {h} {e} {v} {ys} r eq → la tb (there i) {h} {e} {v} {ys} r eq)
  (λ tb i {h} {e} {v} {ys} {v*} {ys*} r eq e* nu → fair-wk (lf tb (there i) {h} {e} {v} {ys} {v*} {ys*} r eq e* nu))

-- A pair seen from one subscription is seen from another every pair so
-- seen is ordered against alike.
fair-ord : ∀ {Γ} {Ψ : Maps Γ} {ρ N p p* b u u*} → Fair Ψ ρ N p p* b u u* → Order b u u* p p*
fair-ord (fair o _ _ _ _ _ _) = o

fair-true : ∀ {Γ} {Ψ : Maps Γ} {ρ N p p* b u u*} → T b → Fair Ψ ρ N p p* b u u* → Fair Ψ ρ N p p* true u u*
fair-true {b = true} _ G = G

fair-to : ∀ {Γ} {Ψ : Maps Γ} {ρ N p p* q q*} → (∀ {b u u*} → Fair Ψ ρ N p p* b u u* → Order b u u* q q*)
        → (∀ {u u*} → Fair Ψ ρ N p p* true u u* → LaneAt Ψ ρ N q q*)
        → (∀ {u u*} → Fair Ψ ρ N p p* true u u* → LaneFair Ψ ρ N q q* u u*)
        → ∀ {b u u*} → Fair Ψ ρ N p p* b u u* → Fair Ψ ρ N q q* b u u*
fair-to c ca cf F@(fair o td al rd rf la lf) =
  fair (c F) td al rd (λ tb i {h} {e} {x} {ys} {x*} {ys*} r eq e* → fair-to c ca cf (rf tb i {h} {e} {x} {ys} {x*} {ys*} r eq e*))
    (λ tb → ca (fair-true tb F)) (λ tb → cf (fair-true tb F))

-- WHAT A PAIR IS FAIR TO IS FAIR TO IT, where none of the pair's lanes'
-- readers lies under it: each side's lanes are the other's.
fair-flip : ∀ {Γ} {Ψ : Maps Γ} {ρ N p p* w w*} → Fair Ψ ρ N p p* true w w* → Tied true p p*
          → (∀ {X} (i : X ∈ Γ) {h e} → Rows (lookup (ρ N) i) h e → Unpinned e → ¬ late (Ψ i N) h → ¬ h ⊑ p → Order true p p* h (ψ (Ψ i N) h))
          → LaneFree ρ N w p → Fair Ψ ρ N w w* true p p*
fair-flip (fair o _ _ rd rf la lf) td al nf =
  fair (twin-sym o) td al (λ _ → la tt)
    (λ _ i {h} {e} {x} {ys} {x*} {ys*} r eq e* → lf tt i {h} {e} {x} {ys} {x*} {ys*} r eq e* (nf i {h} {e} {x} {ys} r eq))
    (λ _ → rd tt) (λ _ i {h} {e} {v} {ys} {v*} {ys*} r eq e* _ → rf tt i {h} {e} {v} {ys} {v*} {ys*} r eq e*)

-- Down a walk naming no lane, a subscription keeps its lanes.
lane-at-dn : ∀ {Γ} {Ψ : Maps Γ} {ρ N p p*} zs zs* → NoSub zs → LaneAt Ψ ρ N p p* → LaneAt Ψ ρ N (p ⊕ˡ zs) (p* ⊕ˡ zs*)
lane-at-dn {Ψ = Ψ} {N = N} {p} zs zs* ns la i {h} {e} {v} {ys} r eq with lane-up p zs {h} {v} {ys} ns eq
... | ys′ , eq′ with la i {h} {e} {v} {ys′} r eq′
...   | v* , ys* , e* = v* , ys* L.++ zs* , trans (cong (_⊕ˡ zs*) e*) (sym (⊕ˡ-++ (ψ (Ψ i N) h) (sub v* ∷ ys*) zs*))

lane-fair-dn : ∀ {Γ} {Ψ : Maps Γ} {ρ N p p* u u*} zs zs* → NoSub zs → LaneAt Ψ ρ N p p* → LaneFair Ψ ρ N p p* u u*
             → LaneFair Ψ ρ N (p ⊕ˡ zs) (p* ⊕ˡ zs*) u u*
lane-fair-dn {Ψ = Ψ} {ρ} {N} {p} {p*} {u} {u*} zs zs* ns la lf i {h} {e} {v} {ys} {v*} {ys*} r eq e* nu with lane-up p zs {h} {v} {ys} ns eq
... | ys′ , eq′ with la i {h} {e} {v} {ys′} r eq′
...   | w* , ws* , ew = subst (λ a → Fair Ψ ρ N u u* true v a) (lane-inj (ψ (Ψ i N) h) {w*} {v*} {ws* L.++ zs*} {ys*} ew′) (lf i {h} {e} {v} {ys′} {w*} {ws*} r eq′ ew nu)
  where
    ew′ : ψ (Ψ i N) h ⊕ˡ (sub w* ∷ ws* L.++ zs*) ≡ ψ (Ψ i N) h ⊕ˡ (sub v* ∷ ys*)
    ew′ = trans (⊕ˡ-++ (ψ (Ψ i N) h) (sub w* ∷ ws*) zs*) (trans (cong (_⊕ˡ zs*) (sym ew)) e*)

-- A pair seen from a subscription is seen alike from one down a walk
-- naming no lane.
fair-dn : ∀ {Γ} {Ψ : Maps Γ} {ρ N p p*} zs zs* → NoSub zs → ∀ {b u u*} → Fair Ψ ρ N p p* b u u* → Fair Ψ ρ N (p ⊕ˡ zs) (p* ⊕ˡ zs*) b u u*
fair-dn {Ψ = Ψ} {ρ} {N} {p} {p*} zs zs* ns = fair-to (λ {b} {u} {u*} F → ord-down {b} {u} {u*} zs zs* (fair-ord F)) at af
  where
    at : ∀ {u u*} → Fair Ψ ρ N p p* true u u* → LaneAt Ψ ρ N (p ⊕ˡ zs) (p* ⊕ˡ zs*)
    at (fair _ _ _ _ _ la _) = lane-at-dn {Ψ = Ψ} {ρ} {N} {p} {p*} zs zs* ns (la tt)
    af : ∀ {u u*} → Fair Ψ ρ N p p* true u u* → LaneFair Ψ ρ N (p ⊕ˡ zs) (p* ⊕ˡ zs*) u u*
    af {u} {u*} (fair _ _ _ _ _ la lf) = lane-fair-dn {Ψ = Ψ} {ρ} {N} {p} {p*} {u} {u*} zs zs* ns (la tt) (lf tt)

-- A SUBSCRIPTION SEES EACH READER WHOSE LANE IT LIES UNDER as another
-- part's, its image under the lane's image.
SeatedAt : ∀ {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (N : ℕ) (y y* : Pos) → Set₁
SeatedAt {Γ} Ψ ρ N y y* = ∀ {X} (i : X ∈ Γ) {h e v ys} → Rows (lookup (ρ N) i) h e → y ≡ h ⊕ˡ (sub v ∷ ys)
  → Σ Pos λ v* → Σ (List Label) λ ys* → (y* ≡ ψ (Ψ i N) h ⊕ˡ (sub v* ∷ ys*)) × Fair Ψ ρ N y y* true v v*

-- So down a walk naming no lane.
seat-dn : ∀ {Γ} {Ψ : Maps Γ} {ρ N y y*} zs zs* → NoSub zs → SeatedAt Ψ ρ N y y* → SeatedAt Ψ ρ N (y ⊕ˡ zs) (y* ⊕ˡ zs*)
seat-dn {Ψ = Ψ} {ρ} {N} {y} {y*} zs zs* ns st i {h} {e} {v} {ys} r eq with lane-up y zs {h} {v} {ys} ns eq
... | ys′ , eq′ with st i {h} {e} {v} {ys′} r eq′
...   | v* , ys* , e* , F = v* , ys* L.++ zs* , trans (cong (_⊕ˡ zs*) e*) (sym (⊕ˡ-++ (ψ (Ψ i N) h) (sub v* ∷ ys*) zs*)) , fair-dn zs zs* ns F

-- So the reader of a lane given its image.
seat-at : ∀ {Γ} {Ψ : Maps Γ} {ρ N y y*} → SeatedAt Ψ ρ N y y* → ∀ {X} (i : X ∈ Γ) {h e v ys v* ys*} → Rows (lookup (ρ N) i) h e
        → y ≡ h ⊕ˡ (sub v ∷ ys) → y* ≡ ψ (Ψ i N) h ⊕ˡ (sub v* ∷ ys*) → Fair Ψ ρ N y y* true v v*
seat-at {Ψ = Ψ} {ρ} {N} {y} {y*} st i {h} {e} {v} {ys} {v*} {ys*} r eq e* with st i {h} {e} {v} {ys} r eq
... | w* , ws* , ew , F = subst (Fair Ψ ρ N y y* true v) (lane-inj (ψ (Ψ i N) h) {w*} {v*} {ws*} {ys*} (trans (sym ew) e*)) F

-- Seated with a hot fewer.
seat-wk : ∀ {Γ X} {Ψ : Maps (X ∷ Γ)} {t : ℕ → Tb.Listed X} {ρ : ℕ → All Tb.Listed Γ} {N y y*}
        → SeatedAt Ψ (λ N′ → t N′ ∷ ρ N′) N y y* → SeatedAt (λ i → Ψ (there i)) ρ N y y*
seat-wk {t = t} {ρ = ρ} st i {h} {e} {v} {ys} r eq with st (there i) {h} {e} {v} {ys} r eq
... | v* , ys* , e* , F = v* , ys* , e* , fair-wk {t = t} {ρ = ρ} F

-- Linked, every hot in scope related, and seated, at the cuts a
-- subscription is aligned at: a lane's pair is read off its source's
-- row, so it is linked only where that row is, and a reader is related
-- only where its hot's source is.
LinkedOn : ∀ {Γ} → Maps Γ → (ℕ → All Tb.Listed Γ) → (ℕ → Set) → Pos → Pos → Set₁
LinkedOn Ψ ρ Sp y y* = ∀ N ⦃ _ : OkAt Sp N ⦄ → Linked y y* × HotsLive Ψ N × SeatedAt Ψ ρ N y y*

lv-of : ∀ {Γ} {Ψ : Maps Γ} {ρ Sp y y*} → LinkedOn Ψ ρ Sp y y* → ∀ N ⦃ _ : OkAt Sp N ⦄ → HotsLive Ψ N
lv-of lk N = proj₁ (proj₂ (lk N))

seat-of : ∀ {Γ} {Ψ : Maps Γ} {ρ Sp y y*} → LinkedOn Ψ ρ Sp y y* → ∀ N ⦃ _ : OkAt Sp N ⦄ → SeatedAt Ψ ρ N y y*
seat-of lk N = proj₂ (proj₂ (lk N))

-- Down a walk naming no lane.
linked-on : ∀ {Γ} {Ψ : Maps Γ} {ρ Sp y y*} zs zs* → NoSub zs → (Linked y y* → Linked (y ⊕ˡ zs) (y* ⊕ˡ zs*))
          → LinkedOn Ψ ρ Sp y y* → LinkedOn Ψ ρ Sp (y ⊕ˡ zs) (y* ⊕ˡ zs*)
linked-on zs zs* ns g lk N = g (proj₁ (lk N)) , proj₁ (proj₂ (lk N)) , seat-dn zs zs* ns (proj₂ (proj₂ (lk N)))

-- A stream's rows not late and its puts, and their descendants, seen
-- from a subscription as another part's: those it keeps.
Parts : ∀ {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) {Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {p p*}
      → Rel Sp P Q p p* → ℕ → Pos → Pos → (Pos → Set) → Set₁
Parts Ψ ρ {P = P} R N w w* Keep =
    (∀ {k e} zs zs* → TR (P N) k e → Unpinned e → ¬ Rel.Late R N k → Keep k → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (Rel.φ R N k ⊕ˡ zs*))
  × (∀ {k e l} zs zs* → TR (P N) k e → Rel.Put R N k l → Keep k → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*))

-- A BOUNDARY'S PAIR SEEN AS ANOTHER PART'S, as the stream's rows are:
-- fair to every subscription under one of the stream's shown rows not
-- under the pair (a connect's burst holds over its own rows), and
-- to every subscription fair to the stream; ordered against every pair
-- fair to the stream as a row and its image are.  A join's lane
-- subscribes under its source's value, so its rows cut the source's
-- pairs alike, and its pairs cut the source's rows and another lane's;
-- one lane's pairs are fair under another lane's rows, which lie under a
-- subscription fair to the first.
BdFair : ∀ {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) → ℕ → Pos → Pos → EmissionSet A → (Pos → Pos) → (Pos → Set) → Pos → Pos → Set₁
BdFair Ψ ρ N p p* L φ Late z z* =
    (∀ {y e l ls l* ls*} → L y e → T (shownᵇ e) → ¬ Late y → ¬ z ⊑ y → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z
       → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ y ⊕ˡ (l* ∷ ls*)) true z z*)
  × (∀ {b u u*} → Fair Ψ ρ N p p* b u u* → Order b u u* z z*)
  × (∀ {w w*} → Fair Ψ ρ N p p* true w w* → LaneFree ρ N w z → Fair Ψ ρ N w w* true z z*)

------------------------------------------------------------------------
-- The record and what it carries past the correspondence
