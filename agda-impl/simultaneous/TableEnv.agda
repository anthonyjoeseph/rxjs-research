{-# OPTIONS --safe --guardedness #-}

-- THE ENVIRONMENT A SUBTERM'S RECORD IS STATED IN.  A subterm's plain
-- and elaborated tables are read in environments of hots, each hot
-- carrying its map onto the elaborated hot (`Maps`) and its readers'
-- record (`HotR`).  The record holds wherever the two subscriptions cut
-- every hot in scope alike (`Aligned`) and lie in alike instants
-- (`Linked`).
--
-- STREAMS SUBSCRIBED AT DIFFERENT TIMES AGREE ON ORDER ONLY THROUGH
-- THEIR MAPS.  A flatMap's lane is subscribed past its creator, a row of
-- the source, so it cuts each hot in scope where that row falls among
-- the hot's rows.  So the record carries, past the correspondence itself
-- (`Rest`): every row is linked to its image, every shown row cuts every
-- hot in scope and the stream's own rows of every cut alike with its
-- image, and every pair cutting the subscription alike from before it
-- cuts the stream's rows alike.
module simultaneous.TableEnv where

open import Data.Bool using (true; false; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin)
open import Data.List using (List; []; _∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-lookup)
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _+_; z≤n; s≤s)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong₂)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos; Label; ix; sub; root; cascade; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Unpinned; _≺_; pin; out)
import denotation.EmissionSet as ES
open import denotation.Laws.Modulus using (≺-absurd; ≼-or-≻; ≼-split; ≺-irrefl)
open import denotation.Laws.Worlds using (_⊑_; W⁼; ⊕-identityʳ; here)
import denotation.Laws.Connect as Cn
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact using (_∷_)
import quickcheck.Tabled.Exact as Ex
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.OverStill using (read-still)
open import simultaneous.ElabUndone using (EnvU)
open import simultaneous.Listing using (UncutEnv; read-wk; scanned-wk; of-wk)
open import simultaneous.TableCorr using (Rel; Corr; OkAt)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.OwnRows using (Own; OwnPut)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; reader; joinStep)
open import simultaneous.TablePos using (asRow; asRead; asRoot; Ahead; Alike; HotMap; Linked; Lvl; Order; Ren; Tab; Tab*; Run; Run*; Twin; _⊕ˡ_; hotMap; lane-up; late; ns-ix; other; shownᵇ; wk; π; ψ)
open import simultaneous.TableDen using (Admits; Aligned; AlignedAt; DenOf; HotD; HotsLive; Maps; admits-wk; den; den-cons)
open import simultaneous.PosDown using (Aside; lane-dn)
open import simultaneous.Readings using (instantOf)
open import simultaneous.HotOff using (OffHot)
open import simultaneous.TableFair using (Fair; Good; LinkedOn; Live; Parts; Seated; in-lane; seat-at)

-- A record's map at a cut, as a hot's.
relMap : ∀ {A Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Set} {p p*} → Rel Sp P Q H H* p p* → ℕ → HotMap
relMap {Q = Q} R N = hotMap (Rel.φ R N) (λ k l → Rel.Put R N k l × Σ _ λ e′ → TR (Q N) l e′) (Rel.Late R N) ⊤

-- Shown, so unpinned.
shown-un : ∀ {X : Set} {e : ES.Ev X} → T (shownᵇ e) → Unpinned e
shown-un {e = out _}  _ = tt
shown-un {e = ES.end} _ = tt

-- A put on a row lies past every earlier shown row's image.
PutPast : ∀ {A Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Set} {p p*} → Rel Sp P Q H H* p p* → ℕ → Set
PutPast {P = P} R N = ∀ {k e k′ e′ l} → TR (P N) k e → T (shownᵇ e) → ¬ Rel.Late R N k → TR (P N) k′ e′ → π (relMap R N) k′ l → k ≺ k′
                    → Rel.φ R N k ≺ l

-- Two rows of a flat elaborated table, the one before: the later not
-- under it.
flat-ap : ∀ {X : Set} {Sp′ P₁ Q₁ H₁ H₁* s₁ s₁*} (R₁ : Rel {X} Sp′ P₁ Q₁ H₁ H₁* s₁ s₁*) {M a b e₁ e₂} → TR (Q₁ M) a e₁ → TR (Q₁ M) b e₂ → a ≺ b → ¬ a ⊑ b
flat-ap R₁ {a = a} ya yb lt ([] , eq)    = ≺-irrefl {a} (subst (a ≺_) (trans eq (⊕-identityʳ a)) lt)
flat-ap R₁ ya yb lt (_ ∷ _ , refl) = Rel.flat* R₁ ya yb

-- A shown row's image, a row of the elaborated table.
img-row : ∀ {X : Set} {Sp′ P₁ Q₁ H₁ H₁* s₁ s₁*} (R₁ : Rel {X} Sp′ P₁ Q₁ H₁ H₁* s₁ s₁*) M ⦃ _ : OkAt Sp′ M ⦄ {k e} → TR (P₁ M) k e → T (shownᵇ e)
        → Σ _ (TR (Q₁ M) (Rel.φ R₁ M k))
img-row R₁ M {e = out _} x _ with Corr.row→ (Rel.corr R₁ M) x tt
... | inj₁ ((e′ , y , _) , _) = e′ , y
... | inj₂ (() , _)
img-row R₁ M {e = ES.end} x _ with Corr.row→ (Rel.corr R₁ M) x tt
... | inj₁ ((e′ , y , _) , _) = e′ , y
... | inj₂ (() , _)
img-row R₁ M {e = ES.skip} x ()
img-row R₁ M {e = pin _} x ()

-- A put ahead of a pair before its row lies past the pair's image,
-- not under it.
ahead-back : ∀ {u u* y y*} → Ahead u u* y y* → y ≺ u → y* ≺ u* × ¬ y* ⊑ u*
ahead-back {u} {u*} {y} {y*} (o , a , c , _) lt = other {u*} {y*} a (λ h → ≺-absurd {y} {u} lt (Equivalence.from o h)) , c

-- A table's rows but those under a position.
Off : ∀ {X : Set} → Pos → EmissionSet X → EmissionSet X
Off k t y e = t y e × ¬ (k ⊑ y)

-- WHAT A SUBSCRIPTION REACHES, joining the hot rows listed in its scope.
HotAt : ∀ {Γ} → (ℕ → All Tb.Listed Γ) → ℕ → Pos → Set
HotAt {[]}    ρ N h = ⊥
HotAt {_ ∷ Γ} ρ N h = Σ _ (Rows (All.head (ρ N)) h) ⊎ HotAt {Γ} (λ M → All.tail (ρ M)) N h

-- One of them, by the scope entry listing it.
hot-at : ∀ {Γ} (ρ : ℕ → All Tb.Listed Γ) {N h} {Z : Set} → (∀ {X : Set} (i : X ∈ Γ) {e} → Rows (lookup (ρ N) i) h e → Z) → HotAt ρ N h → Z
hot-at {_ ∷ Γ} ρ {N} {h} f (inj₁ (e , r)) = f (here refl) (subst (λ L → Rows L h e) (at-head (ρ N)) r)
  where
    at-head : ∀ {X} (xs : All Tb.Listed (X ∷ Γ)) → All.head xs ≡ lookup xs (here refl)
    at-head (_ ∷ _) = refl
hot-at {X₀ ∷ Γ} ρ {N} {h} f (inj₂ t) = hot-at {Γ} (λ M → All.tail (ρ M)) (λ i {e} r → f (there i) (subst (λ L → Rows L h e) (at-tail (ρ N) i) r)) t
  where
    at-tail : ∀ (xs : All Tb.Listed (X₀ ∷ Γ)) {X} (i : X ∈ Γ) → lookup (All.tail xs) i ≡ lookup xs (there i)
    at-tail (_ ∷ _) i = refl

at-hot : ∀ {Γ} (ρ : ℕ → All Tb.Listed Γ) {N h} {X : Set} (i : X ∈ Γ) {e} → Rows (lookup (ρ N) i) h e → HotAt ρ N h
at-hot {_ ∷ Γ} ρ {N} {h} (here refl) {e} r = inj₁ (e , subst (λ L → Rows L h e) (at-head (ρ N)) r)
  where
    at-head : ∀ {X} (xs : All Tb.Listed (X ∷ Γ)) → lookup xs (here refl) ≡ All.head xs
    at-head (_ ∷ _) = refl
at-hot {X₀ ∷ Γ} ρ {N} {h} (there i) {e} r = inj₂ (at-hot (λ M → All.tail (ρ M)) i (subst (λ L → Rows L h e) (at-tail (ρ N) i) r))
  where
    at-tail : ∀ (xs : All Tb.Listed (X₀ ∷ Γ)) {X} (i : X ∈ Γ) → lookup xs (there i) ≡ lookup (All.tail xs) i
    at-tail (_ ∷ _) i = refl

World : ∀ {Γ} → (ℕ → All Tb.Listed Γ) → ℕ → Pos → Pos → Set
World ρ N f = W⁼ (HotAt ρ N) f

-- Every row not late linked to its image; every shown row cutting every
-- hot in scope alike with it, and the stream's own rows of every cut
-- but those under it; and every pair before the subscription, cutting
-- it alike, cuts the stream's rows alike.
--
-- ANOTHER PART'S ROWS, as a join holds them: two rows' images neither
-- over the other (`apart`), a put on a later row's image or apart from
-- it (`put-apart`), and past every earlier shown row's image
-- (`put-past`), one that carries no image ordered against every image
-- (`put-twin`); every row and put ordered against a pair fair to the
-- stream (`twin`, `put-ahead`), a pin's connect too, as its elaborated
-- pin's (`pin-fair`); its rows and puts fair to a
-- subscription under another of its rows (`fair-below`), or to one the
-- stream is another part of (`fair-apart`).  A join's lane subscribes
-- under its source's value, so the source's other rows are fair to the
-- lane, and one lane's to another's through it.
--
-- WHERE ITS ROWS LIE AMONG THE LANES: whatever subscribes under a live
-- row is seated (`own-seat`), and sees what made the instants of the
-- row's own puts (`put-roots`).
--
-- ANCHORED APART FROM ITS SUBSCRIPTION (`f`, `f*`): a stream an
-- elaboration reads off a hot subscribes under a sibling of what the
-- reader shows, so its pairs are another part's only as the whole
-- elaboration's are; `Rest` anchors at the record's own subscription.
record RestAt {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (f f* : Pos) {Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Set} {p p*}
            (R : Rel Sp P Q H H* p p*) : Set₁ where
  field
    linked    : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → Unpinned e → ¬ Rel.Late R N k → Linked k (Rel.φ R N k)
    cuts      : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → T (shownᵇ e) → AlignedAt Ψ ρ N k (Rel.φ R N k)
    seen      : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt Ψ ρ N q q* → Lvl q q* f f* → q ≺ f → Alike (relMap R N) (TR (P N)) q q*
    apart      : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (P N) k e → TR (P N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Rel.Late R N k → ¬ Rel.Late R N k′ → ¬ k ≡ k′
               → ¬ Rel.φ R N k ⊑ Rel.φ R N k′
    put-apart  : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (P N) k e → Rel.Put R N k l → TR (P N) k′ e′ → Unpinned e′ → ¬ Rel.Late R N k′ → k ≺ k′
               → ¬ l ⊑ Rel.φ R N k′ ⊎ l ≡ Rel.φ R N k′
    put-past   : ∀ N ⦃ _ : OkAt Sp N ⦄ → PutPast R N
    twin       : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u*} → Fair Ψ ρ N f f* b u u* → ∀ {k e} → TR (P N) k e → Unpinned e → ¬ Rel.Late R N k
               → Order b u u* k (Rel.φ R N k)
    put-ahead  : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair Ψ ρ N f f* asRow u u* → ∀ {k e l} → TR (P N) k e → Rel.Put R N k l → Aside k l u u*
    put-twin   : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (P N) k e → ¬ Own (TR (P N)) (Rel.Late R N) k → Rel.Put R N k l → TR (P N) k′ e′ → Unpinned e′ → ¬ Rel.Late R N k′
               → Aside k l k′ (Rel.φ R N k′)
    pin-fair   : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair Ψ ρ N f f* asRow u u* → ∀ {k r l p′} → TR (P N) k (pin r) → Rel.Put R N k l → TR (Q N) l (pin p′)
               → u* ≺ p′ → u ≺ r
    -- a stream's own live rows cut its pins' connects as their images do
    pin-own    : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (P N) y e → Unpinned e → ¬ Rel.Late R N y → ∀ {k r l p′} → TR (P N) k (pin r) → Rel.Put R N k l → TR (Q N) l (pin p′)
               → Rel.φ R N y ≺ p′ → y ≺ r
    fair-below : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (P N) y e → Unpinned e → ¬ Rel.Late R N y → ∀ l ls l* ls*
               → Parts Ψ ρ R N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    fair-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Good Ψ ρ N f f* w w* → Parts Ψ ρ R N w w* (λ _ → ⊤)
    own-seat   : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (P N) y e → Unpinned e → ¬ Rel.Late R N y → ∀ l ls l* ls* → Seated Ψ ρ N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*))
    -- what made a put's instant, seen from whatever subscribes under the
    -- row's own image
    put-roots  : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e e′ m} → TR (P N) y e → Unpinned e → ¬ Rel.Late R N y → TR (P N) y e′ → Rel.Put R N y m → ∀ l ls l* ls*
               → ∀ {t c r r*} → instantOf y ≡ cascade t r c → instantOf m ≡ cascade t r* c → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*)) asRoot r r*

Rest : ∀ {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) {Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Set} {p p*}
     → Rel Sp P Q H H* p p* → Set₁
Rest Ψ ρ {p = p} {p*} R = RestAt Ψ ρ p p* R

-- A relation read at families of overruns no plainer than its own.
over-in : ∀ {A Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {V V* W W* : ℕ → Pos → Set} {p p*} → Rel Sp P Q V V* p p*
        → (∀ {N b} → V N b → W N b) → (∀ {N b} → W* N b → V* N b) → Rel Sp P Q W W* p p*
over-in R v v* = record
  { φ = Rel.φ R ; Put = Rel.Put R ; Late = Rel.Late R ; Hd = Rel.Hd R ; side = Rel.side R ; side* = Rel.side* R ; corr = λ N → Rel.corr R N
  ; over = λ N w → let (b , x , le) = Rel.over R N (v* w) in b , v x , le ; after-φ = Rel.after-φ R }

rest-in : ∀ {Γ A} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {f f* Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {V V* W W* : ℕ → Pos → Set} {p p*}
            (R : Rel Sp P Q V V* p p*) (v : ∀ {N b} → V N b → W N b) (v* : ∀ {N b} → W* N b → V* N b) → RestAt Ψ ρ f f* R → RestAt Ψ ρ f f* (over-in R v v*)
rest-in R v v* Rs = record
  { linked = λ N → linked N ; cuts = λ N → cuts N ; seen = λ N → seen N ; apart = λ N → apart N ; put-apart = λ N → put-apart N
  ; put-past = λ N → put-past N ; twin = λ N → twin N ; put-ahead = λ N → put-ahead N ; put-twin = λ N → put-twin N ; pin-fair = λ N → pin-fair N
  ; pin-own = λ N → pin-own N ; fair-below = λ N → fair-below N ; fair-apart = λ N → fair-apart N ; own-seat = λ N → own-seat N ; put-roots = λ N → put-roots N }
  where open RestAt Rs

-- A LIVE ROW IN A HOT ROW'S LANE: its image in the image's lane, and the
-- lane's reader another part's from whatever subscribes under the row.
own-lane : ∀ {Γ A} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {f f* Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Set} {p p*}
           {R : Rel Sp P Q H H* p p*} → RestAt Ψ ρ f f* R → ∀ N ⦃ _ : OkAt Sp N ⦄ {j e} → TR (P N) j e → Unpinned e → ¬ Rel.Late R N j
         → ∀ {X} (i : X ∈ Γ) {h v ys} → Live Ψ ρ N i h → j ≡ h ⊕ˡ (sub v ∷ ys)
         → Σ Pos λ v* → Σ (List Label) λ ys* → (Rel.φ R N j ≡ ψ (Ψ i N) h ⊕ˡ (sub v* ∷ ys*))
           × (∀ l ls l* ls* → Fair Ψ ρ N (j ⊕ˡ (l ∷ ls)) (Rel.φ R N j ⊕ˡ (l* ∷ ls*)) asRead v v*)
own-lane {Ψ = Ψ} {ρ} {R = R} Rs N {j} x un nl i {h} {v} {ys} lv eq
  with in-lane (RestAt.own-seat Rs N x un nl (ix 0) [] (ix 0) []) i {h} {v} {ys L.++ (ix 0 ∷ [])} lv (lane-dn {j} {h} {v} {ys} (ix 0 ∷ []) eq)
... | v* , ys₀ , e₀ , _ with lane-up (Rel.φ R N j) (ix 0 ∷ []) {ψ (Ψ i N) h} {v*} {ys₀} ns-ix e₀
...   | ys* , e* = v* , ys* , e* , (λ l ls l* ls* →
          seat-at (RestAt.own-seat Rs N x un nl l ls l* ls*) i {h} {v} {ys L.++ (l ∷ ls)} {v*} {ys* L.++ (l* ∷ ls*)} lv
            (lane-dn {j} {h} {v} {ys} (l ∷ ls) eq) (lane-dn {Rel.φ R N j} {ψ (Ψ i N) h} {v*} {ys*} (l* ∷ ls*) e*))

-- Two rows of a record, the one no prefix of the other.
rel-pre : ∀ {A Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Set} {p p*} (R : Rel Sp P Q H H* p p*) {N y y′ e e′}
        → TR (P N) y e → TR (P N) y′ e′ → ¬ y ≡ y′ → ¬ y ⊑ y′
rel-pre R {y = y} z z′ n ([] , eq)    = n (sym (trans eq (⊕-identityʳ y)))
rel-pre R z z′ n (_ ∷ _ , refl) = Rel.flat R z z′

-- Two rows of a record, neither late, their images apart: ordered, timed
-- and apart as their images.
img-twin : ∀ {A Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Set} {p p*} (R : Rel Sp P Q H H* p p*) N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′}
         → TR (P N) k e → TR (P N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Rel.Late R N k → ¬ Rel.Late R N k′ → ¬ k ≡ k′
         → ¬ Rel.φ R N k ⊑ Rel.φ R N k′ → ¬ Rel.φ R N k′ ⊑ Rel.φ R N k → Twin k (Rel.φ R N k) k′ (Rel.φ R N k′)
img-twin R N {k} {k′} x x′ un un′ nl nl′ ne a a′ =
  mk⇔ (Corr.mono C x x′ un un′ nl nl′) back , mk⇔ (Equivalence.from i) (Equivalence.to i)
  , rel-pre R x x′ ne , rel-pre R x′ x (λ e → ne (sym e)) , a , a′
  where
    C = Rel.corr R N
    i = Corr.inst C x x′ un un′ nl nl′
    back : Rel.φ R N k ≺ Rel.φ R N k′ → k ≺ k′
    back h with ≼-or-≻ k′ k
    ... | inj₂ lt = lt
    ... | inj₁ le with ≼-split {k′} {k} le
    ...   | inj₁ lt   = ⊥-elim (≺-absurd {Rel.φ R N k} {Rel.φ R N k′} h (Corr.mono C x′ x un′ un nl′ nl lt))
    ...   | inj₂ refl = ⊥-elim (ne refl)

-- And so any two of a record holding its order facts.
rel-twin : ∀ {Γ A} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {f f* Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Set} {p p*}
           {R : Rel Sp P Q H H* p p*} → RestAt Ψ ρ f f* R → ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (P N) k e → TR (P N) k′ e′ → Unpinned e → Unpinned e′
         → ¬ Rel.Late R N k → ¬ Rel.Late R N k′ → ¬ k ≡ k′ → Twin k (Rel.φ R N k) k′ (Rel.φ R N k′)
rel-twin {R = R} Rs N x x′ un un′ nl nl′ ne =
  img-twin R N x x′ un un′ nl nl′ ne (RestAt.apart Rs N x x′ un un′ nl nl′ ne) (RestAt.apart Rs N x′ x un′ un nl′ nl (λ e → ne (sym e)))

-- HEARD FROM A HOT: a position in the instant of a row of an elaborated
-- hot in scope.  An elaborated flatMap watches every hot, so it shows a
-- row wherever one emits.
Heard : ∀ {Γ Δ} → Ren Γ Δ → (ℕ → All Tb.Listed Δ) → ℕ → Pos → Set
Heard {Γ} ρι ρ* N m = Σ (Fin (L.length Γ)) λ i → Σ Pos λ h → Σ _ λ e →
  Rows (lookup (ρ* N) (ρι (∈-map⁺ AIE (∈-lookup {xs = Γ} i)))) h e × instantOf h ≡ instantOf m

-- Heard by its instant alone.
heard-in : ∀ {Γ Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) {N} m m′ → instantOf m ≡ instantOf m′ → Heard ρι ρ* N m → Heard ρι ρ* N m′
heard-in _ _ _ _ eq (i , h , e , y , ih) = i , h , e , y , trans ih eq

-- A SUBTERM'S RECORD, each side overrunning its cuts where its tree does.
-- What it calls heard, a hot in scope emits in that instant (`hears`).
record Out {Γ Δ A} (n : ℕ) (o : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (ρι : Ren Γ Δ)
           (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N)) (Ψ : Maps Γ) (Sp : ℕ → Set) (D : DenOf ρ) (D* : DenOf ρ*) (p p* : Pos) : Set₁ where
  constructor out
  field
    rel   : Rel Sp (Tab n o ρ p) (Tab* n ρι o ρ* p*) (Run n o ρ p) (Run* n ρι o ρ* p*) p p*
    rest  : Rest Ψ ρ rel
    hears : ∀ {N m} → Rel.Hd rel N m → Heard ρι ρ* N m

-- A hot in scope: its two readers' record wherever they are subscribed
-- alike.
HotR : ∀ {Γ Δ X} → X ∈ Γ → (ρ : ℕ → All Tb.Listed Γ) → Ren Γ Δ → (ρ* : ℕ → All Tb.Listed Δ) → Maps Γ → DenOf ρ → DenOf ρ* → Set₁
HotR i ρ ρι ρ* Ψ D D* = ∀ uρ uρ* n p p* → Admits D p → Admits D* p* → ∀ {Sp} → Aligned Ψ ρ Sp p p* → LinkedOn Ψ ρ Sp p p* → Out n (connected i) ρ uρ ρι ρ* uρ* Ψ Sp D D* p p*

-- A record's rows read off a hot's.
OffRel : ∀ {Γ X} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (i : X ∈ Γ) {A Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Set} {q q*}
       → Rel Sp P Q H H* q q* → ℕ → Set₁
OffRel Ψ ρ i {P = P} {q = q} {q*} R N = OffHot Ψ ρ i N q q* (TR (P N)) (Rel.φ R N) (Rel.Put R N) (Rel.Late R N)

-- Each of its readers reads its rows.
HotOffR : ∀ {Γ Δ X} (i : X ∈ Γ) {ρ : ℕ → All Tb.Listed Γ} {ρι : Ren Γ Δ} {ρ* : ℕ → All Tb.Listed Δ} (Ψ : Maps Γ) (D : DenOf ρ) (D* : DenOf ρ*) → HotR i ρ ρι ρ* Ψ D D* → Set₁
HotOffR i {ρ} Ψ D D* h = ∀ uρ uρ* n p p* (a : Admits D p) (a* : Admits D* p*) {Sp} (al : Aligned Ψ ρ Sp p p*) (lk : LinkedOn Ψ ρ Sp p p*) N ⦃ _ : OkAt Sp N ⦄
                       → OffRel Ψ ρ i (Out.rel (h uρ uρ* n p p* a a* al lk)) N

record EnvR {Γ Δ} (ρ : ℕ → All Tb.Listed Γ) (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) : Set₁ where
  constructor envR
  field
    maps : Maps Γ
    lw   : DenOf ρ
    lw*  : DenOf ρ*
    hot  : ∀ {X} (i : X ∈ Γ) → HotR i ρ ρι ρ* maps lw lw*
    hot-off : ∀ {X} (i : X ∈ Γ) → HotOffR i maps lw lw* (hot i)
    -- No elaborated hot a program reads ends a lane.
    unended : ∀ N → EnvU ρι (den lw* N)
open EnvR public

-- Wherever the two are subscribed alike, each admissibly.
Holds : ∀ {Γ Δ A} → ℕ → Obs Timeline Γ A → (ρ : ℕ → All Tb.Listed Γ) → (∀ N → UncutEnv (ρ N)) → (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ)
      → (∀ N → UncutEnv (ρ* N)) → EnvR ρ ρι ρ* → Set₁
Holds n o ρ uρ ρι ρ* uρ* env = ∀ p p* → Admits (lw env) p → Admits (lw* env) p* → ∀ {Sp} → Aligned (maps env) ρ Sp p p* → LinkedOn (maps env) ρ Sp p p*
                             → Out n o ρ uρ ρι ρ* uρ* (maps env) Sp (lw env) (lw* env) p p*

-- In every environment of uncut tables whose hots are related.
Full : ∀ {Γ A} → ℕ → Obs Timeline Γ A → Set₁
Full {Γ} n o = ∀ (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N))
             → ∀ {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N)) → (env : EnvR ρ ρι ρ*) → Holds n o ρ uρ ρι ρ* uρ* env

-- A SUBTERM'S RECORD, FROM ITS LISTINGS' EQUATIONS: a relation of what
-- the subterm and its elaboration list, each opened one former deep, that
-- overruns wherever the plain tree does and nowhere the elaborated does
-- not.
out-at : ∀ {Γ Δ A n} {o : Obs Timeline Γ A} {ρ : ℕ → All Tb.Listed Γ} {uρ : ∀ N → UncutEnv (ρ N)} {ρι : Ren Γ Δ} {ρ* : ℕ → All Tb.Listed Δ}
           {uρ* : ∀ N → UncutEnv (ρ* N)} {Ψ : Maps Γ} {Sp} {D : DenOf ρ} {D* : DenOf ρ*} {p p* P Q V V*}
       → Tab n o ρ p ≡ P → Tab* n ρι o ρ* p* ≡ Q
       → (R : Rel Sp P Q V V* p p*) → (∀ {N b} → V N b → Run n o ρ p N b) → (∀ {N b} → Run* n ρι o ρ* p* N b → V* N b)
       → Rest Ψ ρ R → (∀ {N m} → Rel.Hd R N m → Heard ρι ρ* N m)
       → Out n o ρ uρ ρι ρ* uρ* Ψ Sp D D* p p*
out-at refl refl R v v* r h = out (over-in R v v*) (rest-in R v v* r) h

-- And reads a hot as its relation does.
off-at : ∀ {Γ Δ A X n} {o : Obs Timeline Γ A} {ρ : ℕ → All Tb.Listed Γ} {uρ : ∀ N → UncutEnv (ρ N)} {ρι : Ren Γ Δ} {ρ* : ℕ → All Tb.Listed Δ}
           {uρ* : ∀ N → UncutEnv (ρ* N)} {Ψ : Maps Γ} {Sp} {D : DenOf ρ} {D* : DenOf ρ*} {p p* P Q V V*} {i : X ∈ Γ}
           (e : Tab n o ρ p ≡ P) (e* : Tab* n ρι o ρ* p* ≡ Q)
           {R : Rel Sp P Q V V* p p*} {v : ∀ {N b} → V N b → Run n o ρ p N b} {v* : ∀ {N b} → Run* n ρι o ρ* p* N b → V* N b}
           {r : Rest Ψ ρ R} {h : ∀ {N m} → Rel.Hd R N m → Heard ρι ρ* N m} {N}
       → OffRel Ψ ρ i R N → OffRel Ψ ρ i (Out.rel (out-at {uρ = uρ} {uρ* = uρ*} {D = D} {D*} e e* R v v* r h)) N
off-at refl refl o = o

-- A HOT'S READER LISTS ITS HOT WHATEVER ELSE IS IN SCOPE: its record
-- under one more elaborated binder, and that record's map its own.
opaque
  rd-wk : ∀ {Γ Δ X Y n} {i : X ∈ Γ} {ρ : ℕ → All Tb.Listed Γ} {uρ : ∀ N → UncutEnv (ρ N)} {ρι : Ren Γ Δ} {ρ* : ℕ → All Tb.Listed Δ} {t : ℕ → Tb.Listed Y}
            {uρ* : ∀ N → UncutEnv (t N ∷ ρ* N)} {Ψ : Maps Γ} {Sp} {D : DenOf ρ} {D* : DenOf ρ*} (h : HotD D* t) {p p*}
        → Out n (connected i) ρ uρ ρι ρ* (λ N → proj₂ (uρ* N)) Ψ Sp D D* p p*
        → Out n (connected i) ρ uρ (wk ρι) (λ N → t N ∷ ρ* N) uρ* Ψ Sp D (den-cons h) p p*
  rd-wk {X = X} {n = n} {i = i} {ρι = ρι} {ρ*} {t} {uρ*} {D* = D*} h {p* = p*} O =
    out-at refl (read-wk (3 +_) n (ρι (∈-map⁺ AIE i)) t ρ* (λ x → proj₁ (proj₂ x)) (λ x → proj₂ (proj₂ x)) (joinStep {X}) (true , ([] , [])) p*)
      (Out.rel O) (λ x → x) (λ {N} x → ⊥-elim (read-still (3 + N) n (connected (there (ρι (∈-map⁺ AIE i)))) (t N ∷ ρ* N) p* (s≤s (s≤s (s≤s z≤n))) tt x)) (Out.rest O) (Out.hears O)

  rd-wk-off : ∀ {Γ Δ X Y n} {i : X ∈ Γ} {ρ : ℕ → All Tb.Listed Γ} {uρ : ∀ N → UncutEnv (ρ N)} {ρι : Ren Γ Δ} {ρ* : ℕ → All Tb.Listed Δ} {t : ℕ → Tb.Listed Y}
                {uρ* : ∀ N → UncutEnv (t N ∷ ρ* N)} {Ψ : Maps Γ} {Sp} {D : DenOf ρ} {D* : DenOf ρ*} (h : HotD D* t) {p p*}
                (O : Out n (connected i) ρ uρ ρι ρ* (λ N → proj₂ (uρ* N)) Ψ Sp D D* p p*) {N}
            → OffRel Ψ ρ i (Out.rel O) N → OffRel Ψ ρ i (Out.rel (rd-wk {uρ* = uρ*} h O)) N
  rd-wk-off {X = X} {n = n} {i = i} {ρι = ρι} {ρ*} {t} {uρ*} {D* = D*} h {p* = p*} O o =
    off-at {o = connected i} {ρι = wk ρι} {ρ* = λ N → t N ∷ ρ* N} refl (read-wk (3 +_) n (ρι (∈-map⁺ AIE i)) t ρ* (λ x → proj₁ (proj₂ x)) (λ x → proj₂ (proj₂ x)) (joinStep {X}) (true , ([] , [])) p*) o

-- An elaborated binder no plain subterm reads changes no reader.
env-wk : ∀ {Γ Δ X} {ρ : ℕ → All Tb.Listed Γ} {ρι : Ren Γ Δ} {ρ* : ℕ → All Tb.Listed Δ} {t : ℕ → Tb.Listed X}
       → (env : EnvR ρ ρι ρ*) → HotD (lw* env) t → EnvR ρ (wk ρι) (λ N → t N ∷ ρ* N)
env-wk env h = envR (maps env) (lw env) (den-cons h) (λ i uρ uρ* n p p* a a* al lk →
  rd-wk h (hot env i uρ (λ N → proj₂ (uρ* N)) n p p* a (admits-wk h a*) al lk))
  (λ i uρ uρ* n p p* a a* al lk N → rd-wk-off h _ (hot-off env i uρ (λ N → proj₂ (uρ* N)) n p p* a (admits-wk h a*) al lk N))
  (λ N i → unended env N i)

