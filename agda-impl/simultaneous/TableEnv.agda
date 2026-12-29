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
-- hot in scope and the stream's own rows alike with its
-- image, and every pair cutting the subscription alike from before it
-- cuts the stream's rows alike.
module simultaneous.TableEnv where

open import Data.Bool using (true; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin)
open import Data.List using (List; []; _∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-lookup)
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (_+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos; Label; ix; sub; root; cascade; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Unpinned; _≺_; pin; out)
import denotation.EmissionSet as ES
open import denotation.Laws.Modulus using (≺-absurd; ≼-or-≻; ≼-split; ≺-irrefl)
open import denotation.Laws.Worlds using (_⊑_; W⁼; ⊕-identityʳ; here)
import denotation.Laws.Connect as Cn
open import quickcheck.Tabled using (Table)
open import quickcheck.Tabled.Exact using (_∷_)
import quickcheck.Tabled.Exact as Ex
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.OverStill using (read-still)
open import simultaneous.ElabUndone using (EnvU)
open import simultaneous.Listing using (read-wk)
open import simultaneous.TableCorr using (Rel; Corr)
open import simultaneous.TableKit using (TR)
open import simultaneous.OwnRows using (Own)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; reader; joinStep)
open import simultaneous.TablePos using (asRow; asRead; asRoot; Ahead; Alike; HotMap; Linked; Lvl; Order; Ren; Tab*; Run*; Twin; _⊕ˡ_; hotMap; lane-up; ns-ix; other; shownᵇ; wk; π; ψ)
open import simultaneous.TableDen using (Admits; Aligned; DenOf; HotD; Maps; admits-wk; den; den-cons)
open import simultaneous.PosDown using (Aside; lane-dn)
open import simultaneous.Readings using (instantOf)
open import simultaneous.HotOff using (OffHot)
open import simultaneous.TableFair using (Fair; Good; LinkedOn; Live; Parts; Seated; in-lane; seat-at)
open import simultaneous.Budget using (Budget; Run; Tab; defers; leaves)

-- A record's map, as a hot's.
relMap : ∀ {A} {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set} {p p*} → Rel P Q H H* p p* → HotMap
relMap {Q = Q} R = hotMap (Rel.φ R) (λ k l → Rel.Put R k l × Σ _ λ e′ → TR Q l e′) (Rel.Late R)

-- Shown, so unpinned.
shown-un : ∀ {X : Set} {e : ES.Ev X} → T (shownᵇ e) → Unpinned e
shown-un {e = out _}  _ = tt
shown-un {e = ES.end} _ = tt

-- A put on a row lies past every earlier shown row's image.
PutPast : ∀ {A} {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set} {p p*} → Rel P Q H H* p p* → Set
PutPast {P = P} R = ∀ {k e k′ e′ l} → TR P k e → T (shownᵇ e) → ¬ Rel.Late R k → TR P k′ e′ → π (relMap R) k′ l → k ≺ k′
                    → Rel.φ R k ≺ l

-- Two rows of a flat elaborated table, the one before: the later not
-- under it.
flat-ap : ∀ {X : Set} {P₁ Q₁ H₁ H₁* s₁ s₁*} (R₁ : Rel {X} P₁ Q₁ H₁ H₁* s₁ s₁*) {a b e₁ e₂} → TR Q₁ a e₁ → TR Q₁ b e₂ → a ≺ b → ¬ a ⊑ b
flat-ap R₁ {a = a} ya yb lt ([] , eq)    = ≺-irrefl {a} (subst (a ≺_) (trans eq (⊕-identityʳ a)) lt)
flat-ap R₁ ya yb lt (_ ∷ _ , refl) = Rel.flat* R₁ ya yb

-- A shown row's image, a row of the elaborated table.
img-row : ∀ {X : Set} {P₁ Q₁ H₁ H₁* s₁ s₁*} (R₁ : Rel {X} P₁ Q₁ H₁ H₁* s₁ s₁*) {k e} → TR P₁ k e → T (shownᵇ e)
        → Σ _ (TR Q₁ (Rel.φ R₁ k))
img-row R₁ {e = out _} x _ with Corr.row→ (Rel.corr R₁) x tt
... | inj₁ ((e′ , y , _) , _) = e′ , y
... | inj₂ (() , _)
img-row R₁ {e = ES.end} x _ with Corr.row→ (Rel.corr R₁) x tt
... | inj₁ ((e′ , y , _) , _) = e′ , y
... | inj₂ (() , _)
img-row R₁ {e = ES.skip} x ()
img-row R₁ {e = pin _} x ()

-- A put ahead of a pair before its row lies past the pair's image,
-- not under it.
ahead-back : ∀ {u u* y y*} → Ahead u u* y y* → y ≺ u → y* ≺ u* × ¬ y* ⊑ u*
ahead-back {u} {u*} {y} {y*} (o , a , c , _) lt = other {u*} {y*} a (λ h → ≺-absurd {y} {u} lt (Equivalence.from o h)) , c

-- A table's rows but those under a position.
Off : ∀ {X : Set} → Pos → EmissionSet X → EmissionSet X
Off k t y e = t y e × ¬ (k ⊑ y)

-- WHAT A SUBSCRIPTION REACHES, joining the hot rows listed in its scope.
HotAt : ∀ {Γ} → All Table Γ → Pos → Set
HotAt {[]}    ρ h = ⊥
HotAt {_ ∷ Γ} ρ h = Σ _ (TR (All.head ρ) h) ⊎ HotAt {Γ} (All.tail ρ) h

-- One of them, by the scope entry listing it.
hot-at : ∀ {Γ} (ρ : All Table Γ) {h} {Z : Set} → (∀ {X : Set} (i : X ∈ Γ) {e} → TR (lookup ρ i) h e → Z) → HotAt ρ h → Z
hot-at {_ ∷ Γ} ρ {h} f (inj₁ (e , r)) = f (here refl) (subst (λ L → TR L h e) (at-head ρ) r)
  where
    at-head : ∀ {X} (xs : All Table (X ∷ Γ)) → All.head xs ≡ lookup xs (here refl)
    at-head (_ ∷ _) = refl
hot-at {X₀ ∷ Γ} ρ {h} f (inj₂ t) = hot-at {Γ} (All.tail ρ) (λ i {e} r → f (there i) (subst (λ L → TR L h e) (at-tail ρ i) r)) t
  where
    at-tail : ∀ (xs : All Table (X₀ ∷ Γ)) {X} (i : X ∈ Γ) → lookup (All.tail xs) i ≡ lookup xs (there i)
    at-tail (_ ∷ _) i = refl

at-hot : ∀ {Γ} (ρ : All Table Γ) {h} {X : Set} (i : X ∈ Γ) {e} → TR (lookup ρ i) h e → HotAt ρ h
at-hot {_ ∷ Γ} ρ {h} (here refl) {e} r = inj₁ (e , subst (λ L → TR L h e) (at-head ρ) r)
  where
    at-head : ∀ {X} (xs : All Table (X ∷ Γ)) → lookup xs (here refl) ≡ All.head xs
    at-head (_ ∷ _) = refl
at-hot {X₀ ∷ Γ} ρ {h} (there i) {e} r = inj₂ (at-hot (All.tail ρ) i (subst (λ L → TR L h e) (at-tail ρ i) r))
  where
    at-tail : ∀ (xs : All Table (X₀ ∷ Γ)) {X} (i : X ∈ Γ) → lookup xs (there i) ≡ lookup (All.tail xs) i
    at-tail (_ ∷ _) i = refl

World : ∀ {Γ} → All Table Γ → Pos → Pos → Set
World ρ f = W⁼ (HotAt ρ) f

-- Every row not late linked to its image; every shown row cutting every
-- hot in scope alike with it, and the stream's own rows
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
record RestAt {Γ A} (Ψ : Maps Γ) (ρ : All Table Γ) (f f* : Pos) {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set} {p p*}
            (R : Rel P Q H H* p p*) : Set₁ where
  field
    linked    : ∀ {k e} → TR P k e → Unpinned e → ¬ Rel.Late R k → Linked k (Rel.φ R k)
    cuts      : ∀ {k e} → TR P k e → T (shownᵇ e) → Aligned Ψ ρ k (Rel.φ R k)
    seen      : ∀ {q q*} → Aligned Ψ ρ q q* → Lvl q q* f f* → q ≺ f → Alike (relMap R) (TR P) q q*
    apart      : ∀ {k k′ e e′} → TR P k e → TR P k′ e′ → Unpinned e → Unpinned e′ → ¬ Rel.Late R k → ¬ Rel.Late R k′ → ¬ k ≡ k′
               → ¬ Rel.φ R k ⊑ Rel.φ R k′
    put-apart  : ∀ {k e l k′ e′} → TR P k e → Rel.Put R k l → TR P k′ e′ → Unpinned e′ → ¬ Rel.Late R k′ → k ≺ k′
               → ¬ l ⊑ Rel.φ R k′ ⊎ l ≡ Rel.φ R k′
    put-past   : PutPast R
    twin       : ∀ {b u u*} → Fair Ψ ρ f f* b u u* → ∀ {k e} → TR P k e → Unpinned e → ¬ Rel.Late R k
               → Order b u u* k (Rel.φ R k)
    put-ahead  : ∀ {u u*} → Fair Ψ ρ f f* asRow u u* → ∀ {k e l} → TR P k e → Rel.Put R k l → Aside k l u u*
    put-twin   : ∀ {k e l k′ e′} → TR P k e → ¬ Own (TR P) (Rel.Late R) k → Rel.Put R k l → TR P k′ e′ → Unpinned e′ → ¬ Rel.Late R k′
               → Aside k l k′ (Rel.φ R k′)
    pin-fair   : ∀ {u u*} → Fair Ψ ρ f f* asRow u u* → ∀ {k r l p′} → TR P k (pin r) → Rel.Put R k l → TR Q l (pin p′)
               → u* ≺ p′ → u ≺ r
    -- a stream's own live rows cut its pins' connects as their images do
    pin-own    : ∀ {y e} → TR P y e → Unpinned e → ¬ Rel.Late R y → ∀ {k r l p′} → TR P k (pin r) → Rel.Put R k l → TR Q l (pin p′)
               → Rel.φ R y ≺ p′ → y ≺ r
    fair-below : ∀ {y e} → TR P y e → Unpinned e → ¬ Rel.Late R y → ∀ l ls l* ls*
               → Parts Ψ ρ R (y ⊕ˡ (l ∷ ls)) (Rel.φ R y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    fair-apart : ∀ {w w*} → Good Ψ ρ f f* w w* → Parts Ψ ρ R w w* (λ _ → ⊤)
    own-seat   : ∀ {y e} → TR P y e → Unpinned e → ¬ Rel.Late R y → ∀ l ls l* ls* → Seated Ψ ρ (y ⊕ˡ (l ∷ ls)) (Rel.φ R y ⊕ˡ (l* ∷ ls*))
    -- what made a put's instant, seen from whatever subscribes under the
    -- row's own image
    put-roots  : ∀ {y e e′ m} → TR P y e → Unpinned e → ¬ Rel.Late R y → TR P y e′ → Rel.Put R y m → ∀ l ls l* ls*
               → ∀ {t c r r*} → instantOf y ≡ cascade t r c → instantOf m ≡ cascade t r* c → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) (Rel.φ R y ⊕ˡ (l* ∷ ls*)) asRoot r r*

Rest : ∀ {Γ A} (Ψ : Maps Γ) (ρ : All Table Γ) {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set} {p p*}
     → Rel P Q H H* p p* → Set₁
Rest Ψ ρ {p = p} {p*} R = RestAt Ψ ρ p p* R

-- A relation read at overruns no plainer than its own.
over-in : ∀ {A} {P : Table A} {Q : Table (IE A)} {V V* W W* : Pos → Set} {p p*} → Rel P Q V V* p p*
        → (∀ {b} → V b → W b) → (∀ {b} → W* b → V* b) → Rel P Q W W* p p*
over-in R v v* = record
  { φ = Rel.φ R ; Put = Rel.Put R ; Late = Rel.Late R ; Hd = Rel.Hd R ; side = Rel.side R ; side* = Rel.side* R ; corr = Rel.corr R
  ; over = λ w → let (b , x , le) = Rel.over R (v* w) in b , v x , le ; after-φ = Rel.after-φ R }

rest-in : ∀ {Γ A} {Ψ : Maps Γ} {ρ : All Table Γ} {f f*} {P : Table A} {Q : Table (IE A)} {V V* W W* : Pos → Set} {p p*}
            (R : Rel P Q V V* p p*) (v : ∀ {b} → V b → W b) (v* : ∀ {b} → W* b → V* b) → RestAt Ψ ρ f f* R → RestAt Ψ ρ f f* (over-in R v v*)
rest-in R v v* Rs = record
  { linked = linked ; cuts = cuts ; seen = seen ; apart = apart ; put-apart = put-apart
  ; put-past = put-past ; twin = twin ; put-ahead = put-ahead ; put-twin = put-twin ; pin-fair = pin-fair
  ; pin-own = pin-own ; fair-below = fair-below ; fair-apart = fair-apart ; own-seat = own-seat ; put-roots = put-roots }
  where open RestAt Rs

-- A LIVE ROW IN A HOT ROW'S LANE: its image in the image's lane, and the
-- lane's reader another part's from whatever subscribes under the row.
own-lane : ∀ {Γ A} {Ψ : Maps Γ} {ρ : All Table Γ} {f f*} {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set} {p p*}
           {R : Rel P Q H H* p p*} → RestAt Ψ ρ f f* R → ∀ {j e} → TR P j e → Unpinned e → ¬ Rel.Late R j
         → ∀ {X} (i : X ∈ Γ) {h v ys} → Live Ψ ρ i h → j ≡ h ⊕ˡ (sub v ∷ ys)
         → Σ Pos λ v* → Σ (List Label) λ ys* → (Rel.φ R j ≡ ψ (Ψ i) h ⊕ˡ (sub v* ∷ ys*))
           × (∀ l ls l* ls* → Fair Ψ ρ (j ⊕ˡ (l ∷ ls)) (Rel.φ R j ⊕ˡ (l* ∷ ls*)) asRead v v*)
own-lane {Ψ = Ψ} {ρ} {R = R} Rs {j} x un nl i {h} {v} {ys} lv eq
  with in-lane (RestAt.own-seat Rs x un nl (ix 0) [] (ix 0) []) i {h} {v} {ys L.++ (ix 0 ∷ [])} lv (lane-dn {j} {h} {v} {ys} (ix 0 ∷ []) eq)
... | v* , ys₀ , e₀ , _ with lane-up (Rel.φ R j) (ix 0 ∷ []) {ψ (Ψ i) h} {v*} {ys₀} ns-ix e₀
...   | ys* , e* = v* , ys* , e* , (λ l ls l* ls* →
          seat-at (RestAt.own-seat Rs x un nl l ls l* ls*) i {h} {v} {ys L.++ (l ∷ ls)} {v*} {ys* L.++ (l* ∷ ls*)} lv
            (lane-dn {j} {h} {v} {ys} (l ∷ ls) eq) (lane-dn {Rel.φ R j} {ψ (Ψ i) h} {v*} {ys*} (l* ∷ ls*) e*))

-- Two rows of a record, the one no prefix of the other.
rel-pre : ∀ {A} {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set} {p p*} (R : Rel P Q H H* p p*) {y y′ e e′}
        → TR P y e → TR P y′ e′ → ¬ y ≡ y′ → ¬ y ⊑ y′
rel-pre R {y = y} z z′ n ([] , eq)    = n (sym (trans eq (⊕-identityʳ y)))
rel-pre R z z′ n (_ ∷ _ , refl) = Rel.flat R z z′

-- Two rows of a record, neither late, their images apart: ordered, timed
-- and apart as their images.
img-twin : ∀ {A} {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set} {p p*} (R : Rel P Q H H* p p*) {k k′ e e′}
         → TR P k e → TR P k′ e′ → Unpinned e → Unpinned e′ → ¬ Rel.Late R k → ¬ Rel.Late R k′ → ¬ k ≡ k′
         → ¬ Rel.φ R k ⊑ Rel.φ R k′ → ¬ Rel.φ R k′ ⊑ Rel.φ R k → Twin k (Rel.φ R k) k′ (Rel.φ R k′)
img-twin R {k} {k′} x x′ un un′ nl nl′ ne a a′ =
  mk⇔ (Corr.mono C x x′ un un′ nl nl′) back , mk⇔ (Equivalence.from i) (Equivalence.to i)
  , rel-pre R x x′ ne , rel-pre R x′ x (λ e → ne (sym e)) , a , a′
  where
    C = Rel.corr R
    i = Corr.inst C x x′ un un′ nl nl′
    back : Rel.φ R k ≺ Rel.φ R k′ → k ≺ k′
    back h with ≼-or-≻ k′ k
    ... | inj₂ lt = lt
    ... | inj₁ le with ≼-split {k′} {k} le
    ...   | inj₁ lt   = ⊥-elim (≺-absurd {Rel.φ R k} {Rel.φ R k′} h (Corr.mono C x′ x un′ un nl′ nl lt))
    ...   | inj₂ refl = ⊥-elim (ne refl)

-- And so any two of a record holding its order facts.
rel-twin : ∀ {Γ A} {Ψ : Maps Γ} {ρ : All Table Γ} {f f*} {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set} {p p*}
           {R : Rel P Q H H* p p*} → RestAt Ψ ρ f f* R → ∀ {k k′ e e′} → TR P k e → TR P k′ e′ → Unpinned e → Unpinned e′
         → ¬ Rel.Late R k → ¬ Rel.Late R k′ → ¬ k ≡ k′ → Twin k (Rel.φ R k) k′ (Rel.φ R k′)
rel-twin {R = R} Rs x x′ un un′ nl nl′ ne =
  img-twin R x x′ un un′ nl nl′ ne (RestAt.apart Rs x x′ un un′ nl nl′ ne) (RestAt.apart Rs x′ x un′ un nl′ nl (λ e → ne (sym e)))

-- HEARD FROM A HOT: a position in the instant of a row of an elaborated
-- hot in scope.  An elaborated flatMap watches every hot, so it shows a
-- row wherever one emits.
Heard : ∀ {Γ Δ} → Ren Γ Δ → All Table Δ → Pos → Set
Heard {Γ} ρι ρ* m = Σ (Fin (L.length Γ)) λ i → Σ Pos λ h → Σ _ λ e →
  TR (lookup ρ* (ρι (∈-map⁺ AIE (∈-lookup {xs = Γ} i)))) h e × instantOf h ≡ instantOf m

-- Heard by its instant alone.
heard-in : ∀ {Γ Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ) m m′ → instantOf m ≡ instantOf m′ → Heard ρι ρ* m → Heard ρι ρ* m′
heard-in _ _ _ _ eq (i , h , e , y , ih) = i , h , e , y , trans ih eq

-- A SUBTERM'S RECORD, each side overrunning its cuts where its tree does.
-- What it calls heard, a hot in scope emits in that instant (`hears`).
record Out {Γ Δ A} (n : Budget) (o : Obs Timeline Γ A) (ρ : All Table Γ) (ρι : Ren Γ Δ)
           (ρ* : All Table Δ) (Ψ : Maps Γ) (D : DenOf ρ) (D* : DenOf ρ*) (p p* : Pos) : Set₁ where
  constructor out
  field
    rel   : Rel (Tab n o ρ p) (Tab* n ρι o ρ* p*) (Run n o ρ p) (Run* n ρι o ρ* p*) p p*
    rest  : Rest Ψ ρ rel
    hears : ∀ {m} → Rel.Hd rel m → Heard ρι ρ* m

-- A hot in scope: its two readers' record wherever they are subscribed
-- alike.
HotR : ∀ {Γ Δ X} → X ∈ Γ → (ρ : All Table Γ) → Ren Γ Δ → (ρ* : All Table Δ) → Maps Γ → DenOf ρ → DenOf ρ* → Set₁
HotR i ρ ρι ρ* Ψ D D* = ∀ n p p* → Admits D p → Admits D* p* → Aligned Ψ ρ p p* → LinkedOn Ψ ρ p p* → Out n (connected i) ρ ρι ρ* Ψ D D* p p*

-- A record's rows read off a hot's.
OffRel : ∀ {Γ X} (Ψ : Maps Γ) (ρ : All Table Γ) (i : X ∈ Γ) {A} {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set} {q q*}
       → Rel P Q H H* q q* → Set₁
OffRel Ψ ρ i {P = P} {q = q} {q*} R = OffHot Ψ ρ i q q* (TR P) (Rel.φ R) (Rel.Put R) (Rel.Late R)

-- Each of its readers reads its rows.
HotOffR : ∀ {Γ Δ X} (i : X ∈ Γ) {ρ : All Table Γ} {ρι : Ren Γ Δ} {ρ* : All Table Δ} (Ψ : Maps Γ) (D : DenOf ρ) (D* : DenOf ρ*) → HotR i ρ ρι ρ* Ψ D D* → Set₁
HotOffR i {ρ} Ψ D D* h = ∀ n p p* (a : Admits D p) (a* : Admits D* p*) (al : Aligned Ψ ρ p p*) (lk : LinkedOn Ψ ρ p p*)
                       → OffRel Ψ ρ i (Out.rel (h n p p* a a* al lk))

record EnvR {Γ Δ} (ρ : All Table Γ) (ρι : Ren Γ Δ) (ρ* : All Table Δ) : Set₁ where
  constructor envR
  field
    maps : Maps Γ
    lw   : DenOf ρ
    lw*  : DenOf ρ*
    hot  : ∀ {X} (i : X ∈ Γ) → HotR i ρ ρι ρ* maps lw lw*
    hot-off : ∀ {X} (i : X ∈ Γ) → HotOffR i maps lw lw* (hot i)
    -- No elaborated hot a program reads ends a lane.
    unended : EnvU ρι (den lw*)
open EnvR public

-- Wherever the two are subscribed alike, each admissibly.
Holds : ∀ {Γ Δ A} → Budget → Obs Timeline Γ A → (ρ : All Table Γ) → (ρι : Ren Γ Δ) (ρ* : All Table Δ)
      → EnvR ρ ρι ρ* → Set₁
Holds n o ρ ρι ρ* env = ∀ p p* → Admits (lw env) p → Admits (lw* env) p* → Aligned (maps env) ρ p p* → LinkedOn (maps env) ρ p p*
                             → Out n o ρ ρι ρ* (maps env) (lw env) (lw* env) p p*

-- In every environment whose hots are related.
Full : ∀ {Γ A} → Budget → Obs Timeline Γ A → Set₁
Full {Γ} n o = ∀ (ρ : All Table Γ)
             → ∀ {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ) → (env : EnvR ρ ρι ρ*) → Holds n o ρ ρι ρ* env

-- A SUBTERM'S RECORD, FROM ITS LISTINGS' EQUATIONS: a relation of what
-- the subterm and its elaboration list, each opened one former deep, that
-- overruns wherever the plain tree does and nowhere the elaborated does
-- not.
out-at : ∀ {Γ Δ A n} {o : Obs Timeline Γ A} {ρ : All Table Γ} {ρι : Ren Γ Δ} {ρ* : All Table Δ}
           {Ψ : Maps Γ} {D : DenOf ρ} {D* : DenOf ρ*} {p p* P Q V V*}
       → Tab n o ρ p ≡ P → Tab* n ρι o ρ* p* ≡ Q
       → (R : Rel P Q V V* p p*) → (∀ {b} → V b → Run n o ρ p b) → (∀ {b} → Run* n ρι o ρ* p* b → V* b)
       → Rest Ψ ρ R → (∀ {m} → Rel.Hd R m → Heard ρι ρ* m)
       → Out n o ρ ρι ρ* Ψ D D* p p*
out-at refl refl R v v* r h = out (over-in R v v*) (rest-in R v v* r) h

-- And reads a hot as its relation does.
off-at : ∀ {Γ Δ A X n} {o : Obs Timeline Γ A} {ρ : All Table Γ} {ρι : Ren Γ Δ} {ρ* : All Table Δ}
           {Ψ : Maps Γ} {D : DenOf ρ} {D* : DenOf ρ*} {p p* P Q V V*} {i : X ∈ Γ}
           (e : Tab n o ρ p ≡ P) (e* : Tab* n ρι o ρ* p* ≡ Q)
           {R : Rel P Q V V* p p*} {v : ∀ {b} → V b → Run n o ρ p b} {v* : ∀ {b} → Run* n ρι o ρ* p* b → V* b}
           {r : Rest Ψ ρ R} {h : ∀ {m} → Rel.Hd R m → Heard ρι ρ* m}
       → OffRel Ψ ρ i R → OffRel Ψ ρ i (Out.rel (out-at {D = D} {D*} e e* R v v* r h))
off-at refl refl o = o

-- A HOT'S READER LISTS ITS HOT WHATEVER ELSE IS IN SCOPE: its record
-- under one more elaborated binder, and that record's map its own.
opaque
  rd-wk : ∀ {Γ Δ X Y n} {i : X ∈ Γ} {ρ : All Table Γ} {ρι : Ren Γ Δ} {ρ* : All Table Δ} {t : Table Y}
            {Ψ : Maps Γ} {D : DenOf ρ} {D* : DenOf ρ*} (h : HotD D* t) {p p*}
        → Out n (connected i) ρ ρι ρ* Ψ D D* p p*
        → Out n (connected i) ρ (wk ρι) (t ∷ ρ*) Ψ D (den-cons h) p p*
  rd-wk {X = X} {n = n} {i = i} {ρι = ρι} {ρ*} {t} {D* = D*} h {p* = p*} O =
    out-at refl (read-wk (3 + leaves n) (defers n) (ρι (∈-map⁺ AIE i)) t ρ* (λ x → proj₁ (proj₂ x)) (λ x → proj₂ (proj₂ x)) (joinStep {X}) (true , ([] , [])) p*)
      (Out.rel O) (λ x → x) (λ x → ⊥-elim (read-still (3 + leaves n) (defers n) (connected (there (ρι (∈-map⁺ AIE i)))) (t ∷ ρ*) p* tt x)) (Out.rest O) (Out.hears O)

  rd-wk-off : ∀ {Γ Δ X Y n} {i : X ∈ Γ} {ρ : All Table Γ} {ρι : Ren Γ Δ} {ρ* : All Table Δ} {t : Table Y}
                {Ψ : Maps Γ} {D : DenOf ρ} {D* : DenOf ρ*} (h : HotD D* t) {p p*}
                (O : Out n (connected i) ρ ρι ρ* Ψ D D* p p*)
            → OffRel Ψ ρ i (Out.rel O) → OffRel Ψ ρ i (Out.rel (rd-wk h O))
  rd-wk-off {X = X} {n = n} {i = i} {ρι = ρι} {ρ*} {t} {D* = D*} h {p* = p*} O o =
    off-at {o = connected i} {ρι = wk ρι} {ρ* = t ∷ ρ*} refl (read-wk (3 + leaves n) (defers n) (ρι (∈-map⁺ AIE i)) t ρ* (λ x → proj₁ (proj₂ x)) (λ x → proj₂ (proj₂ x)) (joinStep {X}) (true , ([] , [])) p*) o

-- An elaborated binder no plain subterm reads changes no reader.
env-wk : ∀ {Γ Δ X} {ρ : All Table Γ} {ρι : Ren Γ Δ} {ρ* : All Table Δ} {t : Table X}
       → (env : EnvR ρ ρι ρ*) → HotD (lw* env) t → EnvR ρ (wk ρι) (t ∷ ρ*)
env-wk env h = envR (maps env) (lw env) (den-cons h) (λ i n p p* a a* al lk →
  rd-wk h (hot env i n p p* a (admits-wk h a*) al lk))
  (λ i n p p* a a* al lk → rd-wk-off h _ (hot-off env i n p p* a (admits-wk h a*) al lk))
  (λ i → unended env i)

