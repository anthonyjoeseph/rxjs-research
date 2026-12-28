{-# OPTIONS --safe --guardedness #-}

-- GOING DOWN A WALK: a cut alike, a placement and an order kept down
-- any labels; and a descendant's lane found in its ancestor.
module simultaneous.PosDown where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Properties using (∷-injective)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (Equivalence; _⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_)

open import Data.Bool.Properties using (T-≡)
open import denotation.EmissionSet using (_≺_; _≼_)
open import denotation.Events using (<ᵖ-part)
open import denotation.Laws.Modulus using (≺-absurd; ≺-ext; ≺-≼-≺; ≺-trans; ≺-irrefl; ≼-or-≻; ≼-split)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-snoc; ⊑-snoc⁺; ⊑-≼; ⊕-injʳ)
open import denotation.Position using (Pos; Label; ix; sub; _⊕_; _∙_; instant; path)
open import simultaneous.PosUnder using (past-child)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TablePos using (Lvl; Placed; Twin; Ahead; Behind; _⊕ˡ_; ⊑-⊕ˡ; ⊕ˡ-⊕; ⊕ˡ-++; ⊑ˡ-up; twin-ext; lvl-sub; pl-sub; apart-ext; lt-up; ord-ext; ord-back; other)
open import simultaneous.TakeCut using (inst-⊕)

-- Apart from a position, a row and its descendants order alike against
-- it.
past-ext : ∀ {o b} l ls → ¬ o ⊑ b → (o ≺ b → (o ⊕ˡ (l ∷ ls)) ≺ b) × ((o ⊕ˡ (l ∷ ls)) ≺ b → o ≺ b)
past-ext {o} {b} l []         nb = (λ lt → past-child l lt nb) , λ lt → ≺-trans {o} {o ⊕ [ l ]} {b} (≺-ext o []) lt
past-ext {o} {b} l (l′ ∷ ls) nb =
  let (fw , bw) = past-ext {o ⊕ [ l ]} {b} l′ ls (λ h → nb (⊑-trans (⊑-snoc⁺ o) h))
  in (λ lt → fw (past-child l lt nb)) , (λ lt → ≺-trans {o} {o ⊕ [ l ]} {b} (≺-ext o []) (bw lt))

-- Apart from a position, a row and any descendant order alike against
-- it.
ext⇔ : ∀ {o b} ls → ¬ o ⊑ b → (o ≺ b → (o ⊕ˡ ls) ≺ b) × ((o ⊕ˡ ls) ≺ b → o ≺ b)
ext⇔ []       _  = (λ lt → lt) , (λ lt → lt)
ext⇔ {o} {b} (l ∷ ls) nb = past-ext {o} {b} l ls nb

-- Down a walk, before a pair and not over it.
past-dn : ∀ {l z*} ws → l ≺ z* × ¬ l ⊑ z* → (l ⊕ˡ ws) ≺ z* × ¬ (l ⊕ˡ ws) ⊑ z*
past-dn {l} {z*} ws (lt , off) = proj₁ (ext⇔ ws off) lt , λ u → off (⊑ˡ-up {l} {z*} ws u)

-- A walk ended by a label starts with one.
cons-of : ∀ (as : List Label) b bs → Σ Label λ h → Σ (List Label) λ t → as L.++ (b ∷ bs) ≡ h ∷ t
cons-of []       b bs = b , bs , refl
cons-of (a ∷ as) b bs = a , as L.++ (b ∷ bs) , refl

-- What holds of all under a pair holds of all under a pair down a walk
-- of it.
walk-r : ∀ {ℓ} (P : Pos → Set ℓ) {b* k*} zs* → k* ≡ b* ⊕ˡ zs* → (∀ h t → P (b* ⊕ˡ (h ∷ t))) → ∀ l* ls* → P (k* ⊕ˡ (l* ∷ ls*))
walk-r P {b*} zs* refl F l* ls* with cons-of zs* l* ls*
... | h , t , eq = subst P (trans (cong (b* ⊕ˡ_) (sym eq)) (⊕ˡ-++ b* zs* (l* ∷ ls*))) (F h t)

walk₂ : ∀ {ℓ} (P : Pos → Pos → Set ℓ) {b b* k k*} zs zs* → k ≡ b ⊕ˡ zs → k* ≡ b* ⊕ˡ zs* → (∀ l ls l* ls* → P (b ⊕ˡ (l ∷ ls)) (b* ⊕ˡ (l* ∷ ls*)))
      → ∀ l ls l* ls* → P (k ⊕ˡ (l ∷ ls)) (k* ⊕ˡ (l* ∷ ls*))
walk₂ P {k* = k*} zs zs* e e* F l ls l* ls* =
  walk-r (λ z → P z (k* ⊕ˡ (l* ∷ ls*))) zs e (λ h t → walk-r (P _) zs* e* (F h t) l* ls*) l ls

-- A ROW PAST THE CUT STAYS CUT ALIKE ONE LABEL DOWN, its instant
-- unchanged.
lvl-dn : ∀ {q q* y y*} → Lvl q q* y y* → q ≺ y → ∀ l → Lvl q q* (y ⊕ [ l ]) y*
lvl-dn {q} {q*} {y} {y*} (to , fr , ie , nq , nq* , ov) qy l =
  (λ _ → to qy)
  , (λ h → ≺-trans {q} {y} {y ⊕ [ l ]} (fr h) (≺-ext y []))
  , subst (λ z → (z ≡ instantOf q) ⇔ (instantOf y* ≡ instantOf q*)) (sym (inst-⊕ y [ l ])) ie
  , nsub , nq* , (λ u → ⊥-elim (≺-irrefl {q} (≺-≼-≺ {q} {y} {q} qy (⊑-≼ (ov u)))))
  where
    nsub : ¬ (q ⊑ (y ⊕ [ l ]))
    nsub u with ⊑-snoc y u
    ... | inj₁ v  = nq v
    ... | inj₂ eq = ≺-irrefl {q} (≺-≼-≺ {q} {y} {q} qy (⊑-≼ (subst (y ⊑_) (sym eq) (⊑-snoc⁺ y))))

lvl-dn* : ∀ {q q* y y*} → Lvl q q* y y* → q ≺ y → ∀ ys → Lvl q q* (y ⊕ˡ ys) y*
lvl-dn* c qy []                   = c
lvl-dn* {q = q} {y = y} c qy (l ∷ ls) = lvl-dn* (lvl-dn c qy l) (≺-trans {q} {y} {y ⊕ [ l ]} qy (≺-ext y [])) ls

lvl-sub* : ∀ {q q* y y*} → Lvl q q* y y* → q* ≺ y* → ∀ ys* → Lvl q q* y (y* ⊕ˡ ys*)
lvl-sub* c h []                         = c
lvl-sub* {q* = q*} {y* = y*} c h (l ∷ ls) =
  lvl-sub* (lvl-sub c (λ u → ≺-irrefl {q*} (≺-≼-≺ {q*} {y*} {q*} h (⊑-≼ u))) l) (≺-trans {q*} {y*} {y* ⊕ [ l ]} h (≺-ext y* [])) ls

-- A placement past the cut stays placed alike down its own path.
pl-sub* : ∀ {q q* y l} → Placed q q* y l → q* ≺ l → ∀ ys → Placed q q* y (l ⊕ˡ ys)
pl-sub* c h []                       = c
pl-sub* {q* = q*} {l = l} c h (x ∷ xs) =
  pl-sub* (pl-sub c (λ u → ≺-irrefl {q*} (≺-≼-≺ {q*} {l} {q*} h (⊑-≼ u))) x) (≺-trans {q*} {l} {l ⊕ [ x ]} h (≺-ext l [])) xs

-- At or before a position and not over it: apart from it, below both.
pa-ext : ∀ {x y} xs ys → x ≼ y → ¬ x ⊑ y → ¬ (x ⊕ˡ xs) ⊑ (y ⊕ˡ ys)
pa-ext {x} {y} xs ys h na with ≼-split {x} {y} h
... | inj₁ lt   = apart-ext xs ys na (lt-up lt)
... | inj₂ refl = ⊥-elim (na (⊑-refl x))

-- Both sides down.
down : ∀ {q q* y y*} → Lvl q q* y y* → q ≺ y → q* ≺ y* → ∀ ys ys* → Lvl q q* (y ⊕ˡ ys) (y* ⊕ˡ ys*)
down c h h* ys ys* = lvl-sub* (lvl-dn* c h ys) h* ys*

-- A LIST PAST A LABEL: the label in its head, or its head a prefix of
-- what precedes the label.
app-split : ∀ {A : Set} (as zs bs : List A) {x ys} → as L.++ zs ≡ bs L.++ (x ∷ ys)
          → (Σ (List A) λ ys′ → as ≡ bs L.++ (x ∷ ys′)) ⊎ Σ (List A) λ ws → bs ≡ as L.++ ws
app-split []       zs bs       eq = inj₂ (bs , refl)
app-split (a ∷ as) zs []       eq = inj₁ (as , cong (_∷ as) (proj₁ (∷-injective eq)))
app-split (a ∷ as) zs (b ∷ bs) eq with ∷-injective eq
... | refl , eq′ with app-split as zs bs eq′
...   | inj₁ (ys′ , e) = inj₁ (ys′ , cong (b ∷_) e)
...   | inj₂ (ws , e)  = inj₂ (ws , cong (b ∷_) e)

-- A DESCENDANT IN A LANE: the position in the lane, or over its row.
lane-or-over : ∀ y zs {h v ys} → y ⊕ˡ zs ≡ h ⊕ˡ (sub v ∷ ys) → (Σ (List Label) λ ys′ → y ≡ h ⊕ˡ (sub v ∷ ys′)) ⊎ y ⊑ h
lane-or-over (i ∙ yp) zs {j ∙ hp} {v} {ys} eq = go (trans (sym (⊕ˡ-⊕ (i ∙ yp) zs)) (trans eq (⊕ˡ-⊕ (j ∙ hp) (sub v ∷ ys))))
  where
    go : (i ∙ (yp L.++ zs)) ≡ (j ∙ (hp L.++ (sub v ∷ ys)))
       → (Σ (List Label) λ ys′ → (i ∙ yp) ≡ (j ∙ hp) ⊕ˡ (sub v ∷ ys′)) ⊎ (i ∙ yp) ⊑ (j ∙ hp)
    go q with cong instant q | app-split yp zs hp (cong path q)
    ... | refl | inj₁ (ys′ , e) = inj₁ (ys′ , trans (cong (i ∙_) e) (sym (⊕ˡ-⊕ (i ∙ hp) (sub v ∷ ys′))))
    ... | refl | inj₂ (ws , e)  = inj₂ (ws , cong (i ∙_) e)


-- A lane, down any labels.
lane-dn : ∀ {y h v ys} zs → y ≡ h ⊕ˡ (sub v ∷ ys) → y ⊕ˡ zs ≡ h ⊕ˡ (sub v ∷ ys L.++ zs)
lane-dn {h = h} {v} {ys} zs e = trans (cong (_⊕ˡ zs) e) (sym (⊕ˡ-++ h (sub v ∷ ys) zs))

-- A cut before a row is in none of its lanes.
before-lane : ∀ {q p k v ys} → q ≺ p → p ≼ k → ¬ q ≡ k ⊕ˡ (sub v ∷ ys)
before-lane {q} {p} {k} {v} {ys} qp pk refl = lt-up {q} {k} (≺-≼-≺ {q} {p} {k} qp pk) (⊑-⊕ˡ k (sub v ∷ ys))

-- Two labels under one position, neither over the other.
two-off : ∀ p {l l′} → ¬ l ≡ l′ → ¬ (p ⊕ [ l ]) ⊑ (p ⊕ [ l′ ])
two-off p ne le with ⊑-snoc p le
... | inj₁ u = ≺-irrefl {p} (≺-≼-≺ {p} {p ⊕ [ _ ]} {p} (≺-ext p []) (⊑-≼ u))
... | inj₂ e with ⊕-injʳ p p e
...   | refl = ne refl

-- A PLAIN LABEL BEFORE A READER'S LANE, both under one position and
-- both under its image: twins, any labels down the plain one.
ix-lane : ∀ j j* {a x x*} zs zs* → Twin (j ⊕ˡ (ix a ∷ zs)) (j* ⊕ˡ (ix a ∷ zs*)) (j ⊕ [ sub x ]) (j* ⊕ [ sub x* ])
ix-lane j j* {a} {x} {x*} zs zs* = twin-ext zs zs* [] []
  ( mk⇔ (λ _ → lt j*) (λ _ → lt j)
  , mk⇔ (λ _ → trans (inst-⊕ j* _) (sym (inst-⊕ j* _))) (λ _ → trans (inst-⊕ j _) (sym (inst-⊕ j _)))
  , two-off j (λ ()) , two-off j (λ ()) , two-off j* (λ ()) , two-off j* (λ ()) )
  where
    lt : ∀ q {b y} → (q ⊕ [ ix b ]) ≺ (q ⊕ [ sub y ])
    lt q = Equivalence.from T-≡ (<ᵖ-part q [] [] refl)

-- A twin pair is ahead of each other.
tw-ah : ∀ {u u* y y*} → Twin u u* y y* → Ahead u u* y y*
tw-ah (o , _ , _ , b , c , d) = o , c , d , b

-- And behind each other.
tw-bh : ∀ {u u* y y*} → Twin u u* y y* → Behind u u* y y*
tw-bh (o , i , _ , b , _ , d) = o , i , b , d

-- NEITHER OVER THE OTHER, ON EITHER SIDE, and ordered as their images: a
-- twin pair but for its instants, which a placement does not keep.
Aside : Pos → Pos → Pos → Pos → Set
Aside u u* y y* = (u ≺ y ⇔ u* ≺ y*) × ¬ u ⊑ y × ¬ y ⊑ u × ¬ u* ⊑ y* × ¬ y* ⊑ u*

tw-as : ∀ {u u* y y*} → Twin u u* y y* → Aside u u* y y*
tw-as (o , _ , r) = o , r

as-ah : ∀ {u u* y y*} → Aside u u* y y* → Ahead u u* y y*
as-ah (o , _ , b , c , d) = o , c , d , b

as-sym : ∀ {u u* y y*} → Aside u u* y y* → Aside y y* u u*
as-sym {u} {u*} {y} {y*} (o , a , b , c , d) =
  mk⇔ (λ h → other {u*} {y*} c (λ h* → ≺-absurd {y} {u} h (Equivalence.from o h*)))
      (λ h* → other {u} {y} a (λ h → ≺-absurd {y*} {u*} h* (Equivalence.to o h)))
  , b , a , d , c

as-ext : ∀ {u u* y y*} us us* ys ys* → Aside u u* y y* → Aside (u ⊕ˡ us) (u* ⊕ˡ us*) (y ⊕ˡ ys) (y* ⊕ˡ ys*)
as-ext {u} {u*} {y} {y*} us us* ys ys* (o , a , b , c , d) =
  mk⇔ (λ h → ord-ext us* ys* c (Equivalence.to o (ord-back us ys a b h)))
      (λ h → ord-ext us ys a (Equivalence.from o (ord-back us* ys* c d h)))
  , apart-ext us ys a b , apart-ext ys us b a , apart-ext us* ys* c d , apart-ext ys* us* d c

-- One side before the other, neither over the other, is cut alike.
as-to : ∀ {u u* y y*} → Aside u u* y y* → u ≺ y → u* ≺ y* × ¬ u* ⊑ y*
as-to (o , _ , _ , c , _) lt = Equivalence.to o lt , c

as-from : ∀ {u u* y y*} → Aside u u* y y* → u* ≺ y* → u ≺ y × ¬ u ⊑ y
as-from (o , a , _) lt = Equivalence.from o lt , a

-- What a creator's pair lies behind is ordered against it alike.
bh-btw : ∀ {u u* y y*} → Behind u u* y y* → (y ≺ u → y* ≺ u*) × (y* ≺ u* → y ≺ u)
bh-btw {u} {u*} {y} {y*} (o , _ , b , d) = side {u} {u*} {y} {y*} (Equivalence.from o) d , side {u*} {u} {y*} {y} (Equivalence.to o) b
  where
    side : ∀ {u u* y y*} → (u* ≺ y* → u ≺ y) → ¬ y* ⊑ u* → y ≺ u → y* ≺ u*
    side {u} {u*} {y} {y*} b d lt with ≼-or-≻ u* y*
    ... | inj₂ h = h
    ... | inj₁ le with ≼-split {u*} {y*} le
    ...   | inj₁ h    = ⊥-elim (≺-absurd {y} {u} lt (b h))
    ...   | inj₂ refl = ⊥-elim (d (⊑-refl y*))

-- Two orderings chained.
chain : ∀ {k z w w′ z*} → (k ≺ z → w ≺ z*) × (w ≺ z* → k ≺ z) → (w ≺ z* → w′ ≺ z*) × (w′ ≺ z* → w ≺ z*)
      → (k ≺ z → w′ ≺ z*) × (w′ ≺ z* → k ≺ z)
chain (f , g) (f′ , g′) = (λ lt → f′ (f lt)) , (λ lt → g (g′ lt))
