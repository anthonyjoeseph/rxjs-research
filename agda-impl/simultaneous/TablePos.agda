{-# OPTIONS --safe --guardedness #-}

module simultaneous.TablePos where

open import Data.Bool using (Bool; true; false; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import Data.List.Relation.Unary.All using (All; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Bool.Properties using (T-≡)
open import Data.List.Properties using (∷-injective; ++-cancelˡ)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos; Label; Instant; _∙_; _⊕_; frame; cascade; inside; ix; sub; instant; path)
open import denotation.Events using (Timeline; ending; <ᵖ-split)
open import denotation.EmissionSet using (EmissionSet; Ev; Unpinned; _≺_; _≼_; pin; out)
import denotation.EmissionSet as ES
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≺-absurd; ≼-or-≻; ≼-false; ≼-split; ≺-irrefl; ≺-≼-≺)
open import denotation.Laws.Worlds using (_⊑_; ⊕-assoc; ⊕-identityʳ; ⊑-refl; ⊑-trans; ⊑-snoc⁺; ⊑-snoc; ⊑-≼; here)
open import denotation.Laws.Count using (child)
import denotation.Laws.Connect as Cn
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact using (_∷_)
import quickcheck.Tabled.Exact as Ex
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.Listing using (listC; listC-ok; UncutEnv)
open import simultaneous.PastRows using (Low; listed-placed; after; pins)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TableKit using (TR; Got)

open Elaborate {C = Timeline} ending using (IE; elab)

------------------------------------------------------------------------
-- The subterm's two families of tables

-- The elaboration's scope for a plain scope.
Ren : List Set → List Set → Set₁
Ren Γ Δ = ∀ {X} → X ∈ L.map IE Γ → X ∈ Δ

-- One more binder in the elaboration's scope.
wk : ∀ {Γ Δ X} → Ren Γ Δ → Ren Γ (X ∷ Δ)
wk ρι j = there (ρι j)

Tab : ∀ {Γ A} → ℕ → Obs Timeline Γ A → (ℕ → All Tb.Listed Γ) → Pos → ℕ → Maybe (Tb.Listed A)
Tab n o ρ p N = listC (3 + N) n o (ρ N) p

TabE : ∀ {Δ A} → ℕ → Obs Timeline Δ (IE A) → (ℕ → All Tb.Listed Δ) → Pos → ℕ → Maybe (Tb.Listed (IE A))
TabE n e ρ* p N = listC (3 + N) n e (ρ* N) p

-- A hot's reader's program.
hotᴱ : ∀ {Γ Δ X} → Ren Γ Δ → X ∈ Γ → Obs Timeline Δ (IE X)
hotᴱ ρι i = connected (ρι (∈-map⁺ IE i))

Tab* : ∀ {Γ Δ A} → ℕ → Ren Γ Δ → Obs Timeline Γ A → (ℕ → All Tb.Listed Δ) → Pos → ℕ → Maybe (Tb.Listed (IE A))
Tab* n ρι o = TabE n (elab ρι o)

-- A table listed under an uncut environment is there.
got-ok : ∀ {Γ X} N n (o : Obs Timeline Γ X) {ρL : All Tb.Listed Γ} → UncutEnv ρL → ∀ q → Got (listC N n o ρL q)
got-ok N n o u q with listC-ok N n o u q
... | L , eq , _ = L , eq

-- A listed pin lies inside its connect.
pin-ok : ∀ {Γ X} N n (o : Obs Timeline Γ X) {ρL : All Tb.Listed Γ} → UncutEnv ρL → ∀ q {l r} → TR (listC N n o ρL q) l (pin r) → T (inside r l)
pin-ok N n o u q x = proj₁ (proj₂ (pins (listed-placed N n o u q) x))

-- It is the subscription, or below its instant's root.
pin-low-ok : ∀ {Γ X} N n (o : Obs Timeline Γ X) {ρL : All Tb.Listed Γ} → UncutEnv ρL → ∀ q {l r} → TR (listC N n o ρL q) l (pin r) → r ≡ q ⊎ Low r
pin-low-ok N n o u q x = proj₂ (proj₂ (pins (listed-placed N n o u q) x))

-- A listed row lies past its subscription.
after-ok : ∀ {Γ X} N n (o : Obs Timeline Γ X) {ρL : All Tb.Listed Γ} → UncutEnv ρL → ∀ q {k e} → TR (listC N n o ρL q) k e → q ≼ k
after-ok N n o u q = after (listed-placed N n o u q)

-- A listed pin names a connect past its subscription.
pin-after-ok : ∀ {Γ X} N n (o : Obs Timeline Γ X) {ρL : All Tb.Listed Γ} → UncutEnv ρL → ∀ q {l r} → TR (listC N n o ρL q) l (pin r) → q ≼ r
pin-after-ok N n o u q x = proj₁ (pins (listed-placed N n o u q) x)

-- A path walked one label at a time, as the listing walks it.
infixl 5 _⊕ˡ_
_⊕ˡ_ : Pos → List Label → Pos
q ⊕ˡ []       = q
q ⊕ˡ (l ∷ ls) = (q ⊕ [ l ]) ⊕ˡ ls

-- Walked or stepped, one path.
⊕ˡ-⊕ : ∀ q ls → q ⊕ˡ ls ≡ q ⊕ ls
⊕ˡ-⊕ q []       = sym (⊕-identityʳ q)
⊕ˡ-⊕ q (l ∷ ls) = trans (⊕ˡ-⊕ (q ⊕ [ l ]) ls) (⊕-assoc q [ l ] ls)

⊕ˡ-++ : ∀ q xs ys → q ⊕ˡ (xs L.++ ys) ≡ (q ⊕ˡ xs) ⊕ˡ ys
⊕ˡ-++ q []       ys = refl
⊕ˡ-++ q (x ∷ xs) ys = ⊕ˡ-++ (q ⊕ [ x ]) xs ys

-- A position precedes whatever lies strictly under it.
≺-ˡ : ∀ x l ls → x ≺ (x ⊕ˡ (l ∷ ls))
≺-ˡ x l ls = subst (x ≺_) (sym (⊕ˡ-⊕ x (l ∷ ls))) (≺-ext x ls)

-- A walk naming no reader's lane.
NoSub : List Label → Set
NoSub zs = ∀ {v} → ¬ sub v ∈ zs

ns-ix : ∀ {n} → NoSub (ix n ∷ [])
ns-ix (here ())
ns-ix (there ())

-- A list past a label its tail lacks: the label in its head.
split-off : ∀ {A : Set} (as zs bs : List A) {x ys} → ¬ x ∈ zs → as L.++ zs ≡ bs L.++ (x ∷ ys) → Σ (List A) λ ys′ → as ≡ bs L.++ (x ∷ ys′)
split-off []       zs []       nx eq = ⊥-elim (nx (subst (_ ∈_) (sym eq) (here refl)))
split-off (a ∷ as) zs []       nx eq = as , cong (_∷ as) (proj₁ (∷-injective eq))
split-off []       zs (b ∷ bs) nx eq = ⊥-elim (nx (subst (_ ∈_) (sym eq) (∈-++⁺ʳ (b ∷ bs) (here refl))))
split-off (a ∷ as) zs (b ∷ bs) nx eq with ∷-injective eq
... | refl , eq′ with split-off as zs bs nx eq′
...   | ys′ , e = ys′ , cong (b ∷_) e

-- A WALK NAMING NO LANE KEEPS THE LANES IT STARTS UNDER.
lane-up : ∀ p zs {h v ys} → NoSub zs → p ⊕ˡ zs ≡ h ⊕ˡ (sub v ∷ ys) → Σ (List Label) λ ys′ → p ≡ h ⊕ˡ (sub v ∷ ys′)
lane-up (i ∙ pp) zs {j ∙ hp} {v} {ys} ns eq = go (trans (sym (⊕ˡ-⊕ (i ∙ pp) zs)) (trans eq (⊕ˡ-⊕ (j ∙ hp) (sub v ∷ ys))))
  where
    go : (i ∙ (pp L.++ zs)) ≡ (j ∙ (hp L.++ (sub v ∷ ys))) → Σ (List Label) λ ys′ → (i ∙ pp) ≡ (j ∙ hp) ⊕ˡ (sub v ∷ ys′)
    go e with cong instant e | split-off pp zs hp ns (cong path e)
    ... | refl | ys′ , e′ = ys′ , trans (cong (i ∙_) e′) (sym (⊕ˡ-⊕ (i ∙ hp) (sub v ∷ ys′)))

-- ONE ROW'S LANE NAMES ONE READER.
lane-inj : ∀ h {a b as bs} → h ⊕ˡ (sub a ∷ as) ≡ h ⊕ˡ (sub b ∷ bs) → a ≡ b
lane-inj (i ∙ hp) {a} {b} {as} {bs} eq =
  sub-inj (proj₁ (∷-injective (++-cancelˡ hp (sub a ∷ as) (sub b ∷ bs) (cong path (trans (sym (⊕ˡ-⊕ (i ∙ hp) (sub a ∷ as))) (trans eq (⊕ˡ-⊕ (i ∙ hp) (sub b ∷ bs))))))))
  where
    sub-inj : ∀ {x y} → sub x ≡ sub y → x ≡ y
    sub-inj refl = refl

-- A list one longer than a prefix: the prefix itself, or past the label.
snoc-split : ∀ {A : Set} (as bs : List A) {l x ys} → as L.++ (l ∷ []) ≡ bs L.++ (x ∷ ys)
           → (as ≡ bs × l ≡ x) ⊎ Σ (List A) λ ys′ → as ≡ bs L.++ (x ∷ ys′)
snoc-split []       []       eq = inj₁ (refl , proj₁ (∷-injective eq))
snoc-split []       (b ∷ []) eq with () ← proj₂ (∷-injective eq)
snoc-split []       (b ∷ _ ∷ _) eq with () ← proj₂ (∷-injective eq)
snoc-split (a ∷ as) []       eq = inj₂ (as , cong (_∷ as) (proj₁ (∷-injective eq)))
snoc-split (a ∷ as) (b ∷ bs) eq with ∷-injective eq
... | refl , eq′ with snoc-split as bs eq′
...   | inj₁ (e , le)   = inj₁ (cong (b ∷_) e , le)
...   | inj₂ (ys′ , e)  = inj₂ (ys′ , cong (b ∷_) e)

-- ONE LABEL DOWN INTO A LANE: the row itself stepped into its lane, or
-- already in it.
lane-snoc : ∀ q l {k v ys} → q ⊕ [ l ] ≡ k ⊕ˡ (sub v ∷ ys) → (q ≡ k × l ≡ sub v) ⊎ Σ (List Label) λ ys′ → q ≡ k ⊕ˡ (sub v ∷ ys′)
lane-snoc (i ∙ qp) l {j ∙ kp} {v} {ys} eq = go (trans eq (⊕ˡ-⊕ (j ∙ kp) (sub v ∷ ys)))
  where
    go : (i ∙ (qp L.++ (l ∷ []))) ≡ (j ∙ (kp L.++ (sub v ∷ ys))) → ((i ∙ qp) ≡ (j ∙ kp) × l ≡ sub v) ⊎ Σ (List Label) λ ys′ → (i ∙ qp) ≡ (j ∙ kp) ⊕ˡ (sub v ∷ ys′)
    go e with cong instant e | snoc-split qp kp (cong path e)
    ... | refl | inj₁ (e′ , le) = inj₁ (cong (i ∙_) e′ , le)
    ... | refl | inj₂ (ys′ , e′) = inj₂ (ys′ , trans (cong (i ∙_) e′) (sym (⊕ˡ-⊕ (i ∙ kp) (sub v ∷ ys′))))

------------------------------------------------------------------------
-- Alike instants, alike cuts

-- Two positions in alike instants: both the frame, or steps of one tick
-- and label whose creators, each before its step and in another instant,
-- are alike.
data Linked : Pos → Pos → Set where
  framed   : ∀ {y y*} → instantOf y ≡ frame → instantOf y* ≡ frame → Linked y y*
  cascaded : ∀ {y y* t c c* l} → instantOf y ≡ cascade t c l → instantOf y* ≡ cascade t c* l
           → c ≺ y → c* ≺ y* → ¬ (instantOf c ≡ instantOf y) → ¬ (instantOf c* ≡ instantOf y*)
           → Linked c c* → Linked y y*

-- An event a reader shows: a value or an end.
shownᵇ : ∀ {X : Set} → ES.Ev X → Bool
shownᵇ (out _) = true
shownᵇ ES.end  = true
shownᵇ _       = false

-- A position seen from one subscription as its image is from the other:
-- past the one exactly when the image is past the other; in its instant
-- exactly when the image is in the other's; under neither; and over the
-- one where the image is over the other.
Lvl : Pos → Pos → Pos → Pos → Set
Lvl q q* y y* = (q ≺ y → q* ≺ y*) × (q* ≺ y* → q ≺ y) × (instantOf y ≡ instantOf q ⇔ instantOf y* ≡ instantOf q*)
              × ¬ (q ⊑ y) × ¬ (q* ⊑ y*) × (y* ⊑ q* → y ⊑ q)

-- A placement seen from one subscription as its row from the other: past
-- the other exactly where the row is past the one, and under neither.  No
-- instant is kept: a placement lies where the row's skip is read.
Placed : Pos → Pos → Pos → Pos → Set
Placed q q* y l = (q ≺ y → q* ≺ l) × ¬ (q ⊑ y) × ¬ (q* ⊑ l) × (q* ≺ l → q ≺ y)

-- A run's map onto its elaborated run: each row's image, each row's late
-- placements, and its late rows.
record HotMap : Set₂ where
  constructor hotMap
  field
    ψ    : Pos → Pos
    π    : Pos → Pos → Set
    late : Pos → Set
    -- The cut is one the hot's source is related at.
    live : Set
    -- A hang of the hot's source, and its image's.
    hang : Pos → Pos → Set₁
open HotMap public

-- A table's rows cut alike, along a map: each row not late with its
-- image, each row with its late placements, and, the cut in a row's
-- lane, its image in the image's.
record Alike {X : Set} (h : HotMap) (t : EmissionSet X) (q q* : Pos) : Set where
  constructor alike
  field
    cut     : ∀ {k e} → t k e → Unpinned e → ¬ late h k → Lvl q q* k (ψ h k)
    cut-put : ∀ {k e l} → t k e → π h k l → Placed q q* k l
    lane    : ∀ {k e v ys} → t k e → q ≡ k ⊕ˡ (sub v ∷ ys) → Σ Pos λ v* → Σ (List Label) λ ys* → q* ≡ ψ h k ⊕ˡ (sub v* ∷ ys*)
open Alike public

------------------------------------------------------------------------
-- Going down a label

private
  -- Past `v` and not under it: past what lies under it.
  down : ∀ v l {y} → v ≺ y → ¬ (v ⊑ y) → (v ⊕ [ l ]) ≺ y
  down v l lt nv with child l lt
  ... | inj₁ u   = ⊥-elim (nv u)
  ... | inj₂ lt′ = lt′

  up⊑ : ∀ v l {y} → (v ⊕ [ l ]) ⊑ y → v ⊑ y
  up⊑ v l (zs , refl) = l ∷ zs , ⊕-assoc v [ l ] zs

  -- Apart from a position both ways: not over its child.
  sub-apart : ∀ {q* y*} → ¬ (q* ⊑ y*) → ¬ (y* ⊑ q*) → ∀ l → ¬ (q* ⊑ (y* ⊕ [ l ]))
  sub-apart {q*} {y*} nq ny l u with ⊑-snoc y* u
  ... | inj₁ v  = nq v
  ... | inj₂ eq = ny (subst (y* ⊑_) (sym eq) (⊑-snoc⁺ y*))

lvl-l : ∀ {q q* y y*} → Lvl q q* y y* → ∀ l → Lvl (q ⊕ [ l ]) q* y y*
lvl-l {q} {q*} {y} {y*} (to , fr , ie , nq , nq* , ov) l =
  (λ h → to (≺-trans {q} {q ⊕ [ l ]} {y} (≺-ext q []) h))
  , (λ h → down q l (fr h) nq)
  , subst₂ (λ a b → instantOf y ≡ a ⇔ instantOf y* ≡ b) (sym (inst-⊕ q [ l ])) refl ie
  , (λ u → nq (up⊑ q l u)) , nq* , (λ u → ⊑-trans (ov u) (⊑-snoc⁺ q))

lvl-r : ∀ {q q* y y*} → Lvl q q* y y* → ∀ l* → Lvl q (q* ⊕ [ l* ]) y y*
lvl-r {q} {q*} {y} {y*} (to , fr , ie , nq , nq* , ov) l* =
  (λ h → down q* l* (to h) nq*)
  , (λ h → fr (≺-trans {q*} {q* ⊕ [ l* ]} {y*} (≺-ext q* []) h))
  , subst₂ (λ a b → instantOf y ≡ a ⇔ instantOf y* ≡ b) refl (sym (inst-⊕ q* [ l* ])) ie
  , nq , (λ u → nq* (up⊑ q* l* u)) , over
  where
    over : y* ⊑ (q* ⊕ [ l* ]) → y ⊑ q
    over u with ⊑-snoc q* u
    ... | inj₁ v    = ov v
    ... | inj₂ refl = ⊥-elim (nq* (⊑-snoc⁺ q*))

pl-l : ∀ {q q* y l} → Placed q q* y l → ∀ x → Placed (q ⊕ [ x ]) q* y l
pl-l {q} {q*} {y} (to , nq , nq* , fr) x =
  (λ h → to (≺-trans {q} {q ⊕ [ x ]} {y} (≺-ext q []) h)) , (λ u → nq (up⊑ q x u)) , nq* , (λ h → down q x (fr h) nq)

pl-r : ∀ {q q* y l} → Placed q q* y l → ∀ x* → Placed q (q* ⊕ [ x* ]) y l
pl-r {q} {q*} {l = l} (to , nq , nq* , fr) x* =
  (λ h → down q* x* (to h) nq*) , nq , (λ u → nq* (up⊑ q* x* u)) , (λ h → fr (≺-trans {q*} {q* ⊕ [ x* ]} {l} (≺-ext q* []) h))

-- Nothing strictly between a position and its child lies outside the
-- position.
sub-back : ∀ q* y* l → ¬ (q* ⊑ y*) → ¬ (y* ⊑ q*) → q* ≺ (y* ⊕ [ l ]) → q* ≺ y*
sub-back q* y* l nq* ny h with ≼-or-≻ q* y*
... | inj₂ yq with child l yq
...   | inj₁ u  = ⊥-elim (ny u)
...   | inj₂ lt = ⊥-elim (≺-absurd {q*} {y* ⊕ [ l ]} h lt)
sub-back q* y* l nq* ny h | inj₁ qy with <ᵖ-split q* y* (≼-false {q*} {y*} qy)
... | inj₁ lt   = Equivalence.from T-≡ lt
... | inj₂ refl = ⊥-elim (nq* (⊑-refl q*))

-- A ROW NOT OVER THE CUT STAYS CUT ALIKE ONE LABEL DOWN.
lvl-sub : ∀ {q q* y y*} → Lvl q q* y y* → ¬ (y* ⊑ q*) → ∀ l → Lvl q q* y (y* ⊕ [ l ])
lvl-sub {q} {q*} {y} {y*} (to , fr , ie , nq , nq* , ov) ny l =
  (λ h → ≺-trans {q*} {y*} {y* ⊕ [ l ]} (to h) (≺-ext y* []))
  , (λ h → fr (sub-back q* y* l nq* ny h))
  , subst (λ a → instantOf y ≡ instantOf q ⇔ a ≡ instantOf q*) (sym (inst-⊕ y* [ l ])) ie
  , nq , sub-apart nq* ny l , (λ u → ⊥-elim (ny (up⊑ y* l u)))

pl-sub : ∀ {q q* y l} → Placed q q* y l → ¬ (l ⊑ q*) → ∀ x → Placed q q* y (l ⊕ [ x ])
pl-sub {q} {q*} {y} {l} (to , nq , nq* , fr) nl x =
  (λ h → ≺-trans {q*} {l} {l ⊕ [ x ]} (to h) (≺-ext l [])) , nq , sub-apart nq* nl x , (λ h → fr (sub-back q* l x nq* nl h))

-- Down a label into no row's lane.
alike-l : ∀ {X : Set} {h : HotMap} {t : EmissionSet X} {q q*} → Alike h t q q* → ∀ l
        → (∀ {k e v} → t k e → q ≡ k → l ≡ sub v → ⊥) → Alike h t (q ⊕ [ l ]) q*
alike-l {h = h} {t} {q} {q*} a l g = alike (λ x un nl → lvl-l (cut a x un nl) l) (λ x pl → pl-l (cut-put a x pl) l) (λ {k} {e} {v} {ys} → ln {k} {e} {v} {ys})
  where
    ln : ∀ {k e v ys} → t k e → q ⊕ [ l ] ≡ k ⊕ˡ (sub v ∷ ys) → Σ Pos λ v* → Σ (List Label) λ ys* → q* ≡ ψ h k ⊕ˡ (sub v* ∷ ys*)
    ln {k} {e} {v} {ys} x eq with lane-snoc q l {k} {v} {ys} eq
    ... | inj₁ (qk , lv) = ⊥-elim (g x qk lv)
    ... | inj₂ (ys′ , e′) = lane a {k} {e} {v} {ys′} x e′

alike-r : ∀ {X : Set} {h : HotMap} {t : EmissionSet X} {q q*} → Alike h t q q* → ∀ l* → Alike h t q (q* ⊕ [ l* ])
alike-r {h = h} {t} {q} {q*} a l* = alike (λ x un nl → lvl-r (cut a x un nl) l*) (λ x pl → pl-r (cut-put a x pl) l*) (λ {k} {e} {v} {ys} → ln {k} {e} {v} {ys})
  where
    ln : ∀ {k e v ys} → t k e → q ≡ k ⊕ˡ (sub v ∷ ys) → Σ Pos λ v* → Σ (List Label) λ ys* → q* ⊕ [ l* ] ≡ ψ h k ⊕ˡ (sub v* ∷ ys*)
    ln {k} {e} {v} {ys} x eq with lane a {k} {e} {v} {ys} x eq
    ... | v* , ys* , e* = v* , ys* L.++ (l* ∷ []) , trans (cong (_⊕ [ l* ]) e*) (sym (⊕ˡ-++ (ψ h k) (sub v* ∷ ys*) (l* ∷ [])))

alike-r* : ∀ {X : Set} {h : HotMap} {t : EmissionSet X} {q q*} → Alike h t q q* → ∀ ys → Alike h t q (q* ⊕ˡ ys)
alike-r* a []       = a
alike-r* a (l ∷ ls) = alike-r* (alike-r a l) ls

------------------------------------------------------------------------
-- Going past, under a position no image is under

⊑-⊕ˡ : ∀ q ls → q ⊑ (q ⊕ˡ ls)
⊑-⊕ˡ q []       = ⊑-refl q
⊑-⊕ˡ q (l ∷ ls) = ⊑-trans (⊑-snoc⁺ q) (⊑-⊕ˡ (q ⊕ [ l ]) ls)

linked-l : ∀ {y y*} → Linked y y* → ∀ l → Linked (y ⊕ [ l ]) y*
linked-l {y} (framed a b)             l = framed (trans (inst-⊕ y [ l ]) a) b
linked-l {y} (cascaded {c = c} a b lt lt* d d* L)  l =
  cascaded (trans (inst-⊕ y [ l ]) a) b (≺-trans {c} {y} {y ⊕ [ l ]} lt (≺-ext y {l} [])) lt*
           (λ e → d (trans e (inst-⊕ y [ l ]))) d* L

linked-r : ∀ {y y*} → Linked y y* → ∀ l* → Linked y (y* ⊕ [ l* ])
linked-r {y* = y*} (framed a b)             l* = framed a (trans (inst-⊕ y* [ l* ]) b)
linked-r {y* = y*} (cascaded {c* = c*} a b lt lt* d d* L)  l* =
  cascaded a (trans (inst-⊕ y* [ l* ]) b) lt (≺-trans {c*} {y*} {y* ⊕ [ l* ]} lt* (≺-ext y* {l*} []))
           d (λ e → d* (trans e (inst-⊕ y* [ l* ]))) L

linked-r* : ∀ {y y*} → Linked y y* → ∀ ys → Linked y (y* ⊕ˡ ys)
linked-r* L []       = L
linked-r* L (l ∷ ls) = linked-r* (linked-r L l) ls

linked-l* : ∀ {y y*} → Linked y y* → ∀ ys → Linked (y ⊕ˡ ys) y*
linked-l* L []       = L
linked-l* L (l ∷ ls) = linked-l* (linked-l L l) ls

------------------------------------------------------------------------
-- Two parts of one run

-- A row's instant is its descendants'.
inst-ˡ : ∀ x (ls : List Label) → instantOf (x ⊕ˡ ls) ≡ instantOf x
inst-ˡ x []       = refl
inst-ˡ x (l ∷ ls) = trans (inst-ˡ (x ⊕ [ l ]) ls) (inst-⊕ x [ l ])

-- Two paths leading one are one under the other.
private
  pre-cmp : ∀ (a b zs ws : List Label) → a L.++ zs ≡ b L.++ ws → (Σ (List Label) λ ms → b ≡ a L.++ ms) ⊎ (Σ (List Label) λ ms → a ≡ b L.++ ms)
  pre-cmp []      b       zs ws eq = inj₁ (b , refl)
  pre-cmp (x ∷ a) []      zs ws eq = inj₂ (x ∷ a , refl)
  pre-cmp (x ∷ a) (y ∷ b) zs ws eq with ∷-injective eq
  ... | refl , eq′ with pre-cmp a b zs ws eq′
  ...   | inj₁ (ms , refl) = inj₁ (ms , refl)
  ...   | inj₂ (ms , refl) = inj₂ (ms , refl)

  ∙-inj : ∀ {i j : Instant} {a b : List Label} → _≡_ {A = Pos} (i ∙ a) (j ∙ b) → i ≡ j × a ≡ b
  ∙-inj refl = refl , refl

  cmp-at : ∀ (i j : Instant) (a b zs ws : List Label) → _≡_ {A = Pos} (i ∙ (a L.++ zs)) (j ∙ (b L.++ ws))
         → (i ∙ a) ⊑ (j ∙ b) ⊎ (j ∙ b) ⊑ (i ∙ a)
  cmp-at i j a b zs ws eq with ∙-inj eq
  ... | refl , e with pre-cmp a b zs ws e
  ...   | inj₁ (ms , refl) = inj₁ (ms , refl)
  ...   | inj₂ (ms , refl) = inj₂ (ms , refl)

⊑-cmp : ∀ {x y z} → x ⊑ z → y ⊑ z → x ⊑ y ⊎ y ⊑ x
⊑-cmp {i ∙ a} {j ∙ b} (zs , refl) (ws , eq) = cmp-at i j a b zs ws eq

-- A position before another is not under it.
lt-up : ∀ {x y} → x ≺ y → ¬ y ⊑ x
lt-up {x} {y} lt le = ≺-irrefl {x} (≺-≼-≺ {x} {y} {x} lt (⊑-≼ le))

-- Two positions neither under the other: one before the other, and so
-- every descendant of the one before every descendant of the other.
other : ∀ {x y} → ¬ x ⊑ y → ¬ (x ≺ y) → y ≺ x
other {x} {y} a n with ≼-or-≻ x y
... | inj₂ yx = yx
... | inj₁ xy with ≼-split {x} {y} xy
...   | inj₁ lt   = ⊥-elim (n lt)
...   | inj₂ refl = ⊥-elim (a (⊑-refl x))

private
  ext-past : ∀ {x y} ys → x ≺ y → x ≺ (y ⊕ˡ ys)
  ext-past []       h = h
  ext-past {x} {y} (l ∷ ls) h = ext-past {x} {y ⊕ [ l ]} ls (≺-trans {x} {y} {y ⊕ [ l ]} h (≺-ext y []))

  past-ext : ∀ {x y} xs → ¬ x ⊑ y → x ≺ y → (x ⊕ˡ xs) ≺ y
  past-ext []       _  h = h
  past-ext {x} {y} (l ∷ ls) nx h = past-ext {x ⊕ [ l ]} {y} ls (λ u → nx (up⊑ x l u)) (down x l h nx)

-- Under a position extended: under the position.
⊑ˡ-up : ∀ {x z} xs → (x ⊕ˡ xs) ⊑ z → x ⊑ z
⊑ˡ-up []       u = u
⊑ˡ-up {x} (l ∷ ls) u = up⊑ x l (⊑ˡ-up {x ⊕ [ l ]} ls u)

-- A position under the earlier of two apart is before the later.
⊕-ˡ : ∀ x zs → x ⊕ zs ≡ x ⊕ˡ zs
⊕-ˡ x []       = ⊕-identityʳ x
⊕-ˡ x (l ∷ ls) = trans (sym (⊕-assoc x [ l ] ls)) (⊕-ˡ (x ⊕ [ l ]) ls)

under-past : ∀ {x y z} → ¬ x ⊑ y → x ≺ y → x ⊑ z → z ≺ y
under-past {x} {y} nx h (zs , refl) = subst (_≺ y) (sym (⊕-ˡ x zs)) (past-ext zs nx h)

ord-ext : ∀ {x y} xs ys → ¬ x ⊑ y → x ≺ y → (x ⊕ˡ xs) ≺ (y ⊕ˡ ys)
ord-ext {x} {y} xs ys nx h = ext-past {x ⊕ˡ xs} {y} ys (past-ext xs nx h)

ord-back : ∀ {x y} xs ys → ¬ x ⊑ y → ¬ y ⊑ x → (x ⊕ˡ xs) ≺ (y ⊕ˡ ys) → x ≺ y
ord-back {x} {y} xs ys nx ny h with ≼-or-≻ y x
... | inj₂ xy = xy
... | inj₁ yx with ≼-split {y} {x} yx
...   | inj₁ lt   = ⊥-elim (≺-absurd {x ⊕ˡ xs} {y ⊕ˡ ys} h (ord-ext ys xs ny lt))
...   | inj₂ refl = ⊥-elim (nx (⊑-refl x))

apart-ext : ∀ {x y} xs ys → ¬ x ⊑ y → ¬ y ⊑ x → ¬ (x ⊕ˡ xs) ⊑ (y ⊕ˡ ys)
apart-ext {x} {y} xs ys nx ny u with ⊑-cmp {x} {y} {y ⊕ˡ ys} (⊑ˡ-up xs u) (⊑-⊕ˡ y ys)
... | inj₁ xy = nx xy
... | inj₂ yx = ny yx

-- Two positions ordered as their images, in alike instants, neither over
-- the other.
Twin : Pos → Pos → Pos → Pos → Set
Twin u u* y y* = (u ≺ y ⇔ u* ≺ y*) × (instantOf u ≡ instantOf y ⇔ instantOf u* ≡ instantOf y*)
               × ¬ u ⊑ y × ¬ y ⊑ u × ¬ u* ⊑ y* × ¬ y* ⊑ u*

-- A placement's image before another's exactly when it is, neither image
-- over the other, and the other's plain side over no placement: no
-- instant kept, nor the placement over the other.  Another part's
-- placement lies under none of a stream's rows, so a lane subscribed
-- under one is ordered against it as the row is (`ord-down`).
Ahead : Pos → Pos → Pos → Pos → Set
Ahead u u* y y* = (u ≺ y ⇔ u* ≺ y*) × ¬ u* ⊑ y* × ¬ y* ⊑ u* × ¬ y ⊑ u

-- A creator's image before another exactly when it is, in alike instants,
-- the other over neither.  A stream's burst may lie under what made
-- another part's row, so it may lie over the other.
Behind : Pos → Pos → Pos → Pos → Set
Behind u u* y y* = (u ≺ y ⇔ u* ≺ y*) × (instantOf u ≡ instantOf y ⇔ instantOf u* ≡ instantOf y*) × ¬ y ⊑ u × ¬ y* ⊑ u*

-- What a pair is to a stream: a row and its image, the reader of a lane
-- and its image's, a row and where it is put, or what made a row and what
-- made its image.
data Mode : Set where
  asRow asRead asPut asRoot : Mode

Order : Mode → Pos → Pos → Pos → Pos → Set
Order asRow  = Twin
Order asRead = Twin
Order asPut  = Ahead
Order asRoot = Behind

twin-sym : ∀ {u u* y y*} → Twin u u* y y* → Twin y y* u u*
twin-sym {u} {u*} {y} {y*} (o , i , a , b , c , d) =
  mk⇔ (λ h → other {u*} {y*} c (λ h* → ≺-absurd {y} {u} h (Equivalence.from o h*)))
      (λ h* → other {u} {y} a (λ h → ≺-absurd {y*} {u*} h* (Equivalence.to o h)))
  , mk⇔ (λ e → sym (Equivalence.to i (sym e))) (λ e → sym (Equivalence.from i (sym e)))
  , b , a , d , c

-- Descendants of a twin pair are twins.
twin-ext : ∀ {u u* y y*} us us* ys ys* → Twin u u* y y* → Twin (u ⊕ˡ us) (u* ⊕ˡ us*) (y ⊕ˡ ys) (y* ⊕ˡ ys*)
twin-ext {u} {u*} {y} {y*} us us* ys ys* (o , i , a , b , c , d) =
  mk⇔ (λ h → ord-ext us* ys* c (Equivalence.to o (ord-back us ys a b h)))
      (λ h → ord-ext us ys a (Equivalence.from o (ord-back us* ys* c d h)))
  , mk⇔ (λ e → trans (inst-ˡ u* us*) (trans (Equivalence.to i (trans (sym (inst-ˡ u us)) (trans e (inst-ˡ y ys)))) (sym (inst-ˡ y* ys*))))
        (λ e → trans (inst-ˡ u us) (trans (Equivalence.from i (trans (sym (inst-ˡ u* us*)) (trans e (inst-ˡ y* ys*)))) (sym (inst-ˡ y ys))))
  , apart-ext us ys a b , apart-ext ys us b a , apart-ext us* ys* c d , apart-ext ys* us* d c

-- Descendants of a pair ordered against another are ordered against it
-- alike.
private
  over-back : ∀ {u y} ys → ¬ y ⊑ u → u ≺ (y ⊕ˡ ys) → u ≺ y
  over-back {u} {y} ys d h with ≼-or-≻ y u
  ... | inj₂ lt = lt
  ... | inj₁ le with ≼-split {y} {u} le
  ...   | inj₁ lt   = ⊥-elim (≺-absurd {u} {y ⊕ˡ ys} h (past-ext ys d lt))
  ...   | inj₂ refl = ⊥-elim (d (⊑-refl y))

ord-down : ∀ {b u u* y y*} ys ys* → Order b u u* y y* → Order b u u* (y ⊕ˡ ys) (y* ⊕ˡ ys*)
ord-down {asRow}  ys ys* tw = twin-ext [] [] ys ys* tw
ord-down {asRead} ys ys* tw = twin-ext [] [] ys ys* tw
ord-down {asPut} {u} {u*} {y} {y*} ys ys* (o , a , c , d) =
  mk⇔ (λ h → ext-past {u*} {y*} ys* (Equivalence.to o (over-back ys d h)))
      (λ h → ext-past {u} {y} ys (Equivalence.from o (ord-back [] ys* a c h)))
  , apart-ext [] ys* a c , apart-ext ys* [] c a , (λ w → d (⊑ˡ-up ys w))
ord-down {asRoot} {u} {u*} {y} {y*} ys ys* (o , i , d , d*) =
  mk⇔ (λ h → ext-past {u*} {y*} ys* (Equivalence.to o (over-back ys d h)))
      (λ h → ext-past {u} {y} ys (Equivalence.from o (over-back ys* d* h)))
  , mk⇔ (λ e → trans (Equivalence.to i (trans e (inst-ˡ y ys))) (sym (inst-ˡ y* ys*)))
        (λ e → trans (Equivalence.from i (trans e (inst-ˡ y* ys*))) (sym (inst-ˡ y ys)))
  , (λ w → d (⊑ˡ-up ys w)) , (λ w → d* (⊑ˡ-up ys* w))

------------------------------------------------------------------------
-- The emission sets the tables list
