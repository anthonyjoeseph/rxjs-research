{-# OPTIONS --guardedness #-}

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

open import Data.Bool using (Bool; true; false; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.Bool.Properties using (T-≡)
open import Data.List.Properties using (∷-injective; ++-cancelˡ)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong; cong₂)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos; Label; Instant; _∙_; root; _≟ᵖ_; _⊕_; frame; cascade; inside; ix; sub; instant; path; fired; _▸_)
open import denotation.Events using (Timeline; fresh; <ᵖ-split)
open import denotation.EmissionSet using (EmissionSet; Ev; Unpinned; _≺_; _≼_; pin; out; DenEnv; enter)
import denotation.EmissionSet as ES
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≺-absurd; ≼-or-≻; ≼-false; ≼-split; ≺-irrefl; ≺-≼-≺)
open import denotation.Laws.Worlds using (_⊑_; ⊕-assoc; ⊕-identityʳ; ⊑-refl; ⊑-trans; ⊑-snoc⁺; ⊑-snoc; ⊑-≼; ⊑-inside; Ok; InvAt; GoodEnv; Hots; Lawful; ok-step; W;
  W⁼; step; timer; join; here; inW; real-snoc; plain-ix; plain-last; Plain; shrink; ok-in; _∪ʰ_)
open import denotation.Laws.Count using (child)
open import denotation.Laws.Cut using (inv-capprox; inv-sub)
open import denotation.Laws using (good-cons)
import denotation.Laws.Connect as Cn
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rejoin)
open import quickcheck.Tabled.Exact using (EnvRel; _∷_)
import quickcheck.Tabled.Exact as Ex
open import quickcheck.Tabled.Exact.Base using (Exactly; sound)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.ElabUndone using (EnvU)
open import simultaneous.Listing using (listC; listC-ok; listC-exact; UncutEnv; read-wk; scanned-wk; of-wk)
open import simultaneous.ListTR using (tr-at)
open import simultaneous.ListPin using (listC-pin)
open import simultaneous.ListAfter using (listC-past; listC-pinpast)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TableCorr using (Rel; Corr; Same; same; OkAt; okAt)
open import simultaneous.TableKit using (Rows; TR; Got)
open import simultaneous.Horizon using (Tag; free; held; module Cuts)
open import simultaneous.HorizonCorr using (module Inter; Btw; PB; PA; Own; OwnPut)
open import simultaneous.HorizonTree using (BdEnv; _∷ᵇ_; bd; bdP; merge-bd)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; reader; joinStep)

------------------------------------------------------------------------
-- The subterm's two families of tables

-- The elaboration's scope for a plain scope.
Ren : List Set → List Set → Set₁
Ren Γ Δ = ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ

-- One more binder in the elaboration's scope.
wk : ∀ {Γ Δ X} → Ren Γ Δ → Ren Γ (X ∷ Δ)
wk ρι j = there (ρι j)

Tab : ∀ {Γ A} → ℕ → Obs Timeline Γ A → (ℕ → All Tb.Listed Γ) → Pos → ℕ → Maybe (Tb.Listed A)
Tab n o ρ p N = listC (3 + N) n o (ρ N) p

Tab* : ∀ {Γ Δ A} → ℕ → Ren Γ Δ → Obs Timeline Γ A → (ℕ → All Tb.Listed Δ) → Pos → ℕ → Maybe (Tb.Listed (IE A))
Tab* n ρι o ρ* p N = listC (3 + N) n (elab ρι o) (ρ* N) p

-- A table listed under an uncut environment is there.
got-ok : ∀ {Γ X} N n (o : Obs Timeline Γ X) {ρL : All Tb.Listed Γ} → UncutEnv ρL → ∀ q → Got (listC N n o ρL q)
got-ok N n o u q with listC-ok N n o u q
... | L , eq , _ = L , eq

-- A pin listed in any environment lies inside its connect.
pin-ok : ∀ {Γ X} N n (o : Obs Timeline Γ X) {ρL : All Tb.Listed Γ} q {l r} → TR (listC N n o ρL q) l (pin r) → T (inside r l)
pin-ok N n o q (_ , eq , m) = listC-pin N n o q eq m

-- A row listed in any environment lies past its subscription.
after-ok : ∀ {Γ X} N n (o : Obs Timeline Γ X) {ρL : All Tb.Listed Γ} q {k e} → TR (listC N n o ρL q) k e → q ≼ k
after-ok N n o q (_ , eq , m) = listC-past N n o q eq m

-- A pin listed in any environment names a connect past its subscription.
pin-after-ok : ∀ {Γ X} N n (o : Obs Timeline Γ X) {ρL : All Tb.Listed Γ} q {l r} → TR (listC N n o ρL q) l (pin r) → q ≼ r
pin-after-ok N n o q (_ , eq , m) = listC-pinpast N n o q eq m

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

-- A walk naming no reader's lane.
NoSub : List Label → Set
NoSub zs = ∀ {v} → ¬ sub v ∈ zs

ns-ix : ∀ {n} → NoSub (ix n ∷ [])
ns-ix (here ())
ns-ix (there ())

ns-[] : NoSub []
ns-[] ()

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
-- the image past the other when the position is past the one, and,
-- where the position is shown (`b`), back; in its instant exactly when
-- the image is in the other's; and under neither.
--
-- An unshown position need not come back.  A cut that truncates a lane
-- shows a flatMap's outer end as a skip where a longer cut shows its
-- end, and a reader images the two apart: the end at the annotation's
-- end, under `ix 1`, the skip under its own `sub`.  So a row of one cut
-- whose image lies between the two is past the skip's image though not
-- past its position.  What such a skip's image is past, the reader's
-- elaborated table shows only as an unshown row.
Lvl : Bool → Pos → Pos → Pos → Pos → Set
Lvl b q q* y y* = (q ≺ y → q* ≺ y*) × (T b → q* ≺ y* → q ≺ y) × (instantOf y ≡ instantOf q ⇔ instantOf y* ≡ instantOf q*)
                × ¬ (q ⊑ y) × ¬ (q* ⊑ y*)

-- A placement seen from one subscription as its row from the other: past
-- the other where the row is past the one, and under neither.  No instant
-- is kept: a placement lies where the row's skip is read.
Placed : Pos → Pos → Pos → Pos → Set
Placed q q* y l = (q ≺ y → q* ≺ l) × ¬ (q ⊑ y) × ¬ (q* ⊑ l)

-- A run's map onto its elaborated run: each row's image, each row's late
-- placements, and its late rows.
record HotMap : Set₁ where
  constructor hotMap
  field
    ψ    : Pos → Pos
    π    : Pos → Pos → Set
    late : Pos → Set
    -- The cut is one the hot's source is related at.
    live : Set
open HotMap public

-- A table's rows cut alike, along a map: each row not late with its
-- image, each row with its late placements, and, the cut in a row's
-- lane, its image in the image's.
record Alike {X : Set} (h : HotMap) (t : EmissionSet X) (q q* : Pos) : Set where
  constructor alike
  field
    cut     : ∀ {k e} → t k e → Unpinned e → ¬ late h k → Lvl (shownᵇ e) q q* k (ψ h k)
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

lvl-l : ∀ {b q q* y y*} → Lvl b q q* y y* → ∀ l → Lvl b (q ⊕ [ l ]) q* y y*
lvl-l {b} {q} {q*} {y} {y*} (to , fr , ie , nq , nq*) l =
  (λ h → to (≺-trans {q} {q ⊕ [ l ]} {y} (≺-ext q []) h))
  , (λ t h → down q l (fr t h) nq)
  , subst₂ (λ a b → instantOf y ≡ a ⇔ instantOf y* ≡ b) (sym (inst-⊕ q [ l ])) refl ie
  , (λ u → nq (up⊑ q l u)) , nq*

lvl-r : ∀ {b q q* y y*} → Lvl b q q* y y* → ∀ l* → Lvl b q (q* ⊕ [ l* ]) y y*
lvl-r {b} {q} {q*} {y} {y*} (to , fr , ie , nq , nq*) l* =
  (λ h → down q* l* (to h) nq*)
  , (λ t h → fr t (≺-trans {q*} {q* ⊕ [ l* ]} {y*} (≺-ext q* []) h))
  , subst₂ (λ a b → instantOf y ≡ a ⇔ instantOf y* ≡ b) refl (sym (inst-⊕ q* [ l* ])) ie
  , nq , (λ u → nq* (up⊑ q* l* u))

pl-l : ∀ {q q* y l} → Placed q q* y l → ∀ x → Placed (q ⊕ [ x ]) q* y l
pl-l {q} {q*} {y} (to , nq , nq*) x = (λ h → to (≺-trans {q} {q ⊕ [ x ]} {y} (≺-ext q []) h)) , (λ u → nq (up⊑ q x u)) , nq*

pl-r : ∀ {q q* y l} → Placed q q* y l → ∀ x* → Placed q (q* ⊕ [ x* ]) y l
pl-r {q} {q*} (to , nq , nq*) x* = (λ h → down q* x* (to h) nq*) , nq , (λ u → nq* (up⊑ q* x* u))

-- A ROW NOT OVER THE CUT STAYS CUT ALIKE ONE LABEL DOWN: nothing strictly
-- between a position and its child lies outside the position.
lvl-sub : ∀ {b q q* y y*} → Lvl b q q* y y* → ¬ (y* ⊑ q*) → ∀ l → Lvl b q q* y (y* ⊕ [ l ])
lvl-sub {b} {q} {q*} {y} {y*} (to , fr , ie , nq , nq*) ny l =
  (λ h → ≺-trans {q*} {y*} {y* ⊕ [ l ]} (to h) (≺-ext y* []))
  , (λ t h → fr t (back h))
  , subst (λ a → instantOf y ≡ instantOf q ⇔ a ≡ instantOf q*) (sym (inst-⊕ y* [ l ])) ie
  , nq , sub-apart nq* ny l
  where
    back : q* ≺ (y* ⊕ [ l ]) → q* ≺ y*
    back h with ≼-or-≻ q* y*
    ... | inj₂ yq with child l yq
    ...   | inj₁ u  = ⊥-elim (ny u)
    ...   | inj₂ lt = ⊥-elim (≺-absurd {q*} {y* ⊕ [ l ]} h lt)
    back h | inj₁ qy with <ᵖ-split q* y* (≼-false {q*} {y*} qy)
    ... | inj₁ lt   = Equivalence.from T-≡ lt
    ... | inj₂ refl = ⊥-elim (nq* (⊑-refl q*))

pl-sub : ∀ {q q* y l} → Placed q q* y l → ¬ (l ⊑ q*) → ∀ x → Placed q q* y (l ⊕ [ x ])
pl-sub {q} {q*} {y} {l} (to , nq , nq*) nl x = (λ h → ≺-trans {q*} {l} {l ⊕ [ x ]} (to h) (≺-ext l [])) , nq , sub-apart nq* nl x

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

Order : Bool → Pos → Pos → Pos → Pos → Set
Order true  = Twin
Order false = Ahead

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
ord-down : ∀ {b u u* y y*} ys ys* → Order b u u* y y* → Order b u u* (y ⊕ˡ ys) (y* ⊕ˡ ys*)
ord-down {true}  ys ys* tw = twin-ext [] [] ys ys* tw
ord-down {false} {u} {u*} {y} {y*} ys ys* (o , a , c , d) =
  mk⇔ fw bw , apart-ext [] ys* a c , apart-ext ys* [] c a , (λ w → d (⊑ˡ-up ys w))
  where
    back : u ≺ (y ⊕ˡ ys) → u ≺ y
    back h with ≼-or-≻ y u
    ... | inj₂ lt = lt
    ... | inj₁ le with ≼-split {y} {u} le
    ...   | inj₁ lt   = ⊥-elim (≺-absurd {u} {y ⊕ˡ ys} h (past-ext ys d lt))
    ...   | inj₂ refl = ⊥-elim (d (⊑-refl y))

    fw : u ≺ (y ⊕ˡ ys) → u* ≺ (y* ⊕ˡ ys*)
    fw h = ext-past {u*} {y*} ys* (Equivalence.to o (back h))

    bw : u* ≺ (y* ⊕ˡ ys*) → u ≺ (y ⊕ˡ ys)
    bw h = ext-past {u} {y} ys (Equivalence.from o (ord-back [] ys* a c h))

-- A placement's image placed further down, ordered alike.
ahead-up : ∀ {u u* y y*} us* → Ahead u u* y y* → Ahead u (u* ⊕ˡ us*) y y*
ahead-up {u} {u*} {y} {y*} us* (o , a , c , d) =
  mk⇔ (λ h → past-ext us* a (Equivalence.to o h)) (λ h → Equivalence.from o (ord-back us* [] a c h))
  , apart-ext us* [] a c , apart-ext [] us* c a , d

------------------------------------------------------------------------
-- The emission sets the tables list

-- Each cut's hots listed exactly off a lawful environment, so a table's
-- func and flat are its denotation's, read at an admissible subscription.
--
-- Each hot's connect subscribes its body at `dlo` over hot rows `dH`:
-- the scope's, and the hot's own.  The scope's later hots' rows lie in
-- that world (`dnest`), and no position of it leads the hot's
-- boundaries (`dlead`).
--
-- DEAD ROUTE: func and flat over an arbitrary aligned environment.  A hot
--   row the alignment exempts may sit in the subscription's world, and the
--   table then lists rows the invariant does not cover.
record DenOf {Γ} (ρ : ℕ → All Tb.Listed Γ) : Set₁ where
  constructor denOf
  field
    den    : ℕ → DenEnv Γ
    den-ex : ∀ N → EnvRel (ρ N) (den N)
    den-ok : ∀ N → GoodEnv (den N)
    dlo    : ∀ {X : Set} → X ∈ Γ → Pos
    dH     : ∀ {X : Set} → X ∈ Γ → Pos → Set
    dbd      : BdEnv Γ
    dsettles : ∀ {X : Set} (i : X ∈ Γ) → Cuts.Settles (λ N → Rows (lookup (ρ N) i)) (dbd i)
    dnest    : ∀ {X : Set} (i : X ∈ Γ) {h} → (Σ ℕ λ N → Hots (den N) h) → dH i h ⊎ W (dH i) (dlo i) h
    dlead    : ∀ {X : Set} (i : X ∈ Γ) {N b g w} → dbd i N b g → W⁼ (dH i) (dlo i) w → ¬ w ⊑ b
    dends    : ∀ {X : Set} (i : X ∈ Γ) → Cuts.Ends (λ N → Rows (lookup (ρ N) i)) (dbd i)
    drow     : ∀ {X : Set} (i : X ∈ Γ) {N h e} → Rows (lookup (ρ N) i) h e → Hots (den N) h
open DenOf public

-- More hot rows, the world no smaller.
mutual
  w-mono : ∀ {H H′ : Pos → Set} {p w} → (∀ {h} → H h → H′ h) → W H p w → W H′ p w
  w-mono f (step w l)           = step (w-mono⁼ f w) l
  w-mono f (timer i w lt pl)    = timer i (w-mono⁼ f w) lt pl
  w-mono f (join (inj₁ h) w eh) = join (inj₁ (f h)) (w-mono⁼ f w) eh
  w-mono f (join (inj₂ v) w eh) = join (inj₂ (w-mono f v)) (w-mono⁼ f w) eh

  w-mono⁼ : ∀ {H H′ : Pos → Set} {p w} → (∀ {h} → H h → H′ h) → W⁼ H p w → W⁼ H′ p w
  w-mono⁼ f here    = here
  w-mono⁼ f (inW w) = inW (w-mono f w)

-- A world reached from one whose hot rows lie in another's lies in it.
mutual
  transfer : ∀ {H H′ : Pos → Set} {f x w} → (∀ {h} → H h → H′ h ⊎ W H′ f h) → W⁼ H′ f x → W H x w → W H′ f w
  transfer t fx (step w l)           = step (transfer⁼ t fx w) l
  transfer t fx (timer i w lt pl)    = timer i (transfer⁼ t fx w) lt pl
  transfer t fx (join (inj₁ h) w eh) = join (t h) (transfer⁼ t fx w) eh
  transfer t fx (join (inj₂ v) w eh) = join (inj₂ (transfer t fx v)) (transfer⁼ t fx w) eh

  transfer⁼ : ∀ {H H′ : Pos → Set} {f x w} → (∀ {h} → H h → H′ h ⊎ W H′ f h) → W⁼ H′ f x → W⁼ H x w → W⁼ H′ f w
  transfer⁼ t fx here    = fx
  transfer⁼ t fx (inW w) = inW (transfer t fx w)

-- Fewer hot rows, still admissible.
ok-mono : ∀ {H H′ : Pos → Set} {p} → (∀ {h} → H h → H′ h) → Ok H′ p → Ok H p
ok-mono f (r , dj) = r , λ hh w i → dj (f hh) (w-mono f w) i

-- Every cut's hot rows.
HotsAll : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} → DenOf ρ → Pos → Set
HotsAll D h = Σ ℕ λ N → Hots (den D N) h

-- No hots: nothing listed, nothing to keep.
none : DenOf {[]} (λ _ → All.[])
none = denOf (λ _ → All.[]) (λ _ → Ex.[]) (λ _ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ())

-- One fact per scope entry, by recursion: a product indexed over `Set`
-- would not be small.
Each : ∀ {Γ : List Set} → (∀ {X : Set} → X ∈ Γ → Set) → Set
Each {[]}    P = ⊤
Each {_ ∷ Γ} P = P (here refl) × Each {Γ} (λ i → P (there i))

each-at : ∀ {Γ : List Set} {P : ∀ {X : Set} → X ∈ Γ → Set} → Each P → ∀ {X : Set} (i : X ∈ Γ) → P i
each-at {_ ∷ Γ} (x , _)  (here refl) = x
each-at {_ ∷ Γ} (_ , xs) (there i)   = each-at xs i

each : ∀ {Γ : List Set} {P : ∀ {X : Set} → X ∈ Γ → Set} → (∀ {X : Set} (i : X ∈ Γ) → P i) → Each P
each {[]}    f = tt
each {_ ∷ Γ} f = f (here refl) , each (λ i → f (there i))

-- In the world of each hot's body.
Inside : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} → DenOf ρ → Pos → Set
Inside D p = Each (λ i → W⁼ (dH D i) (dlo D i) p)

-- Its family named, for a scope whose `Each` has already unfolded.
inside-by : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {p} → (∀ {X : Set} (i : X ∈ Γ) → W⁼ (dH D i) (dlo D i) p) → Inside D p
inside-by D f = each f

inside-at : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {p} → Inside D p → ∀ {X : Set} (i : X ∈ Γ) → W⁼ (dH D i) (dlo D i) p
inside-at D f i = each-at f i

-- ADMISSIBLE: reachable, and no cut's hot row in its world.  Every cut's
-- at once, because a lane subscribed under a row of one cut is read at
-- every cut, where that row's world may join other cuts' rows.  And in
-- each hot's scope: in its connect's body's world.
Admits : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} → DenOf ρ → Pos → Set
Admits D p = Ok (HotsAll D) p × Inside D p

-- A hot's boundary is led by no position of a world reached from its
-- body's, nor of an admissible reader's.
scope-lead : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {X : Set} (i : X ∈ Γ) {N b g} → dbd D i N b g
           → ∀ {H : Pos → Set} {x w} → (∀ {h} → H h → dH D i h ⊎ W (dH D i) (dlo D i) h) → W⁼ (dH D i) (dlo D i) x → W⁼ H x w → ¬ w ⊑ b
scope-lead D i bd t fx v = dlead D i bd (transfer⁼ t fx v)

reader-lead : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {p} → Admits D p → ∀ {X : Set} (i : X ∈ Γ) {N b g} → dbd D i N b g
            → ∀ {M w} → W⁼ (Hots (den D M)) p w → ¬ w ⊑ b
reader-lead D a i bd {M} v = scope-lead D i bd (λ hh → dnest D i (M , hh)) (each-at (proj₂ a) i) v

admits-at : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {p} → Admits D p → ∀ N → Ok (Hots (den D N)) p
admits-at D a N = ok-mono (λ hh → N , hh) (proj₁ a)

admits-step : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {p} → Admits D p → Admits D (p ⊕ [ ix 1 ])
admits-step D {p} (o , fp) = ok-step p o , each (λ i → inW (step (each-at fp i) plain-ix))

admits-ix : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {p} i → Admits D p → Admits D (p ⊕ [ ix i ])
admits-ix D {p} i ((r , dj) , fp) = (real-snoc p plain-ix r , λ hh w ins → dj hh (shrink w) ins) , each (λ j → inW (step (each-at fp j) plain-ix))

-- A table listed at an admissible subscription keeps the invariant.
tab-inv : ∀ {Γ X} N n (o : Obs Timeline Γ X) {ρL : All Tb.Listed Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD → GoodEnv ρD → UncutEnv ρL
        → ∀ q → Ok (Hots ρD) q → InvAt (Hots ρD) q (TR (listC N n o ρL q))
tab-inv N n o ex g u q ok with listC-ok N n o u q
... | L , eq , uL = inv-sub (λ x → sound (listC-exact N n o ex q eq uL) (tr-at eq x)) (inv-capprox N n o _ g q ok)

tab-at : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} → (∀ N → UncutEnv (ρ N)) → (D : DenOf ρ)
       → ∀ {q} → Admits D q → ∀ N → InvAt (Hots (den D N)) q (TR (Tab n o ρ q N))
tab-at n o u D {q} a N = tab-inv (3 + N) n o (den-ex D N) (den-ok D N) (u N) q (admits-at D a N)

-- NO HOT ROW IN A ROW'S WORLD: a row listed at an admissible
-- subscription lies in its world, which holds no hot row in scope.
row-free : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} → (∀ N → UncutEnv (ρ N)) → (D : DenOf ρ)
         → ∀ {q} → Admits D q → ∀ N {y e} → TR (Tab n o ρ q N) y e → ∀ {Y : Set} (i : Y ∈ Γ) {M h e′} → Rows (lookup (ρ M) i) h e′ → ¬ y ⊑ h
row-free n o u D a N x i {M} r le = proj₂ (proj₁ a) (M , drow D i r) (w-mono (λ hh → N , hh) (InvAt.world (tab-at n o u D a N) x)) (⊑-inside le)

-- One event at a position, none under another.
tab-func : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} → (∀ N → UncutEnv (ρ N)) → (D : DenOf ρ)
         → ∀ {q} → Admits D q → ∀ {N y e e′} → TR (Tab n o ρ q N) y e → TR (Tab n o ρ q N) y e′ → e ≡ e′
tab-func n o u D a {N} = InvAt.func (tab-at n o u D a N)

tab-flat : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} → (∀ N → UncutEnv (ρ N)) → (D : DenOf ρ)
         → ∀ {q} → Admits D q → ∀ {N y e l ys e′} → TR (Tab n o ρ q N) y e → TR (Tab n o ρ q N) (y ⊕ (l ∷ ys)) e′ → ⊥
tab-flat n o u D a {N} = InvAt.flat (tab-at n o u D a N)

-- A row of a table listed admissibly: admissible past its plain child.
admits-row : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} (u : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ)
           → ∀ {q} → Admits D q → ∀ {N k e} → TR (Tab n o ρ q N) k e → Admits D (k ⊕ [ ix 1 ])
admits-row n o u D {q} a {N} {k} x =
  ok-step k (ok-in (proj₁ a) (w-mono (λ hh → N , hh) (InvAt.world I x)) (InvAt.real I x)) ,
  each (λ i → inW (step (inW (transfer (λ hh → dnest D i (N , hh)) (each-at (proj₂ a) i) (InvAt.world I x))) plain-ix))
  where I = tab-at n o u D a N

-- A hot of the scope `D`, listed exactly off a lawful emission set: its
-- source subscribed at `hat ⊕ [ ix 1 ]`, its rows in that world, its
-- boundaries led by no position of its body's world.
record HotD {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {X : Set} (t : ℕ → Tb.Listed X) : Set₁ where
  constructor hotD
  field
    hev  : ℕ → EmissionSet X
    hex  : ∀ N p → Exactly (rejoin p (t N)) (enter (ES.hot (hev N)) p)
    hlaw : ∀ N → Lawful (hev N)
    hat  : Pos
    hadm : Admits D hat
    hin  : ∀ N {h e} → hev N h e → W (HotsAll D) (hat ⊕ [ ix 1 ]) h
    hbd      : ℕ → Pos → Tag → Set
    hsettles : Cuts.Settles (λ N → Rows (t N)) hbd
    hlead    : ∀ {N b g w} → hbd N b g → W⁼ (HotsAll D ∪ʰ (λ h e → Σ ℕ λ N → hev N h e)) (hat ⊕ [ ix 0 ]) w → ¬ w ⊑ b
    hends    : Cuts.Ends (λ N → Rows (t N)) hbd
    hrow     : ∀ N {h e} → Rows (t N) h e → hev N h e
open HotD public

den-cons : ∀ {Γ X} {t : ℕ → Tb.Listed X} {ρ : ℕ → All Tb.Listed Γ} {D : DenOf ρ} → HotD D t → DenOf (λ N → t N ∷ ρ N)
den-cons {Γ} {X} {t = t} {ρ = ρ} {D} h =
  denOf (λ N → ES.hot (hev h N) ∷ den D N) (λ N → hex h N ∷ den-ex D N) (λ N → good-cons (hlaw h N) (den-ok D N))
    lo′ H′ (hbd h ∷ᵇ dbd D) db dn dl de dr
  where
    σ∞ : EmissionSet X
    σ∞ k e = Σ ℕ λ N → hev h N k e

    lo′ : ∀ {Y : Set} → Y ∈ X ∷ Γ → Pos
    lo′ (here refl) = hat h ⊕ [ ix 0 ]
    lo′ (there i)   = dlo D i

    H′ : ∀ {Y : Set} → Y ∈ X ∷ Γ → Pos → Set
    H′ (here refl) = HotsAll D ∪ʰ σ∞
    H′ (there i)   = dH D i

    db : ∀ {Y : Set} (i : Y ∈ _ ∷ _) → Cuts.Settles (λ N → Rows (lookup (t N ∷ ρ N) i)) ((hbd h ∷ᵇ dbd D) i)
    db (here refl) = hsettles h
    db (there i)   = dsettles D i

    dn : ∀ {Y : Set} (i : Y ∈ X ∷ Γ) {k} → (Σ ℕ λ N → Hots (ES.hot (hev h N) ∷ den D N) k) → H′ i k ⊎ W (H′ i) (lo′ i) k
    dn (here refl) (N , inj₁ (e , x)) = inj₁ (inj₁ (e , N , x))
    dn (here refl) (N , inj₂ hh)      = inj₁ (inj₂ (N , hh))
    dn (there i)   (N , inj₁ (e , x)) = inj₂ (transfer (dnest D i) (inW (step (each-at (proj₂ (hadm h)) i) plain-ix)) (hin h N x))
    dn (there i)   (N , inj₂ hh)      = dnest D i (N , hh)

    dl : ∀ {Y : Set} (i : Y ∈ X ∷ Γ) {N b g w} → (hbd h ∷ᵇ dbd D) i N b g → W⁼ (H′ i) (lo′ i) w → ¬ w ⊑ b
    dl (here refl) = hlead h
    dl (there i)   = dlead D i

    de : ∀ {Y : Set} (i : Y ∈ X ∷ Γ) → Cuts.Ends (λ N → Rows (lookup (t N ∷ ρ N) i)) ((hbd h ∷ᵇ dbd D) i)
    de (here refl) = hends h
    de (there i)   = dends D i

    dr : ∀ {Y : Set} (i : Y ∈ X ∷ Γ) {N k e} → Rows (lookup (t N ∷ ρ N) i) k e → Hots (ES.hot (hev h N) ∷ den D N) k
    dr (here refl) {N} {e = e} m = inj₁ (e , hrow h N m)
    dr (there i)   m = inj₂ (drow D i m)

-- One hot more, a world no smaller.
admits-wk : ∀ {Γ X} {t : ℕ → Tb.Listed X} {ρ : ℕ → All Tb.Listed Γ} {D : DenOf ρ} (h : HotD D t) {p} → Admits (den-cons h) p → Admits D p
admits-wk h (o , fp) = ok-mono (λ { (N , hh) → N , inj₂ hh }) o , proj₂ fp

------------------------------------------------------------------------
-- The hots in scope

-- Each hot's map onto its elaborated hot, one per cut.
Maps : List Set → Set₁
Maps Γ = ∀ {X} → X ∈ Γ → ℕ → HotMap

-- Two subscriptions cutting every hot in scope alike at a cut.
AlignedAt : ∀ {Γ} → Maps Γ → (ℕ → All Tb.Listed Γ) → ℕ → Pos → Pos → Set₁
AlignedAt {Γ} Ψ ρ N q q* = ∀ {X} (i : X ∈ Γ) → Alike (Ψ i N) (Rows (lookup (ρ N) i)) q q*

-- Every hot in scope related at a cut.
HotsLive : ∀ {Γ} → Maps Γ → ℕ → Set₁
HotsLive {Γ} Ψ N = ∀ {X} (i : X ∈ Γ) → live (Ψ i N)

-- And at every cut a record speaks for.
Aligned : ∀ {Γ} → Maps Γ → (ℕ → All Tb.Listed Γ) → (ℕ → Set) → Pos → Pos → Set₁
Aligned {Γ} Ψ ρ Sp q q* = ∀ {X} (i : X ∈ Γ) N ⦃ _ : OkAt Sp N ⦄ → Alike (Ψ i N) (Rows (lookup (ρ N) i)) q q*

-- Aligned at one cut, a record speaking for that cut alone.
at-only : ∀ {Γ} {Ψ : Maps Γ} {ρ N q q*} → AlignedAt Ψ ρ N q q* → Aligned Ψ ρ (_≡ N) q q*
at-only al i _ ⦃ okAt refl ⦄ = al i

aligned-r* : ∀ {Γ} {Ψ : Maps Γ} {ρ Sp q q*} → Aligned Ψ ρ Sp q q* → ∀ ys → Aligned Ψ ρ Sp q (q* ⊕ˡ ys)
aligned-r* al ys i N = alike-r* (al i N) ys

aligned-⊕ : ∀ {Γ} {Ψ : Maps Γ} {ρ Sp q q*} → Aligned Ψ ρ Sp q q* → ∀ l l* → (∀ {v} → ¬ l ≡ sub v) → Aligned Ψ ρ Sp (q ⊕ [ l ]) (q* ⊕ [ l* ])
aligned-⊕ al l l* nl i N = alike-r (alike-l (al i N) l (λ _ _ e → nl e)) l*

alignedAt-⊕ : ∀ {Γ} {Ψ : Maps Γ} {ρ N q q*} → AlignedAt Ψ ρ N q q* → ∀ l l* → (∀ {v} → ¬ l ≡ sub v) → AlignedAt Ψ ρ N (q ⊕ [ l ]) (q* ⊕ [ l* ])
alignedAt-⊕ al l l* nl i = alike-r (alike-l (al i) l (λ _ _ e → nl e)) l*

alignedAt-r* : ∀ {Γ} {Ψ : Maps Γ} {ρ N q q*} → AlignedAt Ψ ρ N q q* → ∀ ys → AlignedAt Ψ ρ N q (q* ⊕ˡ ys)
alignedAt-r* al ys i = alike-r* (al i) ys

-- A pair stepping alike: a row linked to its image, a placement at or
-- before the image linked to its row.  Position order is tick first:
-- untied, a pair at ticks 10 and 20 past a cold's subscription would be
-- fair to the cold, whose row at tick 15 lies after the one and before
-- the other.
Tied : Bool → Pos → Pos → Set
Tied true  u u* = Linked u u*
Tied false u u* = Σ Pos λ v* → Linked u v* × u* ≼ v*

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

-- A record's map at a cut, as a hot's.
relMap : ∀ {A Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {p p*} → Rel Sp P Q p p* → ℕ → HotMap
relMap {Q = Q} R N = hotMap (Rel.φ R N) (λ k l → Rel.Put R N k l × Σ _ λ e′ → TR (Q N) l e′) (Rel.Late R N) ⊤

-- A put on a row lies past every earlier shown row's image.
PutPast : ∀ {A Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {p p*} → Rel Sp P Q p p* → ℕ → Set
PutPast {P = P} R N = ∀ {k e k′ e′ l} → TR (P N) k e → T (shownᵇ e) → ¬ Rel.Late R N k → TR (P N) k′ e′ → π (relMap R N) k′ l → k ≺ k′
                    → Rel.φ R N k ≺ l

-- Two rows of a flat elaborated table, the one before: the later not
-- under it.
flat-ap : ∀ {X : Set} {Sp′ P₁ Q₁ s₁ s₁*} (R₁ : Rel {X} Sp′ P₁ Q₁ s₁ s₁*) {M a b e₁ e₂} → TR (Q₁ M) a e₁ → TR (Q₁ M) b e₂ → a ≺ b → ¬ a ⊑ b
flat-ap R₁ {a = a} ya yb lt ([] , eq)    = ≺-irrefl {a} (subst (a ≺_) (trans eq (⊕-identityʳ a)) lt)
flat-ap R₁ ya yb lt (_ ∷ _ , refl) = Rel.flat* R₁ ya yb

-- A shown row's image, a row of the elaborated table.
img-row : ∀ {X : Set} {Sp′ P₁ Q₁ s₁ s₁*} (R₁ : Rel {X} Sp′ P₁ Q₁ s₁ s₁*) M ⦃ _ : OkAt Sp′ M ⦄ {k e} → TR (P₁ M) k e → T (shownᵇ e)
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

-- Every hot in scope cut alike by a pair: its rows before the one exactly
-- when their images are before the other, its placements before.
EnvCut : ∀ {Γ} → Maps Γ → (ℕ → All Tb.Listed Γ) → ℕ → Pos → Pos → Set
EnvCut {[]}    Ψ ρ N z z* = ⊤
EnvCut {_ ∷ Γ} Ψ ρ N z z* =
  (Btw (Own (Rows (All.head (ρ N))) (late (Ψ (here refl) N))) (ψ (Ψ (here refl) N)) z z*
   × PB (OwnPut (Rows (All.head (ρ N))) (π (Ψ (here refl) N))) z z*
   × PA (OwnPut (Rows (All.head (ρ N))) (π (Ψ (here refl) N))) z z*)
  × EnvCut {Γ} (λ i → Ψ (there i)) (λ N′ → All.tail (ρ N′)) N z z*

-- Every row not late linked to its image; every shown row cutting every
-- hot in scope alike with it, and the stream's own rows of every cut
-- but those under it; and every pair before the subscription, cutting
-- it alike, cuts the stream's rows alike.  The stream's boundaries have
-- partners whose pairs cut every hot in scope alike too (`bcorr-env`):
-- a connect's body reads its source as a hot, and its boundaries must
-- cut the source's rows as they cut its own; and a join's other parts
-- see them as rows (`BdFair`).
--
-- ANOTHER PART'S ROWS, as a join holds them: two rows' images neither
-- over the other (`apart`), a put on a later row's image or apart from
-- it (`put-apart`), and past every earlier shown row's image
-- (`put-past`); every row and put ordered against a pair fair to the
-- stream (`twin`, `put-ahead`), a pin's connect too, as its elaborated
-- pin's (`pin-fair`); and its rows and puts fair to a
-- subscription under one of its shown rows (`fair-below`), or to one
-- fair to it (`fair-apart`).  A join's lane subscribes under its
-- source's value, so the source's other rows are fair to the lane, and
-- one lane's to another's through it.
--
-- A PAIR UNDER ONE OF ITS SHOWN ROWS AND ITS IMAGE, linked and ordered
-- against a subscription, is fair to it (`fair-mark`): a join's value
-- marker against the lane the value starts.
--
-- ANCHORED APART FROM ITS SUBSCRIPTION (`f`, `f*`): a stream an
-- elaboration reads off a hot subscribes under a sibling of what the
-- reader shows, so its pairs are another part's only as the whole
-- elaboration's are; `Rest` anchors at the record's own subscription.
record RestAt {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (f f* : Pos) {Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {p p*}
            (R : Rel Sp P Q p p*) : Set₁ where
  field
    linked    : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → Unpinned e → ¬ Rel.Late R N k → Linked k (Rel.φ R N k)
    cuts      : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → T (shownᵇ e) → AlignedAt Ψ ρ N k (Rel.φ R N k)
    seen      : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt Ψ ρ N q q* → Lvl true q q* f f* → q ≺ f → Alike (relMap R N) (TR (P N)) q q*
    bcorr-env : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (P N)) (Rel.Late R N)) (Rel.φ R N) (OwnPut (TR (P N)) (Rel.Put R N)) (Rel.Bd R N) (Rel.Bd* R N)
                                   (λ z z* → EnvCut Ψ ρ N z z* × BdFair Ψ ρ N f f* (TR (P N)) (Rel.φ R N) (Rel.Late R N) z z*)
    apart      : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (P N) k e → TR (P N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Rel.Late R N k → ¬ Rel.Late R N k′ → ¬ k ≡ k′
               → ¬ Rel.φ R N k ⊑ Rel.φ R N k′
    put-apart  : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (P N) k e → Rel.Put R N k l → TR (P N) k′ e′ → Unpinned e′ → ¬ Rel.Late R N k′ → k ≺ k′
               → ¬ l ⊑ Rel.φ R N k′ ⊎ l ≡ Rel.φ R N k′
    put-past   : ∀ N ⦃ _ : OkAt Sp N ⦄ → PutPast R N
    twin       : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u*} → Fair Ψ ρ N f f* b u u* → ∀ {k e} → TR (P N) k e → Unpinned e → ¬ Rel.Late R N k → Order b u u* k (Rel.φ R N k)
    put-ahead  : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair Ψ ρ N f f* true u u* → ∀ {k e l} → TR (P N) k e → Rel.Put R N k l → Ahead k l u u*
    pin-fair   : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair Ψ ρ N f f* true u u* → ∀ {k r l p′} → TR (P N) k (pin r) → Rel.Put R N k l → TR (Q N) l (pin p′)
               → u* ≺ p′ → u ≺ r
    fair-below : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e l ls l* ls*} → TR (P N) y e → T (shownᵇ e) → ¬ Rel.Late R N y
               → Parts Ψ ρ R N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    fair-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Fair Ψ ρ N f f* true w w* → Parts Ψ ρ R N w w* (λ _ → ⊤)
    fair-mark  : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e u u* w w*} → TR (P N) y e → T (shownᵇ e) → ¬ Rel.Late R N y → y ⊑ u → Rel.φ R N y ⊑ u*
               → Linked u u* → Twin u u* w w* → Fair Ψ ρ N w w* true u u*

Rest : ∀ {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) {Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {p p*}
     → Rel Sp P Q p p* → Set₁
Rest Ψ ρ {p = p} {p*} R = RestAt Ψ ρ p p* R

-- Two rows of a record, the one no prefix of the other.
rel-pre : ∀ {A Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {p p*} (R : Rel Sp P Q p p*) {N y y′ e e′}
        → TR (P N) y e → TR (P N) y′ e′ → ¬ y ≡ y′ → ¬ y ⊑ y′
rel-pre R {y = y} z z′ n ([] , eq)    = n (sym (trans eq (⊕-identityʳ y)))
rel-pre R z z′ n (_ ∷ _ , refl) = Rel.flat R z z′

-- Two rows of a record, neither late: ordered, timed and apart as their
-- images.
rel-twin : ∀ {Γ A} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {f f* Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {p p*}
           {R : Rel Sp P Q p p*} → RestAt Ψ ρ f f* R → ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (P N) k e → TR (P N) k′ e′ → Unpinned e → Unpinned e′
         → ¬ Rel.Late R N k → ¬ Rel.Late R N k′ → ¬ k ≡ k′ → Twin k (Rel.φ R N k) k′ (Rel.φ R N k′)
rel-twin {R = R} Rs N {k} {k′} x x′ un un′ nl nl′ ne =
  mk⇔ (Corr.mono C x x′ un un′ nl nl′) back , mk⇔ (Equivalence.from i) (Equivalence.to i)
  , rel-pre R x x′ ne , rel-pre R x′ x (λ e → ne (sym e))
  , RestAt.apart Rs N x x′ un un′ nl nl′ ne , RestAt.apart Rs N x′ x un′ un nl′ nl (λ e → ne (sym e))
  where
    C = Rel.corr R N
    i = Corr.inst C x x′ un un′ nl nl′
    back : Rel.φ R N k ≺ Rel.φ R N k′ → k ≺ k′
    back h with ≼-or-≻ k′ k
    ... | inj₂ lt = lt
    ... | inj₁ le with ≼-split {k′} {k} le
    ...   | inj₁ lt   = ⊥-elim (≺-absurd {Rel.φ R N k} {Rel.φ R N k′} h (Corr.mono C x′ x un′ un nl′ nl lt))
    ...   | inj₂ refl = ⊥-elim (ne refl)

-- Two families holding the same boundaries.
record SameBd (Bd Bd′ : ℕ → Pos → Tag → Set) : Set where
  constructor sameBd
  field
    to   : ∀ {N b g} → Bd N b g → Bd′ N b g
    from : ∀ {N b g} → Bd′ N b g → Bd N b g
open SameBd public

same-bd : ∀ {Bd : ℕ → Pos → Tag → Set} → SameBd Bd Bd
same-bd = sameBd (λ x → x) (λ x → x)

-- A SUBTERM'S RECORD, its boundaries its tree's on both sides (`bd-pin`,
-- `bd-pin*`): a join's pair is its parts' pairs at the tree's boundaries.
record Out {Γ Δ A} (n : ℕ) (o : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (ρι : Ren Γ Δ)
           (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N)) (Ψ : Maps Γ) (Sp : ℕ → Set) (D : DenOf ρ) (D* : DenOf ρ*) (p p* : Pos) : Set₁ where
  constructor out
  field
    rel  : Rel Sp (Tab n o ρ p) (Tab* n ρι o ρ* p*) p p*
    rest : Rest Ψ ρ rel
    bd-pin  : SameBd (Rel.Bd rel) (bdP n o ρ uρ (dbd D) p)
    bd-pin* : SameBd (Rel.Bd* rel) (bd n (elab ρι o) ρ* uρ* (dbd D*) p*)

-- A hot in scope: its two readers' record wherever they are subscribed
-- alike.
HotR : ∀ {Γ Δ X} → X ∈ Γ → (ρ : ℕ → All Tb.Listed Γ) → Ren Γ Δ → (ρ* : ℕ → All Tb.Listed Δ) → Maps Γ → DenOf ρ → DenOf ρ* → Set₁
HotR i ρ ρι ρ* Ψ D D* = ∀ uρ uρ* n p p* → Admits D p → Admits D* p* → ∀ {Sp} → Aligned Ψ ρ Sp p p* → LinkedOn Ψ ρ Sp p p* → Out n (connected i) ρ uρ ρι ρ* uρ* Ψ Sp D D* p p*

-- A PAIR SEEN AS ANOTHER PART'S FROM EVERY SUBSCRIPTION both sides admit
-- alike: a hot's hang and its image's, each in its source, apart from
-- every body reading it.
FairAll : ∀ {Γ Δ} → Maps Γ → (ρ : ℕ → All Tb.Listed Γ) {ρ* : ℕ → All Tb.Listed Δ} → DenOf ρ → DenOf ρ* → ℕ → Pos → Pos → Set₁
FairAll Ψ ρ D D* N z z* = ∀ {q q*} → Admits D q → Admits D* q* → AlignedAt Ψ ρ N q q* → Linked q q* → Fair Ψ ρ N q q* true z z*

-- A plain held hang has a held partner, the two waiting alike.
data HangTo (X : Pos → Pos → Set₁) : Tag → Tag → Set₁ where
  plain-free : ∀ {g*} → HangTo X free g*
  both-held  : ∀ {q q*} → X q q* → HangTo X (held q) (held q*)

-- An elaborated held hang has a held partner.
data HangFrom (X : Pos → Pos → Set₁) : Tag → Tag → Set₁ where
  elab-free : ∀ {g} → HangFrom X g free
  both-held : ∀ {q q*} → X q q* → HangFrom X (held q) (held q*)

record EnvR {Γ Δ} (ρ : ℕ → All Tb.Listed Γ) (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) : Set₁ where
  constructor envR
  field
    maps : Maps Γ
    lw   : DenOf ρ
    lw*  : DenOf ρ*
    hot  : ∀ {X} (i : X ∈ Γ) → HotR i ρ ρι ρ* maps lw lw*
    -- A hot's map is its readers' subscriptions', never their admissions'.
    hot-coh : ∀ {X} (i : X ∈ Γ) uρ uρ* n p p* (a a′ : Admits lw p) (a* a*′ : Admits lw* p*) {Sp Sp′} (al : Aligned maps ρ Sp p p*) (al′ : Aligned maps ρ Sp′ p p*) (lk : LinkedOn maps ρ Sp p p*) (lk′ : LinkedOn maps ρ Sp′ p p*) N y
            → Same (Out.rel (hot i uρ uρ* n p p* a a* al lk)) (Out.rel (hot i uρ uρ* n p p* a′ a*′ al′ lk′)) N y
    -- No elaborated hot a program reads ends a lane.
    unended : ∀ N → EnvU ρι (den lw* N)
    -- EACH HOT'S HANGS ARE ITS IMAGE'S, both ways: partners seen as
    -- another part's from every subscription in scope, a held one's
    -- connect too.
    hangs→ : ∀ {X} (i : X ∈ Γ) N {b g} → dbd lw i N b g
           → Σ Pos λ b* → Σ Tag λ g* → dbd lw* (ρι (∈-map⁺ AIE i)) N b* g* × FairAll maps ρ lw lw* N b b* × HangTo (FairAll maps ρ lw lw* N) g g*
    hangs← : ∀ {X} (i : X ∈ Γ) N {b* g*} → dbd lw* (ρι (∈-map⁺ AIE i)) N b* g*
           → Σ Pos λ b → Σ Tag λ g → dbd lw i N b g × FairAll maps ρ lw lw* N b b* × HangFrom (FairAll maps ρ lw lw* N) g g*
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

-- Two environments whose hots map alike, however their readers are
-- admitted.
EnvEq : ∀ {Γ Δ} {ρ : ℕ → All Tb.Listed Γ} {ρι : Ren Γ Δ} {ρ* : ℕ → All Tb.Listed Δ} → EnvR ρ ρι ρ* → EnvR ρ ρι ρ* → Set₁
EnvEq {Γ} {ρ = ρ} E E′ = ∀ {X} (i : X ∈ Γ) uρ uρ* n p p* (a : Admits (lw E) p) (a′ : Admits (lw E′) p) (a* : Admits (lw* E) p*) (a*′ : Admits (lw* E′) p*)
                 {Sp Sp′} (al : Aligned (maps E) ρ Sp p p*) (al′ : Aligned (maps E′) ρ Sp′ p p*) (lk : LinkedOn (maps E) ρ Sp p p*) (lk′ : LinkedOn (maps E′) ρ Sp′ p p*) N y
               → Same (Out.rel (hot E i uρ uρ* n p p* a a* al lk)) (Out.rel (hot E′ i uρ uρ* n p p* a′ a*′ al′ lk′)) N y

-- One row's coherence: the two records' maps and late rows alike.  Named,
-- so a former's proof states it in the spelling `Coh` checks it against.
CohAt : ∀ {Γ A} n (o : Obs Timeline Γ A) → Full n o → ∀ (ρ : ℕ → All Tb.Listed Γ) uρ {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) uρ*
      → (E E′ : EnvR ρ ρι ρ*) → ∀ p p* (a : Admits (lw E) p) (a′ : Admits (lw E′) p) (a* : Admits (lw* E) p*) (a*′ : Admits (lw* E′) p*)
      → ∀ {Sp Sp′} → Aligned (maps E) ρ Sp p p* → Aligned (maps E′) ρ Sp′ p p* → LinkedOn (maps E) ρ Sp p p* → LinkedOn (maps E′) ρ Sp′ p p* → ℕ → Pos → Set
CohAt n o F ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ al al′ lk lk′ N y =
  Same (Out.rel (F ρ uρ ρι ρ* uρ* E p p* a a* al lk)) (Out.rel (F ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) N y

-- THE MAP IS THE SUBSCRIPTIONS': a record's map and its late rows are
-- had from its subscriptions and its environment's maps, never from how
-- either is admitted.  A flatMap's lane is related at each cut from that cut's
-- row, so two cuts' records of one lane are two records, which only
-- this relates.
Coh : ∀ {Γ A} n (o : Obs Timeline Γ A) → Full n o → Set₁
Coh {Γ} n o F = ∀ (ρ : ℕ → All Tb.Listed Γ) uρ {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) uρ* (E E′ : EnvR ρ ρι ρ*) → EnvEq E E′
              → ∀ p p* (a : Admits (lw E) p) (a′ : Admits (lw E′) p) (a* : Admits (lw* E) p*) (a*′ : Admits (lw* E′) p*)
                  {Sp Sp′} (al : Aligned (maps E) ρ Sp p p*) (al′ : Aligned (maps E′) ρ Sp′ p p*) (lk : LinkedOn (maps E) ρ Sp p p*) (lk′ : LinkedOn (maps E′) ρ Sp′ p p*) N y
              → CohAt n o F ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ al al′ lk lk′ N y

-- A SUBTERM'S RECORD, FROM ITS LISTINGS' EQUATIONS: a relation of what the
-- subterm and its elaboration list, each opened one former deep.
out-at : ∀ {Γ Δ A n} {o : Obs Timeline Γ A} {ρ : ℕ → All Tb.Listed Γ} {uρ : ∀ N → UncutEnv (ρ N)} {ρι : Ren Γ Δ} {ρ* : ℕ → All Tb.Listed Δ}
           {uρ* : ∀ N → UncutEnv (ρ* N)} {Ψ : Maps Γ} {Sp} {D : DenOf ρ} {D* : DenOf ρ*} {p p* P Q}
       → Tab n o ρ p ≡ P → Tab* n ρι o ρ* p* ≡ Q → (R : Rel Sp P Q p p*) → Rest Ψ ρ R
       → SameBd (Rel.Bd R) (bdP n o ρ uρ (dbd D) p) → SameBd (Rel.Bd* R) (bd n (elab ρι o) ρ* uρ* (dbd D*) p*)
       → Out n o ρ uρ ρι ρ* uρ* Ψ Sp D D* p p*
out-at refl refl R r b b* = out R r b b*

-- Two records from one pair of equations map alike where their relations
-- do.
same-at : ∀ {Γ Δ A n} {o : Obs Timeline Γ A} {ρ : ℕ → All Tb.Listed Γ} {uρ uρ′ : ∀ N → UncutEnv (ρ N)} {ρι : Ren Γ Δ} {ρ* : ℕ → All Tb.Listed Δ}
            {uρ* uρ*′ : ∀ N → UncutEnv (ρ* N)} {Ψ Ψ′ : Maps Γ} {Sp Sp′} {D D′ : DenOf ρ} {D* D*′ : DenOf ρ*} {p p* P Q}
            (e : Tab n o ρ p ≡ P) (e* : Tab* n ρι o ρ* p* ≡ Q) {R : Rel Sp P Q p p*} {R′ : Rel Sp′ P Q p p*}
            {r : Rest Ψ ρ R} {r′ : Rest Ψ′ ρ R′} {b : SameBd (Rel.Bd R) (bdP n o ρ uρ (dbd D) p)} {b′ : SameBd (Rel.Bd R′) (bdP n o ρ uρ′ (dbd D′) p)}
            {b* : SameBd (Rel.Bd* R) (bd n (elab ρι o) ρ* uρ* (dbd D*) p*)} {b*′ : SameBd (Rel.Bd* R′) (bd n (elab ρι o) ρ* uρ*′ (dbd D*′) p*)} {N y}
        → Same R R′ N y
        → Same (Out.rel (out-at {uρ = uρ} {uρ* = uρ*} {D = D} {D*} e e* R r b b*)) (Out.rel (out-at {uρ = uρ′} {uρ* = uρ*′} {D = D′} {D*′} e e* R′ r′ b′ b*′)) N y
same-at refl refl s = s

-- And such a record maps as its relation does, both ways.
module _ {Γ Δ A n} {o : Obs Timeline Γ A} {ρ : ℕ → All Tb.Listed Γ} {uρ : ∀ N → UncutEnv (ρ N)} {ρι : Ren Γ Δ} {ρ* : ℕ → All Tb.Listed Δ}
         {uρ* : ∀ N → UncutEnv (ρ* N)} {Ψ : Maps Γ} {Sp} {D : DenOf ρ} {D* : DenOf ρ*} {p p* P Q} where
  same-out : (e : Tab n o ρ p ≡ P) (e* : Tab* n ρι o ρ* p* ≡ Q) → ∀ {R : Rel Sp P Q p p*} {r : Rest Ψ ρ R} {b b* N y}
           → Same (Out.rel (out-at {uρ = uρ} {uρ* = uρ*} {D = D} {D*} e e* R r b b*)) R N y
  same-out refl refl = same refl (λ nl → nl) (λ pl → pl)

  out-same : (e : Tab n o ρ p ≡ P) (e* : Tab* n ρι o ρ* p* ≡ Q) → ∀ {R : Rel Sp P Q p p*} {r : Rest Ψ ρ R} {b b* N y}
           → Same R (Out.rel (out-at {uρ = uρ} {uρ* = uρ*} {D = D} {D*} e e* R r b b*)) N y
  out-same refl refl = same refl (λ nl → nl) (λ pl → pl)

-- AN ELABORATED READER'S BOUNDARIES are its hot's and its scanned rows',
-- whatever else is in scope.
bd-read : ∀ {Δ X Y} n (i : AIE X ∈ Δ) (t : ℕ → Tb.Listed Y) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (t N ∷ ρ* N)) (B : ℕ → Pos → Tag → Set) (β : BdEnv Δ) p
        → bd n (reader (connected (there i))) (λ N → t N ∷ ρ* N) uρ* (B ∷ᵇ β) p ≡ bd n (reader (connected i)) ρ* (λ N → proj₂ (uρ* N)) β p
bd-read {X = X} n i t ρ* uρ* B β p =
  cong₂ (λ sc ofs → merge-bd {B = ⊤} p (λ N → TR (sc N)) (β i) (λ _ _ _ _ _ → ⊥)
                      (λ _ q → merge-bd {B = ⊤} q (λ N → TR (ofs (true ∷ false ∷ []) q N)) (λ _ _ _ → ⊥) (λ _ _ _ _ _ → ⊥) (λ _ _ _ _ _ → ⊥)))
    (scanned-wk (3 +_) n i t ρ* (joinStep {X}) (true , ([] , [])) p) (of-wk (3 +_) n i t ρ*)

-- A HOT'S READER LISTS ITS HOT WHATEVER ELSE IS IN SCOPE: its record
-- under one more elaborated binder, and that record's map its own.
opaque
  rd-wk : ∀ {Γ Δ X Y n} {i : X ∈ Γ} {ρ : ℕ → All Tb.Listed Γ} {uρ : ∀ N → UncutEnv (ρ N)} {ρι : Ren Γ Δ} {ρ* : ℕ → All Tb.Listed Δ} {t : ℕ → Tb.Listed Y}
            {uρ* : ∀ N → UncutEnv (t N ∷ ρ* N)} {Ψ : Maps Γ} {Sp} {D : DenOf ρ} {D* : DenOf ρ*} (h : HotD D* t) {p p*}
        → Out n (connected i) ρ uρ ρι ρ* (λ N → proj₂ (uρ* N)) Ψ Sp D D* p p*
        → Out n (connected i) ρ uρ (wk ρι) (λ N → t N ∷ ρ* N) uρ* Ψ Sp D (den-cons h) p p*
  rd-wk {X = X} {n = n} {i = i} {ρι = ρι} {ρ*} {t} {uρ*} {D* = D*} h {p* = p*} O =
    out-at refl (read-wk (3 +_) n (ρι (∈-map⁺ AIE i)) t ρ* (λ x → proj₁ (proj₂ x)) (λ x → proj₂ (proj₂ x)) (joinStep {X}) (true , ([] , [])) p*)
      (Out.rel O) (Out.rest O) (Out.bd-pin O)
      (subst (SameBd _) (sym (bd-read {X = X} n (ρι (∈-map⁺ AIE i)) t ρ* uρ* (hbd h) (dbd D*) p*)) (Out.bd-pin* O))

  rd-wk-same : ∀ {Γ Δ X Y n} {i : X ∈ Γ} {ρ : ℕ → All Tb.Listed Γ} {uρ : ∀ N → UncutEnv (ρ N)} {ρι : Ren Γ Δ} {ρ* : ℕ → All Tb.Listed Δ} {t : ℕ → Tb.Listed Y}
                 {uρ* : ∀ N → UncutEnv (t N ∷ ρ* N)} {Ψ Ψ′ : Maps Γ} {Sp Sp′} {D D′ : DenOf ρ} {D* D*′ : DenOf ρ*} (h : HotD D* t) (h′ : HotD D*′ t) {p p*}
               (O : Out n (connected i) ρ uρ ρι ρ* (λ N → proj₂ (uρ* N)) Ψ Sp D D* p p*) (O′ : Out n (connected i) ρ uρ ρι ρ* (λ N → proj₂ (uρ* N)) Ψ′ Sp′ D′ D*′ p p*) {N y}
             → Same (Out.rel O) (Out.rel O′) N y → Same (Out.rel (rd-wk {uρ* = uρ*} h O)) (Out.rel (rd-wk {uρ* = uρ*} h′ O′)) N y
  rd-wk-same {X = X} {n = n} {i = i} {ρι = ρι} {ρ*} {t} h h′ {p* = p*} O O′ s =
    same-at {o = connected i} {ρι = wk ρι} {ρ* = λ N → t N ∷ ρ* N} refl (read-wk (3 +_) n (ρι (∈-map⁺ AIE i)) t ρ* (λ x → proj₁ (proj₂ x)) (λ x → proj₂ (proj₂ x)) (joinStep {X}) (true , ([] , [])) p*) s

-- An elaborated binder no plain subterm reads changes no reader.
env-wk : ∀ {Γ Δ X} {ρ : ℕ → All Tb.Listed Γ} {ρι : Ren Γ Δ} {ρ* : ℕ → All Tb.Listed Δ} {t : ℕ → Tb.Listed X}
       → (env : EnvR ρ ρι ρ*) → HotD (lw* env) t → EnvR ρ (wk ρι) (λ N → t N ∷ ρ* N)
env-wk env h = envR (maps env) (lw env) (den-cons h) (λ i uρ uρ* n p p* a a* al lk →
  rd-wk h (hot env i uρ (λ N → proj₂ (uρ* N)) n p p* a (admits-wk h a*) al lk))
  (λ i uρ uρ* n p p* a a′ a* a*′ {Sp} {Sp′} al al′ lk lk′ N y → rd-wk-same h h _ _ (
     hot-coh env i uρ (λ N → proj₂ (uρ* N)) n p p* a a′ (admits-wk h a*) (admits-wk h a*′) {Sp} {Sp′} al al′ lk lk′ N y))
  (λ N i → unended env N i)
  (λ i N x → mv→ (hangs→ env i N x))
  (λ i N y → mv← (hangs← env i N y))
  where
    fa-wk : ∀ {N z z*} → FairAll (maps env) _ (lw env) (lw* env) N z z* → FairAll (maps env) _ (lw env) (den-cons h) N z z*
    fa-wk fa a a* al lk = fa a (admits-wk h a*) al lk

    to-wk : ∀ {N g g*} → HangTo (FairAll (maps env) _ (lw env) (lw* env) N) g g* → HangTo (FairAll (maps env) _ (lw env) (den-cons h) N) g g*
    to-wk plain-free     = plain-free
    to-wk (both-held fa) = both-held (fa-wk fa)

    from-wk : ∀ {N g g*} → HangFrom (FairAll (maps env) _ (lw env) (lw* env) N) g g* → HangFrom (FairAll (maps env) _ (lw env) (den-cons h) N) g g*
    from-wk elab-free      = elab-free
    from-wk (both-held fa) = both-held (fa-wk fa)

    mv→ : ∀ {N b g} {B* : Pos → Tag → Set}
        → (Σ Pos λ b* → Σ Tag λ g* → B* b* g* × FairAll (maps env) _ (lw env) (lw* env) N b b* × HangTo (FairAll (maps env) _ (lw env) (lw* env) N) g g*)
        → Σ Pos λ b* → Σ Tag λ g* → B* b* g* × FairAll (maps env) _ (lw env) (den-cons h) N b b* × HangTo (FairAll (maps env) _ (lw env) (den-cons h) N) g g*
    mv→ (b* , g* , y , fa , tg) = b* , g* , y , fa-wk fa , to-wk tg

    mv← : ∀ {N b* g*} {B : Pos → Tag → Set}
        → (Σ Pos λ b → Σ Tag λ g → B b g × FairAll (maps env) _ (lw env) (lw* env) N b b* × HangFrom (FairAll (maps env) _ (lw env) (lw* env) N) g g*)
        → Σ Pos λ b → Σ Tag λ g → B b g × FairAll (maps env) _ (lw env) (den-cons h) N b b* × HangFrom (FairAll (maps env) _ (lw env) (den-cons h) N) g g*
    mv← (b , g , x , fa , tg) = b , g , x , fa-wk fa , from-wk tg

-- Two environments whose hots map alike, weakened by two records of one
-- hot: their hots map alike.
env-wk-eq : ∀ {Γ Δ X} {ρ : ℕ → All Tb.Listed Γ} {ρι : Ren Γ Δ} {ρ* : ℕ → All Tb.Listed Δ} {t : ℕ → Tb.Listed X}
          → {E E′ : EnvR ρ ρι ρ*} (h : HotD (lw* E) t) (h′ : HotD (lw* E′) t) → EnvEq E E′ → EnvEq (env-wk E h) (env-wk E′ h′)
env-wk-eq {E = E} {E′} h h′ ee i uρ uρ* n p p* a a′ a* a*′ {Sp} {Sp′} al al′ lk lk′ N y =
  rd-wk-same h h′ _ _ (ee i uρ (λ N → proj₂ (uρ* N)) n p p* a a′ (admits-wk h a*) (admits-wk h′ a*′) {Sp} {Sp′} al al′ lk lk′ N y)
