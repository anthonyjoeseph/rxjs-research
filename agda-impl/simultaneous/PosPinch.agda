{-# OPTIONS --safe --guardedness #-}

-- A ROW CUT BY ITS CHILDREN: a pair ordered against each inner child of a
-- row, one in no lane, as its image is against the image's cuts the row
-- alike (`pinch`),
-- and lies in the image's lane where it lies in the row's
-- (`pinch-lane`).  The first child comes before all else under the row
-- and the last after, so what leads both bounds is the row's own.  And a
-- placement ordered from one subscription, seen from a row past it.
module simultaneous.PosPinch where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.Bool.Properties using (T-≡)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import denotation.EmissionSet using (_≺_; _≼_)
open import denotation.Events using (<ᵖ-part)
open import denotation.Laws.Modulus using (≺-absurd; ≺-ext; ≺-trans; ≺-irrefl; ≺→≼; ≼-or-≻; ≼-split; ≼-≺-≺; ≺-≼-≺; ≼-trans)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-snoc⁺; ⊑-≼; ⊕-assoc; ⊕-identityʳ; conv)
open import denotation.Position using (Pos; Label; ix; sub; last; shut; _⊕_)
open import simultaneous.HorizonCorr using (ix0-first)
open import simultaneous.PosDown using (Aside; as-sym; tw-as; two-off)
open import simultaneous.TablePos using (Lvl; Placed; Twin; Ahead; _⊕ˡ_; ⊕ˡ-⊕; ord-ext; twin-sym; twin-ext; other)
open import simultaneous.TakeCut using (inst-⊕)

-- A child in no lane.
data Inner : Label → Set where
  in-ix   : ∀ {i} → Inner (ix i)
  in-last : Inner last
  in-shut : ∀ {m r} → Inner (shut m r)

-- Past a position but under none of its inner children: before its last,
-- where it leads.
last-latest : ∀ {j z} → j ≺ z → j ⊑ z → (∀ {l} → Inner l → ¬ (j ⊕ [ l ]) ⊑ z) → z ≺ (j ⊕ [ last ])
last-latest {j} lt ([] , refl)          _  = ⊥-elim (≺-irrefl {j} (subst (j ≺_) (⊕-identityʳ j) lt))
last-latest {j} lt (ix _ ∷ ys , refl)   _  = Equivalence.from T-≡ (<ᵖ-part j ys [] refl)
last-latest {j} lt (sub _ ∷ ys , refl)  _  = Equivalence.from T-≡ (<ᵖ-part j ys [] refl)
last-latest {j} lt (last ∷ ys , refl)   nl = ⊥-elim (nl in-last (ys , sym (⊕-assoc j [ last ] ys)))
last-latest {j} lt (shut m r ∷ ys , refl) nl = ⊥-elim (nl in-shut (ys , sym (⊕-assoc j [ shut m r ] ys)))

-- Before a position's first child and not over it: before the position.
first-back : ∀ {j z} → z ≺ (j ⊕ [ ix 0 ]) → ¬ z ⊑ (j ⊕ [ ix 0 ]) → ¬ (j ⊕ [ ix 0 ]) ⊑ z → z ≺ j
first-back {j} {z} lt nz nj with ≼-or-≻ j z
... | inj₂ zj = zj
... | inj₁ jz with ≼-split {j} {z} jz
...   | inj₁ j≺z  = ⊥-elim (≺-absurd {z} {j ⊕ [ ix 0 ]} lt (ix0-first {j} {z} j≺z nj))
...   | inj₂ refl = ⊥-elim (nz (⊑-snoc⁺ j))

-- Each inner child of a row and of its image, ordered alike against a
-- pair.
Kids : Pos → Pos → Pos → Pos → Set
Kids y y* k k* = ∀ {l} → Inner l → Twin (y ⊕ [ l ]) (y* ⊕ [ l ]) k k*

-- Between a position's first child and its last: under it.
between : ∀ {j z} → (j ⊕ [ ix 0 ]) ≺ z → z ≺ (j ⊕ [ last ]) → j ⊑ z
between {j} {z} a b = conv {j} {j ⊕ [ ix 0 ]} {z} {j ⊕ [ last ]} (⊑-snoc⁺ j) (≺→≼ {j ⊕ [ ix 0 ]} {z} a) b (⊑-snoc⁺ j)

-- What lies past the image under it lies past the row under it, and
-- back.
pinch-over : ∀ {y y* k k*} → Kids y y* k k* → y* ≺ k* → y* ⊑ k* → y ⊑ k
pinch-over {y} {y*} {k} {k*} K lt le =
  let T₀ = K {ix 0} in-ix
      T₁ = K {last} in-last
      (o₁ , _) = twin-sym {y ⊕ [ last ]} {y* ⊕ [ last ]} {k} {k*} T₁
      (_ , _ , _ , _ , n₀* , _) = T₀
  in between {y} {k} (Equivalence.from (proj₁ T₀) (ix0-first {y*} {k*} lt n₀*)) (Equivalence.from o₁ (last-latest {y*} {k*} lt le (λ pl → proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (K pl))))))))

kids-sym : ∀ {y y* k k*} → Kids y y* k k* → Kids y* y k* k
kids-sym K pl = let (o , i , a , b , c , d) = K pl in mk⇔ (Equivalence.from o) (Equivalence.to o) , mk⇔ (Equivalence.from i) (Equivalence.to i) , c , d , a , b

-- A pair before a row, over neither it nor its image: so its image.
pinch-before : ∀ {y y* k k*} → Kids y y* k k* → k ≺ y → k* ≺ y*
pinch-before {y} {y*} {k} {k*} K lt =
  let T₀ = K {ix 0} in-ix
      (o , _) = twin-sym {y ⊕ [ ix 0 ]} {y* ⊕ [ ix 0 ]} {k} {k*} T₀
      (_ , _ , _ , _ , n* , m*) = T₀
  in first-back {y*} {k*} (Equivalence.to o (≺-trans {k} {y} {y ⊕ [ ix 0 ]} lt (≺-ext y []))) m* n*

-- SO THE PAIR CUTS THE ROW ALIKE.
pinch : ∀ {y y* k k*} → Kids y y* k k* → Lvl k k* y y*
pinch {y} {y*} {k} {k*} K =
  pinch-before {y} {y*} {k} {k*} K , pinch-before {y*} {y} {k*} {k} (kids-sym {y} {y*} {k} {k*} K)
  , mk⇔ (λ e → trans (sym (inst-⊕ y* [ ix 0 ])) (Equivalence.to i (trans (inst-⊕ y [ ix 0 ]) e)))
        (λ e → trans (sym (inst-⊕ y [ ix 0 ])) (Equivalence.from i (trans (inst-⊕ y* [ ix 0 ]) e)))
  , (λ u → m (⊑-trans u (⊑-snoc⁺ y))) , no*
  , (λ u → pinch-over {y} {y*} {k} {k*} K (past u) u)
  where
    T₀ = K {ix 0} in-ix
    i  = proj₁ (proj₂ T₀)
    m  = proj₁ (proj₂ (proj₂ (proj₂ T₀)))
    no* : ¬ k* ⊑ y*
    no* u = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ T₀)))) (⊑-trans u (⊑-snoc⁺ y*))
    past : y* ⊑ k* → y* ≺ k*
    past u with ≼-split {y*} {k*} (⊑-≼ u)
    ... | inj₁ lt   = lt
    ... | inj₂ refl = ⊥-elim (no* (⊑-refl y*))

-- AND LIES IN THE IMAGE'S LANE WHERE IT LIES IN THE ROW'S: under the
-- image, and under none of its inner children.
pinch-lane : ∀ {y y* k k* v ys} → Kids y y* k k* → k ≡ y ⊕ˡ (sub v ∷ ys) → Σ Pos λ v* → Σ (List Label) λ ys* → k* ≡ y* ⊕ˡ (sub v* ∷ ys*)
pinch-lane {y} {y*} {k} {k*} {v} {ys} K eq = under (pinch-over {y*} {y} {k*} {k} (kids-sym {y} {y*} {k} {k*} K) (subst (y ≺_) (sym e) (≺-ext y ys)) (sub v ∷ ys , e))
  where
    e = trans eq (⊕ˡ-⊕ y (sub v ∷ ys))
    off : ∀ {l zs} → Inner l → ¬ k* ≡ y* ⊕ (l ∷ zs)
    off {l} {zs} pl e* = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (K pl))))) (zs , trans e* (sym (⊕-assoc y* [ l ] zs)))
    under : y* ⊑ k* → Σ Pos λ v* → Σ (List Label) λ ys* → k* ≡ y* ⊕ˡ (sub v* ∷ ys*)
    under ([] , e*)          = ⊥-elim (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (K {ix 0} in-ix))))) (subst (_⊑ (y* ⊕ [ ix 0 ])) (sym (trans e* (⊕-identityʳ y*))) (⊑-snoc⁺ y*)))
    under (ix _ ∷ zs , e*)   = ⊥-elim (off in-ix e*)
    under (last ∷ zs , e*)   = ⊥-elim (off in-last e*)
    under (shut _ _ ∷ zs , e*) = ⊥-elim (off in-shut e*)
    under (sub v* ∷ zs , e*) = v* , zs , trans e* (sym (⊕ˡ-⊕ y* (sub v* ∷ zs)))

-- A child past every lane, against one in a lane.
lane-late : ∀ y y* {v v* ys ys* l} → (∀ q {w} → (q ⊕ [ sub w ]) ≺ (q ⊕ [ l ])) → (∀ {w} → ¬ l ≡ sub w) → (∀ {w} → ¬ sub w ≡ l)
          → Twin (y ⊕ [ l ]) (y* ⊕ [ l ]) (y ⊕ˡ (sub v ∷ ys)) (y* ⊕ˡ (sub v* ∷ ys*))
lane-late y y* {v} {v*} {ys} {ys*} {l} lt n m = twin-ext [] [] ys ys*
  ( mk⇔ (λ h → ⊥-elim (≺-absurd {y ⊕ [ l ]} {y ⊕ [ sub v ]} h (lt y))) (λ h → ⊥-elim (≺-absurd {y* ⊕ [ l ]} {y* ⊕ [ sub v* ]} h (lt y*))) , insts
  , two-off y n , two-off y m , two-off y* n , two-off y* m )
  where
    insts = mk⇔ (λ _ → trans (inst-⊕ y* _) (sym (inst-⊕ y* _))) (λ _ → trans (inst-⊕ y _) (sym (inst-⊕ y _)))

-- A subscription in a row's lane, against each inner child of it: the
-- lane past the numbered ones and before the last.
lane-kids : ∀ y y* {v v* ys ys*} → Kids y y* (y ⊕ˡ (sub v ∷ ys)) (y* ⊕ˡ (sub v* ∷ ys*))
lane-kids y y* {v} {v*} {ys} {ys*} (in-ix {i}) = twin-ext [] [] ys ys*
  ( mk⇔ (λ _ → lt y*) (λ _ → lt y) , insts
  , two-off y (λ ()) , two-off y (λ ()) , two-off y* (λ ()) , two-off y* (λ ()) )
  where
    lt : ∀ q {w} → (q ⊕ [ ix i ]) ≺ (q ⊕ [ sub w ])
    lt q = Equivalence.from T-≡ (<ᵖ-part q [] [] refl)
    insts = mk⇔ (λ _ → trans (inst-⊕ y* _) (sym (inst-⊕ y* _))) (λ _ → trans (inst-⊕ y _) (sym (inst-⊕ y _)))
lane-kids y y* {v} {v*} {ys} {ys*} in-last = lane-late y y* {v} {v*} {ys} {ys*} (λ q → Equivalence.from T-≡ (<ᵖ-part q [] [] refl)) (λ ()) (λ ())
lane-kids y y* {v} {v*} {ys} {ys*} in-shut = lane-late y y* {v} {v*} {ys} {ys*} (λ q → Equivalence.from T-≡ (<ᵖ-part q [] [] refl)) (λ ()) (λ ())

-- A subscription cutting a row alike and under neither: against each
-- child so.
apart-kids : ∀ {q q* y y*} → Lvl q q* y y* → ¬ y ⊑ q → Kids y y* q q*
apart-kids {q} {q*} {y} {y*} (to , from , i , nq , nq* , ov) ny {l} _ =
  twin-ext [ l ] [ l ] [] []
    (twin-sym {q} {q*} {y} {y*} (mk⇔ to from , mk⇔ (λ e → sym (Equivalence.to i (sym e))) (λ e → sym (Equivalence.from i (sym e))) , nq , ny , nq* , (λ u → ny (ov u))))

------------------------------------------------------------------------
-- Placed against a row's children

-- A placement ordered against each inner child of a row as its image is,
-- not under the row: against the row so, under neither.
KidsPut : Pos → Pos → Pos → Pos → Set
KidsPut y y* k l = ∀ {c} → Inner c → Aside k l (y ⊕ [ c ]) (y* ⊕ [ c ])

pinch-put : ∀ {y y* k l} → KidsPut y y* k l → ¬ y ⊑ k → Aside k l y y*
pinch-put {y} {y*} {k} {l} K ny = mk⇔ (λ h → side {l} {y*} n₀* m₀* (Equivalence.to o (up {k} {y} h))) (λ h → side {k} {y} n₀ m₀ (Equivalence.from o (up {l} {y*} h)))
  , (λ u → n₀ (⊑-trans u (⊑-snoc⁺ y))) , ny , nl* , ny*
  where
    o   = proj₁ (K in-ix)
    n₀  = proj₁ (proj₂ (K {ix 0} in-ix))
    m₀  = proj₁ (proj₂ (proj₂ (K {ix 0} in-ix)))
    n₀* = proj₁ (proj₂ (proj₂ (proj₂ (K {ix 0} in-ix))))
    m₀* = proj₂ (proj₂ (proj₂ (proj₂ (K {ix 0} in-ix))))
    up : ∀ {a b} → a ≺ b → a ≺ (b ⊕ [ ix 0 ])
    up {a} {b} h = ≺-trans {a} {b} {b ⊕ [ ix 0 ]} h (≺-ext b [])
    side : ∀ {a b} → ¬ a ⊑ (b ⊕ [ ix 0 ]) → ¬ (b ⊕ [ ix 0 ]) ⊑ a → a ≺ (b ⊕ [ ix 0 ]) → a ≺ b
    side {a} {b} n m h = first-back {b} {a} h n m
    nl* : ¬ l ⊑ y*
    nl* u = n₀* (⊑-trans u (⊑-snoc⁺ y*))
    -- between the image's first child and its last, so between the row's
    ny* : ¬ y* ⊑ l
    ny* u with ≼-split {y*} {l} (⊑-≼ u)
    ... | inj₂ refl = nl* (⊑-refl y*)
    ... | inj₁ lt   =
      let L = K {last} in-last
          b = Equivalence.from (proj₁ (as-sym {k} {l} {y ⊕ [ ix 0 ]} {y* ⊕ [ ix 0 ]} (K in-ix))) (ix0-first {y*} {l} lt m₀*)
          e = Equivalence.from (proj₁ L) (last-latest {y*} {l} lt u (λ pl → proj₂ (proj₂ (proj₂ (proj₂ (K pl))))))
      in ny (between {y} {k} b e)

-- ORDERED AGAINST ONE FROM EVERY CHILD, whatever the image's: so against
-- it, where the row does not lead it.
up-as : ∀ {y y* h h*} → (∀ c c* → Aside (y ⊕ [ c ]) (y* ⊕ [ c* ]) h h*) → ¬ y ⊑ h → Aside y y* h h*
up-as {y} {y*} {h} {h*} K ny = mk⇔ (λ lt → down {y*} {h*} (Equivalence.to o (ord-ext [ ix 0 ] [] ny lt))) (λ lt → down {y} {h} (Equivalence.from o (ord-ext [ ix 0 ] [] ny* lt)))
  , ny , (λ u → n (⊑-trans u (⊑-snoc⁺ y))) , ny* , (λ u → n* (⊑-trans u (⊑-snoc⁺ y*)))
  where
    o  = proj₁ (K (ix 0) (ix 0))
    n  = proj₁ (proj₂ (proj₂ (K (ix 0) (ix 0))))
    n* = proj₂ (proj₂ (proj₂ (proj₂ (K (ix 0) (ix 0)))))
    down : ∀ {a b} → (a ⊕ [ ix 0 ]) ≺ b → a ≺ b
    down {a} {b} = ≺-trans {a} {a ⊕ [ ix 0 ]} {b} (≺-ext a [])
    ny* : ¬ y* ⊑ h*
    ny* ([] , e)     = n* (subst (_⊑ (y* ⊕ [ ix 0 ])) (sym (trans e (⊕-identityʳ y*))) (⊑-snoc⁺ y*))
    ny* (c ∷ zs , e) = proj₁ (proj₂ (proj₂ (proj₂ (K (ix 0) c)))) (zs , trans e (sym (⊕-assoc y* [ c ] zs)))

up-tw : ∀ {y y* h h*} → (∀ c c* → Twin (y ⊕ [ c ]) (y* ⊕ [ c* ]) h h*) → ¬ y ⊑ h → Twin y y* h h*
up-tw {y} {y*} {h} {h*} K ny =
  let (o , r) = up-as {y} {y*} {h} {h*} (λ c c* → tw-as (K c c*)) ny
      i       = proj₁ (proj₂ (K (ix 0) (ix 0)))
  in o , mk⇔ (λ e → trans (sym (inst-⊕ y* [ ix 0 ])) (Equivalence.to i (trans (inst-⊕ y [ ix 0 ]) e)))
             (λ e → trans (sym (inst-⊕ y [ ix 0 ])) (Equivalence.from i (trans (inst-⊕ y* [ ix 0 ]) e))) , r

------------------------------------------------------------------------
-- Placements

-- A placement past a subscription, and its row: ahead of it.
pl-ahead : ∀ {q q* y l} → Placed q q* y l → q ≺ y → Ahead y l q q*
pl-ahead {q} {q*} {y} {l} (to , nq , nq* , _) lt =
  mk⇔ (λ h → ⊥-elim (≺-absurd {y} {q} h lt)) (λ h → ⊥-elim (≺-absurd {l} {q*} h (to lt)))
  , (λ u → ≺-irrefl {q*} (≺-≼-≺ {q*} {l} {q*} (to lt) (⊑-≼ u))) , nq* , nq

-- Ahead of a pair: placed by it.
ahead-pl : ∀ {y l k k*} → Ahead y l k k* → Placed k k* y l
ahead-pl {y} {l} {k} {k*} (o , nl , nk* , nk) =
  (λ h → other {l} {k*} nl (λ g → ≺-absurd {k} {y} h (Equivalence.from o g))) , nk , nk* , back
  where
    back : k* ≺ l → k ≺ y
    back h with ≼-or-≻ y k
    ... | inj₂ ky = ky
    ... | inj₁ yk with ≼-split {y} {k} yk
    ...   | inj₁ lt   = ⊥-elim (≺-absurd {k*} {l} h (Equivalence.to o lt))
    ...   | inj₂ refl = ⊥-elim (nk (⊑-refl y))

-- A placement no later than a subscription, seen from a row past it.
pl-past : ∀ {q q* y l k k*} → Placed q q* y l → y ≼ q → q ≼ k → q* ≼ k* → Placed k k* y l
pl-past {q} {q*} {y} {l} {k} {k*} (_ , nq , nq* , from) yq qk qk* =
  (λ h → ⊥-elim (no (≼-≺-≺ {q} {k} {y} qk h))) , (λ u → nk (≼-split {q} {y} (≼-trans {q} {k} {y} qk (⊑-≼ u))))
  , (λ u → nk* (≼-split {q*} {l} (≼-trans {q*} {k*} {l} qk* (⊑-≼ u)))) , (λ h → ⊥-elim (no (from (≼-≺-≺ {q*} {k*} {l} qk* h))))
  where
    no : ¬ q ≺ y
    no h = ≺-irrefl {q} (≺-≼-≺ {q} {y} {q} h yq)
    nk : ¬ (q ≺ y ⊎ q ≡ y)
    nk (inj₁ h)    = no h
    nk (inj₂ refl) = nq (⊑-refl q)
    nk* : ¬ (q* ≺ l ⊎ q* ≡ l)
    nk* (inj₁ h)    = no (from h)
    nk* (inj₂ refl) = nq* (⊑-refl q*)
