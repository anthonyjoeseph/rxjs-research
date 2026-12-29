{-# OPTIONS --safe --guardedness #-}

-- THE MERGE'S ROWS BY PART (`MergeHeld.Held`): which lane holds a row,
-- and where the merge's map puts an outer row.  A value's lane is the one
-- the merge lists for it (`valAtPos` and `holder` pick the last match
-- alike); a row of the outer, or a value's marker, lies in no lane, the
-- outer's own invariant forbidding a lane's world under another outer
-- row; two lanes share no row, their worlds apart.
module simultaneous.MergeHeld where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe as M
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_; does; yes; no)
open import Relation.Nullary.Decidable using (dec-true)

open import Tree using (Obs; FlatOp; mergeᶠ)
open import denotation.Position using (Pos; Label; _∙_; _≟ᵖ_; ix; last; sub; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Ev; Unpinned; out; skip; end; pin; _≺_; EmissionSet)
open import denotation.Laws.Worlds.Leaves using (out-inj)
open import denotation.Up using (up; up-⊕)
open import denotation.Laws.Worlds using (InvAt; inW; _⊑_; ⊑-refl; plain-ix; ⊕-injˡ; ⊕-injʳ; w-up; flat-under)
open import denotation.Laws.JoinInv using (module Kids; ix10)
open import quickcheck.Tabled using (Table; Row)
open import quickcheck.Tabled.Exact.Base using (≟-true; any⁻; any⁺)
open import simultaneous.TableKit using (TR)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TablePos using (_⊕ˡ_; inst-ˡ; Ren)
open import simultaneous.TableDen using (Admits; tab-at; tab-func; admits-row)
open import simultaneous.TableEnv using (EnvR; lw; lw*)
open import simultaneous.TableFlat using (module Flat; module TabRows; lastWith)
open import simultaneous.Budget using (Tab)

-- The last pick satisfies its test, is there when a member does, is
-- absent when none does; read through a map, and alike for tests alike
-- on the members.
lastWith-h : ∀ {ℓ} {X : Set ℓ} h (xs : List X) {x} → lastWith h xs ≡ just x → h x ≡ true
lastWith-h h (x ∷ xs) e with lastWith h xs in eq
lastWith-h h (x ∷ xs) refl | just x′ = lastWith-h h xs eq
... | nothing with h x in hx
lastWith-h h (x ∷ xs) refl | nothing | true = hx

lastWith-some : ∀ {ℓ} {X : Set ℓ} h (xs : List X) {x} → x ∈ xs → h x ≡ true → Σ X λ x′ → lastWith h xs ≡ just x′
lastWith-some h (y ∷ xs) m hx with lastWith h xs in eq
... | just x′ = x′ , refl
lastWith-some h (y ∷ xs) (here refl) hx | nothing rewrite hx = _ , refl
lastWith-some h (y ∷ xs) (there m) hx | nothing = ⊥-elim (nj (trans (sym eq) (proj₂ (lastWith-some h xs m hx))))
  where
    nj : ∀ {ℓ} {X : Set ℓ} {x : X} → nothing ≡ just x → ⊥
    nj ()

lastWith-none : ∀ {ℓ} {X : Set ℓ} h (xs : List X) → (∀ {x} → x ∈ xs → h x ≡ false) → lastWith h xs ≡ nothing
lastWith-none h []       _  = refl
lastWith-none h (x ∷ xs) hf rewrite lastWith-none h xs (λ m → hf (there m)) | hf (here refl) = refl

lastWith-map : ∀ {a b} {X : Set a} {Y : Set b} (h : Y → Bool) (g : X → Y) xs
             → lastWith h (L.map g xs) ≡ M.map g (lastWith (λ x → h (g x)) xs)
lastWith-map h g []       = refl
lastWith-map h g (x ∷ xs) with lastWith h (L.map g xs) | lastWith (λ x → h (g x)) xs | lastWith-map h g xs
... | just _  | just _  | e  = e
... | just _  | nothing | ()
... | nothing | just _  | ()
... | nothing | nothing | _ with h (g x)
...   | true  = refl
...   | false = refl

lastWith-cong : ∀ {ℓ} {X : Set ℓ} (h h′ : X → Bool) (xs : List X) → (∀ {x} → x ∈ xs → h x ≡ h′ x) → lastWith h xs ≡ lastWith h′ xs
lastWith-cong h h′ []       _  = refl
lastWith-cong h h′ (x ∷ xs) hh with lastWith h xs | lastWith h′ xs | lastWith-cong h h′ xs (λ m → hh (there m))
... | just _  | _ | refl = refl
... | nothing | _ | refl rewrite hh (here refl) = refl

-- A conditional on a known test.
if-t : ∀ {ℓ} {X : Set ℓ} {b} {x y : X} → b ≡ true → (if b then x else y) ≡ x
if-t refl = refl

if-f : ∀ {ℓ} {X : Set ℓ} {b} {x y : X} → b ≡ false → (if b then x else y) ≡ y
if-f refl = refl

false-if : ∀ {b} → (b ≡ true → ⊥) → b ≡ false
false-if {false} _ = refl
false-if {true}  h = ⊥-elim (h refl)

-- A table holds a row at a position exactly when it lists one there.
rowAt-I : ∀ {X : Set} (m : Table X) {y e} → TR m y e → TabRows.rowAt m y ≡ true
rowAt-I Lx {y} r = any⁺ {p = λ r′ → does (proj₁ r′ ≟ᵖ y)} r (dec-true (y ≟ᵖ y) refl)

rowAt-E : ∀ {X : Set} (m : Table X) {y} → TabRows.rowAt m y ≡ true → Σ (Ev X) (TR m y)
rowAt-E Lx {y} h with any⁻ {p = λ r′ → does (proj₁ r′ ≟ᵖ y)} {Lx} h
... | (k , e) , m , hk with ≟-true {k} {y} hk
...   | refl = e , m

-- A position lies under its parent.
up-⊑ : ∀ k → up k ⊑ k
up-⊑ (i ∙ ys) = go ys
  where
    cons : Label → Pos → Pos
    cons y (j ∙ ps) = j ∙ (y ∷ ps)
    go : ∀ ys → up (i ∙ ys) ⊑ (i ∙ ys)
    go []           = ⊑-refl (i ∙ [])
    go (y ∷ [])     = [ y ] , refl
    go (y ∷ z ∷ zs) = proj₁ (go (z ∷ zs)) , cong (cons y) (proj₂ (go (z ∷ zs)))


module MergeHeld {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad* public

  -- The share's reader and the lanes' flatMap begin in one instant.
  ic₁ : instantOf c₁ ≡ instantOf sp*
  ic₁ = trans (inst-⊕ c₂ [ ix 1 ]) (trans (inst-⊕ c₃ [ ix 0 ]) (trans (inst-⊕ (p* ⊕ [ ix 0 ]) [ ix 0 ]) (trans (inst-⊕ p* [ ix 0 ])
          (sym (inst-ˡ p* (ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []))))))

  private
    -- The source's laws, and a value's lane's.
    module IO = InvAt (tab-at n s (lw env) ad)
    module K = Kids (proj₁ ad) (tab-at n s (lw env) ad)
    module IL (v : ValAt) = InvAt (tab-at n (f (ValAt.a v)) (lw env) (admits-row n s (lw env) ad (ValAt.row v)))

  -- A value of the source among the listed ones.
  valsIn-∋ : ∀ (rs : List (Row A)) {q a} → (q , out a) ∈ rs
           → Σ (Σ Pos λ q′ → Σ A λ a′ → (q′ , out a′) ∈ rs) λ t → t ∈ valsIn rs × proj₁ t ≡ q
  valsIn-∋ ((q , out a) ∷ rs) (here refl) = _ , here refl , refl
  valsIn-∋ ((_ , skip) ∷ rs) (here ())
  valsIn-∋ ((_ , end) ∷ rs) (here ())
  valsIn-∋ ((_ , pin _) ∷ rs) (here ())
  valsIn-∋ ((_ , out _) ∷ rs) (there m) = let (t , t∈ , e) = valsIn-∋ rs m in shiftV t , there (∈-map⁺ shiftV t∈) , e
  valsIn-∋ ((_ , skip) ∷ rs) (there m) = let (t , t∈ , e) = valsIn-∋ rs m in shiftV t , ∈-map⁺ shiftV t∈ , e
  valsIn-∋ ((_ , end) ∷ rs) (there m) = let (t , t∈ , e) = valsIn-∋ rs m in shiftV t , ∈-map⁺ shiftV t∈ , e
  valsIn-∋ ((_ , pin _) ∷ rs) (there m) = let (t , t∈ , e) = valsIn-∋ rs m in shiftV t , ∈-map⁺ shiftV t∈ , e

  vals-∋ : ∀ {q a} → TR S q (out a) → Σ ValAt λ v → v ∈ valsAt × ValAt.q v ≡ q
  vals-∋ x = let (t , t∈ , e) = valsIn-∋ S x in toVal t , ∈-map⁺ toVal t∈ , e

  -- The source's value at a row is the one it lists last there.
  pick : ∀ {q a} → TR S q (out a) → Σ ValAt λ v → valAtPos q ≡ just v
  pick {q} xo = let (v , v∈ , vq) = vals-∋ xo in lastWith-some (λ v′ → does (ValAt.q v′ ≟ᵖ q)) valsAt v∈ (dec-true (ValAt.q v ≟ᵖ q) vq)

  mg-valAt : ∀ {q a} → TR S q (out a) → Σ (TR S q (out a)) λ x′ → valAtPos q ≡ just (valAt q a x′)
  mg-valAt {q} {a} xo = go (pick xo)
    where
      go : Σ ValAt (λ v → valAtPos q ≡ just v) → Σ (TR S q (out a)) λ x′ → valAtPos q ≡ just (valAt q a x′)
      go (valAt q′ a′ r , e) with ≟-true {q′} {q} (lastWith-h (λ v′ → does (ValAt.q v′ ≟ᵖ q)) valsAt e)
      ... | refl with tab-func n s (lw env) ad r xo
      ...   | refl = r , e

  -- No lane's row lies at or above an outer row.
  under-outer : ∀ {k e₀} → TR S k e₀ → (v : ValAt) → ∀ {c e} → TR (Tab n (f (ValAt.a v)) ρ (ValAt.q v ⊕ [ ix 1 ])) c e → c ⊑ k → ⊥
  under-outer x v y le = IO.under (ValAt.row v) x plain-ix (inW (IL.world v y)) le

  -- A value's marker lies in no lane.
  under-mark : ∀ {q a} → TR S q (out a) → (v : ValAt) → ∀ {e} → TR (Tab n (f (ValAt.a v)) ρ (ValAt.q v ⊕ [ ix 1 ])) (q ⊕ [ ix 0 ]) e → ⊥
  under-mark {q} xo v y with w-up {x = q} {l = ix 0} plain-ix (inW (IL.world v y))
  ... | inj₁ eq = ix10 (⊕-injʳ (ValAt.q v) q eq)
  ... | inj₂ w  = IO.under (ValAt.row v) xo plain-ix w (⊑-refl q)

  module Held (Os : Src) (Ls : Lanes) where
    open Parts Os Ls public

    -- The lane a value runs, whichever joiner runs it.
    RC : ∀ {q a} → TR S q (out a) → LaneRec
    RC {q} {a} xo = valRec (valAt q a (proj₁ (mg-valAt xo)))

    -- A JOINER'S TABLE OVER ITS LANES, whatever lanes it lists: no lane
    -- holds an outer row or a value's marker, or ends just above one, and
    -- a row a value's lane holds (`RT`) is held by that lane.  The outer's
    -- map follows from the first two.
    module By (op : FlatOp) (Lns : List LaneRec) (RC′ : ∀ {q a} → TR S q (out a) → LaneRec)
      (RT : ∀ {q a} → TR S q (out a) → EmissionSet B)
      (lns-unheld : ∀ {k e} → TR S k e → holder Lns k ≡ nothing)
      (lns-mark-unheld : ∀ {q a} → TR S q (out a) → holder Lns (q ⊕ [ ix 0 ]) ≡ nothing)
      (lns-end-above : ∀ {k e} → TR S k e → Tabs.ends-above op Lns k Lns ≡ nothing)
      (lns-mark-above : ∀ {q a} → TR S q (out a) → Tabs.ends-above op Lns (q ⊕ [ ix 0 ]) Lns ≡ nothing)
      (lns-holder : ∀ {q a k e} (xo : TR S q (out a)) → RT xo k e → LaneRec.st (RC′ xo) ≺ k
                  → holder Lns k ≡ just (RC′ xo)) where
      open Tabs op Lns public

      mg-unheld : ∀ {k e} → TR S k e → holder Lns k ≡ nothing
      mg-unheld = lns-unheld

      mg-mark-unheld : ∀ {q a} → TR S q (out a) → holder Lns (q ⊕ [ ix 0 ]) ≡ nothing
      mg-mark-unheld = lns-mark-unheld

      src-end-above : ∀ {k e} → TR S k e → ends-above k Lns ≡ nothing
      src-end-above = lns-end-above

      mark-end-above : ∀ {q a} → TR S q (out a) → ends-above (q ⊕ [ ix 0 ]) Lns ≡ nothing
      mark-end-above = lns-mark-above

      mg-holder : ∀ {q a k e} (xo : TR S q (out a)) → RT xo k e → LaneRec.st (RC′ xo) ≺ k
                → holder Lns k ≡ just (RC′ xo)
      mg-holder = lns-holder

      -- An outer row's image: the source's, read through the shared hot.
      mg-φ-src : ∀ {k e} → TR S k e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → φ′ k ≡ srcφ k
      mg-φ-src {k} x ne _ =
        trans (cong₂ (rowφ k) (mg-unheld x) (src-end-above x))
          (if-f (false-if λ h →
            let (v , _ , hv) = any⁻ {p = λ v′ → does ((ValAt.q v′ ⊕ [ ix 0 ]) ≟ᵖ k)} {valsAt} h
            in flat-under (tab-at n s (lw env) ad) (ValAt.row v) x (subst ((ValAt.q v ⊕ [ ix 0 ]) ⊑_) (≟-true hv) (⊑-refl _))))

      -- A value's marker's: its elaborated value's marker.
      mg-φ-mark : ∀ {q a} → TR S q (out a) → φ′ (q ⊕ [ ix 0 ]) ≡ val* q ⊕ [ ix 0 ]
      mg-φ-mark {q} xo =
        trans (cong₂ (rowφ (q ⊕ [ ix 0 ])) (mg-mark-unheld xo) (mark-end-above xo))
          (trans (if-t (let (v , v∈ , vq) = vals-∋ xo in
                        any⁺ {p = λ v′ → does ((ValAt.q v′ ⊕ [ ix 0 ]) ≟ᵖ (q ⊕ [ ix 0 ]))} v∈
                          (dec-true ((ValAt.q v ⊕ [ ix 0 ]) ≟ᵖ (q ⊕ [ ix 0 ])) (cong (_⊕ [ ix 0 ]) vq))))
                 (cong (λ z → val* z ⊕ [ ix 0 ]) (up-⊕ q (ix 0))))

    ----------------------------------------------------------------------
    -- THE MERGE'S LANES: each value's, subscribed under its row.
    Lns : List LaneRec
    Lns = L.map valRec valsAt

    private
      endsAbove : Pos → List LaneRec → Maybe LaneRec
      endsAbove = Tabs.ends-above (mergeᶠ nothing) Lns

    -- A position no lane holds a row at.
    unheld : ∀ {y} → (∀ (v : ValAt) {e} → TR (Tab n (f (ValAt.a v)) ρ (ValAt.q v ⊕ [ ix 1 ])) y e → ⊥) → holder Lns y ≡ nothing
    unheld {y} none = trans (lastWith-map (λ R → rowAt (LaneRec.tab R) y) valRec valsAt)
                        (cong (M.map valRec) (lastWith-none _ valsAt λ {v} _ → false-if λ h → none v (proj₂ (rowAt-E _ h))))

    -- A position no lane ends just above.
    no-end-above : ∀ {y} → (∀ (v : ValAt) → TR (Tab n (f (ValAt.a v)) ρ (ValAt.q v ⊕ [ ix 1 ])) (up y) end → ⊥) → endsAbove y Lns ≡ nothing
    no-end-above {y} none = trans (lastWith-map (λ R → endAt (LaneRec.tab R) (up y)) valRec valsAt)
                         (cong (M.map valRec) (lastWith-none _ valsAt λ {v} _ → false-if λ h → none v (endAt-E _ h)))

    merge-unheld : ∀ {k e} → TR S k e → holder Lns k ≡ nothing
    merge-unheld {k} x = unheld λ v y → under-outer x v y (⊑-refl k)

    merge-mark-unheld : ∀ {q a} → TR S q (out a) → holder Lns (q ⊕ [ ix 0 ]) ≡ nothing
    merge-mark-unheld xo = unheld λ v y → under-mark xo v y

    -- The one lane holding a lane's row: its value's.
    held-by : ∀ {q a k e} → TR S q (out a) → TR (Tab n (f a) ρ (q ⊕ [ ix 1 ])) k e
            → ∀ {v} → v ∈ valsAt → rowAt (LaneRec.tab (valRec v)) k ≡ does (ValAt.q v ≟ᵖ q)
    held-by {q} {a} {k} xo y {valAt q′ a′ r} _ with q′ ≟ᵖ q
    ... | yes refl = rowAt-I (Tab n (f a′) ρ (q ⊕ [ ix 1 ])) (subst (λ v → TR (Tab n (f v) ρ (q ⊕ [ ix 1 ])) k _) (out-inj (tab-func n s (lw env) ad xo r)) y)
    held-by {q} {a} {k} xo y {valAt q′ a′ r} _ | no ne =
      false-if λ h → K.kids r xo plain-ix plain-ix (λ eq → ne (⊕-injˡ q′ q eq))
                       (inW (IL.world (valAt q′ a′ r) (proj₂ (rowAt-E (Tab n (f a′) ρ (q′ ⊕ [ ix 1 ])) h))))
                       (inW (IL.world (valAt q a xo) y))

    merge-holder : ∀ {q a k e} (xo : TR S q (out a)) → TR (Tab n (f a) ρ (q ⊕ [ ix 1 ])) k e → (q ⊕ [ ix 1 ]) ≺ k
              → holder Lns k ≡ just (valRec (valAt q a (proj₁ (mg-valAt xo))))
    merge-holder {q} {a} {k} xo y _ =
      trans (lastWith-map (λ R → rowAt (LaneRec.tab R) k) valRec valsAt)
        (trans (cong (M.map valRec) (lastWith-cong (λ v → rowAt (LaneRec.tab (valRec v)) k) (λ v → does (ValAt.q v ≟ᵖ q)) valsAt (held-by xo y)))
          (cong (M.map valRec) (proj₂ (mg-valAt xo))))

    -- No lane ends just above an outer row, or a value's marker.
    merge-end-above : ∀ {k e} → TR S k e → endsAbove k Lns ≡ nothing
    merge-end-above {k} x = no-end-above λ v y → under-outer x v y (up-⊑ k)

    merge-mark-above : ∀ {q a} → TR S q (out a) → endsAbove (q ⊕ [ ix 0 ]) Lns ≡ nothing
    merge-mark-above {q} xo = no-end-above λ v y → under-outer xo v y (subst (_⊑ q) (sym (up-⊕ q (ix 0))) (⊑-refl q))
