{-# OPTIONS --safe --guardedness #-}

-- THE MERGE'S ROWS BY PART (`MergeHeld.Held`): which lane holds a row,
-- and where the merge's map puts an outer row.  A value's lane is the one
-- the merge lists for it (`valAtPos` and `holder` pick the last match
-- alike); a row of the outer, or a value's marker, lies in no lane, the
-- outer's own invariant forbidding a lane's world under another outer
-- row; two lanes share no row, their worlds apart.
module sobs.proof.flatMap.MergeHeld where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe as M
open import Data.Nat using (ℕ)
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
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (Row; rows)
open import quickcheck.Tabled.Exact.Base using (≟-true; any⁻; any⁺)
open import library.Listing using (UncutEnv)
open import library.TableKit using (TR)
open import library.Readings using (instantOf; inst-⊕)
open import library.TablePos using (_⊕ˡ_; inst-ˡ; Tab)
open import sobs.proof.common.ElabTab using (Ren; FlatE)
open import library.TableDen using (Admits; tab-at; tab-func; admits-at; admits-row; HotsLive)
open import sobs.proof.common.TableEnv using (EnvR; maps; lw; lw*)
open import library.OkAt using (OkAt; okAt)
open import sobs.proof.flatMap.TableFlat using (module Flat; module TabRows; lastWith)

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
rowAt-I : ∀ {X : Set} (m : Maybe (Tb.Listed X)) {y e} → TR m y e → TabRows.rowAt m y ≡ true
rowAt-I nothing   (_ , () , _)
rowAt-I (just Lx) {y} (_ , refl , r) = any⁺ {p = λ r′ → does (proj₁ r′ ≟ᵖ y)} r (dec-true (y ≟ᵖ y) refl)

rowAt-E : ∀ {X : Set} (m : Maybe (Tb.Listed X)) {y} → TabRows.rowAt m y ≡ true → Σ (Ev X) (TR m y)
rowAt-E nothing ()
rowAt-E (just Lx) {y} h with any⁻ {p = λ r′ → does (proj₁ r′ ≟ᵖ y)} {rows Lx} h
... | (k , e) , m , hk with ≟-true {k} {y} hk
...   | refl = e , Lx , refl , m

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
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ℓ : FlatE Δ A B) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* public

  -- The share's reader and the lanes' flatMap begin in one instant.
  ic₁ : instantOf c₁ ≡ instantOf sp*
  ic₁ = trans (inst-⊕ (c₃ ⊕ [ ix 1 ]) [ ix 1 ]) (trans (inst-⊕ c₃ [ ix 1 ]) (trans (inst-⊕ (p* ⊕ [ ix 0 ]) [ ix 0 ]) (trans (inst-⊕ p* [ ix 0 ])
          (sym (inst-ˡ p* (ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []))))))

  private
    -- The source's laws at a cut, and a value's lane's.
    module IO (N : ℕ) = InvAt (tab-at n s uρ (lw env) ad N)
    module K (N : ℕ) = Kids (admits-at (lw env) ad N) (tab-at n s uρ (lw env) ad N)
    module IL (N : ℕ) (v : ValAt N) = InvAt (tab-at n (f (ValAt.a v)) uρ (lw env) (admits-row n s uρ (lw env) ad (ValAt.row v)) N)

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

  vals-∋′ : ∀ N m (eq : S N ≡ m) {q a} → TR m q (out a) → Σ (ValAt N) λ v → v ∈ valsOf N m eq × ValAt.q v ≡ q
  vals-∋′ N nothing   eq (_ , () , _)
  vals-∋′ N (just Lo) eq (_ , refl , r) = let (t , t∈ , e) = valsIn-∋ (rows Lo) r in toVal eq t , ∈-map⁺ (toVal eq) t∈ , e

  vals-∋ : ∀ N {q a} → TR (S N) q (out a) → Σ (ValAt N) λ v → v ∈ valsAt N × ValAt.q v ≡ q
  vals-∋ N x = vals-∋′ N (S N) refl x

  -- A value lies where the source has one, and only there.
  mg-is-val : ∀ N {q a} → TR (S N) q (out a) → isVal N q ≡ true
  mg-is-val N {q} xo = let (v , v∈ , vq) = vals-∋ N xo in any⁺ {p = λ v′ → does (ValAt.q v′ ≟ᵖ q)} v∈ (dec-true (ValAt.q v ≟ᵖ q) vq)

  mg-not-val : ∀ N {k e} → TR (S N) k e → (∀ {a} → ¬ e ≡ out a) → isVal N k ≡ false
  mg-not-val N {k} x ne = false-if λ h →
    let (v , _ , hv) = any⁻ {p = λ v′ → does (ValAt.q v′ ≟ᵖ k)} {valsAt N} h
    in ne (sym (tab-func n s uρ (lw env) ad (subst (λ z → TR (S N) z (out (ValAt.a v))) (≟-true hv) (ValAt.row v)) x))

  -- The source's value at a row is the one it lists last there.
  pick : ∀ N {q a} → TR (S N) q (out a) → Σ (ValAt N) λ v → valAtPos N q ≡ just v
  pick N {q} xo = let (v , v∈ , vq) = vals-∋ N xo in lastWith-some (λ v′ → does (ValAt.q v′ ≟ᵖ q)) (valsAt N) v∈ (dec-true (ValAt.q v ≟ᵖ q) vq)

  mg-valAt : ∀ N {q a} → TR (S N) q (out a) → Σ (TR (S N) q (out a)) λ x′ → valAtPos N q ≡ just (valAt q a x′)
  mg-valAt N {q} {a} xo = go (pick N xo)
    where
      go : Σ (ValAt N) (λ v → valAtPos N q ≡ just v) → Σ (TR (S N) q (out a)) λ x′ → valAtPos N q ≡ just (valAt q a x′)
      go (valAt q′ a′ r , e) with ≟-true {q′} {q} (lastWith-h (λ v′ → does (ValAt.q v′ ≟ᵖ q)) (valsAt N) e)
      ... | refl with tab-func n s uρ (lw env) ad r xo
      ...   | refl = r , e

  -- No lane's row lies at or above an outer row.
  under-outer : ∀ N {k e₀} → TR (S N) k e₀ → (v : ValAt N) → ∀ {c e} → TR (Tab n (f (ValAt.a v)) ρ (ValAt.q v ⊕ [ ix 1 ]) N) c e → c ⊑ k → ⊥
  under-outer N x v y le = IO.under N (ValAt.row v) x plain-ix (inW (IL.world N v y)) le

  -- A value's marker lies in no lane.
  under-mark : ∀ N {q a} → TR (S N) q (out a) → (v : ValAt N) → ∀ {e} → TR (Tab n (f (ValAt.a v)) ρ (ValAt.q v ⊕ [ ix 1 ]) N) (q ⊕ [ ix 0 ]) e → ⊥
  under-mark N {q} xo v y with w-up {x = q} {l = ix 0} plain-ix (inW (IL.world N v y))
  ... | inj₁ eq = ix10 (⊕-injʳ (ValAt.q v) q eq)
  ... | inj₂ w  = IO.under N (ValAt.row v) xo plain-ix w (⊑-refl q)

  module Held {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (lv : ∀ N ⦃ _ : OkAt Sp N ⦄ → HotsLive (maps env) N) where
    open Parts Os Ls Lc lv public

    -- The lane a value runs, whichever joiner runs it.
    RC : ∀ N {q a} → TR (S N) q (out a) → LaneRec N
    RC N {q} {a} xo = valRec N (valAt q a (proj₁ (mg-valAt N xo)))

    -- A value's lane is related where the source is.
    rc-ok : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : TR (S N) q (out a)) → OkAt (LaneRec.Sl (RC N xo)) N
    rc-ok N xo = LaneRec.ok (RC N xo)

    -- And at a shallower cut showing the same value's lane.
    rc-ok< : ∀ {N N′} ⦃ _ : OkAt Sp N ⦄ {q a a′} (xo′ : TR (S N′) q (out a′)) → TR (S N) q (out a) → st* N q ≡ st* N′ q → OkAt (LaneRec.Sl (RC N′ xo′)) N
    rc-ok< ⦃ o ⦄ {a = a} xo′ xo eq = okAt (o , (a , xo) , eq)

    -- A JOINER'S TABLE OVER ITS LANES, whatever lanes it lists: no lane
    -- holds an outer row or a value's marker, or ends just above one, and
    -- a row a value's lane holds (`RT`) is held by that lane.  The outer's
    -- map follows from the first two.
    module By (op : FlatOp) (Lns : ∀ N → List (LaneRec N)) (RC′ : ∀ N {q a} → TR (S N) q (out a) → LaneRec N)
      (RT : ∀ N {q a} → TR (S N) q (out a) → EmissionSet B)
      (lns-unheld : ∀ N {k e} → TR (S N) k e → holder (Lns N) k ≡ nothing)
      (lns-mark-unheld : ∀ N {q a} → TR (S N) q (out a) → holder (Lns N) (q ⊕ [ ix 0 ]) ≡ nothing)
      (lns-end-above : ∀ N {k e} → TR (S N) k e → Tabs.ends-above op Lns k (Lns N) ≡ nothing)
      (lns-mark-above : ∀ N {q a} → TR (S N) q (out a) → Tabs.ends-above op Lns (q ⊕ [ ix 0 ]) (Lns N) ≡ nothing)
      (lns-holder : ∀ N {q a k e} (xo : TR (S N) q (out a)) → RT N xo k e → LaneRec.st (RC′ N xo) ≺ k
                  → holder (Lns N) k ≡ just (RC′ N xo)) where
      open Tabs op Lns public

      mg-unheld : ∀ N {k e} → TR (S N) k e → holder (Lns N) k ≡ nothing
      mg-unheld = lns-unheld

      mg-mark-unheld : ∀ N {q a} → TR (S N) q (out a) → holder (Lns N) (q ⊕ [ ix 0 ]) ≡ nothing
      mg-mark-unheld = lns-mark-unheld

      src-end-above : ∀ N {k e} → TR (S N) k e → ends-above k (Lns N) ≡ nothing
      src-end-above = lns-end-above

      mark-end-above : ∀ N {q a} → TR (S N) q (out a) → ends-above (q ⊕ [ ix 0 ]) (Lns N) ≡ nothing
      mark-end-above = lns-mark-above

      mg-holder : ∀ N {q a k e} (xo : TR (S N) q (out a)) → RT N xo k e → LaneRec.st (RC′ N xo) ≺ k
                → holder (Lns N) k ≡ just (RC′ N xo)
      mg-holder = lns-holder

      -- An outer row's image: the source's, read through the shared hot.
      mg-φ-src : ∀ N {k e} → TR (S N) k e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → φ′ N k ≡ srcφ N k
      mg-φ-src N {k} x ne _ =
        trans (cong₂ (rowφ N k) (mg-unheld N x) (src-end-above N x))
          (if-f (false-if λ h →
            let (v , _ , hv) = any⁻ {p = λ v′ → does ((ValAt.q v′ ⊕ [ ix 0 ]) ≟ᵖ k)} {valsAt N} h
            in flat-under (tab-at n s uρ (lw env) ad N) (ValAt.row v) x (subst ((ValAt.q v ⊕ [ ix 0 ]) ⊑_) (≟-true hv) (⊑-refl _))))

      -- A value's marker's: its elaborated value's marker.
      mg-φ-mark : ∀ N {q a} → TR (S N) q (out a) → φ′ N (q ⊕ [ ix 0 ]) ≡ val* N q ⊕ [ ix 0 ]
      mg-φ-mark N {q} xo =
        trans (cong₂ (rowφ N (q ⊕ [ ix 0 ])) (mg-mark-unheld N xo) (mark-end-above N xo))
          (trans (if-t (let (v , v∈ , vq) = vals-∋ N xo in
                        any⁺ {p = λ v′ → does ((ValAt.q v′ ⊕ [ ix 0 ]) ≟ᵖ (q ⊕ [ ix 0 ]))} v∈
                          (dec-true ((ValAt.q v ⊕ [ ix 0 ]) ≟ᵖ (q ⊕ [ ix 0 ])) (cong (_⊕ [ ix 0 ]) vq))))
                 (cong (λ z → val* N z ⊕ [ ix 0 ]) (up-⊕ q (ix 0))))

    ----------------------------------------------------------------------
    -- THE MERGE'S LANES: each value's, subscribed under its row.
    Lns : ∀ N → List (LaneRec N)
    Lns N = L.map (valRec N) (valsAt N)

    private
      endsAbove : ∀ {N} → Pos → List (LaneRec N) → Maybe (LaneRec N)
      endsAbove = Tabs.ends-above (mergeᶠ nothing) Lns

    -- A position no lane holds a row at.
    unheld : ∀ N {y} → (∀ (v : ValAt N) {e} → TR (Tab n (f (ValAt.a v)) ρ (ValAt.q v ⊕ [ ix 1 ]) N) y e → ⊥) → holder (Lns N) y ≡ nothing
    unheld N {y} none = trans (lastWith-map (λ R → rowAt (LaneRec.tab R) y) (valRec N) (valsAt N))
                        (cong (M.map (valRec N)) (lastWith-none _ (valsAt N) λ {v} _ → false-if λ h → none v (proj₂ (rowAt-E _ h))))

    -- A position no lane ends just above.
    no-end-above : ∀ N {y} → (∀ (v : ValAt N) → TR (Tab n (f (ValAt.a v)) ρ (ValAt.q v ⊕ [ ix 1 ]) N) (up y) end → ⊥) → endsAbove y (Lns N) ≡ nothing
    no-end-above N {y} none = trans (lastWith-map (λ R → endAt (LaneRec.tab R) (up y)) (valRec N) (valsAt N))
                         (cong (M.map (valRec N)) (lastWith-none _ (valsAt N) λ {v} _ → false-if λ h → none v (endAt-E _ h)))

    merge-unheld : ∀ N {k e} → TR (S N) k e → holder (Lns N) k ≡ nothing
    merge-unheld N {k} x = unheld N λ v y → under-outer N x v y (⊑-refl k)

    merge-mark-unheld : ∀ N {q a} → TR (S N) q (out a) → holder (Lns N) (q ⊕ [ ix 0 ]) ≡ nothing
    merge-mark-unheld N xo = unheld N λ v y → under-mark N xo v y

    -- The one lane holding a lane's row: its value's.
    held-by : ∀ N {q a k e} → TR (S N) q (out a) → TR (Tab n (f a) ρ (q ⊕ [ ix 1 ]) N) k e
            → ∀ {v} → v ∈ valsAt N → rowAt (LaneRec.tab (valRec N v)) k ≡ does (ValAt.q v ≟ᵖ q)
    held-by N {q} {a} {k} xo y {valAt q′ a′ r} _ with q′ ≟ᵖ q
    ... | yes refl = rowAt-I (Tab n (f a′) ρ (q ⊕ [ ix 1 ]) N) (subst (λ v → TR (Tab n (f v) ρ (q ⊕ [ ix 1 ]) N) k _) (out-inj (tab-func n s uρ (lw env) ad xo r)) y)
    held-by N {q} {a} {k} xo y {valAt q′ a′ r} _ | no ne =
      false-if λ h → K.kids N r xo plain-ix plain-ix (λ eq → ne (⊕-injˡ q′ q eq))
                       (inW (IL.world N (valAt q′ a′ r) (proj₂ (rowAt-E (Tab n (f a′) ρ (q′ ⊕ [ ix 1 ]) N) h))))
                       (inW (IL.world N (valAt q a xo) y))

    merge-holder : ∀ N {q a k e} (xo : TR (S N) q (out a)) → TR (Tab n (f a) ρ (q ⊕ [ ix 1 ]) N) k e → (q ⊕ [ ix 1 ]) ≺ k
              → holder (Lns N) k ≡ just (valRec N (valAt q a (proj₁ (mg-valAt N xo))))
    merge-holder N {q} {a} {k} xo y _ =
      trans (lastWith-map (λ R → rowAt (LaneRec.tab R) k) (valRec N) (valsAt N))
        (trans (cong (M.map (valRec N)) (lastWith-cong (λ v → rowAt (LaneRec.tab (valRec N v)) k) (λ v → does (ValAt.q v ≟ᵖ q)) (valsAt N) (held-by N xo y)))
          (cong (M.map (valRec N)) (proj₂ (mg-valAt N xo))))

    -- No lane ends just above an outer row, or a value's marker.
    merge-end-above : ∀ N {k e} → TR (S N) k e → endsAbove k (Lns N) ≡ nothing
    merge-end-above N {k} x = no-end-above N λ v y → under-outer N x v y (up-⊑ k)

    merge-mark-above : ∀ N {q a} → TR (S N) q (out a) → endsAbove (q ⊕ [ ix 0 ]) (Lns N) ≡ nothing
    merge-mark-above N {q} xo = no-end-above N λ v y → under-outer N xo v y (subst (_⊑ q) (sym (up-⊕ q (ix 0))) (⊑-refl q))
