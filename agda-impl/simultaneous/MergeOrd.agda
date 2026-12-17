{-# OPTIONS --guardedness #-}

module simultaneous.MergeOrd where

open import Data.Bool using (Bool; true; false; T; if_then_else_)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe; nothing; just; is-just)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; _≟ⁱ_; ix; sub; last; _⊕_)
open import simultaneous.Instants using (_≺ⁱ_; ≺-instant; instant-≺; btw)
open import Relation.Nullary using (yes; no; Dec)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; Work; pin; _≼_; _≺_; Ev; out; skip; end; module Joining)
open import simultaneous.Readings using (instantOf)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-absurd; ≼-refl; ≼-trans; ticks; ≺→≼; ≺-≼-≺; ≼-≺-≺; ≼-split; ≺-ext; ≼-or-≻)
open import denotation.Laws.Truth.Connect.Cuts using (sib-row)
open import denotation.Laws.JoinInv using (ix01)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (Rel; Corr; nl-ev)
open import simultaneous.TableKit using (TR; m-ss; m-ee; ends) renaming (M to Matches)
open import simultaneous.Attribution using (One; Shown; Live)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TableEnv using (Ren; Tab; Admits; EnvR; lw; lw*; Linked; Aligned; maps; Out; Rest; Parts; _⊕ˡ_; ⊑-⊕ˡ; inst-ˡ;
  Fair; Twin; Ahead; twin-sym; twin-ext; ord-ext; ord-back; rel-twin; rel-pre; under-past)
open import simultaneous.LaneEndSched using (laneXt; laneX; readerR)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)
open import simultaneous.TableFlat using (lastWith-∈)
open import denotation.Up using (up; up-⊕)
open import Data.List.Membership.Propositional using (_∈_)
open import simultaneous.MergeCorr using (dec; flip⇔; pin-skip; skip-out; work←; ⇔-subst; module MergeCorr)

-- Between a row and one at or after it of its instant, only that instant.
btw≼ : ∀ a x b → a ≺ x → x ≼ b → instantOf a ≡ instantOf b → instantOf x ≡ instantOf a
btw≼ a x b ax xb ab with instantOf x ≟ⁱ instantOf a
... | yes e = e
... | no ne = ⊥-elim (xb (instant-≺ b x (subst (_≺ⁱ instantOf x) ab (≺-instant a x ax (λ e → ne (sym e))))))

-- THE LEAST ROW OF A TABLE among those a decidable test keeps.
module Least {E : Set} (Q : Pos → E → Set) (Q? : ∀ k e → Dec (Q k e)) (xs : List (Pos × E)) where
  Rest′ : List (Pos × E) → Pos → Set
  Rest′ ys b = ∀ {k′ e′} → (k′ , e′) ∈ xs → Q k′ e′ → (k′ , e′) ∈ ys ⊎ b ≼ k′

  drop-no : ∀ {x ex ys b} → ¬ Q x ex → Rest′ ((x , ex) ∷ ys) b → Rest′ ys b
  drop-no nq h m q with h m q
  ... | inj₁ (here refl) = ⊥-elim (nq q)
  ... | inj₁ (there i)   = inj₁ i
  ... | inj₂ le          = inj₂ le

  drop-past : ∀ {x ex ys b} → b ≺ x → Rest′ ((x , ex) ∷ ys) b → Rest′ ys b
  drop-past {x} {b = b} bx h m q with h m q
  ... | inj₁ (here refl) = inj₂ (≺→≼ {b} {x} bx)
  ... | inj₁ (there i)   = inj₁ i
  ... | inj₂ le          = inj₂ le

  take-at : ∀ {x ex ys b} → x ≼ b → Rest′ ((x , ex) ∷ ys) b → Rest′ ys x
  take-at {x} {b = b} xb h {k′} m q with h m q
  ... | inj₁ (here refl) = inj₂ (≼-refl {x})
  ... | inj₁ (there i)   = inj₁ i
  ... | inj₂ le          = inj₂ (≼-trans {x} {b} {k′} xb le)

  Low : Set
  Low = Σ Pos λ m → Σ E λ em → (m , em) ∈ xs × Q m em × (∀ {k′ e′} → (k′ , e′) ∈ xs → Q k′ e′ → m ≼ k′)

  go : ∀ ys b eb → (b , eb) ∈ xs → Q b eb → Rest′ ys b → (∀ {y} → y ∈ ys → y ∈ xs) → Low
  go [] b eb mb qb h _ = b , eb , mb , qb , λ m q → [ (λ ()) , (λ le → le) ]′ (h m q)
  go ((x , ex) ∷ ys) b eb mb qb h sb with Q? x ex
  ... | no nq = go ys b eb mb qb (drop-no nq h) (λ i → sb (there i))
  ... | yes qx with ≼-or-≻ x b
  ...   | inj₁ xb = go ys x ex (sb (here refl)) qx (take-at xb h) (λ i → sb (there i))
  ...   | inj₂ bx = go ys b eb mb qb (drop-past bx h) (λ i → sb (there i))

  least : ∀ {k e} → (k , e) ∈ xs → Q k e → Low
  least {k} {e} m q = go xs k e m q (λ m′ _ → inj₁ m′) (λ i → i)

least-tr : ∀ {E : Set} (t : Maybe (Tb.Listed E)) (Q : Pos → Ev E → Set) → (∀ k e → Dec (Q k e)) → ∀ {k e} → TR t k e → Q k e
         → Σ Pos λ m → Σ (Ev E) λ em → TR t m em × Q m em × (∀ {k′ e′} → TR t k′ e′ → Q k′ e′ → m ≼ k′)
least-tr nothing _ _ (_ , () , _) _
least-tr (just L) Q Q? (_ , refl , r) q with Least.least Q Q? (Tb.rows L) r q
... | m , em , mm , qm , lo = m , em , (L , refl , mm) , qm , λ { (_ , refl , r′) q′ → lo r′ q′ }

-- Unpinned, of a given instant: decidable.
InInst : ∀ {E : Set} → Pos → Pos → Ev E → Set
InInst k₀ k e = Unpinned e × instantOf k ≡ instantOf k₀

in-inst? : ∀ {E : Set} k₀ k (e : Ev E) → Dec (InInst k₀ k e)
in-inst? k₀ k (pin _) = no (λ { (() , _) })
in-inst? k₀ k (out _) with instantOf k ≟ⁱ instantOf k₀
... | yes eq = yes (tt , eq)
... | no ne  = no (λ z → ne (proj₂ z))
in-inst? k₀ k skip with instantOf k ≟ⁱ instantOf k₀
... | yes eq = yes (tt , eq)
... | no ne  = no (λ z → ne (proj₂ z))
in-inst? k₀ k end with instantOf k ≟ⁱ instantOf k₀
... | yes eq = yes (tt , eq)
... | no ne  = no (λ z → ne (proj₂ z))

-- THE PLAIN MERGE'S CORRESPONDENCE (`OverOrd.mg-corr`), ASSEMBLED.
-- One part's rows carry their part's correspondence over field by field;
-- two rows of different parts order as their parts lie under the merge
-- (`Base`, `Fair`).  A lane row placed by its lane leading its instant
-- is placed in the merge's by the least merge row of that instant
-- (`place-lead`, over `least-tr`).
--
-- A lane's row past the lane's end is a pin the lane's correspondence
-- does not place, the lane no longer live there; the merge, still live,
-- places it (`pin-past-end`, `place-past-end`).
module MergeOrd {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeCorr n f s ρ uρ ρι ρ* uρ* env p p* ad ad* public

  module OverOrd (Os : Src) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ p p*) (lk : Linked p p*) where
    open Over Os Ls Lc al lk
    open LC.Over Os Ls Lc using (lane-corr; lane-pin-fair)

    pin-not-outer : ∀ {N k r} → TR (Pd (mergeᶠ nothing) N) k (pin r) → OuterAt N k → ⊥
    pin-not-outer x o = pin-not-j x o (j→ x)

    ----------------------------------------------------------------------
    -- THE PARTS' ORDER AMONG THEMSELVES.  An outer row lies over its
    -- source row (`Base`): the row itself, read through the shared hot,
    -- or its value's marker, under its elaborated value; two outer rows
    -- order as their source rows do (`rel-twin`).  A lane subscribes under
    -- its value, so the source's other rows are fair to it (`below`), and
    -- through it another lane's rows (`lane-fair`); its rows order against
    -- them as its record says (`Rest.twin`, `Rest.put-ahead`).  Its own
    -- value's marker lies before the lane's subscription, and its image
    -- before the lane's elaborated subscription (`mark-twin`).

    -- Where `each` shows the shared hot's row at `l`, as labels under it.
    srcZs : ℕ → Pos → List Label
    srcZs N l = if outAt (Tab n s* ρ*s sp* N) l then sub c₁ ∷ ix 0 ∷ [] else sub c₁ ∷ []

    srcAt-ˡ : ∀ N l → srcAt N l ≡ l ⊕ˡ srcZs N l
    srcAt-ˡ N l = go (outAt (Tab n s* ρ*s sp* N) l)
      where
        go : ∀ b → (if b then (l ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else l ⊕ [ sub c₁ ]) ≡ l ⊕ˡ (if b then sub c₁ ∷ ix 0 ∷ [] else sub c₁ ∷ [])
        go true  = refl
        go false = refl

    -- Where the lanes' flatMap shows a lane's row, as labels under the
    -- lane's image.
    lZs : ∀ {N} → LaneRec N → Pos → List Label
    lZs R y = if endAt (LaneRec.tab R) y then sub (readerR (LaneRec.stE R)) ∷ ix 1 ∷ ix 0 ∷ last ∷ [] else sub (readerR (LaneRec.stE R)) ∷ []

    lφ-ˡ : ∀ {N} (R : LaneRec N) y → lφ R y ≡ Rel.φ (Out.rel (LaneRec.lane R)) N y ⊕ˡ lZs R y
    lφ-ˡ {N} R y = go (endAt (LaneRec.tab R) y)
      where
        go : ∀ b → (if b then LaneRec.endImage R y else LaneRec.outImage R y)
                   ≡ Rel.φ (Out.rel (LaneRec.lane R)) N y ⊕ˡ (if b then sub (readerR (LaneRec.stE R)) ∷ ix 1 ∷ ix 0 ∷ last ∷ [] else sub (readerR (LaneRec.stE R)) ∷ [])
        go true  = refl
        go false = refl

    -- A value's image read out of the shared hot.
    img-out : ∀ {N l e′} {Z : IE A → Set} → S* N l e′ → (Σ (IE A) λ v → e′ ≡ out v × Z v) → Σ (IE A) λ v → S* N l (out v)
    img-out y (v , refl , _) = v , y

    val-img : ∀ N {q a} → oM N q (out a) → Σ (IE A) λ v → S* N (RO.φ N q) (out v)
    val-img N xo with CO.row→ N xo tt
    ... | inj₁ ((_ , y , mt) , _) = img-out y (proj₁ mt tt)
    ... | inj₂ (() , _)

    -- An outer row's source row, and how the row and its image lie under it.
    Kind : ℕ → Pos → Ev A → List Label → List Label → Set
    Kind N b e₀ zs zs* = (zs ≡ [] × zs* ≡ srcZs N (RO.φ N b) × (∀ {a} → ¬ e₀ ≡ out a))
                       ⊎ (zs ≡ ix 0 ∷ [] × zs* ≡ sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ [] × Σ A λ a → e₀ ≡ out a)

    data Base (N : ℕ) (k : Pos) : Set where
      base : ∀ b (e₀ : Ev A) → oM N b e₀ → Unpinned e₀ → ¬ RO.Late N b → ∀ zs zs* → k ≡ b ⊕ˡ zs → φ′ N k ≡ RO.φ N b ⊕ˡ zs*
           → Kind N b e₀ zs zs* → Base N k

    -- A merge row on a source row is unpinned as the source's.
    un-part : ∀ {N k e e₀} → Part N k e → Unpinned e → oM N k e₀ → (∀ {a} → ¬ e₀ ≡ out a) → Unpinned e₀
    un-part (pmark xo) un x₀ ne         = ⊥-elim (RO.flat xo x₀)
    un-part (psrc x′ ne′ up) un x₀ ne   = subst Unpinned (RO.func x′ x₀) (up un)
    un-part (plane xo y ly ee) un x₀ ne = ⊥-elim (held-apart xo y ly (inj₁ (_ , x₀ , ne)))

    obase : ∀ N {k e} → TR (Pd (mergeᶠ nothing) N) k e → Unpinned e → ¬ Late′ N k → OuterAt N k → Base N k
    obase N {k} x un nl (inj₁ (e₀ , x₀ , ne)) =
      base k e₀ x₀ u₀ (λ l → nl (src-late← x₀ l)) [] (srcZs N (RO.φ N k)) refl (trans (mg-φ-src N x₀ ne u₀) (srcAt-ˡ N (RO.φ N k)))
           (inj₁ (refl , refl , ne))
      where u₀ = un-part (part (j→ x)) un x₀ ne
    obase N x un nl (inj₂ (q , a , xo , refl)) =
      base q (out a) xo tt (nl-ev (RO.corr N) xo (λ ())) (ix 0 ∷ []) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []) refl (mg-φ-mark N xo)
           (inj₂ (refl , refl , a , refl))

    -- One source row is the base of one outer row.
    base-one : ∀ N {b e₀ e₀′ zs zs* zs′ zs*′} → oM N b e₀ → oM N b e₀′ → Kind N b e₀ zs zs* → Kind N b e₀′ zs′ zs*′ → zs ≡ zs′
    base-one N x x′ (inj₁ (refl , _ , _)) (inj₁ (refl , _ , _))    = refl
    base-one N x x′ (inj₁ (_ , _ , ne)) (inj₂ (_ , _ , _ , refl))   = ⊥-elim (ne (RO.func x x′))
    base-one N x x′ (inj₂ (_ , _ , _ , refl)) (inj₁ (_ , _ , ne))   = ⊥-elim (ne (RO.func x′ x))
    base-one N x x′ (inj₂ (refl , _ , _)) (inj₂ (refl , _ , _))    = refl

    one-base : ∀ N {k k′ b b′ e₀ e₀′ zs zs* zs′ zs*′} → b ≡ b′ → oM N b e₀ → oM N b′ e₀′ → Kind N b e₀ zs zs* → Kind N b′ e₀′ zs′ zs*′
             → k ≡ b ⊕ˡ zs → k′ ≡ b′ ⊕ˡ zs′ → k ≺ k′ → ⊥
    one-base N {b = b} {zs′ = zs′} refl x x′ kd kd′ refl refl lt =
      ≺-irrefl {b ⊕ˡ zs′} (subst (λ z → (b ⊕ˡ z) ≺ (b ⊕ˡ zs′)) (base-one N x x′ kd kd′) lt)

    mono-b : ∀ N {k k′} → Base N k → Base N k′ → k ≺ k′ → φ′ N k ≺ φ′ N k′
    mono-b N (base b e₀ x u nl zs zs* at img kd) (base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ kd′) lt =
      dec (b ≟ᵖ b′)
        (λ eq → ⊥-elim (one-base N eq x x′ kd kd′ at at′ lt))
        (λ ne → subst₂ _≺_ (sym img) (sym img′)
                  (Equivalence.to (proj₁ (twin-ext zs zs* zs′ zs*′ (rel-twin (Out.rest Os) N x x′ u u′ nl nl′ ne))) (subst₂ _≺_ at at′ lt)))

    -- A position's instant is its source row's.
    ins : ∀ {y z} zs → y ≡ z ⊕ˡ zs → instantOf z ≡ instantOf y
    ins {z = z} zs eq = sym (trans (cong instantOf eq) (inst-ˡ z zs))

    inst-b : ∀ N {k k′} → Base N k → Base N k′ → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
    inst-b N (base b e₀ x u nl zs zs* at img _) (base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ _) =
      ⇔-subst (ins zs* img) (ins zs*′ img′) (ins zs at) (ins zs′ at′) (CO.inst N x x′ u u′ nl nl′)

    mono-o : ∀ N {k k′ e e′} → TR (Pd (mergeᶠ nothing) N) k e → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′
           → OuterAt N k → OuterAt N k′ → φ′ N k ≺ φ′ N k′
    mono-o N x x′ un un′ nl nl′ lt o o′ = mono-b N (obase N x un nl o) (obase N x′ un′ nl′ o′) lt

    inst-o : ∀ N {k k′ e e′} → TR (Pd (mergeᶠ nothing) N) k e → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
           → OuterAt N k → OuterAt N k′ → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
    inst-o N x x′ un un′ nl nl′ o o′ = inst-b N (obase N x un nl o) (obase N x′ un′ nl′ o′)

    -- An outer row is held by no lane, and lies under no lane's end: its
    -- put is its source row's.
    outer-unheld : ∀ N {k} → OuterAt N k → holder (Lns N) k ≡ nothing
    outer-unheld N (inj₁ (_ , x , _))           = mg-unheld N x
    outer-unheld N (inj₂ (_ , _ , xo , refl)) = mg-mark-unheld N xo

    outer-ends : ∀ N {k} → OuterAt N k → ends-above k (Lns N) ≡ nothing
    outer-ends N (inj₁ (_ , x , _))           = src-end-above N x
    outer-ends N (inj₂ (_ , _ , xo , refl)) = mark-end-above N xo

    SrcPut : ℕ → Pos → Pos → Set
    SrcPut N k l = Σ Pos λ l′ → oM N k skip × RO.Put N k l′ × l ≡ srcAt N l′

    outer-put : ∀ N {k l} → OuterAt N k → Put′ N k l → SrcPut N k l
    outer-put N {k} {l} o pl = unh (subst (putAt N k l) (outer-unheld N o) pl) (outer-ends N o)
      where
        unh : putAt N k l nothing → ends-above k (Lns N) ≡ nothing → SrcPut N k l
        unh (inj₁ r) _                = r
        unh (inj₂ (ij , _)) en       = ⊥-elim (subst (λ m → T (is-just m)) en ij)

    -- A source put before a later outer row's source row.
    not-base : ∀ N {k b′ e₀′ zs′ zs*′ k′} → oM N k skip → oM N b′ e₀′ → Kind N b′ e₀′ zs′ zs*′ → k′ ≡ b′ ⊕ˡ zs′ → k ≺ k′ → ¬ k ≡ b′
    not-base N {k} x₀ x′ (inj₁ (refl , _ , _)) refl lt refl      = ≺-irrefl {k} lt
    not-base N x₀ x′ (inj₂ (_ , _ , _ , refl)) _ _ refl = skip-out (RO.func x₀ x′)

    -- The shared hot's row shown by `each` lies at or before any outer
    -- row over it.
    at-img : ∀ N {b e₀ zs zs*} → oM N b e₀ → Kind N b e₀ zs zs* → srcAt N (RO.φ N b) ≼ (RO.φ N b ⊕ˡ zs*)
    at-img N {b} x (inj₁ (_ , refl , _)) =
      subst (_≼ (RO.φ N b ⊕ˡ srcZs N (RO.φ N b))) (sym (srcAt-ˡ N (RO.φ N b))) (≼-refl {RO.φ N b ⊕ˡ srcZs N (RO.φ N b)})
    at-img N {b} x (inj₂ (_ , refl , a , refl)) =
      subst (_≼ (RO.φ N b ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []))) (sym (src-val N (proj₂ (val-img N x))))
        (≺→≼ {w ⊕ [ ix 0 ]} {((w ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ⊕ [ ix 0 ]}
          (≺-≼-≺ {w ⊕ [ ix 0 ]} {w ⊕ [ ix 1 ]} (ticks w 0) (⊑-≼ (⊑-⊕ˡ (w ⊕ [ ix 1 ]) (ix 0 ∷ ix 0 ∷ [])))))
      where w = RO.φ N b ⊕ [ sub c₁ ]

    put-img : ∀ N {k l′ b′ e₀′ zs′ zs*′} → oM N k skip → RO.Put N k l′ → oM N b′ e₀′ → Unpinned e₀′ → ¬ RO.Late N b′
            → Kind N b′ e₀′ zs′ zs*′ → k ≺ b′ → srcAt N l′ ≼ (RO.φ N b′ ⊕ˡ zs*′)
    put-img N {k} {l′} {b′} {zs*′ = zs*′} x₀ pu x′ u′ nl′ kd′ kb = pa (Rest.put-apart (Out.rest Os) N x₀ pu x′ u′ nl′ kb)
      where
        le : ¬ l′ ⊑ RO.φ N b′ → l′ ≺ RO.φ N b′ ⊎ l′ ≡ RO.φ N b′ → srcAt N l′ ≼ (RO.φ N b′ ⊕ˡ zs*′)
        le na (inj₁ lt′) = subst (_≼ (RO.φ N b′ ⊕ˡ zs*′)) (sym (srcAt-ˡ N l′))
                             (≺→≼ {l′ ⊕ˡ srcZs N l′} {RO.φ N b′ ⊕ˡ zs*′} (ord-ext (srcZs N l′) zs*′ na lt′))
        le na (inj₂ eq)  = ⊥-elim (na (subst (l′ ⊑_) eq (⊑-refl l′)))
        pa : ¬ l′ ⊑ RO.φ N b′ ⊎ l′ ≡ RO.φ N b′ → srcAt N l′ ≼ (RO.φ N b′ ⊕ˡ zs*′)
        pa (inj₁ na) = le na (≼-split {l′} {RO.φ N b′} (CO.put-before N x₀ pu x′ u′ nl′ kb))
        pa (inj₂ eq) = subst (λ z → srcAt N z ≼ (RO.φ N b′ ⊕ˡ zs*′)) (sym eq) (at-img N x′ kd′)

    put-src : ∀ N {k l k′} → SrcPut N k l → Base N k′ → k ≺ k′ → l ≼ φ′ N k′
    put-src N {k} (l′ , x₀ , pu , eq) (base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ kd′) lt =
      subst₂ _≼_ (sym eq) (sym img′)
        (put-img N x₀ pu x′ u′ nl′ kd′
          (ord-back [] zs′ (rel-pre (Out.rel Os) x₀ x′ nb) (rel-pre (Out.rel Os) x′ x₀ (λ e → nb (sym e))) (subst (k ≺_) at′ lt)))
      where nb = not-base N x₀ x′ kd′ at′ lt

    put-before-o : ∀ N {k l k′ e′} → TR (Pd (mergeᶠ nothing) N) k skip → Put′ N k l → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                 → OuterAt N k → OuterAt N k′ → l ≼ φ′ N k′
    put-before-o N x pl x′ un′ nl′ lt o o′ = put-src N (outer-put N o pl) (obase N x′ un′ nl′ o′) lt

    -- The pair a value's lane subscribes at.
    LS : Pos → List Label
    LS st = ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ laneXt st

    LFair : ℕ → Pos → Bool → Pos → Pos → Set₁
    LFair N q = Fair (maps env) ρ N (q ⊕ [ ix 1 ]) (laneX (st* N q))

    -- The source's other rows, and its puts, fair to a value's lane.
    below : ∀ N {q a} → oM N q (out a) → Parts (maps env) ρ (Out.rel Os) N (q ⊕ [ ix 1 ]) (laneX (st* N q)) (λ k → ¬ k ≡ q)
    below N {q} xo = Rest.fair-below (Out.rest Os) N {l = ix 1} {ls = []} {l* = sub c₁} {ls* = LS (st* N q)} xo tt (nl-ev (RO.corr N) xo (λ ()))

    -- An outer row fair to a value's lane, or that value's marker.
    outer-fair : ∀ N {q a k} → oM N q (out a) → Base N k → LFair N q true k (φ′ N k) ⊎ k ≡ q ⊕ [ ix 0 ]
    outer-fair N {q} xo (base b e₀ x u nl zs zs* at img kd) =
      dec (b ≟ᵖ q) (λ eq → inj₂ (on-q eq x kd at))
                   (λ ne → inj₁ (subst₂ (LFair N q true) (sym at) (sym img) (proj₁ (below N xo) zs zs* x u nl ne)))
      where
        on-q : ∀ {b₀ e₁ ys ys* k₀} → b₀ ≡ q → oM N b₀ e₁ → Kind N b₀ e₁ ys ys* → k₀ ≡ b₀ ⊕ˡ ys → k₀ ≡ q ⊕ [ ix 0 ]
        on-q refl x₁ (inj₁ (_ , _ , ne)) _ = ⊥-elim (ne (RO.func x₁ xo))
        on-q refl x₁ (inj₂ (refl , _ , _)) at₁ = at₁

    -- Another lane's row fair to a value's lane.
    lane-fair : ∀ N {q a q′ a′ k′ e′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
              → LM a′ (q′ ⊕ [ ix 1 ]) N k′ e′ → (q′ ⊕ [ ix 1 ]) ≺ k′ → Unpinned e′ → ¬ RL (RC N xo′) k′ → LFair N q true k′ (φ′ N k′)
    lane-fair N {q} {k′ = k′} xo xo′ ne y′ ly′ un′ nl′ =
      subst (LFair N q true k′) (trans (sym (lφ-ˡ (RC N xo′) k′)) (sym (lane-φ xo′ y′ ly′)))
        (proj₁ (Rest.fair-apart (Out.rest (LaneRec.lane (RC N xo′))) N
                  (proj₁ (below N xo′) (ix 1 ∷ []) (sub c₁ ∷ LS (st* N q)) xo tt (nl-ev (RO.corr N) xo (λ ())) (λ e → ne (sym e))))
          [] (lZs (RC N xo′) k′) y′ un′ nl′ tt)

    -- A lane's twin carried to the merge's image.
    twin-lane : ∀ N {u u* q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k
              → Twin u u* k (Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N k) → Twin u u* k (φ′ N k)
    twin-lane N {u} {u*} {k = k} xo y ly tw =
      subst (Twin u u* k) (trans (sym (lφ-ˡ (RC N xo) k)) (sym (lane-φ xo y ly))) (twin-ext [] [] [] (lZs (RC N xo) k) tw)

    -- A value's marker against its own lane's rows.
    mark-twin : ∀ N {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ RL (RC N xo) k
              → Twin (q ⊕ [ ix 0 ]) (φ′ N (q ⊕ [ ix 0 ])) k (φ′ N k)
    mark-twin N {q} {k = k} xo y ly un nl =
      subst (λ z → Twin (q ⊕ [ ix 0 ]) z k (φ′ N k)) (sym (mg-φ-mark N xo))
        ( mk⇔ (λ _ → past {v ⊕ [ ix 0 ]} (ticks v 0)) (λ _ → ≺-trans {q ⊕ [ ix 0 ]} {q ⊕ [ ix 1 ]} {k} (ticks q 0) ly)
        , ⇔-subst i-s refl i-s* i-φ (flip⇔ (Corr.home (Rel.corr RL′ N) y un nl))
        , (λ w → ≺-absurd {k} {q ⊕ [ ix 1 ]} (under-past (sib-row q ix01) (ticks q 0) w) ly)
        , (λ w → ≺-irrefl {k} (≼-≺-≺ {k} {q ⊕ [ ix 0 ]} {k} (⊑-≼ w) (≺-trans {q ⊕ [ ix 0 ]} {q ⊕ [ ix 1 ]} {k} (ticks q 0) ly)))
        , (λ w → ≺-irrefl {φ′ N k} (past {φ′ N k} (under-past (sib-row v ix01) (ticks v 0) w)))
        , (λ w → ≺-irrefl {φ′ N k} (past {φ′ N k} (≼-≺-≺ {φ′ N k} {v ⊕ [ ix 0 ]} {v ⊕ [ ix 1 ]} (⊑-≼ w) (ticks v 0)))) )
      where
        v = val* N q
        R = RC N xo
        RL′ = Out.rel (LaneRec.lane R)
        φL = Rel.φ RL′ N
        past : ∀ {z} → z ≺ (v ⊕ [ ix 1 ]) → z ≺ φ′ N k
        past {z} h = subst (z ≺_) (trans (sym (lφ-ˡ R k)) (sym (lane-φ xo y ly)))
          (≺-≼-≺ {z} {φL k} (≺-≼-≺ {z} {laneX (v ⊕ [ ix 1 ])}
             (≺-≼-≺ {z} {v ⊕ [ ix 1 ]} h (⊑-≼ (⊑-⊕ˡ (v ⊕ [ ix 1 ]) (ix 0 ∷ ix 1 ∷ laneXt (v ⊕ [ ix 1 ])))))
             (Rel.after-φ RL′ y un nl))
           (⊑-≼ (⊑-⊕ˡ (φL k) (lZs R k))))
        i-s : instantOf (q ⊕ [ ix 1 ]) ≡ instantOf (q ⊕ [ ix 0 ])
        i-s = trans (inst-⊕ q [ ix 1 ]) (sym (inst-⊕ q [ ix 0 ]))
        i-s* : instantOf (laneX (v ⊕ [ ix 1 ])) ≡ instantOf (v ⊕ [ ix 0 ])
        i-s* = trans (inst-ˡ (v ⊕ [ ix 1 ]) (ix 0 ∷ ix 1 ∷ laneXt (v ⊕ [ ix 1 ]))) (trans (inst-⊕ v [ ix 1 ]) (sym (inst-⊕ v [ ix 0 ])))
        i-φ : instantOf (φL k) ≡ instantOf (φ′ N k)
        i-φ = sym (trans (cong instantOf (lane-φ xo y ly)) (trans (cong instantOf (lφ-ˡ R k)) (inst-ˡ (φL k) (lZs R k))))

    outer-lane-twin : ∀ N {k q a k′ e′} → Base N k → (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k′ e′ → (q ⊕ [ ix 1 ]) ≺ k′ → Unpinned e′
                    → ¬ RL (RC N xo) k′ → Twin k (φ′ N k) k′ (φ′ N k′)
    outer-lane-twin N {k} {q} {k′ = k′} B xo y ly un nl = ol (outer-fair N xo B)
      where
        ol : LFair N q true k (φ′ N k) ⊎ k ≡ q ⊕ [ ix 0 ] → Twin k (φ′ N k) k′ (φ′ N k′)
        ol (inj₁ F)  = twin-lane N xo y ly (Rest.twin (Out.rest (LaneRec.lane (RC N xo))) N F y un nl)
        ol (inj₂ eq) = subst (λ z → Twin z (φ′ N z) k′ (φ′ N k′)) (sym eq) (mark-twin N xo y ly un nl)

    lane-lane-twin : ∀ N {q a k e q′ a′ k′ e′} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ RL (RC N xo) k
                   → (xo′ : oM N q′ (out a′)) → LM a′ (q′ ⊕ [ ix 1 ]) N k′ e′ → (q′ ⊕ [ ix 1 ]) ≺ k′ → Unpinned e′ → ¬ RL (RC N xo′) k′
                   → ¬ q′ ≡ q → Twin k (φ′ N k) k′ (φ′ N k′)
    lane-lane-twin N xo y ly un nl xo′ y′ ly′ un′ nl′ ne =
      twin-sym (twin-lane N xo y ly (Rest.twin (Out.rest (LaneRec.lane (RC N xo))) N (lane-fair N xo xo′ ne y′ ly′ un′ nl′) y un nl))

    twin-x : ∀ N {k k′ e e′} → TR (Pd (mergeᶠ nothing) N) k e → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
           → Apart N k k′ e e′ → Twin k (φ′ N k) k′ (φ′ N k′)
    twin-x N x x′ un un′ nl nl′ (inj₁ (o , q′ , a′ , xo′ , e₀′ , y′ , ly′ , ee′)) =
      outer-lane-twin N (obase N x un nl o) xo′ y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′)
    twin-x N x x′ un un′ nl nl′ (inj₂ (inj₁ ((q , a , xo , e₀ , y , ly , ee) , o′))) =
      twin-sym (outer-lane-twin N (obase N x′ un′ nl′ o′) xo y ly (unp₀ ee un) (lane-nl xo y ly nl))
    twin-x N x x′ un un′ nl nl′ (inj₂ (inj₂ (q , q′ , (a , xo , e₀ , y , ly , ee) , (a′ , xo′ , e₀′ , y′ , ly′ , ee′) , ne))) =
      lane-lane-twin N xo y ly (unp₀ ee un) (lane-nl xo y ly nl) xo′ y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′) (λ e → ne (sym e))

    mono-x : ∀ N {k k′ e e′} → TR (Pd (mergeᶠ nothing) N) k e → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′
           → Apart N k k′ e e′ → φ′ N k ≺ φ′ N k′
    mono-x N x x′ un un′ nl nl′ lt ap = Equivalence.to (proj₁ (twin-x N x x′ un un′ nl nl′ ap)) lt

    inst-x : ∀ N {k k′ e e′} → TR (Pd (mergeᶠ nothing) N) k e → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
           → Apart N k k′ e e′ → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
    inst-x N x x′ un un′ nl nl′ ap = mk⇔ (Equivalence.from i) (Equivalence.to i)
      where i = proj₁ (proj₂ (twin-x N x x′ un un′ nl nl′ ap))

    -- A lane's put, the lane's own read one label down.
    lput-x : ∀ {N} {R : LaneRec N} {k l} → lPut R k l → Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane R)) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]
    lput-x ((l′ , pu , inj₁ e) , _) = l′ , pu , _ , e
    lput-x ((l′ , pu , inj₂ e) , _) = l′ , pu , _ , e

    ahead-put : ∀ {k l′ k′ w* x} → Ahead k l′ k′ w* → k ≺ k′ → (l′ ⊕ [ x ]) ≼ w*
    ahead-put {l′ = l′} {w* = w*} {x} (f , nu , _) lt = ≺→≼ {l′ ⊕ [ x ]} {w*} (ord-ext (x ∷ []) [] nu (f lt))

    -- A lane's put before a later row fair to the lane.
    lane-put-x : ∀ N {q a k e₀ l k′} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e₀ → (q ⊕ [ ix 1 ]) ≺ k → Put′ N k l
               → LFair N q true k′ (φ′ N k′) → k ≺ k′ → l ≼ φ′ N k′
    lane-put-x N {k = k} {l = l} {k′ = k′} xo y ly pl F lt = go (lput-x {N} {RC N xo} {k} {l} (lane-put→ xo y ly pl))
      where
        go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≼ φ′ N k′
        go (l′ , pu , x , refl) = ahead-put {k} {l′} {k′} {φ′ N k′} {x} (Rest.put-ahead (Out.rest (LaneRec.lane (RC N xo))) N {k′} {φ′ N k′} F {k} {_} {l′} y pu) lt

    -- A source put before a later lane row.
    src-lane-put : ∀ N {q a k l k′ e′} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k′ e′ → (q ⊕ [ ix 1 ]) ≺ k′ → Unpinned e′ → ¬ RL (RC N xo) k′
                 → SrcPut N k l → k ≺ k′ → l ≼ φ′ N k′
    src-lane-put N {q} {a} {k} {k′ = k′} xo y ly un nl (l′ , x₀ , pu , eq) lt =
      subst₂ _≼_ (sym (trans eq (srcAt-ˡ N l′))) (trans (sym (lφ-ˡ (RC N xo) k′)) (sym (lane-φ xo y ly)))
        (≺→≼ {l′ ⊕ˡ srcZs N l′} {φL k′ ⊕ˡ lZs (RC N xo) k′} (ord-ext [] (lZs (RC N xo) k′) (proj₁ (proj₂ ah)) (proj₁ ah lt)))
      where
        φL = Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N
        nq : ¬ k ≡ q
        nq e = skip-out (RO.func x₀ (subst (λ z → oM N z (out a)) (sym e) xo))
        ah : Ahead k (l′ ⊕ˡ srcZs N l′) k′ (φL k′)
        ah = Rest.twin (Out.rest (LaneRec.lane (RC N xo))) N (proj₂ (below N xo) [] (srcZs N l′) x₀ pu nq) y un nl

    lane-before : ∀ N {q a k e₀ l k′ e′} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e₀ → (q ⊕ [ ix 1 ]) ≺ k → Put′ N k l
                → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                → OuterAt N k′ ⊎ (Σ Pos λ q′ → LaneAt N q′ k′ e′ × ¬ q ≡ q′) → l ≼ φ′ N k′
    lane-before N {q = q} {k = k} {l = l} {k′ = k′} xo y ly pl x′ un′ nl′ lt (inj₁ o′) = ob (outer-fair N xo (obase N x′ un′ nl′ o′))
      where
        ob : LFair N q true k′ (φ′ N k′) ⊎ k′ ≡ q ⊕ [ ix 0 ] → l ≼ φ′ N k′
        ob (inj₁ F)  = lane-put-x N xo y ly pl F lt
        ob (inj₂ eq) = ⊥-elim (≺-irrefl {k} (≺-trans {k} {q ⊕ [ ix 0 ]} {k} (subst (k ≺_) eq lt) (≺-trans {q ⊕ [ ix 0 ]} {q ⊕ [ ix 1 ]} {k} (ticks q 0) ly)))
    lane-before N xo y ly pl x′ un′ nl′ lt (inj₂ (q′ , (a′ , xo′ , e₀′ , y′ , ly′ , ee′) , ne)) =
      lane-put-x N xo y ly pl (lane-fair N xo xo′ (λ e → ne (sym e)) y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′)) lt

    put-before-x : ∀ N {k l k′ e′} → TR (Pd (mergeᶠ nothing) N) k skip → Put′ N k l → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                 → Apart N k k′ skip e′ → l ≼ φ′ N k′
    put-before-x N x pl x′ un′ nl′ lt (inj₁ (o , q′ , a′ , xo′ , e₀′ , y′ , ly′ , ee′)) =
      src-lane-put N xo′ y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′) (outer-put N o pl) lt
    put-before-x N x pl x′ un′ nl′ lt (inj₂ (inj₁ ((q , a , xo , e₀ , y , ly , ee) , o′))) = lane-before N xo y ly pl x′ un′ nl′ lt (inj₁ o′)
    put-before-x N x pl x′ un′ nl′ lt (inj₂ (inj₂ (q , q′ , (a , xo , e₀ , y , ly , ee) , L′ , ne))) =
      lane-before N xo y ly pl x′ un′ nl′ lt (inj₂ (q′ , L′ , ne))

    pin-before-x : ∀ N {k r l k′ e′} → TR (Pd (mergeᶠ nothing) N) k (pin r) → Put′ N k l → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                 → Apart N k k′ (pin r) e′ → l ≼ φ′ N k′
    pin-before-x N x pl x′ un′ nl′ lt (inj₁ (o , _)) = ⊥-elim (pin-not-outer x o)
    pin-before-x N x pl x′ un′ nl′ lt (inj₂ (inj₁ ((q , a , xo , e₀ , y , ly , ee) , o′))) = lane-before N xo y ly pl x′ un′ nl′ lt (inj₁ o′)
    pin-before-x N x pl x′ un′ nl′ lt (inj₂ (inj₂ (q , q′ , (a , xo , e₀ , y , ly , ee) , L′ , ne))) =
      lane-before N xo y ly pl x′ un′ nl′ lt (inj₂ (q′ , L′ , ne))

    ----------------------------------------------------------------------
    -- THE MERGE'S IMAGES AFTER ITS SUBSCRIPTION.  `each` subscribes before
    -- the source's elaborated subscription, and every image lies under a
    -- source row's image.

    c₁-sp* : c₁ ≺ sp*
    c₁-sp* = ord-ext (ix 0 ∷ ix 0 ∷ ix 1 ∷ []) (last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ [])
                     (sib-row p* ix01) (ticks p* 0)

    src-after : ∀ N {b e₀} → oM N b e₀ → Unpinned e₀ → ¬ RO.Late N b → ∀ zs → c₁ ≺ (RO.φ N b ⊕ˡ zs)
    src-after N {b} x u nl zs =
      ≺-≼-≺ {c₁} {RO.φ N b} {RO.φ N b ⊕ˡ zs} (≺-≼-≺ {c₁} {sp*} {RO.φ N b} c₁-sp* (RO.after-φ x u nl)) (⊑-≼ (⊑-⊕ˡ (RO.φ N b) zs))

    base-after : ∀ N {k} → Base N k → c₁ ≺ φ′ N k
    base-after N {k} (base b e₀ x u nl zs zs* at img kd) = subst (c₁ ≺_) (sym img) (src-after N x u nl zs*)

    lane-after : ∀ N {q a k e} (xo : oM N q (out a)) (y : LM a (q ⊕ [ ix 1 ]) N k e) (ly : (q ⊕ [ ix 1 ]) ≺ k) → Unpinned e
               → ¬ RL (RC N xo) k → c₁ ≺ φ′ N k
    lane-after N {q} {k = k} xo y ly un nl =
      subst (c₁ ≺_) (trans (sym (lφ-ˡ R k)) (sym (lane-φ xo y ly)))
        (≺-≼-≺ {c₁} {φL k} {φL k ⊕ˡ lZs R k}
          (≺-≼-≺ {c₁} {laneX (st* N q)} {φL k} (src-after N xo tt (nl-ev (RO.corr N) xo (λ ())) (sub c₁ ∷ LS (st* N q)))
                 (Rel.after-φ (Out.rel (LaneRec.lane R)) y un nl))
          (⊑-≼ (⊑-⊕ˡ (φL k) (lZs R k))))
      where
        R = RC N xo
        φL = Rel.φ (Out.rel (LaneRec.lane R)) N

    part-after : ∀ N {k e} → TR (Pd (mergeᶠ nothing) N) k e → Part N k e → Unpinned e → ¬ Late′ N k → c₁ ≺ φ′ N k
    part-after N x (pmark xo)         un nl = base-after N (obase N x un nl (inj₂ (_ , _ , xo , refl)))
    part-after N x (psrc x₀ ne _)     un nl = base-after N (obase N x un nl (inj₁ (_ , x₀ , ne)))
    part-after N x (plane xo y ly ee) un nl = lane-after N xo y ly (unp₀ ee un) (lane-nl xo y ly nl)

    mg-after-φ : ∀ {N k e} → TR (Pd (mergeᶠ nothing) N) k e → Unpinned e → ¬ Late′ N k → c₁ ≼ φ′ N k
    mg-after-φ {N} {k} x un nl = ≺→≼ {c₁} {φ′ N k} (part-after N x (part (j→ x)) un nl)

    -- A put row is a source row or a lane's: no marker is put.
    part-put : ∀ N {k e l} → Part N k e → Put′ N k l
             → (Σ (Ev A) λ e′ → oM N k e′ × Put′ N k l)
             ⊎ (Σ Pos λ q → Σ A λ a → Σ (Ev B) λ e′ → oM N q (out a) × MJ.Lane N q a k e′ × Put′ N k l)
    part-put N (pmark xo) pl                     = ⊥-elim (RO.flat xo (proj₁ (proj₂ (outer-put N (inj₂ (_ , _ , xo , refl)) pl))))
    part-put N (psrc x₀ ne _) pl                 = inj₁ (_ , x₀ , pl)
    part-put N (plane {q} {a} xo y ly ee) pl     = inj₂ (q , a , _ , xo , (y , ly) , pl)

    mg-put-split : ∀ N {k e l} → MJ.Jc N k e → Put′ N k l
                 → (Σ (Ev A) λ e′ → oM N k e′ × Put′ N k l)
                 ⊎ (Σ Pos λ q → Σ A λ a → Σ (Ev B) λ e′ → oM N q (out a) × MJ.Lane N q a k e′ × Put′ N k l)
    mg-put-split N j pl = part-put N (part j) pl

    ----------------------------------------------------------------------
    -- THE MERGE'S PREIMAGES: a row's image stripped to its part's.

    ups-4 : ∀ w a b c d → ups 4 ((((w ⊕ [ a ]) ⊕ [ b ]) ⊕ [ c ]) ⊕ [ d ]) ≡ w
    ups-4 w a b c d = trans (cong (ups 3) (up-⊕ _ d)) (trans (cong (ups 2) (up-⊕ _ c)) (trans (cong (ups 1) (up-⊕ _ b)) (up-⊕ w a)))

    lane-up : ∀ {N} (R : LaneRec N) k → up (lφ R k) ≡ Rel.φ (Out.rel (LaneRec.lane R)) N k ⊎ ups 4 (lφ R k) ≡ Rel.φ (Out.rel (LaneRec.lane R)) N k
    lane-up {N} R k = go (endAt (LaneRec.tab R) k)
      where
        φL = Rel.φ (Out.rel (LaneRec.lane R)) N k
        r = sub (readerR (LaneRec.stE R))
        go : ∀ b → up (if b then LaneRec.endImage R k else LaneRec.outImage R k) ≡ φL
                 ⊎ ups 4 (if b then LaneRec.endImage R k else LaneRec.outImage R k) ≡ φL
        go true  = inj₂ (ups-4 φL r (ix 1) (ix 0) last)
        go false = inj₁ (up-⊕ φL r)

    in-up : ∀ {X : Set} {B : Pos → List X} {k : X} {y z} → k ∈ B z → up y ≡ z ⊎ ups 4 y ≡ z → k ∈ B (up y) ⊎ k ∈ B (ups 4 y)
    in-up {B = B} {k} m (inj₁ e) = inj₁ (subst (λ w → k ∈ B w) (sym e) m)
    in-up {B = B} {k} m (inj₂ e) = inj₂ (subst (λ w → k ∈ B w) (sym e) m)

    in-up2 : ∀ {X : Set} {B : Pos → List X} {k : X} {y z} → k ∈ B z → up y ≡ z ⊎ ups 2 y ≡ z → k ∈ B (up y) ⊎ k ∈ B (ups 2 y)
    in-up2 {B = B} {k} m (inj₁ e) = inj₁ (subst (λ w → k ∈ B w) (sym e) m)
    in-up2 {B = B} {k} m (inj₂ e) = inj₂ (subst (λ w → k ∈ B w) (sym e) m)

    part-bk : ∀ N {k e} → TR (Pd (mergeᶠ nothing) N) k e → Part N k e → Unpinned e → ¬ Late′ N k → k ∈ bk′ N (φ′ N k)
    part-bk N {k} x (pmark {q} xo) un nl =
      subst (λ z → (q ⊕ [ ix 0 ]) ∈ bk′ N z) (sym (mg-φ-mark N xo))
        (bk-mark N (subst (λ z → q ∈ RO.bk N z) (sym (ups-4 (RO.φ N q) (sub c₁) (ix 1) (ix 0) (ix 0)))
                     (RO.in-bk xo tt (nl-ev (RO.corr N) xo (λ ())))))
    part-bk N {k} x (psrc x₀ ne uf) un nl =
      subst (λ z → k ∈ bk′ N z) (sym (mg-φ-src N x₀ ne (uf un)))
        (bk-src N (in-up2 {B = RO.bk N} (RO.in-bk x₀ (uf un) (λ l → nl (src-late← x₀ l))) (src-up N (RO.φ N k))))
    part-bk N {k} x (plane xo y ly ee) un nl =
      subst (λ z → k ∈ bk′ N z) (sym (lane-φ xo y ly))
        (bk-lane N (lastWith-∈ _ (Lns N) (mg-holder N xo y ly))
          (in-up {B = Rel.bk (Out.rel (LaneRec.lane (RC N xo))) N}
                 (Rel.in-bk (Out.rel (LaneRec.lane (RC N xo))) y (unp₀ ee un) (lane-nl xo y ly nl)) (lane-up (RC N xo) k)))

    mg-in-bk : ∀ {N k e} → TR (Pd (mergeᶠ nothing) N) k e → Unpinned e → ¬ Late′ N k → k ∈ bk′ N (φ′ N k)
    mg-in-bk {N} x un nl = part-bk N x (part (j→ x)) un nl

    -- A LANE ROW'S IMAGE IS IN THE IMAGE'S FIRST INSTANT exactly when the
    -- row is in the merge's: the lane's home, and its value's.
    home-lane : ∀ N {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e
              → ¬ RL (RC N xo) k → (instantOf (lφ (RC N xo) k) ≡ instantOf c₁ ⇔ instantOf k ≡ instantOf p)
    home-lane N {q} {k = k} xo y ly un nl = mk⇔ to′ from′
      where
        R = RC N xo
        RL′ = Out.rel (LaneRec.lane R)
        φL = Rel.φ RL′ N
        Sl = q ⊕ [ ix 1 ]
        Sl* = laneX (st* N q)
        nlq = nl-ev (RO.corr N) xo (λ ())
        H = Corr.home (Rel.corr RL′ N) y un nl
        HS = Corr.home (RO.corr N) xo tt nlq
        i-lφ : instantOf (lφ R k) ≡ instantOf (φL k)
        i-lφ = trans (cong instantOf (lφ-ˡ R k)) (inst-ˡ (φL k) (lZs R k))
        i-S* : instantOf Sl* ≡ instantOf (RO.φ N q)
        i-S* = trans (inst-ˡ (st* N q) (ix 0 ∷ ix 1 ∷ laneXt (st* N q)))
                 (trans (inst-⊕ (val* N q) [ ix 1 ]) (inst-ˡ (RO.φ N q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])))
        pS : p ≺ Sl
        pS = ≼-≺-≺ {p} {q} {Sl} (RO.after xo) (≺-ext q [])
        c₁S* : c₁ ≺ Sl*
        c₁S* = src-after N xo tt nlq (sub c₁ ∷ LS (st* N q))
        S*lφ : Sl* ≼ lφ R k
        S*lφ = ≼-trans {Sl*} {φL k} {lφ R k} (Rel.after-φ RL′ y un nl)
                 (subst (φL k ≼_) (sym (lφ-ˡ R k)) (⊑-≼ (⊑-⊕ˡ (φL k) (lZs R k))))
        to′ : instantOf (lφ R k) ≡ instantOf c₁ → instantOf k ≡ instantOf p
        to′ ilc = trans (Equivalence.to H (trans (sym i-lφ) (trans ilc (sym iS*c)))) (trans (inst-⊕ q [ ix 1 ]) iqp)
          where
            iS*c : instantOf Sl* ≡ instantOf c₁
            iS*c = btw≼ c₁ Sl* (lφ R k) c₁S* S*lφ (sym ilc)
            iqp : instantOf q ≡ instantOf p
            iqp = Equivalence.to HS (trans (sym i-S*) (trans iS*c ic₁))
        from′ : instantOf k ≡ instantOf p → instantOf (lφ R k) ≡ instantOf c₁
        from′ ikp = trans i-lφ (trans (Equivalence.from H (trans ikp (sym iSp)))
                      (trans i-S* (trans (Equivalence.from HS (trans (sym (inst-⊕ q [ ix 1 ])) iSp)) (sym ic₁))))
          where
            iSp : instantOf Sl ≡ instantOf p
            iSp = btw p Sl k pS ly (sym ikp)

    -- A lane pin's connect bounds the other lanes' values imaged before
    -- its elaborated pin: each is fair to the pin's lane.
    pin-past-x : ∀ N {q a k r l p′ q₀ a₀ k₀ b} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k
               → LM* a (st* N q) N l (pin p′) → lPut (RC N xo) k l
               → oM N q₀ (out a₀) → ¬ q₀ ≡ q → LM a₀ (q₀ ⊕ [ ix 1 ]) N k₀ (out b) → (q₀ ⊕ [ ix 1 ]) ≺ k₀ → φ′ N k₀ ≺ p′ → k₀ ≺ r
    pin-past-x N xo y ly y* pu xo₀ ne y₀ ly₀ lt =
      lane-pin-fair (RC N xo) y pu y*
        (lane-fair N xo xo₀ ne y₀ ly₀ tt (nl-ev (Rel.corr (Out.rel (LaneRec.lane (RC N xo₀))) N) y₀ (λ ()))) lt


    -- The source's place, read through `each`.
    postulate
      place-each : ∀ N {m e*} → oM* N m e* → Live (TR (Q′ N)) m → MPlace N m

    -- A LANE PAST ITS END, the merge still live there.
    postulate
      pin-past-end : ∀ N {q a k r c} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k
                   → LM a (q ⊕ [ ix 1 ]) N c end → c ≺ k → Live (TR (Pd (mergeᶠ nothing) N)) k → MPinAt N k r
      place-past-end : ∀ N {q a m e* c} (xo : oM N q (out a)) → LM* a (st* N q) N m e* → LM* a (st* N q) N c end → c ≺ m
                     → Live (TR (Q′ N)) m → MPlace N m

    ----------------------------------------------------------------------
    -- THE FIELDS.  Each splits its row's join by pattern, never by a
    -- `with`: a `with` here abstracts over a context holding the
    -- elaborated tables.
    row-step : ∀ N {k} (x₀ : oM N k skip) → (CO.Imaged N k skip × ¬ RO.Late N k) ⊎ (_≡_ {A = Ev A} skip skip × CO.PutAt N k)
             → (MImaged N k skip × ¬ Late′ N k) ⊎ (_≡_ {A = Ev B} skip skip × MPutAt N k)
    row-step N x₀ (inj₁ (im , nl)) = inj₁ (img-step N x₀ nl im , λ l → nl (src-late→ x₀ l))
    row-step N x₀ (inj₂ (_ , pa))  = inj₂ (refl , putAt-src N x₀ pa)

    row-lane : ∀ N {q a k e} (xo : oM N q (out a)) (y : LM a (q ⊕ [ ix 1 ]) N k e) (ly : (q ⊕ [ ix 1 ]) ≺ k) → Work e
             → (Corr.Imaged (lane-corr (RC N xo)) k e × ¬ RL (RC N xo) k) ⊎ (e ≡ skip × Corr.PutAt (lane-corr (RC N xo)) k)
             → (MImaged N k e × ¬ Late′ N k) ⊎ (e ≡ skip × MPutAt N k)
    row-lane N xo y ly w (inj₁ (im , nl)) = inj₁ (img-lane N xo y ly w im , λ l → nl (lane-late→ xo y ly l))
    row-lane N xo y ly w (inj₂ (eq , pa)) = inj₂ (eq , putAt-lane N xo y ly pa)

    row-j : ∀ N {k e} → MJ.Jc N k e → Unpinned e → (MImaged N k e × ¬ Late′ N k) ⊎ (e ≡ skip × MPutAt N k)
    row-j N (Joining.val xo) un                    = inj₁ (img-mark N xo , mark-late xo)
    row-j N (Joining.step x₀) un                   = row-step N x₀ (CO.row→ N x₀ tt)
    row-j N (Joining.opin _) un                    = ⊥-elim un
    row-j N (Joining.oend x₀ d) un                 = inj₁ (img-end N x₀ d , end-late x₀)
    row-j N (Joining.opass x₀ nd) un               = inj₁ (img-pass N x₀ nd , end-late x₀)
    row-j N (Joining.lane xo _ (y , ly) _ w) un    = row-lane N xo y ly w (Corr.row→ (lane-corr (RC N xo)) y un)
    row-j N (Joining.lend xo _ (y , ly) _ _ d) un  = inj₁ (img-lend N xo y ly d , lane-end-late xo y ly)
    row-j N (Joining.lpass xo _ (y , ly) _ _ nd) un = inj₁ (img-lpass N xo y ly nd , lane-end-late xo y ly)
    row-j N (Joining.hand _ _ _ _ ()) un
    row-j N (Joining.left _ _ _ _ _) un            = ⊥-elim un
    row-j N (Joining.run () _) un
    row-j N (Joining.rend () _ _) un
    row-j N (Joining.rpass () _ _) un
    row-j N (Joining.rhand () _) un

    row→′ : ∀ N {k e} → TR (Pd (mergeᶠ nothing) N) k e → Unpinned e → (MImaged N k e × ¬ Late′ N k) ⊎ (e ≡ skip × MPutAt N k)
    row→′ N x un = row-j N (j→ x) un

    late-lane : ∀ N {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k
              → e ≡ skip × Corr.PutAt (lane-corr (RC N xo)) k → e ≡ skip × MPutAt N k
    late-lane N xo y ly (eq , pa) = eq , putAt-lane N xo y ly pa

    late-j : ∀ N {k e} → Late′ N k → MJ.Jc N k e → e ≡ skip × MPutAt N k
    late-j N l (Joining.val xo)    = ⊥-elim (mark-late xo l)
    late-j N l (Joining.step x₀)   = refl , putAt-src N x₀ (proj₂ (CO.late-put N (src-late→ x₀ l) x₀))
    late-j N l (Joining.opin x₀)   = ⊥-elim (pin-skip (proj₁ (CO.late-put N (src-late→ x₀ l) x₀)))
    late-j N l (Joining.oend x₀ _)  = ⊥-elim (end-late x₀ l)
    late-j N l (Joining.opass x₀ _) = ⊥-elim (end-late x₀ l)
    late-j N l (Joining.lane xo _ (y , ly) _ _) = late-lane N xo y ly (Corr.late-put (lane-corr (RC N xo)) (lane-late→ xo y ly l) y)
    late-j N l (Joining.lend xo _ (y , ly) _ _ _)  = ⊥-elim (lane-end-late xo y ly l)
    late-j N l (Joining.lpass xo _ (y , ly) _ _ _) = ⊥-elim (lane-end-late xo y ly l)
    late-j N l (Joining.hand _ _ _ _ ())
    late-j N l (Joining.left xo _ (y , ly) _ _) = ⊥-elim (pin-skip (proj₁ (Corr.late-put (lane-corr (RC N xo)) (lane-late→ xo y ly l) y)))
    late-j N l (Joining.run () _)
    late-j N l (Joining.rend () _ _)
    late-j N l (Joining.rpass () _ _)
    late-j N l (Joining.rhand () _)

    late-put′ : ∀ N {k e} → Late′ N k → TR (Pd (mergeᶠ nothing) N) k e → e ≡ skip × MPutAt N k
    late-put′ N l x = late-j N l (j→ x)

    -- A lane pin's connect bounds the values imaged before its elaborated
    -- pin: its own lane's as the lane says.
    bound-same : ∀ N {q a r p′ a₀ k₀ b} (xo : oM N q (out a)) → a₀ ≡ a
               → (∀ {k₀ b} → LM a (q ⊕ [ ix 1 ]) N k₀ (out b) → lφ (RC N xo) k₀ ≺ p′ → k₀ ≺ r)
               → LM a₀ (q ⊕ [ ix 1 ]) N k₀ (out b) → (q ⊕ [ ix 1 ]) ≺ k₀ → φ′ N k₀ ≺ p′ → k₀ ≺ r
    bound-same N {p′ = p′} xo refl bd y₀ ly₀ lt = bd y₀ (subst (_≺ p′) (lane-φ xo y₀ ly₀) lt)

    bound-at : ∀ N {q a r p′ q₀ a₀ k₀ b} (xo : oM N q (out a))
             → (∀ {k₀ b} → LM a (q ⊕ [ ix 1 ]) N k₀ (out b) → lφ (RC N xo) k₀ ≺ p′ → k₀ ≺ r)
             → q₀ ≡ q → oM N q₀ (out a₀) → LM a₀ (q₀ ⊕ [ ix 1 ]) N k₀ (out b) → (q₀ ⊕ [ ix 1 ]) ≺ k₀ → φ′ N k₀ ≺ p′ → k₀ ≺ r
    bound-at N xo bd refl xo₀ y₀ ly₀ lt = bound-same N xo (o-func xo₀ xo) bd y₀ ly₀ lt

    bound-j : ∀ N {q a k r l p′ k₀ b} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k
            → LM* a (st* N q) N l (pin p′) → lPut (RC N xo) k l
            → (∀ {k₀ b} → LM a (q ⊕ [ ix 1 ]) N k₀ (out b) → lφ (RC N xo) k₀ ≺ p′ → k₀ ≺ r)
            → MJ.Jc N k₀ (out b) → φ′ N k₀ ≺ p′ → k₀ ≺ r
    bound-j N {q} xo y ly y* pu bd (Joining.lane {q = q₀} xo₀ _ (y₀ , ly₀) _ _) lt =
      dec (q₀ ≟ᵖ q) (λ eq → bound-at N xo bd eq xo₀ y₀ ly₀ lt) (λ ne → pin-past-x N xo y ly y* pu xo₀ ne y₀ ly₀ lt)
    bound-j N xo y ly y* pu bd (Joining.run () _) lt

    pin-bound : ∀ N {q a k r l p′} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k
              → LM* a (st* N q) N l (pin p′) → lPut (RC N xo) k l
              → (∀ {k₀ b} → LM a (q ⊕ [ ix 1 ]) N k₀ (out b) → lφ (RC N xo) k₀ ≺ p′ → k₀ ≺ r)
              → ∀ {k₀ b} → TR (Pd (mergeᶠ nothing) N) k₀ (out b) → φ′ N k₀ ≺ p′ → k₀ ≺ r
    pin-bound N xo y ly y* pu bd x₀ lt = bound-j N xo y ly y* pu bd (j→ x₀) lt

    pin-at : ∀ N {q a k r} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k
           → Corr.PinAt (lane-corr (RC N xo)) k r → MPinAt N k r
    pin-at N xo y ly ((l , p′ , y* , pu , bd) , h) =
      (l , p′ , lane-row* N xo y* tt , lane-put← xo y ly pu , pin-bound N xo y ly y* pu bd) , homed-lane N xo y ly h

    pin-live : ∀ N {q a k r} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k
             → Live (TR (Pd (mergeᶠ nothing) N)) k → Live (LM a (q ⊕ [ ix 1 ]) N) k ⊎ (Σ Pos λ c → LM a (q ⊕ [ ix 1 ]) N c end × c ≺ k)
             → MPinAt N k r
    pin-live N xo y ly lv (inj₁ lv′)           = pin-at N xo y ly (Corr.pin→ (lane-corr (RC N xo)) y lv′)
    pin-live N xo y ly lv (inj₂ (c , yc , ck)) = pin-past-end N xo y ly yc ck lv

    pin-lane : ∀ N {q a k r} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k
             → Live (TR (Pd (mergeᶠ nothing) N)) k → MPinAt N k r
    pin-lane N {k = k} xo y ly lv = pin-live N xo y ly lv (live? (LaneRec.tab (RC N xo)) k)

    pin-j : ∀ N {k r} → TR (Pd (mergeᶠ nothing) N) k (pin r) → Live (TR (Pd (mergeᶠ nothing) N)) k → MJ.Jc N k (pin r) → MPinAt N k r
    pin-j N x lv (Joining.opin x₀)                = ⊥-elim (no-opin x x₀)
    pin-j N x lv (Joining.lane xo _ (y , ly) _ _) = pin-lane N xo y ly lv
    pin-j N x lv (Joining.left xo _ (y , ly) _ _) = pin-lane N xo y ly lv
    pin-j N x lv (Joining.run () _)

    pin→′ : ∀ N {k r} → TR (Pd (mergeᶠ nothing) N) k (pin r) → Live (TR (Pd (mergeᶠ nothing) N)) k → MPinAt N k r
    pin→′ N x lv = pin-j N x lv (j→ x)

    put-pair : ∀ N {k l k′ e′} → TR (Pd (mergeᶠ nothing) N) k skip → Put′ N k l → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
             → Pair N k k′ skip e′ → l ≼ φ′ N k′
    put-pair N {l = l} x pl x′ un′ nl′ lt (same xo y ly ee y′ ly′ ee′) =
      subst (l ≼_) (sym (lane-φ xo y′ ly′))
        (Corr.put-before (lane-corr (RC N xo)) (lane-at xo y ee pu) pu y′ (unp₀ ee′ un′) (lane-nl xo y′ ly′ nl′) lt)
      where pu = lane-put→ xo y ly pl
    put-pair N x pl x′ un′ nl′ lt (outer o o′) = put-before-o N x pl x′ un′ nl′ lt o o′
    put-pair N x pl x′ un′ nl′ lt (apart ap)   = put-before-x N x pl x′ un′ nl′ lt ap

    put-before′ : ∀ N {k l k′ e′} → TR (Pd (mergeᶠ nothing) N) k skip → Put′ N k l → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′ → l ≼ φ′ N k′
    put-before′ N x pl x′ un′ nl′ lt = put-pair N x pl x′ un′ nl′ lt (pair (part (j→ x)) (part (j→ x′)))

    pin-pair : ∀ N {k r l k′ e′} → TR (Pd (mergeᶠ nothing) N) k (pin r) → Put′ N k l → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
             → Pair N k k′ (pin r) e′ → l ≼ φ′ N k′
    pin-pair N {l = l} x pl x′ un′ nl′ lt (same xo y ly ee y′ ly′ ee′) =
      subst (l ≼_) (sym (lane-φ xo y′ ly′))
        (Corr.pin-before (lane-corr (RC N xo)) (lane-at xo y ee pu) pu y′ (unp₀ ee′ un′) (lane-nl xo y′ ly′ nl′) lt)
      where pu = lane-put→ xo y ly pl
    pin-pair N x pl x′ un′ nl′ lt (outer o _) = ⊥-elim (pin-not-outer x o)
    pin-pair N x pl x′ un′ nl′ lt (apart ap)  = pin-before-x N x pl x′ un′ nl′ lt ap

    pin-before′ : ∀ N {k r l k′ e′} → TR (Pd (mergeᶠ nothing) N) k (pin r) → Put′ N k l → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′ → l ≼ φ′ N k′
    pin-before′ N x pl x′ un′ nl′ lt = pin-pair N x pl x′ un′ nl′ lt (pair (part (j→ x)) (part (j→ x′)))

    -- What an elaborated row shows, read back to the merge.
    Back : ℕ → Pos → Ev (IE B) → Set
    Back N l e′ = Σ Pos λ k → Σ (Ev B) λ e → l ≡ φ′ N k × TR (Pd (mergeᶠ nothing) N) k e × Unpinned e × ¬ Late′ N k × Matches e e′

    LaneOf : ℕ → Pos → Ev (IE B) → Set
    LaneOf N l e′ = Σ Pos λ q → Σ A λ a → Σ (oM N q (out a)) λ _ → LM* a (st* N q) N l e′

    shown-at : ∀ N {q a l e′} (xo : oM N q (out a)) → Work e′
             → (Σ Pos λ k → Σ (Ev B) λ e → l ≡ lφ (RC N xo) k × LM a (q ⊕ [ ix 1 ]) N k e × Unpinned e × ¬ RL (RC N xo) k × Matches e e′)
             → Back N l e′
    shown-at N xo w (k , e , eq , yk , un , nl , mt) =
      k , e , trans eq (sym (lane-φ xo yk lt)) , j← (Joining.lane xo tt (yk , lt) (λ ()) (work← w mt)) un , un
        , (λ l → nl (lane-late→ xo yk lt l)) , mt
      where lt = lane-past N xo yk

    shown-of : ∀ N {l e′} → Shown (One valuesOf) e′ → Work e′ → LaneOf N l e′ → Back N l e′
    shown-of N sh w (q , a , xo , y*′) = shown-at N xo w (Corr.shown← (lane-corr (RC N xo)) y*′ sh)

    shown-lane : ∀ N {q* a* l e′} → oM* N q* (out a*) → LM* a* (q* ⊕ [ ix 1 ]) N l e′ → Shown (One valuesOf) e′ → Work e′ → Back N l e′
    shown-lane N xo* y* sh w = shown-of N sh w (lane-of* N xo* y*)

    lend-end : ∀ N {q a l} (xo : oM N q (out a)) → MJ*.J.Done N l → ∀ k {e} → l ≡ lφ (RC N xo) k → LM a (q ⊕ [ ix 1 ]) N k e
             → Unpinned e → ¬ RL (RC N xo) k → Matches e end → e ≡ end → Back N l end
    lend-end N xo d* k eq yk un nl mt refl =
      k , end , trans eq (sym (lane-φ xo yk lt))
        , j← (Joining.lend xo tt (yk , lt) (λ ()) (λ ()) (Equivalence.from (done-lane N xo yk lt) (subst (MJ*.J.Done N) eq d*))) tt , tt
        , (λ l′ → nl (lane-late→ xo yk lt l′)) , mt
      where lt = lane-past N xo yk

    lend-at : ∀ N {q a l} (xo : oM N q (out a)) → MJ*.J.Done N l
            → (Σ Pos λ k → Σ (Ev B) λ e → l ≡ lφ (RC N xo) k × LM a (q ⊕ [ ix 1 ]) N k e × Unpinned e × ¬ RL (RC N xo) k × Matches e end)
            → Back N l end
    lend-at N xo d* (k , e , eq , yk , un , nl , mt) = lend-end N xo d* k eq yk un nl mt (ends un mt)

    lend-of : ∀ N {l} → MJ*.J.Done N l → LaneOf N l end → Back N l end
    lend-of N d* (q , a , xo , y*′) = lend-at N xo d* (Corr.shown← (lane-corr (RC N xo)) y*′ tt)

    shown-lend : ∀ N {q* a* l} → oM* N q* (out a*) → LM* a* (q* ⊕ [ ix 1 ]) N l end → MJ*.J.Done N l → Back N l end
    shown-lend N xo* y* d* = lend-of N d* (lane-of* N xo* y*)

    shown-end : ∀ N {l} → MJ*.J.Done N l → (Σ Pos λ c → oM N c end × l ≡ srcφ N c) → Back N l end
    shown-end N d* (c , xc , refl) =
      c , end , sym (mg-φ-src N xc (λ ()) tt) , j← (Joining.oend xc (Equivalence.from (done-src N xc) d*)) tt , tt , end-late xc , m-ee {B}

    shown-j : ∀ N {l e′} → Shown (One valuesOf) e′ → MJ*.Jc N l e′ → Back N l e′
    shown-j N sh (Joining.val _)     = ⊥-elim sh
    shown-j N sh (Joining.step _)    = ⊥-elim sh
    shown-j N sh (Joining.opin _)    = ⊥-elim sh
    shown-j N sh (Joining.opass _ _) = ⊥-elim sh
    shown-j N sh (Joining.oend x* d*) = shown-end N d* (each-end← N x*)
    shown-j N sh (Joining.lane xo* _ (y* , _) _ w)    = shown-lane N xo* y* sh w
    shown-j N sh (Joining.lend xo* _ (y* , _) _ _ d*) = shown-lend N xo* y* d*
    shown-j N sh (Joining.lpass _ _ _ _ _ _) = ⊥-elim sh
    shown-j N sh (Joining.hand _ _ _ _ ())
    shown-j N sh (Joining.left _ _ _ _ _)    = ⊥-elim sh
    shown-j N sh (Joining.run () _)
    shown-j N sh (Joining.rend () _ _)
    shown-j N sh (Joining.rpass () _ _)
    shown-j N sh (Joining.rhand () _)

    shown←′ : ∀ N {l e′} → TR (Q′ N) l e′ → Shown (One valuesOf) e′ → Back N l e′
    shown←′ N y sh = shown-j N sh (j*→ y)


    mono-pair : ∀ N {k k′ e e′} → TR (Pd (mergeᶠ nothing) N) k e → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′
              → Pair N k k′ e e′ → φ′ N k ≺ φ′ N k′
    mono-pair N x x′ un un′ nl nl′ lt (same xo y ly ee y′ ly′ ee′) =
      subst₂ _≺_ (sym (lane-φ xo y ly)) (sym (lane-φ xo y′ ly′))
        (Corr.mono (lane-corr (RC N xo)) y y′ (unp₀ ee un) (unp₀ ee′ un′) (lane-nl xo y ly nl) (lane-nl xo y′ ly′ nl′) lt)
    mono-pair N x x′ un un′ nl nl′ lt (outer o o′) = mono-o N x x′ un un′ nl nl′ lt o o′
    mono-pair N x x′ un un′ nl nl′ lt (apart ap)   = mono-x N x x′ un un′ nl nl′ lt ap

    mono′ : ∀ N {k k′ e e′} → TR (Pd (mergeᶠ nothing) N) k e → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′ → φ′ N k ≺ φ′ N k′
    mono′ N x x′ un un′ nl nl′ lt = mono-pair N x x′ un un′ nl nl′ lt (pair (part (j→ x)) (part (j→ x′)))

    inst-pair : ∀ N {k k′ e e′} → TR (Pd (mergeᶠ nothing) N) k e → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
              → Pair N k k′ e e′ → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
    inst-pair N x x′ un un′ nl nl′ (same xo y ly ee y′ ly′ ee′) =
      ⇔-subst (cong instantOf (sym (lane-φ xo y ly))) (cong instantOf (sym (lane-φ xo y′ ly′))) refl refl
        (Corr.inst (lane-corr (RC N xo)) y y′ (unp₀ ee un) (unp₀ ee′ un′) (lane-nl xo y ly nl) (lane-nl xo y′ ly′ nl′))
    inst-pair N x x′ un un′ nl nl′ (outer o o′) = inst-o N x x′ un un′ nl nl′ o o′
    inst-pair N x x′ un un′ nl nl′ (apart ap)   = inst-x N x x′ un un′ nl nl′ ap

    inst′ : ∀ N {k k′ e e′} → TR (Pd (mergeᶠ nothing) N) k e → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
          → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
    inst′ N x x′ un un′ nl nl′ = inst-pair N x x′ un un′ nl nl′ (pair (part (j→ x)) (part (j→ x′)))

    home-part : ∀ N {k e} → Unpinned e → ¬ Late′ N k → Part N k e → (instantOf (φ′ N k) ≡ instantOf c₁ ⇔ instantOf k ≡ instantOf p)
    home-part N un nl (pmark {q} xo) =
      ⇔-subst (sym (trans (cong instantOf (mg-φ-mark N xo)) (trans (inst-⊕ (val* N q) [ ix 0 ]) (inst-ˡ (RO.φ N q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])))))
        (sym ic₁) (sym (inst-⊕ q [ ix 0 ])) refl
        (CO.home N xo tt (nl-ev (RO.corr N) xo (λ ())))
    home-part N un nl (psrc {k} x₀ ne up) =
      ⇔-subst (sym (trans (cong instantOf (mg-φ-src N x₀ ne (up un))) (src-inst N (RO.φ N k)))) (sym ic₁) refl refl
        (CO.home N x₀ (up un) (λ l → nl (src-late← x₀ l)))
    home-part N un nl (plane xo y ly ee) =
      ⇔-subst (cong instantOf (sym (lane-φ xo y ly))) refl refl refl (home-lane N xo y ly (unp₀ ee un) (lane-nl xo y ly nl))

    home′ : ∀ N {k e} → TR (Pd (mergeᶠ nothing) N) k e → Unpinned e → ¬ Late′ N k → (instantOf (φ′ N k) ≡ instantOf c₁ ⇔ instantOf k ≡ instantOf p)
    home′ N x un nl = home-part N un nl (part (j→ x))

    -- A LANE ROW LEADING ITS LANE'S INSTANT, placed in the merge's: the
    -- least unpinned merge row of its instant leads the merge's, imaged
    -- with the instant's image; or it is put, homed only in the
    -- subscription's instant, which the lane row's image then shares.
    place-lead : ∀ N {q a k e m} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e
               → ¬ RL (RC N xo) k → Corr.Imaged (lane-corr (RC N xo)) k e → instantOf (lφ (RC N xo) k) ≡ instantOf m → MPlace N m
    place-lead N {k = k} {m = m} xo y ly un nl im ie = from-row (lane-merge N xo y un nl im)
      where
        ik : instantOf (φ′ N k) ≡ instantOf m
        ik = trans (cong instantOf (lane-φ xo y ly)) ie

        Low : Set
        Low = Σ Pos λ m₀ → Σ (Ev B) λ e₀ → TR (Pd (mergeᶠ nothing) N) m₀ e₀ × InInst k m₀ e₀
              × (∀ {k′ e′} → TR (Pd (mergeᶠ nothing) N) k′ e′ → InInst k k′ e′ → m₀ ≼ k′)

        at : ∀ {e₁} → TR (Pd (mergeᶠ nothing) N) k e₁ → Unpinned e₁ → ¬ Late′ N k → ∀ {m₀ e₀} → TR (Pd (mergeᶠ nothing) N) m₀ e₀
           → Unpinned e₀ → instantOf m₀ ≡ instantOf k → (∀ {k′ e′} → TR (Pd (mergeᶠ nothing) N) k′ e′ → InInst k k′ e′ → m₀ ≼ k′)
           → (MImaged N m₀ e₀ × ¬ Late′ N m₀) ⊎ (e₀ ≡ skip × MPutAt N m₀) → MPlace N m
        at x₁ un₁ nl₁ {m₀} {e₀} x₀ un₀ i₀ lo (inj₁ (im₀ , nl₀)) =
          inj₂ (m₀ , e₀ , x₀ , un₀ , nl₀ , im₀ , inj₂ (λ x′ un′ i′ → lo x′ (un′ , trans i′ i₀))
               , trans (Equivalence.from (inst′ N x₀ x₁ un₀ un₁ nl₀ nl₁) i₀) ik)
        at x₁ un₁ nl₁ x₀ un₀ i₀ lo (inj₂ (_ , _ , inj₁ ip)) =
          inj₁ (trans (sym ik) (Equivalence.from (home′ N x₁ un₁ nl₁) (trans (sym i₀) ip)))
        at x₁ un₁ nl₁ x₀ un₀ i₀ lo (inj₂ (_ , _ , inj₂ (_ , _ , x′ , un′ , _ , _ , lt , i′))) = ⊥-elim (lo x′ (un′ , trans i′ i₀) lt)

        from-low : ∀ {e₁} → TR (Pd (mergeᶠ nothing) N) k e₁ → Unpinned e₁ → ¬ Late′ N k → Low → MPlace N m
        from-low x₁ un₁ nl₁ (_ , _ , x₀ , (un₀ , i₀) , lo) = at x₁ un₁ nl₁ x₀ un₀ i₀ lo (row→′ N x₀ un₀)

        from-row : MRow N k → MPlace N m
        from-row (_ , x₁ , un₁ , nl₁ , _) = from-low x₁ un₁ nl₁ (least-tr (Pd (mergeᶠ nothing) N) (InInst k) (in-inst? k) x₁ (un₁ , refl))

    -- A value's marker places what lies past its elaborated lane's
    -- subscription in its instant.
    place-mark : ∀ N {q a m} → oM N q (out a) → (val* N q ⊕ [ ix 0 ]) ≼ m → instantOf (val* N q) ≡ instantOf m → MPlace N m
    place-mark N {q} {m = m} xo le ie =
      inj₂ (q ⊕ [ ix 0 ] , skip , j← (Joining.val xo) tt , tt , mark-late xo , img-mark N xo
           , inj₁ (subst (_≼ m) (sym (mg-φ-mark N xo)) le)
           , trans (cong instantOf (mg-φ-mark N xo)) (trans (inst-⊕ (val* N q) [ ix 0 ]) ie))

    place-v : ∀ N {q*} → (Σ Pos λ q → Σ A λ a → oM N q (out a) × q* ≡ val* N q) → MPlace N (q* ⊕ [ ix 0 ])
    place-v N (q , a , xo , refl) = place-mark N {m = val* N q ⊕ [ ix 0 ]} xo (≼-refl {val* N q ⊕ [ ix 0 ]}) (sym (inst-⊕ (val* N q) [ ix 0 ]))

    place-val : ∀ N {q* a*} → oM* N q* (out a*) → MPlace N (q* ⊕ [ ix 0 ])
    place-val N xo* = place-v N (mg-val← N xo*)

    place-row : ∀ N {q a k e₀ m} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e₀
              → lφ (RC N xo) k ≼ m → instantOf (lφ (RC N xo) k) ≡ instantOf m → MRow N k → MPlace N m
    place-row N {k = k} {m = m} xo yk le ie (e₁ , x₁ , un₁ , nl₁ , im₁) =
      inj₂ (k , e₁ , x₁ , un₁ , nl₁ , im₁ , inj₁ (subst (_≼ m) (sym (lane-φ xo yk lt)) le)
           , subst (λ z → instantOf z ≡ instantOf m) (sym (lane-φ xo yk lt)) ie)
      where lt = lane-past N xo yk

    place-in : ∀ N {q a m e*} (xo : oM N q (out a)) → LM* a (st* N q) N m e*
             → instantOf m ≡ instantOf (st* N q)
               ⊎ Σ Pos (λ k → Σ (Ev B) λ e → LM a (q ⊕ [ ix 1 ]) N k e × Unpinned e × ¬ RL (RC N xo) k × Corr.Imaged (lane-corr (RC N xo)) k e
                   × (lφ (RC N xo) k ≼ m ⊎ Corr.Leads (lane-corr (RC N xo)) k) × instantOf (lφ (RC N xo) k) ≡ instantOf m)
             → MPlace N m
    place-in N {q} {m = m} xo y*′ (inj₁ ie) =
      place-mark N {m = m} xo (≺→≼ {val* N q ⊕ [ ix 0 ]} {m} (≺-trans {val* N q ⊕ [ ix 0 ]} {st* N q} {m} (ticks (val* N q) 0) (lane-past* N xo y*′)))
        (trans (sym (inst-⊕ (val* N q) [ ix 1 ])) (sym ie))
    place-in N {m = m} xo y*′ (inj₂ (k , e , yk , un , nl , im , inj₂ _ , ie)) = place-lead N {m = m} xo yk (lane-past N xo yk) un nl im ie
    place-in N {m = m} xo y*′ (inj₂ (k , e , yk , un , nl , im , inj₁ le , ie)) = place-row N {m = m} xo yk le ie (lane-merge N xo yk un nl im)

    place-live : ∀ N {q a m e*} (xo : oM N q (out a)) → LM* a (st* N q) N m e* → Live (TR (Q′ N)) m
               → Live (LM* a (st* N q) N) m ⊎ (Σ Pos λ c → LM* a (st* N q) N c end × c ≺ m) → MPlace N m
    place-live N xo y*′ lv (inj₁ lv′)           = place-in N xo y*′ (Corr.place (lane-corr (RC N xo)) y*′ lv′)
    place-live N xo y*′ lv (inj₂ (c , yc , cm)) = place-past-end N xo y*′ yc cm lv

    place-of : ∀ N {m e*} → Live (TR (Q′ N)) m → LaneOf N m e* → MPlace N m
    place-of N {m} lv (q , a , xo , y*′) = place-live N xo y*′ lv (live? (Tab n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c (st* N q) N) m)

    place-lane : ∀ N {q* a* m e*} → oM* N q* (out a*) → LM* a* (q* ⊕ [ ix 1 ]) N m e* → Live (TR (Q′ N)) m → MPlace N m
    place-lane N xo* y* lv = place-of N lv (lane-of* N xo* y*)

    place-j : ∀ N {m e′} → Live (TR (Q′ N)) m → MJ*.Jc N m e′ → MPlace N m
    place-j N lv (Joining.val xo*)                    = place-val N xo*
    place-j N lv (Joining.step x*)                    = place-each N x* lv
    place-j N lv (Joining.opin x*)                    = place-each N x* lv
    place-j N lv (Joining.oend x* _)                  = place-each N x* lv
    place-j N lv (Joining.opass x* _)                 = place-each N x* lv
    place-j N lv (Joining.lane xo* _ (y* , _) _ _)    = place-lane N xo* y* lv
    place-j N lv (Joining.lend xo* _ (y* , _) _ _ _)  = place-lane N xo* y* lv
    place-j N lv (Joining.lpass xo* _ (y* , _) _ _ _) = place-lane N xo* y* lv
    place-j N lv (Joining.hand _ _ _ _ ())
    place-j N lv (Joining.left xo* _ (y* , _) _ _)    = place-lane N xo* y* lv
    place-j N lv (Joining.run () _)
    place-j N lv (Joining.rend () _ _)
    place-j N lv (Joining.rpass () _ _)
    place-j N lv (Joining.rhand () _)

    place′ : ∀ N {m e′} → TR (Q′ N) m e′ → Live (TR (Q′ N)) m → MPlace N m
    place′ N y lv = place-j N lv (j*→ y)

    mg-corr : ∀ N → Corr {B} p c₁ (φ′ N) (Put′ N) (Late′ N) (TR (Pd (mergeᶠ nothing) N)) (TR (Q′ N))
    mg-corr N = record
      { row→ = row→′ N ; late-put = late-put′ N ; pin→ = pin→′ N ; put-before = put-before′ N ; pin-before = pin-before′ N
      ; shown← = shown←′ N ; place = place′ N ; mono = mono′ N ; inst = inst′ N ; home = home′ N }
