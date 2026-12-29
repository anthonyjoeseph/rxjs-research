{-# OPTIONS --safe --guardedness #-}

-- A JOINER'S PARTS IN ORDER, over any seating of its lanes
-- (`SeatParts`): two rows of different parts order as their parts lie
-- under the join, given how the seating orders its lanes (`SeatOrdOf`),
-- and the join's images lie after its subscription.
module simultaneous.MergeParts where

open import Data.Bool using (true; false; T; if_then_else_)
open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (nothing; is-just)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; _≟ⁱ_; ix; sub; _⊕_)
open import simultaneous.PosDown using (as-ah)
open import simultaneous.Instants using (_≺ⁱ_; ≺-instant; instant-≺; btw)
open import Relation.Nullary using (yes; no)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; pin; _≼_; _≺_; Ev; out; skip; end; module Joining)
open import simultaneous.Readings using (instantOf)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼; ⊑-snoc⁺; ⊑-trans; ⊕-identityʳ)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-absurd; ≼-refl; ≼-trans; ticks; ≺→≼; ≺-≼-≺; ≼-split; ≺-ext; ≼-or-≻)
open import denotation.Laws.BoundedInv using (first-child)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; Corr; nl-ev)
open import simultaneous.TableKit using (TR; m-ss; m-ee; ends) renaming (M to Matches)
open import simultaneous.TablePos using (asRow; asPut; Ren; _⊕ˡ_; ⊑-⊕ˡ; inst-ˡ; Twin; Ahead; twin-sym; twin-ext; ord-ext; ord-back)
open import simultaneous.TableDen using (Admits; Aligned; tab-func)
open import simultaneous.TableFair using (LinkedOn; Fair)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps; Out; RestAt; rel-twin; rel-pre)
open import simultaneous.LaneEndSched using (laneX; readerR)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)
open import denotation.Up using (up)
open import Data.List.Relation.Unary.Any using () renaming (map to any-map)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.SeatUnder using (module SeatUnder)
open import simultaneous.MergeCorr using (dec; skip-out; ⇔-subst; module MergeCorr)
open import simultaneous.Budget using (Tab)

-- Between a row and one at or after it of its instant, only that instant.
btw≼ : ∀ a x b → a ≺ x → x ≼ b → instantOf a ≡ instantOf b → instantOf x ≡ instantOf a
btw≼ a x b ax xb ab with instantOf x ≟ⁱ instantOf a
... | yes e = e
... | no ne = ⊥-elim (xb (instant-≺ b x (subst (_≺ⁱ instantOf x) ab (≺-instant a x ax (λ e → ne (sym e))))))

-- Before a position's first child: before the position, or it.
below-mark : ∀ {k c} → k ≺ (c ⊕ [ ix 0 ]) → k ≺ c ⊎ k ≡ c
below-mark {k} {c} lt with ≼-or-≻ k c
... | inj₁ le = ≼-split {k} {c} le
... | inj₂ gt = ⊥-elim (first-child c {k} gt lt)

module MergeParts {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ ρι ρ* env p p* ad ad* hiding (∧-l; ∧-r; outᵇ-t; outAt-t; outAt-E)

  -- A SEATING'S ORDER: what orders its lanes against the joiner's other
  -- parts, each lane seen from its own subscription pair.  The source's
  -- rows are fair to every lane (`src-clear`), a value as its marker; of
  -- two lanes, one's rows and hand-offs are fair to the other's
  -- subscription, or that other's are to its (`lanes-hang`): it is queued
  -- under the other's end; a lane subscribes after the joiner, in its
  -- instant as the joiner's image is in its own (`sub-after`,
  -- `sub-inst`); and a lane's seat's row is imaged in its elaborated
  -- subscription's instant (`seat-img`).
  --
  -- A value is kept only as its marker: a queued lane subscribes under the
  -- row of the value its chain begins at.  An end handed off is kept only
  -- as its hand-off's row: whatever it handed off to subscribes under it.
  module SeatOrdOf (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
                   (open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC))
                   (Sg : Seating) (J : Seated.Joiner Sg) where
    open Seating Sg public
    open Seated Sg public using (RS; RS*; HandAt; module Joins)
    open Joins J public

    -- A value's lane.
    RC : ∀ {q a} → oM q (out a) → LaneRec
    RC = RC′

    -- A lane's put, the lane's own read one label down, its landing a
    -- row of the elaborated lane.
    lput-xr : ∀ {R : LaneRec} {k l} → lPut R k l
            → Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane R)) k l′ × Σ _ (TR (LaneRec.tab* R) l′) × Σ Label λ x → l ≡ l′ ⊕ [ x ]
    lput-xr ((l′ , pu , _ , inj₁ e , e* , r , _) , _) = l′ , pu , (e* , r) , _ , e
    lput-xr ((l′ , pu , _ , inj₂ e , e* , r , _) , _) = l′ , pu , (e* , r) , _ , e

    lput-x : ∀ {R : LaneRec} {k l} → lPut R k l → Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane R)) k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]
    lput-x {R} {k} {l} pl = proj₁ w , proj₁ (proj₂ w) , proj₂ (proj₂ (proj₂ w))
      where w = lput-xr {R} {k} {l} pl

    open SeatUnder.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk plain using (SrcClear; Clear; Under)

    record SeatOrd : Set₁ where
      no-eta-equality
      field
        src-clear : ∀ {q a} (xo : oM q (out a)) → SrcClear (RS xo) (laneX (RS* xo))
        lanes-hang : ∀ {q a q′ a′} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → ¬ q′ ≡ q
                   → Clear xo′ (RS xo) (laneX (RS* xo)) ⊎ Under xo′ xo
        sub-after : ∀ {q a} (xo : oM q (out a)) → p ≺ RS xo × c₁ ≺ laneX (RS* xo)
        sub-inst : ∀ {q a} (xo : oM q (out a)) → (instantOf (RS xo) ≡ instantOf p ⇔ instantOf (laneX (RS* xo)) ≡ instantOf c₁)
        seat-img : ∀ {q a} (xo : oM q (out a)) → instantOf (φ′ (LaneRec.seat (RC xo) ⊕ [ ix 0 ])) ≡ instantOf (RS* xo)

  -- A JOINER'S PARTS, ORDERED, given its seating's order.
  module SeatParts (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
                   (Sg : MergeCorr.Joiners.Seating n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg)
                   (SO : SeatOrdOf.SeatOrd Os Ls al lk Sg J) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC)
    open SeatOrdOf Os Ls al lk Sg J hiding (lput-xr; lput-x)
    open SeatOrdOf Os Ls al lk Sg J using (lput-xr; lput-x) public
    module SO = SeatOrd SO
    open SeatUnder.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk plain hiding (RC; RS; RS*) public

    open LaneCorr.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls using (lane-corr)
    open LaneCorr.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls using (lZs; lφ-ˡ; lzs-sub) public
    private module RL′ (L : LaneRec) = RestAt (Out.rest (LaneRec.lane L))

    -- A joiner row lies under no later one.
    mg-pre : ∀ {k k′ e e′} → TR (Pd op) k e → TR (Pd op) k′ e′ → k ≺ k′ → ¬ k ⊑ k′
    mg-pre {k = k} x x′ lt ([] , eq)     = ≺-irrefl {k} (subst (k ≺_) (trans eq (⊕-identityʳ k)) lt)
    mg-pre x x′ lt (_ ∷ _ , refl) = pd-flat {op} x x′

    pin-not-outer : ∀ {k r} → TR (Pd op) k (pin r) → OuterAt k → ⊥
    pin-not-outer x o = pin-not-j x o (j→ x)

    ----------------------------------------------------------------------
    -- THE PARTS' ORDER AMONG THEMSELVES.  An outer row lies over its
    -- source row (`Base`): the row itself, read through the shared hot,
    -- or its value's marker, under its elaborated value; two outer rows
    -- order as their source rows do (`rel-twin`).  A lane's rows order
    -- against the rows fair to it as its record says (`RestAt.twin`,
    -- `RestAt.put-ahead`); which rows are fair to it is its seating's
    -- order (`SeatOrd`).

    -- Where `each` shows the shared hot's row at `l`, as labels under it.
    srcZs : Pos → List Label
    srcZs l = if outAt (Tab n s* ρ*s sp*) l then sub c₁ ∷ ix 0 ∷ [] else sub c₁ ∷ []

    srcAt-ˡ : ∀ l → srcAt l ≡ l ⊕ˡ srcZs l
    srcAt-ˡ l = go (outAt (Tab n s* ρ*s sp*) l)
      where
        go : ∀ b → (if b then (l ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else l ⊕ [ sub c₁ ]) ≡ l ⊕ˡ (if b then sub c₁ ∷ ix 0 ∷ [] else sub c₁ ∷ [])
        go true  = refl
        go false = refl

    -- A value's image read out of the shared hot.
    img-out : ∀ {l e′} {Z : IE A → Set} → S* l e′ → (Σ (IE A) λ v → e′ ≡ out v × Z v) → Σ (IE A) λ v → S* l (out v)
    img-out y (v , refl , _) = v , y

    val-img : ∀ {q a} → oM q (out a) → Σ (IE A) λ v → S* (RO.φ q) (out v)
    val-img xo with CO.row→ xo tt
    ... | inj₁ ((_ , y , mt) , _) = img-out y (proj₁ mt tt)
    ... | inj₂ (() , _)

    -- An outer row's source row, and how the row and its image lie under it.
    Kind : Pos → Ev A → List Label → List Label → Set
    Kind b e₀ zs zs* = (zs ≡ [] × zs* ≡ srcZs (RO.φ b) × (∀ {a} → ¬ e₀ ≡ out a))
                       ⊎ (zs ≡ ix 0 ∷ [] × zs* ≡ sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ [] × Σ A λ a → e₀ ≡ out a)

    data Base (k : Pos) : Set where
      base : ∀ b (e₀ : Ev A) → oM b e₀ → Unpinned e₀ → ¬ RO.Late b → ∀ zs zs* → k ≡ b ⊕ˡ zs → φ′ k ≡ RO.φ b ⊕ˡ zs*
           → Kind b e₀ zs zs* → Base k

    -- A merge row on a source row is unpinned as the source's.
    un-part : ∀ {k e e₀} → Part k e → Unpinned e → oM k e₀ → (∀ {a} → ¬ e₀ ≡ out a) → Unpinned e₀
    un-part (pmark xo) un x₀ ne         = ⊥-elim (RO.flat xo x₀)
    un-part (psrc x′ ne′ up) un x₀ ne   = subst Unpinned (RO.func x′ x₀) (up un)
    un-part (plane xo y ly ee _) un x₀ ne = ⊥-elim (held-apart xo y ly (inj₁ (_ , x₀ , ne)))
    un-part (phand xo y _ _ _ h) un x₀ ne = ⊥-elim (hand-not-src xo y h x₀)

    obase : ∀ {k e} → TR (Pd op) k e → Unpinned e → ¬ Late′ k → OuterAt k → Base k
    obase {k} x un nl (inj₁ (e₀ , x₀ , ne)) =
      base k e₀ x₀ u₀ (λ l → nl (src-late← x₀ l)) [] (srcZs (RO.φ k)) refl (trans (mg-φ-src x₀ ne u₀) (srcAt-ˡ (RO.φ k)))
           (inj₁ (refl , refl , ne))
      where u₀ = un-part (part (j→ x)) un x₀ ne
    obase x un nl (inj₂ (q , a , xo , refl)) =
      base q (out a) xo tt (nl-ev RO.corr xo (λ ())) (ix 0 ∷ []) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []) refl (mg-φ-mark xo)
           (inj₂ (refl , refl , a , refl))

    -- One source row is the base of one outer row.
    base-one : ∀ {b e₀ e₀′ zs zs* zs′ zs*′} → oM b e₀ → oM b e₀′ → Kind b e₀ zs zs* → Kind b e₀′ zs′ zs*′ → zs ≡ zs′
    base-one x x′ (inj₁ (refl , _ , _)) (inj₁ (refl , _ , _))    = refl
    base-one x x′ (inj₁ (_ , _ , ne)) (inj₂ (_ , _ , _ , refl))   = ⊥-elim (ne (RO.func x x′))
    base-one x x′ (inj₂ (_ , _ , _ , refl)) (inj₁ (_ , _ , ne))   = ⊥-elim (ne (RO.func x′ x))
    base-one x x′ (inj₂ (refl , _ , _)) (inj₂ (refl , _ , _))    = refl

    one-base : ∀ {k k′ b b′ e₀ e₀′ zs zs* zs′ zs*′} → b ≡ b′ → oM b e₀ → oM b′ e₀′ → Kind b e₀ zs zs* → Kind b′ e₀′ zs′ zs*′
             → k ≡ b ⊕ˡ zs → k′ ≡ b′ ⊕ˡ zs′ → k ≺ k′ → ⊥
    one-base {b = b} {zs′ = zs′} refl x x′ kd kd′ refl refl lt =
      ≺-irrefl {b ⊕ˡ zs′} (subst (λ z → (b ⊕ˡ z) ≺ (b ⊕ˡ zs′)) (base-one x x′ kd kd′) lt)

    mono-b : ∀ {k k′} → Base k → Base k′ → k ≺ k′ → φ′ k ≺ φ′ k′
    mono-b (base b e₀ x u nl zs zs* at img kd) (base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ kd′) lt =
      dec (b ≟ᵖ b′)
        (λ eq → ⊥-elim (one-base eq x x′ kd kd′ at at′ lt))
        (λ ne → subst₂ _≺_ (sym img) (sym img′)
                  (Equivalence.to (proj₁ (twin-ext zs zs* zs′ zs*′ (rel-twin (Out.rest Os) x x′ u u′ nl nl′ ne))) (subst₂ _≺_ at at′ lt)))

    -- A position's instant is its source row's.
    ins : ∀ {y z} zs → y ≡ z ⊕ˡ zs → instantOf z ≡ instantOf y
    ins {z = z} zs eq = sym (trans (cong instantOf eq) (inst-ˡ z zs))

    inst-b : ∀ {k k′} → Base k → Base k′ → (instantOf (φ′ k) ≡ instantOf (φ′ k′) ⇔ instantOf k ≡ instantOf k′)
    inst-b (base b e₀ x u nl zs zs* at img _) (base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ _) =
      ⇔-subst (ins zs* img) (ins zs*′ img′) (ins zs at) (ins zs′ at′) (CO.inst x x′ u u′ nl nl′)

    mono-o : ∀ {k k′ e e′} → TR (Pd op) k e → TR (Pd op) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′ → k ≺ k′
           → OuterAt k → OuterAt k′ → φ′ k ≺ φ′ k′
    mono-o x x′ un un′ nl nl′ lt o o′ = mono-b (obase x un nl o) (obase x′ un′ nl′ o′) lt

    inst-o : ∀ {k k′ e e′} → TR (Pd op) k e → TR (Pd op) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′
           → OuterAt k → OuterAt k′ → (instantOf (φ′ k) ≡ instantOf (φ′ k′) ⇔ instantOf k ≡ instantOf k′)
    inst-o x x′ un un′ nl nl′ o o′ = inst-b (obase x un nl o) (obase x′ un′ nl′ o′)

    -- An outer row is held by no lane, and lies under no lane's end: its
    -- put is its source row's.
    outer-unheld : ∀ {k} → OuterAt k → holder Seats k ≡ nothing
    outer-unheld (inj₁ (_ , x , _))           = mg-unheld x
    outer-unheld (inj₂ (_ , _ , xo , refl)) = mg-mark-unheld xo

    outer-ends : ∀ {k} → OuterAt k → ends-above k Seats ≡ nothing
    outer-ends (inj₁ (_ , x , _))           = src-end-above x
    outer-ends (inj₂ (_ , _ , xo , refl)) = mark-end-above xo

    SrcPut : Pos → Pos → Set
    SrcPut k l = Σ Pos λ l′ → oM k skip × RO.Put k l′ × l ≡ srcAt l′ × Σ _ (S* l′)

    outer-put : ∀ {k l} → OuterAt k → Put′ k l → SrcPut k l
    outer-put {k} {l} o pl = unh (subst (putAt k l) (outer-unheld o) pl) (outer-ends o)
      where
        unh : putAt k l nothing → ends-above k Seats ≡ nothing → SrcPut k l
        unh (inj₁ r) _                = r
        unh (inj₂ (ij , _)) en       = ⊥-elim (subst (λ m → T (is-just m)) en ij)

    -- Any source row's put is the source's.
    src-put : ∀ {k e l} → oM k e → Put′ k l → SrcPut k l
    src-put {k} {l = l} x pl = unh (subst (putAt k l) (mg-unheld x) pl) (src-end-above x)
      where
        unh : putAt k l nothing → ends-above k Seats ≡ nothing → SrcPut k l
        unh (inj₁ r) _          = r
        unh (inj₂ (ij , _)) en = ⊥-elim (subst (λ m → T (is-just m)) en ij)

    -- A source put before a later outer row's source row.
    not-base : ∀ {k b′ e₀′ zs′ zs*′ k′} → oM k skip → oM b′ e₀′ → Kind b′ e₀′ zs′ zs*′ → k′ ≡ b′ ⊕ˡ zs′ → k ≺ k′ → ¬ k ≡ b′
    not-base {k} x₀ x′ (inj₁ (refl , _ , _)) refl lt refl      = ≺-irrefl {k} lt
    not-base x₀ x′ (inj₂ (_ , _ , _ , refl)) _ _ refl = skip-out (RO.func x₀ x′)

    -- The shared hot's row shown by `each` lies at or before any outer
    -- row over it.
    at-img : ∀ {b e₀ zs zs*} → oM b e₀ → Kind b e₀ zs zs* → srcAt (RO.φ b) ≼ (RO.φ b ⊕ˡ zs*)
    at-img {b} x (inj₁ (_ , refl , _)) =
      subst (_≼ (RO.φ b ⊕ˡ srcZs (RO.φ b))) (sym (srcAt-ˡ (RO.φ b))) (≼-refl {RO.φ b ⊕ˡ srcZs (RO.φ b)})
    at-img {b} x (inj₂ (_ , refl , a , refl)) =
      subst (_≼ (RO.φ b ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []))) (sym (src-val (proj₂ (val-img x))))
        (≺→≼ {w ⊕ [ ix 0 ]} {((w ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ⊕ [ ix 0 ]}
          (≺-≼-≺ {w ⊕ [ ix 0 ]} {w ⊕ [ ix 1 ]} (ticks w 0) (⊑-≼ (⊑-⊕ˡ (w ⊕ [ ix 1 ]) (ix 0 ∷ ix 0 ∷ [])))))
      where w = RO.φ b ⊕ [ sub c₁ ]

    put-img : ∀ {k l′ b′ e₀′ zs′ zs*′} → oM k skip → RO.Put k l′ → oM b′ e₀′ → Unpinned e₀′ → ¬ RO.Late b′
            → Kind b′ e₀′ zs′ zs*′ → k ≺ b′ → srcAt l′ ≼ (RO.φ b′ ⊕ˡ zs*′)
    put-img {k} {l′} {b′} {zs*′ = zs*′} x₀ pu x′ u′ nl′ kd′ kb = pa (RestAt.put-apart (Out.rest Os) x₀ pu x′ u′ nl′ kb)
      where
        le : ¬ l′ ⊑ RO.φ b′ → l′ ≺ RO.φ b′ ⊎ l′ ≡ RO.φ b′ → srcAt l′ ≼ (RO.φ b′ ⊕ˡ zs*′)
        le na (inj₁ lt′) = subst (_≼ (RO.φ b′ ⊕ˡ zs*′)) (sym (srcAt-ˡ l′))
                             (≺→≼ {l′ ⊕ˡ srcZs l′} {RO.φ b′ ⊕ˡ zs*′} (ord-ext (srcZs l′) zs*′ na lt′))
        le na (inj₂ eq)  = ⊥-elim (na (subst (l′ ⊑_) eq (⊑-refl l′)))
        pa : ¬ l′ ⊑ RO.φ b′ ⊎ l′ ≡ RO.φ b′ → srcAt l′ ≼ (RO.φ b′ ⊕ˡ zs*′)
        pa (inj₁ na) = le na (≼-split {l′} {RO.φ b′} (CO.put-before x₀ pu x′ u′ nl′ kb))
        pa (inj₂ eq) = subst (λ z → srcAt z ≼ (RO.φ b′ ⊕ˡ zs*′)) (sym eq) (at-img x′ kd′)

    put-src : ∀ {k l k′} → SrcPut k l → Base k′ → k ≺ k′ → l ≼ φ′ k′
    put-src {k} (l′ , x₀ , pu , eq , _) (base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ kd′) lt =
      subst₂ _≼_ (sym eq) (sym img′)
        (put-img x₀ pu x′ u′ nl′ kd′
          (ord-back [] zs′ (rel-pre (Out.rel Os) x₀ x′ nb) (rel-pre (Out.rel Os) x′ x₀ (λ e → nb (sym e))) (subst (k ≺_) at′ lt)))
      where nb = not-base x₀ x′ kd′ at′ lt

    put-before-o : ∀ {k l k′ e′} → TR (Pd op) k skip → Put′ k l → TR (Pd op) k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′
                 → OuterAt k → OuterAt k′ → l ≼ φ′ k′
    put-before-o x pl x′ un′ nl′ lt o o′ = put-src (outer-put o pl) (obase x′ un′ nl′ o′) lt


    -- A lane's twin carried to the joiner's image.
    twin-lane : ∀ {u u* q a k e} (xo : oM q (out a)) → RT xo k e → RS xo ≺ k
              → Twin u u* k (Rel.φ (Out.rel (LaneRec.lane (RC xo))) k) → Twin u u* k (φ′ k)
    twin-lane {u} {u*} {k = k} xo y ly tw =
      subst (Twin u u* k) (trans (sym (lφ-ˡ (RC xo) k)) (sym (lane-φ xo y ly))) (twin-ext [] [] [] (lZs (RC xo) k) tw)

    -- An outer row fair to a value's lane.
    outer-fair : ∀ {q a k} (xo : oM q (out a)) → Base k → SFair xo asRow k (φ′ k)
    outer-fair {k = k} xo (base b e₀ x u nl zs zs* at₀ img kd) = by kd at₀ img
      where
        C = SO.src-clear xo
        val-mark : ∀ {a′} → e₀ ≡ out a′ → oM b (out a′)
        val-mark refl = x
        by : ∀ {ys ys*} → Kind b e₀ ys ys* → k ≡ b ⊕ˡ ys → φ′ k ≡ RO.φ b ⊕ˡ ys* → SFair xo asRow k (φ′ k)
        by (inj₁ (refl , refl , ne)) e e* = subst₂ (SFair xo asRow) (sym e) (sym e*) (SrcClear.rows C [] (srcZs (RO.φ b)) x u ne nl)
        by (inj₂ (refl , refl , _ , eq)) e e* = subst₂ (SFair xo asRow) (sym e) (sym e*) (SrcClear.marks C [] [] (val-mark eq))

    outer-lane-twin : ∀ {k q a k′ e′} → Base k → (xo : oM q (out a)) → RT xo k′ e′ → RS xo ≺ k′ → Unpinned e′
                    → ¬ RL (RC xo) k′ → Twin k (φ′ k) k′ (φ′ k′)
    outer-lane-twin B xo y ly un nl = twin-lane xo y ly (RL′.twin (RC xo) (outer-fair xo B) (rt-tab xo y) un nl)

    -- Of two lanes, one's rows and hand-offs are fair to the other's
    -- subscription.
    lanes-fair : ∀ {q a q′ a′} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → ¬ q′ ≡ q
               → Clear xo′ (RS xo) (laneX (RS* xo)) ⊎ Clear xo (RS xo′) (laneX (RS* xo′))
    lanes-fair xo xo′ ne = [ inj₁ , (λ U → inj₂ (under-fair U)) ]′ (SO.lanes-hang xo xo′ ne)

    -- A lane's row and its put, fair as its lane's parts say.
    lp-lrow : ∀ {q a w w* K k e} (xo : oM q (out a)) → LParts xo w w* K → RT xo k e → RS xo ≺ k → Unpinned e → ¬ RL (RC xo) k
            → K k → Fair (maps env) ρ w w* asRow k (φ′ k)
    lp-lrow {w = w} {w*} {k = k} xo L y ly un nl kk =
      subst (Fair (maps env) ρ w w* asRow k) (trans (sym (lφ-ˡ (RC xo) k)) (sym (lane-φ xo y ly)))
        (proj₁ L [] (lZs (RC xo) k) (rt-tab xo y) un nl kk)

    lp-row : ∀ {q a w w* K k e₀ e} (xo : oM q (out a)) → LParts xo w w* K → RT xo k e₀ → RS xo ≺ k → (¬ e₀ ≡ end → e₀ ≡ e)
           → Unpinned e → ¬ Late′ k → K k → Fair (maps env) ρ w w* asRow k (φ′ k)
    lp-row xo L y ly ee un nl kk = lp-lrow xo L y ly (unp₀ ee un) (lane-nl xo y ly nl) kk

    lp-put : ∀ {q a w w* K k e₀ l} (xo : oM q (out a)) → LParts xo w w* K → RT xo k e₀ → RS xo ≺ k → Put′ k l
           → K k → Fair (maps env) ρ w w* asPut k l
    lp-put {w = w} {w*} {k = k} {l = l} xo L y ly pl kk = go (lput-x {RC xo} {k} {l} (lane-put→ xo y ly pl))
      where
        go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC xo))) k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → Fair (maps env) ρ w w* asPut k l
        go (l′ , pu , x , refl) = proj₂ L [] (x ∷ []) (rt-tab xo y) pu kk

    -- A lane's row not handed off at an end is kept.
    kept-row : ∀ {q a k e₀} (xo : oM q (out a)) → RT xo k e₀ → (e₀ ≡ end → ¬ Hand k) → LKeep xo k
    kept-row xo y nh (te , h) =
      nh (tab-func n (f (LaneRec.a (RC xo))) (lw env) (LaneRec.adm (RC xo)) (rt-tab xo y) te) h

    -- A lane's row it puts is no end: kept.
    kept-put : ∀ {q a k e₀ l} (xo : oM q (out a)) → RT xo k e₀ → RS xo ≺ k → Put′ k l → LKeep xo k
    kept-put {k = k} xo y ly pl (te , _) = go (lane-put→ xo y ly pl)
      where
        go : ∀ {l} → lPut (RC xo) k l → ⊥
        go (_ , ef , _) = subst T (trans (sym (endAt-I (LaneRec.tab (RC xo)) te)) ef) tt

    -- A lane's row is kept or a handed-off end.
    kept-or-held : ∀ {q a k e₀} (xo : oM q (out a)) → RT xo k e₀ → LKeep xo k ⊎ (RT xo k end × Hand k)
    kept-or-held {k = k} {e₀} xo y = dec (hand? k) (λ h → at-end e₀ y h) (λ nh → inj₁ (λ (_ , h) → nh h))
      where
        at-end : ∀ e → RT xo k e → Hand k → LKeep xo k ⊎ (RT xo k end × Hand k)
        at-end end     z h = inj₂ (z , h)
        at-end skip    z _ = inj₁ (kept-row xo z (λ ()))
        at-end (out _) z _ = inj₁ (kept-row xo z (λ ()))
        at-end (pin _) z _ = inj₁ (kept-row xo z (λ ()))

    -- A hand-off's row, fair as its lane is seen.
    clear-hand : ∀ {q a c w w*} (xo : oM q (out a)) → Clear xo w w* → RT xo c end → RS xo ≺ c → Hand c
               → Fair (maps env) ρ w w* asRow (c ⊕ [ ix 0 ]) (φ′ (c ⊕ [ ix 0 ]))
    clear-hand {c = c} {w} {w*} xo C y ly h = subst (Fair (maps env) ρ w w* asRow (c ⊕ [ ix 0 ])) (sym (hand-φ xo y h)) (Clear.hands C [] [] y ly h)

    -- Two lanes' rows: one's fair to the other's lane.
    lane-lane-twin : ∀ {k k′ e e′ q a e₀ q′ a′ e₀′} → TR (Pd op) k e → TR (Pd op) k′ e′ → Unpinned e → Unpinned e′
                   → ¬ Late′ k → ¬ Late′ k′
                   → (xo : oM q (out a)) → RT xo k e₀ → RS xo ≺ k → (¬ e₀ ≡ end → e₀ ≡ e) → (e₀ ≡ end → ¬ Hand k)
                   → (xo′ : oM q′ (out a′)) → RT xo′ k′ e₀′ → RS xo′ ≺ k′ → (¬ e₀′ ≡ end → e₀′ ≡ e′) → (e₀′ ≡ end → ¬ Hand k′)
                   → ¬ q′ ≡ q → Twin k (φ′ k) k′ (φ′ k′)
    lane-lane-twin {k} {k′} x x′ un un′ nl nl′ xo y ly ee nh xo′ y′ ly′ ee′ nh′ ne = ll (lanes-fair xo xo′ ne)
      where
        ll : Clear xo′ (RS xo) (laneX (RS* xo)) ⊎ Clear xo (RS xo′) (laneX (RS* xo′)) → Twin k (φ′ k) k′ (φ′ k′)
        ll (inj₁ C) = twin-sym (twin-lane xo y ly (RL′.twin (RC xo)
                        (lp-row xo′ (Clear.lane C) y′ ly′ ee′ un′ nl′ (kept-row xo′ y′ nh′)) (rt-tab xo y) (unp₀ ee un) (lane-nl xo y ly nl)))
        ll (inj₂ C) = twin-lane xo′ y′ ly′ (RL′.twin (RC xo′)
                        (lp-row xo (Clear.lane C) y ly ee un nl (kept-row xo y nh)) (rt-tab xo′ y′) (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′))

    ----------------------------------------------------------------------
    -- A HAND-OFF'S ROW among the others.

    -- What is fair to a lane, against a hand-off of it.
    fair-hand : ∀ {q a c u u*} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → Hand c → SFair xo asRow u u*
              → Twin (c ⊕ [ ix 0 ]) (φ′ (c ⊕ [ ix 0 ])) u u*
    fair-hand {c = c} {u} {u*} xo y ly h F =
      subst (λ z → Twin (c ⊕ [ ix 0 ]) z u u*) (sym (trans (hand-φ xo y h) (lφ-ext R c (ix 0 ∷ []))))
        (twin-sym (twin-ext [] [] (ix 0 ∷ []) (sub (readerR (LaneRec.stE R)) ∷ (proj₁ (lzs-sub R c) ++ (ix 0 ∷ [])))
          (RL′.twin R F (rt-tab xo y) tt (end-nl xo y ly))))
      where R = RC xo

    -- Two rows of one lane, the one a hand-off's end.
    hand-own-twin : ∀ {q a c k e} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → Hand c → RT xo k e → RS xo ≺ k → Unpinned e
                  → ¬ RL (RC xo) k → ¬ k ≡ c → ∀ ys ys* → Twin (c ⊕ [ ix 0 ]) (φ′ (c ⊕ [ ix 0 ])) (k ⊕ˡ ys) (lφ (RC xo) k ⊕ˡ ys*)
    hand-own-twin {c = c} {k} xo y ly h yk lyk un nl ne ys ys* =
      subst₂ (λ z w → Twin (c ⊕ [ ix 0 ]) z (k ⊕ˡ ys) w) (sym (trans (hand-φ xo y h) (lφ-ext R c (ix 0 ∷ [])))) (sym (lφ-ext R k ys*))
        (twin-ext (ix 0 ∷ []) (sub r ∷ (proj₁ (lzs-sub R c) ++ (ix 0 ∷ []))) ys (sub r ∷ (proj₁ (lzs-sub R k) ++ ys*))
          (rel-twin (Out.rest (LaneRec.lane R)) (rt-tab xo y) (rt-tab xo yk) tt un (end-nl xo y ly) nl (λ e → ne (sym e))))
      where
        R = RC xo
        r = readerR (LaneRec.stE R)

    hand-lane-twin : ∀ {k q a c e} → HandAt k → (xo : oM q (out a)) → RT xo c e → RS xo ≺ c → Unpinned e
                   → ¬ RL (RC xo) c → LKeep xo c → Twin k (φ′ k) c (φ′ c)
    hand-lane-twin {q = q} {c = c} (q₂ , _ , xo₂ , c₂ , y₂ , ly₂ , h₂ , refl) xo y ly un nl kk = dec (q₂ ≟ᵖ q) own other
      where
        own : q₂ ≡ q → Twin (c₂ ⊕ [ ix 0 ]) (φ′ (c₂ ⊕ [ ix 0 ])) c (φ′ c)
        own eq = let (z , lz) = same-lane xo xo₂ eq y₂ in
          subst (Twin (c₂ ⊕ [ ix 0 ]) (φ′ (c₂ ⊕ [ ix 0 ])) c) (sym (lane-φ xo y ly))
            (hand-own-twin xo z lz h₂ y ly un nl (λ { refl → kk (rt-tab xo z , h₂) }) [] [])
        other : ¬ q₂ ≡ q → Twin (c₂ ⊕ [ ix 0 ]) (φ′ (c₂ ⊕ [ ix 0 ])) c (φ′ c)
        other ne = [ (λ C → twin-lane xo y ly (RL′.twin (RC xo) (clear-hand xo₂ C y₂ ly₂ h₂) (rt-tab xo y) un nl))
                   , (λ C → fair-hand xo₂ y₂ ly₂ h₂ (lp-lrow xo (Clear.lane C) y ly un nl kk)) ]′ (lanes-fair xo xo₂ ne)

    hand-hand-twin : ∀ {k q a c} → HandAt k → (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → Hand c → ¬ c ⊕ [ ix 0 ] ≡ k
                   → Twin k (φ′ k) (c ⊕ [ ix 0 ]) (φ′ (c ⊕ [ ix 0 ]))
    hand-hand-twin {q = q} {c = c} (q₂ , _ , xo₂ , c₂ , y₂ , ly₂ , h₂ , refl) xo y ly h nk = dec (q₂ ≟ᵖ q) own other
      where
        own : q₂ ≡ q → Twin (c₂ ⊕ [ ix 0 ]) (φ′ (c₂ ⊕ [ ix 0 ])) (c ⊕ [ ix 0 ]) (φ′ (c ⊕ [ ix 0 ]))
        own eq = let (z , lz) = same-lane xo xo₂ eq y₂ in
          subst (Twin (c₂ ⊕ [ ix 0 ]) (φ′ (c₂ ⊕ [ ix 0 ])) (c ⊕ [ ix 0 ])) (sym (hand-φ xo y h))
            (hand-own-twin xo z lz h₂ y ly tt (end-nl xo y ly) (λ { refl → nk refl }) (ix 0 ∷ []) (ix 0 ∷ []))
        other : ¬ q₂ ≡ q → Twin (c₂ ⊕ [ ix 0 ]) (φ′ (c₂ ⊕ [ ix 0 ])) (c ⊕ [ ix 0 ]) (φ′ (c ⊕ [ ix 0 ]))
        other ne = [ (λ C → twin-sym (fair-hand xo y ly h (clear-hand xo₂ C y₂ ly₂ h₂)))
                   , (λ C → fair-hand xo₂ y₂ ly₂ h₂ (clear-hand xo C y ly h)) ]′ (lanes-fair xo xo₂ ne)

    -- A hand-off's row is twin to every other row.
    hand-twin : ∀ {k k′ e′} → HandAt k → TR (Pd op) k′ e′ → Unpinned e′ → ¬ Late′ k′ → ¬ k′ ≡ k → Twin k (φ′ k) k′ (φ′ k′)
    hand-twin {k} {k′} H@(_ , _ , xo₂ , c₂ , y₂ , ly₂ , h₂ , refl) x un nl ne = by (part (j→ x))
      where
        by : Part k′ _ → Twin k (φ′ k) k′ (φ′ k′)
        by (pmark xo)              = fair-hand xo₂ y₂ ly₂ h₂ (outer-fair xo₂ (obase x un nl (inj₂ (_ , _ , xo , refl))))
        by (psrc x₀ nv _)          = fair-hand xo₂ y₂ ly₂ h₂ (outer-fair xo₂ (obase x un nl (inj₁ (_ , x₀ , nv))))
        by (plane xo y ly ee nh)   = hand-lane-twin H xo y ly (unp₀ ee un) (lane-nl xo y ly nl) (kept-row xo y nh)
        by (phand xo y ly _ _ h)   = hand-hand-twin H xo y ly h ne

    -- A hand-off's row before a lane's row, even an end handed off, is
    -- imaged before it.
    hand-lane-lt : ∀ {k q a c e} → HandAt k → (xo : oM q (out a)) → RT xo c e → RS xo ≺ c → Unpinned e
                 → ¬ RL (RC xo) c → k ≺ c → φ′ k ≺ φ′ c
    hand-lane-lt {k} {c = c} H xo y ly un nl lt = by (kept-or-held xo y)
      where
        by : LKeep xo c ⊎ (RT xo c end × Hand c) → φ′ k ≺ φ′ c
        by (inj₁ kk) = Equivalence.to (proj₁ (hand-lane-twin H xo y ly un nl kk)) lt
        by (inj₂ (yc , h)) = past (below-mark {φ′ k} {φ′ c} (subst (φ′ k ≺_) φc (Equivalence.to (proj₁ tw) (≺-trans {k} {c} {c ⊕ [ ix 0 ]} lt (≺-ext c [])))))
          where
            tw = hand-hand-twin H xo yc ly h (λ e → ≺-irrefl {k} (≺-trans {k} {c} {k} lt (subst (c ≺_) e (≺-ext c []))))
            φc : φ′ (c ⊕ [ ix 0 ]) ≡ φ′ c ⊕ [ ix 0 ]
            φc = trans (hand-φ xo yc h) (cong (_⊕ [ ix 0 ]) (sym (lane-φ xo yc ly)))
            past : φ′ k ≺ φ′ c ⊎ φ′ k ≡ φ′ c → φ′ k ≺ φ′ c
            past (inj₁ l) = l
            past (inj₂ e) = ⊥-elim (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ tw)))) (subst (φ′ k ⊑_) (sym φc) (subst (λ z → φ′ k ⊑ (z ⊕ [ ix 0 ])) e (⊑-snoc⁺ (φ′ k)))))

    twin-x : ∀ {k k′ e e′} → TR (Pd op) k e → TR (Pd op) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′
           → Apart k k′ e e′ → Twin k (φ′ k) k′ (φ′ k′)
    twin-x x x′ un un′ nl nl′ (inj₁ (o , q′ , a′ , xo′ , e₀′ , y′ , ly′ , ee′ , _)) =
      outer-lane-twin (obase x un nl o) xo′ y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′)
    twin-x x x′ un un′ nl nl′ (inj₂ (inj₁ ((q , a , xo , e₀ , y , ly , ee , _) , o′))) =
      twin-sym (outer-lane-twin (obase x′ un′ nl′ o′) xo y ly (unp₀ ee un) (lane-nl xo y ly nl))
    twin-x x x′ un un′ nl nl′ (inj₂ (inj₂ (q , q′ , (a , xo , e₀ , y , ly , ee , nh) , (a′ , xo′ , e₀′ , y′ , ly′ , ee′ , nh′) , ne))) =
      lane-lane-twin x x′ un un′ nl nl′ xo y ly ee nh xo′ y′ ly′ ee′ nh′ (λ e → ne (sym e))

    mono-x : ∀ {k k′ e e′} → TR (Pd op) k e → TR (Pd op) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′ → k ≺ k′
           → Apart k k′ e e′ → φ′ k ≺ φ′ k′
    mono-x x x′ un un′ nl nl′ lt ap = Equivalence.to (proj₁ (twin-x x x′ un un′ nl nl′ ap)) lt

    inst-x : ∀ {k k′ e e′} → TR (Pd op) k e → TR (Pd op) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′
           → Apart k k′ e e′ → (instantOf (φ′ k) ≡ instantOf (φ′ k′) ⇔ instantOf k ≡ instantOf k′)
    inst-x x x′ un un′ nl nl′ ap = mk⇔ (Equivalence.from i) (Equivalence.to i)
      where i = proj₁ (proj₂ (twin-x x x′ un un′ nl nl′ ap))

    ahead-put : ∀ {k l′ k′ w* x} → Ahead k l′ k′ w* → k ≺ k′ → (l′ ⊕ [ x ]) ≼ w*
    ahead-put {l′ = l′} {w* = w*} {x} (f , nu , _) lt = ≺→≼ {l′ ⊕ [ x ]} {w*} (ord-ext (x ∷ []) [] nu (Equivalence.to f lt))

    -- A lane's put before a later row fair to the lane.
    lane-put-x : ∀ {q a k e₀ l k′} (xo : oM q (out a)) → RT xo k e₀ → RS xo ≺ k → Put′ k l
               → SFair xo asRow k′ (φ′ k′) → k ≺ k′ → l ≼ φ′ k′
    lane-put-x {k = k} {l = l} {k′ = k′} xo y ly pl F lt = go (lput-x {RC xo} {k} {l} (lane-put→ xo y ly pl))
      where
        go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC xo))) k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≼ φ′ k′
        go (l′ , pu , x , refl) = ahead-put {k} {l′} {k′} {φ′ k′} {x} (as-ah (RL′.put-ahead (RC xo) F (rt-tab xo y) pu)) lt

    -- A lane's put before an end handed off fair to the lane.
    lane-put-hand : ∀ {q a k e₀ l c c*} (xo : oM q (out a)) → RT xo k e₀ → RS xo ≺ k → Put′ k l
                  → SFair xo asRow (c ⊕ [ ix 0 ]) (c* ⊕ [ ix 0 ]) → k ≺ c → l ≼ c*
    lane-put-hand {k = k} {l = l} {c} {c*} xo y ly pl F lt = go (lput-x {RC xo} {k} {l} (lane-put→ xo y ly pl))
      where
        lt′ : k ≺ (c ⊕ [ ix 0 ])
        lt′ = ≺-trans {k} {c} {c ⊕ [ ix 0 ]} lt (≺-ext c [])
        go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC xo))) k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≼ c*
        go (l′ , pu , x , refl) = past (below-mark {l′} {c*} (Equivalence.to (proj₁ ah) lt′))
          where
            ah = as-ah (RL′.put-ahead (RC xo) F (rt-tab xo y) pu)
            nu : ¬ l′ ⊑ c*
            nu u = proj₁ (proj₂ ah) (⊑-trans u (⊑-snoc⁺ c*))
            past : l′ ≺ c* ⊎ l′ ≡ c* → (l′ ⊕ [ x ]) ≼ c*
            past (inj₁ h) = ≺→≼ {l′ ⊕ [ x ]} {c*} (ord-ext (x ∷ []) [] nu h)
            past (inj₂ e) = ⊥-elim (nu (subst (l′ ⊑_) e (⊑-refl l′)))

    -- A put fair to a lane, before a later row of the lane.
    put-lane : ∀ {q a k l k′ e′} (xo : oM q (out a)) → RT xo k′ e′ → RS xo ≺ k′ → Unpinned e′ → ¬ RL (RC xo) k′
             → SFair xo asPut k l → ¬ k ⊑ k′ → k ≺ k′ → l ≼ φ′ k′
    put-lane {k = k} {l} {k′} xo y ly un nl F nu lt =
      subst (l ≼_) (trans (sym (lφ-ˡ (RC xo) k′)) (sym (lane-φ xo y ly)))
        (≺→≼ {l} {φL k′ ⊕ˡ lZs (RC xo) k′} (ord-ext [] (lZs (RC xo) k′) (proj₁ (proj₂ ah)) (Equivalence.to (proj₁ ah) lt)))
      where
        φL = Rel.φ (Out.rel (LaneRec.lane (RC xo)))
        ah : Ahead k l k′ (φL k′)
        ah = RestAt.twin (Out.rest (LaneRec.lane (RC xo))) F (rt-tab xo y) un nl

    -- A source put before a later lane row.
    src-lane-put : ∀ {q a k l k′ e′} (xo : oM q (out a)) → RT xo k′ e′ → RS xo ≺ k′ → Unpinned e′ → ¬ RL (RC xo) k′
                 → SrcPut k l → ¬ k ⊑ k′ → k ≺ k′ → l ≼ φ′ k′
    src-lane-put {k′ = k′} xo y ly un nl (l′ , x₀ , pu , eq , _) nu lt =
      subst (_≼ φ′ k′) (sym (trans eq (srcAt-ˡ l′))) (put-lane xo y ly un nl (SrcClear.puts (SO.src-clear xo) [] (srcZs l′) x₀ (λ ()) pu) nu lt)

    lane-before : ∀ {q a k e₀ e l k′ e′} → TR (Pd op) k e → (xo : oM q (out a)) → RT xo k e₀ → RS xo ≺ k
                → (¬ e₀ ≡ end → e₀ ≡ e) → Put′ k l
                → TR (Pd op) k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′
                → OuterAt k′ ⊎ (Σ Pos λ q′ → LaneAt q′ k′ e′ × ¬ q ≡ q′) → l ≼ φ′ k′
    lane-before x xo y ly ee pl x′ un′ nl′ lt (inj₁ o′) = lane-put-x xo y ly pl (outer-fair xo (obase x′ un′ nl′ o′)) lt
    lane-before {k = k} {l = l} {k′ = k′} x xo y ly ee pl x′ un′ nl′ lt (inj₂ (q′ , (a′ , xo′ , e₀′ , y′ , ly′ , ee′ , nh′) , ne)) =
      lb (lanes-fair xo xo′ (λ e → ne (sym e)))
      where
        lb : Clear xo′ (RS xo) (laneX (RS* xo)) ⊎ Clear xo (RS xo′) (laneX (RS* xo′)) → l ≼ φ′ k′
        lb (inj₁ C) = lane-put-x xo y ly pl (lp-row xo′ (Clear.lane C) y′ ly′ ee′ un′ nl′ (kept-row xo′ y′ nh′)) lt
        lb (inj₂ C) = put-lane xo′ y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′) (lp-put xo (Clear.lane C) y ly pl (kept-put xo y ly pl)) (mg-pre x x′ lt) lt

    put-before-x : ∀ {k l k′ e′} → TR (Pd op) k skip → Put′ k l → TR (Pd op) k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′
                 → Apart k k′ skip e′ → l ≼ φ′ k′
    put-before-x x pl x′ un′ nl′ lt (inj₁ (o , q′ , a′ , xo′ , e₀′ , y′ , ly′ , ee′ , _)) =
      src-lane-put xo′ y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′) (outer-put o pl) (mg-pre x x′ lt) lt
    put-before-x x pl x′ un′ nl′ lt (inj₂ (inj₁ ((q , a , xo , e₀ , y , ly , ee , _) , o′))) = lane-before x xo y ly ee pl x′ un′ nl′ lt (inj₁ o′)
    put-before-x x pl x′ un′ nl′ lt (inj₂ (inj₂ (q , q′ , (a , xo , e₀ , y , ly , ee , _) , L′ , ne))) =
      lane-before x xo y ly ee pl x′ un′ nl′ lt (inj₂ (q′ , L′ , ne))

    pin-before-x : ∀ {k r l k′ e′} → TR (Pd op) k (pin r) → Put′ k l → TR (Pd op) k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′
                 → Apart k k′ (pin r) e′ → l ≼ φ′ k′
    pin-before-x x pl x′ un′ nl′ lt (inj₁ (o , _)) = ⊥-elim (pin-not-outer x o)
    pin-before-x x pl x′ un′ nl′ lt (inj₂ (inj₁ ((q , a , xo , e₀ , y , ly , ee , _) , o′))) = lane-before x xo y ly ee pl x′ un′ nl′ lt (inj₁ o′)
    pin-before-x x pl x′ un′ nl′ lt (inj₂ (inj₂ (q , q′ , (a , xo , e₀ , y , ly , ee , _) , L′ , ne))) =
      lane-before x xo y ly ee pl x′ un′ nl′ lt (inj₂ (q′ , L′ , ne))

    ----------------------------------------------------------------------
    -- THE JOINER'S IMAGES AFTER ITS SUBSCRIPTION: every image lies under
    -- a source row's image, or after a lane's elaborated subscription.

    base-after : ∀ {k} → Base k → c₁ ≺ φ′ k
    base-after {k} (base b e₀ x u nl zs zs* at img kd) = subst (c₁ ≺_) (sym img) (src-after x u nl zs*)

    lane-after : ∀ {q a k e} (xo : oM q (out a)) (y : RT xo k e) (ly : RS xo ≺ k) → Unpinned e
               → ¬ RL (RC xo) k → c₁ ≺ φ′ k
    lane-after {q} {k = k} xo y ly un nl =
      subst (c₁ ≺_) (trans (sym (lφ-ˡ R k)) (sym (lane-φ xo y ly)))
        (≺-≼-≺ {c₁} {φL k} {φL k ⊕ˡ lZs R k}
          (≺-≼-≺ {c₁} {laneX (RS* xo)} {φL k} (proj₂ (SO.sub-after xo)) (Rel.after-φ (Out.rel (LaneRec.lane R)) (rt-tab xo y) un nl))
          (⊑-≼ (⊑-⊕ˡ (φL k) (lZs R k))))
      where
        R = RC xo
        φL = Rel.φ (Out.rel (LaneRec.lane R))

    part-after : ∀ {k e} → TR (Pd op) k e → Part k e → Unpinned e → ¬ Late′ k → c₁ ≺ φ′ k
    part-after x (pmark xo)         un nl = base-after (obase x un nl (inj₂ (_ , _ , xo , refl)))
    part-after x (psrc x₀ ne _)     un nl = base-after (obase x un nl (inj₁ (_ , x₀ , ne)))
    part-after x (plane xo y ly ee _) un nl = lane-after xo y ly (unp₀ ee un) (lane-nl xo y ly nl)
    part-after x (phand {c = c} xo y ly _ _ h) un nl =
      subst (c₁ ≺_) (sym (hand-φ xo y h))
        (≺-≼-≺ {c₁} {lφ (RC xo) c} {lφ (RC xo) c ⊕ [ ix 0 ]}
          (subst (c₁ ≺_) (lane-φ xo y ly) (lane-after xo y ly tt (lane-nl xo y ly (lane-end-late xo y ly))))
          (⊑-≼ (⊑-⊕ˡ (lφ (RC xo) c) (ix 0 ∷ []))))

    mg-after-φ : ∀ {k e} → TR (Pd op) k e → Unpinned e → ¬ Late′ k → c₁ ≼ φ′ k
    mg-after-φ {k} x un nl = ≺→≼ {c₁} {φ′ k} (part-after x (part (j→ x)) un nl)

    -- A put row is a source row, a lane's, or a hand-off put on its own
    -- image: no marker is put.
    PutSplit : Pos → Pos → Set
    PutSplit k l = (Σ (Ev A) λ e′ → oM k e′ × Put′ k l)
                   ⊎ (Σ Pos λ q → Σ A λ a → Σ (Ev B) λ e′ → Σ (oM q (out a)) λ xo → (RT xo k e′ × RS xo ≺ k) × Put′ k l)
                   ⊎ (HandAt k × l ≡ φ′ k)

    -- A hand-off's row is put only on its own image.
    hand-split : ∀ {q a c l} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → Hand c → Put′ (c ⊕ [ ix 0 ]) l → PutSplit (c ⊕ [ ix 0 ]) l
    hand-split {c = c} {l} xo y ly h pl = hp (subst (putAt (c ⊕ [ ix 0 ]) l) (hand-unheld xo y h) pl)
      where
        hp : putAt (c ⊕ [ ix 0 ]) l nothing → PutSplit (c ⊕ [ ix 0 ]) l
        hp (inj₁ (_ , x₀ , _)) = ⊥-elim (hand-not-src xo y h x₀)
        hp (inj₂ (_ , _ , eq)) = inj₂ (inj₂ ((_ , _ , xo , c , y , ly , h , refl) , eq))

    part-put : ∀ {k e l} → Part k e → Put′ k l → PutSplit k l
    part-put (pmark xo) pl                     = ⊥-elim (RO.flat xo (proj₁ (proj₂ (outer-put (inj₂ (_ , _ , xo , refl)) pl))))
    part-put (psrc x₀ ne _) pl                 = inj₁ (_ , x₀ , pl)
    part-put (plane {q} {a} xo y ly ee _) pl     = inj₂ (inj₁ (q , a , _ , xo , (y , ly) , pl))
    part-put (phand xo y ly _ _ h) pl            = hand-split xo y ly h pl

    -- A lane's put lands on no end of its lane.
    lput-end : ∀ (R : LaneRec) {c l} → lPut R c l → TR (LaneRec.tab R) c end → ⊥
    lput-end R (_ , ef , _) yc = subst T (trans (sym (endAt-I (LaneRec.tab R) yc)) ef) tt

    -- No row is put at a lane's end.
    end-unput : ∀ {q a c l} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → PutSplit c l → ⊥
    end-unput xo y ly (inj₁ (_ , x₀ , _)) = nj (trans (sym (mg-unheld x₀)) (mg-holder xo y ly))
    end-unput {c = c} {l} xo y ly (inj₂ (inj₁ (_ , _ , _ , xo′ , (y′ , ly′) , pl))) =
      lput-end (RC xo) (subst (λ R → lPut R c l) (just-injective (trans (sym (mg-holder xo′ y′ ly′)) (mg-holder xo y ly))) (lane-put→ xo′ y′ ly′ pl))
        (rt-tab xo y)
    end-unput xo y ly (inj₂ (inj₂ ((_ , _ , xo₂ , _ , y₂ , _ , h₂ , refl) , _))) = nj (trans (sym (hand-unheld xo₂ y₂ h₂)) (mg-holder xo y ly))

    -- A hand-off's row: put on its own image, not late, no pin.
    hand-put : ∀ {k l} → HandAt k → Put′ k l → l ≡ φ′ k
    hand-put {l = l} (_ , _ , xo , c , y , ly , h , refl) pl = hp (hand-split xo y ly h pl)
      where
        hp : PutSplit (c ⊕ [ ix 0 ]) l → l ≡ φ′ (c ⊕ [ ix 0 ])
        hp (inj₁ (_ , x₀ , _)) = ⊥-elim (hand-not-src xo y h x₀)
        hp (inj₂ (inj₁ (_ , _ , _ , xo′ , (y′ , ly′) , _))) = ⊥-elim (nj (trans (sym (hand-unheld xo y h)) (mg-holder xo′ y′ ly′)))
        hp (inj₂ (inj₂ (_ , eq))) = eq

    hand-at-late : ∀ {k} → HandAt k → ¬ Late′ k
    hand-at-late (_ , _ , xo , _ , y , _ , h , refl) = hand-late xo y h

    hand-unpin : ∀ {k r} → HandAt k → TR (Pd op) k (pin r) → ⊥
    hand-unpin (_ , _ , xo , c , y , ly , h , refl) x = hp (part (j→ x))
      where
        hp : ∀ {r} → Part (c ⊕ [ ix 0 ]) (pin r) → ⊥
        hp (psrc x₀ _ _)        = hand-not-src xo y h x₀
        hp (plane xo′ y′ ly′ _ _) = nj (trans (sym (hand-unheld xo y h)) (mg-holder xo′ y′ ly′))

    -- A joiner row's put, before a later row of a lane.
    put-lane-row : ∀ {k e l q a c e₀} → TR (Pd op) k e → Put′ k l → (xo : oM q (out a)) → RT xo c e₀ → RS xo ≺ c
                 → Unpinned e₀ → ¬ RL (RC xo) c → ¬ k ⊑ c → k ≺ c → l ≼ φ′ c
    put-lane-row {k} {l = l} {q} {a} {c} x pl xo yc lyc un nl nu lt = by (part-put (part (j→ x)) pl)
      where
        in-lane : ∀ {e′} → RT xo k e′ → Put′ k l → l ≼ φ′ c
        in-lane {e′} y pl₀ = subst (l ≼_) (sym (lane-φ xo yc lyc)) (sk (proj₂ (proj₂ pu) (rt-tab xo y)))
          where
            pu = lane-put→ xo y (lane-past xo y) pl₀
            sk : e′ ≡ skip ⊎ Σ Pos (λ r → e′ ≡ pin r) → l ≼ lφ (RC xo) c
            sk (inj₁ eq) = Corr.put-before (lane-corr (RC xo)) (subst (TR (LaneRec.tab (RC xo)) k) eq (rt-tab xo y)) pu
                             (rt-tab xo yc) un nl lt
            sk (inj₂ (r , eq)) = Corr.pin-before (lane-corr (RC xo)) (subst (TR (LaneRec.tab (RC xo)) k) eq (rt-tab xo y)) pu
                                   (rt-tab xo yc) un nl lt
        other : ∀ {q′ a′ e′} → ¬ q′ ≡ q → (xo′ : oM q′ (out a′)) → RT xo′ k e′ → RS xo′ ≺ k → Put′ k l → l ≼ φ′ c
        other ne xo′ y′ ly′ pl₀ = lb (lanes-fair xo xo′ ne)
          where
            held : Clear xo (RS xo′) (laneX (RS* xo′)) → LKeep xo c ⊎ (RT xo c end × Hand c) → l ≼ φ′ c
            held C (inj₁ kk)       = lane-put-x xo′ y′ ly′ pl₀ (lp-lrow xo (Clear.lane C) yc lyc un nl kk) lt
            held C (inj₂ (ye , h)) = subst (l ≼_) (sym (lane-φ xo yc lyc)) (lane-put-hand xo′ y′ ly′ pl₀ (Clear.hands C [] [] ye lyc h) lt)
            lb : Clear xo′ (RS xo) (laneX (RS* xo)) ⊎ Clear xo (RS xo′) (laneX (RS* xo′)) → l ≼ φ′ c
            lb (inj₁ C) = put-lane xo yc lyc un nl (lp-put xo′ (Clear.lane C) y′ ly′ pl₀ (kept-put xo′ y′ ly′ pl₀)) nu lt
            lb (inj₂ C) = held C (kept-or-held xo yc)
        by : PutSplit k l → l ≼ φ′ c
        by (inj₁ (_ , x₀ , pl₀)) = src-lane-put xo yc lyc un nl (src-put x₀ pl₀) nu lt
        by (inj₂ (inj₁ (q′ , _ , _ , xo′ , (y′ , ly′) , pl₀))) = dec (q′ ≟ᵖ q) (λ eq → in-lane (proj₁ (same-lane xo xo′ eq y′)) pl₀) (λ ne → other ne xo′ y′ ly′ pl₀)
        by (inj₂ (inj₂ (h , eq))) = subst (_≼ φ′ c) (sym eq) (≺→≼ {φ′ k} {φ′ c} (hand-lane-lt h xo yc lyc un nl lt))

    -- A joiner row's put, before a later hand-off's row: before the end it
    -- hands off past.
    put-hand : ∀ {k e l k′ e′} → TR (Pd op) k e → Put′ k l → TR (Pd op) k′ e′ → HandAt k′ → k ≺ k′ → l ≼ φ′ k′
    put-hand {k} {l = l} x pl x′ (_ , _ , xo , c , y , ly , h , refl) lt = go (below-mark {k} {c} lt)
      where
        go : k ≺ c ⊎ k ≡ c → l ≼ φ′ (c ⊕ [ ix 0 ])
        go (inj₁ kc) =
          subst (l ≼_) (sym (hand-φ xo y h))
            (≼-trans {l} {φ′ c} {lφ (RC xo) c ⊕ [ ix 0 ]}
              (put-lane-row x pl xo y ly tt (lane-nl xo y ly (lane-end-late xo y ly)) (λ u → mg-pre x x′ lt (⊑-trans u (⊑-snoc⁺ c))) kc)
              (≺→≼ {φ′ c} {lφ (RC xo) c ⊕ [ ix 0 ]} (subst (λ z → z ≺ (lφ (RC xo) c ⊕ [ ix 0 ])) (sym (lane-φ xo y ly)) (≺-ext (lφ (RC xo) c) []))))
        go (inj₂ eq) = ⊥-elim (end-unput xo y ly (subst (λ z → PutSplit z l) eq (part-put (part (j→ x)) pl)))

    -- A LANE ROW'S IMAGE IS IN THE IMAGE'S FIRST INSTANT exactly when the
    -- row is in the joiner's: the lane's home, and its subscription's.
    home-lane : ∀ {q a k e} (xo : oM q (out a)) → RT xo k e → RS xo ≺ k → Unpinned e
              → ¬ RL (RC xo) k → (instantOf (lφ (RC xo) k) ≡ instantOf c₁ ⇔ instantOf k ≡ instantOf p)
    home-lane {q} {k = k} xo y ly un nl = mk⇔ to′ from′
      where
        R = RC xo
        RL′ = Out.rel (LaneRec.lane R)
        φL = Rel.φ RL′
        Sl = RS xo
        Sl* = laneX (RS* xo)
        H = Corr.home (Rel.corr RL′) (rt-tab xo y) un nl
        HS = SO.sub-inst xo
        i-lφ : instantOf (lφ R k) ≡ instantOf (φL k)
        i-lφ = trans (cong instantOf (lφ-ˡ R k)) (inst-ˡ (φL k) (lZs R k))
        S*lφ : Sl* ≼ lφ R k
        S*lφ = ≼-trans {Sl*} {φL k} {lφ R k} (Rel.after-φ RL′ (rt-tab xo y) un nl)
                 (subst (φL k ≼_) (sym (lφ-ˡ R k)) (⊑-≼ (⊑-⊕ˡ (φL k) (lZs R k))))
        to′ : instantOf (lφ R k) ≡ instantOf c₁ → instantOf k ≡ instantOf p
        to′ ilc = trans (Equivalence.to H (trans (sym i-lφ) (trans ilc (sym iS*c)))) (Equivalence.from HS iS*c)
          where
            iS*c : instantOf Sl* ≡ instantOf c₁
            iS*c = btw≼ c₁ Sl* (lφ R k) (proj₂ (SO.sub-after xo)) S*lφ (sym ilc)
        from′ : instantOf k ≡ instantOf p → instantOf (lφ R k) ≡ instantOf c₁
        from′ ikp = trans i-lφ (trans (Equivalence.from H (trans ikp (sym iSp))) (Equivalence.to HS iSp))
          where
            iSp : instantOf Sl ≡ instantOf p
            iSp = btw p Sl k (proj₁ (SO.sub-after xo)) ly (sym ikp)

    mono-pair : ∀ {k k′ e e′} → TR (Pd op) k e → TR (Pd op) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′ → k ≺ k′
              → Pair k k′ e e′ → φ′ k ≺ φ′ k′
    mono-pair x x′ un un′ nl nl′ lt (same xo y ly ee y′ ly′ ee′) =
      subst₂ _≺_ (sym (lane-φ xo y ly)) (sym (lane-φ xo y′ ly′))
        (Corr.mono (lane-corr (RC xo)) (rt-tab xo y) (rt-tab xo y′) (unp₀ ee un) (unp₀ ee′ un′) (lane-nl xo y ly nl) (lane-nl xo y′ ly′ nl′) lt)
    mono-pair x x′ un un′ nl nl′ lt (outer o o′) = mono-o x x′ un un′ nl nl′ lt o o′
    mono-pair x x′ un un′ nl nl′ lt (apart ap)   = mono-x x x′ un un′ nl nl′ lt ap
    mono-pair {k} {k′} x x′ un un′ nl nl′ lt (handed (inj₁ h)) =
      Equivalence.to (proj₁ (hand-twin h x′ un′ nl′ (λ e → ≺-irrefl {k} (subst (k ≺_) e lt)))) lt
    mono-pair {k} {k′} x x′ un un′ nl nl′ lt (handed (inj₂ h)) =
      Equivalence.to (proj₁ (twin-sym (hand-twin h x un nl (λ e → ≺-irrefl {k} (subst (k ≺_) (sym e) lt))))) lt

    mono′ : ∀ {k k′ e e′} → TR (Pd op) k e → TR (Pd op) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′ → k ≺ k′ → φ′ k ≺ φ′ k′
    mono′ x x′ un un′ nl nl′ lt = mono-pair x x′ un un′ nl nl′ lt (pair (part (j→ x)) (part (j→ x′)))

    -- Two unpinned joiner rows order as their images do.
    mono← : ∀ {k k′ e e′} → TR (Pd op) k e → TR (Pd op) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′
          → φ′ k ≺ φ′ k′ → k ≺ k′
    mono← {k} {k′} x x′ un un′ nl nl′ lt* = go (≼-or-≻ k k′)
      where
        same-or : k ≺ k′ ⊎ k ≡ k′ → k ≺ k′
        same-or (inj₁ lt) = lt
        same-or (inj₂ eq) = ⊥-elim (≺-irrefl {φ′ k′} (subst (λ z → φ′ z ≺ φ′ k′) eq lt*))
        go : k ≼ k′ ⊎ k′ ≺ k → k ≺ k′
        go (inj₁ le) = same-or (≼-split {k} {k′} le)
        go (inj₂ gt) = ⊥-elim (≺-absurd {φ′ k} {φ′ k′} lt* (mono′ x′ x un′ un nl′ nl gt))

    ≼-img : ∀ {k k′ e e′} → TR (Pd op) k e → TR (Pd op) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′
          → (k ≼ k′ ⇔ φ′ k ≼ φ′ k′)
    ≼-img {k} {k′} x x′ un un′ nl nl′ = mk⇔ to from
      where
        to : k ≼ k′ → φ′ k ≼ φ′ k′
        to le lt* = le (mono← {k′} {k} x′ x un′ un nl′ nl lt*)
        from : φ′ k ≼ φ′ k′ → k ≼ k′
        from le* lt = le* (mono′ {k′} {k} x′ x un′ un nl′ nl lt)

    -- The joiner's row at a source end.
    oend-row : ∀ {c} → oM c end → Σ (Ev B) λ e → TR (Pd op) c e × Unpinned e
    oend-row {c} x = dec (done? c) (λ d → end , j← (Joining.oend x d) tt , tt) (λ nd → skip , j← (Joining.opass x nd) tt , tt)
