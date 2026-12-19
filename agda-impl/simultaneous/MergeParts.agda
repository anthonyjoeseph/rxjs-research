{-# OPTIONS --guardedness #-}

-- THE PLAIN MERGE'S PARTS IN ORDER (`PartsOrd`): two rows of different
-- parts order as their parts lie under the merge (`Base`, `Fair`); the
-- merge's images lie after its subscription and its preimages strip to
-- their part's; a join ends as its image does (`done-at`).
module simultaneous.MergeParts where

open import Data.Bool using (Bool; true; false; T; if_then_else_)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (nothing; is-just)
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
open import Relation.Nullary using (yes; no)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; pin; _≼_; _≺_; Ev; out; skip; end; Ended; module Joining)
open import simultaneous.Readings using (instantOf)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-absurd; ≼-refl; ≼-trans; ticks; ≺→≼; ≺-≼-≺; ≼-≺-≺; ≼-split; ≺-ext; ≼-or-≻)
open import denotation.Laws.Truth.Connect.Cuts using (sib-row)
open import denotation.Laws.JoinInv using (ix01)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; nl-ev)
open import simultaneous.TableKit using (TR; m-ss; m-ee; ends) renaming (M to Matches)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TableEnv using (LinkedOn; lv-of; Ren; Tab; Admits; EnvR; lw; lw*; Aligned; maps; Out; RestAt; Parts; _⊕ˡ_;
  ⊑-⊕ˡ; inst-ˡ; Fair; Twin; Ahead; twin-sym; twin-ext; ord-ext; ord-back; rel-twin; rel-pre;
  under-past)
open import simultaneous.LaneEndSched using (laneXt; laneX; readerR)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)
open import simultaneous.TableFlat using (lastWith-∈)
open import denotation.Up using (up; up-⊕)
open import Data.List.Membership.Propositional using (_∈_)
open import simultaneous.MergeCorr using (dec; flip⇔; skip-out; ⇔-subst; module MergeCorr)

-- Between a row and one at or after it of its instant, only that instant.
btw≼ : ∀ a x b → a ≺ x → x ≼ b → instantOf a ≡ instantOf b → instantOf x ≡ instantOf a
btw≼ a x b ax xb ab with instantOf x ≟ⁱ instantOf a
... | yes e = e
... | no ne = ⊥-elim (xb (instant-≺ b x (subst (_≺ⁱ instantOf x) ab (≺-instant a x ax (λ e → ne (sym e))))))

module MergeParts {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeCorr n f s ρ uρ ρι ρ* uρ* env p p* ad ad* public

  -- A JOINER'S PARTS, ORDERED.
  module PartsBy {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*)
                 (J : Joiners.Joiner Os Ls Lc al lk) where
    open Joiners Os Ls Lc al lk
    open Joins J
    open LC.Over Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lane-corr)
    open LC.Over Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lZs; lφ-ˡ) public

    pin-not-outer : ∀ {N k r} ⦃ _ : OkAt Sp N ⦄ → TR (Pd op N) k (pin r) → OuterAt N k → ⊥
    pin-not-outer x o = pin-not-j x o (j→ x)

    ----------------------------------------------------------------------
    -- THE PARTS' ORDER AMONG THEMSELVES.  An outer row lies over its
    -- source row (`Base`): the row itself, read through the shared hot,
    -- or its value's marker, under its elaborated value; two outer rows
    -- order as their source rows do (`rel-twin`).  A lane subscribes under
    -- its value, so the source's other rows are fair to it (`below`), and
    -- through it another lane's rows (`lane-fair`); its rows order against
    -- them as its record says (`RestAt.twin`, `RestAt.put-ahead`).  Its own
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

    -- A value's image read out of the shared hot.
    img-out : ∀ {N l e′} {Z : IE A → Set} → S* N l e′ → (Σ (IE A) λ v → e′ ≡ out v × Z v) → Σ (IE A) λ v → S* N l (out v)
    img-out y (v , refl , _) = v , y

    val-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → Σ (IE A) λ v → S* N (RO.φ N q) (out v)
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
    un-part (phand _ _ _ ()) un x₀ ne

    obase : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → OuterAt N k → Base N k
    obase N {k} x un nl (inj₁ (e₀ , x₀ , ne)) =
      base k e₀ x₀ u₀ (λ l → nl (src-late← x₀ l)) [] (srcZs N (RO.φ N k)) refl (trans (mg-φ-src N x₀ ne u₀) (srcAt-ˡ N (RO.φ N k)))
           (inj₁ (refl , refl , ne))
      where u₀ = un-part (part (j→ x)) un x₀ ne
    obase N x un nl (inj₂ (q , a , xo , refl)) =
      base q (out a) xo tt (nl-ev (RO.corr N) xo (λ ())) (ix 0 ∷ []) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []) refl (mg-φ-mark N xo)
           (inj₂ (refl , refl , a , refl))

    -- One source row is the base of one outer row.
    base-one : ∀ N ⦃ _ : OkAt Sp N ⦄ {b e₀ e₀′ zs zs* zs′ zs*′} → oM N b e₀ → oM N b e₀′ → Kind N b e₀ zs zs* → Kind N b e₀′ zs′ zs*′ → zs ≡ zs′
    base-one N x x′ (inj₁ (refl , _ , _)) (inj₁ (refl , _ , _))    = refl
    base-one N x x′ (inj₁ (_ , _ , ne)) (inj₂ (_ , _ , _ , refl))   = ⊥-elim (ne (RO.func x x′))
    base-one N x x′ (inj₂ (_ , _ , _ , refl)) (inj₁ (_ , _ , ne))   = ⊥-elim (ne (RO.func x′ x))
    base-one N x x′ (inj₂ (refl , _ , _)) (inj₂ (refl , _ , _))    = refl

    one-base : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ b b′ e₀ e₀′ zs zs* zs′ zs*′} → b ≡ b′ → oM N b e₀ → oM N b′ e₀′ → Kind N b e₀ zs zs* → Kind N b′ e₀′ zs′ zs*′
             → k ≡ b ⊕ˡ zs → k′ ≡ b′ ⊕ˡ zs′ → k ≺ k′ → ⊥
    one-base N {b = b} {zs′ = zs′} refl x x′ kd kd′ refl refl lt =
      ≺-irrefl {b ⊕ˡ zs′} (subst (λ z → (b ⊕ˡ z) ≺ (b ⊕ˡ zs′)) (base-one N x x′ kd kd′) lt)

    mono-b : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′} → Base N k → Base N k′ → k ≺ k′ → φ′ N k ≺ φ′ N k′
    mono-b N (base b e₀ x u nl zs zs* at img kd) (base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ kd′) lt =
      dec (b ≟ᵖ b′)
        (λ eq → ⊥-elim (one-base N eq x x′ kd kd′ at at′ lt))
        (λ ne → subst₂ _≺_ (sym img) (sym img′)
                  (Equivalence.to (proj₁ (twin-ext zs zs* zs′ zs*′ (rel-twin (Out.rest Os) N x x′ u u′ nl nl′ ne))) (subst₂ _≺_ at at′ lt)))

    -- A position's instant is its source row's.
    ins : ∀ {y z} zs → y ≡ z ⊕ˡ zs → instantOf z ≡ instantOf y
    ins {z = z} zs eq = sym (trans (cong instantOf eq) (inst-ˡ z zs))

    inst-b : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′} → Base N k → Base N k′ → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
    inst-b N (base b e₀ x u nl zs zs* at img _) (base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ _) =
      ⇔-subst (ins zs* img) (ins zs*′ img′) (ins zs at) (ins zs′ at′) (CO.inst N x x′ u u′ nl nl′)

    mono-o : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′
           → OuterAt N k → OuterAt N k′ → φ′ N k ≺ φ′ N k′
    mono-o N x x′ un un′ nl nl′ lt o o′ = mono-b N (obase N x un nl o) (obase N x′ un′ nl′ o′) lt

    inst-o : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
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
    SrcPut N k l = Σ Pos λ l′ → oM N k skip × RO.Put N k l′ × l ≡ srcAt N l′ × Σ _ (S* N l′)

    outer-put : ∀ N {k l} → OuterAt N k → Put′ N k l → SrcPut N k l
    outer-put N {k} {l} o pl = unh (subst (putAt N k l) (outer-unheld N o) pl) (outer-ends N o)
      where
        unh : putAt N k l nothing → ends-above k (Lns N) ≡ nothing → SrcPut N k l
        unh (inj₁ r) _                = r
        unh (inj₂ (ij , _)) en       = ⊥-elim (subst (λ m → T (is-just m)) en ij)

    -- Any source row's put is the source's.
    src-put : ∀ N {k e l} → oM N k e → Put′ N k l → SrcPut N k l
    src-put N {k} {l = l} x pl = unh (subst (putAt N k l) (mg-unheld N x) pl) (src-end-above N x)
      where
        unh : putAt N k l nothing → ends-above k (Lns N) ≡ nothing → SrcPut N k l
        unh (inj₁ r) _          = r
        unh (inj₂ (ij , _)) en = ⊥-elim (subst (λ m → T (is-just m)) en ij)

    -- A source put before a later outer row's source row.
    not-base : ∀ N {k b′ e₀′ zs′ zs*′ k′} → oM N k skip → oM N b′ e₀′ → Kind N b′ e₀′ zs′ zs*′ → k′ ≡ b′ ⊕ˡ zs′ → k ≺ k′ → ¬ k ≡ b′
    not-base N {k} x₀ x′ (inj₁ (refl , _ , _)) refl lt refl      = ≺-irrefl {k} lt
    not-base N x₀ x′ (inj₂ (_ , _ , _ , refl)) _ _ refl = skip-out (RO.func x₀ x′)

    -- The shared hot's row shown by `each` lies at or before any outer
    -- row over it.
    at-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {b e₀ zs zs*} → oM N b e₀ → Kind N b e₀ zs zs* → srcAt N (RO.φ N b) ≼ (RO.φ N b ⊕ˡ zs*)
    at-img N {b} x (inj₁ (_ , refl , _)) =
      subst (_≼ (RO.φ N b ⊕ˡ srcZs N (RO.φ N b))) (sym (srcAt-ˡ N (RO.φ N b))) (≼-refl {RO.φ N b ⊕ˡ srcZs N (RO.φ N b)})
    at-img N {b} x (inj₂ (_ , refl , a , refl)) =
      subst (_≼ (RO.φ N b ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []))) (sym (src-val N (proj₂ (val-img N x))))
        (≺→≼ {w ⊕ [ ix 0 ]} {((w ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ⊕ [ ix 0 ]}
          (≺-≼-≺ {w ⊕ [ ix 0 ]} {w ⊕ [ ix 1 ]} (ticks w 0) (⊑-≼ (⊑-⊕ˡ (w ⊕ [ ix 1 ]) (ix 0 ∷ ix 0 ∷ [])))))
      where w = RO.φ N b ⊕ [ sub c₁ ]

    put-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l′ b′ e₀′ zs′ zs*′} → oM N k skip → RO.Put N k l′ → oM N b′ e₀′ → Unpinned e₀′ → ¬ RO.Late N b′
            → Kind N b′ e₀′ zs′ zs*′ → k ≺ b′ → srcAt N l′ ≼ (RO.φ N b′ ⊕ˡ zs*′)
    put-img N {k} {l′} {b′} {zs*′ = zs*′} x₀ pu x′ u′ nl′ kd′ kb = pa (RestAt.put-apart (Out.rest Os) N x₀ pu x′ u′ nl′ kb)
      where
        le : ¬ l′ ⊑ RO.φ N b′ → l′ ≺ RO.φ N b′ ⊎ l′ ≡ RO.φ N b′ → srcAt N l′ ≼ (RO.φ N b′ ⊕ˡ zs*′)
        le na (inj₁ lt′) = subst (_≼ (RO.φ N b′ ⊕ˡ zs*′)) (sym (srcAt-ˡ N l′))
                             (≺→≼ {l′ ⊕ˡ srcZs N l′} {RO.φ N b′ ⊕ˡ zs*′} (ord-ext (srcZs N l′) zs*′ na lt′))
        le na (inj₂ eq)  = ⊥-elim (na (subst (l′ ⊑_) eq (⊑-refl l′)))
        pa : ¬ l′ ⊑ RO.φ N b′ ⊎ l′ ≡ RO.φ N b′ → srcAt N l′ ≼ (RO.φ N b′ ⊕ˡ zs*′)
        pa (inj₁ na) = le na (≼-split {l′} {RO.φ N b′} (CO.put-before N x₀ pu x′ u′ nl′ kb))
        pa (inj₂ eq) = subst (λ z → srcAt N z ≼ (RO.φ N b′ ⊕ˡ zs*′)) (sym eq) (at-img N x′ kd′)

    put-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′} → SrcPut N k l → Base N k′ → k ≺ k′ → l ≼ φ′ N k′
    put-src N {k} (l′ , x₀ , pu , eq , _) (base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ kd′) lt =
      subst₂ _≼_ (sym eq) (sym img′)
        (put-img N x₀ pu x′ u′ nl′ kd′
          (ord-back [] zs′ (rel-pre (Out.rel Os) x₀ x′ nb) (rel-pre (Out.rel Os) x′ x₀ (λ e → nb (sym e))) (subst (k ≺_) at′ lt)))
      where nb = not-base N x₀ x′ kd′ at′ lt

    put-before-o : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′ e′} → TR (Pd op N) k skip → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                 → OuterAt N k → OuterAt N k′ → l ≼ φ′ N k′
    put-before-o N x pl x′ un′ nl′ lt o o′ = put-src N (outer-put N o pl) (obase N x′ un′ nl′ o′) lt

    -- The pair a value's lane subscribes at.
    LS : Pos → List Label
    LS st = ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ laneXt st

    LFair : ℕ → Pos → Bool → Pos → Pos → Set₁
    LFair N q = Fair (maps env) ρ N (q ⊕ [ ix 1 ]) (laneX (st* N q))

    -- A value's lane subscribes under its row's image.
    lx-eq : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → RO.φ N q ⊕ˡ (sub c₁ ∷ LS (st* N q)) ≡ laneX (st* N q)
    lx-eq N {q} xo = subst (λ z → RO.φ N q ⊕ˡ (sub c₁ ∷ LS z) ≡ laneX z) (sym (st*-val (proj₁ (mg-valAt N xo)))) refl

    -- The source's other rows, and its puts, fair to a value's lane.
    below : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → Parts (maps env) ρ (Out.rel Os) N (q ⊕ [ ix 1 ]) (laneX (st* N q)) (λ k → ¬ k ≡ q)
    below N {q} xo =
      subst (λ z → Parts (maps env) ρ (Out.rel Os) N (q ⊕ [ ix 1 ]) z (λ k → ¬ k ≡ q)) (lx-eq N xo)
        (RestAt.fair-below (Out.rest Os) N {l = ix 1} {ls = []} {l* = sub c₁} {ls* = LS (st* N q)} xo tt (nl-ev (RO.corr N) xo (λ ())))

    -- An outer row fair to a value's lane, or that value's marker.
    outer-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k} → oM N q (out a) → Base N k → LFair N q true k (φ′ N k) ⊎ k ≡ q ⊕ [ ix 0 ]
    outer-fair N {q} xo (base b e₀ x u nl zs zs* at img kd) =
      dec (b ≟ᵖ q) (λ eq → inj₂ (on-q eq x kd at))
                   (λ ne → inj₁ (subst₂ (LFair N q true) (sym at) (sym img) (proj₁ (below N xo) zs zs* x u nl ne)))
      where
        on-q : ∀ {b₀ e₁ ys ys* k₀} → b₀ ≡ q → oM N b₀ e₁ → Kind N b₀ e₁ ys ys* → k₀ ≡ b₀ ⊕ˡ ys → k₀ ≡ q ⊕ [ ix 0 ]
        on-q refl x₁ (inj₁ (_ , _ , ne)) _ = ⊥-elim (ne (RO.func x₁ xo))
        on-q refl x₁ (inj₂ (refl , _ , _)) at₁ = at₁

    -- Another lane's row fair to a value's lane.
    lane-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ k′ e′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
              → LM a′ (q′ ⊕ [ ix 1 ]) N k′ e′ → (q′ ⊕ [ ix 1 ]) ≺ k′ → Unpinned e′ → ¬ RL (RC N xo′) k′ → LFair N q true k′ (φ′ N k′)
    lane-fair N {q} {k′ = k′} xo xo′ ne y′ ly′ un′ nl′ =
      subst (λ z → Fair (maps env) ρ N (q ⊕ [ ix 1 ]) z true k′ (φ′ N k′)) (lx-eq N xo)
      (subst (Fair (maps env) ρ N (q ⊕ [ ix 1 ]) (RO.φ N q ⊕ˡ (sub c₁ ∷ LS (st* N q))) true k′) (trans (sym (lφ-ˡ (RC N xo′) k′)) (sym (lane-φ xo′ y′ ly′)))
        (proj₁ (RestAt.fair-apart (Out.rest (LaneRec.lane (RC N xo′))) N ⦃ rc-ok N xo′ ⦄
                  (proj₁ (below N xo′) (ix 1 ∷ []) (sub c₁ ∷ LS (st* N q)) xo tt (nl-ev (RO.corr N) xo (λ ())) (λ e → ne (sym e))))
          [] (lZs (RC N xo′) k′) y′ un′ nl′ tt))

    -- A lane's twin carried to the merge's image.
    twin-lane : ∀ N {u u* q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k
              → Twin u u* k (Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N k) → Twin u u* k (φ′ N k)
    twin-lane N {u} {u*} {k = k} xo y ly tw =
      subst (Twin u u* k) (trans (sym (lφ-ˡ (RC N xo) k)) (sym (lane-φ xo y ly))) (twin-ext [] [] [] (lZs (RC N xo) k) tw)

    -- A value's marker against its own lane's rows.
    mark-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ RL (RC N xo) k
              → Twin (q ⊕ [ ix 0 ]) (φ′ N (q ⊕ [ ix 0 ])) k (φ′ N k)
    mark-twin N {q} {k = k} xo y ly un nl =
      subst (λ z → Twin (q ⊕ [ ix 0 ]) z k (φ′ N k)) (sym (mg-φ-mark N xo))
        ( mk⇔ (λ _ → past {v ⊕ [ ix 0 ]} (ticks v 0)) (λ _ → ≺-trans {q ⊕ [ ix 0 ]} {q ⊕ [ ix 1 ]} {k} (ticks q 0) ly)
        , ⇔-subst i-s refl i-s* i-φ (flip⇔ (Corr.home (Rel.corr RL′ N ⦃ rc-ok N xo ⦄) y un nl))
        , (λ w → ≺-absurd {k} {q ⊕ [ ix 1 ]} (under-past (sib-row q ix01) (ticks q 0) w) ly)
        , (λ w → ≺-irrefl {k} (≼-≺-≺ {k} {q ⊕ [ ix 0 ]} {k} (⊑-≼ w) (≺-trans {q ⊕ [ ix 0 ]} {q ⊕ [ ix 1 ]} {k} (ticks q 0) ly)))
        , (λ w → ≺-irrefl {φ′ N k} (past {φ′ N k} (under-past (sib-row v ix01) (ticks v 0) w)))
        , (λ w → ≺-irrefl {φ′ N k} (past {φ′ N k} (≼-≺-≺ {φ′ N k} {v ⊕ [ ix 0 ]} {v ⊕ [ ix 1 ]} (⊑-≼ w) (ticks v 0)))) )
      where
        v = val* N q
        sv : st* N q ≡ v ⊕ [ ix 1 ]
        sv = st*-val (proj₁ (mg-valAt N xo))
        R = RC N xo
        RL′ = Out.rel (LaneRec.lane R)
        φL = Rel.φ RL′ N
        past : ∀ {z} → z ≺ (v ⊕ [ ix 1 ]) → z ≺ φ′ N k
        past {z} h = subst (z ≺_) (trans (sym (lφ-ˡ R k)) (sym (lane-φ xo y ly)))
          (≺-≼-≺ {z} {φL k} (≺-≼-≺ {z} {laneX (v ⊕ [ ix 1 ])}
             (≺-≼-≺ {z} {v ⊕ [ ix 1 ]} h (⊑-≼ (⊑-⊕ˡ (v ⊕ [ ix 1 ]) (ix 0 ∷ ix 1 ∷ laneXt (v ⊕ [ ix 1 ])))))
             (subst (λ z → laneX z ≼ φL k) sv (Rel.after-φ RL′ ⦃ rc-ok N xo ⦄ y un nl)))
           (⊑-≼ (⊑-⊕ˡ (φL k) (lZs R k))))
        i-s : instantOf (q ⊕ [ ix 1 ]) ≡ instantOf (q ⊕ [ ix 0 ])
        i-s = trans (inst-⊕ q [ ix 1 ]) (sym (inst-⊕ q [ ix 0 ]))
        i-s* : instantOf (laneX (st* N q)) ≡ instantOf (v ⊕ [ ix 0 ])
        i-s* = trans (cong (λ z → instantOf (laneX z)) sv) (trans (inst-ˡ (v ⊕ [ ix 1 ]) (ix 0 ∷ ix 1 ∷ laneXt (v ⊕ [ ix 1 ]))) (trans (inst-⊕ v [ ix 1 ]) (sym (inst-⊕ v [ ix 0 ]))))
        i-φ : instantOf (φL k) ≡ instantOf (φ′ N k)
        i-φ = sym (trans (cong instantOf (lane-φ xo y ly)) (trans (cong instantOf (lφ-ˡ R k)) (inst-ˡ (φL k) (lZs R k))))

    outer-lane-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {k q a k′ e′} → Base N k → (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k′ e′ → (q ⊕ [ ix 1 ]) ≺ k′ → Unpinned e′
                    → ¬ RL (RC N xo) k′ → Twin k (φ′ N k) k′ (φ′ N k′)
    outer-lane-twin N {k} {q} {k′ = k′} B xo y ly un nl = ol (outer-fair N xo B)
      where
        ol : LFair N q true k (φ′ N k) ⊎ k ≡ q ⊕ [ ix 0 ] → Twin k (φ′ N k) k′ (φ′ N k′)
        ol (inj₁ F)  = twin-lane N xo y ly (RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ F y un nl)
        ol (inj₂ eq) = subst (λ z → Twin z (φ′ N z) k′ (φ′ N k′)) (sym eq) (mark-twin N xo y ly un nl)

    lane-lane-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e q′ a′ k′ e′} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ RL (RC N xo) k
                   → (xo′ : oM N q′ (out a′)) → LM a′ (q′ ⊕ [ ix 1 ]) N k′ e′ → (q′ ⊕ [ ix 1 ]) ≺ k′ → Unpinned e′ → ¬ RL (RC N xo′) k′
                   → ¬ q′ ≡ q → Twin k (φ′ N k) k′ (φ′ N k′)
    lane-lane-twin N xo y ly un nl xo′ y′ ly′ un′ nl′ ne =
      twin-sym (twin-lane N xo y ly (RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (lane-fair N xo xo′ ne y′ ly′ un′ nl′) y un nl))

    twin-x : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
           → Apart N k k′ e e′ → Twin k (φ′ N k) k′ (φ′ N k′)
    twin-x N x x′ un un′ nl nl′ (inj₁ (o , q′ , a′ , xo′ , e₀′ , y′ , ly′ , ee′)) =
      outer-lane-twin N (obase N x un nl o) xo′ y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′)
    twin-x N x x′ un un′ nl nl′ (inj₂ (inj₁ ((q , a , xo , e₀ , y , ly , ee) , o′))) =
      twin-sym (outer-lane-twin N (obase N x′ un′ nl′ o′) xo y ly (unp₀ ee un) (lane-nl xo y ly nl))
    twin-x N x x′ un un′ nl nl′ (inj₂ (inj₂ (q , q′ , (a , xo , e₀ , y , ly , ee) , (a′ , xo′ , e₀′ , y′ , ly′ , ee′) , ne))) =
      lane-lane-twin N xo y ly (unp₀ ee un) (lane-nl xo y ly nl) xo′ y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′) (λ e → ne (sym e))

    mono-x : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′
           → Apart N k k′ e e′ → φ′ N k ≺ φ′ N k′
    mono-x N x x′ un un′ nl nl′ lt ap = Equivalence.to (proj₁ (twin-x N x x′ un un′ nl nl′ ap)) lt

    inst-x : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
           → Apart N k k′ e e′ → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
    inst-x N x x′ un un′ nl nl′ ap = mk⇔ (Equivalence.from i) (Equivalence.to i)
      where i = proj₁ (proj₂ (twin-x N x x′ un un′ nl nl′ ap))

    -- A lane's put, the lane's own read one label down.
    -- Its landing a row of the elaborated lane.
    lput-xr : ∀ {N} {R : LaneRec N} {k l} → lPut R k l
            → Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane R)) N k l′ × Σ _ (TR (LaneRec.tab* R) l′) × Σ Label λ x → l ≡ l′ ⊕ [ x ]
    lput-xr ((l′ , pu , _ , inj₁ e , e* , r , _) , _) = l′ , pu , (e* , r) , _ , e
    lput-xr ((l′ , pu , _ , inj₂ e , e* , r , _) , _) = l′ , pu , (e* , r) , _ , e

    lput-x : ∀ {N} {R : LaneRec N} {k l} → lPut R k l → Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane R)) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]
    lput-x {N} {R} {k} {l} pl = proj₁ w , proj₁ (proj₂ w) , proj₂ (proj₂ (proj₂ w))
      where w = lput-xr {N} {R} {k} {l} pl

    ahead-put : ∀ {k l′ k′ w* x} → Ahead k l′ k′ w* → k ≺ k′ → (l′ ⊕ [ x ]) ≼ w*
    ahead-put {l′ = l′} {w* = w*} {x} (f , nu , _) lt = ≺→≼ {l′ ⊕ [ x ]} {w*} (ord-ext (x ∷ []) [] nu (Equivalence.to f lt))

    -- A lane's put before a later row fair to the lane.
    lane-put-x : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ l k′} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e₀ → (q ⊕ [ ix 1 ]) ≺ k → Put′ N k l
               → LFair N q true k′ (φ′ N k′) → k ≺ k′ → l ≼ φ′ N k′
    lane-put-x N {k = k} {l = l} {k′ = k′} xo y ly pl F lt = go (lput-x {N} {RC N xo} {k} {l} (lane-put→ xo y ly pl))
      where
        go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≼ φ′ N k′
        go (l′ , pu , x , refl) = ahead-put {k} {l′} {k′} {φ′ N k′} {x} (RestAt.put-ahead (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ {k′} {φ′ N k′} F {k} {_} {l′} y pu) lt

    -- A source put before a later lane row.
    src-lane-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k l k′ e′} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k′ e′ → (q ⊕ [ ix 1 ]) ≺ k′ → Unpinned e′ → ¬ RL (RC N xo) k′
                 → SrcPut N k l → k ≺ k′ → l ≼ φ′ N k′
    src-lane-put N {q} {a} {k} {k′ = k′} xo y ly un nl (l′ , x₀ , pu , eq , _) lt =
      subst₂ _≼_ (sym (trans eq (srcAt-ˡ N l′))) (trans (sym (lφ-ˡ (RC N xo) k′)) (sym (lane-φ xo y ly)))
        (≺→≼ {l′ ⊕ˡ srcZs N l′} {φL k′ ⊕ˡ lZs (RC N xo) k′} (ord-ext [] (lZs (RC N xo) k′) (proj₁ (proj₂ ah)) (Equivalence.to (proj₁ ah) lt)))
      where
        φL = Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N
        nq : ¬ k ≡ q
        nq e = skip-out (RO.func x₀ (subst (λ z → oM N z (out a)) (sym e) xo))
        ah : Ahead k (l′ ⊕ˡ srcZs N l′) k′ (φL k′)
        ah = RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (proj₂ (below N xo) [] (srcZs N l′) x₀ pu nq) y un nl

    lane-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ l k′ e′} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e₀ → (q ⊕ [ ix 1 ]) ≺ k → Put′ N k l
                → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                → OuterAt N k′ ⊎ (Σ Pos λ q′ → LaneAt N q′ k′ e′ × ¬ q ≡ q′) → l ≼ φ′ N k′
    lane-before N {q = q} {k = k} {l = l} {k′ = k′} xo y ly pl x′ un′ nl′ lt (inj₁ o′) = ob (outer-fair N xo (obase N x′ un′ nl′ o′))
      where
        ob : LFair N q true k′ (φ′ N k′) ⊎ k′ ≡ q ⊕ [ ix 0 ] → l ≼ φ′ N k′
        ob (inj₁ F)  = lane-put-x N xo y ly pl F lt
        ob (inj₂ eq) = ⊥-elim (≺-irrefl {k} (≺-trans {k} {q ⊕ [ ix 0 ]} {k} (subst (k ≺_) eq lt) (≺-trans {q ⊕ [ ix 0 ]} {q ⊕ [ ix 1 ]} {k} (ticks q 0) ly)))
    lane-before N xo y ly pl x′ un′ nl′ lt (inj₂ (q′ , (a′ , xo′ , e₀′ , y′ , ly′ , ee′) , ne)) =
      lane-put-x N xo y ly pl (lane-fair N xo xo′ (λ e → ne (sym e)) y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′)) lt

    put-before-x : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′ e′} → TR (Pd op N) k skip → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                 → Apart N k k′ skip e′ → l ≼ φ′ N k′
    put-before-x N x pl x′ un′ nl′ lt (inj₁ (o , q′ , a′ , xo′ , e₀′ , y′ , ly′ , ee′)) =
      src-lane-put N xo′ y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′) (outer-put N o pl) lt
    put-before-x N x pl x′ un′ nl′ lt (inj₂ (inj₁ ((q , a , xo , e₀ , y , ly , ee) , o′))) = lane-before N xo y ly pl x′ un′ nl′ lt (inj₁ o′)
    put-before-x N x pl x′ un′ nl′ lt (inj₂ (inj₂ (q , q′ , (a , xo , e₀ , y , ly , ee) , L′ , ne))) =
      lane-before N xo y ly pl x′ un′ nl′ lt (inj₂ (q′ , L′ , ne))

    pin-before-x : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r l k′ e′} → TR (Pd op N) k (pin r) → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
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

    src-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {b e₀} → oM N b e₀ → Unpinned e₀ → ¬ RO.Late N b → ∀ zs → c₁ ≺ (RO.φ N b ⊕ˡ zs)
    src-after N {b} x u nl zs =
      ≺-≼-≺ {c₁} {RO.φ N b} {RO.φ N b ⊕ˡ zs} (≺-≼-≺ {c₁} {sp*} {RO.φ N b} c₁-sp* (RO.after-φ x u nl)) (⊑-≼ (⊑-⊕ˡ (RO.φ N b) zs))

    base-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {k} → Base N k → c₁ ≺ φ′ N k
    base-after N {k} (base b e₀ x u nl zs zs* at img kd) = subst (c₁ ≺_) (sym img) (src-after N x u nl zs*)

    lane-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) (y : LM a (q ⊕ [ ix 1 ]) N k e) (ly : (q ⊕ [ ix 1 ]) ≺ k) → Unpinned e
               → ¬ RL (RC N xo) k → c₁ ≺ φ′ N k
    lane-after N {q} {k = k} xo y ly un nl =
      subst (c₁ ≺_) (trans (sym (lφ-ˡ R k)) (sym (lane-φ xo y ly)))
        (≺-≼-≺ {c₁} {φL k} {φL k ⊕ˡ lZs R k}
          (≺-≼-≺ {c₁} {laneX (st* N q)} {φL k} (subst (c₁ ≺_) (lx-eq N xo) (src-after N xo tt (nl-ev (RO.corr N) xo (λ ())) (sub c₁ ∷ LS (st* N q))))
                 (Rel.after-φ (Out.rel (LaneRec.lane R)) ⦃ rc-ok N xo ⦄ y un nl))
          (⊑-≼ (⊑-⊕ˡ (φL k) (lZs R k))))
      where
        R = RC N xo
        φL = Rel.φ (Out.rel (LaneRec.lane R)) N

    part-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → Part N k e → Unpinned e → ¬ Late′ N k → c₁ ≺ φ′ N k
    part-after N x (pmark xo)         un nl = base-after N (obase N x un nl (inj₂ (_ , _ , xo , refl)))
    part-after N x (psrc x₀ ne _)     un nl = base-after N (obase N x un nl (inj₁ (_ , x₀ , ne)))
    part-after N x (plane xo y ly ee) un nl = lane-after N xo y ly (unp₀ ee un) (lane-nl xo y ly nl)
    part-after N x (phand _ _ _ ()) un nl

    mg-after-φ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → c₁ ≼ φ′ N k
    mg-after-φ {N} {k} x un nl = ≺→≼ {c₁} {φ′ N k} (part-after N x (part (j→ x)) un nl)

    -- A put row is a source row or a lane's: no marker is put.
    part-put : ∀ N {k e l} → Part N k e → Put′ N k l
             → (Σ (Ev A) λ e′ → oM N k e′ × Put′ N k l)
             ⊎ (Σ Pos λ q → Σ A λ a → Σ (Ev B) λ e′ → oM N q (out a) × LnM N q a k e′ × Put′ N k l)
    part-put N (pmark xo) pl                     = ⊥-elim (RO.flat xo (proj₁ (proj₂ (outer-put N (inj₂ (_ , _ , xo , refl)) pl))))
    part-put N (psrc x₀ ne _) pl                 = inj₁ (_ , x₀ , pl)
    part-put N (plane {q} {a} xo y ly ee) pl     = inj₂ (q , a , _ , xo , (y , ly) , pl)
    part-put N (phand _ _ _ ()) pl

    mg-put-split : ∀ N {k e l} → MJ.Jc N k e → Put′ N k l
                 → (Σ (Ev A) λ e′ → oM N k e′ × Put′ N k l)
                 ⊎ (Σ Pos λ q → Σ A λ a → Σ (Ev B) λ e′ → oM N q (out a) × LnM N q a k e′ × Put′ N k l)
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

    part-bk : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → Part N k e → Unpinned e → ¬ Late′ N k → k ∈ bk′ N (φ′ N k)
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
                 (Rel.in-bk (Out.rel (LaneRec.lane (RC N xo))) ⦃ rc-ok N xo ⦄ y (unp₀ ee un) (lane-nl xo y ly nl)) (lane-up (RC N xo) k)))
    part-bk N x (phand _ _ _ ()) un nl

    mg-in-bk : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → k ∈ bk′ N (φ′ N k)
    mg-in-bk {N} x un nl = part-bk N x (part (j→ x)) un nl

    -- A LANE ROW'S IMAGE IS IN THE IMAGE'S FIRST INSTANT exactly when the
    -- row is in the merge's: the lane's home, and its value's.
    home-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e
              → ¬ RL (RC N xo) k → (instantOf (lφ (RC N xo) k) ≡ instantOf c₁ ⇔ instantOf k ≡ instantOf p)
    home-lane N {q} {k = k} xo y ly un nl = mk⇔ to′ from′
      where
        R = RC N xo
        RL′ = Out.rel (LaneRec.lane R)
        φL = Rel.φ RL′ N
        Sl = q ⊕ [ ix 1 ]
        Sl* = laneX (st* N q)
        nlq = nl-ev (RO.corr N) xo (λ ())
        H = Corr.home (Rel.corr RL′ N ⦃ rc-ok N xo ⦄) y un nl
        HS = Corr.home (RO.corr N) xo tt nlq
        i-lφ : instantOf (lφ R k) ≡ instantOf (φL k)
        i-lφ = trans (cong instantOf (lφ-ˡ R k)) (inst-ˡ (φL k) (lZs R k))
        i-S* : instantOf Sl* ≡ instantOf (RO.φ N q)
        i-S* = trans (inst-ˡ (st* N q) (ix 0 ∷ ix 1 ∷ laneXt (st* N q))) (trans (cong instantOf (st*-val (proj₁ (mg-valAt N xo))))
                 (trans (inst-⊕ (val* N q) [ ix 1 ]) (inst-ˡ (RO.φ N q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []))))
        pS : p ≺ Sl
        pS = ≼-≺-≺ {p} {q} {Sl} (RO.after xo) (≺-ext q [])
        c₁S* : c₁ ≺ Sl*
        c₁S* = subst (c₁ ≺_) (lx-eq N xo) (src-after N xo tt nlq (sub c₁ ∷ LS (st* N q)))
        S*lφ : Sl* ≼ lφ R k
        S*lφ = ≼-trans {Sl*} {φL k} {lφ R k} (Rel.after-φ RL′ ⦃ rc-ok N xo ⦄ y un nl)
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
    pin-past-x : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a r p′ q₀ a₀ k₀ b} (xo : oM N q (out a)) → (∀ {u u*} → LFair N q true u u* → u* ≺ p′ → u ≺ r)
               → oM N q₀ (out a₀) → ¬ q₀ ≡ q → LM a₀ (q₀ ⊕ [ ix 1 ]) N k₀ (out b) → (q₀ ⊕ [ ix 1 ]) ≺ k₀ → φ′ N k₀ ≺ p′ → k₀ ≺ r
    pin-past-x N xo fc xo₀ ne y₀ ly₀ lt =
      fc (lane-fair N xo xo₀ ne y₀ ly₀ tt (nl-ev (Rel.corr (Out.rel (LaneRec.lane (RC N xo₀))) N ⦃ rc-ok N xo₀ ⦄) y₀ (λ ()))) lt


    mono-pair : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′
              → Pair N k k′ e e′ → φ′ N k ≺ φ′ N k′
    mono-pair N x x′ un un′ nl nl′ lt (same xo y ly ee y′ ly′ ee′) =
      subst₂ _≺_ (sym (lane-φ xo y ly)) (sym (lane-φ xo y′ ly′))
        (Corr.mono (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) y y′ (unp₀ ee un) (unp₀ ee′ un′) (lane-nl xo y ly nl) (lane-nl xo y′ ly′ nl′) lt)
    mono-pair N x x′ un un′ nl nl′ lt (outer o o′) = mono-o N x x′ un un′ nl nl′ lt o o′
    mono-pair N x x′ un un′ nl nl′ lt (apart ap)   = mono-x N x x′ un un′ nl nl′ lt ap
    mono-pair N x x′ un un′ nl nl′ lt (handed (inj₁ (_ , _ , _ , _ , _ , _ , () , _)))
    mono-pair N x x′ un un′ nl nl′ lt (handed (inj₂ (_ , _ , _ , _ , _ , _ , () , _)))

    mono′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′ → φ′ N k ≺ φ′ N k′
    mono′ N x x′ un un′ nl nl′ lt = mono-pair N x x′ un un′ nl nl′ lt (pair (part (j→ x)) (part (j→ x′)))

    -- Two unpinned merge rows order as their images do.
    mono← : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
          → φ′ N k ≺ φ′ N k′ → k ≺ k′
    mono← N {k} {k′} x x′ un un′ nl nl′ lt* = go (≼-or-≻ k k′)
      where
        same-or : k ≺ k′ ⊎ k ≡ k′ → k ≺ k′
        same-or (inj₁ lt) = lt
        same-or (inj₂ eq) = ⊥-elim (≺-irrefl {φ′ N k′} (subst (λ z → φ′ N z ≺ φ′ N k′) eq lt*))
        go : k ≼ k′ ⊎ k′ ≺ k → k ≺ k′
        go (inj₁ le) = same-or (≼-split {k} {k′} le)
        go (inj₂ gt) = ⊥-elim (≺-absurd {φ′ N k} {φ′ N k′} lt* (mono′ N x′ x un′ un nl′ nl gt))

    ≼-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
          → (k ≼ k′ ⇔ φ′ N k ≼ φ′ N k′)
    ≼-img N {k} {k′} x x′ un un′ nl nl′ = mk⇔ to from
      where
        to : k ≼ k′ → φ′ N k ≼ φ′ N k′
        to le lt* = le (mono← N {k′} {k} x′ x un′ un nl′ nl lt*)
        from : φ′ N k ≼ φ′ N k′ → k ≼ k′
        from le* lt = le* (mono′ N {k′} {k} x′ x un′ un nl′ nl lt)

    -- The merge's row at a source end, and at a lane end.
    oend-row : ∀ N {c} → oM N c end → Σ (Ev B) λ e → TR (Pd op N) c e × Unpinned e
    oend-row N {c} x = dec (done? N c) (λ d → end , j← (Joining.oend x d) tt , tt) (λ nd → skip , j← (Joining.opass x nd) tt , tt)

  -- THE PLAIN MERGE'S END, decided as its image's.
  module PartsOrd {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*) where
    open Over Os Ls Lc al lk
    open LC.Over Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lane-corr)
    open PartsBy Os Ls Lc al lk mergeJ

    lane-of-val* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a l e′} → oM N q (out a) → LM* a (val* N q ⊕ [ ix 1 ]) N l e′ → LM* a (st* N q) N l e′
    lane-of-val* N {q} {a} {l} {e′} xo y = subst (λ z → LM* a z N l e′) (sym (st*-val (proj₁ (mg-valAt N xo)))) y

    lend-row : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} → oM N q (out a) → LM a (q ⊕ [ ix 1 ]) N c end → Σ (Ev B) λ e → TR (Pd (mergeᶠ nothing) N) c e × Unpinned e
    lend-row N {c = c} xo y =
      dec (done? N c) (λ d → end , j← (Joining.lend xo tt (y , lane-past N xo y) (λ ()) (λ ()) d) tt , tt)
                      (λ nd → skip , j← (Joining.lpass xo tt (y , lane-past N xo y) (λ ()) (λ ()) nd) tt , tt)

    -- A value orders against a source row as its image does.
    vo-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {c e₀} → oM N c e₀ → (∀ {a′} → ¬ e₀ ≡ out a′) → Unpinned e₀ → ¬ RO.Late N c
           → ∀ {q a} → oM N q (out a) → (q ≺ c ⇔ val* N q ≺ φ′ N c)
    vo-src N {c} x ne u nl {q} {a} xo =
      mk⇔ (λ lt → subst (val* N q ≺_) (sym φc) (Equivalence.to tw lt)) (λ lt → Equivalence.from tw (subst (val* N q ≺_) φc lt))
      where
        φc : φ′ N c ≡ RO.φ N c ⊕ˡ srcZs N (RO.φ N c)
        φc = trans (mg-φ-src N x ne u) (srcAt-ˡ N (RO.φ N c))
        tw : (q ≺ c ⇔ val* N q ≺ (RO.φ N c ⊕ˡ srcZs N (RO.φ N c)))
        tw = proj₁ (twin-ext [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) [] (srcZs N (RO.φ N c))
                      (rel-twin (Out.rest Os) N xo x tt u (nl-ev (RO.corr N) xo (λ ())) nl
                        (λ eq → ne (RO.func x (subst (λ z → oM N z (out a)) eq xo)))))

    -- Two values order as their images.
    val-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → ¬ q ≡ q′ → Twin q (val* N q) q′ (val* N q′)
    val-twin N xo xo′ ne =
      twin-ext [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])
        (rel-twin (Out.rest Os) N xo xo′ tt tt (nl-ev (RO.corr N) xo (λ ())) (nl-ev (RO.corr N) xo′ (λ ())) ne)

    val≺ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → (q ≺ q′ ⇔ val* N q ≺ val* N q′)
    val≺ N {q} {q′ = q′} xo xo′ = dec (q ≟ᵖ q′) same-v (λ ne → proj₁ (val-twin N xo xo′ ne))
      where
        same-v : q ≡ q′ → (q ≺ q′ ⇔ val* N q ≺ val* N q′)
        same-v refl = mk⇔ (λ lt → ⊥-elim (≺-irrefl {q} lt)) (λ lt → ⊥-elim (≺-irrefl {val* N q} lt))

    val-inj : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → val* N q ≡ val* N q′ → q ≡ q′
    val-inj N {q} {q′ = q′} xo xo′ eq = dec (q ≟ᵖ q′) (λ e → e) (λ ne → ⊥-elim (v-apart (val-twin N xo xo′ ne)))
      where
        v-apart : Twin q (val* N q) q′ (val* N q′) → ⊥
        v-apart (_ , _ , _ , _ , na , _) = na (subst (val* N q ⊑_) eq (⊑-refl (val* N q)))

    -- Another value is fair to a lane (`below`).
    val-fair-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) → oM N q′ (out a′) → ¬ q′ ≡ q
                  → Fair (maps env) ρ N (q ⊕ [ ix 1 ]) (laneX (st* N q)) true q′ (val* N q′)
    val-fair-lane N xo x′ ne = proj₁ (below N xo) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) x′ tt (nl-ev (RO.corr N) x′ (λ ())) ne

    -- A lane's shown row, another value, and their images.
    row-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e q₂ a₂} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → Unpinned e → ¬ RL (RC N xo) k
             → oM N q₂ (out a₂) → ¬ q₂ ≡ q → Twin k (lφ (RC N xo) k) q₂ (val* N q₂)
    row-twin N {q} {k = k} {q₂ = q₂} xo y un nl xo₂ ne =
      twin-sym (subst (Twin q₂ (val* N q₂) k) (sym (lφ-ˡ (RC N xo) k)) (twin-ext [] [] [] (lZs (RC N xo) k)
        (RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄
           (proj₁ (below N xo) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) xo₂ tt (nl-ev (RO.corr N) xo₂ (λ ())) ne) y un nl)))

    row< : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e q₂ a₂} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → Unpinned e → ¬ RL (RC N xo) k
         → oM N q₂ (out a₂) → ¬ q₂ ≡ q → (k ≺ q₂ ⇔ lφ (RC N xo) k ≺ val* N q₂)
    row< N xo y un nl xo₂ ne = proj₁ (row-twin N xo y un nl xo₂ ne)

    -- A lane's put, another value, and its image.
    val-ahead : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e l′ q₂ a₂} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e
              → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ → oM N q₂ (out a₂) → ¬ q₂ ≡ q → Ahead k l′ q₂ (val* N q₂)
    val-ahead N xo y P xo₂ ne =
      RestAt.put-ahead (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄
        (proj₁ (below N xo) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) xo₂ tt (nl-ev (RO.corr N) xo₂ (λ ())) ne) y P

    -- Another value before a lane's shown row exactly where its image is
    -- before the row's.
    row> : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e q₂ a₂} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → Unpinned e → ¬ RL (RC N xo) k
         → oM N q₂ (out a₂) → ¬ q₂ ≡ q → (q₂ ≺ k ⇔ val* N q₂ ≺ lφ (RC N xo) k)
    row> N xo y un nl xo₂ ne = proj₁ (twin-sym (row-twin N xo y un nl xo₂ ne))

    -- A value orders against a lane's row as its image does: its own
    -- lane's past both, another's as the lane's record orders them.
    vo-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁ a₁ c} (xo₁ : oM N q₁ (out a₁)) → LM a₁ (q₁ ⊕ [ ix 1 ]) N c end → (q₁ ⊕ [ ix 1 ]) ≺ c
            → ∀ {q a} → oM N q (out a) → (q ≺ c ⇔ val* N q ≺ φ′ N c)
    vo-lane N {q₁} {c = c} xo₁ y ly {q} xo = dec (q ≟ᵖ q₁) own-l other-l
      where
        own-l : q ≡ q₁ → (q ≺ c ⇔ val* N q ≺ φ′ N c)
        own-l refl =
          mk⇔ (λ _ → ≺-trans {val* N q} {st* N q} {φ′ N c} (subst (val* N q ≺_) (sym (st*-val (proj₁ (mg-valAt N xo₁)))) (≺-ext (val* N q) []))
                       (subst (st* N q ≺_) (sym (lane-φ xo₁ y ly)) (lane-past* N xo₁ (lane-end* N xo₁ y))))
              (λ _ → ≺-trans {q} {q ⊕ [ ix 1 ]} {c} (≺-ext q []) ly)
        other-l : ¬ q ≡ q₁ → (q ≺ c ⇔ val* N q ≺ φ′ N c)
        other-l ne = proj₁ (twin-lane N xo₁ y ly (RestAt.twin (Out.rest (LaneRec.lane (RC N xo₁))) N ⦃ rc-ok N xo₁ ⦄
                     (proj₁ (below N xo₁) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) xo tt (nl-ev (RO.corr N) xo (λ ())) ne)
                     y tt (nl-ev (lane-corr (RC N xo₁) ⦃ rc-ok N xo₁ ⦄) y (λ ()))))

    -- A JOIN ON THE MERGE'S SEATING ENDS AS ITS IMAGE DOES, whatever its
    -- joiner, where a value's lane is cut off exactly where its image's
    -- is: the merge's order facts carry every part, and the joiner enters
    -- only through which lanes run and where each is cut off.
    module DoneBy (J : Joiner)
                  (off→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} → (∀ {q′ a′} → oM N q′ (out a′) → (q′ ≺ c ⇔ val* N q′ ≺ φ′ N c))
                        → oM N q (out a) → Joiner.Off J N q c → Joiner.Off* J N (val* N q) (φ′ N c))
                  (off← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} → (∀ {q′ a′} → oM N q′ (out a′) → (q′ ≺ c ⇔ val* N q′ ≺ φ′ N c))
                        → oM N q (out a) → Joiner.Off* J N (val* N q) (φ′ N c) → Joiner.Off J N q c) where
      module DJ = Joins J

      -- A JOIN ENDS AS ITS IMAGE DOES, at a merge row each value orders
      -- against as its image does: the outer's end by its image's, each
      -- lane's by its image's (`lane-end*`, `Corr.shown←`), placed alike by
      -- the parts' order (`≼-img`).
      done-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {c e} → TR (Pd (mergeᶠ nothing) N) c e → Unpinned e → ¬ Late′ N c
              → (∀ {q a} → oM N q (out a) → (q ≺ c ⇔ val* N q ≺ φ′ N c))
              → DJ.MJ.J.Done N c ⇔ DJ.MJ*.J.Done N (φ′ N c)
      done-at N {c} x un nl vo = mk⇔ to from
        where
          ord : ∀ {k} → (Σ (Ev B) λ e′ → TR (Pd (mergeᶠ nothing) N) k e′ × Unpinned e′) → ¬ Late′ N k → (k ≼ c ⇔ φ′ N k ≼ φ′ N c)
          ord (_ , x₀ , un₀) nl₀ = ≼-img N x₀ x un₀ un nl₀ nl

          img-lane : ∀ {q a} (xo : oM N q (out a)) → Ended (LnM N q a) c → Ended (LnM* N (val* N q) a) (φ′ N c)
          img-lane xo (c₀ , (y , ly) , le) =
            lφ (RC N xo) c₀ , mg-lane-at* N xo (lane-end* N xo y)
            , subst (_≼ φ′ N c) (lane-φ xo y ly) (Equivalence.to (ord (lend-row N xo y) (lane-end-late xo y ly)) le)

          lane-of : ∀ {q* a*} → (Σ Pos λ q → Σ A λ a → oM N q (out a) × q* ≡ val* N q) → oM* N q* (out a*) → DJ.Runs* N q* → q* ≺ φ′ N c
                  → ¬ DJ.Off* N q* (φ′ N c)
                  → (∀ {q a} → oM N q (out a) → DJ.Runs N q → q ≺ c → ¬ DJ.Off N q c → Ended (LnM N q a) c) → Ended (LnM* N q* a*) (φ′ N c)
          lane-of (q , a , xo , refl) xo* r* lt* nc* ls =
            subst (λ a′ → Ended (LnM* N (val* N q) a′) (φ′ N c)) (sym (each-func xo* (each-row xo)))
              (img-lane xo (ls xo (DJ.runs← N xo r*) (Equivalence.from (vo xo) lt*) (λ cu → nc* (off→ N vo xo cu))))

          to : DJ.MJ.J.Done N c → DJ.MJ*.J.Done N (φ′ N c)
          to ((c₀ , x₀ , le) , ls) =
            (srcφ N c₀ , each-end N (s*-end x₀) , subst (_≼ φ′ N c) (mg-φ-src N x₀ (λ ()) tt) (Equivalence.to (ord (oend-row N x₀) (end-late x₀)) le))
            , (λ xo* r* lt* nc* → lane-of (mg-val← N xo*) xo* r* lt* nc* ls)

          lane-from : ∀ {q a l₀} (xo : oM N q (out a)) → l₀ ≼ φ′ N c
                    → (Σ Pos λ k → Σ (Ev B) λ e₀ → l₀ ≡ lφ (RC N xo) k × LM a (q ⊕ [ ix 1 ]) N k e₀ × Unpinned e₀ × ¬ RL (RC N xo) k × Matches e₀ end)
                    → Ended (LnM N q a) c
          lane-from {q} {a} xo le* (k , e₀ , eq , yk , un₀ , _ , mt) =
            k , (y , ly) , Equivalence.from (ord (lend-row N xo y) (lane-end-late xo y ly)) (subst (_≼ φ′ N c) (trans eq (sym (lane-φ xo y ly))) le*)
            where
              y = subst (LM a (q ⊕ [ ix 1 ]) N k) (ends un₀ mt) yk
              ly = lane-past N xo y

          lane-back : ∀ {q a} (xo : oM N q (out a)) → Ended (LnM* N (val* N q) a) (φ′ N c) → Ended (LnM N q a) c
          lane-back xo (l₀ , (y* , _) , le*) = lane-from xo le* (Corr.shown← (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (lane-of-val* N xo y*) tt)

          o-back : ∀ {l₀} → l₀ ≼ φ′ N c → (Σ Pos λ c₀ → oM N c₀ end × l₀ ≡ srcφ N c₀) → Ended (oM N) c
          o-back le* (c₀ , x₀ , eq) =
            c₀ , x₀ , Equivalence.from (ord (oend-row N x₀) (end-late x₀)) (subst (_≼ φ′ N c) (trans eq (sym (mg-φ-src N x₀ (λ ()) tt))) le*)

          from : DJ.MJ*.J.Done N (φ′ N c) → DJ.MJ.J.Done N c
          from ((l₀ , x₀* , le*) , ls*) =
            o-back le* (each-end← N x₀*)
            , (λ xo r lt nc → lane-back xo (ls* (each-row xo) (DJ.runs→ N xo r) (Equivalence.to (vo xo) lt) (λ cu* → nc (off← N vo xo cu*))))

      done-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {c} → oM N c end → DJ.MJ.J.Done N c ⇔ DJ.MJ*.J.Done N (srcφ N c)
      done-src N {c} x =
        subst (λ z → DJ.MJ.J.Done N c ⇔ DJ.MJ*.J.Done N z) (mg-φ-src N x (λ ()) tt)
          (done-at N (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) (end-late x)
             (λ {q} {a} → vo-src N x (λ ()) tt (nl-ev (RO.corr N) x (λ ())) {q} {a}))
        where r = oend-row N x

      done-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N c end → (q ⊕ [ ix 1 ]) ≺ c
                → DJ.MJ.J.Done N c ⇔ DJ.MJ*.J.Done N (lφ (RC N xo) c)
      done-lane N {c = c} xo y ly =
        subst (λ z → DJ.MJ.J.Done N c ⇔ DJ.MJ*.J.Done N z) (lane-φ xo y ly)
          (done-at N (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) (lane-end-late xo y ly) (λ {q′} {a′} → vo-lane N xo y ly {q′} {a′}))
        where r = lend-row N xo y

    open DoneBy mergeJ (λ _ _ _ ()) (λ _ _ _ ()) using (done-src; done-lane) public
