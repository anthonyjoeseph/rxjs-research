{-# OPTIONS --safe --guardedness #-}

-- A TAKE'S ORDER FACTS (`take-order`): its source's.  A live row of the
-- take is a row of its source, or one label under the first failing
-- value, and its image goes down the same walk from that row's image
-- (`Base`); a placement is the source's, or one label under it.  So each
-- fact about one row or placement is the source's, carried down a walk.
--
-- Only the failing value's own two rows share the row they come from:
-- their images are two labels under one image, and each sees the other
-- as whatever subscribes under either sees the value's lanes and creators
-- (`sibling`).
module simultaneous.TakeRest where

open import Data.Bool using (Bool; true; false; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import denotation.Position using (Pos; Label; root; _≟ᵖ_; _⊕_; sub; cascade)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; pin; Unpinned; _≺_)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≺-irrefl; ≺-absurd; ≼-or-≻; ≼-split; ≺-≼-≺)
open import denotation.Laws.Worlds using (_⊑_; ⊑-snoc; ⊕-identityʳ)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.PosUnder using (past-child)
open import simultaneous.OwnRows using (Own)
open import simultaneous.TableCorr using (Side; Rel; module Rel)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableDen using (Maps; Aligned; aligned-⊕)
open import simultaneous.TablePos using (Linked; linked-l*; linked-r*; Lvl; Order; Placed; alike; cut; cut-put; Twin; ord-down; ⊑ˡ-up; lt-up; apart-ext; _⊕ˡ_; ⊕ˡ-++; inst-ˡ; shownᵇ; asRow; asPut; asRead; asRoot; ns-ix; NoSub; lane-up; ψ)
open import simultaneous.PosDown using (down; pl-sub*; Aside; as-ext; before-lane; walk₂; lane-dn; two-off)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TakeKit using (Lab; lab; snoc-≺)
open import simultaneous.TableFair using (Fair; fair; clears; Seated; seat-lanes; seat-at; roots; Parts; Live; fair-ext)
open import simultaneous.TableEnv using (Rest; module RestAt; PutPast; flat-ap; img-row; shown-un)
open import simultaneous.TableFlat using (≼-ˡ)
open import simultaneous.TableTake using (Taken; take-tab; module TakeTab; module TakeRows)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; passes)

-- Kept and not.
T-no : ∀ {b} → T (not b) → ¬ T b
T-no {true} () _
T-no {false} _ ()

-- Two positions, one or apart.
pos≟ : ∀ (x y : Pos) → Dec (x ≡ y)
pos≟ x y with ≼-or-≻ x y
... | inj₂ lt = no λ { refl → ≺-irrefl {x} lt }
... | inj₁ le with ≼-split {x} {y} le
...   | inj₁ lt = no λ { refl → ≺-irrefl {x} lt }
...   | inj₂ eq = yes eq

-- A failing value's labels name no lane.
lab-ns : ∀ {l} → Lab l → NoSub [ l ]
lab-ns (inj₁ refl) = ns-ix
lab-ns (inj₂ refl) (here ())
lab-ns (inj₂ refl) (there ())

lab-sub : ∀ {l v} → Lab l → ¬ l ≡ sub v
lab-sub (inj₁ refl) ()
lab-sub (inj₂ refl) ()

-- TWO ROWS UNDER ONE VALUE, one seen from whatever subscribes under the
-- other: ordered by their labels on both sides, in one instant, under the
-- same lanes and creators, which each sees as the other does.
module _ {Γ} {Ψ : Maps Γ} {ρ : All Table Γ} where

  sib-twin : ∀ {o o* l l′} → Lab l → Lab l′ → ¬ l ≡ l′ → Twin (o ⊕ [ l ]) (o* ⊕ [ l ]) (o ⊕ [ l′ ]) (o* ⊕ [ l′ ])
  sib-twin {o} {o*} {l} {l′} a b ne =
      mk⇔ (snoc-≺ {o} {o*} a b) (snoc-≺ {o*} {o} a b)
    , mk⇔ (λ _ → trans (inst-⊕ o* _) (sym (inst-⊕ o* _))) (λ _ → trans (inst-⊕ o _) (sym (inst-⊕ o _)))
    , two-off o ne , two-off o (λ e → ne (sym e)) , two-off o* ne , two-off o* (λ e → ne (sym e))

  sibling : ∀ {o o* l l′} → Lab l → Lab l′ → ¬ l ≡ l′ → Linked o o* → (∀ m ms m* ms* → Seated Ψ ρ (o ⊕ˡ (m ∷ ms)) (o* ⊕ˡ (m* ∷ ms*)))
          → ∀ zs zs* → Fair Ψ ρ ((o ⊕ [ l ]) ⊕ˡ zs) ((o* ⊕ [ l ]) ⊕ˡ zs*) asRow (o ⊕ [ l′ ]) (o* ⊕ [ l′ ])
  sibling {o} {o*} {l} {l′} a b ne lk st zs zs* =
    fair (ord-down {asRow} {o ⊕ [ l′ ]} {o* ⊕ [ l′ ]} {o ⊕ [ l ]} {o* ⊕ [ l ]} zs zs* (sib-twin {o} {o*} b a (λ e → ne (sym e))))
      (linked-l* (linked-r* lk [ l′ ]) [ l′ ]) (clears s′) (seat-lanes s′) rf
      (λ {_} {_} {r} {r*} e e* → roots s (trans (inst-ˡ o (l ∷ zs)) (trans (sym (inst-⊕ o _)) e)) (trans (inst-ˡ o* (l ∷ zs*)) (trans (sym (inst-⊕ o* _)) e*)))
    where
      s  = st l zs l zs*
      s′ = st l′ [] l′ []

      rf : ∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live Ψ ρ i h → o ⊕ [ l′ ] ≡ h ⊕ˡ (sub x ∷ ys) → o* ⊕ [ l′ ] ≡ ψ (Ψ i) h ⊕ˡ (sub x* ∷ ys*)
         → Fair Ψ ρ ((o ⊕ [ l ]) ⊕ˡ zs) ((o* ⊕ [ l ]) ⊕ˡ zs*) asRead x x*
      rf i {h} {x} {ys} {x*} {ys*} lv e e* with lane-up o [ l′ ] {h} {x} {ys} (lab-ns b) e | lane-up o* [ l′ ] {ψ (Ψ i) h} {x*} {ys*} (lab-ns b) e*
      ... | ws , w | ws* , w* = seat-at s i {h} {x} {ws ++ (l ∷ zs)} {x*} {ws* ++ (l ∷ zs*)} lv
                                  (lane-dn {o} {h} {x} {ws} (l ∷ zs) w) (lane-dn {o*} {ψ (Ψ i) h} {x*} {ws*} (l ∷ zs*) w*)

module TakeRests {Γ A} (i : Bool) (q : A → Bool) {Ψ : Maps Γ} {ρ : All Table Γ} {P : Table A} {Q : Table (IE A)} {H H* : Pos → Set} {p p*}
  (R : Rel P Q H H* p p*) (S : Side (Taken i q P) p) (S* : Side (Taken i (passes q) Q) p*) (Rs : Rest Ψ ρ R) where

  module Tt = TakeRows i q R
  open Tt using (φ′; old; new; module K₀; from; from*)
  module R  = Rel R
  module RA = RestAt Rs
  R′ = TakeTab.rel′ i q R S S*

  -- WHERE A LIVE ROW COMES FROM: a kept row's own, a made one's failing
  -- value, its image down the same walk.
  data Base (k : Pos) (e : Ev A) : Pos → List Label → Set where
    kept : TR P k e → Unpinned e → ¬ R.Late k → ¬ K₀.W.Failed k → K₀.O.NoFail k → φ′ k ≡ R.φ k → Base k e k []
    made : ∀ {o a l} → TR P o (out a) → T (not (q a)) → ¬ K₀.W.Failed o → Lab l → k ≡ o ⊕ [ l ] → φ′ k ≡ R.φ o ⊕ [ l ] → Base k e o [ l ]

  base : ∀ {k e} → TR Tt.P′ k e → Unpinned e → ¬ K₀.Late′ k → Σ Pos λ b → Σ (List Label) (Base k e b)
  base x un nl with K₀.O.kind (from x) un
  ... | K₀.O.kept xk nF nf = _ , [] , kept xk un (K₀.nl-kept xk nl) nF nf (old xk)
  ... | K₀.O.made xo nk nF (l , refl , m) = _ , [ l ] , made xo nk nF (K₀.Tp.made-lab m) refl (new xo nk (K₀.Tp.made-lab m))

  record Live′ (k b : Pos) (zs : List Label) : Set where
    constructor live
    field
      {ev} : Ev A
      row  : TR P b ev
      un   : Unpinned ev
      nl   : ¬ R.Late b
      eq   : k ≡ b ⊕ˡ zs
      eq*  : φ′ k ≡ R.φ b ⊕ˡ zs

  nl-out : ∀ {o a} → TR P o (out a) → ¬ R.Late o
  nl-out = TakeTab.K.nl-out i q R

  lv : ∀ {k e b zs} → Base k e b zs → Live′ k b zs
  lv (kept x un nl _ _ eq*)       = live x un nl refl eq*
  lv (made x _ _ _ eq eq*)      = live x tt (nl-out x) eq eq*

  -- A fact of the row a live one comes from, down its walk.
  at : ∀ {k e} (F : Pos → Pos → Set₁) → TR Tt.P′ k e → Unpinned e → ¬ K₀.Late′ k
     → (∀ {b e₀} zs → TR P b e₀ → Unpinned e₀ → ¬ R.Late b → F (b ⊕ˡ zs) (R.φ b ⊕ˡ zs)) → F k (φ′ k)
  at F x un nl f with base x un nl
  ... | b , zs , B with lv B
  ...   | live y un′ nl′ eq eq* = subst₂ F (sym eq) (sym eq*) (f zs y un′ nl′)

  -- One row's event.
  one : ∀ {k e e′} → TR P k e → TR P k e′ → e ≡ e′
  one = R.func

  -- A take's row at a source row is that row.
  self-row : ∀ {k e e₀} → TR Tt.P′ k e → TR P k e₀ → TR P k e
  self-row x x₀ with K₀.O.from (from x)
  ... | K₀.O.self x′ _ = x′
  ... | K₀.O.new xo _ _ (_ , refl , _) = ⊥-elim (R.flat xo x₀)

  self-pin : ∀ {k r} → TR Tt.P′ k (pin r) → TR P k (pin r) × ¬ K₀.W.Failed r
  self-pin x with from x
  ... | K₀.W.left xk nF _ = xk , nF

  self-pin* : ∀ {l r} → TR Tt.Q′ l (pin r) → TR Q l (pin r)
  self-pin* y with from* y
  ... | K₀.W*.left yl _ _ = yl

  put-row : ∀ {k l} → K₀.Put′ k l → Σ (Ev A) (TR P k)
  put-row (K₀.stays x _ _ _ _ _)    = _ , x
  put-row (K₀.moves x _ _ _ _ _ _)  = _ , x
  put-row (K₀.outlives x _ _ _ _ _) = _ , x

  -- A placement, down a walk from its source's.
  record Down (k l : Pos) : Set where
    constructor dn
    field
      {l₀}  : Pos
      ws    : List Label
      {e₀}  : Ev A
      {e*}  : Ev (IE A)
      row   : TR P k e₀
      put   : R.Put k l₀
      row*  : TR Q l₀ e*
      walk  : l ≡ l₀ ⊕ˡ ws

  put-dn : ∀ {k l} → K₀.Put′ k l → Down k l
  put-dn (K₀.stays x _ pl y _ _)       = dn [] x pl y refl
  put-dn (K₀.moves x _ pl y _ _ eq)    = dn [ lab i ] x pl y eq
  put-dn (K₀.outlives x _ _ pl y _)    = dn [] x pl y refl

  ----------------------------------------------------------------------
  -- Rows against rows

  -- The two rows a failing value makes are one, or differ in label.
  row-≡ : ∀ {o l l′} → Lab l → Lab l′ → ¬ o ⊕ [ l ] ≡ o ⊕ [ l′ ] → ¬ l ≡ l′
  row-≡ _ _ ne refl = ne refl

  -- A row before one under a failing value, and not that value, lies
  -- before the value.
  before-base : ∀ {k e o a l} → TR P k e → TR P o (out a) → ¬ k ≡ o → k ≺ (o ⊕ [ l ]) → k ≺ o
  before-base {k} {o = o} {l = l} x xo ne lt with ≼-or-≻ o k
  ... | inj₂ h = h
  ... | inj₁ le with ≼-split {o} {k} le
  ...   | inj₂ refl = ⊥-elim (ne refl)
  ...   | inj₁ ok   = ⊥-elim (≺-absurd {k} {o ⊕ [ l ]} lt (past-child l ok (flat-off xo x (λ e → ne (sym e)))))
    where
      flat-off : ∀ {y y′ e e′} → TR P y e → TR P y′ e′ → ¬ y ≡ y′ → ¬ y ⊑ y′
      flat-off {y} z z′ n ([] , eq)     = n (sym (trans eq (⊕-identityʳ y)))
      flat-off     z z′ n (_ ∷ _ , refl) = R.flat z z′

  apart′ : ∀ {k k′ e e′} → TR Tt.P′ k e → TR Tt.P′ k′ e′ → Unpinned e → Unpinned e′ → ¬ K₀.Late′ k → ¬ K₀.Late′ k′ → ¬ k ≡ k′
         → ¬ φ′ k ⊑ φ′ k′
  apart′ {k} {k′} x x′ un un′ nl nl′ ne = go (base x un nl) (base x′ un′ nl′)
    where
      go : (Σ Pos λ b → Σ (List Label) (Base k _ b)) → (Σ Pos λ b → Σ (List Label) (Base k′ _ b)) → ¬ φ′ k ⊑ φ′ k′
      go (b , zs , B) (b′ , zs′ , B′) = by (pos≟ b b′)
        where
          V  = lv B
          V′ = lv B′
          by : Dec (b ≡ b′) → ¬ φ′ k ⊑ φ′ k′
          by (no nb) = subst₂ (λ u v → ¬ u ⊑ v) (sym (Live′.eq* V)) (sym (Live′.eq* V′))
            (apart-ext zs zs′ (RA.apart (Live′.row V) (Live′.row V′) (Live′.un V) (Live′.un V′) (Live′.nl V) (Live′.nl V′) nb)
              (RA.apart (Live′.row V′) (Live′.row V) (Live′.un V′) (Live′.un V) (Live′.nl V′) (Live′.nl V) (λ e → nb (sym e))))
          by (yes refl) = same B B′
            where
              same : ∀ {zs zs′} → Base k _ b zs → Base k′ _ b zs′ → ¬ φ′ k ⊑ φ′ k′
              same (kept _ _ _ _ _ _) (kept _ _ _ _ _ _) = ⊥-elim (ne refl)
              same (kept _ _ _ _ nf _) (made xo nk _ _ _ _) = ⊥-elim (T-no nk (nf xo))
              same (made xo nk _ _ _ _) (kept _ _ _ _ nf _) = ⊥-elim (T-no nk (nf xo))
              same (made _ _ _ a refl eq) (made _ _ _ a′ refl eq′) = subst₂ (λ u v → ¬ u ⊑ v) (sym eq) (sym eq′) (two-off (R.φ b) (row-≡ a a′ ne))

  -- A PLACEMENT AGAINST A LATER ROW'S IMAGE: on it, or not over it.
  put-apart′ : ∀ {k e l k′ e′} → TR Tt.P′ k e → K₀.Put′ k l → TR Tt.P′ k′ e′ → Unpinned e′ → ¬ K₀.Late′ k′ → k ≺ k′
             → ¬ l ⊑ φ′ k′ ⊎ l ≡ φ′ k′
  put-apart′ {k} {e} {l} {k′} x pu x′ un nl lt with base x′ un nl
  ... | b , _ , kept xb un′ nl′ _ _ eq* = subst (λ v → ¬ l ⊑ v ⊎ l ≡ v) (sym eq*) (on pu)
    where
      on : K₀.Put′ k l → ¬ l ⊑ R.φ b ⊎ l ≡ R.φ b
      on (K₀.stays y _ pl _ _ _)    = RA.put-apart y pl xb un′ nl′ lt
      on (K₀.outlives y _ _ pl _ _) = RA.put-apart y pl xb un′ nl′ lt
      on (K₀.moves {y = y₀} y _ pl _ _ _ refl) with RA.put-apart y pl xb un′ nl′ lt
      ... | inj₁ na = inj₁ (λ h → na (up-⊑ h))
        where
          up-⊑ : (y₀ ⊕ [ lab i ]) ⊑ R.φ b → y₀ ⊑ R.φ b
          up-⊑ = ⊑ˡ-up [ lab i ]
      ... | inj₂ refl = inj₁ (lt-up (≺-ext y₀ []))
  ... | b , _ , made {l = l₀} xb nk nFb a refl eq* = subst (λ v → ¬ l ⊑ v ⊎ l ≡ v) (sym eq*) (on (proj₂ (put-row pu)) pu)
    where
      -- a placement's row is no failing value
      nb : ∀ {e₀} → TR P k e₀ → ¬ k ≡ b
      nb xk refl with K₀.O.from (from x)
      ... | K₀.O.self x₀ ok = T-no nk (ok (one x₀ xb))
      ... | K₀.O.new xo _ _ (_ , refl , _) = R.flat xo xk

      -- not over the value's image: so on the row's, or not over it
      off : ¬ l ⊑ R.φ b → ¬ l ⊑ (R.φ b ⊕ [ l₀ ]) ⊎ l ≡ R.φ b ⊕ [ l₀ ]
      off na with pos≟ l (R.φ b ⊕ [ l₀ ])
      ... | yes eq = inj₂ eq
      ... | no ne  = inj₁ λ h → split (⊑-snoc (R.φ b) h) ne
        where
          split : l ⊑ R.φ b ⊎ l ≡ R.φ b ⊕ [ l₀ ] → ¬ l ≡ R.φ b ⊕ [ l₀ ] → ⊥
          split (inj₁ h)  _  = na h
          split (inj₂ eq) ne = ne eq

      -- the value's image fails too
      fails : Σ _ λ x₁ → TR Q (R.φ b) (out x₁) × T (not (passes q x₁))
      fails = let (x₁ , y , rd) = TakeTab.K.img-out i q R xb in x₁ , y , TakeTab.K.nk* i q R rd nk

      on : ∀ {e₀} → TR P k e₀ → K₀.Put′ k l → ¬ l ⊑ (R.φ b ⊕ [ l₀ ]) ⊎ l ≡ R.φ b ⊕ [ l₀ ]
      on xk pu₀ with before-base xk xb (nb xk) lt
      on xk (K₀.stays y _ pl yl _ ok) | kb with RA.put-apart y pl xb tt (nl-out xb) kb
      ... | inj₁ na   = off na
      ... | inj₂ refl = let (_ , yb , nk*) = fails in ⊥-elim (T-no nk* (ok (R.func* yl yb)))
      on xk (K₀.outlives y _ (f , a₁ , xf , nkf , fk) pl yl _) | kb = ⊥-elim (nFb (f , a₁ , xf , nkf , ≺-trans {f} {k} {b} fk kb))
      on xk (K₀.moves {y = y₀} y _ pl _ _ _ refl) | kb with RA.put-apart y pl xb tt (nl-out xb) kb
      ... | inj₁ na   = off (λ h → na (⊑ˡ-up [ lab i ] h))
      ... | inj₂ refl = off (lt-up (≺-ext y₀ []))

  -- A placement lies past every earlier shown row's image.
  put-past′ : PutPast R′
  put-past′ {k} {e} {k′} {_} {l} x sh nl x′ (pu , _ , _) lt with base x (shown-un sh) nl
  ... | b , _ , kept xb _ nlb _ _ eq* = subst (_≺ l) (sym eq*) (on (put-dn pu))
    where
      on : Down k′ l → R.φ b ≺ l
      on (dn {l₀} ws y pl yl refl) = subst (λ v → R.φ b ≺ v) refl (≺-≼-≺ {R.φ b} {l₀} {l₀ ⊕ˡ ws} (RA.put-past xb sh nlb y (pl , _ , yl) lt) (≼-ˡ l₀ ws))
  ... | b , _ , made {a = a} {l = l₁} xb nk nFb lb refl eq* = subst (_≺ l) (sym eq*) (on pu)
    where
      bk : b ≺ k′
      bk = ≺-trans {b} {b ⊕ [ l₁ ]} {k′} (≺-ext b []) lt

      F : K₀.W.Failed k′
      F = b , a , xb , nk , bk

      on : K₀.Put′ k′ l → (R.φ b ⊕ [ l₁ ]) ≺ l
      on (K₀.stays _ nF _ _ _ _)    = ⊥-elim (nF F)
      on (K₀.moves _ nF _ _ _ _ _)  = ⊥-elim (nF F)
      on (K₀.outlives y _ _ pl yl _) = past-child l₁ bl (flat-ap R (proj₂ (img-row R xb tt)) yl bl)
        where
          bl : R.φ b ≺ l
          bl = RA.put-past xb tt (nl-out xb) y (pl , _ , yl) bk

  -- A take's live row at a source's row the take holds is the source's.
  own-up : ∀ {k e} → TR Tt.P′ k e → Own (TR P) R.Late k → Own (TR Tt.P′) K₀.Late′ k
  own-up {k} x (e₁ , x₁ , un , nl) = _ , x , subst Unpinned (one x₁ (self-row x x₁)) un , K₀.nl-up nl

  ----------------------------------------------------------------------
  -- Seen from below a row, and from another part

  own-seat′ : ∀ {y e} → TR Tt.P′ y e → Unpinned e → ¬ K₀.Late′ y → ∀ l ls l* ls* → Seated Ψ ρ (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*))
  own-seat′ x un nl = at (λ y y* → ∀ l ls l* ls* → Seated Ψ ρ (y ⊕ˡ (l ∷ ls)) (y* ⊕ˡ (l* ∷ ls*))) x un nl
    λ zs xb un′ nl′ → walk₂ (Seated Ψ ρ) zs zs refl refl (RA.own-seat xb un′ nl′)

  -- The source's pairs a subscription sees are the take's, down a walk,
  -- but for the row it lies under.
  parts : ∀ {w w*} {K K′ : Pos → Set}
        → (∀ {k b e zs} → Base k e b zs → K′ k → (∀ us us* → Fair Ψ ρ w w* asRow (k ⊕ˡ us) (φ′ k ⊕ˡ us*)) ⊎ K b)
        → (∀ {k e l} → TR Tt.P′ k e → K₀.Put′ k l → K′ k → K k)
        → Parts Ψ ρ R w w* K → Parts Ψ ρ R′ w w* K′
  parts {w} {w*} {K} {K′} kr kp (f₁ , f₂) = g₁ , g₂
    where
      g₁ : ∀ {k e} us us* → TR Tt.P′ k e → Unpinned e → ¬ K₀.Late′ k → K′ k → Fair Ψ ρ w w* asRow (k ⊕ˡ us) (φ′ k ⊕ˡ us*)
      g₁ {k} us us* x un nl kk with base x un nl
      ... | b , zs , B with kr B kk
      ...   | inj₁ F  = F us us*
      ...   | inj₂ kb with lv B
      ...     | live xb un′ nl′ eq eq* = subst₂ (Fair Ψ ρ w w* asRow) (trans (⊕ˡ-++ b zs us) (cong (_⊕ˡ us) (sym eq))) (trans (⊕ˡ-++ (R.φ b) zs us*) (cong (_⊕ˡ us*) (sym eq*)))
                                          (f₁ (zs ++ us) (zs ++ us*) xb un′ nl′ kb)

      g₂ : ∀ {k e l} us us* → TR Tt.P′ k e → K₀.Put′ k l → K′ k → Fair Ψ ρ w w* asPut (k ⊕ˡ us) (l ⊕ˡ us*)
      g₂ {k} us us* x pu kk with put-dn pu
      ... | dn {l₀} ws y pl _ refl = subst (Fair Ψ ρ w w* asPut (k ⊕ˡ us)) (⊕ˡ-++ l₀ ws us*) (f₂ us (ws ++ us*) y pl (kp x pu kk))

  fair-below′ : ∀ {y e} → TR Tt.P′ y e → Unpinned e → ¬ K₀.Late′ y → ∀ l ls l* ls*
              → Parts Ψ ρ R′ (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
  fair-below′ {y} x un nl l ls l* ls* with base x un nl
  ... | b , _ , kept xb un′ nl′ _ nf eq* = subst (λ v → Parts Ψ ρ R′ (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)) (sym eq*)
      (parts rows (λ _ _ ne → ne) (RA.fair-below xb un′ nl′ l ls l* ls*))
    where
      rows : ∀ {k b₁ e₁ zs w w*} → Base k e₁ b₁ zs → ¬ k ≡ y → (∀ us us* → Fair Ψ ρ w w* asRow (k ⊕ˡ us) (φ′ k ⊕ˡ us*)) ⊎ ¬ b₁ ≡ y
      rows (kept _ _ _ _ _ _) ne     = inj₂ ne
      rows (made xo nk _ _ _ _) ne   = inj₂ λ { refl → T-no nk (nf xo) }
  ... | b , _ , made {l = l₁} xb nk _ lb refl eq* = subst (λ v → Parts Ψ ρ R′ (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)) (sym eq*)
      (parts rows (λ {k} x₁ pu _ → λ { refl → puts x₁ (proj₂ (put-row pu)) }) (RA.fair-below xb tt (nl-out xb) l₁ (l ∷ ls) l₁ (l* ∷ ls*)))
    where
      puts : ∀ {e₁ e₂} → TR Tt.P′ b e₁ → TR P b e₂ → ⊥
      puts x₁ y₁ with K₀.O.from (from x₁)
      ... | K₀.O.self x₀ ok = T-no nk (ok (one x₀ xb))
      ... | K₀.O.new xo _ _ (_ , refl , _) = R.flat xo y₁

      rows : ∀ {k b₁ e₁ zs} → Base k e₁ b₁ zs → ¬ k ≡ y
           → (∀ us us* → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) ((R.φ b ⊕ [ l₁ ]) ⊕ˡ (l* ∷ ls*)) asRow (k ⊕ˡ us) (φ′ k ⊕ˡ us*)) ⊎ ¬ b₁ ≡ b
      rows (kept _ _ _ _ nf _) ne = inj₂ λ { refl → T-no nk (nf xb) }
      rows {k} {b₁} (made {l = l₂} xo _ _ lb₂ refl eq₂) ne with pos≟ b₁ b
      ... | no nb    = inj₂ nb
      ... | yes refl = inj₁ λ us us* → subst (λ v → Fair Ψ ρ _ _ asRow (k ⊕ˡ us) (v ⊕ˡ us*)) (sym eq₂)
                         (fair-ext {u = b ⊕ [ l₂ ]} {R.φ b ⊕ [ l₂ ]} us us*
                           (sibling {o = b} {R.φ b} lb lb₂ (λ e → ne (cong (λ z → b ⊕ [ z ]) (sym e))) (RA.linked xb tt (nl-out xb)) (RA.own-seat xb tt (nl-out xb)) (l ∷ ls) (l* ∷ ls*)))

  ----------------------------------------------------------------------
  -- All of it

  rest : Rest Ψ ρ R′
  rest = record
    { linked = λ {k} x un nl → at₀ Linked x un nl λ zs xb un′ nl′ → linked-l* (linked-r* (RA.linked xb un′ nl′) zs) zs
    ; cuts = cuts′
    ; seen = λ {z} {z*} al ct zp → let S = RA.seen al ct zp in alike
        (λ x un nl → at₀ (Lvl z z*) x un nl λ {b} zs xb un′ nl′ →
          down (cut S xb un′ nl′) (≺-≼-≺ {z} {p} {b} zp (R.after xb)) (≺-≼-≺ {z*} {p*} {R.φ b} (proj₁ ct zp) (R.after-φ xb un′ nl′)) zs zs)
        (λ x (pu , _) → seen-put ct zp S (put-dn pu))
        (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p} {k = k} {v = v} {ys = ys} zp (Rel.after R′ x) eq))
    ; apart = apart′ ; put-apart = put-apart′ ; put-past = put-past′
    ; twin = λ {b} {u} {u*} F x un nl → at₀ (Order b u u*) x un nl λ zs xb un′ nl′ → ord-down {b} {u} {u*} zs zs (RA.twin F xb un′ nl′)
    ; put-ahead = λ {u} {u*} F {k} x pu → ahead F (put-dn pu)
    ; put-twin = put-twin′
    ; pin-fair = λ F {k} {r} {l} x pu y lt → RA.pin-fair F (proj₁ (self-pin x)) (pin-put pu (self-pin* y)) (self-pin* y) lt
    ; pin-own = pin-own′
    ; fair-below = fair-below′
    ; fair-apart = λ G → parts (λ _ _ → inj₂ tt) (λ _ _ _ → tt) (RA.fair-apart G)
    ; own-seat = own-seat′
    ; put-roots = put-roots′ }
    where
      at₀ : ∀ {k e} (F : Pos → Pos → Set) → TR Tt.P′ k e → Unpinned e → ¬ K₀.Late′ k
          → (∀ {b e₀} zs → TR P b e₀ → Unpinned e₀ → ¬ R.Late b → F (b ⊕ˡ zs) (R.φ b ⊕ˡ zs)) → F k (φ′ k)
      at₀ F x un nl f with base x un nl
      ... | b , zs , B with lv B
      ...   | live y un′ nl′ eq eq* = subst₂ F (sym eq) (sym eq*) (f zs y un′ nl′)

      cuts′ : ∀ {k e} → TR Tt.P′ k e → T (shownᵇ e) → Aligned Ψ ρ k (φ′ k)
      cuts′ {k} x sh with K₀.O.kind (from x) (shown-un sh)
      ... | K₀.O.kept xk _ _ = subst (Aligned Ψ ρ k) (sym (old xk)) (RA.cuts xk sh)
      ... | K₀.O.made {o} xo nk _ (l , refl , m) = subst (Aligned Ψ ρ k) (sym (new xo nk (K₀.Tp.made-lab m)))
                                                    (aligned-⊕ {Ψ = Ψ} {ρ} (RA.cuts xo tt) l l (lab-sub (K₀.Tp.made-lab m)))

      seen-put : ∀ {z z* k l} → Lvl z z* p p* → z ≺ p → _ → Down k l → Placed z z* k l
      seen-put {z} {z*} ct zp S (dn {l₀} ws y pl yl refl) = pl-sub* (cut-put S y (pl , _ , yl)) (≺-≼-≺ {z*} {p*} {l₀} (proj₁ ct zp) (R.after* yl)) ws

      ahead : ∀ {u u* k l} → Fair Ψ ρ p p* asRow u u* → Down k l → Aside k l u u*
      ahead {u} {u*} {k} F (dn {l₀} ws y pl _ refl) = as-ext {k} {l₀} {u} {u*} [] ws [] [] (RA.put-ahead F y pl)

      put-twin′ : ∀ {k e l k′ e′} → TR Tt.P′ k e → ¬ Own (TR Tt.P′) K₀.Late′ k → K₀.Put′ k l → TR Tt.P′ k′ e′ → Unpinned e′ → ¬ K₀.Late′ k′
                → Aside k l k′ (φ′ k′)
      put-twin′ {k} x nw pu x′ un nl with put-dn pu
      ... | dn {l₀} ws y pl _ refl = at₀ (Aside k (l₀ ⊕ˡ ws)) x′ un nl λ {b} zs xb un′ nl′ →
        as-ext {k} {l₀} {b} {R.φ b} [] ws zs zs (RA.put-twin y (λ o → nw (own-up x o)) pl xb un′ nl′)

      -- A placement holding a pin is the source's own.
      pin-put : ∀ {k l r} → K₀.Put′ k l → TR Q l (pin r) → R.Put k l
      pin-put (K₀.stays _ _ pl _ _ _)       _ = pl
      pin-put (K₀.outlives _ _ _ pl _ _)    _ = pl
      pin-put (K₀.moves _ _ _ yr _ _ refl) y = ⊥-elim (R.flat* yr y)

      pin-own′ : ∀ {y e} → TR Tt.P′ y e → Unpinned e → ¬ K₀.Late′ y → ∀ {k r l p′} → TR Tt.P′ k (pin r) → K₀.Put′ k l → TR Tt.Q′ l (pin p′)
               → φ′ y ≺ p′ → y ≺ r
      pin-own′ x un nl {k} {r} {l} {p′} xk pu yl lt with base x un nl
      ... | b , _ , kept xb un′ nl′ _ _ eq* = RA.pin-own xb un′ nl′ (proj₁ (self-pin xk)) (pin-put pu (self-pin* yl)) (self-pin* yl) (subst (_≺ p′) eq* lt)
      ... | b , _ , made {l = l₁} xb nk _ _ refl eq* = ⊥-elim (proj₂ (self-pin xk) (b , _ , xb , nk ,
              RA.pin-own xb tt (nl-out xb) (proj₁ (self-pin xk)) (pin-put pu (self-pin* yl)) (self-pin* yl)
                (≺-trans {R.φ b} {R.φ b ⊕ [ l₁ ]} {p′} (≺-ext (R.φ b) []) (subst (_≺ p′) eq* lt))))

      put-roots′ : ∀ {y e e′ m} → TR Tt.P′ y e → Unpinned e → ¬ K₀.Late′ y → TR Tt.P′ y e′ → K₀.Put′ y m → ∀ l ls l* ls*
                 → ∀ {t c r r*} → instantOf y ≡ cascade t r c → instantOf m ≡ cascade t r* c → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*)) asRoot r r*
      put-roots′ x un nl x′ pu l ls l* ls* iy im with base x un nl | put-dn pu
      ... | b , _ , made xb _ _ _ refl _ | dn _ y _ _ _ = ⊥-elim (R.flat xb y)
      ... | b , _ , kept xb un′ nl′ _ _ eq* | dn {l₀} ws y pl _ refl =
        subst (λ v → Fair Ψ ρ (b ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) asRoot _ _) (sym eq*) (RA.put-roots xb un′ nl′ y pl l ls l* ls* iy (trans (sym (inst-ˡ l₀ ws)) im))

-- THE TAKE KEEPS ITS SOURCE'S ORDER FACTS.
opaque
  unfolding take-tab
  take-order : ∀ {Γ A} i (q : A → Bool) {Ψ : Maps Γ} {ρ : All Table Γ} {P Q H H* s s*} (R : Rel P Q H H* s s*) S S*
             → Rest Ψ ρ R → Rest Ψ ρ (take-tab i q R S S*)
  take-order i q R S S* Rs = TakeRests.rest i q R S S* Rs
