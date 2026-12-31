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
module sobs.proof.takeWhile.TakeRest where

open import Data.Bool using (Bool; true; false; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import denotation.Position using (Pos; Label; _⊕_; sub; cascade)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Ev; out; pin; Unpinned; _≺_)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≺-irrefl; ≺-absurd; ≼-or-≻; ≼-split; ≼-≺-≺; ≺-≼-≺)
open import denotation.Laws.Worlds using (_⊑_; ⊑-snoc; ⊕-identityʳ)
import quickcheck.Tabled as Tb
open import sobs.implementation.Operators using (module Operators)
open import sobs.implementation.InstEmit using (IE)
open import library.Readings using (instantOf; inst-⊕)
open import library.Horizon using (Tag; past-child)
open import library.HorizonCorr using (module Inter; module SubX; Own; OwnPut)
open import library.OkAt using (OkAt)
open import sobs.proof.common.RelRecord using (Side; Rel; module Rel)
open import library.TableKit using (TR)
open import library.TableDen using (Maps; AlignedAt; alignedAt-⊕)
open import library.TablePos using (Linked; linked-l*; linked-r*; Lvl; Order; Placed; alike; cut; cut-put; Twin; ord-down; ⊑ˡ-up; lt-up; apart-ext; _⊕ˡ_; ⊕ˡ-++; inst-ˡ;
  shownᵇ; asRow; asPut; asRead; asRoot; ns-ix; NoSub; lane-up; ψ)
open import library.PosDown using (down; pl-sub*; past-dn; Aside; as-ext; before-lane; walk₂; lane-dn; two-off)
open import library.TakeKit using (Lab; lab; snoc-≺)
open import library.TableFair using (Fair; fair; clears; Seated; seat-lanes; seat-at; roots; BdFair; bdFair; EnvCut; Live; Prior; fair-ext)
open import sobs.proof.common.RelParts using (Parts)
open import sobs.proof.common.TableEnv using (Rest; module RestAt; PutPast; EnvTo; EnvFrom; World; flat-ap; img-row; shown-un)
open import sobs.proof.flatMap.TableFlat using (≼-ˡ)
open import sobs.proof.takeWhile.TableTake using (Taken; TakenBd; take-tab; module TakeTab; module TakeRows)

open Operators {C = Timeline} ending using (passes)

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
module _ {Γ} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {N : ℕ} where

  sib-twin : ∀ {o o* l l′} → Lab l → Lab l′ → ¬ l ≡ l′ → Twin (o ⊕ [ l ]) (o* ⊕ [ l ]) (o ⊕ [ l′ ]) (o* ⊕ [ l′ ])
  sib-twin {o} {o*} {l} {l′} a b ne =
      mk⇔ (snoc-≺ {o} {o*} a b) (snoc-≺ {o*} {o} a b)
    , mk⇔ (λ _ → trans (inst-⊕ o* _) (sym (inst-⊕ o* _))) (λ _ → trans (inst-⊕ o _) (sym (inst-⊕ o _)))
    , two-off o ne , two-off o (λ e → ne (sym e)) , two-off o* ne , two-off o* (λ e → ne (sym e))

  sibling : ∀ {o o* l l′} → Lab l → Lab l′ → ¬ l ≡ l′ → Linked o o* → (∀ m ms m* ms* → Seated Ψ ρ N (o ⊕ˡ (m ∷ ms)) (o* ⊕ˡ (m* ∷ ms*)))
          → ∀ zs zs* → Fair Ψ ρ N ((o ⊕ [ l ]) ⊕ˡ zs) ((o* ⊕ [ l ]) ⊕ˡ zs*) asRow (o ⊕ [ l′ ]) (o* ⊕ [ l′ ])
  sibling {o} {o*} {l} {l′} a b ne lk st zs zs* =
    fair (ord-down {asRow} {o ⊕ [ l′ ]} {o* ⊕ [ l′ ]} {o ⊕ [ l ]} {o* ⊕ [ l ]} zs zs* (sib-twin {o} {o*} b a (λ e → ne (sym e))))
      (linked-l* (linked-r* lk [ l′ ]) [ l′ ]) (clears s′) (seat-lanes s′) rf
      (λ {_} {_} {r} {r*} e e* → roots s (trans (inst-ˡ o (l ∷ zs)) (trans (sym (inst-⊕ o _)) e)) (trans (inst-ˡ o* (l ∷ zs*)) (trans (sym (inst-⊕ o* _)) e*)))
    where
      s  = st l zs l zs*
      s′ = st l′ [] l′ []

      rf : ∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live Ψ ρ N i h → o ⊕ [ l′ ] ≡ h ⊕ˡ (sub x ∷ ys) → o* ⊕ [ l′ ] ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ys*)
         → Fair Ψ ρ N ((o ⊕ [ l ]) ⊕ˡ zs) ((o* ⊕ [ l ]) ⊕ˡ zs*) asRead x x*
      rf i {h} {x} {ys} {x*} {ys*} lv e e* with lane-up o [ l′ ] {h} {x} {ys} (lab-ns b) e | lane-up o* [ l′ ] {ψ (Ψ i N) h} {x*} {ys*} (lab-ns b) e*
      ... | ws , w | ws* , w* = seat-at s i {h} {x} {ws ++ (l ∷ zs)} {x*} {ws* ++ (l ∷ zs*)} lv
                                  (lane-dn {o} {h} {x} {ws} (l ∷ zs) w) (lane-dn {o*} {ψ (Ψ i N) h} {x*} {ws*} (l ∷ zs*) w*)

module TakeRests {Γ A} (i : Bool) (q : A → Bool) {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {p p* Sp}
  (R : Rel Sp P Q H H* p p*) (S : Side (Taken i q P) (TakenBd i q P H) p) (S* : Side (Taken i (passes q) Q) (TakenBd i (passes q) Q H*) p*) (Rs : Rest Ψ ρ R) where

  module Tt = TakeRows i q R
  open Tt using (φ′; old; new; module K₀; from; from*)
  module R  = Rel R
  module RA = RestAt Rs
  R′ = TakeTab.rel′ i q R S S*

  -- WHERE A LIVE ROW COMES FROM: a kept row's own, a made one's failing
  -- value, its image down the same walk.
  data Base (N : ℕ) (k : Pos) (e : Ev A) : Pos → List Label → Set where
    kept : TR (P N) k e → Unpinned e → ¬ R.Late N k → ¬ K₀.W.Failed N k → K₀.O.NoFail N k → φ′ N k ≡ R.φ N k → Base N k e k []
    made : ∀ {o a l} → TR (P N) o (out a) → T (not (q a)) → ¬ K₀.W.Failed N o → Lab l → k ≡ o ⊕ [ l ] → φ′ N k ≡ R.φ N o ⊕ [ l ] → Base N k e o [ l ]

  base : ∀ N {k e} → TR (Tt.P′ N) k e → Unpinned e → ¬ K₀.Late′ N k → Σ Pos λ b → Σ (List Label) (Base N k e b)
  base N x un nl with K₀.O.kind N (from {N} x) un
  ... | K₀.O.kept xk nF nf = _ , [] , kept xk un (K₀.nl-kept N xk nl) nF nf (old N xk)
  ... | K₀.O.made xo nk nF (l , refl , m) = _ , [ l ] , made xo nk nF (K₀.Tp.made-lab N m) refl (new N xo nk (K₀.Tp.made-lab N m))

  record Live′ (N : ℕ) (k b : Pos) (zs : List Label) : Set where
    constructor live
    field
      {ev} : Ev A
      row  : TR (P N) b ev
      un   : Unpinned ev
      nl   : ¬ R.Late N b
      eq   : k ≡ b ⊕ˡ zs
      eq*  : φ′ N k ≡ R.φ N b ⊕ˡ zs

  nl-out : ∀ N ⦃ _ : OkAt Sp N ⦄ {o a} → TR (P N) o (out a) → ¬ R.Late N o
  nl-out N = TakeTab.K.nl-out i q R N

  lv : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e b zs} → Base N k e b zs → Live′ N k b zs
  lv N (kept x un nl _ _ eq*)       = live x un nl refl eq*
  lv N (made x _ _ _ eq eq*)      = live x tt (nl-out N x) eq eq*

  -- A fact of the row a live one comes from, down its walk.
  at : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} (F : Pos → Pos → Set₁) → TR (Tt.P′ N) k e → Unpinned e → ¬ K₀.Late′ N k
     → (∀ {b e₀} zs → TR (P N) b e₀ → Unpinned e₀ → ¬ R.Late N b → F (b ⊕ˡ zs) (R.φ N b ⊕ˡ zs)) → F k (φ′ N k)
  at N F x un nl f with base N x un nl
  ... | b , zs , B with lv N B
  ...   | live y un′ nl′ eq eq* = subst₂ F (sym eq) (sym eq*) (f zs y un′ nl′)

  -- One row's event.
  one : ∀ {N k e e′} → TR (P N) k e → TR (P N) k e′ → e ≡ e′
  one {N} = R.func {N}

  -- A take's row at a source row is that row.
  self-row : ∀ {N k e e₀} → TR (Tt.P′ N) k e → TR (P N) k e₀ → TR (P N) k e
  self-row {N} x x₀ with K₀.O.from N (from {N} x)
  ... | K₀.O.self x′ _ = x′
  ... | K₀.O.new xo _ _ (_ , refl , _) = ⊥-elim (R.flat {N} xo x₀)

  self-pin : ∀ {N k r} → TR (Tt.P′ N) k (pin r) → TR (P N) k (pin r) × ¬ K₀.W.Failed N r
  self-pin {N} x with from {N} x
  ... | K₀.W.left xk nF _ = xk , nF

  self-pin* : ∀ {N l r} → TR (Tt.Q′ N) l (pin r) → TR (Q N) l (pin r)
  self-pin* {N} y with from* {N} y
  ... | K₀.W*.left yl _ _ = yl

  put-row : ∀ {N k l} → K₀.Put′ N k l → Σ (Ev A) (TR (P N) k)
  put-row (K₀.stays x _ _ _ _ _)    = _ , x
  put-row (K₀.moves x _ _ _ _ _ _)  = _ , x
  put-row (K₀.outlives x _ _ _ _ _) = _ , x

  -- A placement, down a walk from its source's.
  record Down (N : ℕ) (k l : Pos) : Set where
    constructor dn
    field
      {l₀}  : Pos
      ws    : List Label
      {e₀}  : Ev A
      {e*}  : Ev (IE A)
      row   : TR (P N) k e₀
      put   : R.Put N k l₀
      row*  : TR (Q N) l₀ e*
      walk  : l ≡ l₀ ⊕ˡ ws

  put-dn : ∀ {N k l} → K₀.Put′ N k l → Down N k l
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
  before-base : ∀ {N k e o a l} → TR (P N) k e → TR (P N) o (out a) → ¬ k ≡ o → k ≺ (o ⊕ [ l ]) → k ≺ o
  before-base {N} {k} {o = o} {l = l} x xo ne lt with ≼-or-≻ o k
  ... | inj₂ h = h
  ... | inj₁ le with ≼-split {o} {k} le
  ...   | inj₂ refl = ⊥-elim (ne refl)
  ...   | inj₁ ok   = ⊥-elim (≺-absurd {k} {o ⊕ [ l ]} lt (past-child l ok (flat-off xo x (λ e → ne (sym e)))))
    where
      flat-off : ∀ {y y′ e e′} → TR (P N) y e → TR (P N) y′ e′ → ¬ y ≡ y′ → ¬ y ⊑ y′
      flat-off {y} z z′ n ([] , eq)     = n (sym (trans eq (⊕-identityʳ y)))
      flat-off     z z′ n (_ ∷ _ , refl) = R.flat {N} z z′

  apart′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Tt.P′ N) k e → TR (Tt.P′ N) k′ e′ → Unpinned e → Unpinned e′ → ¬ K₀.Late′ N k → ¬ K₀.Late′ N k′ → ¬ k ≡ k′
         → ¬ φ′ N k ⊑ φ′ N k′
  apart′ N {k} {k′} x x′ un un′ nl nl′ ne = go (base N x un nl) (base N x′ un′ nl′)
    where
      go : (Σ Pos λ b → Σ (List Label) (Base N k _ b)) → (Σ Pos λ b → Σ (List Label) (Base N k′ _ b)) → ¬ φ′ N k ⊑ φ′ N k′
      go (b , zs , B) (b′ , zs′ , B′) = by (pos≟ b b′)
        where
          V  = lv N B
          V′ = lv N B′
          by : Dec (b ≡ b′) → ¬ φ′ N k ⊑ φ′ N k′
          by (no nb) = subst₂ (λ u v → ¬ u ⊑ v) (sym (Live′.eq* V)) (sym (Live′.eq* V′))
            (apart-ext zs zs′ (RA.apart N (Live′.row V) (Live′.row V′) (Live′.un V) (Live′.un V′) (Live′.nl V) (Live′.nl V′) nb)
              (RA.apart N (Live′.row V′) (Live′.row V) (Live′.un V′) (Live′.un V) (Live′.nl V′) (Live′.nl V) (λ e → nb (sym e))))
          by (yes refl) = same B B′
            where
              same : ∀ {zs zs′} → Base N k _ b zs → Base N k′ _ b zs′ → ¬ φ′ N k ⊑ φ′ N k′
              same (kept _ _ _ _ _ _) (kept _ _ _ _ _ _) = ⊥-elim (ne refl)
              same (kept _ _ _ _ nf _) (made xo nk _ _ _ _) = ⊥-elim (T-no nk (nf xo))
              same (made xo nk _ _ _ _) (kept _ _ _ _ nf _) = ⊥-elim (T-no nk (nf xo))
              same (made _ _ _ a refl eq) (made _ _ _ a′ refl eq′) = subst₂ (λ u v → ¬ u ⊑ v) (sym eq) (sym eq′) (two-off (R.φ N b) (row-≡ a a′ ne))

  -- A PLACEMENT AGAINST A LATER ROW'S IMAGE: on it, or not over it.
  put-apart′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (Tt.P′ N) k e → K₀.Put′ N k l → TR (Tt.P′ N) k′ e′ → Unpinned e′ → ¬ K₀.Late′ N k′ → k ≺ k′
             → ¬ l ⊑ φ′ N k′ ⊎ l ≡ φ′ N k′
  put-apart′ N {k} {e} {l} {k′} x pu x′ un nl lt with base N x′ un nl
  ... | b , _ , kept xb un′ nl′ _ _ eq* = subst (λ v → ¬ l ⊑ v ⊎ l ≡ v) (sym eq*) (on pu)
    where
      on : K₀.Put′ N k l → ¬ l ⊑ R.φ N b ⊎ l ≡ R.φ N b
      on (K₀.stays y _ pl _ _ _)    = RA.put-apart N y pl xb un′ nl′ lt
      on (K₀.outlives y _ _ pl _ _) = RA.put-apart N y pl xb un′ nl′ lt
      on (K₀.moves {y = y₀} y _ pl _ _ _ refl) with RA.put-apart N y pl xb un′ nl′ lt
      ... | inj₁ na = inj₁ (λ h → na (up-⊑ h))
        where
          up-⊑ : (y₀ ⊕ [ lab i ]) ⊑ R.φ N b → y₀ ⊑ R.φ N b
          up-⊑ = ⊑ˡ-up [ lab i ]
      ... | inj₂ refl = inj₁ (lt-up (≺-ext y₀ []))
  ... | b , _ , made {l = l₀} xb nk nFb a refl eq* = subst (λ v → ¬ l ⊑ v ⊎ l ≡ v) (sym eq*) (on (proj₂ (put-row pu)) pu)
    where
      -- a placement's row is no failing value
      nb : ∀ {e₀} → TR (P N) k e₀ → ¬ k ≡ b
      nb xk refl with K₀.O.from N (from {N} x)
      ... | K₀.O.self x₀ ok = T-no nk (ok (one {N} x₀ xb))
      ... | K₀.O.new xo _ _ (_ , refl , _) = R.flat {N} xo xk

      -- not over the value's image: so on the row's, or not over it
      off : ¬ l ⊑ R.φ N b → ¬ l ⊑ (R.φ N b ⊕ [ l₀ ]) ⊎ l ≡ R.φ N b ⊕ [ l₀ ]
      off na with pos≟ l (R.φ N b ⊕ [ l₀ ])
      ... | yes eq = inj₂ eq
      ... | no ne  = inj₁ λ h → split (⊑-snoc (R.φ N b) h) ne
        where
          split : l ⊑ R.φ N b ⊎ l ≡ R.φ N b ⊕ [ l₀ ] → ¬ l ≡ R.φ N b ⊕ [ l₀ ] → ⊥
          split (inj₁ h)  _  = na h
          split (inj₂ eq) ne = ne eq

      -- the value's image fails too
      fails : Σ _ λ x₁ → TR (Q N) (R.φ N b) (out x₁) × T (not (passes q x₁))
      fails = let (x₁ , y , rd) = TakeTab.K.img-out i q R N xb in x₁ , y , TakeTab.K.nk* i q R N rd nk

      on : ∀ {e₀} → TR (P N) k e₀ → K₀.Put′ N k l → ¬ l ⊑ (R.φ N b ⊕ [ l₀ ]) ⊎ l ≡ R.φ N b ⊕ [ l₀ ]
      on xk pu₀ with before-base {N} xk xb (nb xk) lt
      on xk (K₀.stays y _ pl yl _ ok) | kb with RA.put-apart N y pl xb tt (nl-out N xb) kb
      ... | inj₁ na   = off na
      ... | inj₂ refl = let (_ , yb , nk*) = fails in ⊥-elim (T-no nk* (ok (R.func* {N} yl yb)))
      on xk (K₀.outlives y _ (f , a₁ , xf , nkf , fk) pl yl _) | kb = ⊥-elim (nFb (f , a₁ , xf , nkf , ≺-trans {f} {k} {b} fk kb))
      on xk (K₀.moves {y = y₀} y _ pl _ _ _ refl) | kb with RA.put-apart N y pl xb tt (nl-out N xb) kb
      ... | inj₁ na   = off (λ h → na (⊑ˡ-up [ lab i ] h))
      ... | inj₂ refl = off (lt-up (≺-ext y₀ []))

  -- A placement lies past every earlier shown row's image.
  put-past′ : ∀ N ⦃ _ : OkAt Sp N ⦄ → PutPast R′ N
  put-past′ N {k} {e} {k′} {_} {l} x sh nl x′ (pu , _ , _) lt with base N x (shown-un sh) nl
  ... | b , _ , kept xb _ nlb _ _ eq* = subst (_≺ l) (sym eq*) (on (put-dn pu))
    where
      on : Down N k′ l → R.φ N b ≺ l
      on (dn {l₀} ws y pl yl refl) = subst (λ v → R.φ N b ≺ v) refl (≺-≼-≺ {R.φ N b} {l₀} {l₀ ⊕ˡ ws} (RA.put-past N xb sh nlb y (pl , _ , yl) lt) (≼-ˡ l₀ ws))
  ... | b , _ , made {a = a} {l = l₁} xb nk nFb lb refl eq* = subst (_≺ l) (sym eq*) (on pu)
    where
      bk : b ≺ k′
      bk = ≺-trans {b} {b ⊕ [ l₁ ]} {k′} (≺-ext b []) lt

      F : K₀.W.Failed N k′
      F = b , a , xb , nk , bk

      on : K₀.Put′ N k′ l → (R.φ N b ⊕ [ l₁ ]) ≺ l
      on (K₀.stays _ nF _ _ _ _)    = ⊥-elim (nF F)
      on (K₀.moves _ nF _ _ _ _ _)  = ⊥-elim (nF F)
      on (K₀.outlives y _ _ pl yl _) = past-child l₁ bl (flat-ap R (proj₂ (img-row R N xb tt)) yl bl)
        where
          bl : R.φ N b ≺ l
          bl = RA.put-past N xb tt (nl-out N xb) y (pl , _ , yl) bk

  -- A take's live row at a source's row the take holds is the source's.
  own-up : ∀ {N k e} → TR (Tt.P′ N) k e → Own (TR (P N)) (R.Late N) k → Own (TR (Tt.P′ N)) (K₀.Late′ N) k
  own-up {N} {k} x (e₁ , x₁ , un , nl) = _ , x , subst Unpinned (one {N} x₁ (self-row {N} x x₁)) un , K₀.nl-up N nl

  ----------------------------------------------------------------------
  -- Seen from below a row, and from another part

  own-seat′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (Tt.P′ N) y e → Unpinned e → ¬ K₀.Late′ N y → ∀ l ls l* ls* → Seated Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*))
  own-seat′ N x un nl = at N (λ y y* → ∀ l ls l* ls* → Seated Ψ ρ N (y ⊕ˡ (l ∷ ls)) (y* ⊕ˡ (l* ∷ ls*))) x un nl
    λ zs xb un′ nl′ → walk₂ (Seated Ψ ρ N) zs zs refl refl (RA.own-seat N xb un′ nl′)

  -- The source's pairs a subscription sees are the take's, down a walk,
  -- but for the row it lies under.
  parts : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} {K K′ : Pos → Set}
        → (∀ {k b e zs} → Base N k e b zs → K′ k → (∀ us us* → Fair Ψ ρ N w w* asRow (k ⊕ˡ us) (φ′ N k ⊕ˡ us*)) ⊎ K b)
        → (∀ {k e l} → TR (Tt.P′ N) k e → K₀.Put′ N k l → K′ k → K k)
        → Parts Ψ ρ R N w w* K → Parts Ψ ρ R′ N w w* K′
  parts N {w} {w*} {K} {K′} kr kp (f₁ , f₂) = g₁ , g₂
    where
      g₁ : ∀ {k e} us us* → TR (Tt.P′ N) k e → Unpinned e → ¬ K₀.Late′ N k → K′ k → Fair Ψ ρ N w w* asRow (k ⊕ˡ us) (φ′ N k ⊕ˡ us*)
      g₁ {k} us us* x un nl kk with base N x un nl
      ... | b , zs , B with kr B kk
      ...   | inj₁ F  = F us us*
      ...   | inj₂ kb with lv N B
      ...     | live xb un′ nl′ eq eq* = subst₂ (Fair Ψ ρ N w w* asRow) (trans (⊕ˡ-++ b zs us) (cong (_⊕ˡ us) (sym eq))) (trans (⊕ˡ-++ (R.φ N b) zs us*) (cong (_⊕ˡ us*) (sym eq*)))
                                          (f₁ (zs ++ us) (zs ++ us*) xb un′ nl′ kb)

      g₂ : ∀ {k e l} us us* → TR (Tt.P′ N) k e → K₀.Put′ N k l → K′ k → Fair Ψ ρ N w w* asPut (k ⊕ˡ us) (l ⊕ˡ us*)
      g₂ {k} us us* x pu kk with put-dn pu
      ... | dn {l₀} ws y pl _ refl = subst (Fair Ψ ρ N w w* asPut (k ⊕ˡ us)) (⊕ˡ-++ l₀ ws us*) (f₂ us (ws ++ us*) y pl (kp x pu kk))

  fair-below′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (Tt.P′ N) y e → Unpinned e → ¬ K₀.Late′ N y → ∀ l ls l* ls*
              → Parts Ψ ρ R′ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
  fair-below′ N {y} x un nl l ls l* ls* with base N x un nl
  ... | b , _ , kept xb un′ nl′ _ nf eq* = subst (λ v → Parts Ψ ρ R′ N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)) (sym eq*)
      (parts N rows (λ _ _ ne → ne) (RA.fair-below N xb un′ nl′ l ls l* ls*))
    where
      rows : ∀ {k b₁ e₁ zs w w*} → Base N k e₁ b₁ zs → ¬ k ≡ y → (∀ us us* → Fair Ψ ρ N w w* asRow (k ⊕ˡ us) (φ′ N k ⊕ˡ us*)) ⊎ ¬ b₁ ≡ y
      rows (kept _ _ _ _ _ _) ne     = inj₂ ne
      rows (made xo nk _ _ _ _) ne   = inj₂ λ { refl → T-no nk (nf xo) }
  ... | b , _ , made {l = l₁} xb nk _ lb refl eq* = subst (λ v → Parts Ψ ρ R′ N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)) (sym eq*)
      (parts N rows (λ {k} x₁ pu _ → λ { refl → puts x₁ (proj₂ (put-row pu)) }) (RA.fair-below N xb tt (nl-out N xb) l₁ (l ∷ ls) l₁ (l* ∷ ls*)))
    where
      puts : ∀ {e₁ e₂} → TR (Tt.P′ N) b e₁ → TR (P N) b e₂ → ⊥
      puts x₁ y₁ with K₀.O.from N (from {N} x₁)
      ... | K₀.O.self x₀ ok = T-no nk (ok (one {N} x₀ xb))
      ... | K₀.O.new xo _ _ (_ , refl , _) = R.flat {N} xo y₁

      rows : ∀ {k b₁ e₁ zs} → Base N k e₁ b₁ zs → ¬ k ≡ y
           → (∀ us us* → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) ((R.φ N b ⊕ [ l₁ ]) ⊕ˡ (l* ∷ ls*)) asRow (k ⊕ˡ us) (φ′ N k ⊕ˡ us*)) ⊎ ¬ b₁ ≡ b
      rows (kept _ _ _ _ nf _) ne = inj₂ λ { refl → T-no nk (nf xb) }
      rows {k} {b₁} (made {l = l₂} xo _ _ lb₂ refl eq₂) ne with pos≟ b₁ b
      ... | no nb    = inj₂ nb
      ... | yes refl = inj₁ λ us us* → subst (λ v → Fair Ψ ρ N _ _ asRow (k ⊕ˡ us) (v ⊕ˡ us*)) (sym eq₂)
                         (fair-ext {u = b ⊕ [ l₂ ]} {R.φ N b ⊕ [ l₂ ]} us us*
                           (sibling {o = b} {R.φ N b} lb lb₂ (λ e → ne (cong (λ z → b ⊕ [ z ]) (sym e))) (RA.linked N xb tt (nl-out N xb)) (RA.own-seat N xb tt (nl-out N xb)) (l ∷ ls) (l* ∷ ls*)))

  ----------------------------------------------------------------------
  -- The boundaries, and all of it

  bd-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → BdFair Ψ ρ N p p* (TR (P N)) (R.φ N) (R.Late N) z z* → BdFair Ψ ρ N p p* (TR (Tt.P′ N)) (φ′ N) (K₀.Late′ N) z z*
  bd-fair N {z} {z*} bf = bdFair
    (λ (_ , x , un , nl) → at N (λ y y* → ∀ l ls l* ls* → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (y* ⊕ˡ (l* ∷ ls*)) asRoot z z*) x un nl
      λ zs xb un′ nl′ → walk₂ (λ w w* → Fair Ψ ρ N w w* asRoot z z*) zs zs refl refl (BdFair.below bf (_ , xb , un′ , nl′)))
    (BdFair.ords bf) (BdFair.apart bf)

  bcorr-env′ : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (Tt.P′ N)) (K₀.Late′ N)) (φ′ N) (OwnPut (TR (Tt.P′ N)) (K₀.Put′ N)) (TakeTab.TB.Bd′ i q R N) (TakeTab.TB*.Bd′ i q R N)
                                 (λ z z* → EnvCut Ψ ρ N z z* × BdFair Ψ ρ N p p* (TR (Tt.P′ N)) (φ′ N) (K₀.Late′ N) z z*)
  bcorr-env′ N = SubX.restrict (λ { (e , x , un , nl) → e , from {N} x , un , nl }) (λ { ((e , x) , pu) → (e , from {N} x) , pu }) (λ b → b) (λ b → b) (λ b → b) (λ b → b)
    (TakeTab.TP.corrX i q R N (λ _ _ _ _ (ec , bf) → ec , bd-fair N bf) (RA.bcorr-env N))

  rest : Rest Ψ ρ R′
  rest = record
    { linked = λ N {k} x un nl → at₀ N Linked x un nl λ zs xb un′ nl′ → linked-l* (linked-r* (RA.linked N xb un′ nl′) zs) zs
    ; cuts = cuts′
    ; seen = λ N {z} {z*} al ct zp → let S = RA.seen N al ct zp in alike
        (λ x un nl → at₀ N (Lvl z z*) x un nl λ {b} zs xb un′ nl′ →
          down (cut S xb un′ nl′) (≺-≼-≺ {z} {p} {b} zp (R.after {N} xb)) (≺-≼-≺ {z*} {p*} {R.φ N b} (proj₁ ct zp) (R.after-φ xb un′ nl′)) zs zs)
        (λ x (pu , _) → seen-put N ct zp S (put-dn pu))
        (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p} {k = k} {v = v} {ys = ys} zp (Rel.after R′ {N} x) eq))
    ; bcorr-env = bcorr-env′
    ; apart = apart′ ; put-apart = put-apart′ ; put-past = put-past′
    ; twin = λ N {b} {u} {u*} F x un nl → at₀ N (Order b u u*) x un nl λ zs xb un′ nl′ → ord-down {b} {u} {u*} zs zs (RA.twin N F xb un′ nl′)
    ; put-ahead = λ N {u} {u*} F {k} x pu → ahead N F (put-dn pu)
    ; put-twin = put-twin′
    ; put-to = λ N ec F x pu lt → to-dn N ec F (put-dn pu) lt
    ; put-from = λ N wd ec F x pu lt → from-dn N wd ec F (put-dn pu) lt
    ; pin-fair = λ N F {k} {r} {l} x pu y lt → RA.pin-fair N F (proj₁ (self-pin {N} x)) (pin-put pu (self-pin* {N} y)) (self-pin* {N} y) lt
    ; pin-own = pin-own′
    ; fair-below = fair-below′
    ; fair-apart = λ N G → parts N (λ _ _ → inj₂ tt) (λ _ _ _ → tt) (RA.fair-apart N G)
    ; own-seat = own-seat′
    ; put-roots = put-roots′ }
    where
      at₀ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} (F : Pos → Pos → Set) → TR (Tt.P′ N) k e → Unpinned e → ¬ K₀.Late′ N k
          → (∀ {b e₀} zs → TR (P N) b e₀ → Unpinned e₀ → ¬ R.Late N b → F (b ⊕ˡ zs) (R.φ N b ⊕ˡ zs)) → F k (φ′ N k)
      at₀ N F x un nl f with base N x un nl
      ... | b , zs , B with lv N B
      ...   | live y un′ nl′ eq eq* = subst₂ F (sym eq) (sym eq*) (f zs y un′ nl′)

      cuts′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Tt.P′ N) k e → T (shownᵇ e) → AlignedAt Ψ ρ N k (φ′ N k)
      cuts′ N {k} x sh with K₀.O.kind N (from {N} x) (shown-un sh)
      ... | K₀.O.kept xk _ _ = subst (AlignedAt Ψ ρ N k) (sym (old N xk)) (RA.cuts N xk sh)
      ... | K₀.O.made {o} xo nk _ (l , refl , m) = subst (AlignedAt Ψ ρ N k) (sym (new N xo nk (K₀.Tp.made-lab N m)))
                                                    (alignedAt-⊕ {Ψ = Ψ} {ρ} (RA.cuts N xo tt) l l (lab-sub (K₀.Tp.made-lab N m)))

      seen-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z* k l} → Lvl z z* p p* → z ≺ p → _ → Down N k l → Placed z z* k l
      seen-put N {z} {z*} ct zp S (dn {l₀} ws y pl yl refl) = pl-sub* (cut-put S y (pl , _ , yl)) (≺-≼-≺ {z*} {p*} {l₀} (proj₁ ct zp) (R.after* {N} yl)) ws

      ahead : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u* k l} → Fair Ψ ρ N p p* asRow u u* → Down N k l → Aside k l u u*
      ahead N {u} {u*} {k} F (dn {l₀} ws y pl _ refl) = as-ext {k} {l₀} {u} {u*} [] ws [] [] (RA.put-ahead N F y pl)

      put-twin′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (Tt.P′ N) k e → ¬ Own (TR (Tt.P′ N)) (K₀.Late′ N) k → K₀.Put′ N k l → TR (Tt.P′ N) k′ e′ → Unpinned e′ → ¬ K₀.Late′ N k′
                → Aside k l k′ (φ′ N k′)
      put-twin′ N {k} x nw pu x′ un nl with put-dn pu
      ... | dn {l₀} ws y pl _ refl = at₀ N (Aside k (l₀ ⊕ˡ ws)) x′ un nl λ {b} zs xb un′ nl′ →
        as-ext {k} {l₀} {b} {R.φ N b} [] ws zs zs (RA.put-twin N y (λ o → nw (own-up {N} x o)) pl xb un′ nl′)

      to-dn : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z* k l} → EnvTo Ψ ρ N z z* → Fair Ψ ρ N p p* asRoot z z* → Down N k l → k ≺ z → Prior l z*
      to-dn N ec F (dn {l₀} ws y pl _ refl) lt = past-dn {l₀} ws (RA.put-to N ec F y pl lt)

      from-dn : ∀ N ⦃ _ : OkAt Sp N ⦄ {X z z* k l} → (World ρ N p z → X) → EnvFrom X Ψ ρ N z z* → Fair Ψ ρ N p p* asRoot z z* → Down N k l → l ≺ z* → Prior k z ⊎ X
      from-dn N {z* = z*} wd ec F (dn {l₀} ws y pl _ refl) lt = RA.put-from N wd ec F y pl (≼-≺-≺ {l₀} {l₀ ⊕ˡ ws} {z*} (≼-ˡ l₀ ws) lt)

      -- A placement holding a pin is the source's own.
      pin-put : ∀ {N k l r} → K₀.Put′ N k l → TR (Q N) l (pin r) → R.Put N k l
      pin-put (K₀.stays _ _ pl _ _ _)       _ = pl
      pin-put (K₀.outlives _ _ _ pl _ _)    _ = pl
      pin-put {N} (K₀.moves _ _ _ yr _ _ refl) y = ⊥-elim (R.flat* {N} yr y)

      pin-own′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (Tt.P′ N) y e → Unpinned e → ¬ K₀.Late′ N y → ∀ {k r l p′} → TR (Tt.P′ N) k (pin r) → K₀.Put′ N k l → TR (Tt.Q′ N) l (pin p′)
               → φ′ N y ≺ p′ → y ≺ r
      pin-own′ N x un nl {k} {r} {l} {p′} xk pu yl lt with base N x un nl
      ... | b , _ , kept xb un′ nl′ _ _ eq* = RA.pin-own N xb un′ nl′ (proj₁ (self-pin {N} xk)) (pin-put pu (self-pin* {N} yl)) (self-pin* {N} yl) (subst (_≺ p′) eq* lt)
      ... | b , _ , made {l = l₁} xb nk _ _ refl eq* = ⊥-elim (proj₂ (self-pin {N} xk) (b , _ , xb , nk ,
              RA.pin-own N xb tt (nl-out N xb) (proj₁ (self-pin {N} xk)) (pin-put pu (self-pin* {N} yl)) (self-pin* {N} yl)
                (≺-trans {R.φ N b} {R.φ N b ⊕ [ l₁ ]} {p′} (≺-ext (R.φ N b) []) (subst (_≺ p′) eq* lt))))

      put-roots′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e e′ m} → TR (Tt.P′ N) y e → Unpinned e → ¬ K₀.Late′ N y → TR (Tt.P′ N) y e′ → K₀.Put′ N y m → ∀ l ls l* ls*
                 → ∀ {t c r r*} → instantOf y ≡ cascade t r c → instantOf m ≡ cascade t r* c → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) asRoot r r*
      put-roots′ N x un nl x′ pu l ls l* ls* iy im with base N x un nl | put-dn pu
      ... | b , _ , made xb _ _ _ refl _ | dn _ y _ _ _ = ⊥-elim (R.flat {N} xb y)
      ... | b , _ , kept xb un′ nl′ _ _ eq* | dn {l₀} ws y pl _ refl =
        subst (λ v → Fair Ψ ρ N (b ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) asRoot _ _) (sym eq*) (RA.put-roots N xb un′ nl′ y pl l ls l* ls* iy (trans (sym (inst-ˡ l₀ ws)) im))

-- THE TAKE KEEPS ITS SOURCE'S ORDER FACTS.
opaque
  unfolding take-tab
  take-order : ∀ {Γ A} i (q : A → Bool) {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {P Q H H* s s* Sp} (R : Rel Sp P Q H H* s s*) S S*
             → Rest Ψ ρ R → Rest Ψ ρ (take-tab i q R S S*)
  take-order i q R S S* Rs = TakeRests.rest i q R S S* Rs
