{-# OPTIONS --guardedness #-}

module simultaneous.MergeOrd where

open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe; nothing; just)
open import Data.Nat using (ℕ)
open import Data.Bool using (T)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥-elim)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_; _≟ⁱ_; ix; sub; _⊕_; inside)
open import denotation.Laws.Worlds using (InvAt; inside-⊑)
open import Relation.Nullary using (yes; no; Dec)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; Work; pin; _≼_; _≺_; Ev; out; skip; end; module Joining)
open import simultaneous.Readings using (instantOf)
open import denotation.Laws.Modulus using (≺-trans; ≼-refl; ≼-trans; ticks; ≺→≼; ≼-or-≻)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (Corr; nl-ev)
open import simultaneous.TableKit using (TR; m-ss; m-ee; ends) renaming (M to Matches)
open import simultaneous.Attribution using (One; Shown; Live)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TableEnv using (Ren; Tab; tab-at; Admits; EnvR; lw; lw*; Linked; Aligned; maps; inst-ˡ)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)
open import denotation.Up using (up)
open import Data.List.Membership.Propositional using (_∈_)
open import simultaneous.MergeCorr using (dec; pin-skip; work←; ⇔-subst)
open import simultaneous.MergeParts using (module MergeParts)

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
-- One part's rows carry their part's correspondence over field by field,
-- across parts as `MergeParts` orders them.  A lane row placed by its lane leading its instant
-- is placed in the merge's by the least merge row of that instant
-- (`place-lead`, over `least-tr`).
--
-- A lane's row past the lane's end is placed by the lane's own
-- correspondence, whose pins hold past its end; an elaborated lane row
-- past the lane's end shares its instant with that end (`place-past-end`).
module MergeOrd {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeParts n f s ρ uρ ρι ρ* uρ* env p p* ad ad* public

  module OverOrd (Os : Src) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ p p*) (lk : Linked p p*) where
    open Over Os Ls Lc al lk
    open LC.Over Os Ls Lc using (lane-corr)
    open PartsOrd Os Ls Lc al lk public
    open Imaged done-src done-lane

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

    pin-j : ∀ N {k r} → TR (Pd (mergeᶠ nothing) N) k (pin r) → MJ.Jc N k (pin r) → MPinAt N k r
    pin-j N x (Joining.opin x₀)                = ⊥-elim (no-opin x x₀)
    pin-j N x (Joining.lane xo _ (y , ly) _ _) = pin-at N xo y ly (Corr.pin→ (lane-corr (RC N xo)) y)
    pin-j N x (Joining.left xo _ (y , ly) _ _) = pin-at N xo y ly (Corr.pin→ (lane-corr (RC N xo)) y)
    pin-j N x (Joining.run () _)

    pin→′ : ∀ N {k r} → TR (Pd (mergeᶠ nothing) N) k (pin r) → MPinAt N k r
    pin→′ N x = pin-j N x (j→ x)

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

    -- A MERGE ROW OF AN INSTANT PLACES EVERY ROW OF ITS IMAGE'S: the
    -- least unpinned merge row of the instant leads the merge's, imaged
    -- with the instant's image; or it is put, homed only in the
    -- subscription's instant, which the row's image then shares.
    place-by : ∀ N {k m} → MRow N k → instantOf (φ′ N k) ≡ instantOf m → MPlace N m
    place-by N {k} {m} (_ , x₁ , un₁ , nl₁ , _) ik = from-low (least-tr (Pd (mergeᶠ nothing) N) (InInst k) (in-inst? k) x₁ (un₁ , refl))
      where
        Low : Set
        Low = Σ Pos λ m₀ → Σ (Ev B) λ e₀ → TR (Pd (mergeᶠ nothing) N) m₀ e₀ × InInst k m₀ e₀
              × (∀ {k′ e′} → TR (Pd (mergeᶠ nothing) N) k′ e′ → InInst k k′ e′ → m₀ ≼ k′)

        at : ∀ {m₀ e₀} → TR (Pd (mergeᶠ nothing) N) m₀ e₀
           → Unpinned e₀ → instantOf m₀ ≡ instantOf k → (∀ {k′ e′} → TR (Pd (mergeᶠ nothing) N) k′ e′ → InInst k k′ e′ → m₀ ≼ k′)
           → (MImaged N m₀ e₀ × ¬ Late′ N m₀) ⊎ (e₀ ≡ skip × MPutAt N m₀) → MPlace N m
        at {m₀} {e₀} x₀ un₀ i₀ lo (inj₁ (im₀ , nl₀)) =
          inj₂ (m₀ , e₀ , x₀ , un₀ , nl₀ , im₀ , inj₂ (λ x′ un′ i′ → lo x′ (un′ , trans i′ i₀))
               , trans (Equivalence.from (inst′ N x₀ x₁ un₀ un₁ nl₀ nl₁) i₀) ik)
        at x₀ un₀ i₀ lo (inj₂ (_ , _ , inj₁ ip)) =
          inj₁ (trans (sym ik) (Equivalence.from (home′ N x₁ un₁ nl₁) (trans (sym i₀) ip)))
        at x₀ un₀ i₀ lo (inj₂ (_ , _ , inj₂ (_ , _ , x′ , un′ , _ , _ , lt , i′))) = ⊥-elim (lo x′ (un′ , trans i′ i₀) lt)

        from-low : Low → MPlace N m
        from-low (_ , _ , x₀ , (un₀ , i₀) , lo) = at x₀ un₀ i₀ lo (row→′ N x₀ un₀)

    -- A lane row leading its lane's instant, placed in the merge's.
    place-lead : ∀ N {q a k e m} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e
               → ¬ RL (RC N xo) k → Corr.Imaged (lane-corr (RC N xo)) k e → instantOf (lφ (RC N xo) k) ≡ instantOf m → MPlace N m
    place-lead N {m = m} xo y ly un nl im ie = place-by N {m = m} (lane-merge N xo y un nl im) (trans (cong instantOf (lane-φ xo y ly)) ie)

    -- A source row, imaged in `m`'s instant, places `m`.
    place-src : ∀ N {k e m} → oM N k e → Unpinned e → ¬ RO.Late N k → CO.Imaged N k e → instantOf (RO.φ N k) ≡ instantOf m → MPlace N m
    place-src N {k} {out a} {m} x _ _ _ ie =
      place-by N {m = m} (mark-row N x)
        (trans (cong instantOf (mg-φ-mark N x)) (trans (inst-⊕ (val* N k) [ ix 0 ]) (trans (inst-ˡ (RO.φ N k) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) ie)))
    place-src N {k} {skip} {m} x un nl im ie =
      place-by N {m = m} (src-merge N x (λ ()) un nl im) (trans (cong instantOf (mg-φ-src N x (λ ()) un)) (trans (src-inst N (RO.φ N k)) ie))
    place-src N {k} {end} {m} x un nl im ie =
      place-by N {m = m} (src-merge N x (λ ()) un nl im) (trans (cong instantOf (mg-φ-src N x (λ ()) un)) (trans (src-inst N (RO.φ N k)) ie))
    place-src N {e = pin _} x () _ _ _

    -- A live row of the source's image places `m` of its instant.
    place-img : ∀ N {l e′ m} → S* N l e′ → Live (S* N) l → instantOf l ≡ instantOf m → MPlace N m
    place-img N {m = m} y lv il =
      [ (λ isp → inj₁ (trans (sym il) (trans isp (sym ic₁))))
      , (λ { (_ , _ , x , un , nl , im , _ , ik) → place-src N {m = m} x un nl im (trans ik il) }) ]′ (CO.place N y lv)

    -- The source's place, read through `each`.
    place-each : ∀ N {m e*} → oM* N m e* → MPlace N m
    place-each N {m} x* = [ inj₁ , (λ { (_ , _ , y , lv , il) → place-img N {m = m} y lv il }) ]′ (img-each-at N x*)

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

    -- An elaborated lane row past the elaborated lane's end lies in the
    -- end's burst (`InvAt.burst`), so in its instant: placed by the plain
    -- end whose image the end is.
    place-past-end : ∀ N {q a m e* c} (xo : oM N q (out a)) → LM* a (st* N q) N m e* → LM* a (st* N q) N c end → c ≺ m → MPlace N m
    place-past-end N {q} {a} {m} {c = c} xo y*′ yc cm =
      place-in N {m = m} xo y*′ (inj₂ (k , e , x , un , nl , (end , subst (λ z → LM* a (st* N q) N z end) eq yc , mt)
                                     , inj₁ (subst (_≼ m) eq (≺→≼ {c} {m} cm)) , subst (λ z → instantOf z ≡ instantOf m) eq ie))
      where
        sh = Corr.shown← (lane-corr (RC N xo)) yc tt
        k : Pos
        k = proj₁ sh
        e : Ev B
        e = proj₁ (proj₂ sh)
        eq : c ≡ lφ (RC N xo) k
        eq = proj₁ (proj₂ (proj₂ sh))
        x = proj₁ (proj₂ (proj₂ (proj₂ sh)))
        un = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ sh))))
        nl = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ sh)))))
        mt = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ sh)))))
        bu = InvAt.burst (tab-at n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) uρ*c Dc (LaneRec.adm* (RC N xo)) N) yc y*′ cm
        w : Pos
        w = proj₁ bu
        under : ∀ {z} → T (inside w z) → instantOf z ≡ instantOf w
        under {z} h = trans (cong instantOf (proj₂ (inside-⊑ w z h))) (inst-⊕ w (proj₁ (inside-⊑ w z h)))
        ie : instantOf c ≡ instantOf m
        ie = trans (under (proj₁ (proj₂ (proj₂ bu)))) (sym (under (proj₂ (proj₂ (proj₂ bu)))))

    place-live : ∀ N {q a m e*} (xo : oM N q (out a)) → LM* a (st* N q) N m e* → Live (TR (Q′ N)) m
               → Live (LM* a (st* N q) N) m ⊎ (Σ Pos λ c → LM* a (st* N q) N c end × c ≺ m) → MPlace N m
    place-live N xo y*′ lv (inj₁ lv′)           = place-in N xo y*′ (Corr.place (lane-corr (RC N xo)) y*′ lv′)
    place-live N xo y*′ lv (inj₂ (c , yc , cm)) = place-past-end N xo y*′ yc cm

    place-of : ∀ N {m e*} → Live (TR (Q′ N)) m → LaneOf N m e* → MPlace N m
    place-of N {m} lv (q , a , xo , y*′) = place-live N xo y*′ lv (live? (Tab n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c (st* N q) N) m)

    place-lane : ∀ N {q* a* m e*} → oM* N q* (out a*) → LM* a* (q* ⊕ [ ix 1 ]) N m e* → Live (TR (Q′ N)) m → MPlace N m
    place-lane N xo* y* lv = place-of N lv (lane-of* N xo* y*)

    place-j : ∀ N {m e′} → Live (TR (Q′ N)) m → MJ*.Jc N m e′ → MPlace N m
    place-j N lv (Joining.val xo*)                    = place-val N xo*
    place-j N _  (Joining.step x*)                    = place-each N x*
    place-j N _  (Joining.opin x*)                    = place-each N x*
    place-j N _  (Joining.oend x* _)                  = place-each N x*
    place-j N _  (Joining.opass x* _)                 = place-each N x*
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
