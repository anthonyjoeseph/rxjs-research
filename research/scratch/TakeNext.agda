{-# OPTIONS --safe --guardedness #-}

-- A TAKE'S ROWS SETTLE ACROSS CUTS, WITH NO HANG MATCHED TO ANOTHER:
-- `simultaneous.TableTake`'s `take-stable`, proven again from its child's
-- rows, never reading a plain hang off an elaborated one.
--
-- The old proof made two plain cuts agree up to a row to carry a failure
-- from one to the other.  Here a failure is carried by its value: pulled
-- down where its image is before the elaborated hangs (`fl-img↓`,
-- `fl-put↓`), and ruled out at one cut where the image or the placement no
-- elaborated failure precedes (`nf-img`, `nf-put`).  The take's own row is
-- then built again at the shallower cut (`tt-down`), not carried.
--
-- A pin that outlives the failure needs its connect before the child's
-- plain hangs: a hang there would be a row a deeper cut adds before the
-- failing value (`scratch.NextRow.None`).
--
-- Asked of the child: that a pulled placement keeps its event (`same`);
-- that a deeper cut adds a row at each plain hang (`next`), none over a
-- pin's connect (`off-pin`); and that a value before a placed row is imaged
-- before its placement (`put-after`).  The take then keeps its placements'
-- events too (`put-same`).
module scratch.TakeNext where

open import Data.Bool using (Bool; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _≤_; _<_)
open import Data.Nat.Properties using (m≤n⇒m<n∨m≡n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; _≺_; _≼_; module TakeWhile)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≼-≺-≺; ≺-≼-≺; ≼-or-≻; upto; ≺-trans; ≺-ext; ≺-irrefl)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼; inside-⊑; ⊕-injˡ; ⊕-identityʳ; ⊑-trans; ⊑-snoc⁺; ⊕-assoc)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Corr; Rel; module Rel; Stable; OkAt)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableTake using (failed?; module TakeRows; module TakeTab)
open import simultaneous.Horizon using (Tag; free; held; past-child; under-child; sub-between; not-T; module Cuts)
open import scratch.NextRow using (New; At; Before; AnyAt; HeldAt; Next; PutSame; module None)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; passes)

module TakeNext {A : Set} (i : Bool) (q : A → Bool) {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {s s* : Pos} {Sp}
  (R : Rel Sp P Q H H* s s*)
  (same : PutSame R)
  (next : Next (λ M → TR (P M)) H)
  (off-pin : ∀ {N N′ b g y r} → H N b g → TR (P N′) y (pin r) → ¬ b ⊑ r)
  (put-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l g a} → TR (P N) k e → Rel.Put R N k l → TR (P N) g (out a) → g ≺ k → Rel.φ R N g ≺ l)
  where

  open TakeRows i q R
  open TakeTab i q R using (module K; module TB; module TB*; module Fe; module CP; module CQ; up; row*; pin-pull′)

  down : ∀ {N y z} → y ≼ z → CQ.Clear N z → CQ.Clear N y
  down {y = y} {z} yz cl {b} bd = ≼-≺-≺ {y} {z} {b} yz (cl bd)

  ----------------------------------------------------------------------
  -- Failures, carried by their values.

  -- A deeper cut's value, imaged before the elaborated hangs.
  val-down : ∀ {N N′ g a} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P N′) g (out a) → CQ.Clear N (R.φ N′ g)
           → TR (P N) g (out a) × ¬ R.Late N g × R.φ N g ≡ R.φ N′ g
  val-down {N′ = N′} le x cl = Stable.pull R.stable le x tt (K.nl-out N′ x) cl

  -- A deeper cut's failure before a row is the shallower's, where the
  -- row's image or placement is before the elaborated hangs.
  fl-img↓ : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P N′) k e → Unpinned e → ¬ R.Late N′ k → CQ.Clear N (R.φ N′ k)
          → TB.Fl N′ k → TB.Fl N k
  fl-img↓ {N} {N′} {k} le x un nl cl (g , a , xg , nk , gk) =
    g , a , proj₁ (val-down le xg (down {N} {R.φ N′ g} {R.φ N′ k} (≺→≼ {R.φ N′ g} {R.φ N′ k} (Corr.mono (R.corr N′) xg x tt un (K.nl-out N′ xg) nl gk)) cl)) , nk , gk

  fl-put↓ : ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P N′) k e → R.Put N′ k l → CQ.Clear N l → TB.Fl N′ k → TB.Fl N k
  fl-put↓ {N} {N′} {k} {l = l} le x pl cl (g , a , xg , nk , gk) =
    g , a , proj₁ (val-down le xg (down {N} {R.φ N′ g} {l} (≺→≼ {R.φ N′ g} {l} (put-after N′ x pl xg gk)) cl)) , nk , gk

  -- No failure precedes a row whose image, or placement, none precedes.
  nf-img : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → Unpinned e → ¬ R.Late N k → ¬ TB*.Fl N (R.φ N k) → ¬ TB.Fl N k
  nf-img {N} x un nl nF* F = nF* (K.fail→ N x un nl F)

  nf-put : ∀ {N k e l} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → R.Put N k l → ¬ TB*.Fl N l → ¬ TB.Fl N k
  nf-put {N} x pl nF* (g , a , xg , nk , gk) =
    let (v , y , rd) = K.img-out N xg in nF* (R.φ N g , v , y , K.nk* N rd nk , put-after N x pl xg gk)

  fl-≼ : ∀ {N y z} → y ≼ z → TB.Fl N y → TB.Fl N z
  fl-≼ {y = y} {z} yz (g , a , x , nk , gy) = g , a , x , nk , ≺-≼-≺ {g} {y} {z} gy yz

  ----------------------------------------------------------------------
  -- The take's row, built again at the shallower cut from its child's.

  Under : Pos → Pos → Set
  Under y k = y ≡ k ⊎ Σ Label λ l → k ≡ y ⊕ [ l ]

  tt-down : ∀ {N N′ k e} → K₀.TT N′ k e → (∀ {y e₀} → TR (P N′) y e₀ → Under y k → TR (P N) y e₀ × ¬ TB.Fl N y) → K₀.TT N k e
  tt-down (TakeWhile.pass x kp _) b = TakeWhile.pass (proj₁ (b x (inj₁ refl))) kp (proj₂ (b x (inj₁ refl)))
  tt-down (TakeWhile.fail x nk _ inc) b = TakeWhile.fail (proj₁ (b x (inj₂ (_ , refl)))) nk (proj₂ (b x (inj₂ (_ , refl)))) inc
  tt-down (TakeWhile.stop x nk _) b = TakeWhile.stop (proj₁ (b x (inj₂ (_ , refl)))) nk (proj₂ (b x (inj₂ (_ , refl))))
  tt-down (TakeWhile.step x _) b = TakeWhile.step (proj₁ (b x (inj₁ refl))) (proj₂ (b x (inj₁ refl)))
  tt-down (TakeWhile.tend x _) b = TakeWhile.tend (proj₁ (b x (inj₁ refl))) (proj₂ (b x (inj₁ refl)))
  tt-down {N} {k = k} (TakeWhile.left {r = r} x _ ins) b =
    TakeWhile.left (proj₁ (b x (inj₁ refl))) (λ F → proj₂ (b x (inj₁ refl)) (fl-≼ {N} {r} {k} (⊑-≼ (inside-⊑ r k ins)) F)) ins

  -- A take's row at a child's row is that row.
  tt-ev : ∀ {N k e e₁} → K₀.TT N k e → TR (P N) k e₁ → e ≡ e₁
  tt-ev (TakeWhile.pass x _ _) x₁ = R.func x x₁
  tt-ev (TakeWhile.fail x _ _ _) x₁ = ⊥-elim (R.flat x x₁)
  tt-ev (TakeWhile.stop x _ _) x₁ = ⊥-elim (R.flat x x₁)
  tt-ev (TakeWhile.step x _) x₁ = R.func x x₁
  tt-ev (TakeWhile.tend x _) x₁ = R.func x x₁
  tt-ev (TakeWhile.left x _ _) x₁ = R.func x x₁

  -- The child's row under a take's row at the child's own row; under one
  -- made at a failing value.
  base-self : ∀ {N N′ k e₁} → TR (P N′) k e₁ → TR (P N) k e₁ → ¬ TB.Fl N k → ∀ {y e₀} → TR (P N′) y e₀ → Under y k → TR (P N) y e₀ × ¬ TB.Fl N y
  base-self {N} {k = k} xk x₀ nF xy (inj₁ refl) = subst (TR (P N) k) (R.func xk xy) x₀ , nF
  base-self xk x₀ nF xy (inj₂ (l , refl)) = ⊥-elim (R.flat xy xk)

  base-new : ∀ {N N′ o a l₀} → TR (P N′) o (out a) → TR (P N) o (out a) → ¬ TB.Fl N o → ∀ {y e₀} → TR (P N′) y e₀ → Under y (o ⊕ [ l₀ ]) → TR (P N) y e₀ × ¬ TB.Fl N y
  base-new xo x₀ nF xy (inj₁ refl) = ⊥-elim (R.flat xo xy)
  base-new {N} {o = o} xo x₀ nF {y} xy (inj₂ (l , eq)) with ⊕-injˡ o y eq
  ... | refl = subst (TR (P N) o) (R.func xo xy) x₀ , nF

  ----------------------------------------------------------------------
  -- A PIN THAT OUTLIVES THE TAKE'S FAILURE, its placement before the
  -- shallower cut's kept elaborated hangs.
  module Outlived {N N′ k l r r*} ⦃ o₀ : OkAt Sp N ⦄ ⦃ o₁ : OkAt Sp N′ ⦄ (le : N ≤ N′) (x : TR (P N′) k (pin r)) (nFr : ¬ TB.Fl N′ r) (F : TB.Fl N′ k)
                  (pl : R.Put N′ k l) (y : TR (Q N′) l (pin r*)) (nFr* : ¬ TB*.Fl N′ r*) (cl* : TB*.Clear′ N l) where

    Res : Set
    Res = TR (P′ N) k (pin r) × K₀.Put′ N k l

    r*l : r* ≼ l
    r*l = ⊑-≼ (inside-⊑ r* l (R.pin-in* y))

    rk : r ≼ k
    rk = ⊑-≼ (inside-⊑ r k (R.pin-in x))

    u* : ¬ TB*.Fl N r* × CQ.Clear N r*
    u* = Fe.unfailed {N} {N′} {r*} le (λ {b} bd → ≼-≺-≺ {r*} {l} {b} r*l (cl* bd)) nFr*

    hcl : CQ.HeldClear N r* l
    hcl bd = cl* (bd , proj₁ u*)

    yN : TR (Q N) l (pin r*)
    yN = proj₂ (Cuts.Bounded.fwd-pin R.bounded* {N} {r*} {l} (proj₂ u*) hcl le (≼-refl {l})) y

    -- No elaborated failure before the placement: the pin is pulled as
    -- placed, its failure with it.
    kept : ¬ TB*.Fl N l → Res
    kept nF* = to {N} (TakeWhile.left x₀ nFr₀ (R.pin-in x₀)) , K₀.outlives x₀ nFr₀ (fl-put↓ le x pl c F) pl₀ yN (proj₁ u*)
      where
        c : CQ.Clear N l
        c = TB*.clear-kept {N} {l} nF* cl*
        x₀ : TR (P N) k (pin r)
        x₀ = same le x pl c
        pl₀ : R.Put N k l
        pl₀ = proj₁ (proj₂ (Stable.put-pull R.stable le x pl c))
        nFr₀ : ¬ TB.Fl N r
        nFr₀ Fr = nf-put x₀ pl₀ nF* (fl-≼ {N} {r} {k} rk Fr)

    -- An elaborated failure before it: its first failing value is a
    -- plain value's image, before the hangs; the pin's connect is at or
    -- before that value.
    module Past (lt : N < N′) {o a} (xo : TR (P N′) o (out a)) (nko : T (not (q a))) (cf : CQ.Clear N (R.φ N′ o)) (nFf : ¬ TB*.Fl N (R.φ N′ o)) where
      module C₁ = Corr (R.corr N′)
      nlo = K.nl-out N′ xo
      here = val-down le xo cf
      xoN : TR (P N) o (out a)
      xoN = proj₁ here

      nFo₀ : ¬ TB.Fl N o
      nFo₀ Fo = nFf (subst (TB*.Fl N) (proj₂ (proj₂ here)) (K.fail→ N xoN tt (K.nl-out N xoN) Fo))

      nFo : ¬ TB.Fl N′ o
      nFo Fo = nFo₀ (fl-img↓ le xo tt nlo cf Fo)

      ok : o ≺ k
      ok = let (g , a₁ , xg , nkg , gk) = F in [ (λ og → ≼-≺-≺ {o} {g} {k} og gk) , (λ go → ⊥-elim (nFo (g , a₁ , xg , nkg , go))) ]′ (≼-or-≻ o g)

      ro : r ≼ o
      ro = [ (λ le₀ → le₀) , (λ lt₀ → ⊥-elim (nFr (o , a , xo , nko , lt₀))) ]′ (≼-or-≻ r o)

      clr : CP.Clear N r
      clr = None.clear R lt next off-pin o (R.φ N′ o) cf
              (λ {y₁} x′ u′ nl′ yk → ≺→≼ {R.φ N′ y₁} {R.φ N′ o} (C₁.mono x′ xo u′ tt nl′ nlo yk))
              (λ x′ _ pl′ _ yk → C₁.put-before x′ pl′ xo tt nlo yk)
              (λ x′ pl′ _ yk → C₁.pin-before x′ pl′ xo tt nlo yk)
              {r} ro (λ bd → off-pin bd x)

      nFr₀ : ¬ TB.Fl N r
      nFr₀ Fr = nFo₀ (fl-≼ {N} {r} {o} ro Fr)

      pp = Stable.pin-pull R.stable {N} {N′} {k} {r} {l} {r*} le x pl y clr (proj₂ u*) hcl

      res : Res
      res = to {N} (TakeWhile.left (proj₁ pp) nFr₀ (R.pin-in (proj₁ pp))) , K₀.outlives (proj₁ pp) nFr₀ (o , a , xoN , nko , ok) (proj₂ pp) yN (proj₁ u*)

    past : N < N′ → TB*.Fl N l → Res
    past lt (g* , a* , yg* , nkg* , gl) with K₀.fst* N yg* nkg*
    ... | f* , b* , yf , nkf , nFf , fg = at (K.shown-fail N′ (proj₁ (upto settled (≼-refl {f*})) yf) nkf)
      where
        cf : CQ.Clear N f*
        cf = TB*.clear-first {N} {l} {f*} cl* nFf (≼-≺-≺ {f*} {g*} {l} fg gl)

        settled = Cuts.Bounded.fwd R.bounded* {N} {f*} cf le

        at : (Σ Pos λ o → Σ A λ a → f* ≡ R.φ N′ o × TR (P N′) o (out a) × T (not (q a)) × _) → Res
        at (o , a , refl , xo , nko , _) = Past.res lt xo nko cf nFf

  outlived : ∀ {N N′ k l r r*} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P N′) k (pin r) → ¬ TB.Fl N′ r → TB.Fl N′ k → R.Put N′ k l
           → TR (Q N′) l (pin r*) → ¬ TB*.Fl N′ r* → TB*.Clear′ N l → TR (P′ N) k (pin r) × K₀.Put′ N k l
  outlived {N} {N′} {k} {l} {r} {r*} le x nFr F pl y nFr* cl* = go (m≤n⇒m<n∨m≡n le)
    where
      module O = Outlived {N} {N′} {k} {l} {r} {r*} le x nFr F pl y nFr* cl*
      by : N < N′ → Dec (TB*.Fl N l) → O.Res
      by lt (no nF*) = O.kept nF*
      by lt (yes F*) = O.past lt F*

      go : N < N′ ⊎ N ≡ N′ → O.Res
      go (inj₁ lt) = by lt (failed? i (passes q) (Q N) l)
      go (inj₂ refl) = to {N} (TakeWhile.left x nFr (R.pin-in x)) , K₀.outlives x nFr F pl y nFr*

  ----------------------------------------------------------------------
  -- THE ROWS.

  -- A deeper cut's row no failure precedes, its image before the kept
  -- elaborated hangs: no elaborated failure precedes the image at the
  -- shallower cut, which is before its child's hangs.
  img-un : ∀ {N N′ k e} ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P N′) k e → Unpinned e → ¬ R.Late N′ k → ¬ TB.Fl N′ k → TB*.Clear′ N (R.φ N′ k)
         → ¬ TB*.Fl N (R.φ N′ k) × CQ.Clear N (R.φ N′ k)
  img-un {N} {N′} {k} le x un nl nF cl* = Fe.unfailed {N} {N′} {R.φ N′ k} le cl* (λ F → nF (K.fail← N′ x un nl F))

  pull : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P′ N′) k e → Unpinned e → ¬ K₀.Late′ N′ k
       → TB*.Clear′ N (φ′ N′ k) → TR (P′ N) k e × ¬ K₀.Late′ N k × φ′ N k ≡ φ′ N′ k
  pull {N} {N′} {k} le x un nl cl* with K₀.O.kind N′ (from x) un
  ... | K₀.O.kept xk nFk _ = to {N} (tt-down (from x) (base-self xk x₀ nF₀)) , K₀.nl-up N nl₀ , trans (old N x₀) (trans eq (sym (old N′ xk)))
    where
      nlk = K₀.nl-kept N′ xk nl
      iu = img-un {N} {N′} {k} le xk un nlk nFk (λ {b} bd → subst (_≺ b) (old N′ xk) (cl* bd))
      pr = Stable.pull R.stable le xk un nlk (proj₂ iu)
      x₀ = proj₁ pr
      nl₀ = proj₁ (proj₂ pr)
      eq = proj₂ (proj₂ pr)
      nF₀ : ¬ TB.Fl N k
      nF₀ = nf-img x₀ un nl₀ (subst (λ z → ¬ TB*.Fl N z) (sym eq) (proj₁ iu))
  pull {N} {N′} le x un nl cl* | K₀.O.made {o} xo nk nFo (l , refl , m) =
    to {N} (tt-down (from x) (base-new xo x₀ nF₀)) , K₀.nl-new N x₀ , trans (new N x₀ nk (Tp.made-lab m)) (trans (cong (_⊕ [ l ]) eq) (sym (new N′ xo nk (Tp.made-lab m))))
    where
      iu = img-un {N} {N′} {o} le xo tt (K.nl-out N′ xo) nFo (up {N} {R.φ N′ o} {l} (λ {b} bd → subst (_≺ b) (new N′ xo nk (Tp.made-lab m)) (cl* bd)))
      pr = val-down le xo (proj₂ iu)
      x₀ = proj₁ pr
      eq = proj₂ (proj₂ pr)
      nF₀ : ¬ TB.Fl N o
      nF₀ = nf-img x₀ tt (proj₁ (proj₂ pr)) (subst (λ z → ¬ TB*.Fl N z) (sym eq) (proj₁ iu))

  -- A placed row, its event kept.
  put-pull : ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P′ N′) k e → K₀.Put′ N′ k l → TB*.Clear′ N l
           → TR (P′ N) k e × K₀.Put′ N k l × (K₀.Late′ N′ k → K₀.Late′ N k)
  put-pull {N} {N′} {k} {l = l} le x′ (K₀.stays x nF pl y nFl ok) cl* =
    to {N} (tt-down (from x′) (base-self x x₀ nF₀)) , K₀.stays x₀ nF₀ pl₀ (row* {N} {N′} {l} le c y) (proj₁ u) ok , λ { (_ , late) → (_ , x₀) , proj₂ (proj₂ st) late }
    where
      u = Fe.unfailed {N} {N′} {l} le cl* nFl
      c = proj₂ u
      x₀ = same le x pl c
      st = Stable.put-pull R.stable le x pl c
      pl₀ = proj₁ (proj₂ st)
      nF₀ : ¬ TB.Fl N k
      nF₀ = nf-put x₀ pl₀ (proj₁ u)
  put-pull {N} {N′} {k} le x′ (K₀.moves {y = y} x nF pl yr nk nFy refl) cl* =
    to {N} (tt-down (from x′) (base-self x x₀ nF₀)) , K₀.moves x₀ nF₀ pl₀ (row* {N} {N′} {y} le c yr) nk (proj₁ u) refl , λ { (_ , late) → (_ , x₀) , proj₂ (proj₂ st) late }
    where
      u = Fe.unfailed {N} {N′} {y} le (up {N} {y} cl*) nFy
      c = proj₂ u
      x₀ = same le x pl c
      st = Stable.put-pull R.stable le x pl c
      pl₀ = proj₁ (proj₂ st)
      nF₀ : ¬ TB.Fl N k
      nF₀ = nf-put x₀ pl₀ (proj₁ u)
  put-pull {N} {N′} {k} {e} {l} le x′ (K₀.outlives {r = r} x nFr F pl y nFr*) cl* =
    let (x₀ , pu) = outlived {N} {N′} {k} {l} le x nFr F pl y nFr* cl*
    in subst (TR (P′ N) k) (sym (tt-ev (from x′) x)) x₀ , pu , λ { (_ , late) → ⊥-elim (pin≢ (proj₁ (Corr.late-put (R.corr N′) late x))) }
    where
      pin≢ : ∀ {r₁} → pin r₁ ≡ skip → ⊥
      pin≢ ()

  stable : Stable Sp (λ N → TR (P′ N)) (λ N → TR (Q′ N)) φ′ K₀.Put′ K₀.Late′ TB.Bd′ TB*.Bd′
  stable = record
    { pull = λ {N} {N′} {k} {e} → pull {N} {N′} {k} {e}
    ; put-pull = λ {N} {N′} {k} {e} {l} le x pl cl → let (x₀ , r₀) = put-pull {N} {N′} {k} {e} {l} le x pl cl in (_ , x₀) , r₀
    ; pin-pull = λ {N} {N′} {k} {r} {l} {r*} → pin-pull′ {N} {N′} {k} {r} {l} {r*} }

  -- THE TAKE'S PULLED PLACEMENT KEEPS ITS EVENT.
  put-same : ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P′ N′) k e → K₀.Put′ N′ k l → TB*.Clear′ N l → TR (P′ N) k e
  put-same le x pl cl = proj₁ (put-pull le x pl cl)

  ----------------------------------------------------------------------
  -- WHAT THE TAKE HANDS ON of what it asked: no kept hang over a pin's
  -- connect, and a value before a placed row imaged before its placement.

  off-pin′ : ∀ {N N′ b g y r} → TB.Bd′ N b g → TR (P′ N′) y (pin r) → ¬ b ⊑ r
  off-pin′ {N′ = N′} (bd , _) x = at (from {N′} x)
    where
      at : ∀ {y r} → K₀.TT N′ y (pin r) → ¬ _ ⊑ r
      at (TakeWhile.left x₁ _ _) = off-pin bd x₁

  put-after′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l v a} → TR (P′ N) k e → K₀.Put′ N k l → TR (P′ N) v (out a) → v ≺ k → φ′ N v ≺ l
  put-after′ N {k} {l = l} {v} xk pu xv vk with K₀.O.kind N (from xv) tt
  ... | K₀.O.kept x₁ _ _ = subst (_≺ l) (sym (old N x₁)) (on pu)
    where
      on : K₀.Put′ N k l → R.φ N v ≺ l
      on (K₀.stays x _ pl _ _ _) = put-after N x pl x₁ vk
      on (K₀.moves {y = y} x _ pl _ _ _ refl) = ≺-trans {R.φ N v} {y} {l} (put-after N x pl x₁ vk) (≺-ext y [])
      on (K₀.outlives x _ _ pl _ _) = put-after N x pl x₁ vk
  ... | K₀.O.made {o} xo nk nFo (l₀ , refl , m) = subst (_≺ l) (sym (new N xo nk (Tp.made-lab m))) (on pu)
    where
      ok : o ≺ k
      ok = ≺-trans {o} {o ⊕ [ l₀ ]} {k} (≺-ext o []) vk

      on : K₀.Put′ N k l → (R.φ N o ⊕ [ l₀ ]) ≺ l
      on (K₀.stays x nF _ _ _ _) = ⊥-elim (nF (o , _ , xo , nk , ok))
      on (K₀.moves x nF _ _ _ _ _) = ⊥-elim (nF (o , _ , xo , nk , ok))
      on (K₀.outlives x _ _ pl y _) = past-child l₀ lt off
        where
          lt : R.φ N o ≺ l
          lt = put-after N x pl xo ok

          off : ¬ R.φ N o ⊑ l
          off ([] , eq) = ≺-irrefl {l} (subst (_≺ l) (sym (trans eq (⊕-identityʳ (R.φ N o)))) lt)
          off (z ∷ zs , refl) = let (_ , yo , _) = K.img-out N xo in R.flat* yo y

  ----------------------------------------------------------------------
  -- A KEPT HANG IS THE TAKE'S NEXT ROW.  Where the child adds a row the
  -- take adds it, or what it makes of a failing value there; or a failure
  -- the deeper cut adds earlier ends the take, and the take adds that
  -- failure's end, before the hang.
  --
  -- Asked of the child's rows across two cuts: none under another's
  -- (`xflat`), no hang properly under one (`xgap`); and of one cut, none
  -- under its own hang (`off-row`).
  module Hang
    (xflat : ∀ {N N′ y e l ys e′} → TR (P N) y e → TR (P N′) (y ⊕ (l ∷ ys)) e′ → ⊥)
    (xgap : ∀ {N N′ b g y e l ys} → H N b g → TR (P N′) y e → b ≡ y ⊕ (l ∷ ys) → ⊥)
    (off-row : ∀ {N b g y e} → H N b g → TR (P N) y e → ¬ b ⊑ y)
    where

    Ch Tk : ℕ → Pos → Ev A → Set
    Ch M = TR (P M)
    Tk M = TR (P′ M)

    -- Strictly before, and over: properly over.
    strict : ∀ {f c} → f ≺ c → f ⊑ c → Σ Label λ l → Σ (List Label) λ ys → c ≡ f ⊕ (l ∷ ys)
    strict {f} lt ([] , eq) = ⊥-elim (≺-irrefl {f} (subst (f ≺_) (trans eq (⊕-identityʳ f)) lt))
    strict lt (l ∷ ys , eq) = l , ys , eq

    module _ {N N′ : ℕ} where

      xg : ∀ {b g f e} → H N b g → TR (P N′) f e → f ≺ b → ¬ f ⊑ b
      xg bd xf fb fs = let (_ , _ , eq) = strict fb fs in xgap bd xf eq

      -- The take's row at a child's new row is new.
      new-self : ∀ {y e} → New Ch N N′ y e → K₀.TT N′ y e → New Tk N N′ y e
      new-self {y} {e} (x , nx) tk = to tk , λ x′ → at (K₀.O.from N (from x′))
        where
          at : ∀ {e′} → K₀.O.From N y e′ → ⊥
          at (K₀.O.self x₀ _) = nx x₀
          at (K₀.O.new {o} x₀ _ _ (l , eq , _)) = xflat x₀ (subst (λ w → TR (P N′) w e) eq x)

      -- The end a new first failure makes is new.
      new-made : ∀ {f a} → TR (P N′) f (out a) → T (not (q a)) → ¬ TB.Fl N′ f → (∀ {a₀} → TR (P N) f (out a₀) → T (not (q a₀)) → ⊥)
               → New Tk N N′ (f ⊕ [ last ]) end
      new-made {f} xf nk nF absent = to (TakeWhile.stop xf nk nF) , λ x′ → at (K₀.O.from N (from x′))
        where
          at : ∀ {e′} → K₀.O.From N (f ⊕ [ last ]) e′ → ⊥
          at (K₀.O.self x₀ _) = xflat xf x₀
          at (K₀.O.new {o} x₀ nk₀ _ (l , eq , _)) = absent (subst (λ w → TR (P N) w _) (sym (⊕-injˡ f o eq)) x₀) nk₀

      -- The first failure before a failed position.
      first′ : ∀ {y} → TB.Fl N′ y → Σ Pos λ f → Σ A λ a → TR (P N′) f (out a) × T (not (q a)) × ¬ TB.Fl N′ f × f ≺ y
      first′ {y} (g , a , xg , nk , gy) = let (f , b , xf , nkf , nFf , fg) = K₀.fst N′ xg nk in f , b , xf , nkf , nFf , ≼-≺-≺ {f} {g} {y} fg gy

      -- What the take makes of a child's new row no failure precedes: a
      -- new row there or under it.
      unfailed : ∀ {y e} → New Ch N N′ y e → ¬ TB.Fl N′ y → Σ Pos λ y′ → Σ (Ev A) λ e′ → New Tk N N′ y′ e′ × Under y y′
      unfailed {y} {out a} nw@(x , nx) nF with T? (q a)
      ... | yes k = y , out a , new-self nw (TakeWhile.pass x k nF) , inj₁ refl
      ... | no nk = y ⊕ [ last ] , end , new-made x (not-T nk) nF (λ x₀ _ → nx x₀) , inj₂ (last , refl)
      unfailed {y} {skip} nw@(x , _) nF = y , skip , new-self nw (TakeWhile.step x nF) , inj₁ refl
      unfailed {y} {end} nw@(x , _) nF = y , end , new-self nw (TakeWhile.tend x nF) , inj₁ refl
      unfailed {y} {pin r} nw@(x , _) nF =
        y , pin r , new-self nw (TakeWhile.left x (λ Fr → nF (fl-≼ {N′} {r} {y} (⊑-≼ (inside-⊑ r y (R.pin-in x))) Fr)) (R.pin-in x)) , inj₁ refl

      at-under : ∀ {b y y′} → Under y y′ → At b y → At b y′
      at-under (inj₁ refl) at = at
      at-under {y = y} (inj₂ (l , refl)) (inj₁ u) = inj₁ (⊑-trans u (⊑-snoc⁺ y))
      at-under (inj₂ (l , refl)) (inj₂ (lt , ns)) = inj₂ (past-child l lt ns , under-child l ns)

      before-under : ∀ {c y y′} → Under y y′ → Before y c → Before y′ c
      before-under (inj₁ refl) bf = bf
      before-under (inj₂ (l , refl)) (lt , ns) = past-child l lt ns , under-child l ns

      free-next : ∀ {b} → H N b free → ¬ TB.Fl N b → AnyAt Ch N N′ b → AnyAt Tk N N′ b
      free-next {b} bd nFb (y , e , nw , at) with failed? i q (P N′) y
      ... | no nF = let (y′ , e′ , nw′ , un) = unfailed nw nF in y′ , e′ , nw′ , at-under un at
      ... | yes F with first′ F
      ...   | f , a , xf , nk , nFf , fy = f ⊕ [ last ] , end , new-made xf nk nFf (was at) , place at
        where
          early : f ≺ b → Before (f ⊕ [ last ]) b
          early fb = past-child last fb (xg bd xf fb) , under-child last (xg bd xf fb)

          was : At b y → ∀ {a₀} → TR (P N) f (out a₀) → T (not (q a₀)) → ⊥
          was (inj₂ (yb , _)) x₀ nk₀ = nFb (f , _ , x₀ , nk₀ , ≺-trans {f} {y} {b} fy yb)
          was (inj₁ by) x₀ nk₀ with ≼-or-≻ b f
          ... | inj₂ fb = nFb (f , _ , x₀ , nk₀ , fb)
          ... | inj₁ bf = off-row bd x₀ (sub-between by bf (≺→≼ {f} {y} fy))

          place : At b y → At b (f ⊕ [ last ])
          place (inj₂ (yb , _)) = inj₂ (early (≺-trans {f} {y} {b} fy yb))
          place (inj₁ by) with ≼-or-≻ b f
          ... | inj₂ fb = inj₂ (early fb)
          ... | inj₁ bf = inj₁ (⊑-trans (sub-between by bf (≺→≼ {f} {y} fy)) (⊑-snoc⁺ f))

      held-next : ∀ {b c} → H N b (held c) → ¬ TB.Fl N c → HeldAt Ch N N′ c b → HeldAt Tk N N′ c b
      held-next {b} {c} bd nFc = go
        where
          off : ∀ {f e} → TR (P N′) f e → f ≺ c → ¬ f ⊑ c
          off {f} xf fc fs = let (l , ys , eq) = strict fc fs ; (ws , eq′) = Cuts.Bounded.held-under R.bounded bd in
            xgap bd xf (trans eq′ (trans (cong (_⊕ ws) eq) (⊕-assoc f (l ∷ ys) ws)))

          ended : ∀ {y} → TB.Fl N′ y → y ≼ c → HeldAt Tk N N′ c b
          ended {y} F yc = let (f , a , xf , nk , nFf , fy) = first′ F ; fc = ≺-≼-≺ {f} {y} {c} fy yc in
            inj₂ (f ⊕ [ last ] , end , new-made xf nk nFf (λ x₀ nk₀ → nFc (f , _ , x₀ , nk₀ , fc)) , past-child last fc (off xf fc) , under-child last (off xf fc))

          go : HeldAt Ch N N′ c b → HeldAt Tk N N′ c b
          go (inj₂ (y , e , nw , bf)) with failed? i q (P N′) y
          ... | no nF = let (y′ , e′ , nw′ , un) = unfailed nw nF in inj₂ (y′ , e′ , nw′ , before-under un bf)
          ... | yes F = ended F (≺→≼ {y} {c} (proj₁ bf))
          go (inj₁ (y , r , rc , nw@(x , _) , at)) with failed? i q (P N′) r
          ... | no nF = inj₁ (y , r , rc , new-self nw (TakeWhile.left x nF (R.pin-in x)) , at)
          ... | yes F = ended F rc

    next′ : Next Tk TB.Bd′
    next′ {g = free}   lt (bd , kp) = free-next bd kp (next lt bd)
    next′ {g = held c} lt (bd , kp) = held-next bd kp (next lt bd)
