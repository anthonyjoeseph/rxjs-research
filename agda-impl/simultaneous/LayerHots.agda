{-# OPTIONS --safe --guardedness #-}

-- THE SHARED OUTER'S AND THE CLOSER'S HOTS, as the flatMap's layers read
-- them: each hot's rows its source's, past every subscription in the
-- body that reads it, ending once; and the lanes' flatMap's rows against
-- the outer's: none under its own subscription, one under the outer's
-- end only as its reading of it.
module simultaneous.LayerHots where

open import Data.Empty using (⊥)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; end; _≺_; _≼_)
import denotation.EmissionSet as ES
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Modulus using (≺-trans)
open import denotation.Laws.Worlds using (_⊑_; W; W⁼; here; step; InvAt; InvD; Hots; ⊕-injˡ; ⊕-injʳ; self; up; plain; plain-ix;
  anc-lin; anc-trans; world-anc; world-anc⁼; shrink; ⊑-inside)
import denotation.Laws.Worlds as Wd
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import quickcheck.Tabled.Exact.Base using (complete; sound)
open import simultaneous.CloserRows using (module ClosedRows)
open import simultaneous.HorizonTree using (srcL)
open import simultaneous.HotSeat using (Seat; module HotFacts)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.InvReads using (lane-r; lsrc-reads)
open import simultaneous.ListTR using (tr-in)
open import simultaneous.LayerEnds using (core-under-at; each-ended-at)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.MergeEach using (rejoined-end; rejoin-end)
open import simultaneous.OuterStep using (module Step)
open import simultaneous.Readings using (instantOf)
open import simultaneous.RowOff using (core-off-at)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableDen using (den-ex; den; den-ok; admits-at; HotD; admits-step; Admits)
open import denotation.Laws.Ticks using (w-mono)
open import simultaneous.TableEnv using (EnvR; lw; lw*)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.TableKit using (TR; Rows)
open import simultaneous.TablePos using (Ren; _⊕ˡ_; inst-ˡ)
open import simultaneous.TableRows using (part-≺)
open import simultaneous.WatchInst using (IsMark)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneSrc; closer)

module LayerHots {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  -- The lanes' flatMap's listing.
  CoreQ : FlatOp → ℕ → Maybe (Tb.Listed (IE B))
  CoreQ op N = listC (3 + N) n (core op) (ρ*c N) c₁

  -- Each hot is its source's, listed.
  opaque
    unfolding sh-tab
    sh-is : ∀ N → sh-tab N ≡ hotOf (srcL n shared {ρ*s} uρ*s (p* ⊕ [ ix 0 ]) N)
    sh-is N = refl

  opaque
    unfolding cl-tab
    cl-is : ∀ N → cl-tab N ≡ hotOf (srcL n closer {ρ*h} uρ*h c₃ N)
    cl-is N = refl

  module ShF (N : ℕ) = HotFacts n shared {ρ*s} uρ*s Ds (p* ⊕ [ ix 0 ]) (admits-step Ds ad₄) N (sh-is N)
  module ClF (N : ℕ) = HotFacts n closer {ρ*h} uρ*h Dh c₃ (admits-step Dh ad₃) N (cl-is N)

  sh-tr : ∀ N {k e} → (k , e) ∈ Tb.rows (sh-tab N) → TR (listC (3 + N) n shared (ρ*s N) (p* ⊕ [ ix 0 ] ⊕ [ ix 1 ])) k e
  sh-tr = ShF.row

  cl-tr : ∀ N {k e} → (k , e) ∈ Tb.rows (cl-tab N) → TR (listC (3 + N) n closer (ρ*h N) (c₃ ⊕ [ ix 1 ])) k e
  cl-tr = ClF.row

  -- The shared hot ends once, and past the lanes' flatMap's subscription.
  sh-end-uniq : ∀ N {c c′} → (c , end) ∈ Tb.rows (sh-tab N) → (c′ , end) ∈ Tb.rows (sh-tab N) → c ≡ c′
  sh-end-uniq N m m′ = end-uniq (ShF.I N) (sh-tr N m) (sh-tr N m′)

  sh-past : ∀ N zs {k e} → (k , e) ∈ Tb.rows (sh-tab N) → ((p* ⊕ [ ix 0 ]) ⊕ˡ (ix 0 ∷ zs)) ≺ k
  sh-past N zs {k} m = ≺-trans {(p* ⊕ [ ix 0 ]) ⊕ˡ (ix 0 ∷ zs)} {p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]} {k} (part-≺ (p* ⊕ [ ix 0 ]) zs [] refl) (ShF.past N m)

  -- The shared hot's rows lie in its source's world,
  sh-w : ∀ N {k e} → (k , e) ∈ Tb.rows (sh-tab N) → W (Hots (den Ds N)) (p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]) k
  sh-w N m = InvAt.world (ShF.I N) (sh-tr N m)

  -- apart from the world of anything subscribed at the lanes' flatMap:
  -- the two descend from sibling children of the share's subscription.
  sh-apart : ∀ N {H k e} → (k , e) ∈ Tb.rows (sh-tab N) → W⁼ H c₁ k → ⊥
  sh-apart N m v with anc-lin (world-anc⁼ v) (world-anc (sh-w N m))
  ... | inj₁ a = Wd.apart (proj₁ (proj₁ ad₄)) (anc-trans (up (up self (plain plain-ix refl)) (plain plain-ix refl)) a) self
  ... | inj₂ a = Wd.apart (proj₁ (proj₁ ad₄)) (up (up self (plain plain-ix refl)) (plain plain-ix refl)) a

  -- The shared hot's listed end is its emission set's.
  sh-hev : ∀ N {es} → (es , end) ∈ Tb.rows (sh-tab N) → HotD.hev shD N es end
  sh-hev N {es} ms = go (proj₁ (sound (HotD.hex shD N c₁ (proj₁ (proj₂ (uρ*c N))))
                                 (rejoin-end c₁ (sh-tab N) ms (sh-past N (ix 0 ∷ ix 1 ∷ []) ms)))) refl
    where
      go : ∀ {r} → ES.Rejoin c₁ (HotD.hev shD N) r end → r ≡ es ⊕ [ sub c₁ ] → HotD.hev shD N es end
      go (ES.ended y _) eq = subst (λ z → HotD.hev shD N z end) (⊕-injˡ _ es eq) y
      go (ES.late _ _)  eq with ⊕-injʳ c₁ es eq
      ... | ()

  -- The lanes read only the hots in scope of the flatMap.
  Ux : ∀ {X} → X ∈ (IE B ∷ IE A ∷ ⊤ ∷ Δ) → Set
  Ux (here _)                 = ⊥
  Ux (there (here _))         = ⊥
  Ux (there (there (here _))) = ⊥
  Ux (there (there (there _))) = ⊤

  ux : ∀ N {X} (i : X ∈ (IE B ∷ IE A ∷ ⊤ ∷ Δ)) → Ux i → InvD (Hots (den (lw* env) N)) (lookup (den Dc N) i)
  ux N (there (there (there j))) _ = proj₁ (den-ok (lw* env) N j)

  -- A ROW OF THE LANES' FLATMAP UNDER THE OUTER'S END is its reading of
  -- it: only `each` reads the shared hot, and the lanes' worlds join
  -- only hots the share's subscription admits, none under its rows.
  cb-row-under : ∀ op N {l e es} → TR (CoreQ op N) l e → (es , end) ∈ Tb.rows (sh-tab N) → es ⊑ l → l ≡ es ⊕ [ sub c₁ ]
  cb-row-under op N {es = es} y ms h =
    core-under-at (Hots (den Dc N)) c₁ es (admits-at Dc ad₁ N) (sh-apart N ms) (3 + N) n {o = core op} valuesOf refl
      (den Dc N) (HotD.hev shD N) refl
      {H′ = Hots (den (lw* env) N)} (HotD.hlaw shD N) (sh-hev N ms) (sh-past N (ix 0 ∷ ix 1 ∷ last ∷ []) ms)
      (proj₁ (den-ok Dc N (there (here refl)))) (λ hh → inj₂ (inj₂ (inj₂ hh)))
      (λ hh le → proj₂ (proj₁ ad₄) (N , inj₂ hh) (shrink (w-mono (λ x → N , x) (sh-w N ms))) (⊑-inside le))
      Ux (λ a → lane-r {n} {U = Ux} (λ k c → laneSrc ρι⁴ (f a) k c) (λ k c → lsrc-reads n ρι⁴ (f a) Ux (λ _ → tt) k c)) (ux N)
      (tr-in (3 + N) n (core op) {ρ*c N} (den-ex Dc N) (uρ*c N) c₁ y) h

  -- A rejoined end of the shared hot read before its rows is its end
  -- one `sub` down.
  sh-read : ∀ N {s c} → (∀ {k e} → (k , e) ∈ Tb.rows (sh-tab N) → s ≺ k) → ES.enter (ES.hot (HotD.hev shD N)) s c end
          → Σ Pos λ es → (es , end) ∈ Tb.rows (sh-tab N) × c ≡ es ⊕ [ sub s ]
  sh-read N {s} sp r = rejoined-end s (sh-tab N) sp (complete (HotD.hex shD N s (proj₁ (proj₂ (uρ*c N)))) r)

  -- The lanes' flatMap ends past its reading of the outer's end.
  core-end : ∀ op N {k} → TR (CoreQ op N) k end → Σ Pos λ es → (es , end) ∈ Tb.rows (sh-tab N) × (es ⊕ [ sub c₁ ]) ≼ k
  core-end op N {k} y = go (each-ended-at c₁ (3 + N) n {o = core op} valuesOf refl (den Dc N) (HotD.hev shD N) refl
                             (tr-in (3 + N) n (core op) {ρ*c N} (den-ex Dc N) (uρ*c N) c₁ y))
    where
      go : ES.Ended (ES.enter (ES.hot (HotD.hev shD N)) c₁) k → Σ Pos λ es → (es , end) ∈ Tb.rows (sh-tab N) × (es ⊕ [ sub c₁ ]) ≼ k
      go (c , t₀ , le) with sh-read N (sh-past N (ix 0 ∷ ix 1 ∷ [])) t₀
      ... | (es , m , refl) = es , m , le

  -- NO ROW OF THE LANES' FLATMAP LIES UNDER ITS OWN SUBSCRIPTION.
  core-off : ∀ op N {l e} → TR (CoreQ op N) l e → ¬ c₁ ⊑ l
  core-off op N {l} {e} y =
    core-off-at (Hots (den Dc N)) c₁ (admits-at Dc ad₁ N) hot-off (3 + N) n {o = core op} valuesOf refl
      (den Dc N) (HotD.hev shD N) refl {H′ = Hots (den (lw* env) N)} (λ y′ → inj₂ (inj₁ (_ , y′))) (λ y′ → sh-past N (ix 0 ∷ ix 1 ∷ []) (HotD.hlist shD N y′))
      (proj₁ (den-ok Dc N (there (here refl)))) (λ hh → inj₂ (inj₂ (inj₂ hh)))
      Ux (λ a → lane-r {n} {U = Ux} (λ k c → laneSrc ρι⁴ (f a) k c) (λ k c → lsrc-reads n ρι⁴ (f a) Ux (λ _ → tt) k c)) (ux N)
      (tr-in (3 + N) n (core op) {ρ*c N} (den-ex Dc N) (uρ*c N) c₁ y)
    where
      hot-off : ∀ {h} → Hots (den Dc N) h → ¬ c₁ ⊑ h
      hot-off hh le = proj₂ (proj₁ ad₂) (N , hh) (step here plain-ix) (⊑-inside le)

  ----------------------------------------------------------------------
  -- The hots as the combined scan reads them

  sh-seat : ∀ N → Seat (c₂ ⊕ [ ix 0 ]) (Rows (sh-tab N))
  sh-seat N = ShF.seat N {c₂ ⊕ [ ix 0 ]} (λ zs → part-≺ (p* ⊕ [ ix 0 ]) {ix 0} {ix 1} (ix 0 ∷ ix 0 ∷ zs) [] refl)

  cl-seat : ∀ N → Seat (c₂ ⊕ [ ix 0 ]) (Rows (cl-tab N))
  cl-seat N = ClF.seat N {c₂ ⊕ [ ix 0 ]} (λ zs → part-≺ c₃ {ix 0} {ix 1} (ix 0 ∷ zs) [] refl)

  module ClR (N : ℕ) = ClosedRows {A} {B} n {ρ*h} uρ*h Dh (c₃ ⊕ [ ix 1 ]) (admits-step Dh ad₃) N (λ y zs → sh-past N (ix 1 ∷ zs) y) (sh-end-uniq N)

  -- The closer's rows are marks, each in the subscription's instant or a
  -- row's of the outer.
  cl-marks : ∀ N {k x} → Rows (cl-tab N) k (out x) → IsMark x
  cl-marks N y = ClR.cl-mark N (cl-tr N y)

  cl-near : ∀ N {k e} → Rows (cl-tab N) k e → instantOf k ≡ instantOf c₂ ⊎ Σ Pos λ h → Σ (Ev (IE A)) λ e₀ → Rows (sh-tab N) h e₀ × instantOf h ≡ instantOf k
  cl-near N y with ClR.cl-inst N (cl-tr N y)
  ... | inj₁ eq = inj₁ (trans eq (trans (inst-ˡ c₃ (ix 1 ∷ [])) (sym (inst-ˡ c₃ (ix 0 ∷ [])))))
  ... | inj₂ h  = inj₂ h

  -- Its end, under the outer's.
  cl-end : Pos → Pos
  cl-end h = h ⊕ˡ (sub (c₃ ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ]) ∷ ix 1 ∷ last ∷ [])

  cl-end-fr : ∀ N {h} → Rows (sh-tab N) h end → Rows (cl-tab N) (cl-end h) end
  cl-end-fr N y = ClF.hears N (ClR.cl-end-fr N y) tt

  cl-end-to : ∀ N {c} → Rows (cl-tab N) c end → Σ Pos λ h → Rows (sh-tab N) h end × c ≡ cl-end h
  cl-end-to N y = ClR.cl-end-to N (cl-tr N y)

  -- The lanes' flatMap shows a row in every one of the outer's instants.
  sh-near : ∀ op N {k e} → Rows (sh-tab N) k e → Σ Pos λ l → Σ (Ev (IE B)) λ e₀ → TR (CoreQ op N) l e₀ × instantOf l ≡ instantOf k
  sh-near op N = Step.hot-core n op _ valuesOf (there (here refl)) {ρ*c} uρ*c Dc c₁ ad₁ N (sh-past N (ix 0 ∷ ix 1 ∷ []))
