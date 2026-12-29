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
open import Data.Nat using (_+_)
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
open import quickcheck.Tabled using (Table; proper)
open import quickcheck.Tabled.Exact.Base using (complete; sound)
open import simultaneous.CloserRows using (module ClosedRows)
open import simultaneous.Cut using (srcL)
open import simultaneous.HotSeat using (Seat; module HotFacts)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.InvReads using (lane-r; lsrc-reads)
open import simultaneous.ListTR using (tr-in)
open import simultaneous.LayerEnds using (core-under-at; each-ended-at)
open import simultaneous.MergeEach using (rejoined-end; rejoin-end)
open import simultaneous.OuterStep using (module Step)
open import simultaneous.Readings using (instantOf)
open import simultaneous.RowOff using (core-off-at)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableDen using (den-ex; den; den-ok; HotD; admits-step; Admits)
open import simultaneous.TableEnv using (EnvR; lw; lw*)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren; _⊕ˡ_; inst-ˡ)
open import simultaneous.TableRows using (part-≺)
open import simultaneous.WatchInst using (IsMark)
open import simultaneous.Budget using (Tab; defers; leaves)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneSrc; closer)

module LayerHots {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*

  -- The lanes' flatMap's listing.
  CoreQ : FlatOp → Table (IE B)
  CoreQ op = Tab n (core op) ρ*c c₁

  -- Each hot is its source's, listed.
  opaque
    unfolding sh-tab
    sh-is : sh-tab ≡ proper (srcL n shared ρ*s (p* ⊕ [ ix 0 ]))
    sh-is = refl

  opaque
    unfolding cl-tab
    cl-is : cl-tab ≡ proper (srcL n closer ρ*h c₃)
    cl-is = refl

  module ShF = HotFacts n shared {ρ*s} Ds (p* ⊕ [ ix 0 ]) (admits-step Ds ad₄) sh-is
  module ClF = HotFacts n closer {ρ*h} Dh c₃ (admits-step Dh ad₃) cl-is

  sh-tr : ∀ {k e} → (k , e) ∈ sh-tab → TR (Tab n shared ρ*s (p* ⊕ [ ix 0 ] ⊕ [ ix 1 ])) k e
  sh-tr = ShF.row

  cl-tr : ∀ {k e} → (k , e) ∈ cl-tab → TR (Tab n closer ρ*h (c₃ ⊕ [ ix 1 ])) k e
  cl-tr = ClF.row

  -- The shared hot ends once, and past the lanes' flatMap's subscription.
  sh-end-uniq : ∀ {c c′} → (c , end) ∈ sh-tab → (c′ , end) ∈ sh-tab → c ≡ c′
  sh-end-uniq m m′ = end-uniq ShF.I (sh-tr m) (sh-tr m′)

  sh-past : ∀ zs {k e} → (k , e) ∈ sh-tab → ((p* ⊕ [ ix 0 ]) ⊕ˡ (ix 0 ∷ zs)) ≺ k
  sh-past zs {k} m = ≺-trans {(p* ⊕ [ ix 0 ]) ⊕ˡ (ix 0 ∷ zs)} {p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]} {k} (part-≺ (p* ⊕ [ ix 0 ]) zs [] refl) (ShF.past m)

  -- The shared hot's rows lie in its source's world,
  sh-w : ∀ {k e} → (k , e) ∈ sh-tab → W (Hots (den Ds)) (p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]) k
  sh-w m = InvAt.world ShF.I (sh-tr m)

  -- apart from the world of anything subscribed at the lanes' flatMap:
  -- the two descend from sibling children of the share's subscription.
  sh-apart : ∀ {H k e} → (k , e) ∈ sh-tab → W⁼ H c₁ k → ⊥
  sh-apart m v with anc-lin (world-anc⁼ v) (world-anc (sh-w m))
  ... | inj₁ a = Wd.apart (proj₁ (proj₁ ad₄)) (anc-trans (up (up self (plain plain-ix refl)) (plain plain-ix refl)) a) self
  ... | inj₂ a = Wd.apart (proj₁ (proj₁ ad₄)) (up (up self (plain plain-ix refl)) (plain plain-ix refl)) a

  -- The shared hot's listed end is its emission set's.
  sh-hev : ∀ {es} → (es , end) ∈ sh-tab → HotD.hev shD es end
  sh-hev {es} ms = go (proj₁ (sound (HotD.hex shD c₁)
                                 (rejoin-end c₁ sh-tab ms (sh-past (ix 0 ∷ ix 1 ∷ []) ms)))) refl
    where
      go : ∀ {r} → ES.Rejoin c₁ (HotD.hev shD) r end → r ≡ es ⊕ [ sub c₁ ] → HotD.hev shD es end
      go (ES.ended y _) eq = subst (λ z → HotD.hev shD z end) (⊕-injˡ _ es eq) y
      go (ES.late _ _)  eq with ⊕-injʳ c₁ es eq
      ... | ()

  -- The lanes read only the hots in scope of the flatMap.
  Ux : ∀ {X} → X ∈ (IE B ∷ IE A ∷ ⊤ ∷ Δ) → Set
  Ux (here _)                 = ⊥
  Ux (there (here _))         = ⊥
  Ux (there (there (here _))) = ⊥
  Ux (there (there (there _))) = ⊤

  ux : ∀ {X} (i : X ∈ (IE B ∷ IE A ∷ ⊤ ∷ Δ)) → Ux i → InvD (Hots (den (lw* env))) (lookup (den Dc) i)
  ux (there (there (there j))) _ = den-ok (lw* env) j

  -- A ROW OF THE LANES' FLATMAP UNDER THE OUTER'S END is its reading of
  -- it: only `each` reads the shared hot, and the lanes' worlds join
  -- only hots the share's subscription admits, none under its rows.
  cb-row-under : ∀ op {l e es} → TR (CoreQ op) l e → (es , end) ∈ sh-tab → es ⊑ l → l ≡ es ⊕ [ sub c₁ ]
  cb-row-under op {es = es} y ms h =
    core-under-at (Hots (den Dc)) c₁ es (proj₁ ad₁) (sh-apart ms) (3 + leaves n) (defers n) {o = core op} valuesOf refl
      (den Dc) (HotD.hev shD) refl
      {H′ = Hots (den (lw* env))} (HotD.hlaw shD) (sh-hev ms) (sh-past (ix 0 ∷ ix 1 ∷ last ∷ []) ms)
      (den-ok Dc (there (here refl))) (λ hh → inj₂ (inj₂ (inj₂ hh)))
      (λ hh le → proj₂ (proj₁ ad₄) (inj₂ hh) (shrink (sh-w ms)) (⊑-inside le))
      Ux (λ a → lane-r {defers n} {U = Ux} (λ k c → laneSrc ρι⁴ (f a) k c) (λ k c → lsrc-reads (defers n) ρι⁴ (f a) Ux (λ _ → tt) k c)) ux
      (tr-in (3 + leaves n) (defers n) (core op) {ρ*c} (den-ex Dc) c₁ y) h

  -- A rejoined end of the shared hot read before its rows is its end
  -- one `sub` down.
  sh-read : ∀ {s c} → (∀ {k e} → (k , e) ∈ sh-tab → s ≺ k) → ES.enter (ES.hot (HotD.hev shD)) s c end
          → Σ Pos λ es → (es , end) ∈ sh-tab × c ≡ es ⊕ [ sub s ]
  sh-read {s} sp r = rejoined-end s sh-tab sp (complete (HotD.hex shD s) r)

  -- The lanes' flatMap ends past its reading of the outer's end.
  core-end : ∀ op {k} → TR (CoreQ op) k end → Σ Pos λ es → (es , end) ∈ sh-tab × (es ⊕ [ sub c₁ ]) ≼ k
  core-end op {k} y = go (each-ended-at c₁ (3 + leaves n) (defers n) {o = core op} valuesOf refl (den Dc) (HotD.hev shD) refl
                             (tr-in (3 + leaves n) (defers n) (core op) {ρ*c} (den-ex Dc) c₁ y))
    where
      go : ES.Ended (ES.enter (ES.hot (HotD.hev shD)) c₁) k → Σ Pos λ es → (es , end) ∈ sh-tab × (es ⊕ [ sub c₁ ]) ≼ k
      go (c , t₀ , le) with sh-read (sh-past (ix 0 ∷ ix 1 ∷ [])) t₀
      ... | (es , m , refl) = es , m , le

  -- NO ROW OF THE LANES' FLATMAP LIES UNDER ITS OWN SUBSCRIPTION.
  core-off : ∀ op {l e} → TR (CoreQ op) l e → ¬ c₁ ⊑ l
  core-off op {l} {e} y =
    core-off-at (Hots (den Dc)) c₁ (proj₁ ad₁) hot-off (3 + leaves n) (defers n) {o = core op} valuesOf refl
      (den Dc) (HotD.hev shD) refl {H′ = Hots (den (lw* env))} (λ y′ → inj₂ (inj₁ (_ , y′))) (λ y′ → sh-past (ix 0 ∷ ix 1 ∷ []) (HotD.hlist shD y′))
      (den-ok Dc (there (here refl))) (λ hh → inj₂ (inj₂ (inj₂ hh)))
      Ux (λ a → lane-r {defers n} {U = Ux} (λ k c → laneSrc ρι⁴ (f a) k c) (λ k c → lsrc-reads (defers n) ρι⁴ (f a) Ux (λ _ → tt) k c)) ux
      (tr-in (3 + leaves n) (defers n) (core op) {ρ*c} (den-ex Dc) c₁ y)
    where
      hot-off : ∀ {h} → Hots (den Dc) h → ¬ c₁ ⊑ h
      hot-off hh le = proj₂ (proj₁ ad₂) hh (step here plain-ix) (⊑-inside le)

  ----------------------------------------------------------------------
  -- The hots as the combined scan reads them

  sh-seat : Seat (c₂ ⊕ [ ix 0 ]) (TR sh-tab)
  sh-seat = ShF.seat {c₂ ⊕ [ ix 0 ]} (λ zs → part-≺ (p* ⊕ [ ix 0 ]) {ix 0} {ix 1} (ix 0 ∷ ix 0 ∷ zs) [] refl)

  cl-seat : Seat (c₂ ⊕ [ ix 0 ]) (TR cl-tab)
  cl-seat = ClF.seat {c₂ ⊕ [ ix 0 ]} (λ zs → part-≺ c₃ {ix 0} {ix 1} (ix 0 ∷ zs) [] refl)

  module ClR = ClosedRows {A} {B} n {ρ*h} Dh (c₃ ⊕ [ ix 1 ]) (admits-step Dh ad₃) (λ y zs → sh-past (ix 1 ∷ zs) y) sh-end-uniq

  -- The closer's rows are marks, each in the subscription's instant or a
  -- row's of the outer.
  cl-marks : ∀ {k x} → TR cl-tab k (out x) → IsMark x
  cl-marks y = ClR.cl-mark (cl-tr y)

  cl-near : ∀ {k e} → TR cl-tab k e → instantOf k ≡ instantOf c₂ ⊎ Σ Pos λ h → Σ (Ev (IE A)) λ e₀ → TR sh-tab h e₀ × instantOf h ≡ instantOf k
  cl-near y with ClR.cl-inst (cl-tr y)
  ... | inj₁ eq = inj₁ (trans eq (trans (inst-ˡ c₃ (ix 1 ∷ [])) (sym (inst-ˡ c₃ (ix 0 ∷ [])))))
  ... | inj₂ h  = inj₂ h

  -- Its end, under the outer's.
  cl-end : Pos → Pos
  cl-end h = h ⊕ˡ (sub (c₃ ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ]) ∷ ix 1 ∷ last ∷ [])

  cl-end-fr : ∀ {h} → TR sh-tab h end → TR cl-tab (cl-end h) end
  cl-end-fr y = ClF.hears (ClR.cl-end-fr y) tt

  cl-end-to : ∀ {c} → TR cl-tab c end → Σ Pos λ h → TR sh-tab h end × c ≡ cl-end h
  cl-end-to y = ClR.cl-end-to (cl-tr y)

  -- The lanes' flatMap shows a row in every one of the outer's instants.
  sh-near : ∀ op {k e} → TR sh-tab k e → Σ Pos λ l → Σ (Ev (IE B)) λ e₀ → TR (CoreQ op) l e₀ × instantOf l ≡ instantOf k
  sh-near op = Step.hot-core n op _ valuesOf (there (here refl)) {ρ*c} Dc c₁ ad₁ (sh-past (ix 0 ∷ ix 1 ∷ []))
