{-# OPTIONS --guardedness #-}

-- THE ELABORATED SOURCE READ BY `each` (`MergeEach.Each`).  The shared
-- hot is the share's table kept up to its end: the child's rows past its
-- subscription, and an end only once the child has ended
-- (`LaneEndSched.Share.share-end⁻`), so the source's image shows there
-- whole up to its own end.  `each` reads the hot one `sub` down: a value
-- as its marker with the value a value step below, a skip or a pin as a
-- skip, an end as its end, every lane of it ended before.
--
-- So each live row of the source's image shows in `each` where `srcAt`
-- puts it (`each-skip`, `each-end`), and `each` shows nothing else: its
-- end is the image of a source end (`each-end←`), its values the
-- elaborated values of the source's (`mg-val←`).  A row of the image
-- past the image's end is a pin the shared hot drops, so `each-skip`
-- asks the row live.
module simultaneous.MergeEach where

open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_; does)
open import Relation.Nullary.Decidable using (dec-true)

open import Tree using (Obs; of; connected)
open import denotation.Position using (Pos; Instant; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; Work; Ev; out; skip; end; pin; _≼_; _≺_; EmissionSet; enter; module Joining)
open import denotation.Laws.Worlds using (_⊑_; InvAt; Hots; world-after; ⊑-trans; ⊕-identityʳ)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-absurd; ≼-refl; ≺-ext; ≺→≼; ≼-trans; ≼-split; ≼-or-≻; ≺-≼-≺)
open import denotation.Laws.Count using (child)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Cut using (capprox)
open import simultaneous.HorizonJoin using (module MergeJ)
open import simultaneous.CutParts using (merge-tr→; merge-tr←)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows; rejoin)
open import quickcheck.Tabled.Exact.Base using (Exact; sound; complete; cm⁺; when⁺; fromT; any⁺; any⁻; ≟-true; ends⁺)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; listC-ok; listC-exact; UncutEnv)
open import simultaneous.TableCorr using (Rel; Corr)
open import simultaneous.TableKit using (TR; ends) renaming (M to Matches)
open import simultaneous.Attribution using (One; Live)
open import simultaneous.InstEmit using (InstEmit; instEmit; value; mark; valuesOf)
open import simultaneous.TableEnv using (Ren; Admits; EnvR; lw; lw*; Out; den; den-ex; tab-at; tab-func; admits-step; _⊕ˡ_)
open import simultaneous.HorizonTree using (Cut)
open import simultaneous.TableRows using (RjRow; rejoin-inv; rejoin-in; proper-in; proper⊆; properAt-le; unpin; part-≺)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TableFlat using (module TabRows)
open import simultaneous.LaneEndSched using (tr-in; module Share)
open import simultaneous.MergeHeld using (module MergeHeld; if-t; if-f; false-if)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; srcLane)

-- A conjunction's halves.
∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
∧-l {true} _ = refl

∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
∧-r {true} h = h

-- A row tested a value is one.
outᵇ-t : ∀ {X : Set} {e : Ev X} → TabRows.outᵇ e ≡ true → Σ X λ a → e ≡ out a
outᵇ-t {e = out a} _ = a , refl
outᵇ-t {e = skip}  ()
outᵇ-t {e = end}   ()
outᵇ-t {e = pin _} ()

-- A table holds a value at a row exactly when it lists one there.
outAt-t : ∀ {X : Set} {m : Maybe (Tb.Listed X)} {y x} → TR m y (out x) → TabRows.outAt m y ≡ true
outAt-t {y = y} (Lx , refl , r) =
  any⁺ {p = λ r′ → does (proj₁ r′ ≟ᵖ y) ∧ TabRows.outᵇ (proj₂ r′)} r (cong (_∧ true) (dec-true (y ≟ᵖ y) refl))

outAt-f : ∀ {X : Set} {m : Maybe (Tb.Listed X)} {y e} → (∀ {e′} → TR m y e′ → e′ ≡ e) → (∀ {a} → ¬ e ≡ out a)
        → TabRows.outAt m y ≡ false
outAt-f {m = nothing} _ _ = refl
outAt-f {m = just Lx} {y} fn ne = false-if λ h →
  let ((k , e′) , rm , hr) = any⁻ {p = λ r′ → does (proj₁ r′ ≟ᵖ y) ∧ TabRows.outᵇ (proj₂ r′)} {rows Lx} h
      (a , ea) = outᵇ-t (∧-r {does (k ≟ᵖ y)} hr)
  in ne (trans (sym (fn (Lx , refl , subst (λ z → (z , e′) ∈ rows Lx) (≟-true (∧-l hr)) rm))) ea)

-- A table testing a value at a row lists one there.
outAt-E : ∀ {X : Set} (m : Maybe (Tb.Listed X)) {y} → TabRows.outAt m y ≡ true → Σ X λ x → TR m y (out x)
outAt-E nothing ()
outAt-E (just Lx) {y} h =
  let ((k , e′) , rm , hr) = any⁻ {p = λ r′ → does (proj₁ r′ ≟ᵖ y) ∧ TabRows.outᵇ (proj₂ r′)} {rows Lx} h
      (a , ea) = outᵇ-t (∧-r {does (k ≟ᵖ y)} hr)
  in a , Lx , refl , subst (λ z → (y , z) ∈ rows Lx) ea (subst (λ z → (z , e′) ∈ rows Lx) (≟-true (∧-l hr)) rm)

-- Two tables alike at a row test a value there alike.
out-agree : ∀ {X : Set} (m m′ : Maybe (Tb.Listed X)) {y} → (∀ {e} → TR m y e → TR m′ y e) → (∀ {e} → TR m′ y e → TR m y e)
          → TabRows.outAt m y ≡ TabRows.outAt m′ y
out-agree m m′ {y} to from with TabRows.outAt m y in eq | TabRows.outAt m′ y in eq′
... | true  | true  = refl
... | false | false = refl
... | true  | false = ⊥-elim (tf (trans (sym (outAt-t {m = m′} (to (proj₂ (outAt-E m eq))))) eq′))
  where tf : true ≡ false → ⊥
        tf ()
... | false | true  = ⊥-elim (tf (trans (sym (outAt-t {m = m} (from (proj₂ (outAt-E m′ eq′))))) eq))
  where tf : true ≡ false → ⊥
        tf ()

-- Two tables alike at a row end there alike.
end-agree : ∀ {X : Set} (m m′ : Maybe (Tb.Listed X)) {y} → (TR m y end → TR m′ y end) → (TR m′ y end → TR m y end)
          → TabRows.endAt m y ≡ TabRows.endAt m′ y
end-agree m m′ to from = bool-ext (λ h → TabRows.endAt-I m′ (to (TabRows.endAt-E m h))) (λ h → TabRows.endAt-I m (from (TabRows.endAt-E m′ h)))
  where
    bool-ext : ∀ {b b′ : Bool} → (b ≡ true → b′ ≡ true) → (b′ ≡ true → b ≡ true) → b ≡ b′
    bool-ext {false} {false} _ _ = refl
    bool-ext {false} {true}  _ g = g refl
    bool-ext {true}  {false} t _ = sym (t refl)
    bool-ext {true}  {true}  _ _ = refl

-- A rejoined row: a row past the subscription one `sub` down, a pin as a
-- skip.
rejoin-skip : ∀ {X : Set} q (L : Tb.Listed X) {k e} → (k , e) ∈ rows L → q ≺ k → (∀ {a} → ¬ e ≡ out a) → ¬ e ≡ end
            → (k ⊕ [ sub q ] , skip) ∈ rows (rejoin q L)
rejoin-skip q L {e = skip}  m qk _  _  = cm⁺ m (when⁺ (fromT qk))
rejoin-skip q L {e = pin _} m qk _  _  = cm⁺ m (when⁺ (fromT qk))
rejoin-skip q L {e = out _} m qk no _  = ⊥-elim (no refl)
rejoin-skip q L {e = end}   m qk _  ne = ⊥-elim (ne refl)

rejoin-end : ∀ {X : Set} q (L : Tb.Listed X) {k} → (k , end) ∈ rows L → q ≺ k → (k ⊕ [ sub q ] , end) ∈ rows (rejoin q L)
rejoin-end q L {k} m qk =
  cm⁺ m (subst (λ b → (k ⊕ [ sub q ] , end) ∈ (if b then [ k ⊕ [ sub q ] , end ] else [ q ⊕ [ last ] , end ])) (sym (fromT qk)) (here refl))

-- A rejoined end is a hot end, a rejoined value a hot value.
unpin-end : ∀ {X : Set} {e₀ : Ev X} → end ≡ unpin e₀ → e₀ ≡ end
unpin-end {e₀ = end}   refl = refl
unpin-end {e₀ = out _} ()
unpin-end {e₀ = skip}  ()
unpin-end {e₀ = pin _} ()

unpin-out : ∀ {X : Set} {e₀ : Ev X} {x} → out x ≡ unpin e₀ → e₀ ≡ out x
unpin-out {e₀ = out _} refl = refl
unpin-out {e₀ = end}   ()
unpin-out {e₀ = skip}  ()
unpin-out {e₀ = pin _} ()

-- An `of` of one emit's values: its end at the subscription's last, its
-- value, if any, at the first child.
ofv-end : ∀ {Θ} {Nm X : Set} K n (x : InstEmit Nm X) {ρ : All Tb.Listed Θ} q → TR (listC K n (of (valuesOf x)) ρ q) (q ⊕ [ last ]) end
ofv-end K n (instEmit (value a) _) q = _ , refl , there (here refl)
ofv-end K n (instEmit (mark _) _)  q = _ , refl , here refl

ofv-end⁻ : ∀ {Θ} {Nm X : Set} K n (x : InstEmit Nm X) {ρ : All Tb.Listed Θ} q {k} → TR (listC K n (of (valuesOf x)) ρ q) k end → k ≡ q ⊕ [ last ]
ofv-end⁻ K n (instEmit (value a) _) q (_ , refl , here ())
ofv-end⁻ K n (instEmit (value a) _) q (_ , refl , there (here refl)) = refl
ofv-end⁻ K n (instEmit (value a) _) q (_ , refl , there (there ()))
ofv-end⁻ K n (instEmit (mark _) _)  q (_ , refl , here refl) = refl
ofv-end⁻ K n (instEmit (mark _) _)  q (_ , refl , there ())

-- Its rows lie in its subscription's instant.
ofv-inst : ∀ {Θ} {Nm X : Set} K n (x : InstEmit Nm X) {ρ : All Tb.Listed Θ} q {k e} → TR (listC K n (of (valuesOf x)) ρ q) k e → instantOf k ≡ instantOf q
ofv-inst K n (instEmit (value a) _) q (_ , refl , here refl)         = inst-⊕ q [ ix 0 ]
ofv-inst K n (instEmit (value a) _) q (_ , refl , there (here refl)) = inst-⊕ q [ last ]
ofv-inst K n (instEmit (value a) _) q (_ , refl , there (there ()))
ofv-inst K n (instEmit (mark _) _)  q (_ , refl , here refl)         = inst-⊕ q [ last ]
ofv-inst K n (instEmit (mark _) _)  q (_ , refl , there ())

ofv-val : ∀ {Θ} {Nm X : Set} K n (x : InstEmit Nm X) {ρ : All Tb.Listed Θ} q {k b} → TR (listC K n (of (valuesOf x)) ρ q) k (out b)
        → k ≡ q ⊕ [ ix 0 ] × valuesOf x ≡ b ∷ []
ofv-val K n (instEmit (value a) _) q (_ , refl , here refl) = refl , refl
ofv-val K n (instEmit (value a) _) q (_ , refl , there (here ()))
ofv-val K n (instEmit (value a) _) q (_ , refl , there (there ()))
ofv-val K n (instEmit (mark _) _)  q (_ , refl , here ())
ofv-val K n (instEmit (mark _) _)  q (_ , refl , there ())

-- A row matched by an elaborated value is a value it reads.
m-out : ∀ {A : Set} {e : Ev A} {x : IE A} → One valuesOf x → Matches e (out x) → Σ A λ a → e ≡ out a × valuesOf x ≡ a ∷ []
m-out {e = out a} _ mt with proj₁ mt tt
... | (_ , refl , r) = a , refl , r
m-out {e = end}   _  mt with proj₁ mt tt
... | ()
m-out {e = skip}  sh mt = ⊥-elim (proj₂ mt (λ ()) sh)
m-out {e = pin _} sh mt = ⊥-elim (proj₂ mt (λ ()) sh)

-- Of two rows of a flat table, the first before: the first is no prefix
-- of the second, so what lies two labels under it lies before the
-- second.
below-before : ∀ {C : Set} {H s} {X : EmissionSet C} → InvAt H s X → ∀ {q c e e′} → X q e → X c e′ → q ≺ c → ∀ l l′
             → ((q ⊕ [ l ]) ⊕ [ l′ ]) ≺ c
below-before {X = X} I {q} {c} {e′ = e′} x x′ qc l l′ = go (child {q} {c} l qc)
  where
    no-pre : q ⊑ c → ⊥
    no-pre ([] , eq)     = ≺-irrefl {c} (subst (_≺ c) (trans (sym (⊕-identityʳ q)) (sym eq)) qc)
    no-pre (m ∷ ms , eq) = InvAt.flat I x (subst (λ z → X z e′) eq x′)

    go : q ⊑ c ⊎ (q ⊕ [ l ]) ≺ c → ((q ⊕ [ l ]) ⊕ [ l′ ]) ≺ c
    go (inj₁ le) = ⊥-elim (no-pre le)
    go (inj₂ lt) with child {q ⊕ [ l ]} {c} l′ lt
    ... | inj₂ lt′ = lt′
    ... | inj₁ le  = ⊥-elim (no-pre (⊑-trans {q} {q ⊕ [ l ]} {c} ([ l ] , refl) le))

module MergeEach {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ uρ ρι ρ* uρ* env p p* ad ad* public

  module Each (Os : Src) (Ls : Lanes) (Lc : LanesCoh Ls) where
    open Held Os Ls Lc public

    module RO = Rel (Out.rel Os)
    module CO (N : ℕ) = Corr (RO.corr N)

    oM oM* : ℕ → EmissionSet A
    oM  = Cut n s ρ p
    oM* = Cut n eachS ρ*c c₁

    S* : ℕ → EmissionSet (IE A)
    S* = Cut n s* ρ*s sp*

    -- The shared hot, read by `each` at its subscription.
    Hot : ℕ → EmissionSet (IE A)
    Hot = Cut n (connected (there (here refl))) ρ*c c₁

    -- The source's laws, its image's, and the shared hot's as read.
    src-inv : ∀ N → InvAt _ p (oM N)
    src-inv N = tab-at n s uρ (lw env) ad N

    s*-inv : ∀ N → InvAt _ sp* (S* N)
    s*-inv N = tab-at n s* uρ*s Ds adS N

    hot-inv : ∀ N → InvAt _ c₁ (Hot N)
    hot-inv N = tab-at n (connected (there (here refl))) uρ*c Dc ad₁ N

    s*-after : ∀ {N l e} → S* N l e → sp* ≺ l
    s*-after {N} y = world-after (InvAt.world (s*-inv N) y) (InvAt.real (s*-inv N) y)

    c₁-sp : c₁ ≺ sp*
    c₁-sp = part-≺ p* (ix 0 ∷ ix 0 ∷ ix 1 ∷ []) (last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []) refl

    c₁-past : ∀ {N l e} → S* N l e → c₁ ≺ l
    c₁-past y = ≺-trans {c₁} {sp*} c₁-sp (s*-after y)

    -- `each`'s subscription lies in the share's instant.
    ic₁p : instantOf c₁ ≡ instantOf p*
    ic₁p = trans (inst-⊕ c₂ [ ix 1 ]) (trans (inst-⊕ c₃ [ ix 0 ]) (trans (inst-⊕ (p* ⊕ [ ix 0 ]) [ ix 0 ]) (inst-⊕ p* [ ix 0 ])))

    -- The image's end is live.
    end-live : ∀ N {l} → S* N l end → Live (S* N) l
    end-live N {l} y y′ = subst (l ≼_) (end-uniq (s*-inv N) y y′) (≼-refl {l})

    -- Where `each` shows a row of the source's image.
    src-val : ∀ N {l x} → S* N l (out x) → srcAt N l ≡ (l ⊕ [ sub c₁ ]) ⊕ [ ix 0 ]
    src-val N y = if-t (outAt-t y)

    src-not : ∀ N {l e} → S* N l e → (∀ {a} → ¬ e ≡ out a) → srcAt N l ≡ l ⊕ [ sub c₁ ]
    src-not N y ne = if-f (outAt-f (λ y′ → tab-func n s* uρ*s Ds adS y′ y) ne)

    -- A skip of the source is quiet: it lies before every end.
    skip-live : ∀ N {k} → oM N k skip → Live (oM N) k
    skip-live N x xc ck with InvAt.quiet (src-inv N) xc x ck
    ... | (_ , () , _)

    -- An unpinned row's image, the row live and not late, is live: the
    -- image's ends are images of the source's, after it.
    live-img : ∀ N {k e} → oM N k e → Unpinned e → ¬ RO.Late N k → Live (oM N) k → Live (S* N) (RO.φ N k)
    live-img N {k} x un nl lv y* lt with CO.shown← N y* tt
    ... | (c , e′ , refl , xc , unc , nlc , mt) with ends unc mt
    ...   | refl with ≼-split {k} {c} (lv xc)
    ...     | inj₁ kc   = ≺-absurd {RO.φ N k} {RO.φ N c} (CO.mono N x xc un tt nl nlc kc) lt
    ...     | inj₂ refl = ≺-irrefl {RO.φ N k} lt

    -- What a skip puts lies before every end of the image.
    put-live : ∀ N {k l} → oM N k skip → RO.Put N k l → Live (S* N) l
    put-live N {k} {l} x pu y* lt with CO.shown← N y* tt
    ... | (c , e′ , refl , xc , unc , nlc , mt) with ends unc mt
    ...   | refl with ≼-split {k} {c} (skip-live N x xc)
    ...     | inj₁ kc   = CO.put-before N x pu xc tt nlc kc lt
    ...     | inj₂ refl with tab-func n s uρ (lw env) ad x xc
    ...       | ()

    -- `each`'s rows are its join's.
    module EJ = MergeJ Hot (λ x q → Cut n (of (valuesOf x)) ρ*c q)

    ej← : ∀ {N l e} → EJ.Jc N l e → oM* N l e
    ej← {N} j = merge-tr← n (λ x → of (valuesOf x)) (connected (there (here refl))) {ρ*c} uρ*c c₁ {N} j

    ej→ : ∀ {N l e} → oM* N l e → EJ.Jc N l e
    ej→ {N} y = merge-tr→ n (λ x → of (valuesOf x)) (connected (there (here refl))) {ρ*c} uρ*c c₁ {N} y

    hot-row : ∀ {N k e} → (k , e) ∈ rows (rejoin c₁ (sh-tab N)) → Hot N k e
    hot-row m = _ , refl , m

    module SS (N : ℕ) = Share n (λ c → srcLane ρι s c) refl uρ* (lw* env) p* ad* N

    -- The image's rows, listed.
    img-tr : ∀ {N k e} → enter (capprox (3 + N) n s* (den Ds N)) sp* k e → S* N k e
    img-tr {N} x with listC-ok (3 + N) n s* {ρ*s N} (uρ*s N) sp*
    ... | (l , eq , ul) = l , eq , complete (listC-exact (3 + N) n s* (den-ex Ds N) sp* eq ul) x

    img-in : ∀ {N k e} → S* N k e → enter (capprox (3 + N) n s* (den Ds N)) sp* k e
    img-in {N} y = tr-in (3 + N) n s* {ρ*s N} (den-ex Ds N) (uρ*s N) sp* y

    ----------------------------------------------------------------------
    -- THE SHARED HOT: the image's live rows, and its ends the image's.
    opaque
      unfolding sh-tab tt-tab uρ*s ttD

      shE : ∀ N → Exact (shL N) (enter (capprox (3 + N) n shared (den Ds N)) shp)
      shE N = listC-exact (3 + N) n shared (den-ex Ds N) shp (shL-eq N) (proj₂ (proj₂ (listC-ok (3 + N) n shared {ρ*s N} (uρ*s N) shp)))

      sh-inv : ∀ N → InvAt (Hots (den Ds N)) shp (TR (listC (3 + N) n shared (ρ*s N) shp))
      sh-inv N = tab-at n shared uρ*s Ds (admits-step Ds ad₄) N

      -- An end of the share lies at or after the image's.
      sh-ends : ∀ {N c} → (c , end) ∈ rows (shL N) → Σ Pos λ c₀ → S* N c₀ end × c₀ ≼ c
      sh-ends {N} cm with SS.share-end⁻ N (sound (shE N) cm)
      ... | (c₀ , xe , _ , le) = c₀ , img-tr xe , le

      -- A live row of the image, not its end, the shared hot keeps.
      sh-row : ∀ {N k e} → S* N k e → Work e → Live (S* N) k → (k , e) ∈ rows (sh-tab N)
      sh-row {N} {k} y w lv =
        proper-in (rows (shL N)) (complete (shE N) (SS.share-row N (img-in y) (s*-after y) w))
          (λ {c} cm → ≼-trans {k} {proj₁ (sh-ends {N} {c} cm)} {c} (lv (proj₁ (proj₂ (sh-ends {N} {c} cm)))) (proj₂ (proj₂ (sh-ends {N} {c} cm))))

      -- The image's end the shared hot keeps.
      sh-end : ∀ {N l} → S* N l end → (l , end) ∈ rows (sh-tab N)
      sh-end {N} {l} y =
        proper-in (rows (shL N)) (complete (shE N) (SS.ShareEnd.share-end N (img-in y) (s*-after y)))
          (λ {c} cm → ≼-trans {l} {proj₁ (sh-ends {N} {c} cm)} {c}
                    (subst (l ≼_) (end-uniq (s*-inv N) y (proj₁ (proj₂ (sh-ends {N} {c} cm)))) (≼-refl {l})) (proj₂ (proj₂ (sh-ends {N} {c} cm))))

      sh-kept : ∀ {N r} → r ∈ rows (sh-tab N) → r ∈ rows (shL N)
      sh-kept {N} m = proper⊆ (Tb.ends (rows (shL N))) (rows (shL N)) m

      -- An end the shared hot keeps is the image's.
      sh-end⁻ : ∀ {N h} → (h , end) ∈ rows (sh-tab N) → S* N h end
      sh-end⁻ {N} {h} hm with SS.share-end⁻ N (sound (shE N) (sh-kept hm))
      ... | (c₀ , xe , lx , _) =
        subst (λ z → S* N z end)
          (end-uniq (sh-inv N) (shL N , shL-eq N , complete (shE N) (SS.ShareEnd.share-end N xe lx)) (shL N , shL-eq N , sh-kept hm))
          (img-tr xe)

      -- An end the shared hot keeps lies past `each`'s subscription.
      sh-end-past : ∀ {N h} → (h , end) ∈ rows (sh-tab N) → c₁ ≺ h
      sh-end-past {N} {h} hm with sh-ends (sh-kept hm)
      ... | (c₀ , y₀ , le) = ≺-≼-≺ {c₁} {c₀} {h} (c₁-past y₀) le

      -- A value the shared hot keeps is the image's.
      sh-val⁻ : ∀ {N h x} → (h , out x) ∈ rows (sh-tab N) → S* N h (out x)
      sh-val⁻ {N} hm = img-tr (SS.share-val⁻ N (sound (shE N) (sh-kept hm)))

      -- A row the shared hot keeps lies at or before the image's end.
      sh-live : ∀ {N h e} → (h , e) ∈ rows (sh-tab N) → Live (S* N) h
      sh-live {N} hm y = properAt-le (Tb.ends (rows (shL N))) (rows (shL N)) hm (ends⁺ (sh-kept (sh-end y)))

      -- A row the shared hot keeps, but its end, is in `each`'s instant
      -- or a live row's of the image.
      sh-work⁻ : ∀ {N h e} → (h , e) ∈ rows (sh-tab N) → Work e
               → instantOf h ≡ instantOf c₁ ⊎ Σ Pos λ l → Σ (Ev (IE A)) λ e′ → S* N l e′ × Live (S* N) l × instantOf l ≡ instantOf h
      sh-work⁻ {N} hm w with SS.share-work⁻ N (sound (shE N) (sh-kept hm)) w
      ... | inj₁ ih = inj₁ (trans ih (sym ic₁p))
      ... | inj₂ (_ , _ , r , _ , _ , inj₁ (refl , refl)) = inj₂ (_ , _ , img-tr r , sh-live hm , refl)
      ... | inj₂ (c₀ , _ , r , _ , ie , inj₂ refl)       = inj₂ (c₀ , end , img-tr r , end-live N (img-tr r) , ie)

    ----------------------------------------------------------------------
    -- `each` SHOWS THE IMAGE.

    -- A live row of the image, not its end, is a skip of `each`: a value
    -- by its marker.
    each-skip : ∀ N {l e′} → S* N l e′ → ¬ e′ ≡ end → Live (S* N) l → oM* N (srcAt N l) skip
    each-skip N {l} {out x} y _ lv =
      subst (λ z → oM* N z skip) (sym (src-val N y))
        (ej← (Joining.val (hot-row (rejoin-in c₁ (sh-tab N) (sh-row y tt lv) (c₁-past y)))))
    each-skip N {l} {skip} y _ lv =
      subst (λ z → oM* N z skip) (sym (src-not N y (λ ())))
        (ej← (Joining.step (hot-row (rejoin-skip c₁ (sh-tab N) (sh-row y tt lv) (c₁-past y) (λ ()) (λ ())))))
    each-skip N {l} {pin r} y _ lv =
      subst (λ z → oM* N z skip) (sym (src-not N y (λ ())))
        (ej← (Joining.step (hot-row (rejoin-skip c₁ (sh-tab N) (sh-row y tt lv) (c₁-past y) (λ ()) (λ ())))))
    each-skip N {e′ = end} y ne _ = ⊥-elim (ne refl)

    -- A lane of `each` ends at its subscription's last, before any later
    -- row of the shared hot.
    lane-ended : ∀ N {q x c e} → Hot N q (out x) → Hot N c e → q ≺ c
               → Σ Pos λ c₀ → (Cut n (of (valuesOf x)) ρ*c (q ⊕ [ ix 1 ]) N c₀ end × (q ⊕ [ ix 1 ]) ≺ c₀) × c₀ ≼ c
    lane-ended N {q} {x} xo xc qc =
      (q ⊕ [ ix 1 ]) ⊕ [ last ] , (ofv-end (3 + N) n x {ρ*c N} (q ⊕ [ ix 1 ]) , ≺-ext (q ⊕ [ ix 1 ]) [])
      , ≺→≼ {(q ⊕ [ ix 1 ]) ⊕ [ last ]} (below-before (hot-inv N) xo xc qc (ix 1) last)

    -- The image's end is `each`'s, every lane ended by it.
    each-end : ∀ N {l} → S* N l end → oM* N (srcAt N l) end
    each-end N {l} y =
      subst (λ z → oM* N z end) (sym (src-not N y (λ ())))
        (ej← (Joining.oend xc ((_ , xc , ≼-refl {l ⊕ [ sub c₁ ]}) , λ xo _ qc _ → lane-ended N xo xc qc)))
      where
        xc : Hot N (l ⊕ [ sub c₁ ]) end
        xc = hot-row (rejoin-end c₁ (sh-tab N) (sh-end y) (c₁-past y))

    ----------------------------------------------------------------------
    -- `each` SHOWS NOTHING ELSE.

    -- A value of the shared hot lies before its end.
    val-before : ∀ N {q x c} → Hot N q (out x) → Hot N c end → q ≺ c
    val-before N {q} {x} {c} xo xc = go (≼-or-≻ c q)
      where
        no : c ≺ q ⊎ c ≡ q → ⊥
        no (inj₁ lt) with InvAt.quiet (hot-inv N) xc xo lt
        ... | (_ , () , _)
        no (inj₂ eq) with InvAt.func (hot-inv N) xo (subst (λ z → Hot N z end) eq xc)
        ... | ()

        go : c ≼ q ⊎ q ≺ c → q ≺ c
        go (inj₂ lt) = lt
        go (inj₁ cq) = ⊥-elim (no (≼-split {c} {q} cq))

    -- No lane of `each` ends it: the shared hot ends after.
    lend-no : ∀ N {q x c} → Hot N q (out x) → Cut n (of (valuesOf x)) ρ*c (q ⊕ [ ix 1 ]) N c end → EJ.J.Done N c → ⊥
    lend-no N {q} {x} xo y ((c₀ , x₀ , le) , _) with ofv-end⁻ (3 + N) n x {ρ*c N} (q ⊕ [ ix 1 ]) y
    ... | refl = ≺-irrefl {(q ⊕ [ ix 1 ]) ⊕ [ last ]}
                   (≺-≼-≺ {(q ⊕ [ ix 1 ]) ⊕ [ last ]} {c₀} (below-before (hot-inv N) xo x₀ (val-before N xo x₀) (ix 1) last) le)

    -- An end the shared hot keeps is the image of a source end.
    hot-end : ∀ N {h} → (h , end) ∈ rows (sh-tab N) → Σ Pos λ c → oM N c end × h ⊕ [ sub c₁ ] ≡ srcφ N c
    hot-end N {h} hm with CO.shown← N (sh-end⁻ hm) tt
    ... | (c , e , refl , xc , un , nl , mt) with ends un mt
    ...   | refl = c , xc , sym (src-not N (sh-end⁻ hm) (λ ()))

    end-row : ∀ N {l} → RjRow c₁ (sh-tab N) l end → Σ Pos λ c → oM N c end × l ≡ srcφ N c
    end-row N (inj₁ (h , e₀ , hm , _ , refl , ee)) = hot-end N (subst (λ e → (h , e) ∈ rows (sh-tab N)) (unpin-end ee) hm)
    end-row N (inj₂ (h , hm , nch , _ , _))         = ⊥-elim (nch (sh-end-past hm))

    end-j : ∀ N {l} → EJ.Jc N l end → Σ Pos λ c → oM N c end × l ≡ srcφ N c
    end-j N (Joining.oend (_ , refl , m) _)   = end-row N (rejoin-inv c₁ (sh-tab N) m)
    end-j N (Joining.lend xo _ (y , _) _ _ d) = ⊥-elim (lend-no N xo y d)
    end-j N (Joining.lane _ _ _ _ ())
    end-j N (Joining.run () _)
    end-j N (Joining.rend () _ _)

    -- `each`'s end is the image of a source end.
    each-end← : ∀ N {l} → oM* N l end → Σ Pos λ c → oM N c end × l ≡ srcφ N c
    each-end← N y = end-j N (ej→ y)

    -- A value of `each` is a source value's elaborated value.
    val-hot : ∀ N {h x a*} → (h , out x) ∈ rows (sh-tab N) → valuesOf x ≡ a* ∷ []
            → Σ Pos λ q → Σ A λ a → oM N q (out a) × h ≡ RO.φ N q
    val-hot N {a* = a*} hm vx with CO.shown← N (sh-val⁻ hm) (a* , vx)
    ... | (k , e , refl , xk , un , nl , mt) with m-out (a* , vx) mt
    ...   | (a , refl , _) = k , a , xk , refl

    val-row : ∀ N {q x q* a*} → RjRow c₁ (sh-tab N) q (out x) → q* ≡ (q ⊕ [ ix 1 ]) ⊕ [ ix 0 ] → valuesOf x ≡ a* ∷ []
            → Σ Pos λ q₀ → Σ A λ a → oM N q₀ (out a) × q* ≡ val* N q₀
    val-row N (inj₁ (h , e₀ , hm , _ , refl , ee)) refl vx with val-hot N (subst (λ e → (h , e) ∈ rows (sh-tab N)) (unpin-out ee) hm) vx
    ... | (k , a , xk , refl) = k , a , xk , refl
    val-row N (inj₂ (_ , _ , _ , _ , ())) _ _

    val-j : ∀ N {q* a*} → EJ.Jc N q* (out a*) → Σ Pos λ q → Σ A λ a → oM N q (out a) × q* ≡ val* N q
    val-j N (Joining.lane {q = q} {a = x} (_ , refl , m) _ (y , _) _ _) =
      val-row N (rejoin-inv c₁ (sh-tab N) m) (proj₁ (ofv-val (3 + N) n x {ρ*c N} (q ⊕ [ ix 1 ]) y)) (proj₂ (ofv-val (3 + N) n x {ρ*c N} (q ⊕ [ ix 1 ]) y))
    val-j N (Joining.run () _)

    mg-val← : ∀ N {q* a*} → oM* N q* (out a*) → Σ Pos λ q → Σ A λ a → oM N q (out a) × q* ≡ val* N q
    mg-val← N y = val-j N (ej→ y)

    ----------------------------------------------------------------------
    -- WHERE `each`'S ROWS LIE: in its subscription's instant, or in a
    -- live row's of the image.
    EachAt : ℕ → Instant → Set
    EachAt N i = i ≡ instantOf c₁ ⊎ Σ Pos λ l → Σ (Ev (IE A)) λ e′ → S* N l e′ × Live (S* N) l × instantOf l ≡ i

    hot-at : ∀ N {q e i} → Hot N q e → instantOf q ≡ i → EachAt N i
    hot-at N (_ , refl , qm) ie = rj (rejoin-inv c₁ (sh-tab N) qm) ie
      where
        work : ∀ {h e₀ i} → (h , e₀) ∈ rows (sh-tab N) → Work e₀ → instantOf h ≡ i → EachAt N i
        work hm w ie with sh-work⁻ hm w
        ... | inj₁ ih                    = inj₁ (trans (sym ie) ih)
        ... | inj₂ (l , e′ , y , lv , il) = inj₂ (l , e′ , y , lv , trans il ie)

        sh : ∀ {h e₀ i} → (h , e₀) ∈ rows (sh-tab N) → instantOf h ≡ i → EachAt N i
        sh {e₀ = end}   hm ie = inj₂ (_ , end , sh-end⁻ hm , end-live N (sh-end⁻ hm) , ie)
        sh {e₀ = out _} hm ie = work hm tt ie
        sh {e₀ = skip}  hm ie = work hm tt ie
        sh {e₀ = pin _} hm ie = work hm tt ie

        rj : ∀ {q e i} → RjRow c₁ (sh-tab N) q e → instantOf q ≡ i → EachAt N i
        rj (inj₁ (h , _ , hm , _ , refl , _)) ie = sh hm (trans (sym (inst-⊕ h [ sub c₁ ])) ie)
        rj (inj₂ (_ , _ , _ , refl , _))      ie = inj₁ (trans (sym ie) (inst-⊕ c₁ [ last ]))

    img-each-at : ∀ N {m e} → oM* N m e → EachAt N (instantOf m)
    img-each-at N y = ej-at (ej→ y)
      where
        lane-i : ∀ q x {k e} → Cut n (of (valuesOf x)) ρ*c (q ⊕ [ ix 1 ]) N k e → instantOf q ≡ instantOf k
        lane-i q x y′ = sym (trans (ofv-inst (3 + N) n x {ρ*c N} (q ⊕ [ ix 1 ]) y′) (inst-⊕ q [ ix 1 ]))

        ej-at : ∀ {m e} → EJ.Jc N m e → EachAt N (instantOf m)
        ej-at (Joining.val {q = q} xq)                            = hot-at N xq (sym (inst-⊕ q [ ix 0 ]))
        ej-at (Joining.step xq)                                   = hot-at N xq refl
        ej-at (Joining.opin xq)                                   = hot-at N xq refl
        ej-at (Joining.oend xc _)                                 = hot-at N xc refl
        ej-at (Joining.opass xc _)                                = hot-at N xc refl
        ej-at (Joining.lane {q = q} {a = x} xq _ (y′ , _) _ _)    = hot-at N xq (lane-i q x y′)
        ej-at (Joining.lend {q = q} {a = x} xq _ (y′ , _) _ _ _)  = hot-at N xq (lane-i q x y′)
        ej-at (Joining.lpass {q = q} {a = x} xq _ (y′ , _) _ _ _) = hot-at N xq (lane-i q x y′)
        ej-at (Joining.hand _ _ _ _ ())
        ej-at (Joining.left {q = q} {a = x} xq _ (y′ , _) _ _)    = hot-at N xq (lane-i q x y′)
        ej-at (Joining.run () _)
        ej-at (Joining.rend () _ _)
        ej-at (Joining.rpass () _ _)
        ej-at (Joining.rhand () _)
