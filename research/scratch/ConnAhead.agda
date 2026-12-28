{-# OPTIONS --safe --guardedness #-}

-- A CONNECT DOES NOT HAND `Ahead` ON (`refuted`).  Its source and its body
-- each satisfy all of `scratch.Target.Hangs` over a real `Rel`, and a
-- settled body row's image is past a hang of the elaborated source.
--
-- The source shows its end at tick five and nothing before; its
-- elaboration hangs in the subscribe burst.  The body ends at tick one.
-- The source has no row before its own hang, so nothing it says of its
-- rows can put that hang too early: `ahead` holds of it for want of a row,
-- and the hang it lists a skip at is in the subscription's instant, where
-- `Corr.place` admits any.  The body's row is what the hang is early for,
-- and the body knows nothing of the source's hangs.
--
-- Every image is the row's own position, so no fact ordering one part's
-- rows against another's rows is broken either; and each part keeps
-- today's `Rel.bcorr`, the source's two hangs being partners where no own
-- row lies between them.  What excludes it is what `RestAt.bcorr-env`
-- carries beside the pairs: that partners are cut alike by the rest of the
-- program.
--
-- DEAD ROUTE: a connect's `Ahead` from its parts' own facts, by
-- `scratch.Bridge` at an asynchronous hang and the connect's layout at a
-- synchronous one.  The layout orders rows, and a hang in the burst is
-- ordered against another part's rows by no row of its own.
module scratch.ConnAhead where

open import Data.Bool using (T; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; zero; suc; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; frame; cascade; _∙_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; skip; end; pin; Unpinned; EmissionSet; _≺_; _≼_; module Connecting)
open import denotation.Laws.Modulus using (⟨_⟩; ≺-irrefl; ≼-≺-≺; ≼-refl)
open import denotation.Laws.Worlds using (⊑-refl)
import quickcheck.Tabled as Tb
open import simultaneous.Horizon using (Tag; free; held; module Cuts; module ConnBd; const-bounded)
open import simultaneous.HorizonCorr using (none-corr; module Inter; Own; OwnPut)
open import simultaneous.Readings using (instantOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Side; Corr; Rel; Every)
open import simultaneous.TableKit using (TR; M; m-ee)
open import scratch.NextRow using (Next)
open import scratch.Target using (Hangs)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

------------------------------------------------------------------------
-- The positions: the connect at the root, its body under its first label,
-- its source under its second

r t : Pos
r = root ⊕ [ ix 1 ]
t = root ⊕ [ ix 0 ]

-- In the source's burst; the body's timer, at tick one; the source's, at
-- tick five.
burst one five : Pos
burst = r ⊕ [ ix 0 ]
one   = cascade 1 t (ix 0) ∙ []
five  = cascade 5 r (ix 0) ∙ []

Same : ℕ → Pos → Pos
Same _ k = k

No₂ : ℕ → Pos → Pos → Set
No₂ _ _ _ = ⊥

No₁ : ℕ → Pos → Set
No₁ _ _ = ⊥

None : ℕ → Pos → Tag → Set
None _ _ _ = ⊥

-- A cut listing one end, elaborated to that end and skips in the
-- subscription's instant.
one-end : ∀ {s h} {L : List (Tb.Row (IE ⊤))} → (h , end) ∈ L
        → (∀ {y e} → (y , e) ∈ L → (y ≡ h × e ≡ end) ⊎ (instantOf y ≡ instantOf s × e ≡ skip))
        → Corr {⊤} s s (Same 0) (No₂ 0) (No₁ 0) (No₁ 0) (TR (just ([ h , end ] Tb.⊣ false))) (TR (just (L Tb.⊣ false)))
one-end {s} {h} {L} m only = record
  { row→ = λ { (_ , refl , here refl) _ → inj₁ ((end , (_ , refl , m) , m-ee) , λ ()) }
  ; late-put = λ ()
  ; pin→ = λ { (_ , refl , here ()) ; (_ , refl , there ()) }
  ; put-before = λ _ ()
  ; pin-before = λ _ ()
  ; shown← = λ { (_ , refl , y) sh → shown (only y) sh }
  ; place = λ { (_ , refl , y) _ → inj₁ (place (only y)) }
  ; mono = λ { (_ , refl , here refl) (_ , refl , here refl) _ _ _ _ lt → ⊥-elim (≺-irrefl {h} lt) }
  ; inst = λ _ _ _ _ _ _ → mk⇔ (λ eq → eq) (λ eq → eq)
  ; home = λ _ _ _ → mk⇔ (λ eq → eq) (λ eq → eq)
  }
  where
    open import simultaneous.Attribution using (Shown; One)
    open import simultaneous.InstEmit using (valuesOf)

    Row : EmissionSet ⊤
    Row = TR (just ([ h , end ] Tb.⊣ false))

    shown : ∀ {l e′} → (l ≡ h × e′ ≡ end) ⊎ (instantOf l ≡ instantOf s × e′ ≡ skip) → Shown (One valuesOf) e′
          → Σ Pos λ k → Σ (Ev ⊤) λ e → l ≡ k × Row k e × Unpinned e × ¬ ⊥ × M e e′
    shown (inj₁ (refl , refl)) _ = h , end , refl , (_ , refl , here refl) , tt , (λ ()) , m-ee
    shown (inj₂ (_ , refl)) ()

    place : ∀ {y e} → (y ≡ h × e ≡ end) ⊎ (instantOf y ≡ instantOf s × e ≡ skip)
          → instantOf y ≡ instantOf s ⊎ Σ Pos λ k → Σ (Ev ⊤) λ e₀ → Row k e₀ × Unpinned e₀ × ¬ ⊥
              × (Σ (Ev (IE ⊤)) λ e′ → TR (just (L Tb.⊣ false)) k e′ × M e₀ e′) × (k ≼ y ⊎ (∀ {k′ e′} → Row k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′)) × instantOf k ≡ instantOf y
    place (inj₁ (refl , refl)) = inj₂ (h , end , (_ , refl , here refl) , tt , (λ ()) , (end , (_ , refl , m) , m-ee) , inj₁ (≼-refl {h}) , refl)
    place (inj₂ (eq , _)) = inj₁ eq

-- A cut listing nothing, elaborated to nothing.
empty : ∀ {s} {b} → Corr {⊤} s s (Same 0) (No₂ 0) (No₁ 0) (No₁ 0) (TR (just ([] Tb.⊣ b))) (TR (just ([] Tb.⊣ b)))
empty = record
  { row→ = λ { (_ , refl , ()) } ; late-put = λ () ; pin→ = λ { (_ , refl , ()) } ; put-before = λ _ () ; pin-before = λ _ ()
  ; shown← = λ { (_ , refl , ()) } ; place = λ { (_ , refl , ()) } ; mono = λ { (_ , refl , ()) } ; inst = λ { (_ , refl , ()) } ; home = λ { (_ , refl , ()) } }

------------------------------------------------------------------------
-- The body: an end at tick one, at every cut on both sides

Pβ : ℕ → Maybe (Tb.Listed ⊤)
Pβ _ = just ([ one , end ] Tb.⊣ false)

Qβ : ℕ → Maybe (Tb.Listed (IE ⊤))
Qβ _ = just ([ one , end ] Tb.⊣ false)

side-one : ∀ {X : Set} → Side {X} (λ _ → just ([ one , end ] Tb.⊣ false)) None t
side-one = record
  { bounded = const-bounded _
  ; func = λ { (_ , refl , here refl) (_ , refl , here refl) → refl }
  ; flat = λ { (_ , refl , here refl) (_ , refl , here ()) ; (_ , refl , here refl) (_ , refl , there ()) }
  ; pin-in = λ { (_ , refl , here ()) ; (_ , refl , there ()) }
  ; got = λ _ → _ , refl
  ; after = λ { (_ , refl , here refl) → λ () }
  ; pin-after = λ { (_ , refl , here ()) ; (_ , refl , there ()) } }

Rβ : Rel {⊤} Every Pβ Qβ None None t t
Rβ = record
  { φ = Same ; Put = No₂ ; Late = No₁ ; Hd = No₁ ; side = side-one ; side* = side-one
  ; corr = λ _ → one-end {t} {one} (here refl) (λ { (here refl) → inj₁ (refl , refl) })
  ; bcorr = λ _ → none-corr
  ; stable = record { pull = λ _ x _ _ _ → x , (λ ()) , refl ; put-pull = λ _ _ () ; pin-pull = λ _ _ () }
  ; after-φ = λ { (_ , refl , here refl) _ _ → λ () } }

Hβ : Hangs Rβ
Hβ = record
  { next = λ _ () ; next* = λ _ () ; off-row = λ () ; off-pin = λ ()
  ; xflat = λ {N} {N′} x y → Side.flat (side-one {⊤}) {N} x y ; xgap = λ ()
  ; put-same = λ _ _ () ; put-after = λ _ _ ()
  ; ahead = λ _ () ; ahead-put = λ () ; skip-back = λ _ _ _ () ; none = λ _ () }

------------------------------------------------------------------------
-- The source: an end at tick five, where the shallowest cut hangs; its
-- elaboration's hangs in the burst, a deeper cut showing a skip there

Pσ : ℕ → Maybe (Tb.Listed ⊤)
Pσ zero    = just ([] Tb.⊣ true)
Pσ (suc _) = just ([ five , end ] Tb.⊣ false)

Qσ : ℕ → Maybe (Tb.Listed (IE ⊤))
Qσ zero    = just ([] Tb.⊣ true)
Qσ (suc _) = just (((burst , skip) ∷ (five , end) ∷ []) Tb.⊣ false)

-- The shallowest cut hangs at a position, and no deeper one does.
First : Pos → ℕ → Pos → Tag → Set
First z zero    b g = b ≡ z × g ≡ free
First z (suc _) _ _ = ⊥

-- Bounded, where every row the deeper cuts list is past the hang, and no
-- row is a pin.
first-bounded : ∀ {X : Set} {z} {L : List (Tb.Row X)} (c : ℕ → Maybe (Tb.Listed X)) → c 0 ≡ just ([] Tb.⊣ true) → (∀ n → c (suc n) ≡ just (L Tb.⊣ false))
              → (∀ {y e} → (y , e) ∈ L → z ≼ y) → (∀ {y q} → ¬ (y , pin q) ∈ L) → Cuts.Bounded (λ N → TR (c N)) (First z)
first-bounded {X} {z} {L} c c₀ c₁ past np = record
  { gap = λ {N} → gap {N} ; held-in = λ {N} → hin {N} ; held-under = λ {N} → hun {N}
  ; fwd = λ {N} {k} cl {N′} le → ⟨ (λ {y} {e} yk → to {N} {N′} {k} cl le {y} {e} yk , from {N} {N′} {k} cl le {y} {e} yk) ⟩
  ; fwd-pin = λ {N} _ _ {N′} _ _ → (λ y → ⊥-elim (no-pin N y)) , (λ y → ⊥-elim (no-pin N′ y)) }
  where
    open import denotation.Laws.Worlds using (_⊑_)

    none₀ : ∀ {y e} → ¬ TR (c 0) y e
    none₀ x rewrite c₀ with x
    ... | _ , refl , ()

    row₁ : ∀ n {y e} → TR (c (suc n)) y e → (y , e) ∈ L
    row₁ n x rewrite c₁ n with x
    ... | _ , refl , m = m

    up₁ : ∀ n {y e} → (y , e) ∈ L → TR (c (suc n)) y e
    up₁ n m rewrite c₁ n = _ , refl , m

    gap : ∀ {N b g y e} → First z N b g → TR (c N) y e → ¬ y ⊑ b
    gap {zero} _ x = ⊥-elim (none₀ x)

    hin : ∀ {N b q} → First z N b (held q) → q ≺ b
    hin {zero} (_ , ())

    hun : ∀ {N b q} → First z N b (held q) → q ⊑ b
    hun {zero} (_ , ())

    no-pin : ∀ N {y q} → TR (c N) y (pin q) → ⊥
    no-pin zero    x = none₀ x
    no-pin (suc n) x = np (row₁ n x)

    to : ∀ {N N′ k} → Cuts.Clear (λ M → TR (c M)) (First z) N k → N ≤ N′ → ∀ {y e} → y ≼ k → TR (c N) y e → TR (c N′) y e
    to {zero}          _ _ _ x = ⊥-elim (none₀ x)
    to {suc n} {suc m} _ _ _ x = up₁ m (row₁ n x)

    from : ∀ {N N′ k} → Cuts.Clear (λ M → TR (c M)) (First z) N k → N ≤ N′ → ∀ {y e} → y ≼ k → TR (c N′) y e → TR (c N) y e
    from {zero}  {zero}      _  _ _      x = x
    from {zero}  {suc m} {k} cl _ {y} yk x = ⊥-elim (past (row₁ m x) (≼-≺-≺ {y} {k} {z} yk (cl (refl , refl))))
    from {suc n} {suc m}     _  _ _      x = up₁ n (row₁ m x)

side-σ : Side Pσ (First five) r
side-σ = record
  { bounded = first-bounded {L = [ five , end ]} Pσ refl (λ _ → refl) (λ { (here refl) → λ () }) (λ { (here ()) ; (there ()) })
  ; func = λ { {zero} (_ , refl , ()) ; {suc _} (_ , refl , here refl) (_ , refl , here refl) → refl }
  ; flat = λ { {zero} (_ , refl , ()) ; {suc _} (_ , refl , here refl) (_ , refl , here ()) ; {suc _} (_ , refl , here refl) (_ , refl , there ()) }
  ; pin-in = λ { {zero} (_ , refl , ()) ; {suc _} (_ , refl , here ()) ; {suc _} (_ , refl , there ()) }
  ; got = λ { zero → _ , refl ; (suc _) → _ , refl }
  ; after = λ { {zero} (_ , refl , ()) ; {suc _} (_ , refl , here refl) → λ () }
  ; pin-after = λ { {zero} (_ , refl , ()) ; {suc _} (_ , refl , here ()) ; {suc _} (_ , refl , there ()) } }

side-σ* : Side Qσ (First burst) r
side-σ* = record
  { bounded = first-bounded {L = (burst , skip) ∷ (five , end) ∷ []} Qσ refl (λ _ → refl) (λ { (here refl) → λ () ; (there (here refl)) → λ () })
                (λ { (here ()) ; (there (here ())) ; (there (there ())) })
  ; func = λ { {zero} (_ , refl , ()) ; {suc _} (_ , refl , here refl) (_ , refl , here refl) → refl ; {suc _} (_ , refl , here refl) (_ , refl , there (here ()))
             ; {suc _} (_ , refl , there (here refl)) (_ , refl , here ()) ; {suc _} (_ , refl , there (here refl)) (_ , refl , there (here refl)) → refl }
  ; flat = λ { {zero} (_ , refl , ())
             ; {suc _} (_ , refl , here refl) (_ , refl , here ()) ; {suc _} (_ , refl , here refl) (_ , refl , there (here ()))
             ; {suc _} (_ , refl , there (here refl)) (_ , refl , here ()) ; {suc _} (_ , refl , there (here refl)) (_ , refl , there (here ())) }
  ; pin-in = λ { {zero} (_ , refl , ()) ; {suc _} (_ , refl , here ()) ; {suc _} (_ , refl , there (here ())) ; {suc _} (_ , refl , there (there ())) }
  ; got = λ { zero → _ , refl ; (suc _) → _ , refl }
  ; after = λ { {zero} (_ , refl , ()) ; {suc _} (_ , refl , here refl) → λ () ; {suc _} (_ , refl , there (here refl)) → λ () }
  ; pin-after = λ { {zero} (_ , refl , ()) ; {suc _} (_ , refl , here ()) ; {suc _} (_ , refl , there (here ())) ; {suc _} (_ , refl , there (there ())) } }

-- No row the shallowest cut lists lies between the two hangs: it lists none.
bcorr-σ : ∀ N → Inter.BCorr (Own (TR (Pσ N)) (No₁ N)) (Same N) (OwnPut (TR (Pσ N)) (No₂ N)) (First five N) (First burst N)
bcorr-σ zero = record
  { to   = λ { (refl , refl) → burst , free , (refl , refl) , (λ { (_ , (_ , refl , ()) , _) }) , ((λ { (_ , ()) }) , (λ { (_ , ()) })) , Inter.plain-free }
  ; from = λ { (refl , refl) → five , free , (refl , refl) , (λ { (_ , (_ , refl , ()) , _) }) , ((λ { (_ , ()) }) , (λ { (_ , ()) })) , Inter.elab-free } }
bcorr-σ (suc _) = record { to = λ () ; from = λ () }

Rσ : Rel {⊤} Every Pσ Qσ (First five) (First burst) r r
Rσ = record
  { φ = Same ; Put = No₂ ; Late = No₁ ; Hd = No₁ ; side = side-σ ; side* = side-σ*
  ; corr = λ { zero → empty ; (suc _) → one-end {r} {five} (there (here refl)) (λ { (here refl) → inj₂ (refl , refl) ; (there (here refl)) → inj₁ (refl , refl) }) }
  ; bcorr = λ N → bcorr-σ N
  ; stable = record { pull = pull ; put-pull = λ _ _ () ; pin-pull = λ _ _ () }
  ; after-φ = λ { {zero} (_ , refl , ()) ; {suc _} (_ , refl , here refl) _ _ → λ () } }
  where
    pull : ∀ {N N′ k e} → N ≤ N′ → TR (Pσ N′) k e → Unpinned e → ¬ ⊥ → Cuts.Clear (λ M → TR (Qσ M)) (First burst) N k → TR (Pσ N) k e × ¬ ⊥ × k ≡ k
    pull {zero}  {zero}  _ x _ _ _ = x , (λ ()) , refl
    pull {zero}  {suc _} _ (_ , refl , here refl) _ _ cl = ⊥-elim (cl (refl , refl))
    pull {suc _} {suc _} _ x _ _ _ = x , (λ ()) , refl

Hσ : Hangs Rσ
Hσ = record
  { next  = λ { {zero} {suc _} _ (refl , refl) → five , end , ((_ , refl , here refl) , λ { (_ , refl , ()) }) , inj₁ (⊑-refl five) }
  ; next* = λ { {zero} {suc _} _ (refl , refl) → burst , skip , ((_ , refl , here refl) , λ { (_ , refl , ()) }) , inj₁ (⊑-refl burst) }
  ; off-row = λ { {zero} _ (_ , refl , ()) }
  ; off-pin = λ { {N′ = zero} _ (_ , refl , ()) ; {N′ = suc _} _ (_ , refl , here ()) ; {N′ = suc _} _ (_ , refl , there ()) }
  ; xflat = λ { {zero} (_ , refl , ()) ; {suc _} {zero} _ (_ , refl , ()) ; {suc _} {suc _} (_ , refl , here refl) (_ , refl , here ()) ; {suc _} {suc _} (_ , refl , here refl) (_ , refl , there ()) }
  ; xgap = λ { {zero} {zero} _ (_ , refl , ()) ; {zero} {suc _} (refl , _) (_ , refl , here refl) () }
  ; put-same = λ _ _ () ; put-after = λ _ _ ()
  ; ahead = λ { {zero} _ _ (_ , refl , ()) }
  ; ahead-put = λ _ _ ()
  ; skip-back = λ { {zero} (_ , refl , ()) ; {suc _} (_ , refl , here ()) ; {suc _} (_ , refl , there ()) }
  ; none = λ { {zero} no _ → no (refl , refl) ; {suc _} _ () } }

------------------------------------------------------------------------
-- The connect of the two

module P = ConnBd root (λ N → TR (Pσ N)) (λ N → TR (Pβ N)) (First five) None
module E = ConnBd root (λ N → TR (Qσ N)) (λ N → TR (Qβ N)) (First burst) None

-- The body's end is before every hang of the plain connect.
settled : Cuts.Clear P.Cc P.CBd 0 one
settled (P.bodyB ())
settled (P.burstB (refl , _) _)  = tt
settled (P.echoB (refl , _) _ _) = tt
settled (P.keptB (_ , ()) _ _)

-- AND YET the elaborated connect hangs before it: what a connect would
-- hand on, of the body's rows and at one cut only, fails.
refuted : ¬ (∀ {k e b g} → P.Cc 0 k e → TR (Pβ 0) k e → Cuts.Clear P.Cc P.CBd 0 k → E.CBd 0 b g → Rel.φ Rβ 0 k ≺ b)
refuted ahead = ahead {one} (Connecting.body x) x settled (E.burstB (refl , refl) tt)
  where
    x : TR (Pβ 0) one end
    x = _ , refl , here refl
