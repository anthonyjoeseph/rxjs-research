{-# OPTIONS --safe --guardedness #-}

-- A CORRESPONDENCE SURVIVES ITS ELABORATED RUN GROWING (`corr-grow`): a
-- context around the elaborated run that keeps every row where it was
-- and adds only hidden rows, each placed, corresponds to the plain run as the
-- run did, along the same map, puts and late rows.  A connect is such a
-- context around its body (`conn-in`, `conn-out`): its source shows only
-- pins and skips, each one label down from the source's row.
--
-- A row the context adds is placed by borrowing (`Borrow`, `borrow`): at
-- the context's subscription's instant, or past a row of the run it
-- grows in that row's own instant, whose placement it then shares.
module simultaneous.LayerGrow where

open import Data.List using (_∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁻)
open import Data.Maybe using (Maybe; just)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′) renaming (map₁ to ⊎-map₁)
open import Data.Empty using (⊥-elim)
open import Function using (mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (¬_)
open import Data.List.Relation.Unary.All using (All; _∷_)

open import Tree using (Obs; connect)
open import denotation.Position using (Pos; ix; inside; _⊕_; root; _≟ᵖ_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; EmissionSet; _≺_; _≼_)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows; ends; bind; hotOf; connRows; module ConnL)
open import quickcheck.Tabled.Exact.Base using (single⁻; when⁻; if⁻; cm⁻; bind⁻)
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Attribution using (One; Shown; Live)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.Listing using (listC; listC-is)
open import simultaneous.TableKit using (TR; M)
open import simultaneous.TableCorr using (Corr)

open Elaborate {C = Timeline} ending using (IE)

-- A row only a context adds: a pin or a skip.
MarkEv : ∀ {X : Set} → Ev X → Set
MarkEv e = e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r

mark-hidden : ∀ {X : Set} {Sh : X → Set} {e : Ev X} → MarkEv e → ¬ Shown Sh e
mark-hidden (inj₁ refl)       ()
mark-hidden (inj₂ (_ , refl)) ()

-- PLACED as a correspondence asks of a live elaborated row: in the
-- subscription's instant, or in the instant of a carried row's image,
-- that image at or before it unless the carried row leads its instant.
PlacedRow : ∀ {A : Set} (s* : Pos) (φ : Pos → Pos) (Late : Pos → Set) (L : EmissionSet A) (L* : EmissionSet (IE A)) → Pos → Set
PlacedRow {A} s* φ Late L L* m =
  instantOf m ≡ instantOf s*
  ⊎ Σ Pos λ k → Σ (Ev A) λ e → L k e × Unpinned e × ¬ Late k × (Σ (Ev (IE A)) λ e′ → L* (φ k) e′ × M e e′)
    × (φ k ≼ m ⊎ (∀ {k′ e′} → L k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′)) × instantOf (φ k) ≡ instantOf m

-- A placement read against another subscription of the same instant.
re-anchor : ∀ {A : Set} {s* s*′ φ Late} {L : EmissionSet A} {L* : EmissionSet (IE A)} → instantOf s*′ ≡ instantOf s*
          → ∀ {m} → PlacedRow s* φ Late L L* m → PlacedRow s*′ φ Late L L* m
re-anchor ins (inj₁ eq) = inj₁ (trans eq (sym ins))
re-anchor ins (inj₂ r)  = inj₂ r

-- THE GROWN CORRESPONDENCE: the run's rows kept, every other row hidden,
-- placed while the run has not ended before it.
corr-grow : ∀ {A s s* s*′ φ Put Late Hd} {L : EmissionSet A} {L* K* : EmissionSet (IE A)}
          → instantOf s*′ ≡ instantOf s*
          → (∀ {k e} → L* k e → K* k e)
          → (∀ {m e′} → K* m e′ → L* m e′ ⊎ (¬ Shown (One valuesOf) e′ × (Live L* m → PlacedRow s*′ φ Late L L* m ⊎ Hd m)))
          → Corr s s* φ Put Late Hd L L* → Corr s s*′ φ Put Late Hd L K*
corr-grow {A} {s} {s*} {s*′} {φ} {Put} {Late} {Hd} {L} {L*} {K*} ins to* grow C = record
  { row→ = λ x un → [ (λ { (im , nl) → inj₁ (imaged im , nl) }) , (λ { (eq , lt , pa) → inj₂ (eq , lt , putAt pa) }) ]′ (C.row→ x un)
  ; late-put = λ lt x → let (eq , pa) = C.late-put lt x in eq , putAt pa
  ; pin→ = λ x → let ((l , p′ , y , pl , bf) , h) = C.pin→ x in (l , p′ , to* y , pl , bf) , homed h
  ; put-before = C.put-before
  ; put-mute = λ x pl → let (e* , y , mu) = C.put-mute x pl in e* , to* y , mu
  ; pin-before = C.pin-before
  ; shown← = λ y sh → [ (λ y′ → C.shown← y′ sh) , (λ { (hd , _) → ⊥-elim (hd sh) }) ]′ (grow y)
  ; place = λ {m} y lv → ⊎-map₁ (placed {m}) ([ (λ y′ → ⊎-map₁ (re-anchor {s* = s*} {s*′ = s*′} {φ = φ} {Late = Late} {L = L} {L* = L*} ins {m}) (C.place y′ (live {m} lv))) , (λ { (_ , pl) → pl (live {m} lv) }) ]′ (grow y))
  ; mono = C.mono
  ; inst = C.inst
  ; home = λ x un nl → let h = C.home x un nl in
      mk⇔ (λ e → Equivalence.to h (trans e ins)) (λ e → trans (Equivalence.from h e) (sym ins))
  }
  where
    module C = Corr C

    Imaged : Pos → Ev A → Set
    Imaged k e = Σ (Ev (IE A)) λ e′ → K* (φ k) e′ × M e e′

    imaged : ∀ {k e} → C.Imaged k e → Imaged k e
    imaged (e′ , y , m) = e′ , to* y , m

    Homed : Pos → Set
    Homed k = instantOf k ≡ instantOf s ⊎ Σ Pos λ k₀ → Σ (Ev A) λ e₀ → L k₀ e₀ × Unpinned e₀ × ¬ Late k₀ × Imaged k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

    homed : ∀ {k} → C.Homed k → Homed k
    homed (inj₁ eq) = inj₁ eq
    homed (inj₂ (k₀ , e₀ , x , un , nl , im , lt , eq)) = inj₂ (k₀ , e₀ , x , un , nl , imaged im , lt , eq)

    putAt : ∀ {k} → C.PutAt k → (Σ Pos λ l → Σ (Ev (IE A)) λ e′ → K* l e′ × Put k l) × Homed k
    putAt ((l , e′ , y , pl) , h) = (l , e′ , to* y , pl) , homed h

    live : ∀ {m} → Live K* m → Live L* m
    live lv yc = lv (to* yc)

    placed : ∀ {m} → PlacedRow s*′ φ Late L L* m → PlacedRow s*′ φ Late L K* m
    placed (inj₁ eq) = inj₁ eq
    placed (inj₂ (k , e , x , un , nl , im , ld , eq)) = inj₂ (k , e , x , un , nl , imaged im , ld , eq)

-- The same correspondence, each put carrying the elaborated row it is on:
-- a context that keeps that row reads it there, whatever it adds.  What it
-- calls heard may be read as anything that implies.
OnRow : ∀ {X : Set} → (Pos → Pos → Set) → EmissionSet X → Pos → Pos → Set
OnRow {X} Put L* k l = Put k l × Σ (Ev X) (L* l)

corr-rows : ∀ {A s s* φ Put Late Hd Hd′} {L : EmissionSet A} {L* : EmissionSet (IE A)}
          → (∀ {m} → Hd m → Hd′ m) → Corr s s* φ Put Late Hd L L* → Corr s s* φ (OnRow Put L*) Late Hd′ L L*
corr-rows hd C = record
  { row→ = λ x un → [ inj₁ , (λ { (eq , lt , (l , e′ , y , pl) , h) → inj₂ (eq , lt , (l , e′ , y , pl , e′ , y) , h) }) ]′ (C.row→ x un)
  ; late-put = λ lt x → let (eq , (l , e′ , y , pl) , h) = C.late-put lt x in eq , (l , e′ , y , pl , e′ , y) , h
  ; pin→ = λ x → let ((l , p′ , y , pl , bf) , h) = C.pin→ x in (l , p′ , y , (pl , pin p′ , y) , bf) , h
  ; put-before = λ x (pl , _) → C.put-before x pl
  ; put-mute = λ x (pl , _) → C.put-mute x pl
  ; pin-before = λ x (pl , _) → C.pin-before x pl
  ; shown← = C.shown← ; place = λ y lv → [ inj₁ , (λ h → inj₂ (hd h)) ]′ (C.place y lv) ; mono = C.mono ; inst = C.inst ; home = C.home }
  where module C = Corr C

------------------------------------------------------------------------
-- A connect's rows

module _ {A B : Set} (p : Pos) (σ : Tb.Listed A) (β : Tb.Listed B) where
  open ConnL p σ β using (unsub; shown)

  private
    unsub⁻ : ∀ es {k e₀ q e} → (q , e) ∈ unsub es (k , e₀) → q ≡ k ⊕ [ ix 0 ] × MarkEv e
    unsub⁻ es {k} {pin p′} h with when⁻ h
    ... | (_ , refl) = refl , inj₂ (p′ , refl)
    unsub⁻ es {k} {out _}  h with when⁻ h
    ... | (_ , refl) = refl , inj₁ refl
    unsub⁻ es {k} {skip}   h with when⁻ h
    ... | (_ , refl) = refl , inj₁ refl
    unsub⁻ es {k} {end}    h with when⁻ h
    ... | (_ , refl) = refl , inj₁ refl

    shown⁻ : ∀ es {k e₀ q e} → (q , e) ∈ shown es (k , e₀) → q ≡ k ⊕ [ ix 0 ] × MarkEv e
    shown⁻ es {k} {e₀} h with if⁻ {b = inside (p ⊕ [ ix 1 ]) k} h
    ... | inj₁ (_ , h′) with single⁻ h′
    ...   | refl = refl , inj₂ (p , refl)
    shown⁻ es {k} {e₀} h | inj₂ (_ , h′) = unsub⁻ es {k} {e₀} h′

  -- A connect's row is its body's, or a mark one label down from its
  -- source's.
  conn-rows⁻ : ∀ {q e} → (q , e) ∈ rows (connRows p σ β)
             → (q , e) ∈ rows β ⊎ Σ Pos λ k → Σ (Ev A) λ e₀ → (k , e₀) ∈ rows σ × q ≡ k ⊕ [ ix 0 ] × MarkEv e
  conn-rows⁻ m with ∈-++⁻ (rows β) m
  ... | inj₁ h = inj₁ h
  ... | inj₂ h with cm⁻ {xs = rows σ} h
  ...   | ((k , e₀) , km , h′) = inj₂ (k , e₀ , km , shown⁻ (ends (rows β)) {k} {e₀} h′)

private
  bind≡ : ∀ {X Y : Set} {m : Maybe X} {x : X} (k : X → Maybe Y) → m ≡ just x → bind m k ≡ k x
  bind≡ k refl = refl

-- THE BODY'S ROWS ARE THE CONNECT'S, where they were.
opaque
  conn-in : ∀ {Γ A B} N n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) (ρ : All Tb.Listed Γ) p {σ h}
          → listC N n s ρ (p ⊕ [ ix 1 ]) ≡ just σ → h ≡ hotOf σ
          → ∀ {q e} → TR (listC N n b (h ∷ ρ) (p ⊕ [ ix 0 ])) q e → TR (listC N n (connect s b) ρ p) q e
  conn-in N n s b ρ p {σ} eq refl (β , eβ , m) =
    connRows p σ β , trans (listC-is N n (connect s b) ρ p) (trans (bind≡ _ eq) (trans (bind≡ _ eβ) refl)) , ∈-++⁺ˡ m

-- A CONNECT'S ROW is its body's, or a source row's mark one label down.
opaque
  conn-out : ∀ {Γ A B} N n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) (ρ : All Tb.Listed Γ) p {σ h}
           → listC N n s ρ (p ⊕ [ ix 1 ]) ≡ just σ → h ≡ hotOf σ
           → ∀ {q e} → TR (listC N n (connect s b) ρ p) q e
           → TR (listC N n b (h ∷ ρ) (p ⊕ [ ix 0 ])) q e
             ⊎ Σ Pos λ k → Σ (Ev A) λ e₀ → TR (listC N n s ρ (p ⊕ [ ix 1 ])) k e₀ × q ≡ k ⊕ [ ix 0 ] × MarkEv e
  conn-out N n s b ρ p {σ} eq refl (L , eL , m) with bind⁻ {m = listC N n s ρ (p ⊕ [ ix 1 ])} (trans (sym (listC-is N n (connect s b) ρ p)) eL)
  ... | (σ′ , eσ′ , e₁) with trans (sym eq) eσ′
  ...   | refl with bind⁻ {m = listC N n b (hotOf σ ∷ ρ) (p ⊕ [ ix 0 ])} e₁
  ...     | (β , eβ , refl) =
    [ (λ h → inj₁ (β , eβ , h)) , (λ { (k , e₀ , km , qe , mk) → inj₂ (k , e₀ , (σ , eq , km) , qe , mk) }) ]′ (conn-rows⁻ p σ β m)
