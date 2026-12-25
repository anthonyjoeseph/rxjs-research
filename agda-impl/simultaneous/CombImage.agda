{-# OPTIONS --guardedness #-}

-- A CORRESPONDENCE CARRIED THROUGH THE COMBINED SCAN (`Carry.carried`).
-- The scan shows a value of the lanes' flatMap one lane down its own
-- (`sub r₁`, `ix 1`, `ix 0`); the connect around it shows every other row
-- of the lanes' flatMap as a mark at the row's first child, a pin a pin
-- still, so a skip and every put lie there; the end lies past the last of
-- the scan's branches' ends.  What the scan and the connect add besides
-- is marks, each in an instant already placed or heard.
module simultaneous.CombImage where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.Maybe using (Maybe)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence; mk⇔; _⇔_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; EmissionSet; _≺_; _≼_)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≼-trans; ≺-≼-≺; ≼-≺-≺; ≺-irrefl; ≺-ext; ≼-split; ≼-or-≻)
open import denotation.Laws.Worlds using (_⊑_; InvAt; PinBy; ⊕-identityʳ)
import quickcheck.Tabled as Tb
open import simultaneous.Attribution using (One; Shown; Live)
open import simultaneous.CorrPlace using (module PlaceBy)
open import simultaneous.InsideInst using (inside-inst)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.Readings using (instantOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Corr)
open import simultaneous.TableFlat using (module TabRows; ≼-ˡ)
open import simultaneous.TableKit using (TR; M; ends; m-back; m-val; m-ee)
open import simultaneous.TablePos using (_⊕ˡ_; ord-ext; inst-ˡ)
open import simultaneous.TableRows using (part-≺)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)
open TabRows using (endAt; endAt-I; endAt-E; outAt; outAt-t; outAt-E; live?)

-- What the connect shows of a row of its source.
echoEv : ∀ {X Y : Set} → Ev X → Ev Y
echoEv (pin r) = pin r
echoEv _       = skip

m-echo : ∀ {A : Set} (e₀ : Ev (IE A)) → M {A} skip (echoEv e₀)
m-echo (out _) = (λ ()) , (λ _ ())
m-echo skip    = (λ ()) , (λ _ ())
m-echo end     = (λ ()) , (λ _ ())
m-echo (pin _) = (λ ()) , (λ _ ())

-- THE PATH A ROW'S IMAGE WALKS under the lanes' flatMap's image: a value's
-- through the scan's lane, any other's to the connect's mark.
module Path (r₁ : Pos) where
  hd : Bool → Label
  hd true  = sub r₁
  hd false = ix 0

  rst : Bool → List Label
  rst true  = ix 1 ∷ ix 0 ∷ []
  rst false = []

  tl : Bool → List Label
  tl b = hd b ∷ rst b

  -- The mark lies at or before what a row's image walks to.
  mark-le : ∀ y b → (y ⊕ [ ix 0 ]) ≼ (y ⊕ˡ tl b)
  mark-le y true  = ≺→≼ {y ⊕ [ ix 0 ]} {y ⊕ˡ tl true} (part-≺ y {ix 0} {sub r₁} [] (ix 1 ∷ ix 0 ∷ []) refl)
  mark-le y false = ≼-refl {y ⊕ [ ix 0 ]}

  -- The end's, under the branches' last end.
  etl : List Label
  etl = ix 1 ∷ ix 0 ∷ last ∷ []

  -- THE COMBINED SCAN'S MAP, the lanes' flatMap's `φ` and the branches'
  -- last end given.
  image : ∀ {A : Set} → Maybe (Tb.Listed A) → Pos → (Pos → Pos) → Pos → Pos
  image t aEnd φ k = if endAt t k then aEnd ⊕ˡ etl else φ k ⊕ˡ tl (outAt t k)

-- Where a put lands: the lanes' flatMap's, on a row of its, one label down.
PutC : ∀ {X : Set} → EmissionSet X → (Pos → Pos → Set) → Pos → Pos → Set
PutC {X} K Put k l = Σ Pos λ l′ → Put k l′ × l ≡ l′ ⊕ [ ix 0 ] × Σ (Ev X) (K l′)

module Carry {A : Set} (t : Maybe (Tb.Listed A)) (K* : Maybe (Tb.Listed (IE A))) (s c₁ c₂ r₁ aEnd : Pos)
  {φ : Pos → Pos} {Put : Pos → Pos → Set} {Late Hd : Pos → Set} (C : Corr s c₁ φ Put Late Hd (TR t) (TR K*)) (Q : EmissionSet (IE A)) where

  open Path r₁ public

  private
    module C = Corr C

  φ′ : Pos → Pos
  φ′ = image t aEnd φ

  Put′ : Pos → Pos → Set
  Put′ = PutC (TR K*) Put

  -- A value's row, one lane down the scan's.
  valAt : Pos → Pos
  valAt l = l ⊕ˡ (sub r₁ ∷ ix 1 ∷ ix 0 ∷ [])

  -- WHAT THE SCAN AND ITS CONNECT SHOW of the lanes' flatMap's rows, and
  -- of nothing else but marks.
  record Shows : Set₁ where
    no-eta-equality
    field
      q-val   : ∀ {l x a} → TR K* l (out x) → valuesOf x ≡ a ∷ [] → Q (valAt l) (out x)
      q-echo  : ∀ {l e} → TR K* l e → Q (l ⊕ [ ix 0 ]) (echoEv e)
      q-end   : ∀ {l} → TR K* l end → Q (aEnd ⊕ˡ etl) end
      q-shown : ∀ {l e} → Q l e → Shown (One valuesOf) e
              → (Σ Pos λ l₀ → Σ (IE A) λ x → TR K* l₀ (out x) × l ≡ valAt l₀ × e ≡ out x)
                ⊎ (e ≡ end × l ≡ aEnd ⊕ˡ etl × Σ Pos λ l₀ → TR K* l₀ end)
      q-near  : ∀ {m e} → Q m e → instantOf m ≡ instantOf c₂ ⊎ Hd m ⊎ Σ Pos λ l → Σ (Ev (IE A)) λ e₀ → TR K* l e₀ × instantOf l ≡ instantOf m
      a-past  : ∀ {l} → TR K* l end → (l ⊕ [ sub r₁ ]) ≼ aEnd
      a-inst  : ∀ {l} → TR K* l end → instantOf aEnd ≡ instantOf l

  module Go (Sw : Shows) {H : Pos → Set} (I : InvAt H c₁ (TR K*)) (ins : instantOf c₁ ≡ instantOf c₂)
            (hd-in : ∀ m m′ → instantOf m ≡ instantOf m′ → Hd m → Hd m′)
            (t-func : ∀ {k e e′} → TR t k e → TR t k e′ → e ≡ e′)
            (t-quiet : ∀ {c k e} → TR t c end → TR t k e → c ≺ k → PinBy c e) where
    open Shows Sw

    private
      module I = InvAt I

    ----------------------------------------------------------------------
    -- The image, by what the row is

    φ-end : ∀ {k} → TR t k end → φ′ k ≡ aEnd ⊕ˡ etl
    φ-end x rewrite endAt-I t x = refl

    φ-ne : ∀ {k e} → TR t k e → ¬ e ≡ end → φ′ k ≡ φ k ⊕ˡ tl (outAt t k)
    φ-ne {k} x ne with endAt t k in eq
    ... | true  = ⊥-elim (ne (t-func x (endAt-E t eq)))
    ... | false = refl

    φ-out : ∀ {k a} → TR t k (out a) → φ′ k ≡ valAt (φ k)
    φ-out {k} x = trans (φ-ne x (λ ())) (subst (λ b → φ k ⊕ˡ tl (outAt t k) ≡ φ k ⊕ˡ tl b) (outAt-t x) refl)

    φ-skip : ∀ {k} → TR t k skip → φ′ k ≡ φ k ⊕ [ ix 0 ]
    φ-skip {k} x with φ-ne x (λ ())
    ... | eq with outAt t k in o
    ...   | false = eq
    ...   | true with outAt-E t o
    ...     | (_ , y) with t-func x y
    ...       | ()

    -- A row is the end or not.
    data Kind {k e} (x : TR t k e) : Set where
      is-end : e ≡ end → Kind x
      other  : ¬ e ≡ end → Kind x

    kind : ∀ {k e} (x : TR t k e) → Kind x
    kind {e = out _} _ = other λ ()
    kind {e = skip}  _ = other λ ()
    kind {e = pin _} _ = other λ ()
    kind {e = end}   _ = is-end refl

    ----------------------------------------------------------------------
    -- The lanes' flatMap's rows at the images

    core-at : ∀ {k e} → TR t k e → Unpinned e → ¬ Late k → Σ (Ev (IE A)) λ e′ → TR K* (φ k) e′ × M e e′
    core-at x un nl with C.row→ x un
    ... | inj₁ (im , _)     = im
    ... | inj₂ (_ , lt , _) = ⊥-elim (nl lt)

    core-end : ∀ {k} → TR t k end → ¬ Late k → TR K* (φ k) end
    core-end {k} x nl with core-at x tt nl
    ... | (e′ , y , m) = subst (TR K* (φ k)) (proj₁ m tt) y

    -- No row lies under another.
    off : ∀ {l l′ e e′} → TR K* l e → TR K* l′ e′ → l ≺ l′ → ¬ l ⊑ l′
    off {l} y y′ lt ([] , eq)     = ≺-irrefl {l} (subst (l ≺_) (trans eq (⊕-identityʳ l)) lt)
    off {l} y y′ lt (z ∷ zs , eq) = I.flat y (subst (λ w → TR K* w _) eq y′)

    -- A row before another, a path walked under each.
    walk : ∀ {l l′ e e′} → TR K* l e → TR K* l′ e′ → l ≺ l′ → ∀ xs ys → (l ⊕ˡ xs) ≺ (l′ ⊕ˡ ys)
    walk y y′ lt xs ys = ord-ext xs ys (off y y′ lt) lt

    -- The scan's end lies past a path under any row before the lanes'
    -- flatMap's end.
    to-end : ∀ {l l′ e} → TR K* l e → TR K* l′ end → l ≺ l′ → ∀ xs → (l ⊕ˡ xs) ≺ (aEnd ⊕ˡ etl)
    to-end {l} {l′} y y′ lt xs = ≺-≼-≺ {l ⊕ˡ xs} {l′ ⊕ [ sub r₁ ]} {aEnd ⊕ˡ etl} (walk y y′ lt xs (sub r₁ ∷ []))
      (≼-trans {l′ ⊕ [ sub r₁ ]} {aEnd} {aEnd ⊕ˡ etl} (a-past y′) (≼-ˡ aEnd etl))

    φ-le : ∀ {k e} → TR t k e → Unpinned e → ¬ Late k → φ k ≼ φ′ k
    φ-le {k} x un nl with kind x
    ... | other ne    = subst (φ k ≼_) (sym (φ-ne x ne)) (≼-ˡ (φ k) (tl (outAt t k)))
    ... | is-end refl = subst (φ k ≼_) (sym (φ-end x))
      (≼-trans {φ k} {φ k ⊕ [ sub r₁ ]} {aEnd ⊕ˡ etl} (≺→≼ {φ k} {φ k ⊕ [ sub r₁ ]} (≺-ext (φ k) []))
        (≼-trans {φ k ⊕ [ sub r₁ ]} {aEnd} {aEnd ⊕ˡ etl} (a-past (core-end x nl)) (≼-ˡ aEnd etl)))

    φ-inst : ∀ {k e} → TR t k e → Unpinned e → ¬ Late k → instantOf (φ′ k) ≡ instantOf (φ k)
    φ-inst {k} x un nl with kind x
    ... | other ne    = trans (subst (λ z → instantOf (φ′ k) ≡ instantOf z) (φ-ne x ne) refl) (inst-ˡ (φ k) (tl (outAt t k)))
    ... | is-end refl = trans (subst (λ z → instantOf (φ′ k) ≡ instantOf z) (φ-end x) refl) (trans (inst-ˡ aEnd etl) (a-inst (core-end x nl)))

    -- A mark at or before a row's image is at or before the scan's.
    mark-before : ∀ {l e₀ k e} → TR K* l e₀ → TR t k e → Unpinned e → ¬ Late k → l ≼ φ k → (l ⊕ [ ix 0 ]) ≼ φ′ k
    mark-before {l} {k = k} y x un nl le with kind x | core-at x un nl
    ... | other ne | (_ , yφ , _) = subst ((l ⊕ [ ix 0 ]) ≼_) (sym (φ-ne x ne)) (go (≼-split {l} {φ k} le))
      where
        go : l ≺ φ k ⊎ l ≡ φ k → (l ⊕ [ ix 0 ]) ≼ (φ k ⊕ˡ tl (outAt t k))
        go (inj₁ lt)   = ≺→≼ {l ⊕ [ ix 0 ]} {φ k ⊕ˡ tl (outAt t k)} (walk y yφ lt (ix 0 ∷ []) (tl (outAt t k)))
        go (inj₂ refl) = mark-le l (outAt t k)
    ... | is-end refl | _ = subst ((l ⊕ [ ix 0 ]) ≼_) (sym (φ-end x)) (go (≼-split {l} {φ k} le))
      where
        yφ = core-end x nl
        go : l ≺ φ k ⊎ l ≡ φ k → (l ⊕ [ ix 0 ]) ≼ (aEnd ⊕ˡ etl)
        go (inj₁ lt)   = ≺→≼ {l ⊕ [ ix 0 ]} {aEnd ⊕ˡ etl} (to-end y yφ lt (ix 0 ∷ []))
        go (inj₂ refl) = ≼-trans {l ⊕ [ ix 0 ]} {l ⊕ [ sub r₁ ]} {aEnd ⊕ˡ etl}
          (≺→≼ {l ⊕ [ ix 0 ]} {l ⊕ [ sub r₁ ]} (part-≺ l {ix 0} {sub r₁} [] [] refl))
          (≼-trans {l ⊕ [ sub r₁ ]} {aEnd} {aEnd ⊕ˡ etl} (a-past yφ) (≼-ˡ aEnd etl))

    ----------------------------------------------------------------------
    -- The fields

    Imaged′ : Pos → Ev A → Set
    Imaged′ k e = Σ (Ev (IE A)) λ e′ → Q (φ′ k) e′ × M e e′

    imaged : ∀ {k e} → TR t k e → Unpinned e → ¬ Late k → Imaged′ k e
    imaged {k} {out a} x un nl with core-at x un nl
    ... | (e′ , y , m) with proj₁ m tt
    ...   | (x′ , refl , rd) = out x′ , subst (λ z → Q z (out x′)) (sym (φ-out x)) (q-val y rd) , m-val rd
    imaged {k} {skip} x un nl with core-at x un nl
    ... | (e′ , y , _) = echoEv e′ , subst (λ z → Q z (echoEv e′)) (sym (φ-skip x)) (q-echo y) , m-echo e′
    imaged {k} {end} x un nl = end , subst (λ z → Q z end) (sym (φ-end x)) (q-end (core-end x nl)) , m-ee

    Homed′ : Pos → Set
    Homed′ k = instantOf k ≡ instantOf s ⊎ Σ Pos λ k₀ → Σ (Ev A) λ e₀ → TR t k₀ e₀ × Unpinned e₀ × ¬ Late k₀ × Imaged′ k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

    homed : ∀ {k} → C.Homed k → Homed′ k
    homed (inj₁ eq) = inj₁ eq
    homed (inj₂ (k₀ , e₀ , x , un , nl , _ , lt , eq)) = inj₂ (k₀ , e₀ , x , un , nl , imaged x un nl , lt , eq)

    PutAt′ : Pos → Set
    PutAt′ k = (Σ Pos λ l → Σ (Ev (IE A)) λ e′ → Q l e′ × Put′ k l) × Homed′ k

    put-at : ∀ {k} → C.PutAt k → PutAt′ k
    put-at ((l , e′ , y , pl) , h) = (l ⊕ [ ix 0 ] , echoEv e′ , q-echo y , l , pl , refl , e′ , y) , homed h

    row→′ : ∀ {k e} → TR t k e → Unpinned e → (Imaged′ k e × ¬ Late k) ⊎ (e ≡ skip × Late k × PutAt′ k)
    row→′ x un with C.row→ x un
    ... | inj₁ (_ , nl)       = inj₁ (imaged x un nl , nl)
    ... | inj₂ (eq , lt , pa) = inj₂ (eq , lt , put-at pa)

    mono′ : ∀ {k k′ e e′} → TR t k e → TR t k′ e′ → Unpinned e → Unpinned e′ → ¬ Late k → ¬ Late k′ → k ≺ k′ → φ′ k ≺ φ′ k′
    mono′ {k} {k′} x x′ un un′ nl nl′ lt with kind x | kind x′
    ... | is-end refl | _ with t-quiet x x′ lt
    ...   | (_ , refl , _) = ⊥-elim un′
    mono′ {k} {k′} x x′ un un′ nl nl′ lt | other ne | other ne′ =
      subst₂ _≺_ (sym (φ-ne x ne)) (sym (φ-ne x′ ne′))
        (walk (proj₁ (proj₂ (core-at x un nl))) (proj₁ (proj₂ (core-at x′ un′ nl′))) (C.mono x x′ un un′ nl nl′ lt) (tl (outAt t k)) (tl (outAt t k′)))
    mono′ {k} {k′} x x′ un un′ nl nl′ lt | other ne | is-end refl =
      subst₂ _≺_ (sym (φ-ne x ne)) (sym (φ-end x′))
        (to-end (proj₁ (proj₂ (core-at x un nl))) (core-end x′ nl′) (C.mono x x′ un un′ nl nl′ lt) (tl (outAt t k)))

    inst′ : ∀ {k k′ e e′} → TR t k e → TR t k′ e′ → Unpinned e → Unpinned e′ → ¬ Late k → ¬ Late k′
          → (instantOf (φ′ k) ≡ instantOf (φ′ k′) ⇔ instantOf k ≡ instantOf k′)
    inst′ x x′ un un′ nl nl′ = mk⇔
      (λ eq → Equivalence.to h (trans (sym (φ-inst x un nl)) (trans eq (φ-inst x′ un′ nl′))))
      (λ eq → trans (φ-inst x un nl) (trans (Equivalence.from h eq) (sym (φ-inst x′ un′ nl′))))
      where h = C.inst x x′ un un′ nl nl′

    home′ : ∀ {k e} → TR t k e → Unpinned e → ¬ Late k → (instantOf (φ′ k) ≡ instantOf c₂ ⇔ instantOf k ≡ instantOf s)
    home′ x un nl = mk⇔
      (λ eq → Equivalence.to h (trans (sym (φ-inst x un nl)) (trans eq (sym ins))))
      (λ eq → trans (φ-inst x un nl) (trans (Equivalence.from h eq) ins))
      where h = C.home x un nl

    -- A row of the lanes' flatMap's in an instant gives a live one there:
    -- itself, or the end a pin past it shares its burst with.
    live-in : ∀ {l e} → TR K* l e → Σ Pos λ l₁ → Σ (Ev (IE A)) λ e₁ → TR K* l₁ e₁ × Live (TR K*) l₁ × instantOf l₁ ≡ instantOf l
    live-in {l} {e} y with live? K* l
    ... | inj₁ lv = l , e , y , lv , refl
    ... | inj₂ (c , yc , lt) with I.burst yc y lt
    ...   | (w , _ , ic , il) = c , end , yc , (λ yc′ → subst (c ≼_) (end-uniq I yc yc′) (≼-refl {c})) , trans (inside-inst w c ic) (sym (inside-inst w l il))

    module PB = PlaceBy s c₂ φ′ Put′ Late t Q

    place′ : ∀ {m e′} → Q m e′ → PB.Place m ⊎ Hd m
    place′ {m} q with q-near q
    ... | inj₁ eq       = inj₁ (inj₁ eq)
    ... | inj₂ (inj₁ h) = inj₂ h
    ... | inj₂ (inj₂ (l , _ , y , il)) with live-in y
    ...   | (l₁ , _ , y₁ , lv , i₁) with C.place y₁ lv
    ...     | inj₂ h = inj₂ (hd-in l₁ m (trans i₁ il) h)
    ...     | inj₁ (inj₁ eq) = inj₁ (inj₁ (trans (sym (trans i₁ il)) (trans eq ins)))
    ...     | inj₁ (inj₂ (k , e , x , un , nl , _ , _ , ik)) =
      inj₁ (PB.place-by row→′ inst′ home′ {k} {e} {m} x un nl (trans (φ-inst x un nl) (trans ik (trans i₁ il))))

    shown←′ : ∀ {l e′} → Q l e′ → Shown (One valuesOf) e′ → Σ Pos λ k → Σ (Ev A) λ e → l ≡ φ′ k × TR t k e × Unpinned e × ¬ Late k × M e e′
    shown←′ q sh with q-shown q sh
    ... | inj₁ (l₀ , x , y , refl , refl) with C.shown← y sh
    ...   | (k , e , refl , xk , un , nl , m) with m-back un m sh
    ...     | (a , refl , _) = k , out a , sym (φ-out xk) , xk , un , nl , m
    shown←′ q sh | inj₂ (refl , refl , l₀ , y) with C.shown← y tt
    ... | (k , e , refl , xk , un , nl , m) with ends un m
    ...   | refl = k , end , sym (φ-end xk) , xk , tt , nl , m-ee

    carried : Corr s c₂ φ′ Put′ Late Hd (TR t) Q
    carried = record
      { row→       = row→′
      ; late-put   = λ lt x → let (eq , pa) = C.late-put lt x in eq , put-at pa
      ; pin→       = λ x → let ((l , p′ , y , pl , past) , h) = C.pin→ x in
          (l ⊕ [ ix 0 ] , p′ , q-echo y , (l , pl , refl , pin p′ , y) ,
            λ {k₀} {a} x₀ lt → past x₀ (≼-≺-≺ {φ k₀} {φ′ k₀} {p′} (φ-le x₀ tt (λ l₀ → out-late (proj₁ (C.late-put l₀ x₀)))) lt)) , homed h
      ; put-before = λ { x (l′ , pl , refl , _ , y) x′ un nl lt → mark-before y x′ un nl (C.put-before x pl x′ un nl lt) }
      ; pin-before = λ { x (l′ , pl , refl , _ , y) x′ un nl lt → mark-before y x′ un nl (C.pin-before x pl x′ un nl lt) }
      ; shown←     = shown←′
      ; place      = λ {m} {e′} q _ → place′ {m} {e′} q
      ; mono       = mono′
      ; inst       = inst′
      ; home       = home′
      }
      where
        out-late : ∀ {a : A} → out a ≡ skip → ⊥
        out-late ()
