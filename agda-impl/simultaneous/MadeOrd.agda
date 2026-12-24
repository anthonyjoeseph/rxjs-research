{-# OPTIONS --guardedness #-}

-- A LEAF'S ROWS, ORDERED BY WHAT MADE EACH.  A leaf subscribed at `p`
-- lists steps of its own burst, one label down, and steps of timers it
-- created: the first created at its burst's close, each later one at the
-- close of the frame before (`Mk`).  Position order compares two steps
-- of one tick by what created each, so a pair another part's from the
-- leaf, its creators seen, is ordered against every step as its image is
-- (`rw-twin`): at two ticks by the ticks, at one by its creator against
-- the leaf's, down to the subscription's own close.  The leaf's rows are
-- seen alike from anywhere, and whatever subscribes under one is seated,
-- a hot row's creator known to the subscription (`Seated.hots`).
module simultaneous.MadeOrd where

open import Data.Bool using (T; true)
open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; lookup)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _<_; _≤_)
open import Data.Nat.Properties using (<-cmp; <-irrefl; ≤-refl; ≤-<-trans; <⇒≤; ≤-trans; ≤-reflexive)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence; _⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Nullary using (¬_)
open import Data.List.Relation.Unary.Any using (here)

open import denotation.Position using (Pos; Label; Cmp; lt; eq; gt; lexi; cmpℕ; cmpLabel; cmpPos; cmpInstant; Instant; frame; cascade; ix; sub; last; _<ˡ_; _∙_; _⊕_; instant; tick; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh; <ᵖ-part; ix-<)
open import denotation.EmissionSet using (EmissionSet; _≺_; Unpinned)
open import denotation.Simultaneity using (eqᵖ; reflᵖ; reflⁱ)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≺-irrefl; ≺-absurd; ≺→≼)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-snoc⁺)
import quickcheck.Tabled as Tb
open import simultaneous.Instants using (_≺ⁱ_; lt→≺ⁱ; ≺ⁱ→lt; irrⁱ; transⁱ; triⁱ; ≺-instant; instant-≺; past-tick)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut)
open import simultaneous.CutAlike using (env-cut)
open import simultaneous.PosDown using (down; before-lane; tw-ah; two-off)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; OkAt; nl-ev)
open import simultaneous.TableDen using (Maps; Aligned)
open import simultaneous.TableEnv using (Rest; RestAt; shown-un)
open import simultaneous.TableFair using (Live; Fresh; mkFresh; leads; Fair; fair; fair-ord; fair-link; fair-read; fair-root; fair-to; fair-ext; fresh-ext; mkClears; mkLanes; clear;
  Loose; leading; made; Sees; Cue; Seated; seated; clears; in-lane; free; roots; hots; cued; held; seat-dn; seat-at; seat-lanes; lane-back; lane-same; LinkedOn; seat-of; Parts;
  there′; back; BdFair; bdFair)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.TablePos using (Mode; asRow; asPut; asRoot; Order; Twin; Behind; Linked; framed; cascaded; Lvl; Placed; Alike; alike; alike-l; alike-r*; _⊕ˡ_; ⊑-⊕ˡ; inst-ˡ;
  shownᵇ; lane-up; NoSub; linked-l; linked-l*; linked-r*; ord-down; ord-ext; apart-ext; ⊕ˡ-++; twin-sym; ψ)
open import simultaneous.TakeCut using (inst-⊕)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

------------------------------------------------------------------------
-- Apart by their instants

tick-at : ∀ x {T e l} → instant x ≡ cascade T e l → tick x ≡ T
tick-at (cascade _ _ _ ∙ _) refl = refl

later : ∀ x {T e l} → tick x < T → instant x ≺ⁱ cascade T e l
later x {T} {e} {l} h = ≺-instant x (cascade T e l ∙ []) (past-tick x h) (λ q → <-irrefl (tick-at x q) h)

led-inst : ∀ {x y} → x ⊑ y → instant y ≡ instant x
led-inst {_ ∙ _} (_ , refl) = refl

lane-inst : ∀ {y h l ls} → y ≡ h ⊕ˡ (l ∷ ls) → instant h ≡ instant y
lane-inst {h = h} {l} {ls} refl = sym (inst-ˡ h (l ∷ ls))

-- Two positions in two instants, ordered as their images are.
record Sep (u u* y y* : Pos) : Set where
  constructor sep
  field
    to   : instant u ≺ⁱ instant y → instant u* ≺ⁱ instant y*
    from : instant u* ≺ⁱ instant y* → instant u ≺ⁱ instant y
    ne   : ¬ instant u ≡ instant y
    ne*  : ¬ instant u* ≡ instant y*

sep-lt : ∀ {u u* y y*} → instant u ≺ⁱ instant y → instant u* ≺ⁱ instant y* → Sep u u* y y*
sep-lt a b = sep (λ _ → b) (λ _ → a) (λ q → irrⁱ (subst (_≺ⁱ _) q a)) (λ q → irrⁱ (subst (_≺ⁱ _) q b))

sep-sym : ∀ {u u* y y*} → Sep u u* y y* → Sep y y* u u*
sep-sym {u} {u*} {y} {y*} (sep to from ne ne*) = sep fw bw (λ q → ne (sym q)) (λ q → ne* (sym q))
  where
    fw : instant y ≺ⁱ instant u → instant y* ≺ⁱ instant u*
    fw h with triⁱ (instant y*) (instant u*)
    ... | inj₁ r        = r
    ... | inj₂ (inj₁ q) = ⊥-elim (ne* (sym q))
    ... | inj₂ (inj₂ r) = ⊥-elim (irrⁱ (transⁱ h (from r)))
    bw : instant y* ≺ⁱ instant u* → instant y ≺ⁱ instant u
    bw h with triⁱ (instant y) (instant u)
    ... | inj₁ r        = r
    ... | inj₂ (inj₁ q) = ⊥-elim (ne (sym q))
    ... | inj₂ (inj₂ r) = ⊥-elim (irrⁱ (transⁱ h (to r)))

-- Compared alike, and unequal.
sep-cmp : ∀ {u u* y y*} → cmpInstant (instant u) (instant y) ≡ cmpInstant (instant u*) (instant y*)
        → ¬ cmpInstant (instant u) (instant y) ≡ eq → Sep u u* y y*
sep-cmp {u} {u*} c n = sep
  (λ h → lt→≺ⁱ (trans (sym c) (≺ⁱ→lt h))) (λ h → lt→≺ⁱ (trans c (≺ⁱ→lt h)))
  (λ q → n (subst (λ z → cmpInstant (instant u) z ≡ eq) q (reflⁱ (instant u))))
  (λ q → n (trans c (subst (λ z → cmpInstant (instant u*) z ≡ eq) q (reflⁱ (instant u*)))))

module _ {u u* y y*} (S : Sep u u* y y*) where
  open Sep S

  sep-≺ : u ≺ y ⇔ u* ≺ y*
  sep-≺ = mk⇔ (λ h → instant-≺ u* y* (to (≺-instant u y h ne))) (λ h → instant-≺ u y (from (≺-instant u* y* h ne*)))

  sep-ord : ∀ b → Order b u u* y y*
  sep-ord asRow  = sep-≺ , mk⇔ (λ q → ⊥-elim (ne q)) (λ q → ⊥-elim (ne* q))
                 , (λ h → ne (sym (led-inst h))) , (λ h → ne (led-inst h)) , (λ h → ne* (sym (led-inst h))) , (λ h → ne* (led-inst h))
  sep-ord asPut  = sep-≺ , (λ h → ne* (sym (led-inst h))) , (λ h → ne* (led-inst h)) , (λ h → ne (led-inst h))
  sep-ord asRoot = sep-≺ , mk⇔ (λ q → ⊥-elim (ne q)) (λ q → ⊥-elim (ne* q)) , (λ h → ne (led-inst h)) , (λ h → ne* (led-inst h))

  sep-lvl : Lvl u u* y y*
  sep-lvl = Equivalence.to sep-≺ , Equivalence.from sep-≺ , mk⇔ (λ q → ⊥-elim (ne (sym q))) (λ q → ⊥-elim (ne* (sym q)))
          , (λ h → ne (sym (led-inst h))) , (λ h → ne* (sym (led-inst h))) , (λ h → ⊥-elim (ne* (led-inst h)))

  sep-placed : Placed u u* y y*
  sep-placed = Equivalence.to sep-≺ , (λ h → ne (sym (led-inst h))) , (λ h → ne* (sym (led-inst h))) , Equivalence.from sep-≺

-- A twin pair is ordered in any mode.
tw→ : ∀ b {u u* y y*} → Twin u u* y y* → Order b u u* y y*
tw→ asRow  t = t
tw→ asPut  t = tw-ah t
tw→ asRoot (o , i , _ , b , _ , d) = o , i , b , d

private
  lexi-eq : ∀ {a b} → lexi a b ≡ eq → a ≡ eq × b ≡ eq
  lexi-eq {eq} h = refl , h
  lexi-eq {lt} ()
  lexi-eq {gt} ()

-- What a creator is ordered against as its image is, it compares with
-- alike.
beh-cmp : ∀ {c c* e e*} → Behind c c* e e* → cmpPos c e ≡ cmpPos c* e* × ¬ cmpPos c e ≡ eq
beh-cmp {c} {c*} {e} {e*} (o , _ , a , a*) with cmpPos c e in q | cmpPos c* e* in q*
... | eq | _  = ⊥-elim (a (subst (_⊑ c) (eqᵖ c e q) (⊑-refl c)))
... | lt | eq = ⊥-elim (a* (subst (_⊑ c*) (eqᵖ c* e* q*) (⊑-refl c*)))
... | gt | eq = ⊥-elim (a* (subst (_⊑ c*) (eqᵖ c* e* q*) (⊑-refl c*)))
... | lt | lt = refl , λ ()
... | gt | gt = refl , λ ()
... | lt | gt = ⊥-elim (Equivalence.to o tt)
... | gt | lt = ⊥-elim (Equivalence.from o tt)

-- TWO STEPS COMPARED BY WHAT MADE EACH, their ticks and labels alike.
step-cmp : ∀ t T c c* e e* l l′ → cmpPos c e ≡ cmpPos c* e*
         → cmpInstant (cascade t c l′) (cascade T e l) ≡ cmpInstant (cascade t c* l′) (cascade T e* l)
step-cmp t T _ _ _ _ l l′ q = cong (λ z → lexi (cmpℕ t T) (lexi z (cmpLabel l′ l))) q

at-cmp : ∀ {u y i j} → instant u ≡ i → instant y ≡ j → cmpInstant (instant u) (instant y) ≡ cmpInstant i j
at-cmp refl refl = refl

-- A linked pair whose makers are ordered against a step's.
made-sep : ∀ {u u* k m e e* T l} → Linked u u* → (∀ {t c r r*} → instant u ≡ cascade t r c → instant u* ≡ cascade t r* c → Behind r r* e e*)
         → instant k ≡ cascade T e l → instant m ≡ cascade T e* l → Sep u u* k m
made-sep {u} {u*} {k} {m} (framed a b) _ ik im =
  sep-cmp {u} {u*} {k} {m} (trans (at-cmp {u} {k} a ik) (sym (at-cmp {u*} {m} b im))) (λ q → absurd (trans (sym (at-cmp {u} {k} a ik)) q))
  where
    absurd : ¬ lt ≡ eq
    absurd ()
made-sep {u} {u*} {k} {m} {e} {e*} {T} {l} (cascaded {t = t} {c} {c*} {l′} a b _ _ _ _ _) mk ik im with beh-cmp {c} {c*} {e} {e*} (mk a b)
... | same , n = sep-cmp {u} {u*} {k} {m} (trans here′ (trans (step-cmp t T c c* e e* l l′ same) (sym (at-cmp {u*} {m} b im))))
                   (λ q → n (proj₁ (lexi-eq {cmpPos c e} (proj₂ (lexi-eq {cmpℕ t T} (trans (sym here′) q))))))
  where
    here′ : cmpInstant (instant u) (instant k) ≡ cmpInstant (cascade t c l′) (cascade T e l)
    here′ = at-cmp {u} {k} a ik

------------------------------------------------------------------------
-- A leaf's creators and rows, at `p` and at `p*`, the image's first
-- creator `cs` further down

module Made (p p* : Pos) (cs : List Label) where

  -- Where the subscribe burst closes, and where its image does.
  b₀ b₀* : Pos
  b₀  = p ⊕ [ last ]
  b₀* = p* ⊕ˡ (cs L.++ [ last ])

  -- What makes a timer: the burst's close, then each frame's.
  data Mk : Pos → Pos → Set where
    base : Mk b₀ b₀*
    next : ∀ {e e* T} → Mk e e* → tick e < T → tick e* < T → Mk (cascade T e last ∙ []) (cascade T e* last ∙ [])

  -- Where the image's burst runs.
  B* : Pos
  B* = p* ⊕ˡ cs

  -- A burst's step and its image under the alike step; or its close,
  -- imaged past every such.
  data Sh : Label → Pos → Set where
    stp : ∀ i ys → Sh (ix i) ((B* ⊕ [ ix i ]) ⊕ˡ ys)
    fin : ∀ {m} → (∀ i ys → ((B* ⊕ [ ix i ]) ⊕ˡ ys) ≺ m × ¬ ((B* ⊕ [ ix i ]) ⊕ˡ ys) ⊑ m × ¬ m ⊑ ((B* ⊕ [ ix i ]) ⊕ˡ ys)) → Sh last m

  -- A row and its image: a step of the burst, or of a timer.
  data Rw : Pos → Pos → Set where
    now  : ∀ {l m} zs → m ≡ p* ⊕ˡ zs → Sh l m → Rw (p ⊕ [ l ]) m
    late : ∀ {m e e* T} l → Mk e e* → tick e < T → tick e* < T → instant m ≡ cascade T e* l → Rw (cascade T e l ∙ []) m

  no-sub : ∀ {l m v} → Sh l m → ¬ l ≡ sub v
  no-sub (stp _ _) ()
  no-sub (fin _)   ()

  mk-tick : ∀ {e e*} → Mk e e* → tick p ≤ tick e × tick p* ≤ tick e*
  mk-tick base = ≤-reflexive (tk {p ⊕ [ last ]} {p} (inst-⊕ p [ last ])) , ≤-reflexive (tk {b₀*} {p*} (inst-ˡ p* (cs L.++ [ last ])))
    where
      tk : ∀ {x y} → instant x ≡ instant y → tick y ≡ tick x
      tk {frame ∙ _}         {_ ∙ _} refl = refl
      tk {cascade _ _ _ ∙ _} {_ ∙ _} refl = refl
  mk-tick (next mk a b) = <⇒≤ (≤-<-trans (proj₁ (mk-tick mk)) a) , <⇒≤ (≤-<-trans (proj₂ (mk-tick mk)) b)

  -- The subscription's instant before any timer's step.
  p-late : ∀ {e e* T l} → Mk e e* → tick e < T → tick e* < T → instant p ≺ⁱ cascade T e l × instant p* ≺ⁱ cascade T e* l
  p-late mk a b = later p (≤-<-trans (proj₁ (mk-tick mk)) a) , later p* (≤-<-trans (proj₂ (mk-tick mk)) b)

  now-late : ∀ l zs {e e* T l′ m} → Mk e e* → tick e < T → tick e* < T → instant m ≡ cascade T e* l′ → Sep (p ⊕ [ l ]) (p* ⊕ˡ zs) (cascade T e l′ ∙ []) m
  now-late l zs mk a b im = sep-lt (subst (_≺ⁱ _) (sym (inst-⊕ p [ l ])) (proj₁ (p-late mk a b))) (subst₂ _≺ⁱ_ (sym (inst-ˡ p* zs)) (sym im) (proj₂ (p-late mk a b)))

  -- CREATORS COMPARE AS THEIR IMAGES DO.
  mk-cmp : ∀ {a a* b b*} → Mk a a* → Mk b b* → cmpPos a b ≡ cmpPos a* b*
  mk-cmp base base = trans (reflᵖ b₀) (sym (reflᵖ b₀*))
  mk-cmp base (next {T = T} mk a b) =
    trans (lt-cmp b₀ (subst (_≺ⁱ _) (sym (inst-⊕ p [ last ])) (proj₁ (p-late mk a b))))
          (sym (lt-cmp b₀* (subst (_≺ⁱ _) (sym (inst-ˡ p* (cs L.++ [ last ]))) (proj₂ (p-late mk a b)))))
    where
      lt-cmp : ∀ x {i} → instant x ≺ⁱ i → cmpPos x (i ∙ []) ≡ lt
      lt-cmp (_ ∙ _) h rewrite ≺ⁱ→lt h = refl
  mk-cmp (next mk a b) base =
    trans (gt-cmp b₀ (subst (_≺ⁱ _) (sym (inst-⊕ p [ last ])) (proj₁ (p-late mk a b))))
          (sym (gt-cmp b₀* (subst (_≺ⁱ _) (sym (inst-ˡ p* (cs L.++ [ last ]))) (proj₂ (p-late mk a b)))))
    where
      over : ∀ {i j} → j ≺ⁱ i → cmpInstant i j ≡ gt
      over {i} {j} h with cmpInstant i j in q
      ... | gt = refl
      ... | lt = ⊥-elim (irrⁱ (transⁱ h (lt→≺ⁱ q)))
      ... | eq = ⊥-elim (irrⁱ (subst (_≺ⁱ i) (sym (eq-of i j q)) h))
        where
          eq-of : ∀ i j → cmpInstant i j ≡ eq → i ≡ j
          eq-of i j q′ = cong instant (eqᵖ (i ∙ []) (j ∙ []) (trans (cong (λ z → lexi z eq) q′) refl))
      gt-cmp : ∀ x {i} → instant x ≺ⁱ i → cmpPos (i ∙ []) x ≡ gt
      gt-cmp (_ ∙ _) h rewrite over h = refl
  mk-cmp (next {a} {a*} {T} mk _ _) (next {b} {b*} {T′} mk′ _ _) = cong (λ z → lexi z eq) (step-cmp T T′ a a* b b* last last (mk-cmp mk mk′))

  -- One step of the image's burst before another, and before its close.
  part-of : ∀ {a b} → a <ˡ b ≡ true → ¬ a ≡ b → ¬ b ≡ a → ∀ x ys zs
          → ((x ⊕ [ a ]) ⊕ˡ ys) ≺ ((x ⊕ [ b ]) ⊕ˡ zs) × ¬ ((x ⊕ [ a ]) ⊕ˡ ys) ⊑ ((x ⊕ [ b ]) ⊕ˡ zs) × ¬ ((x ⊕ [ b ]) ⊕ˡ zs) ⊑ ((x ⊕ [ a ]) ⊕ˡ ys)
  part-of {a} {b} ab< ab ba x ys zs = ord-ext ys zs f (Equivalence.from T-≡ (<ᵖ-part x [] [] ab<)) , apart-ext ys zs f g , apart-ext zs ys g f
    where f = two-off x ab
          g = two-off x ba

  -- Two pairs in order, each side in one instant.
  tw-lt : ∀ {k m k′ m′} → k ≺ k′ × ¬ k ⊑ k′ × ¬ k′ ⊑ k → m ≺ m′ × ¬ m ⊑ m′ × ¬ m′ ⊑ m → instant k ≡ instant k′ → instant m ≡ instant m′ → Twin k m k′ m′
  tw-lt (a , f , g) (b , f* , g*) i i* = mk⇔ (λ _ → b) (λ _ → a) , mk⇔ (λ _ → i*) (λ _ → i) , f , g , f* , g*

  -- ANY TWO ROWS ARE ORDERED AS THEIR IMAGES ARE.
  rw-rw : ∀ {k m k′ m′} → Rw k m → Rw k′ m′ → ¬ k ≡ k′ → Twin k m k′ m′
  rw-rw (now {l} zs e sh) (now {l′} zs′ e′ sh′) n = go sh sh′ n
    where
      i : ∀ a b → instant (p ⊕ [ a ]) ≡ instant (p ⊕ [ b ])
      i a b = trans (inst-⊕ p [ a ]) (sym (inst-⊕ p [ b ]))
      i* : ∀ {m m′} zs zs′ → m ≡ p* ⊕ˡ zs → m′ ≡ p* ⊕ˡ zs′ → instant m ≡ instant m′
      i* zs zs′ refl refl = trans (inst-ˡ p* zs) (sym (inst-ˡ p* zs′))
      ne : ∀ {a b} → a < b → ¬ ix a ≡ ix b
      ne h refl = <-irrefl refl h
      ne′ : ∀ {a b} → a < b → ¬ ix b ≡ ix a
      ne′ h refl = <-irrefl refl h
      go : ∀ {l l′ m m′} → Sh l m → Sh l′ m′ → ¬ p ⊕ [ l ] ≡ p ⊕ [ l′ ] → {{m ≡ p* ⊕ˡ zs}} → {{m′ ≡ p* ⊕ˡ zs′}} → Twin (p ⊕ [ l ]) m (p ⊕ [ l′ ]) m′
      go (stp a ys) (stp b ys′) n {{e}} {{e′}} with <-cmp a b
      ... | tri< h _ _    = tw-lt (part-of (ix-< h) (ne h) (ne′ h) p [] []) (part-of (ix-< h) (ne h) (ne′ h) B* ys ys′) (i _ _) (i* zs zs′ e e′)
      ... | tri≈ _ refl _ = ⊥-elim (n refl)
      ... | tri> _ _ h    = twin-sym (tw-lt (part-of (ix-< h) (ne h) (ne′ h) p [] []) (part-of (ix-< h) (ne h) (ne′ h) B* ys′ ys) (i _ _) (i* zs′ zs e′ e))
      go (stp a ys) (fin f) n {{e}} {{e′}}  = tw-lt (part-of refl (λ ()) (λ ()) p [] []) (f a ys) (i _ _) (i* zs zs′ e e′)
      go (fin f) (stp a ys) n {{e}} {{e′}}  = twin-sym (tw-lt (part-of refl (λ ()) (λ ()) p [] []) (f a ys) (i _ _) (i* zs′ zs e′ e))
      go (fin _) (fin _) n                  = ⊥-elim (n refl)
      instance
        e₁ = e
        e₂ = e′
  rw-rw {m′ = m′} (now {l} zs refl _) (late l′ mk a b im) _ = sep-ord (now-late l zs mk a b im) asRow
  rw-rw {m = m} (late l mk a b im) (now {l′} zs refl _) _ = sep-ord (sep-sym (now-late l′ zs mk a b im)) asRow
  rw-rw {m = m} {m′ = m′} (late {e = e} {e*} {T} l mk _ _ im) (late {e = e′} {e′*} {T′} l′ mk′ _ _ im′) n =
    sep-ord (sep-cmp {cascade T e l ∙ []} {m} {cascade T′ e′ l′ ∙ []} {m′} (trans (step-cmp T T′ e e* e′ e′* l′ l (mk-cmp mk mk′)) (sym (at-cmp {m} {m′} im im′)))
      (λ q → n (eqᵖ (cascade T e l ∙ []) (cascade T′ e′ l′ ∙ []) (cong (λ z → lexi z eq) q)))) asRow

  -- A creator is itself such a row; so it is ordered against every row
  -- but one at its own position.
  mk-rw : ∀ {a a*} → Mk a a* → Rw a a*
  mk-rw base          = now (cs L.++ [ last ]) refl (fin λ i ys → subst (λ z → ((B* ⊕ [ ix i ]) ⊕ˡ ys) ≺ z × ¬ ((B* ⊕ [ ix i ]) ⊕ˡ ys) ⊑ z × ¬ z ⊑ ((B* ⊕ [ ix i ]) ⊕ˡ ys))
                          (sym (⊕ˡ-++ p* cs [ last ])) (part-of refl (λ ()) (λ ()) B* ys []))
  mk-rw (next mk a b) = late last mk a b refl

  mk-row : ∀ {a a* y m} → Mk a a* → Rw y m → ¬ y ≡ a → Behind a a* y m
  mk-row mk r n = tw→ asRoot (rw-rw (mk-rw mk) r (λ q → n (sym q)))

  -- A listed row off another's position and off each creator before it.
  record Past (z y : Pos) : Set where
    constructor mkPast
    field
      off : ¬ y ≡ z
      top : ∀ {c c*} → Mk c c* → c ≺ z → ¬ y ≡ c

  mk-link : Linked p p* → ∀ {e e*} → Mk e e* → Linked e e*
  mk-link lk base = linked-l (linked-r* lk (cs L.++ [ last ])) last
  mk-link lk (next {e} {e*} mk a b) = late-link lk mk a b refl
    where
      late-link : Linked p p* → ∀ {e e* T l m} → Mk e e* → tick e < T → tick e* < T → instant m ≡ cascade T e* l → Linked (cascade T e l ∙ []) m
      late-link lk {e} {e*} {m = m} mk a b im =
        cascaded refl im (past-tick e a) (instant-≺ e* m (subst (_ ≺ⁱ_) (sym im) (later e* b)))
          (λ q → <-irrefl (tick-at e q) a) (λ q → <-irrefl (tick-at e* (trans q im)) b) (mk-link lk mk)

  rw-link : Linked p p* → ∀ {k m} → Rw k m → Linked k m
  rw-link lk (now {l} zs refl _) = linked-l (linked-r* lk zs) l
  rw-link lk {m = m} (late {e = e} {e*} l mk a b im) =
    cascaded refl im (past-tick e a) (instant-≺ e* m (subst (_ ≺ⁱ_) (sym im) (later e* b)))
      (λ q → <-irrefl (tick-at e q) a) (λ q → <-irrefl (tick-at e* (trans q im)) b) (mk-link lk mk)

  ----------------------------------------------------------------------
  -- Seen at one cut

  module Seen {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (N : ℕ) (lk : Linked p p*) (s : Seated Ψ ρ N p p*) where

    Fr : Pos → Pos → Mode → Pos → Pos → Set₁
    Fr = Fair Ψ ρ N

    -- What made another part's row is ordered against each creator here.
    mk-behind : ∀ {r r* e e*} → Fr p p* asRoot r r* → Mk e e* → Behind r r* e e*
    mk-behind {r} {r*} F base = ord-down {asRoot} {r} {r*} {p} {p*} [ last ] (cs L.++ [ last ]) (fair-ord F)
    mk-behind F (next mk _ _) = sep-ord (made-sep (fair-link F) (λ q q* → mk-behind (fair-root F q q*) mk) refl refl) asRoot

    -- So a pair whose makers are so seen lies in another instant than a
    -- timer's step, on the alike side.
    root-sep : ∀ {u u* e e* T l m} → Linked u u* → (∀ {t c r r*} → instant u ≡ cascade t r c → instant u* ≡ cascade t r* c → Fr p p* asRoot r r*)
             → Mk e e* → instant m ≡ cascade T e* l → Sep u u* (cascade T e l ∙ []) m
    root-sep L ro mk im = made-sep L (λ q q* → mk-behind (ro q q*) mk) refl im

    -- ANOTHER PART'S PAIR AGAINST A ROW.
    rw-twin : ∀ {b u u* k m} → Fr p p* b u u* → Rw k m → Order b u u* k m
    rw-twin {b} {u} {u*} F (now {l} zs refl _) = ord-down {b} {u} {u*} {p} {p*} [ l ] zs (fair-ord F)
    rw-twin {b} F (late l mk _ _ im) = sep-ord (root-sep (fair-link F) (fair-root F) mk im) b

    -- A creator against another part's row.
    mk-twin : ∀ {w w* e e*} → Fr p p* asRow w w* → Mk e e* → Behind e e* w w*
    mk-twin {w} {w*} F base = tw→ asRoot (twin-sym (ord-down {asRow} {w} {w*} {p} {p*} [ last ] (cs L.++ [ last ]) (fair-ord F)))
    mk-twin F (next mk _ _) = sep-ord (sep-sym (root-sep (fair-link F) (fair-root F) mk refl)) asRoot

    -- A hot row, or its put, against a timer's step.
    cue-sep : ∀ {X} (i : X ∈ Γ) {h g e e* T l m} → Cue Ψ ρ N i h g → Mk e e* → instant m ≡ cascade T e* l → Sep (cascade T e l ∙ []) m h g
    cue-sep i c mk im = sep-sym (root-sep (proj₁ (hots s i c)) (proj₂ (hots s i c)) mk im)

    -- No hot row in a timer's step.
    hot-off : ∀ {X} (i : X ∈ Γ) {h x e e* T l} → Rows (lookup (ρ N) i) h x → Mk e e* → ¬ instant h ≡ cascade T e l
    hot-off i {e* = e*} {T} {l} r mk q with cued s i r
    ... | _ , c = Sep.ne (cue-sep i {m = cascade T e* l ∙ []} c mk refl) (sym q)

    --------------------------------------------------------------------
    -- Seen from a subscription

    -- One that sees the readers and the makers of the leaf's.
    record View (q q* : Pos) : Set₁ where
      field
        reads : ∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live Ψ ρ N i h → p ≡ h ⊕ˡ (sub x ∷ ys) → p* ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ys*) → Fr q q* asRow x x*
        makes : ∀ {t l r r*} → instant p ≡ cascade t r l → instant p* ≡ cascade t r* l → Fr q q* asRoot r r*
    open View

    -- Whatever the leaf's own see is ordered against.
    view-at : ∀ {q q*} → Sees Ψ ρ N p p* q q* → View q q*
    reads (view-at c) i {h} {x} {ys} {x*} {ys*} l e e* =
      let F = seat-at s i {h} {x} {ys} {x*} {ys*} l e e* ; (_ , _ , _ , _ , fr) = in-lane s i {h} {x} {ys} l e
      in fair-to c (c F (leading fr)) F
    makes (view-at c) e e* = fair-to c (c (roots s e e*) made) (roots s e e*)

    -- Whatever sees the leaf.
    view-of : ∀ {w w*} → Fr w w* asRow p p* → View w w*
    reads (view-of F) i {h} {x} {ys} {x*} {ys*} = fair-read F i {h} {x} {ys} {x*} {ys*}
    makes (view-of F) = fair-root F

    -- What lies under the leaf's subscription.
    under-fair : ∀ {q q*} → View q q* → ∀ b zs zs* → Order b (p ⊕ˡ zs) (p* ⊕ˡ zs*) q q* → Fr q q* b (p ⊕ˡ zs) (p* ⊕ˡ zs*)
    under-fair v b zs zs* o = fair o (linked-l* (linked-r* lk zs*) zs)
      (mkClears λ i l nl _ x x* → tw→ b (clear (clears sd) i l nl (leads (free sd) i l) x x*)) (seat-lanes sd)
      (λ i {h} {x} {ys} {x*} {ys*} l e e* →
        let (ys′ , e′) = lane-back {u = p} zs (free s) i {h} {x} {ys} l e
            (ws , ew)  = lane-same {u = p} {p*} zs* (seat-lanes s) i {h} {x} {ys′} {x*} {ys*} l e′ e*
        in reads v i {h} {x} {ys′} {x*} {ws} l e′ ew)
      (λ i {h} {x} {ys} l e → proj₂ (proj₂ (proj₂ (proj₂ (in-lane sd i {h} {x} {ys} l e)))))
      (λ e e* → makes v (trans (sym (inst-ˡ p zs)) e) (trans (sym (inst-ˡ p* zs*)) e*))
      where sd = seat-dn zs zs* s

    -- A timer's step, and each creator before it, ordered against the
    -- viewer.
    Ahd : Pos → Pos → Pos → Set
    Ahd K q q* = ∀ {e e*} → Mk e e* → e ≺ K → Behind e e* q q*

    mutual
      mk-fair : ∀ {q q* K e e*} → View q q* → Ahd K q q* → Mk e e* → e ≺ K → Fr q q* asRoot e e*
      mk-fair v ah base w = under-fair v asRoot [ last ] (cs L.++ [ last ]) (ah base w)
      mk-fair {K = K} v ah (next {e} {_} {T} mk a b) w =
        late-fair v asRoot last (λ {c} mk′ w′ → ah mk′ (≺-trans {c} {cascade T e last ∙ []} {K} w′ w)) mk a b refl (ah (next mk a b) w)

      late-fair : ∀ {q q* e e* T m} → View q q* → ∀ b l → Ahd (cascade T e l ∙ []) q q* → Mk e e* → tick e < T → tick e* < T → instant m ≡ cascade T e* l
                → Order b (cascade T e l ∙ []) m q q* → Fr q q* b (cascade T e l ∙ []) m
      late-fair {e = e} {T = T} v b l ah mk a c im o = fair o (rw-link lk (late l mk a c im))
        (mkClears λ i {h} lv _ _ x x* → ord-down {b} [ sub x ] [ sub x* ] (sep-ord (cue-sep i (inj₁ (lv , refl)) mk im) b))
        (mkLanes λ i {h} {x} {ys} lv q → ⊥-elim (hot-off i (proj₁ (proj₂ lv)) mk (lane-inst {h = h} {sub x} {ys} q)))
        (λ i {h} {x} {ys} lv q _ → ⊥-elim (hot-off i (proj₁ (proj₂ lv)) mk (lane-inst {h = h} {sub x} {ys} q)))
        (λ i {h} {x} {ys} lv q → ⊥-elim (hot-off i (proj₁ (proj₂ lv)) mk (lane-inst {h = h} {sub x} {ys} q)))
        (λ { refl q* → ro (trans (sym im) q*) })
        where
          ro : ∀ {r*} → cascade T _ l ≡ cascade T r* l → Fr _ _ asRoot e r*
          ro refl = mk-fair v ah mk (past-tick e a)

    rw-fresh : ∀ {k m} → Rw k m → Fresh Ψ ρ N k
    rw-fresh (now {l} _ _ _) = fresh-ext [ l ] (free s)
    rw-fresh (late l mk _ _ _) = mkFresh λ i (_ , r , _) u → hot-off i r mk (led-inst u)

    -- A ROW SEEN, given its order and its creators'.
    rw-fair : ∀ {q q* k m} → View q q* → Rw k m → Ahd k q q* → Twin k m q q* → ∀ zs zs* → Fr q q* asRow (k ⊕ˡ zs) (m ⊕ˡ zs*)
    rw-fair {q} {q*} {k} {m} v r ah tw zs zs* = fair-ext zs zs* (rw-fresh r) (go r ah tw)
      where
        go : ∀ {k m} → Rw k m → Ahd k q q* → Twin k m q q* → Fr q q* asRow k m
        go (now {l} zs refl _)     ah tw = under-fair v asRow [ l ] zs tw
        go (late l mk a c im)      ah tw = late-fair v asRow l ah mk a c im tw

    -- WHAT SUBSCRIBES UNDER A ROW IS SEATED.
    rw-seat : ∀ {k m} → Rw k m → ∀ zs zs* → Seated Ψ ρ N (k ⊕ˡ zs) (m ⊕ˡ zs*)
    rw-seat (now {l} ws refl _) zs zs* = seat-dn zs zs* (seat-dn [ l ] ws s)
    rw-seat r@(late {m} {e} {e*} {T} l mk a c im) zs zs* = seat-dn zs zs* (seated
      (mkClears λ i {h} lv _ _ x x* → ord-down {asRow} [ sub x ] [ sub x* ] (sep-ord (cue-sep i (inj₁ (lv , refl)) mk im) asRow))
      (λ i {h} {x} {ys} lv q → ⊥-elim (hot-off i (proj₁ (proj₂ lv)) mk (lane-inst {h = h} {sub x} {ys} q)))
      (rw-fresh r)
      (λ { refl q* → ro (trans (sym im) q*) })
      (λ i cu → proj₁ (hots s i cu) , λ q q* → let F = proj₂ (hots s i cu) q q* in fair-to sees (sees F made) F)
      (cued s)
      (λ i {h} {_} {x} {ys} ws rh q → ⊥-elim (hot-off i rh mk (trans (lane-inst {h = h} {sub x} {ys} q) (inst-ˡ (cascade T e l ∙ []) ws)))))
      where
        sees : Sees Ψ ρ N p p* (cascade T e l ∙ []) m
        sees F _ = rw-twin F r
        ro : ∀ {r*} → cascade T e* l ≡ cascade T r* l → Fr (cascade T e l ∙ []) m asRoot e r*
        ro refl = mk-fair (view-at sees) (λ {a′} mk′ w → mk-row mk′ r (λ q → ≺-irrefl {a′} (subst (a′ ≺_) q w))) mk (past-tick e a)

    -- A ROW IN A HOT ROW'S LANE: the subscription is, and the hot row
    -- shown.
    rw-lane : ∀ {k m} → Rw k m → ∀ {X} (i : X ∈ Γ) {h e x ys} → Rows (lookup (ρ N) i) h e → k ≡ h ⊕ˡ (sub x ∷ ys) → Live Ψ ρ N i h × ψ (Ψ i N) h ⊑ m
    rw-lane (now {l} zs refl sh) i {h} {_} {x} {ys} r q =
      let lv = held s i {h} {_} {x} {ys} [ l ] r q
          (ys′ , e) = lane-up p [ l ] {h} {x} {ys} ns q
          (v* , ys* , e* , _) = in-lane s i {h} {x} {ys′} lv e
      in lv , ⊑-trans (subst (ψ (Ψ i N) h ⊑_) (sym e*) (⊑-⊕ˡ (ψ (Ψ i N) h) (sub v* ∷ ys*))) (⊑-⊕ˡ p* zs)
      where
        ns : NoSub [ l ]
        ns (here q′) = no-sub sh (sym q′)
    rw-lane (late l mk _ _ _) i {h} {_} {x} {ys} r q = ⊥-elim (hot-off i r mk (lane-inst {h = h} {sub x} {ys} q))

    -- A ROW CUTS EVERY HOT IN SCOPE AS ITS IMAGE DOES.
    rw-cut : (∀ {X} (i : X ∈ Γ) → Alike (Ψ i N) (Rows (lookup (ρ N) i)) p p*) → ∀ {k m} → Rw k m
           → ∀ {X} (i : X ∈ Γ) → Alike (Ψ i N) (Rows (lookup (ρ N) i)) k m
    rw-cut al (now {l} zs refl sh) i = alike-r* (alike-l (al i) l (λ _ _ e → no-sub sh e)) zs
    rw-cut al (late l mk _ _ im) i = alike
      (λ x un nlt → sep-lvl (cue-sep i (inj₁ ((_ , x , un , nlt) , refl)) mk im))
      (λ x pl → sep-placed (cue-sep i (inj₂ ((_ , x) , pl)) mk im))
      (λ {h} {_} {v} {ys} x q → ⊥-elim (hot-off i x mk (lane-inst {h = h} {sub v} {ys} q)))

    -- What is before the subscription cuts each row alike.
    rw-lvl : ∀ {q q* k m} → Lvl q q* p p* → q ≺ p → Rw k m → Lvl q q* k m
    rw-lvl {q} {q*} lv qp (now {l} zs refl _) = down {q} {q*} {p} {p*} lv qp (proj₁ lv qp) [ l ] zs
    rw-lvl {q} {q*} lv qp (late l mk a c im) =
      sep-lvl (sep-lt (bef q p qp (proj₁ (p-late mk a c))) (subst (instant q* ≺ⁱ_) (sym im) (bef q* p* (proj₁ lv qp) (proj₂ (p-late mk a c)))))
      where
        bef : ∀ x y {i} → x ≺ y → instant y ≺ⁱ i → instant x ≺ⁱ i
        bef x y {i} w h with triⁱ (instant x) (instant y)
        ... | inj₁ r        = transⁱ r h
        ... | inj₂ (inj₁ q) = subst (_≺ⁱ i) (sym q) h
        ... | inj₂ (inj₂ r) = ⊥-elim (≺-absurd {x} {y} w (instant-≺ y x r))

    -- A BOUNDARY'S PAIR, such a row past every listed one: over none,
    -- and another part's as each row is.
    rw-bd : ∀ {A} {L : EmissionSet A} {φ : Pos → Pos} {Late : Pos → Set} {z z*} → Rw z z* → (∀ {y} → Own L Late y → Rw y (φ y) × Past z y) → BdFair Ψ ρ N p p* L φ Late z z*
    rw-bd {z = z} {z*} rz own = bdFair
      (λ o zy → let (_ , _ , f , _) = rw-rw rz (proj₁ (own o)) (λ e → Past.off (proj₂ (own o)) (sym e)) in ⊥-elim (f zy))
      (λ o _ l ls l* ls* → let (ry , pa) = own o in
        rw-fair (view-at (λ {m} {u} {u*} F _ → ord-down {m} {u} {u*} (l ∷ ls) (l* ∷ ls*) (rw-twin F ry))) rz
          (λ {c} {c*} mk w → ord-down {asRoot} {c} {c*} (l ∷ ls) (l* ∷ ls*) (mk-row mk ry (Past.top pa mk w)))
          (ord-down {asRow} {z} {z*} (l ∷ ls) (l* ∷ ls*) (rw-rw rz ry (λ e → Past.off pa (sym e)))) [] [])
      (λ F _ → rw-twin F rz)
      (λ G → rw-fair (view-of (back G)) rz (λ mk _ → mk-twin (there′ G) mk) (twin-sym (rw-twin (there′ G) rz)) [] [])
      (λ i l zh → ⊥-elim (leads (rw-fresh rz) i l zh))
      (rw-link lk rz , clears (rw-seat rz [] []) , seat-lanes (rw-seat rz [] []))

------------------------------------------------------------------------
-- THE ORDER FACTS OF A LEAF: a record all of whose rows are such, none
-- put, no row at what made another, and each boundary such a row past
-- them.

leaf-rest : ∀ {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) {Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {p p*} (cs : List Label) (R : Rel Sp P Q p p*)
  → (∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → Unpinned e → ¬ Rel.Late R N k → Made.Rw p p* cs k (Rel.φ R N k))
  → (∀ N ⦃ _ : OkAt Sp N ⦄ {k l} → ¬ Rel.Put R N k l)
  → (∀ N ⦃ _ : OkAt Sp N ⦄ {k y e e′ c c*} → TR (P N) k e → TR (P N) y e′ → Made.Mk p p* cs c c* → c ≺ k → ¬ y ≡ c)
  → (∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (P N)) (Rel.Late R N)) (Rel.φ R N) (OwnPut (TR (P N)) (Rel.Put R N)) (Rel.Bd R N) (Rel.Bd* R N)
                               (λ z z* → Made.Rw p p* cs z z* × (∀ {y} → Own (TR (P N)) (Rel.Late R N) y → Made.Past p p* cs z y)))
  → Aligned Ψ ρ Sp p p* → LinkedOn Ψ ρ Sp p p* → Rest Ψ ρ R
leaf-rest {Γ} Ψ ρ {Sp} {P} {p = p} {p*} cs R rw np top bc al lk = record
  { linked = λ N x un nl → rw-link (proj₁ (lk N)) (rw N x un nl)
  ; cuts = λ N x sh → S.rw-cut N (λ i → al i N) (rw N x (shown-un sh) (shown-nl N x sh))
  ; seen = λ N _ lv qp → alike (λ x un nl → S.rw-lvl N lv qp (rw N x un nl)) (λ _ pl → ⊥-elim (np N (proj₁ pl)))
      (λ {k} {_} {v} {ys} x q → ⊥-elim (before-lane {_} {p} {k} {v} {ys} qp (Rel.after R x) q))
  ; bcorr-env = λ N → Inter.weakenX _ _ _ _ _ (λ { (rz , pa) → env-cut Ψ ρ N (S.rw-cut N (λ i → al i N) rz) , S.rw-bd N rz (λ { o@(_ , x , un , nl) → rw N x un nl , pa o }) }) (bc N)
  ; apart = λ N x x′ un un′ nl nl′ ne → let (_ , _ , _ , _ , f , _) = rw-rw (rw N x un nl) (rw N x′ un′ nl′) ne in f
  ; put-apart = λ N _ pl → ⊥-elim (np N pl)
  ; put-past = λ N _ _ _ _ pl → ⊥-elim (np N (proj₁ pl))
  ; twin = λ N F _ x un nl → S.rw-twin N F (rw N x un nl)
  ; put-ahead = λ N _ _ _ pl → ⊥-elim (np N pl)
  ; pin-fair = λ N _ _ pl → ⊥-elim (np N pl)
  ; pin-own = λ N _ _ _ _ pl → ⊥-elim (np N pl)
  ; fair-below = λ N x un nl → below N x un nl
  ; fair-apart = λ N G →
      (λ zs zs* x un nl _ → S.rw-fair N (S.view-of N (back G)) (rw N x un nl) (λ mk _ → S.mk-twin N (there′ G) mk) (twin-sym (S.rw-twin N (there′ G) (rw N x un nl))) zs zs*)
      , λ _ _ _ pl → ⊥-elim (np N pl)
  ; own-seat = λ N x un nl l ls l* ls* → S.rw-seat N (rw N x un nl) (l ∷ ls) (l* ∷ ls*)
  ; put-roots = λ N _ _ _ _ pl → ⊥-elim (np N pl)
  ; lanes = λ N x un nl i {h} {_} {v} {ys} → S.rw-lane N (rw N x un nl) i {h} {_} {v} {ys}
  ; put-lanes = λ N _ pl → ⊥-elim (np N pl) }
  where
    open Made p p* cs

    shown-nl : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → T (shownᵇ e) → ¬ Rel.Late R N k
    shown-nl N x sh = nl-ev (Rel.corr R N) x (λ { refl → sh })

    module S N ⦃ _ : OkAt Sp N ⦄ = Seen Ψ ρ N (proj₁ (lk N)) (seat-of lk N)

    -- A row seen from what subscribes under another.
    below : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (P N) y e → Unpinned e → ¬ Rel.Late R N y → ∀ l ls l* ls*
          → Parts Ψ ρ R N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    below N {y} xy uy ny l ls l* ls* =
      (λ {k} zs zs* x un nl ne → S.rw-fair N (S.view-at N (λ {m} {u} {u*} F _ → ord-down {m} {u} {u*} (l ∷ ls) (l* ∷ ls*) (S.rw-twin N F ry))) (rw N x un nl)
        (λ {c} {c*} mk w → ord-down {asRoot} {c} {c*} (l ∷ ls) (l* ∷ ls*) (mk-row mk ry (top N x xy mk w)))
        (ord-down {asRow} {k} {Rel.φ R N k} (l ∷ ls) (l* ∷ ls*)
          (rw-rw (rw N x un nl) ry ne)) zs zs*)
      , λ _ _ _ pl → ⊥-elim (np N pl)
      where ry = rw N xy uy ny
