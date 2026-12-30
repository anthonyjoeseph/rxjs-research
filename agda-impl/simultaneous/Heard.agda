{-# OPTIONS --safe --guardedness #-}

-- WHAT THE BATCHER'S READING IS WORTH, in one record (`Hears`): each value
-- of the run it batches read once, in order, in its instant; the instant
-- told over after its last value, once the run leaves it; and the run's
-- end told after every value.
module simultaneous.Heard where

open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (T)
open import Data.Bool.Properties using (T-≡)
open import Data.Nat using (ℕ; suc)
open import Data.Nat.Properties using (<-irrefl; n<1+n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs)
open import denotation.Position using (Pos; Instant; lt; frame; cascade; root; instant; ix; last; sub; shut; round; isLt; lexi; _∙_;
  _⊕_; _≟ⁱ_)
open import denotation.Simultaneity using (ℕ-lt)
open import denotation.Events using (Timeline; ending; <ᵖ-part)
open import denotation.EmissionSet using (EmissionSet; Ev; out; skip; end; pin; Few; enter; ⟦_⟧; _≺_; _≼_)
open import denotation.Read using (Visible)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≺→≼; ≼-split; ≼-or-≻; ≼-≺-≺)
open import denotation.Laws.Worlds using (InvAt; Hots)
open import simultaneous.Heeded using (up-lane; module Reading)
open import simultaneous.Told using (module Tell)
open import simultaneous.InstEmit using (value; begin)
open import simultaneous.Instants using (_≺ⁱ_; triⁱ; frame-least; ≺-instant; instant-≺; btw; frame-below)
open import simultaneous.Keeps using (own-sub)
open import simultaneous.Led using (few-of; under-≺)
open import simultaneous.Listing using (Listing)
open import simultaneous.Ranks using (carry-before; before-rank)
open import simultaneous.Readings using (core)
open import simultaneous.Relations using (Rank; Before; Exits)
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.Spread using (few-down; module Sp)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.Unshut using (Early; early-shut; early-frame)

open Elaborate {C = Timeline} ending using (IE; Read; emit; over; done; reads)

-- What releases the values held.
data Closing {A : Set} : Read A → Set where
  c-over : Closing over
  c-done : Closing done

-- `q`'s instant, told over.
Closer : ∀ {A} → EmissionSet (Read A) → Pos → Set
Closer {A} R q = Σ Pos λ z → Σ (Read A) λ r → R z (out r) × Closing r × instant z ≡ instant q

record Hears {A : Set} (X : EmissionSet (IE A)) (R : EmissionSet (Read A)) : Set where
  field
    rq        : Pos → Pos
    rq-inst   : ∀ q → instant (rq q) ≡ instant q
    rq-mono   : ∀ {q e q′ e′} → X q e → X q′ e′ → q ≺ q′ → rq q ≺ rq q′
    val-in    : ∀ {q a} → X q (out (value a)) → R (rq q) (out (emit (value a)))
    val-out   : ∀ {k a} → R k (out (emit (value a))) → Σ Pos λ q → X q (out (value a)) × k ≡ rq q
    after     : ∀ {z r q a} → R z (out r) → Closing r → X q (out (value a)) → instant z ≡ instant q → rq q ≺ z
    closer    : ∀ {q a k e} → X q (out (value a)) → R k e → Visible e → instant q ≺ⁱ instant k → Closer R q
    closing   : ∀ {q a} → X q (out (value a)) → Exits X q → Closer R q
    at-end    : ∀ {c} → X c end → Σ Pos λ z → Σ Pos λ y → R z (out done) × R y end × z ≺ y × (∀ {q a} → X q (out (value a)) → rq q ≺ z)
    end-out   : ∀ {y} → R y end → Σ Pos λ c → X c end
    rank-same : ∀ {q a n m} → X q (out (value a)) → Rank X q n → Rank R (rq q) m → n ≡ m

------------------------------------------------------------------------
-- A position past every instant met

timeOf : Instant → ℕ
timeOf frame           = 0
timeOf (cascade t _ _) = t

-- Past `c`, in a later instant.
beyond : Pos → Pos
beyond (i ∙ _) = cascade (suc (timeOf i)) root last ∙ []

beyond-past : ∀ c → instant c ≺ⁱ instant (beyond c)
beyond-past c = ≺-instant c (beyond c) (past c) (other c)
  where
    bump : ∀ {c r s} → c ≡ lt → T (isLt (lexi (lexi c r) s))
    bump refl = tt

    past : ∀ c → c ≺ beyond c
    past (frame ∙ _)         = tt
    past (cascade t e l ∙ p) = bump (ℕ-lt (n<1+n t))

    other : ∀ c → instant c ≢ instant (beyond c)
    other (cascade t e l ∙ _) eq = <-irrefl (cong timeOf eq) (n<1+n t)

------------------------------------------------------------------------
-- The reading's worth

module Hearing {A : Set} (e₀ : Obs Timeline [] (IE A)) (I : InvAt (Hots []ᴬ) core (enter (⟦ e₀ ⟧ []ᴬ) core))
  (early : ∀ {q e} → enter (⟦ e₀ ⟧ []ᴬ) core q e → Visible e → Early q)
  (led : ∀ {y e} → enter (⟦ e₀ ⟧ []ᴬ) core y e → Visible e → frame ≺ⁱ instant y → Σ Pos λ s → enter (⟦ e₀ ⟧ []ᴬ) core s (out begin) × instant s ≡ instant y)
  (listing : Listing (enter (⟦ e₀ ⟧ []ᴬ) core)) where
  open Tell e₀ I
  open Reading e₀ I

  private
    few-at : ∀ {q e} → X q e → Visible e → Few X q
    few-at = few-of d core

    dq-inst : ∀ c → instant (dq c) ≡ instant c
    dq-inst c = trans (cong instant (dq-under c)) (inst-⊕ c _)

    done-inst : ∀ c l → instant (dq c ⊕ [ l ]) ≡ instant c
    done-inst c l = trans (inst-⊕ (dq c) [ l ]) (dq-inst c)

    -- A begin's end is told in its instant.
    U : Pos → Pos
    U s = up-lane (tq s ⊕ [ ix 1 ])

    U-inst : ∀ s → instant (U s) ≡ instant s
    U-inst s = trans (inst-⊕ ((tq s ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) [ ix 1 ]) (trans (inst-⊕ (tq s ⊕ [ ix 1 ]) [ ix 0 ]) (trans (inst-⊕ (tq s) [ ix 1 ]) (inst-⊕ s [ sub g ])))

    val-end : ∀ {q v c} → X q (out v) → X c end → q ≺ c
    val-end {q} {c = c} x y with ≼-split {q} {c} (vis-end x tt y)
    ... | inj₁ h    = h
    ... | inj₂ refl with InvAt.func I x y
    ...   | ()

    -- Every value is read before the end is told.
    to-done : ∀ {q v c} → X q (out v) → X c end → rq q ≺ (dq c ⊕ [ ix 0 ])
    to-done {q} {c = c} x y =
      ≺-trans {rq q} {c} {dq c ⊕ [ ix 0 ]} (subst (_≺ c) (sym (rq-under q)) (under-≺ {X = X} (InvAt.flat I) {q} {c} _ x y (val-end x y)))
        (≺-trans {c} {dq c} {dq c ⊕ [ ix 0 ]} (c-dq c) (≺-ext (dq c) []))

    after-row : ∀ {z r q a} → RRow z (out r) → Closing r → X q (out (value a)) → instant z ≡ instant q → rq q ≺ z
    after-row {q = q} (r-over {s} _) c-over x same =
      subst₂ _≺_ (sym (rq-under q)) (cong (λ i → i ∙ (shut (round (U s)) (U s) ∷ ix 0 ∷ [])) (sym same)) (early-shut {q} (sub g) (ix 1 ∷ ix 0 ∷ []) own-sub (early x tt))
    after-row {q = q} r-frm c-over x same =
      subst (_≺ qh) (sym (rq-under q)) (early-frame {q} (sub g ∷ ix 1 ∷ ix 0 ∷ []) {0} {ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 0 ∷ []} (sym same) (early x tt))
    after-row (r-done y) c-done x _ = to-done x y

    -- An instant with few rows before its positions, no end in it, is told over.
    close : ∀ {q a} → X q (out (value a)) → (∀ z → instant z ≡ instant q → Few X z) → (∀ {c} → X c end → instant c ≢ instant q) → Closer R q
    close {q} x F ne with instant q ≟ⁱ frame
    ... | yes f = qh , over , frame-read (F qh (sym f)) (λ {c} y h → ne y (trans (trans (sym (dq-inst c)) (frame-below {dq c} {qh} h refl)) (sym f))) , c-over , sym f
    ... | no nf with led x tt (past-frame nf)
      where
        past-frame : ∀ {i} → i ≢ frame → frame ≺ⁱ i
        past-frame {i} nf with triⁱ frame i
        ... | inj₁ h         = h
        ... | inj₂ (inj₁ e)  = ⊥-elim (nf (sym e))
        ... | inj₂ (inj₂ h)  = ⊥-elim (frame-least h)
    ...   | s , b , same = oq s , over , over-read b (F (oq s) si) run , c-over , si
      where
        si : instant (oq s) ≡ instant q
        si = trans (U-inst s) same
        run : Running (oq s)
        run {c} y h = ne y (trans (sym (dq-inst c)) (btw q (dq c) (oq s) (≼-≺-≺ {q} {c} {dq c} (vis-end x tt y) (c-dq c)) h (sym si)))

    -- So is one left behind by a row with few before it, and no end.
    far : ∀ {q a k} → X q (out (value a)) → Few X k → (∀ {c} → X c end → k ≼ c) → instant q ≺ⁱ instant k → Closer R q
    far {q} {k = k} x F pr h = close x
      (λ z e → few-down {v = z} {k} (≺→≼ {z} {k} (instant-≺ z k (subst (_≺ⁱ instant k) (sym e) h))) F)
      (λ {c} y e → pr y (instant-≺ c k (subst (_≺ⁱ instant k) (sym e) h)))

    -- A row read is of the frame, or in the instant of one shown.
    source : ∀ {k e} → RRow k e → instant k ≡ frame ⊎ Σ Pos λ q → Σ (Ev (IE A)) λ e′ → X q e′ × Visible e′ × instant q ≡ instant k
    source (r-val {q} x)     = inj₂ (q , _ , x , tt , sym (trans (cong instant (rq-under q)) (inst-⊕ q _)))
    source (r-beg {q} x by)  = inj₂ (q , _ , x , tt , sym (proj₂ by))
    source (r-over {q} x)    = inj₂ (q , _ , x , tt , sym (U-inst q))
    source r-frm             = inj₁ refl
    source (r-done {c} x)    = inj₂ (c , _ , x , tt , sym (done-inst c (ix 0)))
    source (r-end {c} x)     = inj₂ (c , _ , x , tt , sym (done-inst c last))

    closer′ : ∀ {q a k e} → X q (out (value a)) → R k e → Visible e → instant q ≺ⁱ instant k → Closer R q
    closer′ {q} {k = k} x y v h with source (r-row y v)
    ... | inj₁ f = ⊥-elim (frame-least (subst (instant q ≺ⁱ_) f h))
    ... | inj₂ (q′ , _ , x′ , v′ , same) = far {k = q′} x (few-at x′ v′) (vis-end x′ v′) (subst (instant q ≺ⁱ_) (sym same) h)

    told-done : ∀ {q c} → X c end → instant c ≡ instant q → Closer R q
    told-done {c = c} y e = dq c ⊕ [ ix 0 ] , done , done-read y , c-done , trans (done-inst c (ix 0)) e

    -- Whether an end is listed.
    seek : ∀ ks → (∀ {k} → k ∈ ks → Σ (Ev (IE A)) (X k)) → (Σ Pos λ c → X c end) ⊎ (∀ {c} → c ∈ ks → ¬ X c end)
    seek []       _ = inj₂ λ ()
    seek (k ∷ ks) h with h (here refl) | seek ks (λ i → h (there i))
    ... | _ , _   | inj₁ e = inj₁ e
    ... | e , x   | inj₂ n = by-ev e x
      where
        by-ev : ∀ e → X k e → (Σ Pos λ c → X c end) ⊎ (∀ {c} → c ∈ k ∷ ks → ¬ X c end)
        not : ∀ {e} → X k e → e ≢ end → (Σ Pos λ c → X c end) ⊎ (∀ {c} → c ∈ k ∷ ks → ¬ X c end)
        not x ne = inj₂ λ { (here refl) y → ne (InvAt.func I x y) ; (there i) y → n i y }
        by-ev end     x = inj₁ (k , x)
        by-ev (out _) x = not x λ ()
        by-ev skip    x = not x λ ()
        by-ev (pin _) x = not x λ ()

    closing′ : ∀ {q a} → X q (out (value a)) → Exits X q → Closer R q
    closing′ {q} x (inj₁ (k , e , ((y , pr) , F) , qk , why)) with instant q ≟ⁱ instant k
    ... | no ne    = far {k = k} x F pr (≺-instant q k qk ne)
    ... | yes same with why
    ...   | inj₁ ne   = ⊥-elim (ne (sym same))
    ...   | inj₂ refl = told-done {q} y (sym same)
    closing′ {q} x (inj₂ (ks , h)) = go (seek (proj₁ lst) (λ i → proj₂ (proj₂ (proj₂ lst) i)))
      where
        fq = few-at x tt

        all : ∀ z → Few X z
        all z = q ∷ (proj₁ fq ++ ks) , λ {k} y _ → pick {k} y
          where
            pick : ∀ {k e} → X k e → k ∈ q ∷ (proj₁ fq ++ ks)
            pick {k} y with ≼-or-≻ q k
            ... | inj₂ kq = there (∈-++⁺ˡ (proj₂ fq y kq))
            ... | inj₁ le with ≼-split {q} {k} le
            ...   | inj₂ refl = here refl
            ...   | inj₁ qk   = there (∈-++⁺ʳ (proj₁ fq) (proj₁ (h y qk)))

        lst = listing {beyond q} (all (beyond q))

        go : (Σ Pos λ c → X c end) ⊎ (∀ {c} → c ∈ proj₁ lst → ¬ X c end) → Closer R q
        go (inj₂ n) = close x (λ z _ → all z) λ {c} y e → n (proj₁ (proj₂ lst) y (instant-≺ c (beyond q) (subst (_≺ⁱ instant (beyond q)) (sym e) (beyond-past q)))) y
        go (inj₁ (c , y)) with instant c ≟ⁱ instant q
        ... | yes e = told-done {q} y e
        ... | no ne = close x (λ z _ → all z) λ {c′} y′ e → ne (trans (cong instant (one-end y y′)) e)

    -- An instant before a value read is one before the value.
    back : ∀ {q i} → Before R (rq q) i → Before X q i
    back {q} (ne , inj₁ f) = (λ e → ne (trans e (sym (trans (cong instant (rq-under q)) (inst-⊕ q _))))) , inj₁ f
    back {q} {i} (ne , inj₂ (k , e , y , h , eq)) = ne′ , go (Sp.home r-sp (proj₁ y))
      where
        same : instant (rq q) ≡ instant q
        same = trans (cong instant (rq-under q)) (inst-⊕ q _)

        ne′ : i ≢ instant q
        ne′ e = ne (trans e (sym same))

        go : instant k ≡ frame ⊎ (Σ Pos λ q′ → Σ (Ev (IE A)) λ e′ → X q′ e′ × instant q′ ≡ instant k) → i ≡ frame ⊎ Σ Pos λ q′ → Σ (Ev (IE A)) λ e′ → X q′ e′ × q′ ≺ q × instant q′ ≡ i
        go (inj₁ f) = inj₁ (trans (sym eq) f)
        go (inj₂ (q′ , e′ , x , s)) = inj₂ (q′ , e′ , x , instant-≺ q′ q (subst₂ _≺ⁱ_ (sym s) same (≺-instant k (rq q) h λ e″ → ne (trans (sym eq) e″))) , trans s eq)

  hears : Hears X R
  hears = record
    { rq        = rq
    ; rq-inst   = λ q → trans (cong instant (rq-under q)) (inst-⊕ q _)
    ; rq-mono   = λ {q} {_} {q′} x x′ h → ≺-trans {rq q} {q′} {rq q′} (subst (_≺ q′) (sym (rq-under q)) (under-≺ {X = X} (InvAt.flat I) {q} {q′} _ x x′ h))
                                                  (subst (q′ ≺_) (sym (rq-under q′)) (≺-ext q′ _))
    ; val-in    = val-in
    ; val-out   = λ y → out-val (r-row y tt)
    ; after     = λ y → after-row (r-row y tt)
    ; closer    = closer′
    ; closing   = closing′
    ; at-end    = λ {c} x → dq c ⊕ [ ix 0 ] , dq c ⊕ [ last ] , done-read x , end-read x ,
                            Equivalence.from T-≡ (<ᵖ-part (dq c) {ix 0} {last} [] [] refl) , λ y → to-done y x
    ; end-out   = λ y → out-end (r-row y tt)
    ; rank-same = λ {q} x rx rr → before-rank {t = X} {t′ = R} {q = q} {rq q}
                    (carry-before (λ y h → own-read y x tt h) (sym (trans (cong instant (rq-under q)) (inst-⊕ q _)))) (back {q}) rx rr
    }
    where
      out-val : ∀ {k a} → RRow k (out (emit (value a))) → Σ Pos λ q → X q (out (value a)) × k ≡ rq q
      out-val (r-val {q} x) = q , x , refl

      out-end : ∀ {y} → RRow y end → Σ Pos λ c → X c end
      out-end (r-end {c} x) = c , x
