{-# OPTIONS --safe --guardedness #-}

-- WHAT THE BATCHER'S READING IS WORTH, in one record (`Hears`): each value
-- of the run it batches read once, in order, in its instant; the instant
-- told over after its last value, once the run leaves it; and the run's
-- end told after every value.  A value past the end asked for by an emit
-- has a `begin` before it, asking again, so that end is never told.
module simultaneous.Heard where

open import Data.Empty using (⊥; ⊥-elim)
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
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Tree using (Obs)
open import denotation.Position using (Pos; Instant; lt; frame; cascade; root; instant; ix; last; sub; shutAt; isLt; lexi; _∙_;
  _⊕_; _≟ⁱ_)
open import denotation.Simultaneity using (ℕ-lt)
open import denotation.Events using (Timeline; ending; <ᵖ-part)
open import denotation.EmissionSet using (EmissionSet; Ev; out; skip; end; pin; Few; enter; ⟦_⟧; _≺_; _≼_; Superseded)
open import denotation.Read using (Visible)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≺→≼; ≼-refl; ≼-trans; ≼-split; ≼-or-≻; ≼-≺-≺; ≺-≼-≺)
open import denotation.Laws.Worlds using (InvAt; Hots; shut-after)
open import simultaneous.Heeded using (module Reading)
open import simultaneous.Place using (up-lane)
open import simultaneous.Told using (module Tell)
open import simultaneous.InstEmit using (value)
open import simultaneous.Instants using (_≺ⁱ_; ≺-instant; instant-≺; btw)
open import simultaneous.Keeps using (own-sub)
open import simultaneous.Listing using (Listing)
open import simultaneous.Ranks using (carry-before; before-rank)
open import simultaneous.Relations using (core; Rank; Before; Exits)
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.Spread using (under-≺; few-of; few-down; module Sp)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.Asking using (Asked; asked; ahead; ask-down)
open import simultaneous.Begun using (Ans; excused; answer; Found; module Found)
open import simultaneous.BegunOps using (IsBegin)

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
  (begun : ∀ {u} → core ≺ shutAt u → Ans (λ _ → ⊥) IsBegin u (enter (⟦ e₀ ⟧ []ᴬ) core))
  (listing : Listing (enter (⟦ e₀ ⟧ []ᴬ) core)) where
  open Tell (⟦ e₀ ⟧ []ᴬ) root I
  open Reading (⟦ e₀ ⟧ []ᴬ) root I

  private
    few-at : ∀ {q e} → X q e → Visible e → Few X q
    few-at = few-of (⟦ e₀ ⟧ []ᴬ) core

    dq-inst : ∀ c → instant (dq c) ≡ instant c
    dq-inst c = trans (cong instant (dq-under c)) (inst-⊕ c _)

    done-inst : ∀ c l → instant (dq c ⊕ [ l ]) ≡ instant c
    done-inst c l = trans (inst-⊕ (dq c) [ l ]) (dq-inst c)

    -- An emit's end is told in its instant.
    U : Pos → Pos
    U s = up-lane (tq s ⊕ [ ix 1 ])

    U-inst : ∀ s → instant (U s) ≡ instant s
    U-inst s = trans (inst-⊕ ((tq s ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) [ ix 1 ]) (trans (inst-⊕ (tq s ⊕ [ ix 1 ]) [ ix 0 ]) (trans (inst-⊕ (tq s) [ ix 1 ]) (inst-⊕ s [ sub g ])))

    unlike : ∀ {e e′ : Ev (IE A)} → e ≡ e′ → e ≢ e′ → ⊥
    unlike e ne = ne e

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
    after-row {q = q} (r-over {s} y nc) c-over x same with ≼-or-≻ (oq s) (rq q)
    ... | inj₂ h  = h
    ... | inj₁ le = ⊥-elim (begun u-past .Ans.answers x tt (ask-down {U s} q _ own-sub (subst (Asked (U s)) (rq-under q) waited)) λ
        { (excused ())
        ; (answer r) → again r })
      where
        s-U : tq s ≺ U s
        s-U = ≺-trans {tq s} {tq s ⊕ [ ix 1 ]} {U s} (≺-ext (tq s) []) (≺-trans {tq s ⊕ [ ix 1 ]} {(tq s ⊕ [ ix 1 ]) ⊕ [ ix 0 ]} {U s} (≺-ext (tq s ⊕ [ ix 1 ]) []) (≺-ext ((tq s ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) []))

        u-past : core ≺ shutAt (U s)
        u-past = ≺-trans {core} {U s} {shutAt (U s)} (≺-trans {core} {tq s} {U s} (≺-trans {core} {s} {tq s} (past y) (≺-ext s [])) s-U) (shut-after (U s))

        waited : Asked (U s) (rq q)
        waited = asked (trans same (sym (trans (cong instant (rq-under q)) (inst-⊕ q _)))) (≺→≼ {shutAt (U s)} {rq q} (≺-≼-≺ {shutAt (U s)} {oq s} {rq q} (≺-ext (shutAt (U s)) {ix 0} []) le))

        -- A `begin` told in between would have had the batch ask again.
        again : Found IsBegin (U s) X → ⊥
        again r = nc (tq k , _ , emit-in (r .Found.row) , ≺-trans {tq s} {U s} {tq k} s-U (≺-trans {U s} {k} {tq k} (r .Found.from) (≺-ext k [])) ,
                      ≺-trans {tq k} {shutAt (U s)} {oq s} (ahead {k} {U s} [] own-sub (r .Found.to)) (≺-ext (shutAt (U s)) {ix 0} []))
          where k = r .Found.at
    after-row (r-done y) c-done x _ = to-done x y

    -- The last emit of an instant among the rows listed.
    last-emit : ∀ {ι} ks → (∀ {k} → k ∈ ks → Σ (Ev (IE A)) (X k)) → ∀ {s i} → X s (out i) → instant s ≡ ι
              → Σ Pos λ s′ → Σ (IE A) λ i′ → X s′ (out i′) × instant s′ ≡ ι × (∀ {k j} → k ∈ ks → X k (out j) → instant k ≡ ι → ¬ s′ ≺ k) × s ≼ s′
    last-emit []       h {s} x e = s , _ , x , e , (λ ()) , ≼-refl {s}
    last-emit {ι} (k ∷ ks) h {s} {i} x e = go (h (here refl)) (instant k ≟ⁱ ι) (≼-or-≻ k s)
      where
        Best : Set
        Best = Σ Pos λ s′ → Σ (IE A) λ i′ → X s′ (out i′) × instant s′ ≡ ι × (∀ {k′ j} → k′ ∈ k ∷ ks → X k′ (out j) → instant k′ ≡ ι → ¬ s′ ≺ k′) × s ≼ s′

        rest : ∀ {s₀ i₀} → X s₀ (out i₀) → instant s₀ ≡ ι → s ≼ s₀ → (∀ {j} → X k (out j) → instant k ≡ ι → k ≼ s₀) → Best
        rest {s₀} x₀ e₀ le top with last-emit ks (λ m → h (there m)) x₀ e₀
        ... | s′ , i′ , x′ , e′ , f , le′ = s′ , i′ , x′ , e′ , (λ { (here refl) y ek h′ → top y ek (≼-≺-≺ {s₀} {s′} {k} le′ h′) ; (there m) → f m }) , ≼-trans {s} {s₀} {s′} le le′

        go : Σ (Ev (IE A)) (X k) → Dec (instant k ≡ ι) → k ≼ s ⊎ s ≺ k → Best
        go _           _       (inj₁ le) = rest x e (≼-refl {s}) λ _ _ → le
        go _           (no ne) (inj₂ _)  = rest x e (≼-refl {s}) λ _ ek → ⊥-elim (ne ek)
        go (out j , y) (yes p) (inj₂ h′) = rest y p (≺→≼ {s} {k} h′) λ _ _ → ≼-refl {k}
        go (skip , y)  (yes p) (inj₂ _)  = rest x e (≼-refl {s}) λ z _ → ⊥-elim (unlike (InvAt.func I z y) λ ())
        go (pin _ , y) (yes p) (inj₂ _)  = rest x e (≼-refl {s}) λ z _ → ⊥-elim (unlike (InvAt.func I z y) λ ())
        go (end , y)   (yes p) (inj₂ _)  = rest x e (≼-refl {s}) λ z _ → ⊥-elim (unlike (InvAt.func I z y) λ ())

    -- An instant with few rows before a later position, no end in it, is
    -- told over by its last emit.
    close : ∀ {q i w} → X q (out i) → Few X w → instant q ≺ⁱ instant w → (∀ {c} → X c end → instant c ≢ instant q) → Closer R q
    close {q} {w = w} x F h ne = go (last-emit (proj₁ lst) (λ m → proj₂ (proj₂ (proj₂ lst) m)) x refl)
      where
        lst = listing {w} F

        before : ∀ {z} → instant z ≡ instant q → z ≺ w
        before {z} e = instant-≺ z w (subst (_≺ⁱ instant w) (sym e) h)

        go : (Σ Pos λ s → Σ (IE A) λ i → X s (out i) × instant s ≡ instant q × (∀ {k j} → k ∈ proj₁ lst → X k (out j) → instant k ≡ instant q → ¬ s ≺ k) × q ≼ s) → Closer R q
        go (s , _ , y , same , top , _) = oq s , over , over-read y nc (few-down {v = oq s} {w} (≺→≼ {oq s} {w} (before {oq s} si)) F) run , c-over , si
          where
            si : instant (oq s) ≡ instant q
            si = trans (U-inst s) same

            -- What lies between the emit and its instant's end is of it.
            within : ∀ {k} → tq s ≺ k → k ≺ oq s → instant k ≡ instant q
            within {k} l l′ = trans (btw (tq s) k (oq s) l l′ (trans (inst-⊕ s [ sub g ]) (sym (U-inst s)))) (trans (inst-⊕ s [ sub g ]) same)

            run : Running (oq s)
            run {c} z h′ = ne z (trans (sym (dq-inst c)) (within {dq c} (≺-trans {tq s} {c} {dq c} (told-under z) (c-dq c)) h′))
              where
                told-under : ∀ {c} → X c end → tq s ≺ c
                told-under {c} z = under-≺ {X = X} (InvAt.flat I) {s} {c} [ sub g ] y z (val-end y z)

            nc : ¬ Superseded O (tq s) (oq s)
            nc (_ , _ , o , l , l′) with o-out o
            ... | c-emit {k} z = top (proj₁ (proj₂ lst) z (before {k} ki)) z ki (told-back y z l)
              where
                ki : instant k ≡ instant q
                ki = trans (sym (inst-⊕ k [ sub g ])) (within {tq k} l l′)
            ... | c-done {c} z = ne z (trans (sym (trans (cong instant (dp-under c)) (inst-⊕ c _))) (within {dp c} l l′))

    -- So is one left behind by a row with few before it, and no end.
    far : ∀ {q a k} → X q (out (value a)) → Few X k → (∀ {c} → X c end → k ≼ c) → instant q ≺ⁱ instant k → Closer R q
    far {q} {k = k} x F pr h = close x F h λ {c} y e → pr y (instant-≺ c k (subst (_≺ⁱ instant k) (sym e) h))

    -- A row read is in the instant of one shown.
    source : ∀ {k e} → RRow k e → Σ Pos λ q → Σ (Ev (IE A)) λ e′ → X q e′ × Visible e′ × instant q ≡ instant k
    source (r-emit {q} x)   = q , _ , x , tt , sym (trans (cong instant (rq-under q)) (inst-⊕ q _))
    source (r-over {q} x _) = q , _ , x , tt , sym (U-inst q)
    source (r-done {c} x)   = c , _ , x , tt , sym (done-inst c (ix 0))
    source (r-end {c} x)    = c , _ , x , tt , sym (done-inst c last)

    closer′ : ∀ {q a k e} → X q (out (value a)) → R k e → Visible e → instant q ≺ⁱ instant k → Closer R q
    closer′ {q} {k = k} x y v h with source (r-row y v)
    ... | q′ , _ , x′ , v′ , same = far {k = q′} x (few-at x′ v′) (vis-end x′ v′) (subst (instant q ≺ⁱ_) (sym same) h)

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
        go (inj₂ n) = close x (all (beyond q)) (beyond-past q) λ {c} y e → n (proj₁ (proj₂ lst) y (instant-≺ c (beyond q) (subst (_≺ⁱ instant (beyond q)) (sym e) (beyond-past q)))) y
        go (inj₁ (c , y)) with instant c ≟ⁱ instant q
        ... | yes e = told-done {q} y e
        ... | no ne = close x (all (beyond q)) (beyond-past q) λ {c′} y′ e → ne (trans (cong instant (one-end y y′)) e)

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
    ; val-in    = emit-read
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
      out-val (r-emit {q} x) = q , x , refl

      out-end : ∀ {y} → RRow y end → Σ Pos λ c → X c end
      out-end (r-end {c} x) = c , x
