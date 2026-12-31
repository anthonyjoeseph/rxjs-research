{-# OPTIONS --safe --guardedness #-}

-- WHO IS TOLD THEIR INSTANT'S END, AND WHEN.  A position `u` that asks for
-- its instant's end is told at `shutAt u`.  A step taken below a position
-- before `shutAt u` is before it too (`ahead`), so work at or past it
-- comes from work at or past it (`ask-down`); and who asks later is told
-- later (`shut-mono`).
module simultaneous.Asking where

open import Data.Bool using (T)
open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.Nat using (ℕ; zero; suc)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import denotation.Position using (Pos; Path; Cmp; lt; eq; gt; ix; sub; last; shut; shutAt; round; instant; isLt; lexi; cmpℕ; cmpInstant; cmpPath; cmpPos; _∙_; _⊕_)
open import denotation.Events using (<ᵖ-apart; <ᵖ-part)
open import denotation.Simultaneity using (reflⁱ; isLt-lt)
open import denotation.EmissionSet using (_≺_; _≼_)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-≼-≺; ≼-≺-≺; ≼-or-≻; ≼-split)
open import denotation.Laws.Worlds using (⊕-assoc)
open import simultaneous.Heeded using (up-lane; low-lane)
open import simultaneous.Instants using (btw)
open import simultaneous.Keeps using (Own; own-ix; own-last; own-sub)
open import simultaneous.TakeCut using (inst-⊕)

ahead : ∀ {p u l} zs → Own l → p ≺ shutAt u → (p ⊕ (l ∷ zs)) ≺ shutAt u
ahead {i ∙ []} {j ∙ q} zs o h with cmpInstant i j
ahead {i ∙ []} zs own-ix   h | lt = tt
ahead {i ∙ []} zs own-last h | lt = tt
ahead {i ∙ []} zs own-sub  h | lt = tt
ahead {i ∙ []} zs own-ix   h | eq = tt
ahead {i ∙ []} zs own-last h | eq = tt
ahead {i ∙ []} zs own-sub  h | eq = tt
ahead {i ∙ []} zs o        () | gt
ahead {p@(i ∙ (x ∷ xs))} {u} {l} zs o h = Equivalence.from T-≡ (<ᵖ-apart p (shutAt u) (l ∷ zs) (Equivalence.to T-≡ h) (apart xs h))
  where
    apart : ∀ xs → (i ∙ (x ∷ xs)) ≺ shutAt u → ∀ ys → shutAt u ≡ (i ∙ (x ∷ xs)) ⊕ ys → ⊥
    apart []       h []       e = ≺-irrefl {shutAt u} (subst (_≺ shutAt u) (sym e) h)
    apart []       h (_ ∷ _)  ()
    apart (_ ∷ _)  h ys       ()

-- Work in `u`'s instant, at or past its end.
record Asked (u y : Pos) : Set where
  constructor asked
  field
    same : instant u ≡ instant y
    past : shutAt u ≼ y
open Asked

ask-down : ∀ {u} p {l} zs → Own l → Asked u (p ⊕ (l ∷ zs)) → Asked u p
ask-down {u} p {l} zs o (asked s h) = asked (trans s (inst-⊕ p (l ∷ zs))) λ below → h (ahead {p} {u} zs o below)

-- What lies between an end and such work is such work.
ask-mid : ∀ {u k y} → shutAt u ≼ k → k ≺ y → Asked u y → Asked u k
ask-mid {u} {k} {y} le ky (asked s _) with ≼-split {shutAt u} {k} le
... | inj₁ h    = asked (sym (btw (shutAt u) k y h ky s)) le
... | inj₂ refl = asked refl le

------------------------------------------------------------------------
-- Who asks later is told later

private
  zero-first : ∀ m {c} → c ≡ lt → lexi (cmpℕ 0 m) c ≡ lt
  zero-first zero    h = h
  zero-first (suc _) _ = refl

  same-inst : ∀ i {c} → lexi (cmpInstant i i) c ≡ lt → c ≡ lt
  same-inst i h rewrite reflⁱ i = h

  rounds : ∀ i p q → cmpPos (i ∙ p) (i ∙ q) ≡ lt → lexi (cmpℕ (round (i ∙ p)) (round (i ∙ q))) (cmpPos (i ∙ p) (i ∙ q)) ≡ lt
  rounds i []              q h = zero-first (round (i ∙ q)) h
  rounds i p@(ix _ ∷ _)    q h = zero-first (round (i ∙ q)) h
  rounds i p@(sub _ ∷ _)   q h = zero-first (round (i ∙ q)) h
  rounds i p@(last ∷ _)    q h = zero-first (round (i ∙ q)) h
  rounds i (shut n a ∷ p) []          h with same-inst i h
  ... | ()
  rounds i (shut n a ∷ p) (ix _ ∷ q)  h with same-inst i h
  ... | ()
  rounds i (shut n a ∷ p) (sub _ ∷ q) h with same-inst i h
  ... | ()
  rounds i (shut n a ∷ p) (last ∷ q)  h with same-inst i h
  ... | ()
  rounds i (shut n a ∷ p) (shut m b ∷ q) h = go (cmpℕ n m) (same-inst i h) h
    where
      go : ∀ c {d e f} → lexi (lexi c d) e ≡ lt → f ≡ lt → lexi c f ≡ lt
      go lt _  _ = refl
      go eq _  g = g
      go gt () _

shut-mono : ∀ i p q → (i ∙ p) ≺ (i ∙ q) → shutAt (i ∙ p) ≺ shutAt (i ∙ q)
shut-mono i p q h = Equivalence.from T-≡ (cong isLt (cong₂ lexi (reflⁱ i) (cong (λ c → lexi c eq) (rounds i p q (isLt-lt (Equivalence.to T-≡ h))))))

-- Told at or past `u`'s end, a batch had asked after `u` did, and passed
-- its emit on after it asked.
passed-after : ∀ s u l → Own l → Asked u (shutAt (up-lane s) ⊕ [ l ]) → u ≺ (low-lane s ⊕ [ ix 0 ])
passed-after s@(i ∙ p) u@(j ∙ q) l o a@(asked refl _) with ≼-or-≻ (low-lane s ⊕ [ ix 0 ]) u
... | inj₂ h  = h
... | inj₁ le = ⊥-elim (past (ask-down {u} (shutAt (up-lane s)) [] o a) (shut-mono i _ q (≺-≼-≺ {up-lane s} {low-lane s ⊕ [ ix 0 ]} {u} first le)))
  where
    first : up-lane s ≺ (low-lane s ⊕ [ ix 0 ])
    first = subst (_≺ (low-lane s ⊕ [ ix 0 ])) (sym (⊕-assoc s [ ix 0 ] [ ix 1 ]))
              (subst ((s ⊕ (ix 0 ∷ ix 1 ∷ [])) ≺_) (sym (trans (cong (_⊕ [ ix 0 ]) (⊕-assoc s [ ix 1 ] [ ix 1 ])) (⊕-assoc s (ix 1 ∷ ix 1 ∷ []) [ ix 0 ])))
                (Equivalence.from T-≡ (<ᵖ-part s {ix 0} {ix 1} [ ix 1 ] (ix 1 ∷ ix 0 ∷ []) refl)))
