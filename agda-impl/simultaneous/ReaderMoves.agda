{-# OPTIONS --safe --guardedness #-}

-- WHERE A JOIN ABOVE A WORLD'S ROW LIES: a reader joined above a row of a
-- world is a reader of that world, unless the join leads the world's
-- subscription or one of its hot rows (`reader-moves`); and no join of a
-- world's own reader leads its subscription (`off-world`).
module simultaneous.ReaderMoves where

open import Data.List using ([_]; _∷_)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import denotation.Position using (Pos; sub; ix; last; _⊕_)
open import denotation.EmissionSet using (_≺_)
open import denotation.Laws.Worlds using (W⁼; Real; world-after⁼; real-last; real-init; _⊑_; ⊑-snoc; ⊑-snoc⁺; ⊑-trans; ⊑-refl; ⊑-≼;
  ⊕-injʳ; inW; plain-sub; step≢root; shape; sh-root; sh-plain; sh-sub; sh-timer)
open import denotation.Laws.Worlds using (Ok; Plain; step; here; ⊑-cmp; ⊑-inside; ⊕-assoc; W; timer; join; ⊑-unit)
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-≺-≺; ≺-irrefl)

sub≢ix : ∀ {e n} → sub e ≡ ix n → ⊥
sub≢ix ()

sub≢last : ∀ {e} → sub e ≡ last → ⊥
sub≢last ()

-- A row below a sub step lies below what the step hangs on, unless the
-- step is the one it ends in.
sub-up : ∀ a b {e l} → (a ⊕ [ sub e ]) ⊑ (b ⊕ [ l ]) → (sub e ≡ l → ⊥) → (a ⊕ [ sub e ]) ⊑ b
sub-up a b hs nl with ⊑-snoc b hs
... | inj₁ h  = h
... | inj₂ eq = ⊥-elim (nl (⊕-injʳ a b eq))

-- NO JOIN OF A STREAM'S OWN WORLD LIES ABOVE IT: the joined reader is
-- past the stream, and the join is past its reader.
off-world : ∀ {H p h e₁} → Real p → W⁼ H p e₁ → e₁ ≺ h → (h ⊕ [ sub e₁ ]) ⊑ p → ⊥
off-world {p = p} {h} {e₁} rp w lt (zs , eq) =
  ≺-irrefl {p} (≺-≼-≺ {p} {h} {p} (≼-≺-≺ {p} {e₁} {h} (world-after⁼ w re) lt) (⊑-≼ (⊑-trans (⊑-snoc⁺ h) (zs , eq))))
  where
    re : Real e₁
    re = real-last h (real-init (h ⊕ [ sub e₁ ]) zs (subst Real eq rp))

-- NO JOIN OF A WORLD'S READER LIES ABOVE A ROW A PLAIN STEP BELOW THE
-- WORLD'S SUBSCRIPTION: above the step it leads the subscription, and
-- below it the reader's hot row lies in the world.
off-plain : ∀ {H p h e₁ l} → Ok H p → H h → W⁼ H p e₁ → e₁ ≺ h → Plain l → ∀ zs → (h ⊕ [ sub e₁ ]) ⊑ (p ⊕ (l ∷ zs)) → ⊥
off-plain {p = p} {h} {e₁} {l} ok hh w lt pl zs hz with ⊑-cmp (h ⊕ [ sub e₁ ]) (p ⊕ [ l ]) hz (zs , sym (⊕-assoc p [ l ] zs))
... | inj₁ hl = off-world (proj₁ ok) w lt (sub-up h p hl (λ eq → plain-sub pl (sym eq)))
... | inj₂ lh with ⊑-snoc h lh
...   | inj₂ eq  = plain-sub pl (⊕-injʳ p h eq)
...   | inj₁ lh′ = proj₂ ok hh (step here pl) (⊑-inside lh′)

-- WHAT LEADS A WORLD POSITION, with the join a hot lead hangs on: the
-- subscription, the row then below it, a world position, or a hot row
-- the world joins below the lead and at or above the row.
data Hop (H : Pos → Set) (b w x : Pos) : Set where
  h-root : w ⊑ b → b ⊑ x → Hop H b w x
  h-in   : W H b w → Hop H b w x
  h-hot  : ∀ {g e} → H g → W⁼ H b e → e ≺ g → w ⊑ g → (g ⊕ [ sub e ]) ⊑ x → Hop H b w x

hop-up : ∀ {H b w x x′} → x ⊑ x′ → Hop H b w x → Hop H b w x′
hop-up xx (h-root r bx)         = h-root r (⊑-trans bx xx)
hop-up _  (h-in v)              = h-in v
hop-up xx (h-hot hh v lt r jx)  = h-hot hh v lt r (⊑-trans jx xx)

mutual
  hop : ∀ {H b x w} → W⁼ H b x → w ⊑ x → Hop H b w x
  hop here    le = h-root le (⊑-refl _)
  hop (inW v) le = hop′ v le

  hop′ : ∀ {H b x w} → W H b x → w ⊑ x → Hop H b w x
  hop′ (step {x′} v pl) le with ⊑-snoc x′ le
  ... | inj₁ le′  = hop-up (⊑-snoc⁺ x′) (hop v le′)
  ... | inj₂ refl = h-in (step v pl)
  hop′ (timer t v lt pl) le with ⊑-unit _ le
  ... | refl = h-in (timer t v lt pl)
  hop′ (join {g} (inj₁ hh) v eh) le with ⊑-snoc g le
  ... | inj₁ le′  = h-hot hh v eh le′ (⊑-refl _)
  ... | inj₂ refl = h-in (join (inj₁ hh) v eh)
  hop′ (join {g} (inj₂ u) v eh) le with ⊑-snoc g le
  ... | inj₁ le′  = hop-up (⊑-snoc⁺ g) (hop′ u le′)
  ... | inj₂ refl = h-in (join (inj₂ u) v eh)

-- A READER JOINED ABOVE A ROW OF A WORLD IS A READER OF THAT WORLD,
-- unless the join leads the world's subscription, or lies at or above a
-- hot row the world joins on the way to the row: a join in the world
-- names a reader of it.
data Above (H : Pos → Set) (b h e₁ y : Pos) : Set where
  a-root : (h ⊕ [ sub e₁ ]) ⊑ b → Above H b h e₁ y
  a-in   : W⁼ H b e₁ → Above H b h e₁ y
  a-hot  : ∀ {g e₂} → H g → W⁼ H b e₂ → e₂ ≺ g → (h ⊕ [ sub e₁ ]) ⊑ g → (g ⊕ [ sub e₂ ]) ⊑ y → Above H b h e₁ y

reader-hop : ∀ {H b y h e₁} → W⁼ H b y → (h ⊕ [ sub e₁ ]) ⊑ y → Above H b h e₁ y
reader-hop {H} {b} {h = h} {e₁} wy le with hop wy le
... | h-root r _            = a-root r
... | h-hot hh v lt r jx    = a-hot hh v lt r jx
... | h-in v with shape (inW v)
...   | sh-root eq           = a-root (subst ((h ⊕ [ sub e₁ ]) ⊑_) eq (⊑-refl (h ⊕ [ sub e₁ ])))
...   | sh-plain {x} _ pl eq = ⊥-elim (plain-sub pl (sym (⊕-injʳ h x eq)))
...   | sh-sub {x} we eq with ⊕-injʳ h x eq
...     | refl = a-in we
reader-hop {h = h} wy le | h-in v | sh-timer _ eq = ⊥-elim (step≢root h _ eq)

reader-moves : ∀ {H b y h e₁} → W⁼ H b y → (h ⊕ [ sub e₁ ]) ⊑ y → (∀ {h′} → H h′ → (h ⊕ [ sub e₁ ]) ⊑ h′ → ⊥)
             → (h ⊕ [ sub e₁ ]) ⊑ b ⊎ W⁼ H b e₁
reader-moves wy le nh with reader-hop wy le
... | a-root r              = inj₁ r
... | a-in we               = inj₂ we
... | a-hot hh _ _ r _      = ⊥-elim (nh hh r)
