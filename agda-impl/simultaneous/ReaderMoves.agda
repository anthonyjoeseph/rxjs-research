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

open import denotation.Position using (sub; ix; last; _⊕_)
open import denotation.EmissionSet using (_≺_)
open import denotation.Laws.Worlds using (W⁼; Real; world-after⁼; real-last; real-init; _⊑_; ⊑-snoc; ⊑-snoc⁺; ⊑-trans; ⊑-refl; ⊑-≼;
  ⊕-injʳ; inW; plain-sub; step≢root; lead; l-root; l-in; l-hot; shape; sh-root; sh-plain; sh-sub; sh-timer)
open import denotation.Laws.Worlds using (Ok; Plain; step; here; ⊑-cmp; ⊑-inside; ⊕-assoc)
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

-- A READER JOINED ABOVE A ROW OF A WORLD IS A READER OF THAT WORLD,
-- unless the join leads the world's subscription or one of its hot rows:
-- what leads a world position is the subscription, a world position, or
-- a hot row, and a join in the world names a reader of it.
reader-moves : ∀ {H b y h e₁} → W⁼ H b y → (h ⊕ [ sub e₁ ]) ⊑ y → (∀ {h′} → H h′ → (h ⊕ [ sub e₁ ]) ⊑ h′ → ⊥)
             → (h ⊕ [ sub e₁ ]) ⊑ b ⊎ W⁼ H b e₁
reader-moves {H} {b} {h = h} {e₁} wy le nh with lead wy le
... | l-root r   = inj₁ r
... | l-hot hh r = ⊥-elim (nh hh r)
... | l-in v with shape (inW v)
...   | sh-root eq           = inj₁ (subst ((h ⊕ [ sub e₁ ]) ⊑_) eq (⊑-refl (h ⊕ [ sub e₁ ])))
...   | sh-plain {x} _ pl eq = ⊥-elim (plain-sub pl (sym (⊕-injʳ h x eq)))
...   | sh-sub {x} we eq with ⊕-injʳ h x eq
...     | refl = inj₂ we
reader-moves {h = h} wy le nh | l-in v | sh-timer _ eq = ⊥-elim (step≢root h _ eq)
