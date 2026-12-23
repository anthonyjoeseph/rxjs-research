module Use where
open import Tower using (module Mid)

module Over (A : Set) where
  open Mid A using (c₁)
