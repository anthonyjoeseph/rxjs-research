module Use where
open import Pair using (module Base)

module One (A : Set) where
  open Base A public
module Two (A : Set) where
  open Base A public
