module Use where
open import Outer using (module Outer)

module Over (A : Set) where
  module O = Outer A
  module I = O.Inner A
