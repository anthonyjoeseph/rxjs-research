module Use where
open import Tower using (module Base)
open import Outer using (module Outer)

-- module O = Outer A
-- module I = O.Inner A
module Private (A : Set) where
  open Base A
  private
    module B = Base A
  postulate
    d : A

module Over (A : Set) where
  module I = Outer.Inner A A
  module P = Private A
