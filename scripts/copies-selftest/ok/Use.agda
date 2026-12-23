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

-- A product used whole, a record passed as an argument, a signed tuple.
module Parts (A : Set) where
  X : A → A → Set₁
  X a b = P a × P b
  record Y (a b : A) : Set₁ where
    field y : P a × P b
  f : ∀ {a b} → X a b → Corr Y
  f x = g o
    where
      o : A × A × A
      o = x , x , x
module One (A : Set) where
  open Parts A
module Two (A : Set) where
  open Parts A
