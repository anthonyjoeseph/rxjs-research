module Nested where

open import Lib using (T)

-- A comment is no declaration.
first : T
first = T                     -- COST 0.1

module Outer (a : T)
             (b : T) where
  private
    hidden : T
    hidden = go               -- COST 0.1
      where
        go : T
        go = T
    shown : T
    shown = T

  even odd : T → T
  even x = odd x              -- HALF
  odd x = even x              -- WHOLE

  _⊕_ : T → T → T
  x ⊕ y = x

  module Copy = Big a b
  slow : T
  slow with first
  ... | x = x                 -- COST 3
  after : T
  after = slow

last : T
last = first                  -- COST 0.1
