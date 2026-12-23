module Seat where

module Outer (A : Set) where
  record Seating : Set where
    field a : A

  module Seated (S : Seating) where
    postulate
      b : A

  module Use (x : A) where
    seat : Seating
    seat = record { a = x }

    open Seated seat public
