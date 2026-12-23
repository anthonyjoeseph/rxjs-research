module Owed where

module Outer (A : Set) where
  record Debts : Set where
    field a : A

module Use (A : Set) (D : Outer.Debts A) where
  open Outer A
  open Debts D

module Late (A : Set) where
  open Outer A
  module _ (D : Debts) where
    open Debts D
