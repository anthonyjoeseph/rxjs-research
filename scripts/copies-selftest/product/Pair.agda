module Pair where

module Base (A : Set) where
  X : A → A → Set₁
  X a b = P a × P b

  corr : Corr X
  corr = _
