module Tower where

module Base (A : Set) where
  postulate
    a₁ a₂ : A
    b₁ : A

module Mid (A : Set)
           (B : Set) where
  open Base A public
  postulate
    c₁ : A
    c₂ : A
    c₃ : A
