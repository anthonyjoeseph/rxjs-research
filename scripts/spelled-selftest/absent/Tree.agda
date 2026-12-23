module Tree where
mutual
  data Obs (C : Set) : List Set → Set → Set₁ where
    of        : ∀ {Γ A} → List A → Obs C Γ A
    connect   : ∀ {Γ A B} → Obs C Γ A → Obs C (A ∷ Γ) B → Obs C Γ B
    defer     : ∀ {Γ A} → Later C Γ A → Obs C Γ A

  record Later where
