module simultaneous.Use where
-- ⟦ connect (of xs) b ⟧ in a comment
x : R (listC n (connect s b)) (capprox n (connect (of xs) b))
x = y
z : R (approx n (connect s (of xs)) ρ) (⟦ connect (of xs) b ⟧ ρ)
z = y
w : R (ev nothing (reader (of xs)) ρ) (ev (just n) (connect s (of xs)) ρ)
w = y
v : R (⟦ if b then s else of xs ⟧ ρ)
v = y
