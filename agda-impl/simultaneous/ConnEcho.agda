{-# OPTIONS --safe --guardedness #-}

-- THE CONNECT'S SOURCE ROWS, SHOWN ALIKE ON EACH SIDE.  A source row in
-- the connect's subscribe burst is put in the elaborated connect's
-- (`burst→`), and one past it, past it (`nin-put`).  The body is alive at
-- a source row where the elaborated body is where the row is put
-- (`alive-put`): the body's ends cut the source's hot alike.  A pin the
-- connect keeps, the elaborated connect keeps (`kept-row`).
module simultaneous.ConnEcho where

open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Bool using (T; not)
open import Data.Empty using (⊥-elim)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; ix; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; end; skip; pin; Unpinned; _≺_; _≼_; module Connecting)
open import denotation.Laws.Modulus using (≺-absurd; ≺-ext; ≺-≼-≺; ≺-irrefl; ≼-trans)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼; ⊑-trans; ⊑-snoc; ⊑-snoc⁺; ⊑-inside; inside-⊑)
open import denotation.Up using (up-⊕)
import quickcheck.Tabled as Tb
open import simultaneous.PosDown using (as-ah)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.TableCorr using (Rel; OkAt)
open import simultaneous.PosUnder using (T-not; not-T)
open import simultaneous.SibPos using (sib-in; sib-out)
open import simultaneous.TableKit using (TR)
open import simultaneous.AnnRows using (module Ann)
open import simultaneous.CutAlike using (lvl-btw; pl-btw)
open import simultaneous.TablePos using (Tab; Tab*; π; Lvl; Placed; cut; cut-put; other; Ahead; Twin; twin-sym; _⊕ˡ_; ⊑-⊕ˡ)
open import simultaneous.TableDen using (admits-step)
open import simultaneous.TableEnv using (RestAt; lw*)
open import simultaneous.TableHot using (annZs; module ConnEnv)
open import simultaneous.ConnCx using (ConnCx; module ConnCx)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnPos using (if-f→; if-f←)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.ConnPast using (module ConnPas)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab)

module ConnEch {Γ A B} (cx : ConnCx Γ A B) where

  open ConnCx cx

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open Conn n s b ρ uρ ρι ρ* uρ* env p p* a a* using (P; Q; module ConnTab)
  open ConnTab Rs Ob al lk

  open ConnFair n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk using (ct-sib-fair)
  open ConnPas cx using (Alive; Alive*; RB; RR; pin-alive)

  r* : Pos
  r* = p* ⊕ [ ix 1 ]

  ----------------------------------------------------------------------
  -- The body, alive on both sides alike

  body-lvl : ∀ {N c k e} ⦃ _ : OkAt Sp N ⦄ → βc N c end → σc N k e → Unpinned e → ¬ Rel.Late RS N k → Lvl c (Rel.φ Rb N c) k (φσ N k)
  body-lvl {N} xc x un nl = cut (RestAt.cuts RB N xc tt (here refl)) (ct-src-hot x un) un nl

  body-pl : ∀ {N c k l} ⦃ _ : OkAt Sp N ⦄ → βc N c end → σc N k skip → π (srcMap Rs N) k l → Placed c (Rel.φ Rb N c) k l
  body-pl {N} xc x pt = cut-put (RestAt.cuts RB N xc tt (here refl)) (ct-src-hot x tt) pt

  -- At a source row and where it is put.
  alive-put : ∀ {N j e l} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Unpinned e → Pσ N j l → (Alive N j → Alive* N l) × (Alive* N l → Alive N j)
  alive-put {N} {j} x un (inj₁ (refl , (e′ , x′ , un′ , nl))) =
    (λ al₀ y → let (c , xc , _ , eq) = ct-end← y in subst (φσ N j ≺_) (sym eq) (proj₁ (lvl-btw {c} {Rel.φ Rb N c} {j} {φσ N j} (body-lvl xc x′ un′ nl)) (al₀ xc)))
    , (λ al₀ {c} xc → proj₂ (lvl-btw {c} {Rel.φ Rb N c} {j} {φσ N j} (body-lvl xc x′ un′ nl)) (al₀ (proj₂ (ct-end→ xc))))
  alive-put {N} {j} {l = l} x un (inj₂ (inj₁ (x′ , _ , pt))) =
    (λ al₀ y → let (c , xc , _ , eq) = ct-end← y in subst (l ≺_) (sym eq) (proj₁ (pl-btw {c} {Rel.φ Rb N c} {j} {l} (body-pl xc x′ pt)) (al₀ xc)))
    , (λ al₀ {c} xc → proj₂ (pl-btw {c} {Rel.φ Rb N c} {j} {l} (body-pl xc x′ pt)) (al₀ (proj₂ (ct-end→ xc))))
  alive-put x un (inj₂ (inj₂ (_ , x′ , _))) = ⊥-elim (subst Unpinned (Rel.func RS x x′) un)

  S* : ℕ → Maybe (Tb.Listed (IE A))
  S* = Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])

  img-⊑ : ∀ N j → Rel.φ RS N j ⊑ φσ N j
  img-⊑ N j = ⊑-⊕ˡ (Rel.φ RS N j) (annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* j)

  ----------------------------------------------------------------------
  -- In the burst on both sides alike

  put-home→ : ∀ {j l} → Ahead j l (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]) → Ahead j l (p ⊕ [ ix 2 ]) (p* ⊕ [ ix 2 ]) → T (inside (p ⊕ [ ix 1 ]) j) → T (inside r* l)
  put-home→ {j} {l} (o₀ , nl₀ , n₀l , _) (o₂ , _ , n₂l , _) ins with sib-out p j ins
  ... | a₀ , j₂ = sib-in p* l (other {l} {p* ⊕ [ ix 0 ]} nl₀ (λ lt → ≺-absurd {j} {p ⊕ [ ix 0 ]} (Equivalence.from o₀ lt) a₀)) n₀l
                    (λ lt → ≺-absurd {p* ⊕ [ ix 2 ]} {l} lt (Equivalence.to o₂ j₂)) n₂l

  put-home← : ∀ {j l} → (p ⊕ [ ix 0 ]) ≺ j → Ahead j l (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]) → Ahead j l (p ⊕ [ ix 2 ]) (p* ⊕ [ ix 2 ]) → T (inside r* l) → T (inside (p ⊕ [ ix 1 ]) j)
  put-home← {j} {l} a₀ (_ , _ , _ , n₀j) (o₂ , _ , _ , n₂j) ins with sib-out p* l ins
  ... | _ , l₂ = sib-in p j a₀ n₀j (λ lt → ≺-absurd {p ⊕ [ ix 2 ]} {j} lt (Equivalence.from o₂ l₂)) n₂j

  sib-ahead : ∀ N ⦃ _ : OkAt Sp N ⦄ {i} → ¬ i ≡ 1 → ∀ {j e l} → σc N j e → Rel.Put RS N j l → Ahead j l (p ⊕ [ ix i ]) (p* ⊕ [ ix i ])
  sib-ahead N ne x pl = as-ah (RestAt.put-ahead RR N (ct-sib-fair N ne) x pl)

  burst→ : ∀ {N j e l₀} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Pσ N j l₀ → T (inside (p ⊕ [ ix 1 ]) j) → T (inside r* l₀)
  burst→ {N} {j} x (inj₁ (refl , (_ , x′ , un , nl))) ins =
    ⊑-inside {r*} {φσ N j} (⊑-trans (inside-⊑ r* (Rel.φ RS N j) (put-home→ (img-ahead 0 (λ ())) (img-ahead 2 (λ ())) ins)) (img-⊑ N j))
    where
      img-ahead : ∀ i → ¬ i ≡ 1 → Ahead j (Rel.φ RS N j) (p ⊕ [ ix i ]) (p* ⊕ [ ix i ])
      img-ahead i ne = let (o , _ , _ , c , d , e) = twin-sym (RestAt.twin RR N (ct-sib-fair N ne) x′ un nl) in o , d , e , c
  burst→ {N} {j} x (inj₂ (inj₁ (x′ , _ , l , (pl , _) , _ , refl))) ins =
    ⊑-inside {r*} {l ⊕ˡ annZs (S* N) p* l} (⊑-trans (inside-⊑ r* l (put-home→ (sib-ahead N {0} (λ ()) x′ pl) (sib-ahead N {2} (λ ()) x′ pl) ins)) (⊑-⊕ˡ l (annZs (S* N) p* l)))
  burst→ {N} {j} x (inj₂ (inj₂ (_ , x′ , l , _ , pl , _ , refl))) ins =
    ⊑-inside {r*} {l ⊕ [ ix 0 ]} (⊑-trans (inside-⊑ r* l (put-home→ (sib-ahead N {0} (λ ()) x′ pl) (sib-ahead N {2} (λ ()) x′ pl) ins)) (⊑-snoc⁺ l))

  -- A source row lies past the body's subscription.
  past-body : ∀ {N j e} → σc N j e → (p ⊕ [ ix 0 ]) ≺ j
  past-body {N} {j} x = ≺-≼-≺ {p ⊕ [ ix 0 ]} {p ⊕ [ ix 1 ]} {j} (proj₁ (sib-out p (p ⊕ [ ix 1 ]) (⊑-inside {p ⊕ [ ix 1 ]} (⊑-refl (p ⊕ [ ix 1 ]))))) (Rel.after RS x)

  burst← : ∀ {N j e l} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Rel.Put RS N j l → T (inside r* l) → T (inside (p ⊕ [ ix 1 ]) j)
  burst← {N} x pl = put-home← (past-body x) (sib-ahead N {0} (λ ()) x pl) (sib-ahead N {2} (λ ()) x pl)

  ----------------------------------------------------------------------
  -- A source row's first child put

  echo-un : ∀ {N j e l} → σc N j e → Put′ N (j ⊕ [ ix 0 ]) l → Σ Pos λ l₀ → Pσ N j l₀ × l ≡ l₀ ⊕ [ ix 0 ]
  echo-un {N} {j} x pu with proj₂ (if-f→ (echo-false x) pu)
  ... | l₀ , pl , eq = l₀ , subst (λ z → Pσ N z l₀) (up-⊕ j (ix 0)) pl , eq

  echo-re : ∀ {N j e e₀ l₀} → σc N j e₀ → TR (P N) (j ⊕ [ ix 0 ]) e → Pσ N j l₀ → Put′ N (j ⊕ [ ix 0 ]) (l₀ ⊕ [ ix 0 ])
  echo-re {N} {j} {l₀ = l₀} x y pl = if-f← (echo-false x) ((_ , y) , l₀ , subst (λ z → Pσ N z l₀) (sym (up-⊕ j (ix 0))) pl , refl)

  nin-put : ∀ {N j e l} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Rel.Put RS N j l → T (not (inside (p ⊕ [ ix 1 ]) j)) → ¬ T (inside r* l)
  nin-put x pl nins i = T-not nins (burst← x pl i)

  -- THE ELABORATED SIDE KEEPS THE PIN: the annotation shows it one label
  -- down, and the connect one more.
  kept-row : ∀ {N j q l q*} ⦃ _ : OkAt Sp N ⦄ → σc N j (pin q) → Alive N q → T (not (inside (p ⊕ [ ix 1 ]) j)) → Rel.Put RS N j l → σe N l (pin q*)
           → TR (Q N) (l ⊕ [ ix 0 ] ⊕ [ ix 0 ]) (pin q*)
  kept-row {N} {j} {q} {l} {q*} x al₀ nins pl y =
    ct-conn*← (Connecting.kept (Ann.ann-kep n (elab ρι s) uρ* (lw* env) r* (admits-step (lw* env) a*) N y (not-T nin₂) (Rel.pin-in* RS y))
                               (pin-alive N x pl y al₀) (not-T nin₁)
                               (⊑-inside {q*} {l ⊕ [ ix 0 ]} (⊑-trans (inside-⊑ q* l (Rel.pin-in* RS y)) (⊑-snoc⁺ l))))
    where
      nin₂ : ¬ T (inside (r* ⊕ [ ix 1 ]) l)
      nin₂ i = nin-put x pl nins (⊑-inside {r*} {l} (⊑-trans (⊑-snoc⁺ r*) (inside-⊑ (r* ⊕ [ ix 1 ]) l i)))

      nin₁ : ¬ T (inside r* (l ⊕ [ ix 0 ]))
      nin₁ i with ⊑-snoc l (inside-⊑ r* (l ⊕ [ ix 0 ]) i)
      ... | inj₁ u  = nin-put x pl nins (⊑-inside {r*} {l} u)
      ... | inj₂ eq = ≺-irrefl {l} (≺-≼-≺ {l} {l ⊕ [ ix 0 ]} {l} (≺-ext l [])
                        (subst (_≼ l) eq (≼-trans {r*} {r* ⊕ [ ix 1 ]} {l} (⊑-≼ (⊑-snoc⁺ r*)) (Rel.after* RS y))))

  -- WHERE A SOURCE ROW IS PUT IS AN ANNOTATED ROW.
  pσ-row : ∀ {N j e l₀} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Pσ N j l₀ → Σ (Ev (AIE A)) (σc* N l₀)
  pσ-row _ (inj₁ (refl , (_ , x , un , nl))) = let (e , y , _) = φσ-row x un nl in e , y
  pσ-row _ (inj₂ (inj₁ (x , _ , l , (pl , _ , y) , _ , refl))) = let (e , y′ , _) = ann-row y (λ yc → σ-put-before x pl yc) in e , y′
  pσ-row _ (inj₂ (inj₂ (_ , _ , l , _ , _ , y , refl))) = pin-echo y

  pin-inj : ∀ {X : Set} {q q′} → _≡_ {A = Ev X} (pin q) (pin q′) → q ≡ q′
  pin-inj refl = refl
