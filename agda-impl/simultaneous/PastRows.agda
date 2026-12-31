{-# OPTIONS --safe --guardedness #-}

-- WHERE A PROGRAM'S ROWS LIE, in any environment: every row at or past
-- the subscription, and every pin inside its connect, that connect past
-- the subscription too (`PastRows`).  Read off the denotation, one former
-- at a time: a former places its rows at or under its children's, reads a
-- lane past the value it runs, and only a connect pins, one label down.
--
-- A listed table holds its denotation's rows, so its own lie there too
-- (`listed-placed`): any listed hot is the emission set of its rows, so
-- every listed environment has a denotation (`rowsD`, `rows-ex`).
module simultaneous.PastRows where

open import Data.Bool using (T)
open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; lookup) renaming ([] to []ᵃ; _∷_ to _∷ᵃ_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (zero; suc)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; LaterOf; mergeᶠ; switchᶠ; exhaustᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos; _∙_; ix; inside; _⊕_)
open import denotation.Events using (Timeline; tape; seat; ofᴱ; inside-++; inside-self)
open import denotation.EmissionSet using (out; pin; EmissionSet; Den; hot; DenEnv; enter; Rejoin; shown; heard; ended; late; InE;
  at-out; at-end; on-out; spin; MapT; map-out; map-skip; map-pin; map-end; guard; body; _≺_;
  _≼_; module Scan; module TakeWhile; module Joining; module Bounded; module Connecting; At)
open import denotation.Laws.Cut using (capprox; capprox-is; Step; ine-unpinned)
open import denotation.Laws.Modulus using (≼-refl; ≼-trans; ≺→≼; ≼-≺-≺)
open import denotation.Laws.Worlds using (step≢root; ⊕-assoc; ⊑-≼; inside-⊑; seat-≽)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact using (EnvRel; []; _∷_; truncate-exact; rejoin-exact)
open import quickcheck.Tabled.Exact.Base using (sound)
open import simultaneous.ColdWalk using (past-start)
open import simultaneous.Listing using (listC; listC-ok; listC-exact; UncutEnv)
open import simultaneous.ListTR using (tr-at)
open import simultaneous.TableKit using (TR; Rows)

-- Below its instant's root.
Low : Pos → Set
Low r = ∀ i → ¬ r ≡ (i ∙ [])

-- Its pins name its own subscription, or a position below a root: nothing
-- under it is subscribed at a root.
record PastRows {X : Set} (p : Pos) (t : EmissionSet X) : Set where
  constructor placed
  field
    after : ∀ {k e} → t k e → p ≼ k
    pins  : ∀ {k r} → t k (pin r) → p ≼ r × T (inside r k) × (r ≡ p ⊎ Low r)
open PastRows public

private
  step-low : ∀ x l → Low (x ⊕ [ l ])
  step-low x l i = step≢root x i

  up : ∀ {p q} ys → p ≼ q → p ≼ (q ⊕ ys)
  up {p} {q} ys h = ≼-trans {p} {q} {q ⊕ ys} h (⊑-≼ {q} {q ⊕ ys} (ys , refl))

  strict : ∀ {p q} ys → p ≺ q → p ≼ (q ⊕ ys)
  strict {p} {q} ys lt = up {p} {q} ys (≺→≼ {p} {q} lt)

-- A set of fewer rows, subscribed no earlier.
placed-sub : ∀ {X : Set} {p q} {t t′ : EmissionSet X} → p ≼ q → (q ≡ p ⊎ Low q) → (∀ {k e} → t′ k e → t k e) → PastRows q t → PastRows p t′
placed-sub {p = p} {q} pq lo f P = placed
  (λ {k} x → ≼-trans {p} {q} {k} pq (after P (f x)))
  (λ {_} {r} x → let (qr , i , l) = pins P (f x) in ≼-trans {p} {q} {r} pq qr , i , [ (λ e → subst (λ z → z ≡ p ⊎ Low z) (sym e) lo) , inj₂ ]′ l)

-- Every hot in scope, wherever it is joined.
EnvPlaced : ∀ {Γ} → DenEnv Γ → Set₁
EnvPlaced {Γ} ρ = ∀ {X} (i : X ∈ Γ) p → PastRows p (enter (lookup ρ i) p)

-- A joined hot shows its rows past the joiner, under them, and no pin.
rejoin-placed : ∀ {X : Set} p {t : EmissionSet X} → PastRows p (Rejoin p t)
rejoin-placed p = placed
  (λ { (shown {q} _ _ lt) → strict {p} {q} _ lt ; (heard {q} _ lt) → strict {p} {q} _ lt ; (ended {c} _ lt) → strict {p} {c} _ lt
     ; (late _ _) → up {p} {p} _ (≼-refl {p}) })
  (λ { (shown _ () _) })

hot-placed : ∀ {X : Set} (t : EmissionSet X) p → PastRows p (enter (hot t) p)
hot-placed t p = placed-sub (≼-refl {p}) (inj₁ refl) proj₁ (rejoin-placed p {t})

map-placed : ∀ {X Y : Set} {f : X → Y} {p} {t : EmissionSet X} → PastRows p t → PastRows p (MapT f t)
map-placed P = placed (λ { (map-out x) → after P x ; (map-skip x) → after P x ; (map-pin x) → after P x ; (map-end x) → after P x })
  (λ { (map-pin x) → pins P x })

scan-placed : ∀ {X Y : Set} {f : Y → X → Y} {z : Y} {p} {t : EmissionSet X} → PastRows p t → PastRows p (Scan.ScanT f z t)
scan-placed {f = f} {z} {p} {t} P = placed
  (λ { (sval (acc₀ x _)) → after P x ; (sval (acc _ x _ _)) → after P x ; (sstep x) → after P x ; (spin x) → after P x ; (send x) → after P x })
  (λ { (spin x) → pins P x })
  where open Scan f z t

take-placed : ∀ {X : Set} {i keep p} {t : EmissionSet X} → PastRows p t → PastRows p (TakeWhile.TakeT i keep t)
take-placed {i = i} {keep} {p} {t} P = placed
  (λ { (pass x _ _) → after P x ; (fail {q} x _ _ _) → up {p} {q} _ (after P x) ; (stop {q} x _ _) → up {p} {q} _ (after P x)
     ; (step x _) → after P x ; (tend x _) → after P x ; (left x _ _) → after P x })
  (λ { (left x _ _) → pins P x })
  where open TakeWhile i keep t

-- Each lane past the value it runs, wherever the policy subscribes it.
module _ {A B : Set} {Lane : Pos → A → EmissionSet B} {o : EmissionSet A} {Over Runs Hand : Pos → Set} {Cut : Pos → Pos → Set} where
  open Joining Lane o (λ _ _ → ⊥) Over Runs Cut Hand

  join-placed : ∀ {p} → PastRows p o → (∀ {q a} → o q (out a) → PastRows p (Lane q a)) → PastRows p JoinT
  join-placed {p} P L = placed
    (λ { (val {q} x) → up {p} {q} _ (after P x) ; (step x) → after P x ; (opin x) → after P x ; (oend x _) → after P x ; (opass x _) → after P x
       ; (lane x _ y _ _) → after (L x) y ; (lend x _ y _ _ _) → after (L x) y ; (lpass x _ y _ _ _) → after (L x) y
       ; (hand {c = c} x _ y _ _) → up {p} {c} _ (after (L x) y) ; (left x _ y _ _) → after (L x) y
       ; (run () _) ; (rend () _ _) ; (rpass () _ _) ; (rhand () _) })
    (λ { (opin x) → pins P x ; (lane x _ y _ _) → pins (L x) y ; (left x _ y _ _) → pins (L x) y ; (run () _) })

-- A lane at its value's second child.
at-placed : ∀ {A B : Set} {f : A → Pos → EmissionSet B} {p q a} → p ≼ q → PastRows (q ⊕ [ ix 1 ]) (f a (q ⊕ [ ix 1 ])) → PastRows p (At f q a)
at-placed {p = p} {q} pq F = placed-sub (up {p} {q} _ pq) (inj₂ (step-low q _)) proj₁ F

-- A bounded merge's lane, at its value's second child or a freeing end's.
bounded-placed : ∀ {A B : Set} j {f : A → Den B} {p} {t : EmissionSet A} → PastRows p t → (∀ a s → PastRows s (enter (f a) s))
               → PastRows p (Bounded.JoinT j f t)
bounded-placed j {f} {p} {t} P F = join-placed P λ x → placed
  (λ { (_ , _ , (_ , st) , y , _) → after (at-start (after P x) st) y })
  (λ { (_ , _ , (_ , st) , y , _) → pins (at-start (after P x) st) y })
  where
    open Bounded j f t

    begun : ∀ {i q ls s} → p ≼ q → Starts i q ls s → p ≼ s
    begun {q = q} pq (room _)                       = up {p} {q} _ pq
    begun {q = q} pq (freed _ _)                    = up {p} {q} _ pq
    begun {q = q} pq (queued {c} _ lt _ _ _) = strict {p} {c} _ (≼-≺-≺ {p} {q} {c} pq lt)

    low : ∀ {i q ls s} → Starts i q ls s → Low s
    low {q = q} (room _)           = step-low q _
    low {q = q} (freed _ _)        = step-low q _
    low (queued {c} _ _ _ _ _)     = step-low c _

    at-start : ∀ {i q ls s a} → p ≼ q → Starts i q ls s → PastRows p (enter (f a) s)
    at-start {a = a} pq st = placed-sub (begun pq st) (inj₂ (low st)) (λ y → y) (F a _)

conn-placed : ∀ {A B : Set} {p} {σ : EmissionSet A} {β : EmissionSet B} → PastRows (p ⊕ [ ix 1 ]) σ → PastRows (p ⊕ [ ix 0 ]) β
            → PastRows p (Connecting.ConnT p σ β)
conn-placed {p = p} {σ} {β} S B = placed
  (λ { (body y) → after B′ y ; (burst {k} x _) → up {p} {k} _ (after S′ x) ; (echo {k} x _ _ _) → up {p} {k} _ (after S′ x)
     ; (kept {k} x _ _ _) → up {p} {k} _ (after S′ x) })
  (λ { (body y) → pins B′ y
     ; (burst {k} x i) → ≼-refl {p} , under k i , inj₁ refl
     ; (kept {k} {p′} x _ _ i) → proj₁ (pins S′ x) , Equivalence.from T-≡ (inside-++ p′ k [ ix 0 ] (Equivalence.to T-≡ i)) , proj₂ (proj₂ (pins S′ x)) })
  where
    open Connecting p σ β
    S′ : PastRows p σ
    S′ = placed-sub (up {p} {p} _ (≼-refl {p})) (inj₂ (step-low p _)) (λ x → x) S
    B′ : PastRows p β
    B′ = placed-sub (up {p} {p} _ (≼-refl {p})) (inj₂ (step-low p _)) (λ x → x) B

    -- A burst step lies under the source's subscription, so the connect's.
    under : ∀ k → T (inside (p ⊕ [ ix 1 ]) k) → T (inside p (k ⊕ [ ix 0 ]))
    under k i with inside-⊑ (p ⊕ [ ix 1 ]) k i
    ... | ys , refl = subst (λ z → T (inside p z)) (sym (⊕-assoc (p ⊕ [ ix 1 ]) ys [ ix 0 ]))
      (subst (λ z → T (inside p z)) (sym (⊕-assoc p [ ix 1 ] _)) (Equivalence.from T-≡ (inside-++ p p _ (inside-self p))))

private
  of-after : ∀ {X : Set} p i (xs : List X) {k e} → InE (ofᴱ p i xs) k e → p ≼ k
  of-after p i []       at-end     = up {p} {p} _ (≼-refl {p})
  of-after p i (x ∷ xs) at-out     = up {p} {p} _ (≼-refl {p})
  of-after p i (x ∷ xs) (on-out y) = of-after p (suc i) xs y

  leaf-placed : ∀ {X : Set} {p} {ev} {t : EmissionSet X} → (∀ {k e} → InE ev k e → p ≼ k) → (∀ {k e} → t k e → InE ev k e) → PastRows p t
  leaf-placed h f = placed (λ x → h (f x)) (λ x → ⊥-elim (ine-unpinned (f x)))

-- A CUT PROGRAM'S ROWS ARE PLACED.
mutual
  cut-placed : ∀ {Γ X} K n (o : Obs Timeline Γ X) {ρ : DenEnv Γ} → EnvPlaced ρ → ∀ p → PastRows p (enter (capprox K n o ρ) p)
  cut-placed K n o {ρ} E p = subst (λ d → PastRows p (enter d p)) (sym (capprox-is K n o ρ)) (step-placed K n o E p)

  step-placed : ∀ {Γ X} K n (o : Obs Timeline Γ X) {ρ : DenEnv Γ} → EnvPlaced ρ → ∀ p → PastRows p (enter (Step K n o ρ) p)
  step-placed K n (cold c)          E p = leaf-placed (λ {k} x → ≼-trans {p} {seat c p} {k} (seat-≽ c p) (≺→≼ {seat c p} {k} (past-start (seat c p) (tape c) x))) (λ { ((x , _) , _) → x })
  step-placed K n empty             E p = leaf-placed (λ { at-end → up {p} {p} _ (≼-refl {p}) }) proj₁
  step-placed K n (of xs)           E p = leaf-placed (of-after p 0 xs) proj₁
  step-placed K n (map f s)         E p = placed-sub (≼-refl {p}) (inj₁ refl) proj₁ (map-placed (cut-placed K n s E p))
  step-placed K n (scan f z s)      E p = placed-sub (≼-refl {p}) (inj₁ refl) proj₁ (scan-placed (cut-placed K n s E p))
  step-placed K n (takeWhile i q s) E p = placed-sub (≼-refl {p}) (inj₁ refl) proj₁ (take-placed (cut-placed K n s E p))
  step-placed K n (flatMap (mergeᶠ nothing) f s)  E p = placed-sub (≼-refl {p}) (inj₁ refl) proj₁ (join-placed (cut-placed K n s E p) (lane-placed K n f s E p))
  step-placed K n (flatMap (mergeᶠ (just j)) f s) E p =
    placed-sub (≼-refl {p}) (inj₁ refl) proj₁ (bounded-placed j (cut-placed K n s E p) (λ a q → cut-placed K n (f a) E q))
  step-placed K n (flatMap switchᶠ f s)           E p = placed-sub (≼-refl {p}) (inj₁ refl) proj₁ (join-placed (cut-placed K n s E p) (lane-placed K n f s E p))
  step-placed K n (flatMap exhaustᶠ f s)          E p = placed-sub (≼-refl {p}) (inj₁ refl) proj₁ (join-placed (cut-placed K n s E p) (lane-placed K n f s E p))
  step-placed K n (connect s b)     E p = placed-sub (≼-refl {p}) (inj₁ refl) proj₁ (conn-placed (cut-placed K n s E (p ⊕ [ ix 1 ]))
    (cut-placed K n b (λ { (here refl) q → hot-placed _ q ; (there i) q → E i q }) (p ⊕ [ ix 0 ])))
  step-placed K n (connected i)     E p = E i p
  step-placed K zero    (defer l)   E p = placed (λ { ((spin i , _) , _) → up {p} {p} _ (≼-refl {p}) }) (λ { ((() , _) , _) })
  step-placed K (suc n) (defer l)   E p = placed-sub (≼-refl {p}) (inj₁ refl) proj₁ (placed
    (λ { guard → up {p} {p} _ (≼-refl {p}) ; (body x) → after B x }) (λ { (body x) → pins B x }))
    where B = placed-sub (up {p} {p} _ (≼-refl {p})) (inj₂ (step-low p _)) (λ x → x) (cut-placed K n (LaterOf.force l) E (p ⊕ [ ix 1 ]))

  lane-placed : ∀ {Γ X Y} K n (f : X → Obs Timeline Γ Y) (s : Obs Timeline Γ X) {ρ : DenEnv Γ} → EnvPlaced ρ → ∀ p {q a}
              → enter (capprox K n s ρ) p q (out a) → PastRows p (At (λ a → enter (capprox K n (f a) ρ)) q a)
  lane-placed K n f s {ρ} E p {q} {a} x = at-placed {f = λ a → enter (capprox K n (f a) ρ)} {p = p} {q} (after (cut-placed K n s E p) x) (cut-placed K n (f a) E (q ⊕ [ ix 1 ]))

-- Any listed environment's hots, each the emission set of its rows.
rowsD : ∀ {Γ} → All Tb.Listed Γ → DenEnv Γ
rowsD []ᵃ      = []ᵃ
rowsD (L ∷ᵃ ρ) = hot (Rows L) ∷ᵃ rowsD ρ

rows-ex : ∀ {Γ} (ρ : All Tb.Listed Γ) → EnvRel ρ (rowsD ρ)
rows-ex []ᵃ      = []
rows-ex (L ∷ᵃ ρ) = (λ p → truncate-exact (rejoin-exact (λ _ → record { sound = λ x → x ; complete = λ x → x }) p)) ∷ rows-ex ρ

rows-placed : ∀ {Γ} (ρ : All Tb.Listed Γ) → EnvPlaced (rowsD ρ)
rows-placed (L ∷ᵃ ρ) (here refl) p = hot-placed (Rows L) p
rows-placed (L ∷ᵃ ρ) (there i)   p = rows-placed ρ i p

-- SO ARE A LISTED TABLE'S.
listed-placed : ∀ {Γ X} K n (o : Obs Timeline Γ X) {ρ : All Tb.Listed Γ} → UncutEnv ρ → ∀ p → PastRows p (TR (listC K n o ρ p))
listed-placed K n o {ρ} u p with listC-ok K n o u p
... | L , eq , uL = placed-sub (≼-refl {p}) (inj₁ refl) (λ x → sound (listC-exact K n o (rows-ex ρ) p eq uL) (tr-at eq x)) (cut-placed K n o (rows-placed ρ) p)
