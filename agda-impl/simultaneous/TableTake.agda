{-# OPTIONS --safe --guardedness #-}

-- `takeWhile`'S CASE (`take-tab`): a plain takeWhile and the elaborated
-- one carry their child's record.  The map is the child's, but for the
-- two rows under the first failing value, which go under its image
-- (`moved`); each cut's correspondence is `TakeCut`'s.
--
-- Past the elaborated first failure only pins survive, kept where their
-- connect lies before it.
module simultaneous.TableTake where

open import Data.Bool using (Bool; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_]; _++_; map)
open import Data.List.Membership.Propositional using (_∈_; find; lose)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (any?)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import denotation.Position using (Pos; Label; root; _≟ᵖ_; _<ᵖ_; ix; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; EmissionSet; _≺_; _≼_; module TakeWhile)
open import denotation.Laws.Modulus using (≼-refl; ≼-trans; ≺→≼; ≺-ext; ≺-trans; ≼-≺-≺; ≼-or-≻; upto)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼; inside-⊑; ⊕-injˡ; ⊕-injʳ)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows; bind; takeRows)
open import quickcheck.Tabled.Exact.Base using (Exact)
open import quickcheck.Tabled.Exact using (module TakeX)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (parent; parent-snoc)
open import simultaneous.TableCorr using (Corr; Rel; module Rel; Across; module Across; PinPull; Steady; module Steady; rel-pull; rel-put-pull; OkAt; Same; same; φ≡; nl→; lt→; put→; corr-≃; keys; in-keys)
open import simultaneous.TableKit using (TR; got-bind)
open import simultaneous.TakeKit using (Run; Lab; lab; module Take)
open import simultaneous.TakePair using (module TakePair; module Unfailed)
open import simultaneous.TakeCut using (module TakeCut₀; module TakeCut)
open import simultaneous.Horizon using (module Cuts; module TakeB; module TakeBd; bounded-≃; past-child)
open import simultaneous.HorizonCorr using (module Inter; module Sub; Own; OwnPut; PW)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; passes)

------------------------------------------------------------------------
-- A table's takeWhile

Took : ∀ {X : Set} → Bool → (X → Bool) → Maybe (Tb.Listed X) → Maybe (Tb.Listed X)
Took i keep m = bind m λ l → just (takeRows i keep l)

ex-just : ∀ {X : Set} (L : Tb.Listed X) → Exact L (TR (just L))
ex-just L = record { sound = λ r → L , refl , r ; complete = λ { (_ , refl , r) → r } }

-- The rows a failing value's two rows go under.
under-bk : (Pos → List Pos) → Pos → List Pos
under-bk bk l = bk l ++ map (_⊕ [ ix 0 ]) (bk (parent l)) ++ map (_⊕ [ last ]) (bk (parent l))

in-under : ∀ (bk : Pos → List Pos) {o z l} → Lab l → o ∈ bk z → (o ⊕ [ l ]) ∈ under-bk bk (z ⊕ [ l ])
in-under bk {o} {z} (inj₁ refl) h =
  ∈-++⁺ʳ (bk (z ⊕ [ ix 0 ])) (∈-++⁺ˡ (∈-map⁺ (_⊕ [ ix 0 ]) (subst (λ w → o ∈ bk w) (sym (parent-snoc z (ix 0))) h)))
in-under bk {o} {z} (inj₂ refl) h =
  ∈-++⁺ʳ (bk (z ⊕ [ last ])) (∈-++⁺ʳ (map (_⊕ [ ix 0 ]) (bk (parent (z ⊕ [ last ]))))
    (∈-map⁺ (_⊕ [ last ]) (subst (λ w → o ∈ bk w) (sym (parent-snoc z last)) h)))

module _ {X : Set} (i : Bool) (keep : X → Bool) where
  open TakeWhile i keep using (TakeT; pass; fail; stop; step; tend; left)

  private
    none : ∀ {k e} → TakeT (TR {X} nothing) k e → ⊥
    none (pass (_ , () , _) _ _)
    none (fail (_ , () , _) _ _ _)
    none (stop (_ , () , _) _ _)
    none (step (_ , () , _) _)
    none (tend (_ , () , _) _)
    none (left (_ , () , _) _ _)

  tr-take→ : ∀ (m : Maybe (Tb.Listed X)) {k e} → TR (Took i keep m) k e → TakeT (TR m) k e
  tr-take→ nothing (_ , () , _)
  tr-take→ (just L) (_ , refl , r) = TakeX.sound-t i keep (TR (just L)) L (ex-just L) r

  tr-take← : ∀ (m : Maybe (Tb.Listed X)) {k e} → TakeT (TR m) k e → TR (Took i keep m) k e
  tr-take← nothing tk = ⊥-elim (none tk)
  tr-take← (just L) tk = takeRows i keep L , refl , TakeX.complete-t i keep (TR (just L)) L (ex-just L) tk

  -- A take's row lies at or under its child's.
  take-row : ∀ {t : EmissionSet X} {k e} → TakeT t k e → Σ Pos λ y → Σ (Ev X) λ e₀ → t y e₀ × y ≼ k
  take-row {k = k} (pass x _ _)      = k , _ , x , ≼-refl {k}
  take-row (fail {q} x _ _ _)        = q , _ , x , ≺→≼ {q} {q ⊕ [ ix 0 ]} (≺-ext q [])
  take-row (stop {q} x _ _)          = q , _ , x , ≺→≼ {q} {q ⊕ [ last ]} (≺-ext q [])
  take-row {k = k} (step x _)        = k , _ , x , ≼-refl {k}
  take-row {k = k} (tend x _)        = k , _ , x , ≼-refl {k}
  take-row {k = k} (left x _ _)      = k , _ , x , ≼-refl {k}

  -- Whether a row fails before `k`, a table fails at all, a position is
  -- under a failing value: each read off the table's rows.
  private
    bad? : ∀ k (r : Pos × Ev X) → Dec (Σ X λ a → proj₂ r ≡ out a × T (not (keep a)) × proj₁ r ≺ k)
    bad? k (q , out a) with T? (not (keep a)) | T? (q <ᵖ k)
    ... | yes nk | yes lt = yes (a , refl , nk , lt)
    ... | no n   | _      = no λ { (_ , refl , nk , _) → n nk }
    ... | yes _  | no n   = no λ { (_ , refl , _ , lt) → n lt }
    bad? k (q , skip)  = no λ { (_ , () , _) }
    bad? k (q , end)   = no λ { (_ , () , _) }
    bad? k (q , pin _) = no λ { (_ , () , _) }

    val? : ∀ (r : Pos × Ev X) → Dec (Σ X λ a → proj₂ r ≡ out a × T (not (keep a)))
    val? (q , out a) with T? (not (keep a))
    ... | yes nk = yes (a , refl , nk)
    ... | no n   = no λ { (_ , refl , nk) → n nk }
    val? (q , skip)  = no λ { (_ , () , _) }
    val? (q , end)   = no λ { (_ , () , _) }
    val? (q , pin _) = no λ { (_ , () , _) }

    at? : ∀ w (r : Pos × Ev X) → Dec (Σ X λ a → Σ Label λ l → proj₂ r ≡ out a × T (not (keep a)) × Lab l × w ≡ proj₁ r ⊕ [ l ])
    at? w (y , out a) with T? (not (keep a)) | w ≟ᵖ (y ⊕ [ ix 0 ]) | w ≟ᵖ (y ⊕ [ last ])
    ... | no n   | _      | _      = no λ { (_ , _ , refl , nk , _) → n nk }
    ... | yes nk | yes e  | _      = yes (a , ix 0 , refl , nk , inj₁ refl , e)
    ... | yes nk | no _   | yes e  = yes (a , last , refl , nk , inj₂ refl , e)
    ... | yes nk | no n₀  | no n₁  = no λ { (_ , _ , refl , _ , inj₁ refl , e) → n₀ e ; (_ , _ , refl , _ , inj₂ refl , e) → n₁ e }
    at? w (y , skip)  = no λ { (_ , _ , () , _) }
    at? w (y , end)   = no λ { (_ , _ , () , _) }
    at? w (y , pin _) = no λ { (_ , _ , () , _) }

  failed? : ∀ (m : Maybe (Tb.Listed X)) w → Dec (TakeWhile.Failed i keep (TR m) w)
  failed? nothing w = no λ { (_ , _ , (_ , () , _) , _) }
  failed? (just L) w with any? (bad? w) (rows L)
  ... | yes h with find h
  ...   | (q , _) , mem , (a , refl , nk , lt) = yes (q , a , (L , refl , mem) , nk , lt)
  failed? (just L) w | no n = no λ { (q , a , (_ , refl , mem) , nk , lt) → n (lose mem (a , refl , nk , lt)) }

  UnderAt : Maybe (Tb.Listed X) → Pos → Set
  UnderAt m w = Σ Pos λ y → Σ X λ a → Σ Label λ l → TR m y (out a) × T (not (keep a)) × Lab l × w ≡ y ⊕ [ l ]

  under? : ∀ (m : Maybe (Tb.Listed X)) w → Dec (UnderAt m w)
  under? nothing w = no λ { (_ , _ , _ , (_ , () , _) , _) }
  under? (just L) w with any? (at? w) (rows L)
  ... | yes h with find h
  ...   | (y , _) , mem , (a , l , refl , nk , lb , eq) = yes (y , a , l , (L , refl , mem) , nk , lb , eq)
  under? (just L) w | no n = no λ { (y , a , l , (_ , refl , mem) , nk , lb , eq) → n (lose mem (a , l , refl , nk , lb , eq)) }

  -- THE TAKE'S MAP: the child's, but under a failing value, which goes
  -- under its image.
  moved : (Pos → Pos) → Maybe (Tb.Listed X) → Pos → Pos
  moved φ m w with under? m w
  ... | yes (y , _ , l , _) = φ y ⊕ [ l ]
  ... | no _ = φ w

  -- Children mapping alike, moved alike.
  moved-cong : ∀ {φ φ′ : Pos → Pos} m → (∀ w → φ w ≡ φ′ w) → ∀ w → moved φ m w ≡ moved φ′ m w
  moved-cong m e w with under? m w
  ... | yes (y , _ , l , _) = cong (_⊕ [ l ]) (e y)
  ... | no _ = e w

  moved-old : ∀ φ m → (∀ {y e l ys e′} → TR m y e → TR m (y ⊕ (l ∷ ys)) e′ → ⊥) → ∀ {k e} → TR m k e → moved φ m k ≡ φ k
  moved-old φ m fl {k} x with under? m k
  ... | yes (y , _ , l , xy , _ , _ , refl) = ⊥-elim (fl xy x)
  ... | no _ = refl

  moved-new : ∀ φ m {y a l} → TR m y (out a) → T (not (keep a)) → Lab l → moved φ m (y ⊕ [ l ]) ≡ φ y ⊕ [ l ]
  moved-new φ m {y} {a} {l} x nk lb with under? m (y ⊕ [ l ])
  ... | yes (y′ , _ , l′ , _ , _ , _ , eq) with ⊕-injˡ y y′ eq | ⊕-injʳ y y′ eq
  ...   | refl | refl = refl
  moved-new φ m {y} {a} {l} x nk lb | no n = ⊥-elim (n (y , a , l , x , nk , lb , refl))

------------------------------------------------------------------------
-- The record

-- Its rows, their map and where each comes from.
module TakeRows {A : Set} (i : Bool) (q : A → Bool) {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {s s* : Pos} {Sp}
  (R : Rel Sp P Q s s*) where

  module R = Rel R
  module Tp = Take i q
  module Te = Take i (passes q)

  P′ : ℕ → Maybe (Tb.Listed A)
  P′ N = Took i q (P N)

  Q′ : ℕ → Maybe (Tb.Listed (IE A))
  Q′ N = Took i (passes q) (Q N)

  run : ∀ N → Run (TR (P N))
  run N = record { func = R.func {N} ; flat = R.flat {N} ; pin-in = R.pin-in {N} }

  run* : ∀ N → Run (TR (Q N))
  run* N = record { func = R.func* {N} ; flat = R.flat* {N} ; pin-in = R.pin-in* {N} }

  φ′ : ℕ → Pos → Pos
  φ′ N = moved i q (R.φ N) (P N)

  old : ∀ N {k e} → TR (P N) k e → φ′ N k ≡ R.φ N k
  old N = moved-old i q (R.φ N) (P N) (R.flat {N})

  new : ∀ N {y a l} → TR (P N) y (out a) → T (not (q a)) → Lab l → φ′ N (y ⊕ [ l ]) ≡ R.φ N y ⊕ [ l ]
  new N = moved-new i q (R.φ N) (P N)

  module K₀ (N : ℕ) = TakeCut₀ i q {s} {R.Late N} {TR (P N)} {TR (Q N)} (run N) (run* N)
    (λ w → keys (P N) , λ x _ → in-keys x) (λ w → keys (Q N) , λ x _ → in-keys x)
    (failed? i q (P N)) (failed? i (passes q) (Q N)) (φ′ N) {R.Put N}

  to : ∀ {N k e} → K₀.TT N k e → TR (P′ N) k e
  to {N} = tr-take← i q (P N)

  from : ∀ {N k e} → TR (P′ N) k e → K₀.TT N k e
  from {N} = tr-take→ i q (P N)

  to* : ∀ {N k e} → K₀.UU N k e → TR (Q′ N) k e
  to* {N} = tr-take← i (passes q) (Q N)

  from* : ∀ {N k e} → TR (Q′ N) k e → K₀.UU N k e
  from* {N} = tr-take→ i (passes q) (Q N)

module TakeTab {A : Set} (i : Bool) (q : A → Bool) {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {s s* : Pos} {Sp}
  (R : Rel Sp P Q s s*) where

  open TakeRows i q R

  module K (N : ℕ) ⦃ _ : OkAt Sp N ⦄ = TakeCut i q (R.corr N) (run N) (run* N)
    (λ w → keys (P N) , λ x _ → in-keys x) (λ w → keys (Q N) , λ x _ → in-keys x)
    (failed? i q (P N)) (failed? i (passes q) (Q N)) (φ′ N) (old N) (new N)

  corr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr s s* (φ′ N) (K₀.Put′ N) (K₀.Late′ N) (R.Hd N) (TR (P′ N)) (TR (Q′ N))
  corr N = corr-≃ (to {N}) (from {N}) (to* {N}) (from* {N}) (K.corr-take N)

  under≼ : ∀ o l → o ≼ (o ⊕ [ l ])
  under≼ o l = ≺→≼ {o} {o ⊕ [ l ]} (≺-ext o [])

  in-bk : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Unpinned e → ¬ K₀.Late′ N k → k ∈ under-bk (R.bk N) (φ′ N k)
  in-bk {N} {k} x un nl with K₀.O.kind N (from x) un
  ... | K₀.O.kept xk _ _ = subst (λ z → k ∈ under-bk (R.bk N) z) (sym (old N xk)) (∈-++⁺ˡ (R.in-bk xk un (K₀.nl-kept N xk nl)))
  ... | K₀.O.made {o} xo nk _ (l , refl , m) =
    subst (λ z → (o ⊕ [ l ]) ∈ under-bk (R.bk N) z) (sym (new N xo nk (Tp.made-lab m))) (in-under (R.bk N) (Tp.made-lab m) (R.in-bk xo tt (K.nl-out N xo)))

  pb-in : ∀ N l {k} → K₀.Put′ N k l → k ∈ (proj₁ (R.pb-few N l) ++ proj₁ (R.pb-few N (parent l)))
  pb-in N l (K₀.stays _ _ pl _ _ _)      = ∈-++⁺ˡ (proj₂ (R.pb-few N l) pl)
  pb-in N l (K₀.outlives _ _ _ pl _ _) = ∈-++⁺ˡ (proj₂ (R.pb-few N l) pl)
  pb-in N l {k = k} (K₀.moves {y = y} _ _ pl _ _ _ eq) =
    ∈-++⁺ʳ (proj₁ (R.pb-few N l)) (subst (λ z → k ∈ proj₁ (R.pb-few N z)) (sym (trans (cong parent eq) (parent-snoc y (lab i)))) (proj₂ (R.pb-few N y) pl))

  after-φ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Unpinned e → ¬ K₀.Late′ N k → s* ≼ φ′ N k
  after-φ {N} x un nl with K₀.O.kind N (from x) un
  ... | K₀.O.kept xk _ _ = subst (s* ≼_) (sym (old N xk)) (R.after-φ xk un (K₀.nl-kept N xk nl))
  ... | K₀.O.made {o} xo nk _ (l , refl , m) =
    subst (s* ≼_) (sym (new N xo nk (Tp.made-lab m))) (≼-trans {s*} {R.φ N o} {R.φ N o ⊕ [ l ]} (R.after-φ xo tt (K.nl-out N xo)) (under≼ (R.φ N o) l))

  pin-after* : ∀ {N l r} → TR (Q′ N) l (pin r) → s* ≼ r
  pin-after* {N} y with from* {N} y
  ... | K₀.W*.left y′ _ _ = R.pin-after* y′

  module TB  = TakeB i q (λ N → TR (P N)) R.Bd run (λ N → failed? i q (P N)) (λ N w → keys (P N) , λ x _ → in-keys x) R.bounded
  module TB* = TakeB i (passes q) (λ N → TR (Q N)) R.Bd* run* (λ N → failed? i (passes q) (Q N)) (λ N w → keys (Q N) , λ x _ → in-keys x) R.bounded*

  module Fp = Unfailed i q (λ N → TR (P N)) R.Bd run (λ N → failed? i q (P N)) (λ N w → keys (P N) , λ x _ → in-keys x) R.bounded
  module Fe = Unfailed i (passes q) (λ N → TR (Q N)) R.Bd* run* (λ N → failed? i (passes q) (Q N)) (λ N w → keys (Q N) , λ x _ → in-keys x) R.bounded*

  -- A placement lies on the side of a pair its row does, moved under the
  -- elaborated failing value or not.
  placed : ∀ N {z z*} → (∀ {y e} → TR (Q N) y e → ¬ y ⊑ z*) → PW (OwnPut (TR (P N)) (R.Put N)) z z* → PW (OwnPut (K₀.TT N) (K₀.Put′ N)) z z*
  placed N {z} {z*} ng (b , a) = before , after
    where
      before : ∀ {k l} → OwnPut (K₀.TT N) (K₀.Put′ N) k l → k ≺ z → l ≺ z*
      before (_ , K₀.stays x _ pl _ _ _) lt         = b ((_ , x) , pl) lt
      before (_ , K₀.outlives x _ _ pl _ _) lt    = b ((_ , x) , pl) lt
      before (_ , K₀.moves x _ pl yr _ _ refl) lt = past-child (lab i) (b ((_ , x) , pl) lt) (ng yr)

      after : ∀ {k l} → OwnPut (K₀.TT N) (K₀.Put′ N) k l → l ≺ z* → k ≺ z
      after (_ , K₀.stays x _ pl _ _ _) lt      = a ((_ , x) , pl) lt
      after (_ , K₀.outlives x _ _ pl _ _) lt = a ((_ , x) , pl) lt
      after (_ , K₀.moves {y = y} x _ pl _ _ _ refl) lt = a ((_ , x) , pl) (≺-trans {y} {y ⊕ [ lab i ]} {z*} (≺-ext y []) lt)

  module TP (N : ℕ) ⦃ _ : OkAt Sp N ⦄ = TakePair i q (passes q) (λ M → TR (P M)) (λ M → TR (Q M)) R.Bd R.Bd* N (R.φ N) (R.Put N) (R.Late N)
    (run N) R.bounded R.bounded* (K.nl-out N) (λ x nk → let (x′ , y , rd) = K.img-out N x in x′ , y , K.nk* N rd nk)
    (λ y nk → let (f , a , eq , x , nkf , _) = K.shown-fail N y nk in f , a , x , nkf , eq) (φ′ N) (old N) (new N) (K₀.Late′ N) (K₀.nl-kept N) (K₀.Put′ N) (placed N)

  -- THE TAKE'S PAIR: its child's, each boundary kept as its partner is.
  take-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (P′ N)) (K₀.Late′ N)) (φ′ N) (OwnPut (TR (P′ N)) (K₀.Put′ N)) (TB.Bd′ N) (TB*.Bd′ N)
  take-bcorr N = Sub.restrict (λ { (e , x , un , nl) → e , from {N} x , un , nl }) (λ { ((e , x) , pu) → (e , from {N} x) , pu }) (TP.corr′ N (R.bcorr N))

  ----------------------------------------------------------------------
  -- The hangs across cuts: the child's, wherever the take's image is
  -- clear of the boundaries it keeps.

  module CP = Cuts (λ N → TR (P N)) R.Bd
  module CQ = Cuts (λ N → TR (Q N)) R.Bd*

  only : ∀ {N k} → CP.Clear N k → TB.Clear′ N k
  only cl (bd , _) = cl bd

  up : ∀ {N y l} → TB*.Clear′ N (y ⊕ [ l ]) → TB*.Clear′ N y
  up {y = y} {l} cl {b} bd = ≺-trans {y} {y ⊕ [ l ]} {b} (≺-ext y []) (cl bd)

  down* : ∀ {N y z} → y ≼ z → TB*.Clear′ N z → TB*.Clear′ N y
  down* {y = y} {z} yz cl {b} bd = ≼-≺-≺ {y} {z} {b} yz (cl bd)

  -- Clear, so settled: a row, and whether one before it fails.
  row* : ∀ {N N′ z e} → N ≤ N′ → CQ.Clear N z → TR (Q N′) z e → TR (Q N) z e
  row* {N} {z = z} le cl = proj₂ (upto (Cuts.Bounded.fwd R.bounded* {N} {z} cl le) (≼-refl {z}))

  fl-to : ∀ {N N′ z} → N ≤ N′ → CP.Clear N z → TB.Fl N z → TB.Fl N′ z
  fl-to {N} {z = z} le cl (f , a , x , nk , fz) = f , a , proj₁ (upto (Cuts.Bounded.fwd R.bounded {N} {z} cl le) (≺→≼ {f} {z} fz)) x , nk , fz

  fl-from : ∀ {N N′ z} → N ≤ N′ → CP.Clear N z → TB.Fl N′ z → TB.Fl N z
  fl-from {N} {z = z} le cl (f , a , x , nk , fz) = f , a , proj₂ (upto (Cuts.Bounded.fwd R.bounded {N} {z} cl le) (≺→≼ {f} {z} fz)) x , nk , fz

  -- A failing value clear at `N`: so are the rows the take puts under it.
  made-clear : ∀ {N N′ o l a} → N ≤ N′ → TR (P N′) o (out a) → CP.Clear N o → CP.Clear N (o ⊕ [ l ])
  made-clear {N} {N′} {o} {l} le xo clo {b} bd =
    past-child l (clo bd) (Cuts.Bounded.gap R.bounded bd (proj₂ (upto (Cuts.Bounded.fwd R.bounded {N} {o} clo le) (≼-refl {o})) xo))

  -- Where a deeper cut's own row, no failure before it, has its image
  -- clear of the boundaries the elaborated take keeps, it is clear of the
  -- child's.
  img-clear : ∀ {N N′ k e} ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P N′) k e → Unpinned e → ¬ R.Late N′ k → ¬ TB.Fl N′ k → TB*.Clear′ N (R.φ N′ k) → CQ.Clear N (R.φ N′ k)
  img-clear {N} {N′} {k} le x un nl nF cl* = proj₂ (Fe.unfailed {N} {N′} {R.φ N′ k} le cl* (λ F → nF (K.fail← N′ x un nl F)))

  -- The image of a row made under a failing value, so the value's.
  made-img : ∀ {N N′ o l a} ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P N′) o (out a) → T (not (q a)) → Lab l → ¬ TB.Fl N′ o → TB*.Clear′ N (φ′ N′ (o ⊕ [ l ])) → CQ.Clear N (R.φ N′ o)
  made-img {N} {N′} {o} {l} le xo nk lb nF cl* =
    img-clear {N} {N′} {o} le xo tt (K.nl-out N′ xo) nF (up {N} {R.φ N′ o} {l} (λ {b} bd → subst (_≺ b) (new N′ xo nk lb) (cl* bd)))

  back-clear′ : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P′ N′) k e → Unpinned e → ¬ K₀.Late′ N′ k → TB*.Clear′ N (φ′ N′ k) → TB.Clear′ N k
  back-clear′ {N} {N′} {k} {e} le x un nl cl* with K₀.O.kind N′ (from x) un
  ... | K₀.O.kept xk nFk _ =
    only {N} {k} (Across.back-clear R.across {N} {N′} {k} {e} le xk un nlk (img-clear {N} {N′} {k} le xk un nlk nFk (λ {b} bd → subst (_≺ b) (old N′ xk) (cl* bd))))
    where nlk = K₀.nl-kept N′ xk nl
  ... | K₀.O.made {o} xo nk nFo (l , refl , m) =
    only {N} {o ⊕ [ l ]} (made-clear {N} {N′} {o} {l} le xo (Across.back-clear R.across {N} {N′} {o} le xo tt (K.nl-out N′ xo) (made-img {N} {N′} {o} {l} le xo nk (Tp.made-lab m) nFo cl*)))

  -- A PIN THAT OUTLIVES THE TAKE'S FAILURE, its placement clear at `N` of
  -- the boundaries the elaborated take keeps, is so at `N`.  Its connect
  -- lies at or before the first failing value.  Where the elaborated take
  -- fails before the placement, that failing value is settled, so the
  -- pin's connect is, and the pin with it (`Steady.pin-pull`); where it
  -- does not, the child's placement is clear.
  outlived : ∀ {N N′ k l r r*} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P N′) k (pin r) → ¬ TB.Fl N′ r → TB.Fl N′ k → R.Put N′ k l
           → TR (Q N′) l (pin r*) → ¬ TB*.Fl N′ r* → TB*.Clear′ N l → TR (P N) k (pin r) × K₀.Put′ N k l
  outlived {N} {N′} {k} {l} {r} {r*} le x nFr F@(g , a₁ , xg , nkg , gk) pl y nFr* cl* = by (failed? i (passes q) (Q N) l)
    where
      r*l : r* ≼ l
      r*l = ⊑-≼ (inside-⊑ r* l (R.pin-in* y))

      u* : ¬ TB*.Fl N r* × CQ.Clear N r*
      u* = Fe.unfailed {N} {N′} {r*} le (down* {N} {r*} {l} r*l cl*) nFr*

      held : CQ.HeldClear N r* l
      held bd = cl* (bd , proj₁ u*)

      yN : TR (Q N) l (pin r*)
      yN = proj₂ (Cuts.Bounded.fwd-pin R.bounded* {N} {r*} {l} (proj₂ u*) held le (≼-refl {l})) y

      by : Dec (TB*.Fl N l) → TR (P N) k (pin r) × K₀.Put′ N k l
      by (no nF*) with rel-put-pull R {N} {N′} {k} {pin r} {l} le x pl (TB*.clear-kept {N} {l} nF* cl*)
      ... | x₀ , pl₀ , cl₀ , _ = x₀ , K₀.outlives x₀ (λ Fr → nFr (fl-to {N} {N′} {r} le clr Fr)) (fl-from {N} {N′} {k} le cl₀ F) pl₀ yN (proj₁ u*)
        where
          clr : CP.Clear N r
          clr {b} bd = ≼-≺-≺ {r} {k} {b} (⊑-≼ (inside-⊑ r k (R.pin-in x))) (cl₀ bd)
      by (yes (g* , a* , yg* , nkg* , gl)) with K₀.fst* N yg* nkg*
      ... | f* , b* , yf , nkf , nFf , fg = at (K.shown-fail N′ (proj₁ (upto settled (≼-refl {f*})) yf) nkf)
        where
          cf : CQ.Clear N f*
          cf = TB*.clear-first {N} {l} {f*} cl* nFf (≼-≺-≺ {f*} {g*} {l} fg gl)

          settled = Cuts.Bounded.fwd R.bounded* {N} {f*} cf le

          at : (Σ Pos λ o → Σ A λ a → f* ≡ R.φ N′ o × TR (P N′) o (out a) × T (not (q a)) × _) → TR (P N) k (pin r) × K₀.Put′ N k l
          at (o , a , refl , xo , nko , _) = proj₁ pp , K₀.outlives (proj₁ pp) (λ Fr → nFr (fl-to {N} {N′} {r} le clr Fr)) (o , a , xoN , nko , ok) (proj₂ pp) yN (proj₁ u*)
            where
              clo : CP.Clear N o
              clo = Across.back-clear R.across {N} {N′} {o} {out a} le xo tt (K.nl-out N′ xo) cf

              xoN : TR (P N) o (out a)
              xoN = proj₂ (upto (Cuts.Bounded.fwd R.bounded {N} {o} clo le) (≼-refl {o})) xo

              nFo : ¬ TB.Fl N′ o
              nFo Fo = nFf (K.fail→ N xoN tt (K.nl-out N xoN) (fl-from {N} {N′} {o} le clo Fo) |> img)
                where
                  _|>_ : ∀ {X Y : Set} → X → (X → Y) → Y
                  x |> f = f x
                  img : TB*.Fl N (R.φ N o) → TB*.Fl N (R.φ N′ o)
                  img = subst (TB*.Fl N) (proj₂ (Steady.img R.steady {N} {N′} {o} le xoN xo tt (K.nl-out N′ xo) cf))

              ok : o ≺ k
              ok = [ (λ og → ≼-≺-≺ {o} {g} {k} og gk) , (λ go → ⊥-elim (nFo (g , a₁ , xg , nkg , go))) ]′ (≼-or-≻ o g)

              clr : CP.Clear N r
              clr {b} bd = ≼-≺-≺ {r} {o} {b} ([ (λ le₀ → le₀) , (λ lt → ⊥-elim (nFr (o , a , xo , nko , lt))) ]′ (≼-or-≻ r o)) (clo bd)

              pp = Steady.pin-pull R.steady {N} {N′} {k} {r} {l} {r*} le x pl y clr (proj₂ u*) held

  put-clear′ : ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P′ N′) k e → K₀.Put′ N′ k l → TB*.Clear′ N l → TB.Clear′ N k
  put-clear′ {N} {N′} {k} {_} {l} le _ (K₀.stays x _ pl _ nFl _) cl* =
    only {N} {k} (Across.put-clear R.across {N} {N′} {k} {_} {l} le x pl (proj₂ (Fe.unfailed {N} {N′} {l} le cl* nFl)))
  put-clear′ {N} {N′} {k} le _ (K₀.moves {y = y} x _ pl _ _ nFy refl) cl* =
    only {N} {k} (Across.put-clear R.across {N} {N′} {k} {_} {y} le x pl (proj₂ (Fe.unfailed {N} {N′} {y} le (up {N} {y} cl*) nFy)))
  put-clear′ {N} {N′} {k} {_} {l} le _ (K₀.outlives {r} x nFr F pl y nFr*) cl* with outlived {N} {N′} {k} {l} le x nFr F pl y nFr* cl*
  ... | x₀ , pu@(K₀.outlives x₁ nFr₀ _ _ _ _) =
    Inter.clear-put← (Own (TR (P′ N)) (K₀.Late′ N)) (φ′ N) (OwnPut (TR (P′ N)) (K₀.Put′ N)) (TB.Bd′ N) (TB*.Bd′ N) (take-bcorr N) {k} {l}
      ((_ , to {N} (K₀.W.left x₁ nFr₀ (R.pin-in x₁))) , pu) cl*
  ... | x₀ , K₀.stays x₁ nF pl₀ y₀ nFl _ = only {N} {k} (Inter.clear-put← _ (R.φ N) (OwnPut (TR (P N)) (R.Put N)) (R.Bd N) (R.Bd* N) (R.bcorr N) ((_ , x₁) , pl₀) (TB*.clear-kept {N} {l} nFl cl*))
  ... | x₀ , K₀.moves {y = y₁} x₁ nF pl₀ y₀ nk nFy refl =
    only {N} {k} (Inter.clear-put← _ (R.φ N) (OwnPut (TR (P N)) (R.Put N)) (R.Bd N) (R.Bd* N) (R.bcorr N) ((_ , x₁) , pl₀) (TB*.clear-kept {N} {y₁} nFy (up {N} {y₁} cl*)))

  ----------------------------------------------------------------------
  -- A row kept at two cuts is imaged alike before the elaborated take's
  -- kept hangs, and placed alike before them.

  img′ : ∀ {N N′ k e e′} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P′ N) k e → TR (P′ N′) k e′ → Unpinned e′ → ¬ K₀.Late′ N′ k
       → TB*.Clear′ N (φ′ N′ k) → ¬ K₀.Late′ N k × φ′ N k ≡ φ′ N′ k
  img′ {N} {N′} {k} le _ x′ un nl cl* with K₀.O.kind N′ (from x′) un
  ... | K₀.O.kept xk nFk _ with rel-pull R {N} {N′} {k} le xk un (K₀.nl-kept N′ xk nl)
                                  (img-clear {N} {N′} {k} le xk un (K₀.nl-kept N′ xk nl) nFk (λ {b} bd → subst (_≺ b) (old N′ xk) (cl* bd)))
  ...   | x₀ , nl₀ , eq , _ = K₀.nl-up N nl₀ , trans (old N x₀) (trans eq (sym (old N′ xk)))
  img′ {N} {N′} le _ x′ un nl cl* | K₀.O.made {o} xo nk nFo (l , refl , m) with rel-pull R {N} {N′} {o} le xo tt (K.nl-out N′ xo) (made-img {N} {N′} {o} {l} le xo nk (Tp.made-lab m) nFo cl*)
  ...   | x₀ , _ , eq , _ = K₀.nl-new N x₀ , trans (new N x₀ nk (Tp.made-lab m)) (trans (cong (_⊕ [ l ]) eq) (sym (new N′ xo nk (Tp.made-lab m))))

  put′ : ∀ {N N′ k e e′ l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P′ N) k e → TR (P′ N′) k e′ → K₀.Put′ N′ k l → TB*.Clear′ N l
       → K₀.Put′ N k l × (K₀.Late′ N′ k → K₀.Late′ N k)
  put′ {N} {N′} {k} {l = l} le _ _ (K₀.stays x nF pl y nFl ok) cl* with Fe.unfailed {N} {N′} {l} le cl* nFl
  ... | nFl₀ , c with rel-put-pull R {N} {N′} {k} {_} {l} le x pl c
  ...   | x₀ , pl₀ , cl₀ , lt = K₀.stays x₀ (λ F → nF (fl-to {N} {N′} {k} le cl₀ F)) pl₀ (row* {N} {N′} {l} le c y) nFl₀ ok , λ { (_ , late) → (_ , x₀) , lt late }
  put′ {N} {N′} {k} le _ _ (K₀.moves {y = y} x nF pl yr nk nFy refl) cl* with Fe.unfailed {N} {N′} {y} le (up {N} {y} cl*) nFy
  ... | nFy₀ , c with rel-put-pull R {N} {N′} {k} {_} {y} le x pl c
  ...   | x₀ , pl₀ , cl₀ , lt = K₀.moves x₀ (λ F → nF (fl-to {N} {N′} {k} le cl₀ F)) pl₀ (row* {N} {N′} {y} le c yr) nk nFy₀ refl , λ { (_ , late) → (_ , x₀) , lt late }
  put′ {N} {N′} {k} {l = l} le _ _ (K₀.outlives x nFr F pl y nFr*) cl* =
    proj₂ (outlived {N} {N′} {k} {l} le x nFr F pl y nFr* cl*) , λ { (_ , late) → ⊥-elim (pin≢ (proj₁ (Corr.late-put (R.corr N′) late x))) }
    where
      pin≢ : ∀ {r} → pin r ≡ skip → ⊥
      pin≢ ()

  pin-pull′ : PinPull Sp (λ N → TR (P′ N)) (λ N → TR (Q′ N)) K₀.Put′ TB.Bd′ TB*.Bd′
  pin-pull′ {N} {N′} {k} {r} {l} {r*} le x pu y cr cr* hc with from {N′} x | from* {N′} y
  ... | K₀.W.left xk nFr _ | K₀.W*.left yl nFr* _ = go (placedOn pu)
    where
      placedOn : K₀.Put′ N′ k l → R.Put N′ k l
      placedOn (K₀.stays _ _ pl _ _ _)         = pl
      placedOn (K₀.outlives _ _ _ pl _ _)    = pl
      placedOn (K₀.moves _ _ _ yr _ _ refl)  = ⊥-elim (R.flat* yr yl)

      u  = Fp.unfailed {N} {N′} {r} le cr nFr
      u* = Fe.unfailed {N} {N′} {r*} le cr* nFr*

      held : CQ.HeldClear N r* l
      held bd = hc (bd , proj₁ u*)

      yN : TR (Q N) l (pin r*)
      yN = proj₂ (Cuts.Bounded.fwd-pin R.bounded* {N} {r*} {l} (proj₂ u*) held le (≼-refl {l})) yl

      go : R.Put N′ k l → TR (P′ N) k (pin r) × K₀.Put′ N k l
      go pl with Steady.pin-pull R.steady {N} {N′} {k} {r} {l} {r*} le xk pl yl (proj₂ u) (proj₂ u*) held
      ... | x₀ , pl₀ = to {N} (K₀.W.left x₀ (proj₁ u) (R.pin-in x₀)) , on (failed? i q (P N) k)
        where
          on : Dec (TB.Fl N k) → K₀.Put′ N k l
          on (yes F) = K₀.outlives x₀ (proj₁ u) F pl₀ yN (proj₁ u*)
          on (no nF) = K₀.stays x₀ nF pl₀ yN (K.pin-unfailed N x₀ nF pl₀) (λ ())

  take-steady : Steady Sp (λ N → TR (P′ N)) (λ N → TR (Q′ N)) φ′ K₀.Put′ K₀.Late′ TB.Bd′ TB*.Bd′
  take-steady = record
    { img = λ {N} {N′} {k} → img′ {N} {N′} {k} ; put = λ {N} {N′} {k} {e} {e′} {l} → put′ {N} {N′} {k} {e} {e′} {l}
    ; pin-pull = λ {N} {N′} {k} {r} {l} {r*} → pin-pull′ {N} {N′} {k} {r} {l} {r*} }

  take-across : Across Sp (λ N → TR (P′ N)) (λ N → TR (Q′ N)) φ′ K₀.Put′ K₀.Late′ TB.Bd′ TB*.Bd′
  take-across = record
    { back-clear = λ {N} {N′} {k} {e} → back-clear′ {N} {N′} {k} {e}
    ; put-clear  = λ {N} {N′} {k} {e} {l} → put-clear′ {N} {N′} {k} {e} {l} }

  rel′ : Rel Sp P′ Q′ s s*
  rel′ = record
    { φ = φ′ ; Put = K₀.Put′ ; Late = K₀.Late′ ; Hd = R.Hd ; corr = corr ; bk = λ N → under-bk (R.bk N) ; in-bk = in-bk
    ; pb-few = λ N l → (proj₁ (R.pb-few N l) ++ proj₁ (R.pb-few N (parent l))) , pb-in N l
    ; Bd = TB.Bd′ ; Bd* = TB*.Bd′ ; bounded = bounded-≃ to from TB.bounded′ ; bounded* = bounded-≃ to* from* TB*.bounded′ ; bcorr = take-bcorr ; across = take-across ; steady = take-steady
    ; func = λ {N} x x′ → Run.func (K₀.O.run-T N) (from x) (from x′)
    ; func* = λ {N} y y′ → Run.func (K₀.O*.run-T N) (from* y) (from* y′)
    ; flat = λ {N} x x′ → Run.flat (K₀.O.run-T N) (from x) (from x′)
    ; flat* = λ {N} y y′ → Run.flat (K₀.O*.run-T N) (from* y) (from* y′)
    ; pin-in = λ {N} x → Run.pin-in (K₀.O.run-T N) (from x)
    ; pin-in* = λ {N} y → Run.pin-in (K₀.O*.run-T N) (from* y)
    ; got = λ N → got-bind (takeRows i q) (R.got N)
    ; got* = λ N → got-bind (takeRows i (passes q)) (R.got* N)
    ; after = λ {N} {k} x → let (y , _ , x₀ , le) = take-row i q (from x) in ≼-trans {s} {y} {k} (R.after x₀) le
    ; after* = λ {N} {l} y → let (w , _ , y₀ , le) = take-row i (passes q) (from* y) in ≼-trans {s*} {w} {l} (R.after* y₀) le
    ; after-φ = after-φ ; pin-after* = pin-after* }

-- Kept folded: a consumer needs only its type, and unfolding the record
-- in a conversion costs the whole table.
opaque
  take-tab : ∀ {A} (i : Bool) (q : A → Bool) {P Q s s* Sp} → Rel Sp P Q s s*
           → Rel Sp (λ N → bind (P N) λ l → just (takeRows i q l)) (λ N → bind (Q N) λ l → just (takeRows i (passes q) l)) s s*
  take-tab i q R = TakeTab.rel′ i q R

-- A take's boundaries: its child's, kept by its rows.
opaque
  unfolding take-tab
  take-bd : ∀ {A} (i : Bool) (q : A → Bool) {P Q s s* Sp} (R : Rel Sp P Q s s*)
          → Rel.Bd (take-tab i q R) ≡ TakeBd.Bd′ i q (λ N → TR (P N)) (Rel.Bd R)
  take-bd i q R = refl

  take-bd* : ∀ {A} (i : Bool) (q : A → Bool) {P Q s s* Sp} (R : Rel Sp P Q s s*)
           → Rel.Bd* (take-tab i q R) ≡ TakeBd.Bd′ i (passes q) (λ N → TR (Q N)) (Rel.Bd* R)
  take-bd* i q R = refl

  -- The hots it hears are its source's.
  take-hears : ∀ {A} (i : Bool) (q : A → Bool) {P Q s s* Sp} (R : Rel Sp P Q s s*) {N m} → Rel.Hd (take-tab i q R) N m → Rel.Hd R N m
  take-hears i q R h = h

-- Children mapping alike, taken alike.
opaque
  unfolding take-tab
  take-cong : ∀ {A} (i : Bool) (q : A → Bool) {P Q s s* Sp Sp′} (R : Rel Sp P Q s s*) (R′ : Rel Sp′ P Q s s*)
            → (∀ N y → Same R R′ N y) → ∀ N y → Same (take-tab i q R) (take-tab i q R′) N y
  take-cong i q {P = P} R R′ e N y₀ = same (moved-cong i q (P N) (λ y → φ≡ (e N y)) y₀) (λ { nl (x , lt) → nl→ (e N y₀) (λ lt₀ → nl (x , lt₀)) lt }) (λ (x , l) → x , lt→ (e N y₀) l)
    (λ { (TakeCut₀.stays x nF pu y nFl ok)      → TakeCut₀.stays x nF (put→ (e N y₀) pu) y nFl ok
       ; (TakeCut₀.moves x nF pu y nk nFy eq)   → TakeCut₀.moves x nF (put→ (e N y₀) pu) y nk nFy eq
       ; (TakeCut₀.outlives x nFr F pu y nFr*)  → TakeCut₀.outlives x nFr F (put→ (e N y₀) pu) y nFr* })
