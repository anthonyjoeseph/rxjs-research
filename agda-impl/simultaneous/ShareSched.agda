{-# OPTIONS --safe --guardedness #-}

-- WHERE `shareˢ` PUTS ITS PARTS: an `empty` trigger, a blocker reading
-- it, and the shared child, queued where the blocker ends (`Share`).
-- Read off the listings: a listed row is a row, and a row is listed.
module simultaneous.ShareSched where

open import Function using (_|>′_)
open import Data.Bool using (Bool; true; false; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; _+_; s≤s; z≤n)
open import Data.Maybe using (just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Tree using (Obs; mergeᶠ; empty; of; flatMap; scan; connect)
open import denotation.Position using (Pos; Label; ix; sub; last; root; _≟ᵖ_; _⊕_)
open import denotation.Events using (Timeline; ending; ofᴱ)
open import denotation.EmissionSet using (EmissionSet; Ev; out; skip; end; pin; Den; DenEnv; enter; Proper; Rejoin; ended; at-out;
  at-end; on-out; _≺_; _≼_; Work; module Op; module Bounded; module Scan; module Values;
  module Joining)
import denotation.EmissionSet as ES
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-absurd; ≼-refl; ≺→≼; ≺-ext; ≺-≼-≺)
open import denotation.Laws.Worlds using (notT; InvAt)
open import denotation.Laws.Cut using (capprox; Step; capprox-is; listed-cut; inv-capprox; ix-asc)
open import denotation.Laws.Reads using (Reads; row-is; capprox-reads)
open import denotation.Laws.Worlds.Leaves using (of-inv)
open import denotation.Laws.BoundedInv using (module BoundedI; end-uniq)
open import denotation.Laws.Nth using (module Nths)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf; rows)
open import quickcheck.Tabled.Exact using (EnvRel; rejoin-exact; proper-exact)
open import quickcheck.Tabled.Exact.Base using (sound; complete)
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.Listing using (listC; listC-is; listC-ok; listC-exact; raw-exact; of-exact; in-raw; Raw; Own; UncutEnv)
open import simultaneous.TableKit using (TR)
open import denotation.Up using (up; up-⊕)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TablePos using (≺-ˡ; _⊕ˡ_; inst-ˡ)
open import simultaneous.TableDen using (DenOf; den; den-ex; den-ok; den-cons; Admits; admits-ix; admits-at; admits-step)
open import simultaneous.TreeBounded using (listHot; admits-body)
open import simultaneous.TableRows using (part-≺)
open import simultaneous.DenRows using (map-out′; hot-out; scan-out; bounded-out; each-one)

open Elaborate {C = Timeline} ending using (blockˢ)

------------------------------------------------------------------------
-- Rows read off listings

-- An operator's row before truncation is a row, the program read as `d`.
raw-in : ∀ {Γ X} K n (o : Obs Timeline Γ X) → Own o → {ρL : All Tb.Listed Γ} {ρD : DenEnv Γ} {d : Den X} → capprox K n o ρD ≡ d → EnvRel ρL ρD → UncutEnv ρL
       → ∀ p {q e} → Raw d p q e → enter (capprox K n o ρD) p q e
raw-in K n o ow {ρD = ρD} eq ex u p {q} {e} x with listC-ok K n o u p
... | l , el , ul = row-is (sym (capprox-is K n o ρD))
  (in-raw (Step K n o ρD) p (raw-exact K n o ow ex p (trans (sym (listC-is K n o _ p)) el)) ul (subst (λ w → Raw w p q e) (trans (sym eq) (capprox-is K n o ρD)) x))

-- An `of`'s rows.
of-ent : ∀ {X : Set} (xs : List X) p {q e} → ES.InE (ofᴱ p 0 xs) q e → enter (Op.of xs) p q e
of-ent xs p = in-raw (Op.of xs) p (λ _ → of-exact p xs) refl

-- The blocker lists nothing, over its trigger; an `empty` lists its end
-- only; a pair's flatMap reads its lanes at its values.
block-is : ∀ {Γ X} K n (ρ : DenEnv (⊤ ∷ Γ)) → capprox K n (blockˢ {X = X}) ρ ≡ Op.flatMap (mergeᶠ nothing) (λ _ → Op.of []) (lookup ρ (here refl))
block-is K n ρ = listed-cut K n (mergeᶠ nothing) (λ _ → []) (here refl) ρ

empty-out : ∀ {X : Set} p {k y} → enter (Op.empty {A = X}) p k (out y) → ⊥
empty-out p (() , _)

pairs-is : ∀ {Γ X Y} K n (f : X → Obs Timeline Γ Y) xs (ρ : DenEnv Γ)
         → capprox K n (flatMap (mergeᶠ (just 1)) f (of xs)) ρ ≡ Op.flatMap (mergeᶠ (just 1)) (λ a → capprox K n (f a) ρ) (Op.of xs)
pairs-is K n = Reads.pair-is (capprox-reads K n) (mergeᶠ (just 1))

-- A connect's hot, read before truncation.
hot-in : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} (u : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) c N p {q e}
       → Rejoin p (Proper (enter (capprox (3 + N) n o (den D N)) (c ⊕ [ ix 1 ]))) q e
       → enter (ES.hot (Proper (enter (capprox (3 + N) n o (den D N)) (c ⊕ [ ix 1 ])))) p q e
hot-in n o u D c N p x with listC-ok (3 + N) n o (u N) (c ⊕ [ ix 1 ])
... | l , eq , ul = in-raw (ES.hot _) p (rejoin-exact (proper-exact (listC-exact (3 + N) n o (den-ex D N) (c ⊕ [ ix 1 ]) eq)) p) ul x

-- A listed row is a row.
tr-in : ∀ {Γ X} K n (o : Obs Timeline Γ X) {ρL : All Tb.Listed Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD → UncutEnv ρL
      → ∀ p {k e} → TR (listC K n o ρL p) k e → enter (capprox K n o ρD) p k e
tr-in K n o ex u p (l , eq , r) with listC-ok K n o u p
... | l′ , eq′ , ul with trans (sym eq) eq′
...   | refl = sound (listC-exact K n o ex p eq ul) r

-- A row is listed.
tr-out : ∀ {Γ X} K n (o : Obs Timeline Γ X) {ρL : All Tb.Listed Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD → UncutEnv ρL
       → ∀ p {k e} → enter (capprox K n o ρD) p k e → TR (listC K n o ρL p) k e
tr-out K n o ex u p x with listC-ok K n o u p
... | l , eq , ul = l , eq , complete (listC-exact K n o ex p eq ul) x

------------------------------------------------------------------------
-- A share at `c`: an `empty` trigger, read by a concat whose first lane,
-- the blocker, ends on the trigger's end, and whose second, the child,
-- is queued behind it

module Share {Θ : List Set} {B : Set} n (F : Bool → Obs Timeline (⊤ ∷ Θ) B) (fb : F true ≡ blockˢ)
             {ρ : ℕ → All Tb.Listed Θ} (u : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) (c : Pos) (ac : Admits D c) (N : ℕ) where

  K : ℕ
  K = 3 + N

  Sh : Obs Timeline (⊤ ∷ Θ) B
  Sh = flatMap (mergeᶠ (just 1)) F (of (true ∷ false ∷ []))

  L₁ S bq T′ Xp : Pos
  L₁ = c ⊕ [ ix 1 ]
  S = (c ⊕ [ ix 0 ]) ⊕ [ ix 1 ]
  bq = (S ⊕ [ ix 0 ]) ⊕ [ ix 1 ]
  T′ = c ⊕ˡ (ix 1 ∷ last ∷ sub bq ∷ [])
  Xp = T′ ⊕ [ ix 1 ]

  ρ₀ : DenEnv Θ
  ρ₀ = den D N

  h₁ = listHot n (empty {A = ⊤}) u D c ac
  D₁ = den-cons h₁

  a₁ : Admits D₁ (c ⊕ [ ix 0 ])
  a₁ = admits-body n (empty {A = ⊤}) u D c ac

  trig : ℕ → Tb.Listed ⊤
  trig N′ = hotOf (proj₁ (listC-ok (3 + N′) n (empty {A = ⊤}) (u N′) L₁))

  ℓ₁ : ℕ → All Tb.Listed (⊤ ∷ Θ)
  ℓ₁ N′ = trig N′ ∷ ρ N′

  u₁ : ∀ N′ → UncutEnv (ℓ₁ N′)
  u₁ N′ = proj₂ (proj₂ (listC-ok (3 + N′) n (empty {A = ⊤}) (u N′) L₁)) , u N′

  ρ₁ = den D₁ N

  σ₁ : EmissionSet ⊤
  σ₁ = enter (capprox K n (empty {A = ⊤}) ρ₀) L₁

  σ₂ : EmissionSet B
  σ₂ = enter (capprox K n Sh ρ₁) S

  -- The trigger, an `empty`; the share, a concat of its children.
  σ₁-is : capprox K n (empty {A = ⊤}) ρ₀ ≡ Op.empty
  σ₁-is = capprox-is K n empty ρ₀

  shD : Den B
  shD = Op.flatMap (mergeᶠ (just 1)) (λ b → capprox K n (F b) ρ₁) (Op.of (true ∷ false ∷ []))

  Sh-is : capprox K n Sh ρ₁ ≡ shD
  Sh-is = pairs-is K n F (true ∷ false ∷ []) ρ₁

  -- The trigger: its end only.
  opaque
    σ₁-end : σ₁ (L₁ ⊕ [ last ]) end
    σ₁-end = raw-in K n (empty {A = ⊤}) tt σ₁-is (den-ex D N) (u N) L₁ at-end

  opaque
    σ₁-end⁻ : ∀ {c′} → σ₁ c′ end → c′ ≡ L₁ ⊕ [ last ]
    σ₁-end⁻ r with row-is σ₁-is r
    ... | (at-end , _) = refl

  H₁-end : Proper σ₁ (L₁ ⊕ [ last ]) end
  H₁-end = σ₁-end , λ c′ → subst (λ c″ → (L₁ ⊕ [ last ]) ≼ c″) (sym (σ₁-end⁻ c′)) (≼-refl {L₁ ⊕ [ last ]})

  -- The blocker reads the trigger's end, and nothing else.
  bq-L₁ : bq ≺ (L₁ ⊕ [ last ])
  bq-L₁ = part-≺ c (ix 1 ∷ ix 0 ∷ ix 1 ∷ []) (last ∷ []) refl

  r₁-end : enter (ES.hot (Proper σ₁)) bq T′ end
  r₁-end = hot-in n (empty {A = ⊤}) u D c N bq (ended H₁-end bq-L₁)

  -- The trigger, joined anywhere, holds its end only.
  opaque
    hot-no : ∀ {z k y} → enter (ES.hot (Proper σ₁)) z k (out y) → ⊥
    hot-no r with hot-out r
    ... | _ , (x , _) , _ = empty-out L₁ (row-is σ₁-is x)

  opaque
    hot-skip : ∀ {z k} → enter (ES.hot (Proper σ₁)) z k skip → ⊥
    hot-skip (ES.shown (x , _) _ _ , _) with row-is σ₁-is x
    ... | (() , _)
    hot-skip (ES.heard (x , _) _ , _) with row-is σ₁-is x
    ... | (() , _)

  hot-pin : ∀ {z k r} → enter (ES.hot (Proper σ₁)) z k (pin r) → ⊥
  hot-pin (ES.shown _ () _ , _)

  -- The concat's two values.
  Os : EmissionSet Bool
  Os = enter (Op.of (true ∷ false ∷ [])) S

  module Bs = Bounded 1 (λ b → capprox K n (F b) ρ₁) Os
  open Nths Os using () renaming (nth-inj to nth-injS; nth-val to nth-valS) public

  aS : Admits D₁ S
  aS = admits-step D₁ a₁

  okS = admits-at D₁ aS N
  module BS = BoundedI okS 1 (λ b → capprox K n (F b) ρ₁) (λ b → inv-capprox K n (F b) ρ₁ (den-ok D₁ N))
    (of-inv (true ∷ false ∷ []) S okS)

  opaque
    os₀ : Os (S ⊕ [ ix 0 ]) (out true)
    os₀ = of-ent (true ∷ false ∷ []) S at-out

  opaque
    os₁ : Os (S ⊕ [ ix 1 ]) (out false)
    os₁ = of-ent (true ∷ false ∷ []) S (on-out at-out)

  opaque
    os-end : Os (S ⊕ [ last ]) end
    os-end = of-ent (true ∷ false ∷ []) S (on-out (on-out at-end))

  S01 : (S ⊕ [ ix 0 ]) ≺ (S ⊕ [ ix 1 ])
  S01 = ix-asc S (s≤s z≤n)

  os-min : ∀ {k b} → Os k (out b) → (S ⊕ [ ix 0 ]) ≼ k
  os-min (at-out , _)                 = ≼-refl {S ⊕ [ ix 0 ]}
  os-min (on-out at-out , _)          = ≺→≼ {S ⊕ [ ix 0 ]} {S ⊕ [ ix 1 ]} S01
  os-min (on-out (on-out ()) , _)

  os-nx : Values.Next Os (S ⊕ [ ix 0 ]) (S ⊕ [ ix 1 ])
  os-nx (at-out , _)        lt = ⊥-elim (≺-irrefl {S ⊕ [ ix 0 ]} lt)
  os-nx (on-out at-out , _) _  = ≼-refl {S ⊕ [ ix 1 ]}
  os-nx (on-out (on-out ()) , _) _

  nS₀ : Values.Nth Os 0 (S ⊕ [ ix 0 ]) true
  nS₀ = Values.first os₀ os-min

  nS₁ : Values.Nth Os 1 (S ⊕ [ ix 1 ]) false
  nS₁ = Values.next nS₀ os₁ S01 os-nx

  -- The blocker, subscribed at `bq`, ends at `T′`, there only.
  abq : Admits D₁ bq
  abq = admits-ix D₁ 1 (admits-ix D₁ 0 aS)

  Iblk : InvAt _ bq (enter (capprox K n (F true) ρ₁) bq)
  Iblk = inv-capprox K n (F true) ρ₁ (den-ok D₁ N) bq (admits-at D₁ abq N)

  opaque
    blk-end : enter (capprox K n (F true) ρ₁) bq T′ end
    blk-end = subst (λ o′ → enter (capprox K n o′ ρ₁) bq T′ end) (sym fb)
      (raw-in K n (blockˢ {X = B}) tt {ℓ₁ N} (block-is K n ρ₁) (den-ex D₁ N) (u₁ N) bq
        (Joining.oend r₁-end ((T′ , r₁-end , ≼-refl {T′}) , λ hq _ _ _ → ⊥-elim (hot-no hq))))

  bq-T : bq ≺ T′
  bq-T = part-≺ c (ix 1 ∷ ix 0 ∷ ix 1 ∷ []) (last ∷ sub bq ∷ []) refl

  sbS₀ : Bs.Sub 0 (S ⊕ [ ix 0 ]) bq true
  sbS₀ = nS₀ , Bs.room (s≤s z≤n)

  blk-ends : Bs.Ends 0 [] T′
  blk-ends = S ⊕ [ ix 0 ] , true , bq , nS₀ , Bs.room (s≤s z≤n) , (blk-end , bq-T)

  opaque
    blk-uniq : ∀ {c′} → Bs.Ends 0 [] c′ → c′ ≡ T′
    blk-uniq (_ , _ , _ , nq , sq , af) with BS.sub-fun (nq , sq) sbS₀
    ... | refl , refl , refl = end-uniq Iblk (proj₁ af) blk-end

  S1-T : (S ⊕ [ ix 1 ]) ≺ T′
  S1-T = part-≺ c (ix 1 ∷ ix 1 ∷ []) (last ∷ sub bq ∷ []) refl

  nKS : ¬ Bs.Kth (_≺ T′) (Bs.Sched 1) 0
  nKS (inj₁ (c′ , ec , lt)) = ≺-irrefl {T′} (subst (_≺ T′) (blk-uniq ec) lt)
  nKS (inj₂ ())

  -- The child, queued where the blocker ends.
  sbX : Bs.Sub 1 (S ⊕ [ ix 1 ]) Xp false
  sbX = nS₁ , Bs.queued (s≤s z≤n) S1-T (inj₁ (T′ , blk-ends , refl)) (inj₁ (T′ , blk-ends , ≼-refl {T′})) nKS

  T-X : T′ ≺ Xp
  T-X = ≺-ext T′ []

  Sl-T : (S ⊕ [ last ]) ≺ T′
  Sl-T = part-≺ c (ix 1 ∷ last ∷ []) (last ∷ sub bq ∷ []) refl

  S0-T : (S ⊕ [ ix 0 ]) ≺ T′
  S0-T = part-≺ c (ix 1 ∷ ix 0 ∷ []) (last ∷ sub bq ∷ []) refl

  -- The child's rows, but its end, are the share's.
  opaque
    share-row : ∀ {k e} → enter (capprox K n (F false) ρ₁) Xp k e → Xp ≺ k → Work e → σ₂ k e
    share-row r lt w = raw-in K n Sh tt {ℓ₁ N} Sh-is (den-ex D₁ N) (u₁ N) S (Joining.lane os₁ (1 , false , nS₁) (1 , Xp , sbX , (r , lt)) (λ ()) w)

  share-out : ∀ {k y} → enter (capprox K n (F false) ρ₁) Xp k (out y) → Xp ≺ k → σ₂ k (out y)
  share-out r lt = share-row r lt tt

  -- The share ends only once the child has: an end of the share is done,
  -- the concat's end and its second value's lane ended by it.
  S1-Sl : (S ⊕ [ ix 1 ]) ≺ (S ⊕ [ last ])
  S1-Sl = part-≺ S [] [] refl

  os-end⁻ : ∀ {c′} → Os c′ end → c′ ≡ S ⊕ [ last ]
  os-end⁻ (on-out (on-out at-end) , _) = refl

  opaque
    child-lane : ∀ {c′} → (Σ Pos λ c₂ → Bs.Lane (S ⊕ [ ix 1 ]) false c₂ end × c₂ ≼ c′)
               → Σ Pos λ c₀ → enter (capprox K n (F false) ρ₁) Xp c₀ end × Xp ≺ c₀ × c₀ ≼ c′
    child-lane (c₂ , (i , s , sb , (xe , lt)) , le) with nth-injS (proj₁ sb) nS₁
    ... | refl with BS.sub-fun sb sbX
    ...   | (_ , _ , refl) = c₂ , xe , lt , le

  child-ended : ∀ {c′} → Bs.Done c′ → Σ Pos λ c₀ → enter (capprox K n (F false) ρ₁) Xp c₀ end × Xp ≺ c₀ × c₀ ≼ c′
  child-ended {c′} ((c₀ , oe , le) , ln) =
    child-lane {c′} (ln os₁ (1 , false , nS₁) (≺-≼-≺ {S ⊕ [ ix 1 ]} {c₀} {c′} (subst ((S ⊕ [ ix 1 ]) ≺_) (sym (os-end⁻ oe)) S1-Sl) le) (λ ()))

  opaque
    share-end⁻ : ∀ {c′} → σ₂ c′ end → Σ Pos λ c₀ → enter (capprox K n (F false) ρ₁) Xp c₀ end × Xp ≺ c₀ × c₀ ≼ c′
    share-end⁻ r = go (row-is Sh-is r)
      where
        go : ∀ {c′} → enter shD S c′ end → Σ Pos λ c₀ → enter (capprox K n (F false) ρ₁) Xp c₀ end × Xp ≺ c₀ × c₀ ≼ c′
        go (Joining.oend _ d , _)          = child-ended d
        go (Joining.lend _ _ _ _ _ d , _)  = child-ended d
        go (Joining.lane _ _ _ _ () , _)
        go (Joining.run () _ , _)
        go (Joining.rend () _ _ , _)

  -- The blocker sends no value, so the share's values are the child's.
  opaque
    no-blk : ∀ {s′ k y} → enter (capprox K n (F true) ρ₁) s′ k (out y) → ⊥
    no-blk {s′} {k} {y} r with each-one (λ _ → []) (lookup ρ₁ (here refl)) s′ (row-is (block-is K n ρ₁) (subst (λ o′ → enter (capprox K n o′ ρ₁) s′ k (out y)) fb r))
    ... | _ , _ , _ , ()

  opaque
    share-val⁻ : ∀ {k y} → σ₂ k (out y) → enter (capprox K n (F false) ρ₁) Xp k (out y)
    share-val⁻ r = go (row-is Sh-is r)
      where
        go : ∀ {k y} → enter shD S k (out y) → enter (capprox K n (F false) ρ₁) Xp k (out y)
        go (Joining.lane (at-out , _) _ (_ , _ , _ , (r , _)) _ _ , _) = ⊥-elim (no-blk r)
        go (Joining.lane (on-out at-out , _) _ (i , s , sb , (r , _)) _ _ , _) with nth-injS (proj₁ sb) nS₁
        ... | refl with BS.sub-fun sb sbX
        ...   | (_ , _ , refl) = r
        go (Joining.lane (on-out (on-out ()) , _) _ _ _ _ , _)
        go (Joining.run () _ , _)

  -- The blocker shows no work: the trigger it reads holds none.
  opaque
    blk-work : ∀ {s′ k e} → enter (capprox K n (F true) ρ₁) s′ k e → Work e → ⊥
    blk-work {s′} {k} {e} r = go (row-is (block-is K n ρ₁) (subst (λ o′ → enter (capprox K n o′ ρ₁) s′ k e) fb r))
      where
        go : enter (Op.flatMap (mergeᶠ nothing) (λ _ → Op.of []) (lookup ρ₁ (here refl))) s′ k e → Work e → ⊥
        go (Joining.val oq , _)                _ = hot-no oq
        go (Joining.step oq , _)               _ = hot-skip oq
        go (Joining.opin oq , _)               _ = hot-pin oq
        go (Joining.oend _ _ , _)              ()
        go (Joining.opass {c = c₀} oc nd , _)  _ = nd ((c₀ , oc , ≼-refl {c₀}) , λ oq _ _ _ → ⊥-elim (hot-no oq))
        go (Joining.lane oq _ _ _ _ , _)       _ = hot-no oq
        go (Joining.lend oq _ _ _ _ _ , _)     _ = hot-no oq
        go (Joining.lpass oq _ _ _ _ _ , _)    _ = hot-no oq
        go (Joining.hand oq _ _ _ _ , _)       _ = hot-no oq
        go (Joining.left oq _ _ _ _ , _)       _ = hot-no oq
        go (Joining.run () _ , _)              _
        go (Joining.rend () _ _ , _)           _
        go (Joining.rpass () _ _ , _)          _
        go (Joining.rhand () _ , _)            _

  -- The share's instant: the concat's rows and the blocker's end lie in it.
  iS : ∀ ys → instantOf (S ⊕ ys) ≡ instantOf c
  iS ys = trans (inst-⊕ S ys) (trans (inst-⊕ (c ⊕ [ ix 0 ]) [ ix 1 ]) (inst-⊕ c [ ix 0 ]))

  os-inst : ∀ {q e} → Os q e → instantOf q ≡ instantOf c
  os-inst (at-out , _)                 = iS [ ix 0 ]
  os-inst (on-out at-out , _)          = iS [ ix 1 ]
  os-inst (on-out (on-out at-end) , _) = iS [ last ]

  opaque
    blk-inst : ∀ {i s c′} → Bs.Sub i (S ⊕ [ ix 0 ]) s true → enter (capprox K n (F true) ρ₁) s c′ end → instantOf c′ ≡ instantOf c
    blk-inst sb r with nth-injS (proj₁ sb) nS₀
    ... | refl with BS.sub-fun sb sbS₀
    ...   | (_ , _ , refl) = trans (cong instantOf (end-uniq Iblk r blk-end)) (inst-ˡ c (ix 1 ∷ last ∷ sub bq ∷ []))

  -- A row of the child, or at or just past the child's end.
  ChildAt : Pos → Ev B → Set
  ChildAt k e = Σ Pos λ c₀ → Σ (Ev B) λ e₀ → enter (capprox K n (F false) ρ₁) Xp c₀ e₀ × Xp ≺ c₀ × instantOf c₀ ≡ instantOf k
                × (k ≡ c₀ × e₀ ≡ e ⊎ e₀ ≡ end)

  opaque
    child-row : ∀ {i s k e} → Bs.Sub i (S ⊕ [ ix 1 ]) s false → enter (capprox K n (F false) ρ₁) s k e → s ≺ k → ChildAt k e
    child-row {k = k} {e} sb r lt with nth-injS (proj₁ sb) nS₁
    ... | refl with BS.sub-fun sb sbX
    ...   | (_ , _ , refl) = k , e , r , lt , refl , inj₁ (refl , refl)

  opaque
    child-end : ∀ {i s c′ k e} → Bs.Sub i (S ⊕ [ ix 1 ]) s false → enter (capprox K n (F false) ρ₁) s c′ end → s ≺ c′
              → instantOf c′ ≡ instantOf k → ChildAt k e
    child-end {c′ = c′} sb r lt ie with nth-injS (proj₁ sb) nS₁
    ... | refl with BS.sub-fun sb sbX
    ...   | (_ , _ , refl) = c′ , end , r , lt , ie , inj₂ refl

  -- A row of the share is in the share's instant or the child's.
  opaque
    share-inst⁻ : ∀ {k e} → σ₂ k e → instantOf k ≡ instantOf c ⊎ ChildAt k e
    share-inst⁻ r = go (row-is Sh-is r)
      where
        go : ∀ {k e} → enter shD S k e → instantOf k ≡ instantOf c ⊎ ChildAt k e
        go (Joining.val {q = q} oq , _) = inj₁ (trans (inst-⊕ q [ ix 0 ]) (os-inst oq))
        go (Joining.step oq , _)        = inj₁ (os-inst oq)
        go (Joining.opin oq , _)        = inj₁ (os-inst oq)
        go (Joining.oend oc _ , _)      = inj₁ (os-inst oc)
        go (Joining.opass oc _ , _)     = inj₁ (os-inst oc)
        go (Joining.lane (at-out , _) _ (_ , _ , _ , (r , _)) _ w , _)         = ⊥-elim (blk-work r w)
        go (Joining.lane (on-out at-out , _) _ (_ , _ , sb , (r , lt)) _ _ , _) = inj₂ (child-row sb r lt)
        go (Joining.lane (on-out (on-out ()) , _) _ _ _ _ , _)
        go (Joining.lend (at-out , _) _ (_ , _ , sb , (r , _)) _ _ _ , _)         = inj₁ (blk-inst sb r)
        go (Joining.lend (on-out at-out , _) _ (_ , _ , sb , (r , lt)) _ _ _ , _) = inj₂ (child-end sb r lt refl)
        go (Joining.lend (on-out (on-out ()) , _) _ _ _ _ _ , _)
        go (Joining.lpass (at-out , _) _ (_ , _ , sb , (r , _)) _ _ _ , _)         = inj₁ (blk-inst sb r)
        go (Joining.lpass (on-out at-out , _) _ (_ , _ , sb , (r , lt)) _ _ _ , _) = inj₂ (child-end sb r lt refl)
        go (Joining.lpass (on-out (on-out ()) , _) _ _ _ _ _ , _)
        go (Joining.hand {c = c′} (at-out , _) _ (_ , _ , sb , (r , _)) _ _ , _)         =
          inj₁ (trans (inst-⊕ c′ [ ix 0 ]) (blk-inst sb r))
        go (Joining.hand {c = c′} (on-out at-out , _) _ (_ , _ , sb , (r , lt)) _ _ , _) =
          inj₂ (child-end sb r lt (sym (inst-⊕ c′ [ ix 0 ])))
        go (Joining.hand (on-out (on-out ()) , _) _ _ _ _ , _)
        go (Joining.left (at-out , _) _ (_ , _ , _ , (r , _)) _ _ , _)         = ⊥-elim (blk-work r tt)
        go (Joining.left (on-out at-out , _) _ (_ , _ , sb , (r , lt)) _ _ , _) = inj₂ (child-row sb r lt)
        go (Joining.left (on-out (on-out ()) , _) _ _ _ _ , _)
        go (Joining.run () _ , _)
        go (Joining.rend () _ _ , _)
        go (Joining.rpass () _ _ , _)
        go (Joining.rhand () _ , _)

  -- The share ends where the child does.
  module ShareEnd {e : Pos} (xe : enter (capprox K n (F false) ρ₁) Xp e end) (lx : Xp ≺ e) where

    T-e : T′ ≺ e
    T-e = ≺-trans {T′} {Xp} {e} T-X lx

    snoc-inj : ∀ {y} → e ⊕ [ ix 1 ] ≡ y ⊕ [ ix 1 ] → e ≡ y
    snoc-inj {y} eq = trans (sym (up-⊕ e (ix 1))) (trans (cong up eq) (up-⊕ y (ix 1)))

    not-at : ∀ {y} → e ≡ y → y ≺ e → ⊥
    not-at refl lt = ≺-irrefl {e} lt

    opaque
      hand-at : ∀ {i q a} → Os q (out a) → Bs.Sub i q (e ⊕ [ ix 1 ]) a → ⊥
      hand-at (at-out , _) sb with nth-injS (proj₁ sb) nS₀
      ... | refl = not-at (snoc-inj (proj₂ (proj₂ (BS.sub-fun sb sbS₀)))) (≺-trans {S ⊕ [ ix 0 ]} {T′} {e} S0-T T-e)
      hand-at (on-out at-out , _) sb with nth-injS (proj₁ sb) nS₁
      ... | refl = not-at (snoc-inj (proj₂ (proj₂ (BS.sub-fun sb sbX)))) T-e
      hand-at (on-out (on-out ()) , _) _

    hand-no : ¬ Bs.Queued e
    hand-no (_ , _ , _ , sb) = hand-at (nth-valS (proj₁ sb)) sb

    opaque
      share-end : σ₂ e end
      share-end = raw-in K n Sh tt {ℓ₁ N} Sh-is (den-ex D₁ N) (u₁ N) S
        (Joining.lend os₁ (1 , false , nS₁) (1 , Xp , sbX , (xe , lx)) (λ ()) hand-no
          ((S ⊕ [ last ] , os-end , ≺→≼ {S ⊕ [ last ]} {e} (≺-trans {S ⊕ [ last ]} {T′} {e} Sl-T T-e)) ,
           λ { (at-out , _) _ _ _ → T′ , (0 , bq , sbS₀ , (blk-end , bq-T)) , ≺→≼ {T′} {e} T-e
             ; (on-out at-out , _) _ _ _ → e , (1 , Xp , sbX , (xe , lx)) , ≼-refl {e}
             ; (on-out (on-out ()) , _) _ _ _ }))
