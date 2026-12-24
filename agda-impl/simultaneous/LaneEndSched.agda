-- WHERE `laneˢ` PUTS A LANE'S PARTS, subscribed at `st`: its trigger,
-- its share and its gate, the frame's schedule, and what each part's
-- lane can end the take with (`Peel`).  `LaneEnd` reads the lane's end
-- off them.
module simultaneous.LaneEndSched where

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
open import denotation.Events using (Timeline; fresh; ofᴱ)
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
open import simultaneous.SObs using (lone; Part; lanePart; burstPart; module Elaborate)
open import simultaneous.Listing using (listC; listC-is; listC-ok; listC-exact; raw-exact; of-exact; in-raw; Raw; Own; UncutEnv)
open import simultaneous.TableKit using (TR)
open import denotation.Up using (up; up-⊕)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TablePos using (⊕ˡ-⊕; _⊕ˡ_; inst-ˡ)
open import simultaneous.TableDen using (DenOf; den; den-ex; den-ok; den-cons; Admits; admits-ix; admits-at; admits-step)
open import simultaneous.TreeBounded using (listHot; admits-body)
open import simultaneous.TableRows using (part-≺)
open import simultaneous.DenRows using (map-out′; hot-out; scan-out; bounded-out; each-one)
open import simultaneous.ElabUndone using (Undone; tell-undone)
open import simultaneous.InstEmit using (begin; laneStart; laneDone; valuesOf)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; laneˢ; shareˢ; blockˢ; laneSrc; elab; counted; framed; piece; laneStep; undone; marked)

------------------------------------------------------------------------
-- Where `laneˢ` puts things, subscribed at `st`

-- The elaborated lane, queued behind the blocker.
laneXt : Pos → List Label
laneXt st = ix 1 ∷ last ∷ sub (st ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []

-- The lane part's connect, the elaborated lane, the share's reader.
laneL laneX readerR : Pos → Pos
laneL st = st ⊕ˡ (ix 0 ∷ ix 1 ∷ [])
laneX st = laneL st ⊕ˡ laneXt st
readerR st = laneL st ⊕ˡ (ix 0 ∷ ix 0 ∷ ix 1 ∷ ix 1 ∷ [])

-- Where `counted` sends what its scan reads at `r`.
emitAt : Pos → Pos
emitAt r = r ⊕ˡ (ix 1 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ [])

≺-ˡ : ∀ x l ls → x ≺ (x ⊕ˡ (l ∷ ls))
≺-ˡ x l ls = subst (x ≺_) (sym (⊕ˡ-⊕ x (l ∷ ls))) (≺-ext x ls)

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

-- Whether a list holds an end at `k`.
isEnd : ∀ {X : Set} (e : Ev X) → Dec (e ≡ end)
isEnd (out _) = no λ ()
isEnd skip    = no λ ()
isEnd end     = yes refl
isEnd (pin _) = no λ ()

dec-end : ∀ {X : Set} (rs : List (Tb.Row X)) k → Dec ((k , end) ∈ rs)
dec-end []              k = no λ ()
dec-end ((k′ , e) ∷ rs) k with k ≟ᵖ k′ | isEnd e | dec-end rs k
... | yes refl | yes refl | _     = yes (here refl)
... | _        | _        | yes m = yes (there m)
... | no ne    | _        | no ¬m = no λ { (here refl) → ne refl ; (there m) → ¬m m }
... | yes refl | no ne    | no ¬m = no λ { (here refl) → ne refl ; (there m) → ¬m m }

-- Whether a list holds a value at `k`.
dec-val : ∀ {X : Set} (rs : List (Tb.Row X)) k → Dec (Σ X λ a → (k , out a) ∈ rs)
dec-val []              k = no λ { (_ , ()) }
dec-val ((k′ , e) ∷ rs) k with dec-val rs k
... | yes (b , m) = yes (b , there m)
... | no ¬m       = at-head e ¬m
  where
    at-head : ∀ e → ¬ (Σ _ λ a → (k , out a) ∈ rs) → Dec (Σ _ λ a → (k , out a) ∈ ((k′ , e) ∷ rs))
    at-head (out a) ¬m with k ≟ᵖ k′
    ... | yes refl = yes (a , here refl)
    ... | no ne    = no λ { (_ , here refl) → ne refl ; (b , there m) → ¬m (b , m) }
    at-head skip    ¬m = no λ { (_ , here ()) ; (b , there m) → ¬m (b , m) }
    at-head end     ¬m = no λ { (_ , here ()) ; (b , there m) → ¬m (b , m) }
    at-head (pin _) ¬m = no λ { (_ , here ()) ; (b , there m) → ¬m (b , m) }

-- A listed program's value at `k`, decided by its listing.
dec-row : ∀ {Γ X} K n (o : Obs Timeline Γ X) {ρL : All Tb.Listed Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD → UncutEnv ρL
        → ∀ p k → Dec (Σ X λ a → enter (capprox K n o ρD) p k (out a))
dec-row K n o ex u p k with listC-ok K n o u p
... | l , eq , ul with dec-val (rows l) k
...   | yes (a , m) = yes (a , sound (listC-exact K n o ex p eq ul) m)
...   | no ¬m       = no λ (a , r) → ¬m (a , complete (listC-exact K n o ex p eq ul) r)

-- A scan's state at a row folds the one value there.
acc-last : ∀ {X Y : Set} {f : Y → X → Y} {z : Y} {t : ES.EmissionSet X} {v a₀}
         → (∀ {a} → t v (out a) → a ≡ a₀) → ∀ {y} → Scan.Acc f z t v y → Σ Y λ b → y ≡ f b a₀
acc-last one (Scan.acc₀ r _) with one r
... | refl = _ , refl
acc-last one (Scan.acc _ r _ _) with one r
... | refl = _ , refl

-- An `of` of one value shows it at its first child.
-- The parts are apart.
burst≢lane : burstPart ≡ lanePart → ⊥
burst≢lane ()

of-one : ∀ {X : Set} p (x : X) {q y} → ES.InE (ofᴱ p 0 (x ∷ [])) q (out y) → q ≡ p ⊕ [ ix 0 ] × y ≡ x
of-one p x at-out      = refl , refl
of-one p x (on-out ())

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

  h₁ = listHot false n (empty {A = ⊤}) u D c ac
  D₁ = den-cons h₁

  a₁ : Admits D₁ (c ⊕ [ ix 0 ])
  a₁ = admits-body false n (empty {A = ⊤}) u D c ac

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

------------------------------------------------------------------------
-- The lane

module Ending {Θ : List Set} {B : Set} n {Γ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ′ → X ∈ ⊤ ∷ Θ) (o : Obs Timeline Γ′ B)
              {ρ : ℕ → All Tb.Listed Θ} (u : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) (st : Pos) (ad : Admits D st) (N : ℕ)
              (ux : ∀ h → Undone (capprox (3 + N) n (elab ρ′ o) (h ∷ den D N))) where

  K : ℕ
  K = 3 + N

  -- The two parts' children: the blocker, then the elaborated lane in
  -- the lane part only.
  x : Part → Bool → Obs Timeline (⊤ ∷ Θ) (IE B)
  x k c = laneSrc ρ′ o k c

  Sh : Part → Obs Timeline (⊤ ∷ Θ) (IE B)
  Sh k = flatMap (mergeᶠ (just 1)) (x k) (of (true ∷ false ∷ []))

  M : Obs Timeline Θ (IE B)
  M = flatMap (mergeᶠ nothing) (λ k → shareˢ (x k) (counted (framed k))) (of (lanePart ∷ burstPart ∷ []))

  -- A part's share, folded: a merge over the parts then compares it by
  -- name, rather than unfolding both sides through the denotation.
  opaque
    Sh′ : Part → Obs Timeline Θ (IE B)
    Sh′ k = shareˢ (x k) (counted (framed k))

    M-eq : M ≡ flatMap (mergeᶠ nothing) Sh′ (of (lanePart ∷ burstPart ∷ []))
    M-eq = refl

  z₀ : Routes × IE B
  z₀ = (root , 0) , marked begin

  ld : IE B
  ld = marked (laneDone 0)

  ρ₀ : DenEnv Θ
  ρ₀ = den D N

  -- The blocker sends nothing.
  opaque
    blk-u : ∀ {Γ} (ρ : DenEnv (⊤ ∷ Γ)) → Undone (capprox K n (blockˢ {X = IE B}) ρ)
    blk-u ρ p r with each-one (λ _ → []) (lookup ρ (here refl)) p (row-is (block-is K n ρ) r)
    ... | _ , _ , _ , ()

  -- No child of a part ends a lane.
  opaque
    ux′ : ∀ k c h → Undone (capprox K n (x k c) (h ∷ ρ₀))
    ux′ k         true  h = blk-u (h ∷ ρ₀)
    ux′ lanePart  false h = ux h
    ux′ burstPart false h p r = ⊥-elim (empty-out p (row-is (capprox-is K n empty (h ∷ ρ₀)) r))

  -- No child of the burst part sends a value.
  opaque
    burst-v : ∀ c h {p v a} → enter (capprox K n (x burstPart c) (h ∷ ρ₀)) p v (out a) → ⊥
    burst-v true  h {p} r with each-one (λ _ → []) h p (row-is (block-is K n (h ∷ ρ₀)) r)
    ... | _ , _ , _ , ()
    burst-v false h {p} r = empty-out p (row-is (capprox-is K n empty (h ∷ ρ₀)) r)

  ----------------------------------------------------------------------
  -- Every lane, wherever subscribed: what ends the take

  module Peel (k : Part) (P : Pos) where
    σ₁P : EmissionSet ⊤
    σ₁P = enter (capprox K n (empty {A = ⊤}) ρ₀) (P ⊕ [ ix 1 ])

    ρ₁P : DenEnv (⊤ ∷ Θ)
    ρ₁P = ES.hot (Proper σ₁P) ∷ ρ₀

    σ₂P : EmissionSet (IE B)
    σ₂P = enter (capprox K n (Sh k) ρ₁P) ((P ⊕ [ ix 0 ]) ⊕ [ ix 1 ])

    ρ₂P : DenEnv (IE B ∷ ⊤ ∷ Θ)
    ρ₂P = ES.hot (Proper σ₂P) ∷ ρ₁P

    BP : Pos
    BP = (P ⊕ [ ix 0 ]) ⊕ [ ix 0 ]

    FrP : EmissionSet (IE B)
    FrP = enter (capprox K n (framed k) ρ₂P) BP

    -- What the lane passes is what its scan read, told.
    Told : Pos → IE B → Set
    Told q a = Σ (Routes × IE B) λ s₀ → Σ (IE B) λ a₀ → FrP q (out a₀) × a ≡ proj₂ (laneStep s₀ a₀)

    opaque
      peel-v : ∀ {q a} → enter (capprox K n (shareˢ (x k) (counted (framed k))) ρ₀) P q (out a) → Told q a
      peel-v r = go (row-is (capprox-is K n (shareˢ (x k) (counted (framed k))) ρ₀) r)
        where
          inner : ∀ {q a} → enter (capprox K n (counted (framed k)) ρ₂P) BP q (out a) → Told q a
          inner r =
            map-out′ proj₂ (capprox K n (scan laneStep z₀ (framed k)) ρ₂P) BP (row-is (capprox-is K n (counted (framed k)) ρ₂P) r) |>′ λ (y , sv , ya) →
            scan-out laneStep z₀ (capprox K n (framed k) ρ₂P) BP (row-is (capprox-is K n (scan laneStep z₀ (framed k)) ρ₂P) sv) |>′ λ (s₀ , a₀ , fa , eq) →
            s₀ , a₀ , fa , trans ya (cong proj₂ eq)

          go : ∀ {q a} → enter (Step K n (shareˢ (x k) (counted (framed k))) ρ₀) P q (out a) → Told q a
          go (ES.Connecting.body r , _) with row-is (capprox-is K n (connect (Sh k) (counted (framed k))) ρ₁P) r
          ... | (ES.Connecting.body r′ , _) = inner r′

    -- What the lane ends the take with is what its scan read.
    peel-at : ∀ {q a} → Told q a → T (not (undone a)) → Σ (IE B) λ a₀ → FrP q (out a₀) × T (not (undone a₀))
    peel-at (s₀ , a₀ , fa , eq) nu = a₀ , fa , subst (λ b → T (not b)) (tell-undone (proj₁ s₀) a₀) (subst (λ z → T (not (undone z))) eq nu)

    peel : ∀ {q a} → enter (capprox K n (shareˢ (x k) (counted (framed k))) ρ₀) P q (out a) → T (not (undone a))
         → Σ (IE B) λ a₀ → FrP q (out a₀) × T (not (undone a₀))
    peel l = peel-at (peel-v l)

    -- The second part reads the share, whose rows are its children's.
    opaque
      h₂-u : ∀ {s v a} → enter (ES.hot (Proper σ₂P)) s v (out a) → T (undone a)
      h₂-u r =
        let (_ , (σq , _) , _ , _) = hot-out r
            (_ , c , _ , _ , _ , _ , (l , _)) = bounded-out 1 (λ c → capprox K n (x k c) ρ₁P) (Op.of (true ∷ false ∷ [])) ((P ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) (row-is (pairs-is K n (x k) (true ∷ false ∷ []) ρ₁P) σq)
        in ux′ k c (ES.hot (Proper σ₁P)) _ l

    module Bp = Bounded 1 (λ j → capprox K n (piece k j) ρ₂P) (enter (Op.of (0 ∷ 1 ∷ 2 ∷ [])) BP)

    -- The first part sends a start mark.
    opaque
      piece0 : ∀ k′ {s v a} → enter (capprox K n (piece k′ 0) ρ₂P) s v (out a) → T (not (undone a)) → ⊥
      piece0 lanePart  r nu with of-one _ _ (proj₁ (row-is (capprox-is K n (piece lanePart 0) ρ₂P) r))
      ... | _ , refl = nu
      piece0 burstPart r nu with of-one _ _ (proj₁ (row-is (capprox-is K n (piece burstPart 0) ρ₂P) r))
      ... | _ , refl = nu

    -- The second part reads the share.
    opaque
      piece1 : ∀ k′ {s v a} → enter (capprox K n (piece k′ 1) ρ₂P) s v (out a) → T (undone a)
      piece1 lanePart  l = h₂-u (row-is (capprox-is K n (piece lanePart 1) ρ₂P) l)
      piece1 burstPart l = h₂-u (row-is (capprox-is K n (piece burstPart 1) ρ₂P) l)

    -- The third part ends the lane, in the lane part only.
    opaque
      piece2 : ∀ k′ {i s v a} → Bounded.Sub 1 (λ j → capprox K n (piece k′ j) ρ₂P) (enter (Op.of (0 ∷ 1 ∷ 2 ∷ [])) BP) i (BP ⊕ [ ix 2 ]) s 2
             → enter (capprox K n (piece k′ 2) ρ₂P) s v (out a)
             → k′ ≡ lanePart × Σ ℕ λ i′ → Σ Pos λ s′ → Bounded.Sub 1 (λ j → capprox K n (piece k′ j) ρ₂P) (enter (Op.of (0 ∷ 1 ∷ 2 ∷ [])) BP) i′ (BP ⊕ [ ix 2 ]) s′ 2 × v ≡ s′ ⊕ [ ix 0 ]
      piece2 lanePart  sb r with of-one _ _ (proj₁ (row-is (capprox-is K n (piece lanePart 2) ρ₂P) r))
      ... | refl , _ = refl , _ , _ , sb , refl
      piece2 burstPart sb r = ⊥-elim (empty-out _ (row-is (capprox-is K n (piece burstPart 2) ρ₂P) r))

    fr-j : ∀ {q j i s v a} → enter (Op.of (0 ∷ 1 ∷ 2 ∷ [])) BP q (out j) → Bp.Sub i q s j → enter (capprox K n (piece k j) ρ₂P) s v (out a)
         → T (not (undone a)) → k ≡ lanePart × Σ ℕ λ i′ → Σ Pos λ s′ → Bp.Sub i′ (BP ⊕ [ ix 2 ]) s′ 2 × v ≡ s′ ⊕ [ ix 0 ]
    fr-j (at-out , _)                     sb l nu = ⊥-elim (piece0 k l nu)
    fr-j (on-out at-out , _)              sb l nu = ⊥-elim (notT _ nu (piece1 k l))
    fr-j (on-out (on-out at-out) , _)     sb l nu = piece2 k sb l
    fr-j (on-out (on-out (on-out ())) , _) _ _ _

    -- The burst part's share sends no value.
    opaque
      burst-h : ∀ {s v a} → k ≡ burstPart → enter (capprox K n (piece k 1) ρ₂P) s v (out a) → ⊥
      burst-h refl r =
        let (_ , (σq , _) , _ , _) = hot-out (row-is (capprox-is K n (piece burstPart 1) ρ₂P) r)
            (_ , c , _ , _ , _ , _ , (l , _)) = bounded-out 1 (λ c → capprox K n (x k c) ρ₁P) (Op.of (true ∷ false ∷ [])) ((P ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) (row-is (pairs-is K n (x k) (true ∷ false ∷ []) ρ₁P) σq)
        in burst-v c (ES.hot (Proper σ₁P)) l

    -- The first and third parts send marks.
    opaque
      piece0-v : ∀ k′ {s v a} → enter (capprox K n (piece k′ 0) ρ₂P) s v (out a) → ¬ valuesOf a ≡ [] → ⊥
      piece0-v lanePart  r nm with of-one _ _ (proj₁ (row-is (capprox-is K n (piece lanePart 0) ρ₂P) r))
      ... | _ , refl = nm refl
      piece0-v burstPart r nm with of-one _ _ (proj₁ (row-is (capprox-is K n (piece burstPart 0) ρ₂P) r))
      ... | _ , refl = nm refl

    opaque
      piece2-v : ∀ k′ {s v a} → enter (capprox K n (piece k′ 2) ρ₂P) s v (out a) → ¬ valuesOf a ≡ [] → ⊥
      piece2-v lanePart  r nm with of-one _ _ (proj₁ (row-is (capprox-is K n (piece lanePart 2) ρ₂P) r))
      ... | _ , refl = nm refl
      piece2-v burstPart r _ = empty-out _ (row-is (capprox-is K n (piece burstPart 2) ρ₂P) r)

    -- What the scan reads that is a value: the second part's, the share's.
    Read : Pos → IE B → Set
    Read v a = Σ ℕ λ i → Σ Pos λ s → Bp.Sub i (BP ⊕ [ ix 1 ]) s 1 × enter (capprox K n (piece k 1) ρ₂P) s v (out a)

    fr-jv : ∀ {q j i s v a} → enter (Op.of (0 ∷ 1 ∷ 2 ∷ [])) BP q (out j) → Bp.Sub i q s j → enter (capprox K n (piece k j) ρ₂P) s v (out a)
          → ¬ valuesOf a ≡ [] → Read v a
    fr-jv (at-out , _)                     _  l nm = ⊥-elim (piece0-v k l nm)
    fr-jv (on-out at-out , _)              sb l _  = _ , _ , sb , l
    fr-jv (on-out (on-out at-out) , _)     _  l nm = ⊥-elim (piece2-v k l nm)
    fr-jv (on-out (on-out (on-out ())) , _) _ _ _

    opaque
      fr-v : ∀ {v a} → FrP v (out a) → ¬ valuesOf a ≡ [] → Read v a
      fr-v r nm =
        let (_ , _ , _ , _ , oq , sb , (l , _)) = bounded-out 1 (λ j → capprox K n (piece k j) ρ₂P) (Op.of (0 ∷ 1 ∷ 2 ∷ [])) BP (row-is (pairs-is K n (piece k) (0 ∷ 1 ∷ 2 ∷ []) ρ₂P) r)
        in fr-jv oq sb l nm

    -- What the scan reads that ends a lane: the third part's mark.
    opaque
      fr-back : ∀ {v a₀} → FrP v (out a₀) → T (not (undone a₀))
              → k ≡ lanePart × Σ ℕ λ i → Σ Pos λ s → Bp.Sub i (BP ⊕ [ ix 2 ]) s 2 × v ≡ s ⊕ [ ix 0 ]
      fr-back r nu =
        let (_ , _ , _ , _ , oq , sb , (l , _)) = bounded-out 1 (λ j → capprox K n (piece k j) ρ₂P) (Op.of (0 ∷ 1 ∷ 2 ∷ [])) BP (row-is (pairs-is K n (piece k) (0 ∷ 1 ∷ 2 ∷ []) ρ₂P) r)
        in fr-j oq sb l nu

  ----------------------------------------------------------------------
  -- The lane part, at `L`

  L B₀ Bc R : Pos
  L = laneL st
  B₀ = L ⊕ [ ix 0 ]
  Bc = B₀ ⊕ [ ix 0 ]
  R = readerR st

  aL : Admits D L
  aL = admits-ix D 1 (admits-ix D 0 ad)

  open Share n (x lanePart) refl u D L aL N public hiding (K; ρ₀; Sh)

  h₂ = listHot false n (Sh lanePart) {ℓ₁} u₁ D₁ B₀ a₁
  D₂ = den-cons h₂

  a₂ : Admits D₂ Bc
  a₂ = admits-body false n (Sh lanePart) {ℓ₁} u₁ D₁ B₀ a₁

  ℓ₂ : ℕ → All Tb.Listed (IE B ∷ ⊤ ∷ Θ)
  ℓ₂ N′ = hotOf (proj₁ (listC-ok (3 + N′) n (Sh lanePart) {ℓ₁ N′} (u₁ N′) S)) ∷ ℓ₁ N′

  u₂ : ∀ N′ → UncutEnv (ℓ₂ N′)
  u₂ N′ = proj₂ (proj₂ (listC-ok (3 + N′) n (Sh lanePart) {ℓ₁ N′} (u₁ N′) S)) , u₁ N′

  ρ₂ = den D₂ N

  -- Orders.
  R-T : R ≺ T′
  R-T = part-≺ L (ix 0 ∷ ix 1 ∷ ix 1 ∷ []) (last ∷ sub bq ∷ []) refl

  L-T : L ≺ T′
  L-T = ≺-ˡ L (ix 1) (last ∷ sub bq ∷ [])

  c₀ : Pos
  c₀ = ((Bc ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ⊕ [ last ]

  c₀-B1 : c₀ ≺ (Bc ⊕ [ ix 1 ])
  c₀-B1 = part-≺ Bc (ix 1 ∷ last ∷ []) [] refl

  c₀-T : c₀ ≺ T′
  c₀-T = part-≺ L (ix 0 ∷ ix 0 ∷ ix 1 ∷ last ∷ []) (last ∷ sub bq ∷ []) refl

  B2-T : (Bc ⊕ [ ix 2 ]) ≺ T′
  B2-T = part-≺ L (ix 0 ∷ ix 2 ∷ []) (last ∷ sub bq ∷ []) refl

  -- The framed parts and their schedule.
  Fj : ℕ → Den (IE B)
  Fj j = capprox K n (piece lanePart j) ρ₂

  Ob : EmissionSet ℕ
  Ob = enter (Op.of (0 ∷ 1 ∷ 2 ∷ [])) Bc

  module Bd = Bounded 1 Fj Ob
  open Values Ob using (Nth; Next)
  open Nths Ob using (nth-inj)

  okB = admits-at D₂ a₂ N
  module BI = BoundedI okB 1 Fj (λ j → inv-capprox K n (piece lanePart j) ρ₂ (den-ok D₂ N)) (of-inv (0 ∷ 1 ∷ 2 ∷ []) Bc okB)

  opaque
    ob₀ : Ob (Bc ⊕ [ ix 0 ]) (out 0)
    ob₀ = of-ent (0 ∷ 1 ∷ 2 ∷ []) Bc at-out

  opaque
    ob₁ : Ob (Bc ⊕ [ ix 1 ]) (out 1)
    ob₁ = of-ent (0 ∷ 1 ∷ 2 ∷ []) Bc (on-out at-out)

  opaque
    ob₂ : Ob (Bc ⊕ [ ix 2 ]) (out 2)
    ob₂ = of-ent (0 ∷ 1 ∷ 2 ∷ []) Bc (on-out (on-out at-out))

  B01 : (Bc ⊕ [ ix 0 ]) ≺ (Bc ⊕ [ ix 1 ])
  B01 = ix-asc Bc (s≤s z≤n)

  B12 : (Bc ⊕ [ ix 1 ]) ≺ (Bc ⊕ [ ix 2 ])
  B12 = ix-asc Bc (s≤s (s≤s z≤n))

  ob-min : ∀ {k b} → Ob k (out b) → (Bc ⊕ [ ix 0 ]) ≼ k
  ob-min (at-out , _)                       = ≼-refl {Bc ⊕ [ ix 0 ]}
  ob-min (on-out at-out , _)                = ≺→≼ {Bc ⊕ [ ix 0 ]} {Bc ⊕ [ ix 1 ]} B01
  ob-min (on-out (on-out at-out) , _)       = ≺→≼ {Bc ⊕ [ ix 0 ]} {Bc ⊕ [ ix 2 ]} (≺-trans {Bc ⊕ [ ix 0 ]} {Bc ⊕ [ ix 1 ]} {Bc ⊕ [ ix 2 ]} B01 B12)
  ob-min (on-out (on-out (on-out ())) , _)

  nx₁ : Next (Bc ⊕ [ ix 0 ]) (Bc ⊕ [ ix 1 ])
  nx₁ (at-out , _)                 lt = ⊥-elim (≺-irrefl {Bc ⊕ [ ix 0 ]} lt)
  nx₁ (on-out at-out , _)          _  = ≼-refl {Bc ⊕ [ ix 1 ]}
  nx₁ (on-out (on-out at-out) , _) _  = ≺→≼ {Bc ⊕ [ ix 1 ]} {Bc ⊕ [ ix 2 ]} B12
  nx₁ (on-out (on-out (on-out ())) , _) _

  nx₂ : Next (Bc ⊕ [ ix 1 ]) (Bc ⊕ [ ix 2 ])
  nx₂ (at-out , _)                 lt = ⊥-elim (≺-absurd {Bc ⊕ [ ix 1 ]} {Bc ⊕ [ ix 0 ]} lt B01)
  nx₂ (on-out at-out , _)          lt = ⊥-elim (≺-irrefl {Bc ⊕ [ ix 1 ]} lt)
  nx₂ (on-out (on-out at-out) , _) _  = ≼-refl {Bc ⊕ [ ix 2 ]}
  nx₂ (on-out (on-out (on-out ())) , _) _

  nth₀ : Nth 0 (Bc ⊕ [ ix 0 ]) 0
  nth₀ = Values.first ob₀ ob-min

  nth₁ : Nth 1 (Bc ⊕ [ ix 1 ]) 1
  nth₁ = Values.next nth₀ ob₁ B01 nx₁

  nth₂ : Nth 2 (Bc ⊕ [ ix 2 ]) 2
  nth₂ = Values.next nth₁ ob₂ B12 nx₂

  -- The first part: a mark, then its end, before the second part's value.
  s₀ : Pos
  s₀ = (Bc ⊕ [ ix 0 ]) ⊕ [ ix 1 ]

  opaque
    l₀-end : Bd.Ends 0 [] c₀
    l₀-end = Bc ⊕ [ ix 0 ] , 0 , s₀ , nth₀ , Bd.room (s≤s z≤n)
           , (row-is (sym (capprox-is K n (piece lanePart 0) ρ₂)) (of-ent (marked laneStart ∷ []) s₀ (on-out at-end)) , ≺-ext s₀ [])

  fr₁ : Bd.Starts 1 (Bc ⊕ [ ix 1 ]) (Bd.Sched 1) R
  fr₁ = Bd.freed (s≤s z≤n) (inj₁ (c₀ , l₀-end , c₀-B1))

  sb₁ : Bd.Sub 1 (Bc ⊕ [ ix 1 ]) R 1
  sb₁ = nth₁ , fr₁
