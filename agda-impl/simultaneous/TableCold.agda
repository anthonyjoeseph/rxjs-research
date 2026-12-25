{-# OPTIONS --guardedness #-}

-- A COLD'S RECORD (`cold-tab`).  The elaboration subscribes the cold
-- itself four steps under its own subscription, at `c₀`, so the plain
-- cold's rows are renamed onto the elaborated cold's (`ψ`): a step of
-- the subscribe burst moves under `c₀`, and a later frame's step keeps
-- its label and its tick past the subscription, its timer created where
-- the renamed one is.  Each renamed row is then imaged by its kind
-- (`σ`): a skip on itself, a value on its render's value (one lane down
-- in the subscribe burst, under the minted name's lane in a later
-- frame), the end on the elaboration's end.  Nothing is put late.
--
-- A cut lists more of the cold, never other rows of it, so a plain row
-- agrees between cuts up to itself, and the elaboration up to its image.
module simultaneous.TableCold where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
import Data.List as L
open import Data.List.Properties using (length-++)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List using (List; []; _∷_; [_]; length; drop; take)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; [])
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; suc; _+_; _∸_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (<-irrefl; <⇒≤; <-≤-connex; m≤n⇒m<n∨m≡n; m+n∸n≡m; m∸n+n≡m)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_; yes; no)

open import denotation.Position using (Pos; root; _≟ᵖ_; _≟ⁱ_; ix; last; _∙_; _⊕_; frame; cascade; instant; path; tick)
open import denotation.Events using (Timeline; Events; From; fixed; fresh; start)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; InE; at-out; at-skip; at-end; on-out; on-skip; _≺_; _≼_)
open import denotation.Laws.ColdInv using (depth)
open import denotation.Laws.Modulus using (≼-refl; ≼-trans; ≺→≼; ≺-ext)
open import denotation.Laws.Worlds using (Ok)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (Row; _⊣_)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Attribution using (One; Shown; Live)
open import simultaneous.Listing using (walkN; walkN-exact; listC; UncutEnv; cold-is)
open import simultaneous.ListTR using (tr-at; at-tr)
open import simultaneous.ColdRows using (Kind; kv; ks; ke; kind; module At)
open import simultaneous.ColdList using (module Cold)
open import simultaneous.ColdLeaf using (cs; module Steps)
open import simultaneous.ColdOrder using (walk-past; walk-nopin; walk-under; walk-apart; nest2; nest4; ≺-≢; module Ord)
open import simultaneous.ColdWalk using (det; fun; asc; ends; tick-at)
import simultaneous.ColdWalk as S
open import simultaneous.MadeOrd using (module Made; leaf-rest)
open import simultaneous.Horizon using (Tag; free; bounded-≃; module Cuts)
open import simultaneous.TableCorr using (Corr; Rel; OkAt; Stable; across-of; steady-of)
open import simultaneous.TableKit using (TR; M; Got)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut; Btw; PW)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TablePos using (Linked; framed; cascaded; got-ok; inst-ˡ)
open import simultaneous.TableEnv using (Rest)
open import simultaneous.TableFair using (LinkedOn)
open import quickcheck.Tabled.Exact.Base using (sound; complete)
open import simultaneous.TableDen using (Maps; Aligned; DenOf; dbd; Admits)
open import simultaneous.HorizonTree using (bd; cold-bd)
open import simultaneous.TreeBounded using (tree-bounded)
open import simultaneous.ColdBounded using (cold-bounded)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; coldˢ)

------------------------------------------------------------------------
-- A row's kind, and the kind a table lists at a position

kindIn : ∀ {X : Set} → List (Row X) → Pos → Kind
kindIn []             k = ks
kindIn ((y , e) ∷ rs) k with y ≟ᵖ k
... | yes _ = kind e
... | no _  = kindIn rs k

-- The kind of the row listed there, one row a position.
kind-in : ∀ {X : Set} (rs : List (Row X)) {k e} → (∀ {e e′} → (k , e) ∈ rs → (k , e′) ∈ rs → e ≡ e′) → (k , e) ∈ rs → kindIn rs k ≡ kind e
kind-in ((y , e) ∷ rs) {k} f x with y ≟ᵖ k
kind-in ((y , e) ∷ rs)     f x            | yes refl = cong kind (f (here refl) x)
kind-in ((y , e) ∷ rs)     f (here refl)  | no n     = ⊥-elim (n refl)
kind-in ((y , e) ∷ rs)     f (there x)    | no _     = kind-in rs (λ u v → f (there u) (there v)) x

-- What is left past a path's own length, and what was before it.
drop-len : ∀ {X : Set} (xs : List X) {ys} → drop (length xs) (xs L.++ ys) ≡ ys
drop-len []       = refl
drop-len (_ ∷ xs) = drop-len xs

take-len : ∀ {X : Set} (xs ys : List X) → take (length (xs L.++ ys) ∸ length ys) (xs L.++ ys) ≡ xs
take-len xs ys rewrite length-++ xs {ys} | m+n∸n≡m (length xs) (length ys) = go xs
  where
    go : ∀ zs → take (length zs) (zs L.++ ys) ≡ zs
    go []       = refl
    go (z ∷ zs) = cong (z ∷_) (go zs)

-- The row at each depth down to another's.
at-depth : ∀ {A} {ev : Events A} {k e} (x : InE ev k e) {d} → d ≤ depth x → Σ Pos λ z → Σ (Ev A) λ f → Σ (InE ev z f) λ y → depth y ≡ d
at-depth at-out      z≤n     = _ , _ , at-out , refl
at-depth at-skip     z≤n     = _ , _ , at-skip , refl
at-depth at-end      z≤n     = _ , _ , at-end , refl
at-depth (on-out x)  z≤n     = _ , _ , at-out , refl
at-depth (on-skip x) z≤n     = _ , _ , at-skip , refl
at-depth (on-out x)  (s≤s h) = let (z , f , y , d) = at-depth x h in z , f , on-out y , cong suc d
at-depth (on-skip x) (s≤s h) = let (z , f , y , d) = at-depth x h in z , f , on-skip y , cong suc d

-- Linked positions stand at one tick.
link-tick : ∀ {y y*} → Linked y y* → tick y* ≡ tick y
link-tick {frame ∙ _} {frame ∙ _} (framed refl refl) = refl
link-tick {y} {y*} (cascaded i i* _ _ _ _ _)         = trans (tick-at y* i*) (sym (tick-at y i))

------------------------------------------------------------------------
-- The record

module ColdTab {A : Set} (m : From A 0) (n : ℕ) {Δ : List Set} (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (D* : DenOf ρ*) (p p* : Pos) (a* : Admits D* p*) where

  open At {A} p* using (c₀; P≼c₀; sync; σ; im; CRow; crow-fwd; crow-bwd; crow-pin; crow-after)

  -- A plain row's position, renamed onto the elaborated cold's.
  ψ : Pos → Pos
  ψ (i ∙ ys) with i ≟ⁱ instant p
  ... | yes _ = c₀ ⊕ drop (length (path p)) ys
  ψ (frame ∙ ys)         | no _ = frame ∙ ys
  ψ (cascade u e l ∙ ys) | no _ = cascade (u ∸ tick p + tick p*) (ψ e) l ∙ ys

  -- And back.
  ψ⁻ : Pos → Pos
  ψ⁻ (i ∙ ys) with i ≟ⁱ instant c₀
  ... | yes _ = p ⊕ drop (length (path c₀)) ys
  ψ⁻ (frame ∙ ys)         | no _ = frame ∙ ys
  ψ⁻ (cascade u e l ∙ ys) | no _ = cascade (u ∸ tick p* + tick p) (ψ⁻ e) l ∙ ys

  -- In the subscribe burst.
  sync* : Pos → Bool
  sync* = sync

  -- The two cuts, and the elaborated cold's own.
  W : ℕ → List (Row A)
  W N = walkN (3 + N) (start p m)

  I : ℕ → List (Row A)
  I N = walkN (3 + N) (start c₀ m)

  P : ℕ → Maybe (Tb.Listed A)
  P N = just (W N ⊣ false)

  Q : ℕ → Maybe (Tb.Listed (IE A))
  Q N = listC (3 + N) n (coldˢ (fixed m)) (ρ* N) p*

  φ′ : ℕ → Pos → Pos
  φ′ N k = σ (kindIn (W N) k) (sync* (ψ k)) (ψ k)

  Put′ : ℕ → Pos → Pos → Set
  Put′ _ _ _ = ⊥

  -- The rows an image can be of.
  trim : ℕ → Pos → Pos
  trim j (i ∙ ys) = i ∙ take (length ys ∸ j) ys

  bk′ : Pos → List Pos
  bk′ l = ψ⁻ l ∷ ψ⁻ (trim 2 l) ∷ ψ⁻ (trim 4 l) ∷ (p ⊕ [ last ]) ∷ []

  walk-at : ∀ K s {k e} → (k , e) ∈ walkN K (start s m) → s ≼ k
  walk-at K s {k} x = ≺→≼ {s} {k} (walk-past K s m x)

  -- THE COLD'S WALK: a position holds one row, none under another.
  in-ev : ∀ {N k e} → (k , e) ∈ W N → Σ (InE (start p m) k e) λ x → depth x < 3 + N
  in-ev {N} = sound (walkN-exact (3 + N) (start p m))

  walk-func : ∀ {N k e e′} → (k , e) ∈ W N → (k , e′) ∈ W N → e ≡ e′
  walk-func {N} x x′ with in-ev {N} x | in-ev {N} x′
  ... | y , _ | y′ , _ with det y y′ (fun p m y y′)
  ...   | refl = refl

  walk-flat : ∀ {N y e l ys e′} → (y , e) ∈ W N → (y ⊕ (l ∷ ys) , e′) ∈ W N → ⊥
  walk-flat {N} {y} {l = l} {ys} x x′ =
    let (_ , _ , _ , s) = Self.walk→ m (proj₁ (in-ev {N} x)) ; (_ , _ , _ , s′) = Self.walk→ m (proj₁ (in-ev {N} x′))
        (_ , _ , f , _) = Made.rw-rw p p cs (Self.as-row s) (Self.as-row s′) (≺-≢ {y} {y ⊕ (l ∷ ys)} (≺-ext y ys))
    in f (l ∷ ys , refl)
    where module Self = Steps {A} p p refl

  walk-kind : ∀ {N k e} → (k , e) ∈ W N → kindIn (W N) k ≡ kind e
  walk-kind {N} = kind-in (W N) (walk-func {N})

  -- The renaming of the burst's steps, under `c₀`, and back.
  ψ-now : ∀ l → ψ (p ⊕ [ l ]) ≡ c₀ ⊕ [ l ]
  ψ-now l = go p refl
    where
      go : ∀ x → x ≡ p → ψ (x ⊕ [ l ]) ≡ c₀ ⊕ [ l ]
      go (i ∙ xs) refl with i ≟ⁱ i
      ... | yes _ = cong (c₀ ⊕_) (drop-len xs)
      ... | no f  = ⊥-elim (f refl)

  walk-alone : ∀ {N k e k′ e′} → (k , e) ∈ W N → (k′ , e′) ∈ W N → instantOf k′ ≡ instantOf k → sync* (ψ k) ≡ false → k ≡ k′
  walk-alone {N} {k} x x′ i s = walk-apart (3 + N) p m x x′ (sym i) burst
    where
      burst : instantOf k ≡ instantOf p → ⊥
      burst ip with walk-under (3 + N) p m x ip
      ... | l , refl with trans (sym s) (trans (cong sync* (ψ-now l)) (Ord.sync-at {A} p* 0 m {c₀ ⊕ [ l ]} (trans (inst-⊕ c₀ [ l ]) (Ord.c₀-in {A} p* 0 m))))
      ...   | ()

  postulate
    -- THE COLD'S ROWS: the written-out rows hang together.
    rows-func   : ∀ {N l e e′} → CRow (I N) l e → CRow (I N) l e′ → e ≡ e′
    rows-flat   : ∀ {N y e l ys e′} → CRow (I N) y e → CRow (I N) (y ⊕ (l ∷ ys)) e′ → ⊥

  cold-bd* : ℕ → Pos → Tag → Set
  cold-bd* = bd n (coldˢ (fixed m)) ρ* uρ* (dbd D*) p*

  postulate
    -- THE COLD'S HANGS: the elaborated tree's are the elaborated cold's
    -- next step, the plumbing's own leaves hanging nowhere.
    cold-hang→ : ∀ {N b g} → cold-bd* N b g → cold-bd (fixed m) c₀ N b g
    cold-hang← : ∀ {N b g} → cold-bd (fixed m) c₀ N b g → cold-bd* N b g

  -- The elaborated table is the rows written out.
  rows→ : ∀ {N l e′} → TR (Q N) l e′ → CRow (I N) l e′
  rows→ {N} = Equivalence.to (Cold.cold-rows N n (ρ* N) (uρ* N) m p*)

  rows← : ∀ {N l e′} → CRow (I N) l e′ → TR (Q N) l e′
  rows← {N} = Equivalence.from (Cold.cold-rows N n (ρ* N) (uρ* N) m p*)

  -- The elaborated cold's rows lie past its subscription.
  I-after : ∀ {N y e} → (y , e) ∈ I N → p* ≼ y
  I-after {N} {y} x = ≼-trans {p*} {c₀} {y} P≼c₀ (walk-at (3 + N) c₀ x)

  -- THE COLD'S PLUMBING: the elaborated table, read off the elaborated
  -- cold's rows.
  cold-fwd : ∀ {N y e} → (y , e) ∈ I N → Σ (Ev (IE A)) λ e′ → TR (Q N) (im y e) e′ × M e e′
  cold-fwd {N} x with crow-fwd (walk-nopin (3 + N) _) x
  ... | e′ , c , mm = e′ , rows← c , mm

  cold-bwd : ∀ {N l e′} → TR (Q N) l e′
           → (Σ Pos λ y → Σ (Ev A) λ e → (y , e) ∈ I N × l ≡ im y e × M e e′)
           ⊎ ((Shown (One valuesOf) e′ → ⊥)
              × (instantOf l ≡ instantOf p* ⊎ Σ Pos λ y → Σ (Ev A) λ e → (y , e) ∈ I N × sync* y ≡ false × instantOf y ≡ instantOf l))
  cold-bwd t = crow-bwd (rows→ t)

  cold-func* : ∀ {N l e e′} → TR (Q N) l e → TR (Q N) l e′ → e ≡ e′
  cold-func* t t′ = rows-func (rows→ t) (rows→ t′)

  cold-flat* : ∀ {N y e l ys e′} → TR (Q N) y e → TR (Q N) (y ⊕ (l ∷ ys)) e′ → ⊥
  cold-flat* t t′ = rows-flat (rows→ t) (rows→ t′)

  cold-pin* : ∀ {N l r} → TR (Q N) l (pin r) → ⊥
  cold-pin* t = crow-pin (rows→ t)

  cold-after* : ∀ {N l e} → TR (Q N) l e → p* ≼ l
  cold-after* {N} t = crow-after (I-after {N}) (rows→ t)

  cold-got* : ∀ N → Got (Q N)
  cold-got* N = got-ok (3 + N) n (coldˢ (fixed m)) {ρ* N} (uρ* N) p*

  walk-pin : ∀ {N k r} → (k , pin r) ∈ W N → ⊥
  walk-pin {N} = walk-nopin (3 + N) _

  walk-after : ∀ {N k e} → (k , e) ∈ W N → p ≼ k
  walk-after {N} = walk-at (3 + N) p

  unp : ∀ {N k e} → (k , e) ∈ W N → Unpinned e
  unp {e = out _} _ = tt
  unp {e = skip}  _ = tt
  unp {e = end}   _ = tt
  unp {e = pin _} x = walk-pin x

  -- A row's image is its renamed row's.
  φ-im : ∀ {N k e} → (k , e) ∈ W N → φ′ N k ≡ im (ψ k) e
  φ-im {k = k} x = cong (λ kd → σ kd (sync* (ψ k)) (ψ k)) (walk-kind x)

  -- Past the subscribe burst, an image stays in its row's instant.
  σ-inst : ∀ kd y → instantOf (σ kd false y) ≡ instantOf y
  σ-inst kv y = trans (inst-⊕ (y ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ]) [ ix 1 ]) (trans (inst-⊕ (y ⊕ [ ix 1 ] ⊕ [ ix 0 ]) [ ix 1 ])
                  (trans (inst-⊕ (y ⊕ [ ix 1 ]) [ ix 0 ]) (inst-⊕ y [ ix 1 ])))
  σ-inst ks y = refl
  σ-inst ke y = trans (inst-⊕ (y ⊕ [ ix 1 ]) [ last ]) (inst-⊕ y [ ix 1 ])

  ----------------------------------------------------------------------
  -- Subscribed at one tick

  module Tk (tk : tick p* ≡ tick p) where
    open Made p p* cs
    open Steps {A} p p* tk

    -- The renaming is the walk's, and so is its way back.
    ψ-late : ∀ {l a a* T} → tick p < T → ψ a ≡ a* → ψ (cascade T a l ∙ []) ≡ (cascade T a* l ∙ [])
    ψ-late {l} {a} {T = T} h q with cascade T a l ≟ⁱ instant p
    ... | yes e = ⊥-elim (<-irrefl (tick-at p (sym e)) h)
    ... | no _  = cong₂ (λ u e → cascade u e l ∙ []) (trans (cong (T ∸ tick p +_) tk) (m∸n+n≡m (<⇒≤ h))) q

    ψ-mk : ∀ {a a*} → Mk a a* → ψ a ≡ a*
    ψ-mk base           = ψ-now last
    ψ-mk (next mk h h*) = ψ-late (proj₁ (before mk h h*)) (ψ-mk mk)

    ψ-step : ∀ {k k* e} → St k k* e → ψ k ≡ k*
    ψ-step (S.now i _)          = ψ-now (ix i)
    ψ-step (S.late i mk h h* _) = ψ-late (proj₁ (before mk h h*)) (ψ-mk mk)
    ψ-step (S.stop mk)          = ψ-mk mk

    ψ⁻-now : ∀ l → ψ⁻ (c₀ ⊕ [ l ]) ≡ p ⊕ [ l ]
    ψ⁻-now l = go c₀ refl
      where
        go : ∀ x → x ≡ c₀ → ψ⁻ (x ⊕ [ l ]) ≡ p ⊕ [ l ]
        go (i ∙ xs) q with i ≟ⁱ instant c₀
        ... | yes _ = cong (p ⊕_) (trans (cong (λ z → drop (length (path z)) (xs L.++ [ l ])) (sym q)) (drop-len xs))
        ... | no f  = ⊥-elim (f (cong instant q))

    ψ⁻-late : ∀ {l a a* T} → tick p* < T → ψ⁻ a* ≡ a → ψ⁻ (cascade T a* l ∙ []) ≡ (cascade T a l ∙ [])
    ψ⁻-late {l} {a* = a*} {T} h q with cascade T a* l ≟ⁱ instant c₀
    ... | yes e = ⊥-elim (<-irrefl (trans (sym (trans tc (sym tk))) (tick-at c₀ (sym e))) h)
    ... | no _  = cong₂ (λ u e → cascade u e l ∙ []) (trans (cong (T ∸ tick p* +_) (sym tk)) (m∸n+n≡m (<⇒≤ h))) q

    ψ⁻-mk : ∀ {a a*} → Mk a a* → ψ⁻ a* ≡ a
    ψ⁻-mk base           = ψ⁻-now last
    ψ⁻-mk (next mk h h*) = ψ⁻-late (proj₂ (before mk h h*)) (ψ⁻-mk mk)

    ψ⁻-step : ∀ {k k* e} → St k k* e → ψ⁻ k* ≡ k
    ψ⁻-step (S.now i _)          = ψ⁻-now (ix i)
    ψ⁻-step (S.late i mk h h* _) = ψ⁻-late (proj₂ (before mk h h*)) (ψ⁻-mk mk)
    ψ⁻-step (S.stop mk)          = ψ⁻-mk mk

    -- A listed row's step, and its image.
    step-of : ∀ {N k e} → (k , e) ∈ W N → St k (ψ k) e
    step-of {N} {k} {e} x = let (_ , _ , _ , s) = walk→ m (proj₁ (in-ev {N} x)) in subst (λ z → St k z e) (sym (ψ-step s)) s

    row : ∀ {N k e} → (k , e) ∈ W N → Rw k (φ′ N k)
    row {N} {k} x = subst (Rw k) (sym (φ-im {N} x)) (as-img (step-of {N} x))

    walk-ren→ : ∀ {N k e} → (k , e) ∈ W N → (ψ k , e) ∈ I N
    walk-ren→ {N} {k} {e} x =
      let (y , lt) = in-ev {N} x ; (k* , y* , d , s) = walk→ m y in
      subst (λ z → (z , e) ∈ I N) (sym (ψ-step s)) (complete (walkN-exact (3 + N) (start c₀ m)) (y* , subst (_< 3 + N) (sym d) lt))

    walk-ren← : ∀ {N y e} → (y , e) ∈ I N → Σ Pos λ k → (k , e) ∈ W N × ψ k ≡ y
    walk-ren← {N} x =
      let (y , lt) = sound (walkN-exact (3 + N) (start c₀ m)) x ; (k , z , d , s) = walk← m y in
      k , complete (walkN-exact (3 + N) (start p m)) (z , subst (_< 3 + N) (sym d) lt) , ψ-step s

    φ-mono : ∀ {N k e k′ e′} → (k , e) ∈ W N → (k′ , e′) ∈ W N → k ≺ k′ → φ′ N k ≺ φ′ N k′
    φ-mono {N} {k} {k′ = k′} x x′ lt = Equivalence.to (proj₁ (rw-rw (row {N} x) (row {N} x′) (≺-≢ {k} {k′} lt))) lt

    φ-inst : ∀ {N k e k′ e′} → (k , e) ∈ W N → (k′ , e′) ∈ W N → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
    φ-inst {N} {k} {k′ = k′} x x′ with k ≟ᵖ k′
    ... | yes refl = mk⇔ (λ _ → refl) (λ _ → refl)
    ... | no n     = let (_ , i , _) = rw-rw (row {N} x) (row {N} x′) n in mk⇔ (Equivalence.from i) (Equivalence.to i)

    φ-home : ∀ {N k e} → (k , e) ∈ W N → (instantOf (φ′ N k) ≡ instantOf p* ⇔ instantOf k ≡ instantOf p)
    φ-home {N} x = go (row {N} x)
      where
        go : ∀ {k l} → Rw k l → (instantOf l ≡ instantOf p* ⇔ instantOf k ≡ instantOf p)
        go (now {l} zs refl _) = mk⇔ (λ _ → inst-⊕ p [ l ]) (λ _ → inst-ˡ p* zs)
        go (late l mk h h* i)  = mk⇔ (λ q → ⊥-elim (<-irrefl (tick-at p* (trans (sym q) i)) (proj₂ (before mk h h*))))
                                     (λ q → ⊥-elim (<-irrefl (tick-at p (sym q)) (proj₁ (before mk h h*))))

    φ-after : ∀ {N k e} → (k , e) ∈ W N → p* ≼ φ′ N k
    φ-after {N} {k} {e} x = subst (p* ≼_) (sym (φ-im {N} x)) (≼-trans {p*} {ψ k} {im (ψ k) e} (I-after {N} (walk-ren→ {N} x)) (img-after (step-of {N} x)))

    -- Two labels up, and four.
    trim-2 : ∀ x a b → trim 2 (x ⊕ [ a ] ⊕ [ b ]) ≡ x
    trim-2 x a b = trans (cong (trim 2) (nest2 x a b)) (go x)
      where
        go : ∀ x → trim 2 (x ⊕ (a ∷ b ∷ [])) ≡ x
        go (i ∙ xs) = cong (i ∙_) (take-len xs (a ∷ b ∷ []))

    trim-4 : ∀ x a b c d → trim 4 (x ⊕ [ a ] ⊕ [ b ] ⊕ [ c ] ⊕ [ d ]) ≡ x
    trim-4 x a b c d = trans (cong (trim 4) (nest4 x a b c d)) (go x)
      where
        go : ∀ x → trim 4 (x ⊕ (a ∷ b ∷ c ∷ d ∷ [])) ≡ x
        go (i ∙ xs) = cong (i ∙_) (take-len xs (a ∷ b ∷ c ∷ d ∷ []))

    img-back : ∀ {k k* e} → St k k* e → k ∈ bk′ (im k* e)
    img-back {k* = y} {out _} s with sync y
    ... | true  = there (here (sym (trans (cong ψ⁻ (trim-2 y (ix 1) (ix 0))) (ψ⁻-step s))))
    ... | false = there (there (here (sym (trans (cong ψ⁻ (trim-4 y (ix 1) (ix 0) (ix 1) (ix 1))) (ψ⁻-step s)))))
    img-back {e = skip}  s = here (sym (ψ⁻-step s))
    img-back {e = pin _} s = here (sym (ψ⁻-step s))
    img-back (S.stop base) = there (there (there (here refl)))
    img-back (S.stop mk@(next {e* = a*} {T} c h h*)) rewrite sync-late {last} c h h* =
      there (here (sym (trans (cong ψ⁻ (trim-2 (cascade T a* last ∙ []) (ix 1) last)) (ψ⁻-mk mk))))

    φ-back : ∀ {N k e} → (k , e) ∈ W N → k ∈ bk′ (φ′ N k)
    φ-back {N} {k} x = subst (λ l → k ∈ bk′ l) (sym (φ-im {N} x)) (img-back (step-of {N} x))

    --------------------------------------------------------------------
    -- The hangs

    tops : ∀ {k y e e′ c c*} → InE (start p m) k e → InE (start p m) y e′ → Mk c c* → c ≺ k → ¬ y ≡ c
    tops xk xy mk ck refl with walk→ m xy
    ... | _ , _ , _ , s with is-end s mk refl
    ...   | refl = ends p m xy xk ck

    module _ (N : ℕ) where
      Rows : Pos → Set
      Rows = Own (TR (P N)) (λ _ → ⊥)

      -- The step at the cut's depth lies past every row it lists.
      past : ∀ {z e} (x : InE (start p m) z e) → depth x ≡ 3 + N → ∀ {y} → Rows y → Past z y
      past {z} x d {y} (_ , (_ , refl , t) , _) = let (xy , lt) = in-ev {N} t ; yz = asc p m xy x (subst (depth xy <_) (sym d) lt) in
        mkPast (≺-≢ {y} {z} yz) (λ mk → tops x xy mk)

      -- So its partner cuts the rows' images alike.
      btw : ∀ {z z*} → Rw z z* → (∀ {y} → Rows y → Past z y) → ∀ {k} → Rows k → (k ≺ z → φ′ N k ≺ z*) × (φ′ N k ≺ z* → k ≺ z)
      btw rz pa o@(_ , (_ , refl , t) , _) = let (iff , _) = rw-rw (row {N} t) rz (Past.off (pa o)) in Equivalence.to iff , Equivalence.from iff

      -- THE COLD'S PAIRS: each side's next step, a leaf's row.
      bds : Inter.BCorrX Rows (φ′ N) (OwnPut (TR (P N)) (Put′ N)) (cold-bd (fixed m) p N) (cold-bd* N)
              (λ z z* → Rw z z* × (∀ {y} → Rows y → Past z y))
      bds = record
        { to = λ { {b} (refl , e , x , d) →
            let (b* , y , d* , s) = walk→ m x ; pa = λ {y} → past x d {y} in
            b* , free , cold-hang← (refl , e , y , trans d* d) , (λ {k} → btw (as-row s) pa {k}) , ((λ { (_ , ()) }) , (λ { (_ , ()) })) , (as-row s , pa) , Inter.plain-free }
        ; from = λ {b*} {g*} bd* → fr (cold-hang→ {N} {b*} {g*} bd*) }
        where
          fr : ∀ {b* g*} → cold-bd (fixed m) c₀ N b* g*
             → Σ Pos λ b → Σ Tag λ g → cold-bd (fixed m) p N b g × Btw Rows (φ′ N) b b* × PW (OwnPut (TR (P N)) (Put′ N)) b b*
               × (Rw b b* × (∀ {y} → Rows y → Past b y))
               × Inter.TagFromX Rows (φ′ N) (OwnPut (TR (P N)) (Put′ N)) (cold-bd (fixed m) p N) (cold-bd* N) (λ z z* → Rw z z* × (∀ {y} → Rows y → Past z y)) g g*
          fr {b*} (refl , e , y , d) =
            let (b , x , d′ , s) = walk← m y ; pa = λ {y} → past x (trans d′ d) {y} in
            b , free , (refl , e , x , trans d′ d) , (λ {k} → btw (as-row s) pa {k}) , ((λ { (_ , ()) }) , (λ { (_ , ()) })) , (as-row s , pa) , Inter.elab-free

    -- A row whose image lies before a shallower cut's elaborated hangs is
    -- that cut's, on the same image.
    cold-pull : ∀ {N N′ k e} → TR (P N′) k e → Cuts.Clear (λ N → TR (Q N)) cold-bd* N (φ′ N′ k) → TR (P N) k e × φ′ N k ≡ φ′ N′ k
    cold-pull {N} {N′} {k} {e} (_ , refl , x) cl with in-ev {N′} x
    ... | y , _ with <-≤-connex (depth y) (3 + N)
    ...   | inj₁ lt = let x₀ = complete (walkN-exact (3 + N) (start p m)) (y , lt) in (_ , refl , x₀) , trans (φ-im {N} x₀) (sym (φ-im {N′} x))
    ...   | inj₂ le with at-depth y le
    ...     | z , f , yz , dz with walk→ m yz
    ...       | z* , y* , d* , s = ⊥-elim (≺-or-≡ (m≤n⇒m<n∨m≡n (subst (_≤ depth y) (sym dz) le)) (cl (cold-hang← (refl , f , y* , trans d* dz))))
      where
        ≺-or-≡ : depth yz < depth y ⊎ depth yz ≡ depth y → z* ≼ φ′ N′ k
        ≺-or-≡ (inj₁ h) = let zk = asc p m yz y h in
          ≺→≼ {z*} {φ′ N′ k} (Equivalence.to (proj₁ (rw-rw (as-row s) (row {N′} x) (≺-≢ {z} {k} zk))) zk)
        ≺-or-≡ (inj₂ h) with det yz y h
        ... | refl = subst (z* ≼_) (sym (trans (φ-im {N′} x) (cong (λ w → im w e) (ψ-step s)))) (img-after s)

    img : ∀ {N k e} → (k , e) ∈ W N → Σ (Ev (IE A)) λ e′ → TR (Q N) (φ′ N k) e′ × M e e′
    img x with cold-fwd (walk-ren→ x)
    ... | e′ , y , mm = e′ , subst (λ l → TR _ l e′) (sym (φ-im x)) y , mm

    corr′ : ∀ N → Corr p p* (φ′ N) (Put′ N) (λ _ → ⊥) (λ _ → ⊥) (TR (P N)) (TR (Q N))
    corr′ N = record
      { row→ = λ { (_ , refl , x) _ → inj₁ (img x , λ ()) }
      ; late-put = λ ()
      ; pin→ = λ { (_ , refl , x) → ⊥-elim (walk-pin x) }
      ; put-before = λ _ ()
      ; pin-before = λ _ ()
      ; shown← = shown′
      ; place = λ y lv → inj₁ (place′ y lv)
      ; mono = λ { (_ , refl , x) (_ , refl , x′) _ _ _ _ lt → φ-mono x x′ lt }
      ; inst = λ { (_ , refl , x) (_ , refl , x′) _ _ _ _ → φ-inst x x′ }
      ; home = λ { (_ , refl , x) _ _ → φ-home x } }
      where
        shown′ : ∀ {l e′} → TR (Q N) l e′ → Shown (One valuesOf) e′
               → Σ Pos λ k → Σ (Ev A) λ e → l ≡ φ′ N k × TR (P N) k e × Unpinned e × (⊥ → ⊥) × M e e′
        shown′ q sh with cold-bwd q
        ... | inj₂ (ns , _) = ⊥-elim (ns sh)
        ... | inj₁ (y , e , iy , eq , mm) with walk-ren← iy
        ...   | k , x , refl = k , e , trans eq (sym (φ-im x)) , (_ , refl , x) , unp x , (λ ()) , mm

        place′ : ∀ {l e′} → TR (Q N) l e′ → Live (TR (Q N)) l
               → instantOf l ≡ instantOf p*
               ⊎ Σ Pos λ k → Σ (Ev A) λ e → TR (P N) k e × Unpinned e × (⊥ → ⊥) × (Σ (Ev (IE A)) λ e′ → TR (Q N) (φ′ N k) e′ × M e e′)
                 × (φ′ N k ≼ l ⊎ (∀ {k′ e″} → TR (P N) k′ e″ → Unpinned e″ → instantOf k′ ≡ instantOf k → k ≼ k′))
                 × instantOf (φ′ N k) ≡ instantOf l
        place′ {l} q _ with cold-bwd q
        ... | inj₂ (_ , inj₁ i) = inj₁ i
        ... | inj₁ (y , e , iy , eq , mm) with walk-ren← iy
        ...   | k , x , refl with trans eq (sym (φ-im x))
        ...     | refl = inj₂ (k , e , (_ , refl , x) , unp x , (λ ()) , img x , inj₁ (≼-refl {l}) , refl)
        place′ {l} q _ | inj₂ (_ , inj₂ (y , e , iy , as , ieq)) with walk-ren← iy
        ... | k , x , refl = inj₂ (k , e , (_ , refl , x) , unp x , (λ ()) , img x , inj₂ leads , trans (cong instantOf (φ-im x)) inst)
          where
            leads : ∀ {k′ e″} → TR (P N) k′ e″ → Unpinned e″ → instantOf k′ ≡ instantOf k → k ≼ k′
            leads (_ , refl , x′) _ eq′ with walk-alone x x′ eq′ as
            ... | refl = ≼-refl {k}

            inst : instantOf (im (ψ k) e) ≡ instantOf l
            inst rewrite as = trans (σ-inst (kind e) (ψ k)) ieq

  rel′ : ∀ {H} → Ok H p → ∀ {Sp} → (∀ N ⦃ _ : OkAt Sp N ⦄ → tick p* ≡ tick p) → Rel Sp P Q p p*
  rel′ ok {Sp} tk = record
    { φ = φ′ ; Put = Put′ ; Late = λ _ _ → ⊥ ; Hd = λ _ _ → ⊥ ; corr = λ N → Tk.corr′ (tk N) N
    ; bk = λ _ → bk′
    ; in-bk = λ { {N} (_ , refl , x) _ _ → Tk.φ-back (tk N) {N} x }
    ; pb-few = λ _ _ → [] , λ ()
    ; func = λ { {N} (_ , refl , x) (_ , refl , x′) → walk-func {N} x x′ }
    ; func* = cold-func*
    ; flat = λ { {N} (_ , refl , x) (_ , refl , x′) → walk-flat {N} x x′ }
    ; flat* = cold-flat*
    ; pin-in = λ { {N} (_ , refl , x) → ⊥-elim (walk-pin {N} x) }
    ; pin-in* = λ y → ⊥-elim (cold-pin* y)
    ; got = λ _ → _ , refl
    ; got* = cold-got*
    ; after = λ { {N} (_ , refl , x) → walk-after {N} x }
    ; after* = cold-after*
    ; after-φ = λ { {N} (_ , refl , x) _ _ → Tk.φ-after (tk N) {N} x }
    ; pin-after* = λ y → ⊥-elim (cold-pin* y)
    ; Bd = cold-bd (fixed m) p ; Bd* = cold-bd*
    ; bounded = bounded-≃ (λ {N} x → at-tr refl (tr-at (cold-is (3 + N) n (fixed m) p) x)) (λ {N} x → at-tr (cold-is (3 + N) n (fixed m) p) (tr-at refl x)) (cold-bounded {Γ = []} n (fixed m) (λ _ → []) p ok)
    ; bounded* = tree-bounded false n (coldˢ (fixed m)) ρ* uρ* D* p* a*
    ; bcorr = pairs ; across = across-of pairs stable ; steady = steady-of stable }
    where
      pairs : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (P N)) (λ _ → ⊥)) (φ′ N) (OwnPut (TR (P N)) (Put′ N)) (cold-bd (fixed m) p N) (cold-bd* N)
      pairs N = Inter.forget _ _ _ _ _ (Tk.bds (tk N) N)

      -- The cold puts nothing.
      stable : Stable Sp (λ N → TR (P N)) (λ N → TR (Q N)) φ′ Put′ (λ _ _ → ⊥) (cold-bd (fixed m) p) cold-bd*
      stable = record
        { pull = λ {N} {N′} _ x _ _ cl → let (x₀ , eq) = Tk.cold-pull (tk N) {N} {N′} x cl in x₀ , (λ ()) , eq
        ; put-pull = λ _ _ ()
        ; pin-pull = λ _ _ () }

cold-tab : ∀ {A} (m : From A 0) n {Δ} (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N)) (D* : DenOf ρ*) p p* (a* : Admits D* p*) {H} → Ok H p
         → ∀ {Sp} → (∀ N ⦃ _ : OkAt Sp N ⦄ → tick p* ≡ tick p) → Rel Sp (ColdTab.P m n ρ* uρ* D* p p* a*) (ColdTab.Q m n ρ* uρ* D* p p* a*) p p*
cold-tab m n ρ* uρ* D* p p* a* = ColdTab.rel′ m n ρ* uρ* D* p p* a*

-- A linked pair's ticks, at every cut.
linked-ticks : ∀ {Γ} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {Sp p p*} → LinkedOn Ψ ρ Sp p p* → ∀ N ⦃ _ : OkAt Sp N ⦄ → tick p* ≡ tick p
linked-ticks lk N = link-tick (proj₁ (lk N))

-- THE COLD'S ORDER FACTS: its rows lie at its subscription's instant or
-- at steps of timers it created there, each imaged at the alike step of
-- the elaborated subscription.
cold-order : ∀ {Γ A} (m : From A 0) n {Δ} {ρ : ℕ → All Tb.Listed Γ} (ρ* : ℕ → All Tb.Listed Δ) uρ* (D* : DenOf ρ*) (Ψ : Maps Γ) p p* (a* : Admits D* p*) {H} (ok : Ok H p)
           → ∀ {Sp} → Aligned Ψ ρ Sp p p* → (lk : LinkedOn Ψ ρ Sp p p*) → Rest Ψ ρ (cold-tab m n ρ* uρ* D* p p* a* ok {Sp} (linked-ticks {Ψ = Ψ} {ρ} lk))
cold-order m n {ρ = ρ} ρ* uρ* D* Ψ p p* a* ok {Sp} al lk = leaf-rest Ψ ρ cs (cold-tab m n ρ* uρ* D* p p* a* ok tk)
  (λ { N (_ , refl , x) _ _ → C.Tk.row (tk N) {N} x })
  (λ N ())
  (λ { N (_ , refl , x) (_ , refl , y) → C.Tk.tops (tk N) (proj₁ (C.in-ev {N} x)) (proj₁ (C.in-ev {N} y)) })
  (λ N → C.Tk.bds (tk N) N)
  al lk
  where
    module C = ColdTab m n ρ* uρ* D* p p* a*
    tk : ∀ N ⦃ _ : OkAt Sp N ⦄ → tick p* ≡ tick p
    tk = linked-ticks {Ψ = Ψ} {ρ} lk
