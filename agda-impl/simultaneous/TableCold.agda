{-# OPTIONS --safe --guardedness #-}

-- A COLD'S RECORD (`cold-tab`).  The elaboration subscribes the cold
-- itself four steps under its own subscription, at `c₀`, so the plain
-- cold's rows are renamed onto the elaborated cold's (`ψ`): a step of
-- the subscribe burst moves under `c₀`, and a later frame's step keeps
-- its label and its tick past the subscription, its timer created where
-- the renamed one is.  Each renamed row is then imaged by its kind
-- (`σ`): a skip on itself, a value on its render's value (one lane down
-- in the subscribe burst, under the minted name's lane in a later
-- frame), the end on the elaboration's end.  Nothing is put late.  A
-- step the elaborated cold's cut stops short of is the alike step of the
-- cold, at one tick.
module simultaneous.TableCold where

open import Data.Bool using (Bool; false)
open import Data.Empty using (⊥; ⊥-elim)
import Data.List as L
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List using (List; []; _∷_; [_]; length; drop)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; [])
open import Data.Nat using (_+_; _∸_; _≤_; _<_)
open import Data.Nat.Properties using (<-irrefl; <⇒≤; m∸n+n≡m; ≤-reflexive)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_; yes; no)

open import denotation.Position using (Pos; root; _≟ᵖ_; _≟ⁱ_; ix; last; _∙_; _⊕_; frame; cascade; instant; path; tick)
open import denotation.Events using (Timeline; From; fixed; fresh; start)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; InE; _≺_; _≼_)
open import denotation.Laws.ColdInv using (depth)
open import denotation.Laws.Modulus using (≼-refl; ≼-trans; ≺→≼)
open import quickcheck.Tabled using (Table; Row)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Attribution using (One; Shown; Live)
open import simultaneous.Listing using (walkN; walkN-exact)
open import simultaneous.ColdRows using (Kind; kv; ks; ke; kind; module At)
open import simultaneous.ColdList using (module Cold)
open import simultaneous.ColdOver using (cold-over)
open import simultaneous.Overrun using (Beyond)
open import simultaneous.ColdLeaf using (cs; module Steps)
open import simultaneous.ColdOrder using (walk-past; walk-nopin; walk-under; walk-apart; ≺-≢; module Ord)
open import simultaneous.ColdWalk using (det; fun; ends; tick-at)
import simultaneous.ColdWalk as S
open import simultaneous.MadeOrd using (module Made; leaf-rest)
open import simultaneous.TableCorr using (Side; Corr; Rel; Overs)
open import simultaneous.TableKit using (TR; M)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TablePos using (Linked; framed; cascaded; inst-ˡ)
open import simultaneous.TableEnv using (Rest)
open import simultaneous.TableFair using (LinkedOn)
open import quickcheck.Tabled.Exact.Base using (sound; complete)
open import simultaneous.TableDen using (Maps; Aligned; DenOf; Admits)
open import simultaneous.Budget using (Budget; Run; Tab; defers; leaves)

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

-- Linked positions stand at one tick.
link-tick : ∀ {y y*} → Linked y y* → tick y* ≡ tick y
link-tick {frame ∙ _} {frame ∙ _} (framed refl refl) = refl
link-tick {y} {y*} (cascaded i i* _ _ _ _ _)         = trans (tick-at y* i*) (sym (tick-at y i))

------------------------------------------------------------------------
-- The record

module ColdTab {A : Set} (m : From A 0) (n : Budget) {Δ : List Set} (ρ* : All Table Δ)
  (D* : DenOf ρ*) (p p* : Pos) (a* : Admits D* p*) where

  open At {A} p* using (c₀; P≼c₀; sync; σ; im; CRow; crow-fwd; crow-bwd; crow-pin; crow-after)

  -- A plain row's position, renamed onto the elaborated cold's.
  ψ : Pos → Pos
  ψ (i ∙ ys) with i ≟ⁱ instant p
  ... | yes _ = c₀ ⊕ drop (length (path p)) ys
  ψ (frame ∙ ys)         | no _ = frame ∙ ys
  ψ (cascade u e l ∙ ys) | no _ = cascade (u ∸ tick p + tick p*) (ψ e) l ∙ ys

  -- In the subscribe burst.
  sync* : Pos → Bool
  sync* = sync

  -- The two cuts, and the elaborated cold's own.
  W : List (Row A)
  W = walkN (3 + leaves n) (start p m)

  I : List (Row A)
  I = walkN (3 + leaves n) (start c₀ m)

  P : Table A
  P = W

  Q : Table (IE A)
  Q = Tab n (coldˢ (fixed m)) ρ* p*

  -- Where each one's cut runs over.
  V V* : Pos → Set
  V  = Beyond (3 + leaves n) (fixed m) p
  V* = Run n (coldˢ (fixed m)) ρ* p*

  φ′ : Pos → Pos
  φ′ k = σ (kindIn W k) (sync* (ψ k)) (ψ k)

  Put′ : Pos → Pos → Set
  Put′ _ _ = ⊥

  walk-at : ∀ K s {k e} → (k , e) ∈ walkN K (start s m) → s ≼ k
  walk-at K s {k} x = ≺→≼ {s} {k} (walk-past K s m x)

  -- THE COLD'S WALK: a position holds one row, none under another.
  in-ev : ∀ {k e} → (k , e) ∈ W → Σ (InE (start p m) k e) λ x → depth x < 3 + leaves n
  in-ev = sound (walkN-exact (3 + leaves n) (start p m))

  walk-func : ∀ {k e e′} → (k , e) ∈ W → (k , e′) ∈ W → e ≡ e′
  walk-func x x′ with in-ev x | in-ev x′
  ... | y , _ | y′ , _ with det y y′ (fun p m y y′)
  ...   | refl = refl

  walk-kind : ∀ {k e} → (k , e) ∈ W → kindIn W k ≡ kind e
  walk-kind = kind-in W walk-func

  -- The renaming of the burst's steps, under `c₀`, and back.
  ψ-now : ∀ l → ψ (p ⊕ [ l ]) ≡ c₀ ⊕ [ l ]
  ψ-now l = go p refl
    where
      go : ∀ x → x ≡ p → ψ (x ⊕ [ l ]) ≡ c₀ ⊕ [ l ]
      go (i ∙ xs) refl with i ≟ⁱ i
      ... | yes _ = cong (c₀ ⊕_) (drop-len xs)
      ... | no f  = ⊥-elim (f refl)

  walk-alone : ∀ {k e k′ e′} → (k , e) ∈ W → (k′ , e′) ∈ W → instantOf k′ ≡ instantOf k → sync* (ψ k) ≡ false → k ≡ k′
  walk-alone {k} x x′ i s = walk-apart (3 + leaves n) p m x x′ (sym i) burst
    where
      burst : instantOf k ≡ instantOf p → ⊥
      burst ip with walk-under (3 + leaves n) p m x ip
      ... | l , refl with trans (sym s) (trans (cong sync* (ψ-now l)) (Ord.sync-at {A} p* 0 m {c₀ ⊕ [ l ]} (trans (inst-⊕ c₀ [ l ]) (Ord.c₀-in {A} p* 0 m))))
      ...   | ()

  -- The elaborated table is the rows written out.
  rows→ : ∀ {l e′} → TR Q l e′ → CRow I l e′
  rows→ = Equivalence.to (Cold.cold-rows (leaves n) (defers n) ρ* m p*)

  rows← : ∀ {l e′} → CRow I l e′ → TR Q l e′
  rows← = Equivalence.from (Cold.cold-rows (leaves n) (defers n) ρ* m p*)

  -- The elaborated cold's rows lie past its subscription.
  I-after : ∀ {y e} → (y , e) ∈ I → p* ≼ y
  I-after {y} x = ≼-trans {p*} {c₀} {y} P≼c₀ (walk-at (3 + leaves n) c₀ x)

  -- THE COLD'S PLUMBING: the elaborated table, read off the elaborated
  -- cold's rows.
  cold-fwd : ∀ {y e} → (y , e) ∈ I → Σ (Ev (IE A)) λ e′ → TR Q (im y e) e′ × M e e′
  cold-fwd x with crow-fwd (walk-nopin (3 + leaves n) _) x
  ... | e′ , c , mm = e′ , rows← c , mm

  cold-bwd : ∀ {l e′} → TR Q l e′
           → (Σ Pos λ y → Σ (Ev A) λ e → (y , e) ∈ I × l ≡ im y e × M e e′)
           ⊎ ((Shown (One valuesOf) e′ → ⊥)
              × (instantOf l ≡ instantOf p* ⊎ Σ Pos λ y → Σ (Ev A) λ e → (y , e) ∈ I × sync* y ≡ false × instantOf y ≡ instantOf l))
  cold-bwd t = crow-bwd (rows→ t)

  walk-pin : ∀ {k r} → (k , pin r) ∈ W → ⊥
  walk-pin = walk-nopin (3 + leaves n) _

  unp : ∀ {k e} → (k , e) ∈ W → Unpinned e
  unp {e = out _} _ = tt
  unp {e = skip}  _ = tt
  unp {e = end}   _ = tt
  unp {e = pin _} x = walk-pin x

  -- A row's image is its renamed row's.
  φ-im : ∀ {k e} → (k , e) ∈ W → φ′ k ≡ im (ψ k) e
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

    -- A listed row's step, and its image.
    step-of : ∀ {k e} → (k , e) ∈ W → St k (ψ k) e
    step-of {k} {e} x = let (_ , _ , _ , s) = walk→ m (proj₁ (in-ev x)) in subst (λ z → St k z e) (sym (ψ-step s)) s

    row : ∀ {k e} → (k , e) ∈ W → Rw k (φ′ k)
    row {k} x = subst (Rw k) (sym (φ-im x)) (as-img (step-of x))

    walk-ren→ : ∀ {k e} → (k , e) ∈ W → (ψ k , e) ∈ I
    walk-ren→ {k} {e} x =
      let (y , lt) = in-ev x ; (k* , y* , d , s) = walk→ m y in
      subst (λ z → (z , e) ∈ I) (sym (ψ-step s)) (complete (walkN-exact (3 + leaves n) (start c₀ m)) (y* , subst (_< 3 + leaves n) (sym d) lt))

    walk-ren← : ∀ {y e} → (y , e) ∈ I → Σ Pos λ k → (k , e) ∈ W × ψ k ≡ y
    walk-ren← x =
      let (y , lt) = sound (walkN-exact (3 + leaves n) (start c₀ m)) x ; (k , z , d , s) = walk← m y in
      k , complete (walkN-exact (3 + leaves n) (start p m)) (z , subst (_< 3 + leaves n) (sym d) lt) , ψ-step s

    φ-mono : ∀ {k e k′ e′} → (k , e) ∈ W → (k′ , e′) ∈ W → k ≺ k′ → φ′ k ≺ φ′ k′
    φ-mono {k} {k′ = k′} x x′ lt = Equivalence.to (proj₁ (rw-rw (row x) (row x′) (≺-≢ {k} {k′} lt))) lt

    φ-inst : ∀ {k e k′ e′} → (k , e) ∈ W → (k′ , e′) ∈ W → (instantOf (φ′ k) ≡ instantOf (φ′ k′) ⇔ instantOf k ≡ instantOf k′)
    φ-inst {k} {k′ = k′} x x′ with k ≟ᵖ k′
    ... | yes refl = mk⇔ (λ _ → refl) (λ _ → refl)
    ... | no n     = let (_ , i , _) = rw-rw (row x) (row x′) n in mk⇔ (Equivalence.from i) (Equivalence.to i)

    φ-home : ∀ {k e} → (k , e) ∈ W → (instantOf (φ′ k) ≡ instantOf p* ⇔ instantOf k ≡ instantOf p)
    φ-home x = go (row x)
      where
        go : ∀ {k l} → Rw k l → (instantOf l ≡ instantOf p* ⇔ instantOf k ≡ instantOf p)
        go (now {l} zs refl _) = mk⇔ (λ _ → inst-⊕ p [ l ]) (λ _ → inst-ˡ p* zs)
        go (late l mk h h* i)  = mk⇔ (λ q → ⊥-elim (<-irrefl (tick-at p* (trans (sym q) i)) (proj₂ (before mk h h*))))
                                     (λ q → ⊥-elim (<-irrefl (tick-at p (sym q)) (proj₁ (before mk h h*))))

    φ-after : ∀ {k e} → (k , e) ∈ W → p* ≼ φ′ k
    φ-after {k} {e} x = subst (p* ≼_) (sym (φ-im x)) (≼-trans {p*} {ψ k} {im (ψ k) e} (I-after (walk-ren→ x)) (img-after (step-of x)))

    tops : ∀ {k y e e′ c c*} → InE (start p m) k e → InE (start p m) y e′ → Mk c c* → c ≺ k → ¬ y ≡ c
    tops xk xy mk ck refl with walk→ m xy
    ... | _ , _ , _ , s with is-end s mk refl
    ...   | refl = ends p m xy xk ck

    -- An elaborated step past the cut, and the cold's.
    over′ : Overs V V*
    over′ v = let (e , y , d) = cold-over (defers n) (leaves n) ρ* m p* v ; (k , x , dx , s) = walk← m y in
      k , (e , x , subst (3 + leaves n ≤_) (sym dx) d) , ≤-reflexive (step-tick s)

    img : ∀ {k e} → (k , e) ∈ W → Σ (Ev (IE A)) λ e′ → TR Q (φ′ k) e′ × M e e′
    img x with cold-fwd (walk-ren→ x)
    ... | e′ , y , mm = e′ , subst (λ l → TR _ l e′) (sym (φ-im x)) y , mm

    corr′ : Corr p p* φ′ Put′ (λ _ → ⊥) (λ _ → ⊥) (TR P) (TR Q)
    corr′ = record
      { row→ = λ { x _ → inj₁ (img x , λ ()) }
      ; late-put = λ ()
      ; pin→ = λ { x → ⊥-elim (walk-pin x) }
      ; put-before = λ _ ()
      ; pin-before = λ _ ()
      ; shown← = shown′
      ; place = λ y lv → inj₁ (place′ y lv)
      ; mono = λ { x x′ _ _ _ _ lt → φ-mono x x′ lt }
      ; inst = λ { x x′ _ _ _ _ → φ-inst x x′ }
      ; home = λ { x _ _ → φ-home x } }
      where
        shown′ : ∀ {l e′} → TR Q l e′ → Shown (One valuesOf) e′
               → Σ Pos λ k → Σ (Ev A) λ e → l ≡ φ′ k × TR P k e × Unpinned e × (⊥ → ⊥) × M e e′
        shown′ q sh with cold-bwd q
        ... | inj₂ (ns , _) = ⊥-elim (ns sh)
        ... | inj₁ (y , e , iy , eq , mm) with walk-ren← iy
        ...   | k , x , refl = k , e , trans eq (sym (φ-im x)) , x , unp x , (λ ()) , mm

        place′ : ∀ {l e′} → TR Q l e′ → Live (TR Q) l
               → instantOf l ≡ instantOf p*
               ⊎ Σ Pos λ k → Σ (Ev A) λ e → TR P k e × Unpinned e × (⊥ → ⊥) × (Σ (Ev (IE A)) λ e′ → TR Q (φ′ k) e′ × M e e′)
                 × (φ′ k ≼ l ⊎ (∀ {k′ e″} → TR P k′ e″ → Unpinned e″ → instantOf k′ ≡ instantOf k → k ≼ k′))
                 × instantOf (φ′ k) ≡ instantOf l
        place′ {l} q _ with cold-bwd q
        ... | inj₂ (_ , inj₁ i) = inj₁ i
        ... | inj₁ (y , e , iy , eq , mm) with walk-ren← iy
        ...   | k , x , refl with trans eq (sym (φ-im x))
        ...     | refl = inj₂ (k , e , x , unp x , (λ ()) , img x , inj₁ (≼-refl {l}) , refl)
        place′ {l} q _ | inj₂ (_ , inj₂ (y , e , iy , as , ieq)) with walk-ren← iy
        ... | k , x , refl = inj₂ (k , e , x , unp x , (λ ()) , img x , inj₂ leads , trans (cong instantOf (φ-im x)) inst)
          where
            leads : ∀ {k′ e″} → TR P k′ e″ → Unpinned e″ → instantOf k′ ≡ instantOf k → k ≼ k′
            leads x′ _ eq′ with walk-alone x x′ eq′ as
            ... | refl = ≼-refl {k}

            inst : instantOf (im (ψ k) e) ≡ instantOf l
            inst rewrite as = trans (σ-inst (kind e) (ψ k)) ieq

  rel′ : (tick p* ≡ tick p) → Side P p → Side Q p* → Rel P Q V V* p p*
  rel′ tk S S* = record
    { φ = φ′ ; Put = Put′ ; Late = λ _ → ⊥ ; Hd = λ _ → ⊥ ; corr = Tk.corr′ tk
    ; side = S ; side* = S*
    ; over = Tk.over′ tk
    ; after-φ = λ x _ _ → Tk.φ-after tk x }

cold-tab : ∀ {A} (m : From A 0) n {Δ} (ρ* : All Table Δ) (D* : DenOf ρ*) p p* (a* : Admits D* p*) (let module C = ColdTab m n ρ* D* p p* a*)
         → (tick p* ≡ tick p) → Side C.P p → Side C.Q p* → Rel C.P C.Q C.V C.V* p p*
cold-tab m n ρ* D* p p* a* = ColdTab.rel′ m n ρ* D* p p* a*

-- A linked pair's ticks.
linked-ticks : ∀ {Γ} {Ψ : Maps Γ} {ρ : All Table Γ} {p p*} → LinkedOn Ψ ρ p p* → tick p* ≡ tick p
linked-ticks lk = link-tick (proj₁ lk)

-- THE COLD'S ORDER FACTS: its rows lie at its subscription's instant or
-- at steps of timers it created there, each imaged at the alike step of
-- the elaborated subscription.
cold-order : ∀ {Γ A} (m : From A 0) n {Δ} {ρ : All Table Γ} (ρ* : All Table Δ) (D* : DenOf ρ*) (Ψ : Maps Γ) p p* (a* : Admits D* p*)
           → Aligned Ψ ρ p p* → (lk : LinkedOn Ψ ρ p p*) → ∀ S S* → Rest Ψ ρ (cold-tab m n ρ* D* p p* a* (linked-ticks {Ψ = Ψ} {ρ} lk) S S*)
cold-order m n {ρ = ρ} ρ* D* Ψ p p* a* al lk S S* = leaf-rest Ψ ρ cs (cold-tab m n ρ* D* p p* a* tk S S*)
  (λ x _ _ → C.Tk.row tk x)
  (λ ())
  (λ x y → C.Tk.tops tk (proj₁ (C.in-ev x)) (proj₁ (C.in-ev y)))
  al lk
  where
    module C = ColdTab m n ρ* D* p p* a*
    tk : tick p* ≡ tick p
    tk = linked-ticks {Ψ = Ψ} {ρ} lk
