{-# OPTIONS --safe --guardedness #-}

-- A COLD'S RECORD (`cold-tab`).  The elaboration subscribes the same cold
-- at `p*` and names each value, so the plain cold's rows are renamed onto
-- the elaborated cold's (`ψ`): a step of the subscribe burst moves under
-- `p*`, and a later frame's step keeps its label and its tick past the
-- subscription, its timer created where the renamed one is.  Every
-- elaborated row is such an image, and nothing is put late.
--
-- A cut lists more of the cold, never other rows of it, so a plain row
-- agrees between cuts up to itself, and the elaboration up to its image.
module simultaneous.TableCold where

open import Data.Bool using (false)
open import Data.Empty using (⊥; ⊥-elim)
import Data.List as L
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List using (List; []; _∷_; [_]; length; drop)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (<-irrefl; <⇒≤; <-≤-connex; m≤n⇒m<n∨m≡n; m∸n+n≡m)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_; yes; no)

open import denotation.Position using (Pos; _≟ᵖ_; _≟ⁱ_; ix; last; _∙_; _⊕_; frame; cascade; instant; path; tick)
import denotation.Events as Es
open import denotation.Events using (Timeline; Events; From; fixed; ending; start)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; InE; at-out; at-skip; at-end; on-out; on-skip; _≺_; _≼_)
open import denotation.Laws.ColdInv using (depth)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≺-irrefl)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (Row; _⊣_; mapRows)
open import simultaneous.InstEmit using (valuesOf; value)
open import simultaneous.SObs using (module Elaborate)
open import library.Readings using (instantOf)
open import library.Attribution using (One; Shown; Live)
open import library.Listing using (walkN; walkN-exact)
open import simultaneous.ColdLeaf using (module Steps)
open import library.ColdWalk using (det; asc; ends; past-start; tick-at)
import library.ColdWalk as S
open import simultaneous.MadeOrd using (module Made; leaf-rest)
open import library.Horizon using (Tag; free; module Cuts)
open import simultaneous.TableCorr using (Corr)
open import library.OkAt using (OkAt)
open import simultaneous.RelRecord using (Side; Rel; Stable)
open import library.TableKit using (TR; ev)
open import simultaneous.Matched using (M; m-val; m-ee)
open import library.MapRows using (tr-map→; tr-map←)
open import library.HorizonCorr using (module Inter; Own; OwnPut; Btw; PW)
open import library.Readings using (inst-⊕)
open import library.TablePos using (Linked; framed; cascaded; inst-ˡ)
open import simultaneous.TableEnv using (Rest)
open import library.TableFair using (LinkedOn)
open import quickcheck.Tabled.Exact.Base using (sound; complete)
open import library.TableDen using (Maps; Aligned)
open import library.HorizonTree using (cold-bd)

open Elaborate {C = Timeline} ending using (IE)

------------------------------------------------------------------------
-- Positions, and the rows at a depth

-- What is left past a path's own length, and what was before it.
drop-len : ∀ {X : Set} (xs : List X) {ys} → drop (length xs) (xs L.++ ys) ≡ ys
drop-len []       = refl
drop-len (_ ∷ xs) = drop-len xs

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

-- A walk lists nothing at its subscription or before, and no pin.
walk-past : ∀ {A} K s (m : From A 0) {k e} → (k , e) ∈ walkN K (start s m) → s ≺ k
walk-past K s m x = past-start s m (proj₁ (sound (walkN-exact K (start s m)) x))

walk-nopin : ∀ {A} K (ev : Events A) {k r} → (k , pin r) ∈ walkN K ev → ⊥
walk-nopin zero    _                 ()
walk-nopin (suc K) (Es.out _ _ r)    (here ())
walk-nopin (suc K) (Es.out _ _ r)    (there x) = walk-nopin K (Es.Events∞.force r) x
walk-nopin (suc K) (Es.skip _ r)     (here ())
walk-nopin (suc K) (Es.skip _ r)     (there x) = walk-nopin K (Es.Events∞.force r) x
walk-nopin (suc K) (Es.end _)        (here ())
walk-nopin (suc K) (Es.end _)        (there ())
walk-nopin (suc K) Es.hush           ()

≺-≢ : ∀ {x y} → x ≺ y → x ≡ y → ⊥
≺-≢ {x} lt refl = ≺-irrefl {x} lt

------------------------------------------------------------------------
-- The record

module ColdTab {A : Set} (m : From A 0) (p p* : Pos) where

  -- A plain row's position, renamed onto the elaborated cold's.
  ψ : Pos → Pos
  ψ (i ∙ ys) with i ≟ⁱ instant p
  ... | yes _ = p* ⊕ drop (length (path p)) ys
  ψ (frame ∙ ys)         | no _ = frame ∙ ys
  ψ (cascade u e l ∙ ys) | no _ = cascade (u ∸ tick p + tick p*) (ψ e) l ∙ ys

  -- The cold's rows at the two subscriptions, and the two cuts.
  W : ℕ → List (Row A)
  W N = walkN (3 + N) (start p m)

  I : ℕ → List (Row A)
  I N = walkN (3 + N) (start p* m)

  P : ℕ → Maybe (Tb.Listed A)
  P N = just (W N ⊣ false)

  Q : ℕ → Maybe (Tb.Listed (IE A))
  Q N = just (mapRows value (I N ⊣ false))

  φ′ : ℕ → Pos → Pos
  φ′ _ = ψ

  Put′ : ℕ → Pos → Pos → Set
  Put′ _ _ _ = ⊥

  -- A listed row, in the stream.
  in-ev : ∀ {N k e} → (k , e) ∈ W N → Σ (InE (start p m) k e) λ x → depth x < 3 + N
  in-ev {N} = sound (walkN-exact (3 + N) (start p m))

  -- The renaming of the burst's steps, under `p*`, and back.
  ψ-now : ∀ l → ψ (p ⊕ [ l ]) ≡ p* ⊕ [ l ]
  ψ-now l = go p refl
    where
      go : ∀ x → x ≡ p → ψ (x ⊕ [ l ]) ≡ p* ⊕ [ l ]
      go (i ∙ xs) refl with i ≟ⁱ i
      ... | yes _ = cong (p* ⊕_) (drop-len xs)
      ... | no f  = ⊥-elim (f refl)

  cold-bd* : ℕ → Pos → Tag → Set
  cold-bd* = cold-bd (fixed m) p*

  -- The elaborated table, row by row.
  rows→ : ∀ {N l e′} → TR (Q N) l e′ → Σ (Ev A) λ e → (l , e) ∈ I N × e′ ≡ ev value e
  rows→ {N} t with tr-map→ value (just (I N ⊣ false)) t
  ... | e , (_ , refl , x) , q = e , x , q

  rows← : ∀ {N l e} → (l , e) ∈ I N → TR (Q N) l (ev value e)
  rows← {N} x = tr-map← value (just (I N ⊣ false)) (_ , refl , x)

  m-v : ∀ (e : Ev A) → M e (ev value e)
  m-v (out a) = m-val refl
  m-v skip    = (λ ()) , (λ _ ())
  m-v end     = m-ee
  m-v (pin r) = (λ ()) , (λ _ ())

  walk-pin : ∀ {N k r} → (k , pin r) ∈ W N → ⊥
  walk-pin {N} = walk-nopin (3 + N) _

  unp : ∀ {N k e} → (k , e) ∈ W N → Unpinned e
  unp {e = out _} _ = tt
  unp {e = skip}  _ = tt
  unp {e = end}   _ = tt
  unp {e = pin _} x = walk-pin x

  ----------------------------------------------------------------------
  -- Subscribed at one tick

  module Tk (tk : tick p* ≡ tick p) where
    open Made p p* []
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
    step-of : ∀ {N k e} → (k , e) ∈ W N → St k (ψ k) e
    step-of {N} {k} {e} x = let (_ , _ , _ , s) = walk→ m (proj₁ (in-ev {N} x)) in subst (λ z → St k z e) (sym (ψ-step s)) s

    row : ∀ {N k e} → (k , e) ∈ W N → Rw k (φ′ N k)
    row {N} {k} x = as-row (step-of {N} x)

    walk-ren→ : ∀ {N k e} → (k , e) ∈ W N → (ψ k , e) ∈ I N
    walk-ren→ {N} {k} {e} x =
      let (y , lt) = in-ev {N} x ; (k* , y* , d , s) = walk→ m y in
      subst (λ z → (z , e) ∈ I N) (sym (ψ-step s)) (complete (walkN-exact (3 + N) (start p* m)) (y* , subst (_< 3 + N) (sym d) lt))

    walk-ren← : ∀ {N y e} → (y , e) ∈ I N → Σ Pos λ k → (k , e) ∈ W N × ψ k ≡ y
    walk-ren← {N} x =
      let (y , lt) = sound (walkN-exact (3 + N) (start p* m)) x ; (k , z , d , s) = walk← m y in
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
    φ-after {N} {k} {e} x = ≺→≼ {p*} {ψ k} (walk-past (3 + N) p* m (walk-ren→ {N} x))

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
            b* , free , (refl , e , y , trans d* d) , (λ {k} → btw (as-row s) pa {k}) , ((λ { (_ , ()) }) , (λ { (_ , ()) })) , (as-row s , pa) , Inter.plain-free }
        ; from = λ {b*} {g*} bd* → fr bd* }
        where
          fr : ∀ {b* g*} → cold-bd (fixed m) p* N b* g*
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
    ...   | inj₁ lt = let x₀ = complete (walkN-exact (3 + N) (start p m)) (y , lt) in (_ , refl , x₀) , refl
    ...   | inj₂ le with at-depth y le
    ...     | z , f , yz , dz with walk→ m yz
    ...       | z* , y* , d* , s = ⊥-elim (≺-or-≡ (m≤n⇒m<n∨m≡n (subst (_≤ depth y) (sym dz) le)) (cl (refl , f , y* , trans d* dz)))
      where
        ≺-or-≡ : depth yz < depth y ⊎ depth yz ≡ depth y → z* ≼ φ′ N′ k
        ≺-or-≡ (inj₁ h) = let zk = asc p m yz y h in
          ≺→≼ {z*} {φ′ N′ k} (Equivalence.to (proj₁ (rw-rw (as-row s) (row {N′} x) (≺-≢ {z} {k} zk))) zk)
        ≺-or-≡ (inj₂ h) with det yz y h
        ... | refl = subst (z* ≼_) (sym (ψ-step s)) (≼-refl {z*})

    img : ∀ {N k e} → (k , e) ∈ W N → Σ (Ev (IE A)) λ e′ → TR (Q N) (φ′ N k) e′ × M e e′
    img {N} {e = e} x = ev value e , rows← {N} (walk-ren→ {N} x) , m-v e

    corr′ : ∀ N → Corr p p* (φ′ N) (Put′ N) (λ _ → ⊥) (λ _ → ⊥) (TR (P N)) (TR (Q N))
    corr′ N = record
      { row→ = λ { (_ , refl , x) _ → inj₁ (img x , λ ()) }
      ; late-put = λ ()
      ; pin→ = λ { (_ , refl , x) → ⊥-elim (walk-pin x) }
      ; put-before = λ _ ()
      ; put-mute = λ _ ()
      ; pin-before = λ _ ()
      ; shown← = shown′
      ; place = λ y lv → inj₁ (place′ y lv)
      ; mono = λ { (_ , refl , x) (_ , refl , x′) _ _ _ _ lt → φ-mono x x′ lt }
      ; inst = λ { (_ , refl , x) (_ , refl , x′) _ _ _ _ → φ-inst x x′ }
      ; home = λ { (_ , refl , x) _ _ → φ-home x } }
      where
        shown′ : ∀ {l e′} → TR (Q N) l e′ → Shown (One valuesOf) e′
               → Σ Pos λ k → Σ (Ev A) λ e → l ≡ φ′ N k × TR (P N) k e × Unpinned e × (⊥ → ⊥) × M e e′
        shown′ q _ with rows→ {N} q
        ... | e , iy , refl with walk-ren← {N} iy
        ...   | k , x , refl = k , e , refl , (_ , refl , x) , unp {N} x , (λ ()) , m-v e

        place′ : ∀ {l e′} → TR (Q N) l e′ → Live (TR (Q N)) l
               → instantOf l ≡ instantOf p*
               ⊎ Σ Pos λ k → Σ (Ev A) λ e → TR (P N) k e × Unpinned e × (⊥ → ⊥) × (Σ (Ev (IE A)) λ e′ → TR (Q N) (φ′ N k) e′ × M e e′)
                 × (φ′ N k ≼ l ⊎ (∀ {k′ e″} → TR (P N) k′ e″ → Unpinned e″ → instantOf k′ ≡ instantOf k → k ≼ k′))
                 × instantOf (φ′ N k) ≡ instantOf l
        place′ {l} q _ with rows→ {N} q
        ... | e , iy , refl with walk-ren← {N} iy
        ...   | k , x , refl = inj₂ (k , e , (_ , refl , x) , unp {N} x , (λ ()) , img {N} x , inj₁ (≼-refl {l}) , refl)

  rel′ : ∀ {Sp} → (∀ N ⦃ _ : OkAt Sp N ⦄ → tick p* ≡ tick p) → Side P (cold-bd (fixed m) p) p → Side Q cold-bd* p* → Rel Sp P Q (cold-bd (fixed m) p) cold-bd* p p*
  rel′ {Sp} tk S S* = record
    { φ = φ′ ; Put = Put′ ; Late = λ _ _ → ⊥ ; Hd = λ _ _ → ⊥ ; corr = λ N → Tk.corr′ (tk N) N
    ; side = S ; side* = S*
    ; after-φ = λ { {N} (_ , refl , x) _ _ → Tk.φ-after (tk N) {N} x }
    ; bcorr = pairs ; stable = stable }
    where
      pairs : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (P N)) (λ _ → ⊥)) (φ′ N) (OwnPut (TR (P N)) (Put′ N)) (cold-bd (fixed m) p N) (cold-bd* N)
      pairs N = Inter.forget _ _ _ _ _ (Tk.bds (tk N) N)

      -- The cold puts nothing.
      stable : Stable Sp (λ N → TR (P N)) (λ N → TR (Q N)) φ′ Put′ (λ _ _ → ⊥) (cold-bd (fixed m) p) cold-bd*
      stable = record
        { pull = λ {N} {N′} _ x _ _ cl → let (x₀ , eq) = Tk.cold-pull (tk N) {N} {N′} x cl in x₀ , (λ ()) , eq
        ; put-pull = λ _ _ ()
        ; pin-pull = λ _ _ () }

cold-tab : ∀ {A} (m : From A 0) p p* (let module C = ColdTab m p p*)
         → ∀ {Sp} → (∀ N ⦃ _ : OkAt Sp N ⦄ → tick p* ≡ tick p) → Side C.P (cold-bd (fixed m) p) p → Side C.Q C.cold-bd* p* → Rel Sp C.P C.Q (cold-bd (fixed m) p) C.cold-bd* p p*
cold-tab m p p* = ColdTab.rel′ m p p*

-- A linked pair's ticks, at every cut.
linked-ticks : ∀ {Γ} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {Sp p p*} → LinkedOn Ψ ρ Sp p p* → ∀ N ⦃ _ : OkAt Sp N ⦄ → tick p* ≡ tick p
linked-ticks lk N = link-tick (proj₁ (lk N))

-- THE COLD'S ORDER FACTS: its rows lie at its subscription's instant or
-- at steps of timers it created there, each imaged at the alike step of
-- the elaborated subscription.
cold-order : ∀ {Γ A} (m : From A 0) {ρ : ℕ → All Tb.Listed Γ} (Ψ : Maps Γ) p p*
           → ∀ {Sp} → Aligned Ψ ρ Sp p p* → (lk : LinkedOn Ψ ρ Sp p p*) → ∀ S S* → Rest Ψ ρ (cold-tab m p p* {Sp} (linked-ticks {Ψ = Ψ} {ρ} lk) S S*)
cold-order m {ρ} Ψ p p* {Sp} al lk S S* = leaf-rest Ψ ρ [] (cold-tab m p p* tk S S*)
  (λ { N (_ , refl , x) _ _ → C.Tk.row (tk N) {N} x })
  (λ N ())
  (λ { N (_ , refl , x) (_ , refl , y) → C.Tk.tops (tk N) (proj₁ (C.in-ev {N} x)) (proj₁ (C.in-ev {N} y)) })
  (λ N → C.Tk.bds (tk N) N)
  al lk
  where
    module C = ColdTab m p p*
    tk : ∀ N ⦃ _ : OkAt Sp N ⦄ → tick p* ≡ tick p
    tk = linked-ticks {Ψ = Ψ} {ρ} lk
