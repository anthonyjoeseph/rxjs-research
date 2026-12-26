{-# OPTIONS --safe --guardedness #-}

-- A STREAM SHOWING ITS PROGRAM'S ROWS IS IDLE LIKE IT, UP TO ITS CUT
-- (`Thin.idle`).  Every visible row of the stream is the program's, or a
-- value moving no route at a place the program holds nothing; the program
-- has few rows wherever the stream does, and its values are, classically,
-- the stream's.  A run met of the stream, thinned of its silent
-- values, is then a run of the program with the same count.
--
-- Past the program's end the program waits on nothing, so a reader there
-- reads the program's count at that end, which names its instant: a
-- reader past the end with few rows before it, no cut before it and the
-- stream's own end not before it is in that instant.
module simultaneous.IdleThin where

open import Data.Bool using (Bool)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (nothing; just)
open import Data.Nat using (ℕ; suc) renaming (_≟_ to _≟ⁿ_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Relation.Nullary.Decidable using (decidable-stable; _⊎-dec_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
import Relation.Nullary
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; instant; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Ev; out; skip; end; pin; Few; _≺_; _≼_)
open import denotation.Read using (Run; []; _∷_; Visible; After; cursor)
open import denotation.Laws.Modulus using (≺-trans; ≺→≼; ≺-≼-≺; ≼-or-≻; ≼-split)
open import denotation.Laws.Worlds using (InvAt)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Relations using (Met; values)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (Idle; cnt; nameOf; nm; Carried; c-stop)
open import simultaneous.Readings using (rootOf)
open import simultaneous.InstEmit using (instEmit; mark; stop; begin)
open import simultaneous.Counts using (Counts; Shuts; shuts-carried)
open import simultaneous.LiveRuns using (pre-noend)
open import simultaneous.HeldTo using (Unfailed; IdleTo)
open import simultaneous.Layers using (after-≺; Last; last-met; run-row)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; count)

-- The thinning relation, over the kept relation alone: a `Thin` type
-- names no other parameter of the run's laws, so two spellings of those
-- laws never meet in its indices.
module Thinned {X : Set} (u : EmissionSet (IE X)) where
  Row : Set
  Row = Pos × Ev (IE X)

  -- A run's rows, its silent values dropped.
  data Thin : List Row → List Row → Set where
    []  : Thin [] []
    kp  : ∀ {q e rs rs′} → u q e → Thin rs rs′ → Thin ((q , e) ∷ rs) ((q , e) ∷ rs′)
    dp  : ∀ {q v rs rs′} → (∀ r → count r v ≡ r) → (∀ {e′} → u q e′ → ⊥) → Thin rs rs′ → Thin ((q , out v) ∷ rs) rs′

  -- A thinned run's rows are the run's.
  thin-∈ : ∀ {rs rs′} → Thin rs rs′ → ∀ {r} → r ∈ rs′ → r ∈ rs
  thin-∈ (kp _ _)    (here refl) = here refl
  thin-∈ (kp _ th)   (there i)   = there (thin-∈ th i)
  thin-∈ (dp _ _ th) i           = there (thin-∈ th i)

module Thin {X : Set} (keep : IE X → Bool) (t u : EmissionSet (IE X)) {H : Pos → Set} {q₁ : Pos} (It : InvAt H q₁ t)
            (proper-vis : ∀ {c y e} → u c end → u y e → Visible e → y ≼ c) (iu : Idle u)
            (vis : ∀ {q v} → t q (out v) → u q (out v) ⊎ ((∀ r → count r v ≡ r) × (∀ {e′} → u q e′ → ⊥)))
            (few-to : ∀ {w} → Few t w → ¬ ¬ Few u w) (u-few : ∀ {q e} → u q e → Visible e → Few u q)
            (lift-vis : ∀ {q v} → u q (out v) → ¬ ¬ t q (out v))
            (late : ∀ {c} → u c end → ∀ {w} → c ≺ w → Few t w → Unfailed keep t w → (∀ {c′} → t c′ end → w ≼ c′) → ¬ ¬ (instant w ≡ instant c)) where

  open Thinned {X} u public

  opaque
    thin : ∀ {c rs} → Run t c rs → (∀ {k} → (k , end) ∈ rs → ⊥) → Σ (List Row) (Thin rs)
    thin [] _ = [] , []
    thin {rs = (q , out v) ∷ _} ((((x , _) , _) , _) ∷ r) ne with vis x | thin r (λ i → ne (there i))
    ... | inj₁ y          | rs′ , th = (q , out v) ∷ rs′ , kp y th
    ... | inj₂ (mu , nu) | rs′ , th = rs′ , dp mu nu th
    thin {rs = (_ , end) ∷ _}   _ ne = ⊥-elim (ne (here refl))
    thin {rs = (_ , skip) ∷ _}  ((_ , () , _) ∷ _) _
    thin {rs = (_ , pin _) ∷ _} ((_ , () , _) ∷ _) _

  opaque
    fold : ∀ {rs rs′} → Thin rs rs′ → ∀ r → L.foldl count r (values rs) ≡ L.foldl count r (values rs′)
    fold []                     r = refl
    fold (kp {e = out v} _ th)  r = fold th (count r v)
    fold (kp {e = skip} _ th)   r = fold th r
    fold (kp {e = pin _} _ th)  r = fold th r
    fold (kp {e = end} _ th)    r = fold th r
    fold (dp {rs = rs} mu _ th) r = trans (cong (λ z → L.foldl count z (values rs)) (mu r)) (fold th r)

  opaque
    ends : ∀ {rs rs′} → Thin rs rs′ → ∀ {c} → (c , end) ∈ rs′ → (c , end) ∈ rs
    ends (kp _ th)   (here refl) = here refl
    ends (kp _ th)   (there i)   = there (ends th i)
    ends (dp _ _ th) i           = there (ends th i)

  -- READ ALONG A RUN: the thinned rows are a run of the program, and past
  -- the stream's cursor is past the program's, and a row of the program's
  -- but its end past its cursor is past the stream's.
  opaque
    run : ∀ {c c′ rs rs′} → Run t c rs → Thin rs rs′
        → (∀ {y} → After c y → After c′ y) → (∀ {k v} → u k (out v) → After c′ k → After c k)
        → Run u c′ rs′ × (∀ {y} → After (cursor c rs) y → After (cursor c′ rs′) y)
                       × (∀ {k v} → u k (out v) → After (cursor c′ rs′) k → After (cursor c rs) k)
    run [] [] i2 i1 = [] , i2 , i1
    run {c} {c′} ((((x , _) , _) , vi , ac , lst) ∷ r) (kp {q} y th) i2 i1 =
      let (r′ , j2 , j1) = run r th (λ a → a) (λ _ a → a)
      in (((y , λ ce → proper-vis ce y vi) , u-few y vi) , vi , i2 ac , lu) ∷ r′ , j2 , j1
      where
        lu : ∀ {k e′} → u k e′ → Visible e′ → After c′ k → q ≼ k
        lu {e′ = out _} uk vk ak = λ kq → lift-vis uk λ tk → lst tk vk (i1 uk ak) kq
        lu {e′ = end}   uk _  _  = proper-vis uk y vi
        lu {e′ = skip}  _  () _
        lu {e′ = pin _} _  () _
    run {c} {c′} ((((x , _) , _) , vi , ac , lst) ∷ r) (dp {q} _ nu th) i2 i1 = run r th i2′ i1′
      where
        i2′ : ∀ {y} → q ≺ y → After c′ y
        i2′ qy = after-≺ c′ (i2 ac) qy

        i1′ : ∀ {k v} → u k (out v) → After c′ k → q ≺ k
        i1′ {k} uk ak with ≼-split {q} {k} (λ kq → lift-vis uk λ tk → lst tk tt (i1 uk ak) kq)
        ... | inj₁ lt   = lt
        ... | inj₂ refl = ⊥-elim (nu uk)

  -- A kept row last among a run's rows is last among its thinning's.
  opaque
    snoc : ∀ r₁ {y v rs′} → Thin (r₁ ++ [ (y , out v) ]) rs′ → u y (out v)
         → Σ (List Row) λ r₁′ → rs′ ≡ r₁′ ++ [ (y , out v) ] × Thin r₁ r₁′
    snoc []       (kp _ [])     _  = [] , refl , []
    snoc []       (dp _ nu _)   uy = ⊥-elim (nu uy)
    snoc (_ ∷ r₁) (kp x th)     uy with snoc r₁ th uy
    ... | r₁′ , refl , th′ = _ ∷ r₁′ , refl , kp x th′
    snoc (_ ∷ r₁) (dp mu nu th) uy with snoc r₁ th uy
    ... | r₁′ , refl , th′ = r₁′ , refl , dp mu nu th′

  -- A thinning of a split run splits.
  opaque
    split : ∀ r₁ {r₂ rs′} → Thin (r₁ ++ r₂) rs′ → Σ (List Row) λ r₁′ → Σ (List Row) λ r₂′ → rs′ ≡ r₁′ ++ r₂′ × Thin r₁ r₁′
    split []       th            = [] , _ , refl , []
    split (_ ∷ r₁) (kp x th)     with split r₁ th
    ... | r₁′ , r₂′ , refl , th₁ = _ ∷ r₁′ , r₂′ , refl , kp x th₁
    split (_ ∷ r₁) (dp mu nu th) with split r₁ th
    ... | r₁′ , r₂′ , refl , th₁ = r₁′ , r₂′ , refl , dp mu nu th₁

  -- A row the program holds survives the thinning.
  opaque
    kept : ∀ {rs rs′} → Thin rs rs′ → ∀ {q v} → (q , out v) ∈ rs → u q (out v) → (q , out v) ∈ rs′
    kept (kp _ th)   (here refl) _  = here refl
    kept (kp _ th)   (there i)   uq = there (kept th i uq)
    kept (dp _ nu _) (here refl) uq = ⊥-elim (nu uq)
    kept (dp _ _ th) (there i)   uq = kept th i uq

  -- A begin moves a route, so the program holds it.
  moves : ∀ m n → count (m , 0) (instEmit {A = X} (mark begin) n) ≡ (m , 0) → ⊥
  moves m n with n ≟ᵖ m
  ... | Relation.Nullary.yes _ = λ ()
  ... | Relation.Nullary.no _  = λ ()

  -- A begin moves a route, so the thinned run keeps it.
  opaque
    begun : ∀ {q n} → t q (out (instEmit (mark begin) n)) → u q (out (instEmit (mark begin) n))
    begun {n = n} x = [ (λ y → y) , (λ p → ⊥-elim (moves n n (proj₁ p (n , 0)))) ]′ (vis x)

  -- A RUN MET UP TO A ROW THE PROGRAM HOLDS is the program's, its silent
  -- values dropped, so it counts what the program's run counts.
  opaque
    counts : ∀ {Y Z} → (∀ {q v} → t q (out v) → Carried (out v) → u q (out v)) → Counts u Y Z → Counts t Y Z
    counts {Y} {Z} kc C = record { cov = cov ; stp = stp ; sht = sht }
      where
        moved : ∀ r₁ {y v} → Met t (r₁ ++ [ (y , out v) ]) → Carried (out v)
              → Σ (List Row) λ r₁′ → Met u (r₁′ ++ [ (y , out v) ]) × cnt r₁ ≡ cnt r₁′ × Thin r₁ r₁′
        moved r₁ {y} {v} m c with thin m ne | kc (proj₁ (run-row m (∈-++⁺ʳ r₁ (here refl)))) c
          where
            ne : ∀ {k} → (k , end) ∈ r₁ ++ [ (y , out v) ] → ⊥
            ne i with ∈-++⁻ r₁ i
            ... | inj₁ i₁ = pre-noend r₁ m i₁
            ... | inj₂ (here ())
            ... | inj₂ (there ())
        ... | rs′ , th | uy with snoc r₁ th uy
        ...   | r₁′ , refl , th₁ = r₁′ , proj₁ (run m th (λ a → a) (λ _ a → a)) , fold th₁ r₀ , th₁

        cov : ∀ r₁ {y v} → Met t (r₁ ++ [ (y , out v) ]) → Carried (out v) → ¬ Y y → Σ ℕ λ k → cnt r₁ ≡ (nameOf y , suc k)
        cov r₁ m c nx with moved r₁ m c
        ... | r₁′ , m′ , e , _ with Counts.cov C r₁′ m′ c nx
        ...   | k , e′ = k , trans e e′

        stp : ∀ r₁ {y n} → Met t (r₁ ++ [ (y , out (instEmit (mark stop) n)) ]) → Σ ℕ λ k → proj₂ (cnt r₁) ≡ suc k
        stp r₁ m with moved r₁ m c-stop
        ... | r₁′ , m′ , e , _ = subst (λ r → Σ ℕ λ k → proj₂ r ≡ suc k) (sym e) (Counts.stp C r₁′ m′)

        sht : ∀ r₁ r₂ {y v} → Met t ((r₁ ++ r₂) ++ [ (y , out v) ]) → Shuts v → proj₂ (cnt r₁) ≡ 0
            → ∀ {q} → (q , out (instEmit (mark begin) (proj₁ (cnt r₁)))) ∈ r₁ → rootOf y ≡ rootOf q → ¬ Z y → ⊥
        sht r₁ r₂ m sv z {q} bq iq nx with moved (r₁ ++ r₂) m (shuts-carried sv)
        ... | _ , m′ , _ , th₁₂ with split r₁ th₁₂
        ...   | r₁′ , r₂′ , refl , th₁ =
          Counts.sht C r₁′ r₂′ m′ sv (trans (cong proj₂ (sym (fold th₁ r₀))) z)
            (subst (λ n → (q , out (instEmit (mark begin) n)) ∈ r₁′) (cong proj₁ (fold th₁ r₀))
              (kept th₁ bq (begun (proj₁ (run-row m (∈-++⁺ˡ (∈-++⁺ˡ bq)))))))
            iq nx

  Goal : List Row → Pos → Set
  Goal rs w = proj₂ (cnt rs) ≡ 0 ⊎ proj₁ (cnt rs) ≡ nameOf w

  module Main {rs rs′} (mt : Met t rs) (th : Thin rs rs′) (ne : ∀ {c} → (c , end) ∈ rs → ⊥) {w : Pos} (unf : Unfailed keep t w)
              (fw : Few t w) (aw : After (cursor nothing rs) w) (lw : ∀ {y e} → t y e → Visible e → After (cursor nothing rs) y → w ≼ y)
              (ng : Goal rs w → ⊥) where

    R : Run u nothing rs′ × (∀ {y} → After (cursor nothing rs) y → After (cursor nothing rs′) y)
                          × (∀ {k v} → u k (out v) → After (cursor nothing rs′) k → After (cursor nothing rs) k)
    R = run {nothing} {nothing} mt th (λ _ → tt) (λ _ _ → tt)

    mu : Met u rs′
    mu = proj₁ R

    j1 : ∀ {k v} → u k (out v) → After (cursor nothing rs′) k → After (cursor nothing rs) k
    j1 = proj₂ (proj₂ R)

    ne′ : ∀ {c} → (c , end) ∈ rs′ → ⊥
    ne′ i = ne (ends th i)

    E : cnt rs ≡ cnt rs′
    E = fold th r₀

    back : ∀ {z} → Goal rs′ z → nameOf z ≡ nameOf w → Goal rs w
    back (inj₁ e) _  = inj₁ (trans (cong proj₂ E) e)
    back (inj₂ e) nz = inj₂ (trans (cong proj₁ E) (trans e nz))

    -- Past the program's end: its count there, of its instant.
    from-late : ∀ {c} → u c end → c ≺ w → After (cursor nothing rs′) c → instant w ≡ instant c → ⊥
    from-late {c} uc cw ac ic =
      few-to (proj₁ fw , λ {k} x lt → proj₂ fw x (≺-trans {k} {c} {w} lt cw)) λ fu →
      ng (back {c} (iu mu ne′ fu ac lc) (cong (λ j → nm (j ∙ [])) (sym ic)))
      where
        lc : ∀ {y e} → u y e → Visible e → After (cursor nothing rs′) y → c ≼ y
        lc {y} {e = out _} uy vy ay = λ yc → lift-vis uy λ ty → ≺→≼ {c} {y} (≺-≼-≺ {c} {w} {y} cw (lw ty vy (j1 uy ay))) yc
        lc {e = end}   uy _  _  = proper-vis uy uc tt
        lc {e = skip}  _  () _
        lc {e = pin _} _  () _

    -- The stream's end lies past the run's cursor: nothing but a pin follows it.
    tend : ∀ {c′} → t c′ end → w ≼ c′
    tend {c′} tc = lw tc tt (aft (cursor nothing rs) (last-met mt))
      where
        aft : ∀ c → Last t c rs → After c c′
        aft nothing  _ = tt
        aft (just y) (e , i , ty , vy) with ≼-or-≻ c′ y
        ... | inj₂ yc = yc
        ... | inj₁ cy with ≼-split {c′} {y} cy
        ...   | inj₁ lt with InvAt.quiet It tc ty lt
        ...     | _ , refl , _ = ⊥-elim vy
        aft (just y) (e , i , ty , vy) | inj₁ cy | inj₂ refl with InvAt.func It tc ty
        ... | refl = ⊥-elim (ne i)

    lu : ∀ {y e} → u y e → Visible e → After (cursor nothing rs′) y → w ≼ y
    lu {e = out _} uy vy ay = λ yw → lift-vis uy λ ty → lw ty vy (j1 uy ay) yw
    lu {y} {e = end} uy _ ay with ≼-or-≻ w y
    ... | inj₁ le = le
    ... | inj₂ yw = ⊥-elim (late uy yw fw unf tend λ ic → from-late uy yw ay ic)
    lu {e = skip}  _  () _
    lu {e = pin _} _  () _

    absurd : ⊥
    absurd = few-to fw λ fu → ng (back {w} (iu mu ne′ fu (proj₁ (proj₂ R) aw) lu) refl)

  opaque
    idle : IdleTo keep t
    idle {rs} mt ne {w} unf fw aw lw with thin mt ne
    ... | rs′ , th = decidable-stable ((proj₂ (cnt rs) ≟ⁿ 0) ⊎-dec (proj₁ (cnt rs) ≟ᵖ nameOf w)) λ ng → Main.absurd mt th ne unf fw aw lw ng
