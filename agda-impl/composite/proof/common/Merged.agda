{-# OPTIONS --safe --guardedness #-}

-- A `mergeMap`, SUBSCRIBED ANYWHERE, READ WHOLE: nothing is hidden in it.
-- Each row of the source, and each row of a lane, is a row of the merge
-- or lies one step above one, so up to a point where the merge has few
-- rows the source and every lane do.  And where all of them have ended,
-- so has the merge.
module composite.proof.common.Merged where

open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁺)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; _⊕_; root)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Den; DenEnv; _≺_; _≼_; Few; Truncate; Ended; LaneOf;
  enter; ⟦_⟧; module Joining; module Merge)
open import denotation.Laws using (inv-⟦⟧)
open import denotation.Laws.Count using (em)
open import denotation.Laws.Modulus using (≼-split; ≺→≼; ≼-refl; ≼-or-≻; ≺-≼-≺; ≼-trans)
open import denotation.Laws.Shows using (∈-stable; few-reach; few-down; k-shows; Step)
open import denotation.Laws.ShowsEv using (sk-⟦⟧)
open import denotation.Laws.ShowsJoin using (module Flat)
open import denotation.Laws.Lift using (step-≼)
open import denotation.Up using (up; up-⊕)
open import denotation.Laws.Worlds using (InvAt; Ok; Shows; Hots; GoodEnv; ok-step; ok-in; world-after)
open import denotation.Read using (Run; []; _∷_; Visible)
open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import sobs.proof.common.Layers using (at-func; seen-at; run-row; run-det; run-past-end)
open import library.Stamps using (Met)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.proof.common.Reading using (at-root; module Elsewhere)
open import composite.proof.common.Shifted using (Moved; module Image)

------------------------------------------------------------------------
-- What shows its hangs hides nothing below a point its rows reach

whole : ∀ {A} {U : EmissionSet A} {v} → Shows U → Few (Truncate U) v → Few U v
whole {U = U} {v} sh (ks , h) = ks , λ {k} x lt → ∈-stable λ ¬i →
  sh {v} (ks , λ y f l → h (y , few-reach f) l) λ fu → ¬i (h (x , few-reach (few-down {X = U} fu (≺→≼ {k} {v} lt))) lt)

reached : ∀ {A} {U : EmissionSet A} {v k e} → Few U v → k ≼ v → U k e → Truncate U k e
reached {U = U} fu le x = x , few-reach (few-down {X = U} fu le)

-- Few rows lie before a visible row shown.
few-visible : ∀ {X : Set} {t : EmissionSet X} {k e} → Truncate t k e → Visible e → Few t k
few-visible {e = out _} (_ , ks , h) _ = ks , λ x lt → h x lt tt
few-visible {e = end}   (_ , ks , h) _ = ks , λ x lt → h x lt tt
few-visible {e = skip}  _ ()
few-visible {e = pin _} _ ()

-- A part whose rows each stand, or lie one step below, a row of the whole
-- has few rows where the whole does.
few-part : ∀ {X Y : Set} {t : EmissionSet X} {u : EmissionSet Y} → (∀ {k e} → t k e → ¬ ¬ Σ Pos λ z → Σ (Ev Y) (u z) × Step k z) → ∀ {v} → Few u v → Few t v
few-part {u = u} row {v} (ks , h) = v ∷ up v ∷ ks ++ L.map up ks , λ x lt → ∈-stable λ ¬i → row x λ (z , (_ , y) , st) → ¬i (place st lt (≼-split {z} {v} (step-≼ st lt)) y)
  where
    place : ∀ {k z e′} → Step k z → k ≺ v → z ≺ v ⊎ z ≡ v → u z e′ → k ∈ v ∷ up v ∷ ks ++ L.map up ks
    place (inj₁ refl) _ (inj₁ lt) t = there (there (∈-++⁺ˡ (h t lt)))
    place {k} (inj₂ refl) _ (inj₁ lt) t = there (there (∈-++⁺ʳ ks (subst (_∈ L.map up ks) (up-⊕ k (ix 0)) (∈-map⁺ up (h t lt)))))
    place (inj₁ refl) _ (inj₂ eq) _ = here eq
    place {k} (inj₂ refl) _ (inj₂ eq) _ = there (here (trans (sym (up-⊕ k (ix 0))) (cong up eq)))

-- A value comes before the end.
val-end : ∀ {A H p} {t : EmissionSet A} {q c a} → InvAt H p t → t q (out a) → t c end → q ≺ c
val-end {q = q} {c} I x y with ≼-or-≻ c q
... | inj₂ lt = lt
... | inj₁ le with ≼-split {c} {q} le
...   | inj₁ lt with InvAt.quiet I y x lt
...     | _ , () , _
val-end I x y | inj₁ le | inj₂ refl with InvAt.func I x y
... | ()

------------------------------------------------------------------------
-- A completed program's values, listed

module _ {A} (s : Unbatched [] A) where

  Value : Pos → Set
  Value p = Σ Pos λ q → Σ A λ a → enter (⟦ plain s ⟧ []) p q (out a)

  private
    o = events s

    outs-of : ∀ rs → (∀ {q e} → (q , e) ∈ rs → o q e) → List (Value root)
    outs-of []                 h = []
    outs-of ((q , out a) ∷ rs) h = (q , a , h (here refl)) ∷ outs-of rs (λ i → h (there i))
    outs-of ((q , _) ∷ rs)     h = outs-of rs (λ i → h (there i))

    in-outs : ∀ rs (h : ∀ {q e} → (q , e) ∈ rs → o q e) {q a} → (q , out a) ∈ rs → Σ (Value root) λ v → v ∈ outs-of rs h × proj₁ v ≡ q
    in-outs ((q , out a) ∷ rs) h (here refl) = _ , here refl , refl
    in-outs ((q , out a) ∷ rs) h (there i)   = let (v , m , e) = in-outs rs (λ j → h (there j)) i in v , there m , e
    in-outs ((q , skip) ∷ rs)  h (there i)   = in-outs rs (λ j → h (there j)) i
    in-outs ((q , pin _) ∷ rs) h (there i)   = in-outs rs (λ j → h (there j)) i
    in-outs ((q , end) ∷ rs)   h (there i)   = in-outs rs (λ j → h (there j)) i

    all-in : ∀ {rs c} → Met o (rs ++ [ (c , end) ]) → ∀ {q a} → o q (out a) → (q , out a) ∈ rs
    all-in {rs} m {q} {a} x =
      let (rx , mx) = reach (plain s) (simulated (plain s)) [] (seen-at (plain s) x tt) tt tt in
      go rs m rx mx (run-det (λ y _ y′ _ → at-func (plain s) y y′) mx m)
      where
        go : ∀ rs {c c₀} → Run o c₀ (rs ++ [ (c , end) ]) → ∀ rx → Run o c₀ (rx ++ [ (q , out a) ])
           → Prefix _≡_ (rx ++ [ (q , out a) ]) (rs ++ [ (c , end) ]) ⊎ Prefix _≡_ (rs ++ [ (c , end) ]) (rx ++ [ (q , out a) ]) → (q , out a) ∈ rs
        go []       _ []       _ (inj₁ (() ∷ _))
        go []       _ []       _ (inj₂ (() ∷ _))
        go []       (_ ∷ _) (_ ∷ rx) ((((y , _) , _) , _) ∷ run) (inj₁ (refl ∷ _)) with rx | run-past-end y run
        ... | []    | ()
        ... | _ ∷ _ | ()
        go []       (_ ∷ _) (_ ∷ rx) ((((y , _) , _) , _) ∷ run) (inj₂ (refl ∷ _)) with rx | run-past-end y run
        ... | []    | ()
        ... | _ ∷ _ | ()
        go (_ ∷ _)  _ []       _ (inj₁ (refl ∷ _)) = here refl
        go (_ ∷ _)  _ []       _ (inj₂ (refl ∷ _)) = here refl
        go (_ ∷ rs) (_ ∷ m) (_ ∷ rx) (_ ∷ mx) (inj₁ (refl ∷ p)) = there (go rs m rx mx (inj₁ p))
        go (_ ∷ rs) (_ ∷ m) (_ ∷ rx) (_ ∷ mx) (inj₂ (refl ∷ p)) = there (go rs m rx mx (inj₂ p))

  -- Every value of a completed program, wherever it is subscribed.
  Covers : ∀ {p} → List (Value p) → Set
  Covers {p} vs = ∀ {q a} → enter (⟦ plain s ⟧ []) p q (out a) → Σ (Value p) λ v → v ∈ vs × proj₁ v ≡ q

  private
    module Moving {p} (to : ∀ {q a} → o q (out a) → Σ Pos λ q′ → Moved root p q q′ × enter (⟦ plain s ⟧ []) p q′ (out a))
                  (fro : ∀ {q a} → enter (⟦ plain s ⟧ []) p q (out a) → Σ Pos λ q₀ → Moved root p q₀ q × o q₀ (out a))
                  (rs : List (Pos × Ev A)) (rows : ∀ {q e} → (q , e) ∈ rs → o q e)
                  (all : ∀ {q a} → o q (out a) → (q , out a) ∈ rs) where
      move : Value root → Value p
      move (q , a , x) = proj₁ (to x) , a , proj₂ (proj₂ (to x))

      moved : ∀ v → Image.image root p (proj₁ v) ≡ proj₁ (move v)
      moved (_ , _ , x) = Image.image-of root p (proj₁ (proj₂ (to x)))

      vs : List (Value p)
      vs = L.map move (outs-of rs rows)

      covers : Covers vs
      covers {q} x = found (fro x)
        where
          found : (Σ Pos λ q₀ → Moved root p q₀ q × o q₀ (out _)) → Σ (Value p) λ v → v ∈ vs × proj₁ v ≡ q
          found (q₀ , mq , x₀) = from (in-outs rs rows (all x₀))
            where
              from : (Σ (Value root) λ v → v ∈ outs-of rs rows × proj₁ v ≡ q₀) → Σ (Value p) λ v → v ∈ vs × proj₁ v ≡ q
              from (v , i , e) = move v , ∈-map⁺ move i , trans (sym (moved v)) (trans (cong (Image.image root p) e) (Image.image-of root p mq))

  listed : ∀ {p} → Ok (λ _ → ⊥) p → ∀ {c} → enter (⟦ plain s ⟧ []) p c end → Σ (List (Value p)) Covers
  listed {p} ok {c} y = run (Elsewhere.from-there s at-root ok y tt)
    where
      over : ∀ {c₀} → (Σ _ λ rs → Met o (rs ++ [ (c₀ , end) ])) → Σ (List (Value p)) Covers
      over (rs , m) = M.vs , M.covers
        where module M = Moving (λ x → Elsewhere.to-there s at-root ok x tt) (λ x → Elsewhere.from-there s at-root ok x tt) rs (λ i → proj₁ (run-row m (∈-++⁺ˡ i))) (all-in m)

      run : (Σ Pos λ c₀ → Moved root p c₀ c × o c₀ end) → Σ (List (Value p)) Covers
      run (_ , _ , y₀) = over (reach (plain s) (simulated (plain s)) [] (seen-at (plain s) y₀ tt) tt tt)

------------------------------------------------------------------------
-- The merge, in any lawful environment

-- Anything but a value.
Quiet : ∀ {A : Set} → Ev A → Set
Quiet (out _) = ⊥
Quiet _       = ⊤

module Joined {Γ : List Set} {A B : Set} {ρ : DenEnv Γ} (g : GoodEnv ρ) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
              {p : Pos} (ok : Ok (Hots ρ) p) where

  F : A → Den B
  F a = ⟦ f a ⟧ ρ

  o : EmissionSet A
  o = enter (⟦ s ⟧ ρ) p

  module J = Merge F o
  open J using (JoinT; Done) public

  io : InvAt (Hots ρ) p o
  io = inv-⟦⟧ s ρ g p ok

  ok-lane : ∀ {q e} → o q e → Ok (Hots ρ) (q ⊕ [ ix 1 ])
  ok-lane {q} x = ok-step q (ok-in ok (InvAt.world io x) (InvAt.real io x))

  lane-inv : ∀ {q e} → o q e → ∀ a → InvAt (Hots ρ) (q ⊕ [ ix 1 ]) (enter (F a) (q ⊕ [ ix 1 ]))
  lane-inv x a = inv-⟦⟧ (f a) ρ g _ (ok-lane x)

  -- A lane's rows are past where it is subscribed.
  past : ∀ {q a k e} → o q (out a) → enter (F a) (q ⊕ [ ix 1 ]) k e → LaneOf F q a k e
  past {a = a} x y = y , world-after (InvAt.world (lane-inv x a) y) (InvAt.real (lane-inv x a) y)

  shows : Shows JoinT
  shows = k-shows λ n → Flat.sk-merge {n = n} (⟦ s ⟧ ρ) F (inv-⟦⟧ s ρ g) (λ a → inv-⟦⟧ (f a) ρ g) p ok
    (sk-⟦⟧ n s ρ g p ok) (λ a q okq → sk-⟦⟧ n (f a) ρ g q okq)

  outer-row : ∀ {k e} → o k e → ¬ ¬ Σ Pos λ z → Σ (Ev B) (JoinT z) × Step k z
  outer-row {e = out _} x ¬r = ¬r (_ , (_ , J.val x) , inj₂ refl)
  outer-row {e = skip}  x ¬r = ¬r (_ , (_ , J.step x) , inj₁ refl)
  outer-row {e = pin _} x ¬r = ¬r (_ , (_ , J.opin x) , inj₁ refl)
  outer-row {k} {e = end} x = em {P = Done k} (λ d ¬r → ¬r (_ , (_ , J.oend x d) , inj₁ refl)) (λ nd ¬r → ¬r (_ , (_ , J.opass x nd) , inj₁ refl))

  lane-row : ∀ {q a k e} → o q (out a) → LaneOf F q a k e → ¬ ¬ Σ (Ev B) (JoinT k)
  lane-row {e = out _} x l ¬r = ¬r (_ , J.lane x tt l (λ ()) tt)
  lane-row {e = skip}  x l ¬r = ¬r (_ , J.lane x tt l (λ ()) tt)
  lane-row {e = pin _} x l ¬r = ¬r (_ , J.lane x tt l (λ ()) tt)
  lane-row {k = k} {e = end} x l = em {P = Done k} (λ d ¬r → ¬r (_ , J.lend x tt l (λ ()) (λ ()) d)) (λ nd ¬r → ¬r (_ , J.lpass x tt l (λ ()) (λ ()) nd))

  -- A row of no value is shown where it stands.
  quiet-outer : ∀ {k e} → o k e → Quiet e → ¬ ¬ Σ (Ev B) λ e′ → JoinT k e′ × Quiet e′
  quiet-outer {e = skip}  x _ ¬r = ¬r (_ , J.step x , tt)
  quiet-outer {e = pin _} x _ ¬r = ¬r (_ , J.opin x , tt)
  quiet-outer {k} {e = end} x _ = em {P = Done k} (λ d ¬r → ¬r (_ , J.oend x d , tt)) (λ nd ¬r → ¬r (_ , J.opass x nd , tt))

  quiet-lane : ∀ {q a k e} → o q (out a) → LaneOf F q a k e → Quiet e → ¬ ¬ Σ (Ev B) λ e′ → JoinT k e′ × Quiet e′
  quiet-lane {e = skip}  x l _ ¬r = ¬r (_ , J.lane x tt l (λ ()) tt , tt)
  quiet-lane {e = pin _} x l _ ¬r = ¬r (_ , J.lane x tt l (λ ()) tt , tt)
  quiet-lane {k = k} {e = end} x l _ = em {P = Done k} (λ d ¬r → ¬r (_ , J.lend x tt l (λ ()) (λ ()) d , tt)) (λ nd ¬r → ¬r (_ , J.lpass x tt l (λ ()) (λ ()) nd , tt))

  -- Few rows of the merge: few of its source.
  few-outer : ∀ {v} → Few JoinT v → Few o v
  few-outer = few-part outer-row

  end-done : ∀ {c} → JoinT c end → Done c
  end-done (Joining.oend _ d)          = d
  end-done (Joining.lend _ _ _ _ _ d)  = d
  end-done (Joining.lane _ _ _ _ ())
  end-done (Joining.run _ ())
  end-done (Joining.rend () _ _)

module Merged {A B : Set} (f : A → Unbatched [] B) (s : Unbatched [] A) {p : Pos} (ok : Ok (λ _ → ⊥) p) where
  open Joined {ρ = []} (λ ()) (λ a → plain (f a)) (plain s) ok public

  -- The latest of the source's end `e₀` and the lanes' met so far.
  private
    record Top (e₀ c : Pos) (ws : List (Value s p)) : Set where
      field
        c* : Pos
        le : c* ≼ c
        ge : e₀ ≼ c*
        is : c* ≡ e₀ ⊎ Σ Pos λ q → Σ A λ a → o q (out a) × LaneOf F q a c* end
        by : ∀ {v} → v ∈ ws → Ended (LaneOf F (proj₁ v) (proj₁ (proj₂ v))) c*

    grow : ∀ {e₀ c q a ws} (x : o q (out a)) → Top e₀ c ws → Ended (LaneOf F q a) c → Top e₀ c ((q , a , x) ∷ ws)
    grow {e₀} {c} {q} {a} {ws} x t (c₁ , l , c₁c) = pick (≼-or-≻ c₁ (Top.c* t))
      where
        pick : c₁ ≼ Top.c* t ⊎ Top.c* t ≺ c₁ → Top e₀ c ((q , a , x) ∷ ws)
        pick (inj₁ le₁) = record { c* = Top.c* t ; le = Top.le t ; ge = Top.ge t ; is = Top.is t ; by = λ { (here refl) → c₁ , l , le₁ ; (there i) → Top.by t i } }
        pick (inj₂ lt)  = record { c* = c₁ ; le = c₁c ; ge = ≼-trans {e₀} {Top.c* t} {c₁} (Top.ge t) (≺→≼ {Top.c* t} {c₁} lt) ; is = inj₂ (q , a , x , l)
                                 ; by = λ { (here refl) → c₁ , l , ≼-refl {c₁} ; (there i) → later (Top.by t i) } }
          where
            later : ∀ {q a} → Ended (LaneOf F q a) (Top.c* t) → Ended (LaneOf F q a) c₁
            later (d , l′ , le′) = d , l′ , ≼-trans {d} {Top.c* t} {c₁} le′ (≺→≼ {Top.c* t} {c₁} lt)

    climb : ∀ {e₀ c} → e₀ ≼ c → (∀ {q a} → o q (out a) → Ended (LaneOf F q a) c) → ∀ ws → Top e₀ c ws
    climb {e₀} e₀c h []               = record { c* = e₀ ; le = e₀c ; ge = ≼-refl {e₀} ; is = inj₁ refl ; by = λ () }
    climb      e₀c h ((q , a , x) ∷ ws) = grow x (climb e₀c h ws) (h x)

    close : ∀ {e₀ c vs} → o e₀ end → Covers s vs → Top e₀ c vs → Ended JoinT c
    close {e₀} {c} {vs} y₀ cov t = c* , shown is , le
      where
        open Top t

        over : ∀ {q a} → o q (out a) → (Σ (Value s p) λ v → v ∈ vs × proj₁ v ≡ q) → Ended (LaneOf F q a) c*
        over {q} {a} x ((_ , a′ , x′) , i , refl) = as (InvAt.func io x x′)
          where
            as : out a ≡ out a′ → Ended (LaneOf F q a) c*
            as refl = by i

        done : Done c*
        done = (e₀ , y₀ , ge) , λ x _ _ _ → over x (cov x)

        shown : (c* ≡ e₀ ⊎ Σ Pos λ q → Σ A λ a → o q (out a) × LaneOf F q a c* end) → JoinT c* end
        shown (inj₁ eq)              = subst (λ z → JoinT z end) (sym eq) (J.oend y₀ (subst Done eq done))
        shown (inj₂ (_ , _ , x , l)) = J.lend x tt l (λ ()) (λ ()) done

  -- Where every part has ended, the last end is the merge's.
  finished : ∀ {c} → Done c → Ended JoinT c
  finished {c} ((e₀ , y₀ , e₀c) , h) = close y₀ (proj₂ (listed s ok y₀)) (climb {e₀} {c} e₀c (λ x → h x tt (early x) (λ ())) (proj₁ (listed s ok y₀)))
    where
      early : ∀ {q a} → o q (out a) → q ≺ c
      early {q} x = ≺-≼-≺ {q} {e₀} {c} (val-end io x y₀) e₀c
