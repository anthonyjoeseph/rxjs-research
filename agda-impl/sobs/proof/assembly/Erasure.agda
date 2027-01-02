{-# OPTIONS --safe --guardedness #-}

-- THE ERASURE, READ OFF THE VALUES IN ORDER.  A met run's values are a
-- stream's first values in order (`Enumerate`), each before every end;
-- past an ended run no value is left.  Wherever finitely many rows
-- precede and they are listed, a visible row before every end is met at
-- the end of a run (`sobs.proof.assembly.Reaching`).
--
-- So the elaborated run and the plain one are matched value by value:
-- each side's last value has a counterpart of the same index on the
-- other, met at the end of a run there, and two runs whose values run to
-- the same index carry the same values with the same stamps, their last
-- instants over together.  An ended run is matched by the other side's
-- end: each side's values, all of them, have counterparts on the other.
-- What is left is a fact of rows, not runs.
module sobs.proof.assembly.Erasure where

open import Data.List using (List; []; _∷_; _++_; [_]; length)
import Data.List as L
open import Data.List.Properties using (length-++; map-++; ++-identityʳ)
open import Data.List.Relation.Unary.Any using (here)
open import Data.List.Relation.Unary.All using ([])
import Data.List.Relation.Unary.Any.Properties as AnyP
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (_≤_; _+_; z≤n)
open import Data.Nat.Properties using (+-comm; ≤-antisym; suc-injective)
open import Data.Bool using (true; false)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import denotation.Position using (Pos; root)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; module Values; ⟦_⟧)
open import denotation.Read using ([]; _∷_)
open import denotation.Laws.Nth using (module Nths)
open import sobs.implementation.InstEmit using (valuesOf; IE)
open import library.Programs using (Kind; Unbatched; plain; events)
open import sobs.implementation.SObs using (module Elaborate)
open import library.Stamps using (Met; ranked; Rank; values; stampedᴰ; carried; Over; Closes; Settled; Settles; Ends)
open import sobs.implementation.Operators using (core)
open import sobs.proof.Relations using (vals; stampedᴮ; Erases; elaborated)
open import library.InstantRanks using (unrank; ranks-e; instant-rank)
open import sobs.proof.assembly.Reaching using (ranks-x)
open import library.EnterFew using (enter-few)
open import library.CutLimit using (listed)
open import denotation.Laws using (inv-⟦⟧)
open import denotation.Laws.Worlds using (module InvAt)
open import library.Layers using (at-func; run-tail; ends-last; snoc-view)
open import library.Project using (run-prefix)
open import library.Attribution using (Live; Single; V; vrow)
open import library.MetAtEnd using (module Reaching; visible-unpinned)
open import library.TowardRows using (VE)
open import sobs.proof.assembly.Approximants using (VX; single-values; erase-x; erase-e; erase-rank; erase-over; erase-left; erase-end)
open import library.Enumerate using (picks; picks-++; Enum; []; _∷_; enum-snoc; module Enumerate; SEnum; carried-enum;
  carried-length; pairs; outs-picks)

open Elaborate {C = Timeline} ending using (elaborate)
open Values using (Nth; Next; first; next)
open Equivalence using (to; from)

vals-picks : ∀ {A : Set} (rs : List (Pos × Ev (IE A))) → vals rs ≡ L.map proj₂ (picks valuesOf rs)
vals-picks []                 = refl
vals-picks ((q , out x) ∷ rs) =
  trans (cong₂ _++_ (sym (pairs q (valuesOf x))) (vals-picks rs))
    (sym (map-++ proj₂ (L.map (q ,_) (valuesOf x)) (picks valuesOf rs)))
vals-picks ((q , skip) ∷ rs)  = vals-picks rs
vals-picks ((q , end) ∷ rs)   = vals-picks rs
vals-picks ((q , pin _) ∷ rs) = vals-picks rs

-- The last values of two runs, of one index.
data LastRel {k : Kind} {A : Set} (o : Unbatched k [] A) : Maybe Pos → Maybe Pos → Set where
  none : LastRel o nothing nothing
  both : ∀ {j k k′ a b} → Nth (VX o) j k a → Live (elaborated o) k → Nth (VE o) j k′ b → Live (events o) k′ → LastRel o (just k) (just k′)

module Erasing {k : Kind} {A : Set} (o : Unbatched k [] A) where
  private
    X = elaborated o
    E = events o

    funcX : ∀ {y e e′} → X y e → X y e′ → e ≡ e′
    funcX = InvAt.func (inv-⟦⟧ (elaborate (plain o)) [] (λ ()) core (tt , λ ()))

    funcE : ∀ {y e e′} → E y e → E y e′ → e ≡ e′
    funcE = at-func (plain o)

    svE : Single {A} [_]
    svE x = inj₂ (x , refl)

    module EX = Enumerate {IE A} {A} {valuesOf} single-values {X} funcX
    module EE = Enumerate {A} {A} {[_]} svE {E} funcE
    module RX = Reaching {IE A} {X} funcX (λ {q} {e} r v → enter-few (⟦ elaborate (plain o) ⟧ []) core {q} {e} r (visible-unpinned v)) (λ {q} → listed (elaborate (plain o)) core (tt , λ ()) {q})
    module RE = Reaching {A} {E} funcE (λ {q} {e} r v → enter-few (⟦ plain o ⟧ []) root {q} {e} r (visible-unpinned v)) (λ {q} → listed (plain o) root (tt , λ ()) {q})
    module NX = Nths (VX o)
    module NE = Nths (VE o)

    -- One index, one plain value.
    same-val : ∀ {i q a b} → Nth (VE o) i q a → Nth (VE o) i q b → a ≡ b
    same-val n₁ n₂ with NE.nth-val n₁ | NE.nth-val n₂
    ... | vrow r₁ refl | vrow r₂ refl with funcE r₁ r₂
    ... | refl = refl

    -- The heads of two runs' values of one index.
    head-eq : ∀ {i q q′ n n′ a b} → Nth (VX o) i q a → Live X q → Rank X q n → Nth (VE o) i q′ b → Live E q′ → Rank E q′ n′
            → (n , a) ≡ (n′ , b)
    head-eq nx lx rx ne le re with erase-x o nx lx
    ... | k′ , ne′ , _ with NE.nth-fun ne′ ne
    ...   | refl = cong₂ _,_ (instant-rank (erase-rank o nx lx ne le rx) re refl) (same-val ne′ ne)

    -- Two runs' values to one index: one stamped list, the last values of one index.
    lined : ∀ {i L L′} → SEnum valuesOf X i L → SEnum [_] E i L′ → length L ≡ length L′
         → L.map proj₂ L ≡ L.map proj₂ L′ × LastRel o (L.last (L.map proj₁ L)) (L.last (L.map proj₁ L′))
    lined [] [] _ = refl , none
    lined ((nx , lx , rx) ∷ []) ((ne , le , re) ∷ []) _ = cong (_∷ []) (head-eq nx lx rx ne le re) , both nx lx ne le
    lined ((nx , lx , rx) ∷ sx@(_ ∷ _)) ((ne , le , re) ∷ se@(_ ∷ _)) len with lined sx se (suc-injective len)
    ... | eq , lr = cong₂ _∷_ (head-eq nx lx rx ne le re) eq , lr
    lined (_ ∷ []) (_ ∷ _ ∷ _) ()
    lined (_ ∷ _ ∷ _) (_ ∷ []) ()

    -- Two runs' values to one index, unstamped.
    vmatch : ∀ {i xs ys} → Enum valuesOf X i xs → Enum [_] E i ys → length xs ≡ length ys → L.map proj₂ xs ≡ L.map proj₂ ys
    vmatch [] [] _ = refl
    vmatch ((nx , lx) ∷ ex) ((ne , le) ∷ ee) len with erase-x o nx lx
    ... | k′ , ne′ , _ with NE.nth-fun ne′ ne
    ...   | refl = cong₂ _∷_ (same-val ne′ ne) (vmatch ex ee (suc-injective len))

    settled-x : ∀ {l l′} → LastRel o l l′ → Settled valuesOf X l → Settled [_] E l′
    settled-x none               _  = tt
    settled-x (both nx lx ne le) lf = erase-left o nx lx ne le lf

    over-e : ∀ {l l′} → LastRel o l l′ → Over [_] E l′ → Over valuesOf X l
    over-e none               _  = tt
    over-e (both nx lx ne le) ov = from (erase-over o nx lx ne le) ov

    settles-x : ∀ ov {rx rs′} → LastRel o (L.last (L.map proj₁ (carried valuesOf rx))) (L.last (L.map proj₁ (carried [_] rs′)))
              → Settles valuesOf X rx ov → Settles [_] E rs′ ov
    settles-x false _  _ = tt
    settles-x true  lr c = settled-x lr c

    closes-e : ∀ ov {rx rs′} → LastRel o (L.last (L.map proj₁ (carried valuesOf rx))) (L.last (L.map proj₁ (carried [_] rs′)))
             → Closes [_] E rs′ ov → Closes valuesOf X rx ov
    closes-e false _  _ = tt
    closes-e true  lr c = over-e lr c

    -- A plain value, as a row.
    e-row : ∀ {k a} → VE o k (out a) → E k (out a)
    e-row (vrow r refl) = r

    -- The last value of a run, reached on the other side: a ranked run
    -- there whose values run to the same index.
    to-e : ∀ xs {k a} → Enum valuesOf X 0 (xs ++ [ (k , a) ])
         → Σ _ λ rs′ → Met (ranked E) rs′ × length (picks [_] (unrank rs′)) ≡ length (xs ++ [ (k , a) ])
    to-e xs {k} {a} en =
      let nx , lx = enum-snoc xs en
          k′ , ne , le = erase-x o nx lx
          rs₀ , mE = RE.reach (e-row (NE.nth-val ne)) le tt
          rs′ , mr′ , eq = proj₁ (ranks-e o) mE
          en′ : Enum [_] E 0 (picks [_] rs₀ ++ [ (k′ , a) ])
          en′ = subst (Enum [_] E 0) (picks-++ [_] rs₀ [ (k′ , out a) ]) (proj₁ (EE.run-enum mE))
          idx : length (picks [_] rs₀) ≡ length xs
          idx = NE.nth-inj (proj₁ (enum-snoc (picks [_] rs₀) en′)) ne
      in rs′ , mr′ ,
      trans (cong (λ r → length (picks [_] r)) eq)
        (trans (cong length (picks-++ [_] rs₀ [ (k′ , out a) ]))
          (trans (length-++ (picks [_] rs₀)) (trans (cong (_+ 1) idx) (sym (length-++ xs)))))

    to-x : ∀ ys {k′ a} → Enum [_] E 0 (ys ++ [ (k′ , a) ])
         → Σ _ λ rx → Met (ranked X) rx × length (picks valuesOf (unrank rx)) ≡ length (ys ++ [ (k′ , a) ])
    to-x ys {k′} {a} en =
      let ne , le = enum-snoc ys en
          k , nx , lx = erase-e o ne le
      in fin nx lx (NX.nth-val nx)
      where
        fin : ∀ {k} → Nth (VX o) (0 + length ys) k a → Live X k → V valuesOf X k (out a)
            → Σ _ λ rx → Met (ranked X) rx × length (picks valuesOf (unrank rx)) ≡ length (ys ++ [ (k′ , a) ])
        fin {k} nx lx (vrow {x = x} r fx) =
          let rs₀ , mX = RX.reach r lx tt
              rx , mr , eq = proj₁ (ranks-x o) mX
              tail : picks valuesOf [ (k , out x) ] ≡ [ (k , a) ]
              tail = trans (++-identityʳ (L.map (k ,_) (valuesOf x))) (cong (L.map (k ,_)) fx)
              en′ : Enum valuesOf X 0 (picks valuesOf rs₀ ++ [ (k , a) ])
              en′ = subst (Enum valuesOf X 0) (trans (picks-++ valuesOf rs₀ [ (k , out x) ]) (cong (picks valuesOf rs₀ ++_) tail))
                      (proj₁ (EX.run-enum mX))
              idx : length (picks valuesOf rs₀) ≡ length ys
              idx = NX.nth-inj (proj₁ (enum-snoc (picks valuesOf rs₀) en′)) nx
          in rx , mr ,
          trans (cong (λ r → length (picks valuesOf r)) eq)
            (trans (cong length (trans (picks-++ valuesOf rs₀ [ (k , out x) ]) (cong (picks valuesOf rs₀ ++_) tail)))
              (trans (length-++ (picks valuesOf rs₀)) (trans (cong (_+ 1) idx) (sym (length-++ ys)))))

  dir₁ : ∀ {rx ov} → Met (ranked X) rx → Settles valuesOf X rx ov
       → Σ _ λ rs′ → Met (ranked E) rs′ × Settles [_] E rs′ ov × stampedᴮ rx ≡ stampedᴰ rs′
  dir₁ {rx} {ov} mr cl = finish (snoc-view (picks valuesOf (unrank rx)))
    where
      ex : Enum valuesOf X 0 (picks valuesOf (unrank rx))
      ex = proj₁ (EX.run-enum {unrank rx} (proj₂ (ranks-x o) {rx} mr))

      sx : SEnum valuesOf X 0 (carried valuesOf rx)
      sx = carried-enum single-values {t = X} {nothing} {rx} {0} mr ex

      matched : ∀ {rs′} → Met (ranked E) rs′ → length (carried valuesOf rx) ≡ length (carried [_] rs′)
              → Σ _ λ rs″ → Met (ranked E) rs″ × Settles [_] E rs″ ov × stampedᴮ rx ≡ stampedᴰ rs″
      matched {rs′} mr′ len =
        rs′ , mr′ , settles-x ov {rx} {rs′} (proj₂ (lined sx se len)) cl , proj₁ (lined sx se len)
        where
          se : SEnum [_] E 0 (carried [_] rs′)
          se = carried-enum svE {t = E} {nothing} {rs′} {0} mr′ (proj₁ (EE.run-enum {unrank rs′} (proj₂ (ranks-e o) {rs′} mr′)))

      finish : picks valuesOf (unrank rx) ≡ [] ⊎ Σ _ (λ xs → Σ _ λ p → picks valuesOf (unrank rx) ≡ xs ++ [ p ])
             → Σ _ λ rs′ → Met (ranked E) rs′ × Settles [_] E rs′ ov × stampedᴮ rx ≡ stampedᴰ rs′
      finish (inj₁ e₀) = matched {[]} [] (trans (carried-length valuesOf rx) (cong length e₀))
      finish (inj₂ (xs , (k , a) , e₁)) = use e₁ (to-e xs (subst (Enum valuesOf X 0) e₁ ex))
        where
          use : ∀ {ps} → picks valuesOf (unrank rx) ≡ ps → (Σ _ λ rs′ → Met (ranked E) rs′ × length (picks [_] (unrank rs′)) ≡ length ps)
              → Σ _ λ rs′ → Met (ranked E) rs′ × Settles [_] E rs′ ov × stampedᴮ rx ≡ stampedᴰ rs′
          use e (rs′ , mr′ , len) =
            matched mr′ (trans (carried-length valuesOf rx) (trans (cong length e) (trans (sym len) (sym (carried-length [_] rs′)))))

  dir₂ : ∀ {rs′ ov} → Met (ranked E) rs′ → Closes [_] E rs′ ov
       → Σ _ λ rx → Met (ranked X) rx × Closes valuesOf X rx ov × stampedᴰ rs′ ≡ stampedᴮ rx
  dir₂ {rs′} {ov} mr′ cl = finish (snoc-view (picks [_] (unrank rs′)))
    where
      ee : Enum [_] E 0 (picks [_] (unrank rs′))
      ee = proj₁ (EE.run-enum {unrank rs′} (proj₂ (ranks-e o) {rs′} mr′))

      se : SEnum [_] E 0 (carried [_] rs′)
      se = carried-enum svE {t = E} {nothing} {rs′} {0} mr′ ee

      matched : ∀ {rx} → Met (ranked X) rx → length (carried valuesOf rx) ≡ length (carried [_] rs′)
              → Σ _ λ rx′ → Met (ranked X) rx′ × Closes valuesOf X rx′ ov × stampedᴰ rs′ ≡ stampedᴮ rx′
      matched {rx} mr len =
        rx , mr , closes-e ov {rx} {rs′} (proj₂ (lined sx se len)) cl , sym (proj₁ (lined sx se len))
        where
          sx : SEnum valuesOf X 0 (carried valuesOf rx)
          sx = carried-enum single-values {t = X} {nothing} {rx} {0} mr (proj₁ (EX.run-enum {unrank rx} (proj₂ (ranks-x o) {rx} mr)))

      finish : picks [_] (unrank rs′) ≡ [] ⊎ Σ _ (λ ys → Σ _ λ p → picks [_] (unrank rs′) ≡ ys ++ [ p ])
             → Σ _ λ rx → Met (ranked X) rx × Closes valuesOf X rx ov × stampedᴰ rs′ ≡ stampedᴮ rx
      finish (inj₁ e₀) = matched {[]} [] (sym (trans (carried-length [_] rs′) (cong length e₀)))
      finish (inj₂ (ys , (k′ , a) , e₁)) = use e₁ (to-x ys (subst (Enum [_] E 0) e₁ ee))
        where
          use : ∀ {ps} → picks [_] (unrank rs′) ≡ ps → (Σ _ λ rx → Met (ranked X) rx × length (picks valuesOf (unrank rx)) ≡ length ps)
              → Σ _ λ rx → Met (ranked X) rx × Closes valuesOf X rx ov × stampedᴰ rs′ ≡ stampedᴮ rx
          use e (rx , mr , len) =
            matched mr (trans (carried-length valuesOf rx) (trans len (trans (sym (cong length e)) (sym (carried-length [_] rs′)))))

  private
    -- An ended run's last row is its end, at or before every end.
    ended : ∀ {B : Set} {t : EmissionSet B} {rs} → Met t rs → Ends rs
          → Σ _ λ rs₀ → Σ Pos λ c → rs ≡ rs₀ ++ [ (c , end) ] × t c end × Live t c
    ended {rs = rs} m en with snoc-view rs
    ended {rs = .[]} m () | inj₁ refl
    ... | inj₂ (rs₀ , (c , ec) , refl) with ends-last rs₀ m en
    ...   | refl with run-tail rs₀ m
    ...     | ((((xc , lc) , _) , _) ∷ []) = rs₀ , c , refl , xc , lc

    -- Two ended runs' values to one count.
    counts : ∀ xs ys {cx ce} → Met X (xs ++ [ (cx , end) ]) → Met E (ys ++ [ (ce , end) ])
           → length (picks valuesOf xs) ≡ length (picks [_] ys)
    counts xs ys mx me = ≤-antisym (bound-x (snoc-view (picks valuesOf xs)) (proj₁ (EX.run-enum (run-prefix xs mx))))
                                   (bound-e (snoc-view (picks [_] ys)) (proj₁ (EE.run-enum (run-prefix ys me))))
      where
        bound-x : ∀ {ps} → ps ≡ [] ⊎ Σ _ (λ ps₀ → Σ _ λ p → ps ≡ ps₀ ++ [ p ]) → Enum valuesOf X 0 ps → length ps ≤ length (picks [_] ys)
        bound-x (inj₁ refl) _ = z≤n
        bound-x (inj₂ (ps₀ , (k , a) , refl)) en with enum-snoc ps₀ en
        ... | nx , lx with erase-x o nx lx
        ...   | _ , ne , le = subst (_≤ _) (trans (sym (+-comm (length ps₀) 1)) (sym (length-++ ps₀))) (EE.beyond ys me ne le)

        bound-e : ∀ {ps} → ps ≡ [] ⊎ Σ _ (λ ps₀ → Σ _ λ p → ps ≡ ps₀ ++ [ p ]) → Enum [_] E 0 ps → length ps ≤ length (picks valuesOf xs)
        bound-e (inj₁ refl) _ = z≤n
        bound-e (inj₂ (ps₀ , (k , a) , refl)) en with enum-snoc ps₀ en
        ... | ne , le with erase-e o ne le
        ...   | _ , nx , lx = subst (_≤ _) (trans (sym (+-comm (length ps₀) 1)) (sym (length-++ ps₀))) (EX.beyond xs mx nx lx)

    end-picks : ∀ {B C : Set} (f : B → List C) xs c → picks f (xs ++ [ (c , end) ]) ≡ picks f xs
    end-picks f xs c = trans (picks-++ f xs [ (c , end) ]) (++-identityʳ (picks f xs))

    ends-at : ∀ {B : Set} (rs : List (Pos × Ev B)) c → Ends (rs ++ [ (c , end) ])
    ends-at rs c = AnyP.++⁺ʳ rs (here refl)

  dir₃ : ∀ {rx} → Met X rx → Ends rx → Σ _ λ rs′ → Met E rs′ × Ends rs′ × vals rx ≡ values rs′
  dir₃ mx₀ en =
    let xs , c , eq , xc , lc = ended mx₀ en
        c′ , ec′ , lc′ = to (erase-end o) (c , xc , lc)
        ys , me = RE.reach ec′ lc′ tt
        mx = subst (Met X) eq mx₀
    in ys ++ [ (c′ , end) ] , me , ends-at ys c′ ,
    trans (cong vals eq) (trans (vals-picks (xs ++ [ (c , end) ]))
      (trans (cong (L.map proj₂) (end-picks valuesOf xs c))
        (trans (vmatch (proj₁ (EX.run-enum (run-prefix xs mx))) (proj₁ (EE.run-enum (run-prefix ys me))) (counts xs ys mx me))
          (sym (trans (cong (L.map proj₂) (outs-picks (ys ++ [ (c′ , end) ]))) (cong (L.map proj₂) (end-picks [_] ys c′)))))))

  dir₄ : ∀ {rs′} → Met E rs′ → Ends rs′ → Σ _ λ rx → Met X rx × Ends rx × values rs′ ≡ vals rx
  dir₄ me₀ en =
    let ys , c′ , eq , ec′ , lc′ = ended me₀ en
        c , xc , lc = from (erase-end o) (c′ , ec′ , lc′)
        xs , mx = RX.reach xc lc tt
        me = subst (Met E) eq me₀
    in xs ++ [ (c , end) ] , mx , ends-at xs c ,
    trans (cong values eq) (sym (trans (vals-picks (xs ++ [ (c , end) ]))
      (trans (cong (L.map proj₂) (end-picks valuesOf xs c))
        (trans (vmatch (proj₁ (EX.run-enum (run-prefix xs mx))) (proj₁ (EE.run-enum (run-prefix ys me))) (counts xs ys mx me))
          (sym (trans (cong (L.map proj₂) (outs-picks (ys ++ [ (c′ , end) ]))) (cong (L.map proj₂) (end-picks [_] ys c′))))))))

-- THE ERASURE: the elaborated run, marks dropped, is the plain run stamp
-- for stamp, value by value.
erases : ∀ {k A} (o : Unbatched k [] A) → Erases (elaborated o) (events o)
erases o = (λ {rx} {ov} → dir₁ {rx} {ov}) , (λ {rs′} {ov} → dir₂ {rs′} {ov}) , (λ {rx} → dir₃ {rx}) , (λ {rs′} → dir₄ {rs′})
  where open Erasing o
