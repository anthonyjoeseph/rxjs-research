{-# OPTIONS --safe --guardedness #-}

-- MOVING A SUBSCRIPTION.  `under b b′` matches the positions a program
-- subscribed at `b` reaches with those it reaches at `b′`: below `b` the
-- same path below `b′`, a timer the same delay past the matched creator.
-- Two matched positions compare as the two they match do, so a program
-- is the same program at both.
module library.Shifted where

open import Data.Bool using (Bool; false; T; _∧_)
open import Data.List using ([]; _∷_; _++_; length; drop)
import Data.List as L
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Unit using (tt)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Binary.Pointwise using (≡⇒Pointwise-≡)
open import Data.List.Properties using (length-map)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _<_; s≤s)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; m≤n+m; +-identityʳ; +-assoc; m+n∸m≡n; <-irrefl; m<m+n)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong; cong₂)
open import Data.Empty using (⊥; ⊥-elim)

open import denotation.Position using (Instant; Path; Pos; _∙_; _≟ⁱ_; _⊕_; _▸_; cascade; cmpInstant; cmpPath; cmpPos; cmpℕ; fired; frame; gt; inside; insideᵗ; instant; isEq; isLt; ix; last; lexi; lt; path; shut; sub; tick)
open import denotation.Simultaneity using (effect-tick; cascade-inj; reflˡ; reflⁱ)
open import denotation.Laws.Worlds using (Plain; plain-ix; plain-last; ⊕-assoc; ⊕-identityʳ)
open import library.Transfer using (Shift; Rows; fixedᴿ)
open import library.Alike using (Alike; Alike∞; Handle; Handles; Rel; []; _∷_; coldᵃ; connectedᵃ; connectᵃ; deferᵃ; emptyᵃ; flatMapᵃ; here; mapᵃ; ofᵃ; scanᵃ; takeWhileᵃ; there)
open import library.Alone using (alikeᴿ)
open import Tree using (Later; LaterOf; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Events using (Timeline; From; fixed)
open import denotation.EmissionSet using (enter; ⟦_⟧)
open import denotation.Laws.Worlds using (Ok)
open import library.Programs using (steady; Unbatched; Fixed; fixedˢ; plain; timedˡ)

module _ (b b′ : Pos) where

  mutual
    data Moved : Pos → Pos → Set where
      below : ∀ {ys ys′} → Along ys ys′ → Moved (b ⊕ ys) (b′ ⊕ ys′)
      later : ∀ {t e e′ l ys ys′} → 0 < t → Moved e e′ → Plain l → Along ys ys′
            → Moved (cascade (tick b + t) e l ∙ ys) (cascade (tick b′ + t) e′ l ∙ ys′)

    data Along : Path → Path → Set where
      []   : Along [] []
      on   : ∀ {l ys ys′} → Plain l → Along ys ys′ → Along (l ∷ ys) (l ∷ ys′)
      join : ∀ {p p′ ys ys′} → Moved p p′ → Along ys ys′ → Along (sub p ∷ ys) (sub p′ ∷ ys′)

mutual
  turned : ∀ {b b′ k k′} → Moved b b′ k k′ → Moved b′ b k′ k
  turned (below ys)          = below (turnedᵗ ys)
  turned (later 0t e pl ys)  = later 0t (turned e) pl (turnedᵗ ys)

  turnedᵗ : ∀ {b b′ ys ys′} → Along b b′ ys ys′ → Along b′ b ys′ ys
  turnedᵗ []          = []
  turnedᵗ (on pl ys)  = on pl (turnedᵗ ys)
  turnedᵗ (join p ys) = join (turned p) (turnedᵗ ys)

along-++ : ∀ {b b′ ys ys′ zs zs′} → Along b b′ ys ys′ → Along b b′ zs zs′ → Along b b′ (ys ++ zs) (ys′ ++ zs′)
along-++ []          zs = zs
along-++ (on pl ys)  zs = on pl (along-++ ys zs)
along-++ (join p ys) zs = join p (along-++ ys zs)

moved-⊕ : ∀ {b b′ k k′ zs zs′} → Moved b b′ k k′ → Along b b′ zs zs′ → Moved b b′ (k ⊕ zs) (k′ ⊕ zs′)
moved-⊕ {b} {b′} {zs = zs} {zs′} (below {ys} {ys′} a) z =
  subst₂ (Moved b b′) (sym (⊕-assoc b ys zs)) (sym (⊕-assoc b′ ys′ zs′)) (below (along-++ a z))
moved-⊕ (later 0t e pl a) z = later 0t e pl (along-++ a z)

-- How long after its subscription a position falls.
delayed : ∀ {b b′ k k′} → Moved b b′ k k′ → Σ ℕ λ u → tick k ≡ tick b + u × tick k′ ≡ tick b′ + u
delayed {b} {b′} (below {ys} {ys′} _) =
  0 , trans (effect-tick b ys) (sym (+-identityʳ (tick b))) , trans (effect-tick b′ ys′) (sym (+-identityʳ (tick b′)))
delayed (later {t} _ _ _ _) = t , refl , refl

------------------------------------------------------------------------
-- Comparison

private
  cmpℕ-+ : ∀ n t u → cmpℕ (n + t) (n + u) ≡ cmpℕ t u
  cmpℕ-+ zero    t u = refl
  cmpℕ-+ (suc n) t u = cmpℕ-+ n t u

  cmpℕ-lt : ∀ n {t} → 0 < t → cmpℕ n (n + t) ≡ lt
  cmpℕ-lt zero    (s≤s _) = refl
  cmpℕ-lt (suc n) h       = cmpℕ-lt n h

  cmpℕ-gt : ∀ n {t} → 0 < t → cmpℕ (n + t) n ≡ gt
  cmpℕ-gt zero    (s≤s _) = refl
  cmpℕ-gt (suc n) h       = cmpℕ-gt n h

  cmpᵗ-++ : ∀ p ys zs → cmpPath (p ++ ys) (p ++ zs) ≡ cmpPath ys zs
  cmpᵗ-++ []      ys zs = refl
  cmpᵗ-++ (l ∷ p) ys zs rewrite reflˡ l = cmpᵗ-++ p ys zs

  -- Below one position, by the paths below it.
  cmp-below : ∀ b ys zs → cmpPos (b ⊕ ys) (b ⊕ zs) ≡ cmpPath ys zs
  cmp-below (i ∙ p) ys zs rewrite reflⁱ i = cmpᵗ-++ p ys zs

  -- A timer past `b` runs in a later instant.
  inst-lt : ∀ b {t} e l → 0 < t → cmpInstant (instant b) (cascade (tick b + t) e l) ≡ lt
  inst-lt (frame ∙ _)         e l h = refl
  inst-lt (cascade u _ _ ∙ _) e l h rewrite cmpℕ-lt u h = refl

  inst-gt : ∀ b {t} e l → 0 < t → cmpInstant (cascade (tick b + t) e l) (instant b) ≡ gt
  inst-gt (frame ∙ _)         e l h = refl
  inst-gt (cascade u _ _ ∙ _) e l h rewrite cmpℕ-gt u h = refl

  lt-pos : ∀ b ys {t} e l zs → 0 < t → cmpPos (b ⊕ ys) (cascade (tick b + t) e l ∙ zs) ≡ lt
  lt-pos b@(_ ∙ _) ys e l zs h rewrite inst-lt b e l h = refl

  gt-pos : ∀ b ys {t} e l zs → 0 < t → cmpPos (cascade (tick b + t) e l ∙ zs) (b ⊕ ys) ≡ gt
  gt-pos b@(_ ∙ _) ys e l zs h rewrite inst-gt b e l h = refl

  in-++ : ∀ p ys zs → insideᵗ (p ++ ys) (p ++ zs) ≡ insideᵗ ys zs
  in-++ []      ys zs = refl
  in-++ (l ∷ p) ys zs rewrite reflˡ l = in-++ p ys zs

  in-below : ∀ b ys zs → inside (b ⊕ ys) (b ⊕ zs) ≡ insideᵗ ys zs
  in-below (i ∙ p) ys zs rewrite reflⁱ i = in-++ p ys zs

  lt-out : ∀ b ys {t} e l zs → 0 < t → inside (b ⊕ ys) (cascade (tick b + t) e l ∙ zs) ≡ false
  lt-out b@(_ ∙ _) ys e l zs h rewrite inst-lt b e l h = refl

  gt-out : ∀ b ys {t} e l zs → 0 < t → inside (cascade (tick b + t) e l ∙ zs) (b ⊕ ys) ≡ false
  gt-out b@(_ ∙ _) ys e l zs h rewrite inst-gt b e l h = refl

module _ {b b′ : Pos} where

  mutual
    same-cmp : ∀ {k k′ l l′} → Moved b b′ k k′ → Moved b b′ l l′ → cmpPos k l ≡ cmpPos k′ l′
    same-cmp (below {ys} {ys′} a) (below {zs} {zs′} c) =
      trans (cmp-below b ys zs) (trans (same-cmpᵗ a c) (sym (cmp-below b′ ys′ zs′)))
    same-cmp (below {ys} {ys′} _) (later {e = e} {e′} {l} {zs} {zs′} 0t _ _ _) =
      trans (lt-pos b ys e l zs 0t) (sym (lt-pos b′ ys′ e′ l zs′ 0t))
    same-cmp (later {e = e} {e′} {l} {zs} {zs′} 0t _ _ _) (below {ys} {ys′} _) =
      trans (gt-pos b ys e l zs 0t) (sym (gt-pos b′ ys′ e′ l zs′ 0t))
    same-cmp (later {t} _ e _ a) (later {u} _ d _ c) =
      cong₂ lexi (cong₂ lexi (trans (cmpℕ-+ (tick b) t u) (sym (cmpℕ-+ (tick b′) t u))) (cong (λ z → lexi z _) (same-cmp e d))) (same-cmpᵗ a c)

    same-cmpᵗ : ∀ {xs xs′ ys ys′} → Along b b′ xs xs′ → Along b b′ ys ys′ → cmpPath xs ys ≡ cmpPath xs′ ys′
    same-cmpᵗ []          []          = refl
    same-cmpᵗ []          (on _ _)    = refl
    same-cmpᵗ []          (join _ _)  = refl
    same-cmpᵗ (on _ _)    []          = refl
    same-cmpᵗ (join _ _)  []          = refl
    same-cmpᵗ (on _ a)    (on _ c)    = cong (lexi _) (same-cmpᵗ a c)
    same-cmpᵗ (on plain-ix a)   (join _ _) = refl
    same-cmpᵗ (on plain-last a) (join _ _) = refl
    same-cmpᵗ (join _ _) (on plain-ix _)   = refl
    same-cmpᵗ (join _ _) (on plain-last _) = refl
    same-cmpᵗ (join p a)  (join q c)  = cong₂ lexi (same-cmp p q) (same-cmpᵗ a c)

  mutual
    same-inside : ∀ {k k′ l l′} → Moved b b′ k k′ → Moved b b′ l l′ → inside k l ≡ inside k′ l′
    same-inside (below {ys} {ys′} a) (below {zs} {zs′} c) =
      trans (in-below b ys zs) (trans (same-insideᵗ a c) (sym (in-below b′ ys′ zs′)))
    same-inside (below {ys} {ys′} _) (later {e = e} {e′} {l} {zs} {zs′} 0t _ _ _) =
      trans (lt-out b ys e l zs 0t) (sym (lt-out b′ ys′ e′ l zs′ 0t))
    same-inside (later {e = e} {e′} {l} {zs} {zs′} 0t _ _ _) (below {ys} {ys′} _) =
      trans (gt-out b ys e l zs 0t) (sym (gt-out b′ ys′ e′ l zs′ 0t))
    same-inside (later {t} _ e _ a) (later {u} _ d _ c) =
      cong₂ (λ z w → isEq z ∧ w)
        (cong₂ lexi (trans (cmpℕ-+ (tick b) t u) (sym (cmpℕ-+ (tick b′) t u))) (cong (λ z → lexi z _) (same-cmp e d))) (same-insideᵗ a c)

    same-insideᵗ : ∀ {xs xs′ ys ys′} → Along b b′ xs xs′ → Along b b′ ys ys′ → insideᵗ xs ys ≡ insideᵗ xs′ ys′
    same-insideᵗ []          _           = refl
    same-insideᵗ (on _ _)    []          = refl
    same-insideᵗ (join _ _)  []          = refl
    same-insideᵗ (on _ a)    (on _ c)    = cong (_ ∧_) (same-insideᵗ a c)
    same-insideᵗ (on plain-ix a)   (join _ _) = refl
    same-insideᵗ (on plain-last a) (join _ _) = refl
    same-insideᵗ (join _ _) (on plain-ix _)   = refl
    same-insideᵗ (join _ _) (on plain-last _) = refl
    same-insideᵗ (join p a)  (join q c)  = cong₂ (λ z w → isEq z ∧ w) (same-cmp p q) (same-insideᵗ a c)

------------------------------------------------------------------------
-- The image, computed

module Image (b b′ : Pos) where

  mutual
    image : Pos → Pos
    image (i ∙ p) = place (i ≟ⁱ instant b) (imageⁱ i) (imageᵗ p)

    place : ∀ {i} → Dec (i ≡ instant b) → Instant → Path → Pos
    place (yes _) _ p = b′ ⊕ drop (length (path b)) p
    place (no _)  i p = i ∙ p

    imageⁱ : Instant → Instant
    imageⁱ frame           = frame
    imageⁱ (cascade t e l) = cascade (tick b′ + (t ∸ tick b)) (image e) l

    imageᵗ : Path → Path
    imageᵗ []           = []
    imageᵗ (ix i ∷ ps)  = ix i ∷ imageᵗ ps
    imageᵗ (sub p ∷ ps) = sub (image p) ∷ imageᵗ ps
    imageᵗ (last ∷ ps)  = last ∷ imageᵗ ps
    imageᵗ (shut n p ∷ ps) = shut n (image p) ∷ imageᵗ ps

  private
    past-prefix : ∀ p ys → drop (length p) (imageᵗ (p ++ ys)) ≡ imageᵗ ys
    past-prefix []          ys = refl
    past-prefix (ix i ∷ p)  ys = past-prefix p ys
    past-prefix (sub q ∷ p) ys = past-prefix p ys
    past-prefix (last ∷ p)  ys = past-prefix p ys
    past-prefix (shut _ _ ∷ p) ys = past-prefix p ys

    at-b : ∀ (d : Dec (instant b ≡ instant b)) i p → place d i p ≡ b′ ⊕ drop (length (path b)) p
    at-b (yes _) _ _ = refl
    at-b (no n)  _ _ = ⊥-elim (n refl)

    not-b : ∀ {i} (d : Dec (i ≡ instant b)) j p → (i ≡ instant b → ⊥) → place d j p ≡ (j ∙ p)
    not-b (yes y) _ _ n = ⊥-elim (n y)
    not-b (no _)  _ _ _ = refl

    apart : ∀ b {t e l} → 0 < t → cascade (tick b + t) e l ≡ instant b → ⊥
    apart (frame ∙ _)         h ()
    apart (cascade u _ _ ∙ _) {t} h h≡ = <-irrefl (sym (proj₁ (cascade-inj h≡))) (m<m+n u h)

    parts : ∀ c ys → image (c ⊕ ys) ≡ place (instant c ≟ⁱ instant b) (imageⁱ (instant c)) (imageᵗ (path c ++ ys))
    parts (_ ∙ _) _ = refl

    image-below : ∀ ys → image (b ⊕ ys) ≡ b′ ⊕ imageᵗ ys
    image-below ys = trans (parts b ys) (trans (at-b (instant b ≟ⁱ instant b) (imageⁱ (instant b)) (imageᵗ (path b ++ ys))) (cong (b′ ⊕_) (past-prefix (path b) ys)))

  mutual
    image-of : ∀ {k k′} → Moved b b′ k k′ → image k ≡ k′
    image-of (below {ys} a) = trans (image-below ys) (cong (b′ ⊕_) (imageᵗ-of a))
    image-of (later {t} {e} {e′} {l} {ys} {ys′} 0t m pl a) =
      trans (not-b (cascade (tick b + t) e l ≟ⁱ instant b) (imageⁱ (cascade (tick b + t) e l)) (imageᵗ ys) (apart b 0t))
            (cong₂ _∙_ (cong₂ (λ u w → cascade (tick b′ + u) w l) (m+n∸m≡n (tick b) t) (image-of m)) (imageᵗ-of a))

    imageᵗ-of : ∀ {ys ys′} → Along b b′ ys ys′ → imageᵗ ys ≡ ys′
    imageᵗ-of []                 = refl
    imageᵗ-of (on plain-ix a)    = cong (_ ∷_) (imageᵗ-of a)
    imageᵗ-of (on plain-last a)  = cong (_ ∷_) (imageᵗ-of a)
    imageᵗ-of (join p a)         = cong₂ (λ q ys → sub q ∷ ys) (image-of p) (imageᵗ-of a)

under : Pos → Pos → Shift
under b b′ = record
  { _~_     = Moved b b′
  ; img     = L.map (Image.image b b′)
  ; img-in  = λ {_} {_} {ks} m i → subst (λ z → z ∈ L.map (Image.image b b′) ks) (Image.image-of b b′ m) (∈-map⁺ (Image.image b b′) i)
  ; img-len = λ ks → ≤-reflexive (length-map (Image.image b b′) ks)
  ; gmi     = L.map (Image.image b′ b)
  ; gmi-in  = λ {_} {_} {ks} m i → subst (λ z → z ∈ L.map (Image.image b′ b) ks) (Image.image-of b′ b (turned m)) (∈-map⁺ (Image.image b′ b) i)
  ; gmi-len = λ ks → ≤-reflexive (length-map (Image.image b′ b) ks)
  ; cmp     = λ k l → both (cong isLt (same-cmp k l))
  ; ins     = λ k l → both (same-inside k l)
  ; step    = λ m pl → moved-⊕ m (on pl [])
  ; deliver = λ m p → moved-⊕ m (join p [])
  ; fire    = fire′ }
  where
    both : ∀ {x y : Bool} → x ≡ y → (T x → T y) × (T y → T x)
    both refl = (λ x → x) , (λ x → x)

    fire′ : ∀ {p p′ e e′ l} t → Moved b b′ p p′ → Moved b b′ e e′ → 0 < t → Plain l
          → Moved b b′ (fired (tick p + t) e ▸ l) (fired (tick p′ + t) e′ ▸ l)
    fire′ {e = e} {e′} {l} t p m 0t pl with delayed p
    ... | u , e₁ , e₂ = subst₂ (λ x y → Moved b b′ (cascade x e l ∙ []) (cascade y e′ l ∙ []))
      (trans (sym (+-assoc (tick b) u t)) (cong (_+ t) (sym e₁))) (trans (sym (+-assoc (tick b′) u t)) (cong (_+ t) (sym e₂)))
      (later (≤-trans 0t (m≤n+m t u)) m pl [])

-- The subscriptions themselves are matched.
at-start : ∀ {b b′} → Moved b b′ b b′
at-start {b} {b′} = subst₂ (Moved b b′) (⊕-identityʳ b) (⊕-identityʳ b′) (below [])

------------------------------------------------------------------------
-- An author's program, subscribed elsewhere

-- One author's leaf at both.
data Same : ∀ {A B} → Rel A B → Timeline A → Timeline B → Set₁ where
  same-leaf : ∀ {A} (m : From A 0) → Same {A} {A} _≡_ (fixed λ _ → m) (fixed λ _ → m)

handles : ∀ Γ → Handles Γ Γ
handles []      = []
handles (_ ∷ Γ) = _≡_ ∷ handles Γ

handle : ∀ {Γ A} (i : A ∈ Γ) → Handle (handles Γ) _≡_ i i
handle (here refl) = Handle.here
handle (there i)   = Handle.there (handle i)

mutual
  itself-alike : ∀ {Γ A} (s : Unbatched steady Γ A) → Alike Same (handles Γ) _≡_ (plain s) (plain s)
  itself-alike (cold (fixedˢ m))  = coldᵃ (same-leaf (m tt))
  itself-alike empty              = emptyᵃ
  itself-alike (of xs)            = ofᵃ (≡⇒Pointwise-≡ refl)
  itself-alike (map f s)          = mapᵃ (cong f) (itself-alike s)
  itself-alike (scan f z s)       = scanᵃ (cong₂ f) refl (itself-alike s)
  itself-alike (takeWhile i p s)  = takeWhileᵃ i (cong p) (itself-alike s)
  itself-alike (flatMap op f s)   = flatMapᵃ op (λ { {a} refl → itself-alike (f a) }) (itself-alike s)
  itself-alike (connect s b)      = connectᵃ (itself-alike s) (itself-alike b)
  itself-alike (connected i)      = connectedᵃ (handle i)
  itself-alike (defer l)          = deferᵃ (itself-alikeˡ l)

  itself-alikeˡ : ∀ {Γ A} (l : Later (Fixed steady) Γ A) → Alike∞ Same (handles Γ) _≡_ (timedˡ l) (timedˡ l)
  itself-alikeˡ l .Alike∞.force = itself-alike (LaterOf.force l)

-- A CLOSED PROGRAM SHOWS THE SAME ROWS WHEREVER IT IS SUBSCRIBED.
elsewhere : ∀ {A} (s : Unbatched steady [] A) {p p′} → Ok (λ _ → ⊥) p → Ok (λ _ → ⊥) p′
          → Rows (under p p′) _≡_ (enter (⟦ plain s ⟧ []) p) (enter (⟦ plain s ⟧ []) p′)
elsewhere s {p} {p′} o o′ = alikeᴿ (under p p′) (λ { (same-leaf m) → fixedᴿ (under p p′) (λ _ → refl) m }) (itself-alike s) o o′ at-start
