{-# OPTIONS --safe --guardedness #-}

-- BUFFERS HOLD EVERY VALUE ONCE.  A `bufferCount` is a machine over its
-- source's values and one word more at the completion, and what a machine
-- shows is a list function of what it was fed; so each law is a fact
-- about lists.
module composite.Buffers where

open import Data.Bool using (Bool; true; false; T; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; _∷ʳ_; [_]; concat; length)
import Data.List as L
open import Data.List.Properties using (++-assoc; ++-identityʳ; length-++)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _≤_; _<_; _≡ᵇ_; z≤n; s≤s; s≤s⁻¹)
open import Data.Nat.Properties using (≡ᵇ⇒≡; ≡⇒≡ᵇ; ≤∧≢⇒<; ≤-reflexive; +-comm; ≤-trans; n≤1+n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (of; map)
open import denotation.EmissionSet using (out; skip; end; pin; EmissionSet)
open import denotation.Read using (Run; []; _∷_)
open import simultaneous.Layers using (run-past-end; prefix-end; prefix-values; laneRows)
open import simultaneous.Prefixes using (prefix-trans; prefix-ext; prefix-++)
open import simultaneous.Relations using (events; Met; values; values-++; Ends)
open import simultaneous.SObs using (SObs)
open import composite.Chain using (module Chain)
open import composite.Layout using (Rows; from; onto; begins; map-laid; mapRows)
open import composite.Operators using (concatᵒ; notices; machine; bufferCount; filled)
open import composite.Runs using (Finishes)
open import composite.Shapes using (Sized)
open import composite.Through using (ofRows; of-run; of-most; machineRows; machine-laid; lane-values)

------------------------------------------------------------------------
-- The values of the simplest programs

ofRows-values : ∀ {A : Set} i (xs : List A) → values (ofRows i xs) ≡ xs
ofRows-values i []       = refl
ofRows-values i (x ∷ xs) = cong (x ∷_) (ofRows-values (suc i) xs)

of-values : ∀ {A} (xs : List A) {rx} → Met (events (of xs)) rx → Σ (List A) λ ws → xs ≡ values rx ++ ws × (Ends rx → values rx ≡ xs)
of-values xs {rx} m = begun (prefix-ext most)
  where
    most = of-most xs m

    begun : (Σ _ λ ws → ofRows 0 xs ≡ rx ++ ws) → Σ _ λ ws → xs ≡ values rx ++ ws × (Ends rx → values rx ≡ xs)
    begun (ws , eq) = values ws , trans (sym (ofRows-values 0 xs)) (trans (cong values eq) (values-++ rx ws)) ,
      λ e → trans (cong values (prefix-end (of-run xs) most e)) (ofRows-values 0 xs)

module _ {A B : Set} (f : A → B) where
  mapRows-values : ∀ {t : EmissionSet A} {c rx} → Run t c rx → values (mapRows f rx) ≡ L.map f (values rx)
  mapRows-values []                                          = refl
  mapRows-values (_∷_ {e = out _} _ run)                     = cong (_ ∷_) (mapRows-values run)
  mapRows-values (_∷_ {e = skip} _ run)                      = mapRows-values run
  mapRows-values (_∷_ {e = pin _} _ run)                     = mapRows-values run
  mapRows-values (_∷_ {e = end} (((x , _) , _) , _) run) with run-past-end x run
  ... | refl = refl

  mapRows-ends : ∀ rx → Ends (mapRows f rx) → Ends rx
  mapRows-ends ((_ , out _) ∷ rx) (here ())
  mapRows-ends ((_ , out _) ∷ rx) (there i) = there (mapRows-ends rx i)
  mapRows-ends ((_ , end) ∷ rx)   _         = here refl
  mapRows-ends ((_ , skip) ∷ rx)  i         = there (mapRows-ends rx i)
  mapRows-ends ((_ , pin _) ∷ rx) i         = there (mapRows-ends rx i)

  -- What begins a layout is the layout of a beginning.
  mapRows-begun : ∀ rx {rs} → Prefix _≡_ rs (mapRows f rx) → Σ _ λ rx′ → Prefix _≡_ rx′ rx × rs ≡ mapRows f rx′
  mapRows-begun []                 []         = [] , [] , refl
  mapRows-begun ((q , out a) ∷ rx) []         = [] , [] , refl
  mapRows-begun ((q , end) ∷ rx)   []         = [] , [] , refl
  mapRows-begun ((q , out a) ∷ rx) (refl ∷ p) = let (rx′ , p′ , eq) = mapRows-begun rx p in _ ∷ rx′ , refl ∷ p′ , cong (_ ∷_) eq
  mapRows-begun ((q , end) ∷ rx)   (refl ∷ []) = [ (q , end) ] , refl ∷ [] , refl
  mapRows-begun ((q , skip) ∷ rx)  p = let (rx′ , p′ , eq) = mapRows-begun rx p in _ ∷ rx′ , refl ∷ p′ , eq
  mapRows-begun ((q , pin _) ∷ rx) p = let (rx′ , p′ , eq) = mapRows-begun rx p in _ ∷ rx′ , refl ∷ p′ , eq

  map-read : ∀ (s : SObs [] A) {rs} → Met (events (map f s)) rs → Σ _ λ rx → Met (events s) rx × values rs ≡ L.map f (values rx) × (Ends rs → Ends rx)
  map-read s m = laid (from (map-laid f s) m)
    where
      laid : ∀ {rs} → (Σ _ λ rx → Met (events s) rx × Prefix _≡_ rs (mapRows f rx)) → Σ _ λ rx → Met (events s) rx × values rs ≡ L.map f (values rx) × (Ends rs → Ends rx)
      laid (rx , mx , p) = cut (mapRows-begun rx p)
        where
          cut : ∀ {rs} → (Σ _ λ rx′ → Prefix _≡_ rx′ rx × rs ≡ mapRows f rx′) → Σ _ λ rx → Met (events s) rx × values rs ≡ L.map f (values rx) × (Ends rs → Ends rx)
          cut (rx′ , p′ , refl) = rx′ , begins p′ mx , mapRows-values (begins p′ mx) , mapRows-ends rx′

------------------------------------------------------------------------
-- One program after another

module _ {A : Set} (s t : SObs [] A) where

  -- What a run of `concatᵒ s t` is made of.
  data Joined (rs : Rows A) : Set where
    first : ∀ {r₁} → ¬ Ends rs → Met (events s) r₁ → values rs ≡ values r₁ → Joined rs
    both  : ∀ {vs r₂} → Finishes s vs → Met (events t) r₂ → values rs ≡ vs ++ values r₂ → (Ends rs → Ends r₂) → Joined rs

  private
    f : Bool → SObs [] A
    f b = if b then s else t

    open Chain f (of (true ∷ false ∷ []))

    two : ∀ {vs bs} → vs ≡ true ∷ false ∷ [] → Parts vs bs → Σ _ λ r₂ → Σ _ λ vs₁ → Finishes s vs₁ × Met (events t) r₂ × Ends r₂ × bs ≡ vs₁ ++ values r₂
    two refl (_∷_ {vs = vs₁} p ((r₂ , m₂ , e₂ , refl) ∷ [])) = r₂ , vs₁ , p , m₂ , e₂ , cong (vs₁ ++_) (++-identityʳ (values r₂))

    part : ∀ {rs r bs} as a {ws} → ¬ Ends rs → true ∷ false ∷ [] ≡ (as ∷ʳ a) ++ ws → Parts as bs → Met (events (f a)) r → values rs ≡ bs ++ values r → Joined rs
    part []               .true  n refl []                          m eq = first n m eq
    part (.true ∷ [])     .false n refl (_∷_ {vs = vs₁} p [])       m eq = both p m (trans eq (cong (_++ _) (++-identityʳ vs₁))) (λ e → ⊥-elim (n e))
    part (_ ∷ _ ∷ [])     _      n ()   _                           _ _
    part (_ ∷ _ ∷ _ ∷ _)  _      n ()   _                           _ _

  joined : ∀ {rs} → Met (events (concatᵒ s t)) rs → Joined rs
  joined {rs} m = made (chain m)
    where
      made : Reads rs → Joined rs
      made (none refl)                                          = first (λ ()) [] refl
      made (within {as = as} {a} n mx vals ps mr eq)            = let (ws , all , _) = of-values _ mx in part as a n (trans all (cong (_++ ws) vals)) ps mr eq
      made (whole mx e ps) = let (_ , _ , all) = of-values _ mx ; (_ , _ , p , m₂ , e₂ , eq) = two (all e) ps in both p m₂ eq (λ _ → e₂)

------------------------------------------------------------------------
-- What a machine shows

stepped : ∀ {S A B : Set} → (S → A → S × List B) → S → List A → List B
stepped f z []       = []
stepped f z (a ∷ as) = proj₂ (f z a) ++ stepped f (proj₁ (f z a)) as

module _ {S A B : Set} (f : S → A → S × List B) where

  machine-values : ∀ {t : EmissionSet A} {c rx} z l → Run t c rx → values (machineRows f (z , l) rx) ≡ stepped f z (values rx)
  machine-values z l []                      = refl
  machine-values z l (_∷_ {q = q} {e = out a} {rs} _ run) =
    trans (lane-values q 0 (proj₂ (f z a)) (machineRows f (f z a) rs)) (cong (proj₂ (f z a) ++_) (machine-values (proj₁ (f z a)) (proj₂ (f z a)) run))
  machine-values z l (_∷_ {e = skip} _ run)  = machine-values z l run
  machine-values z l (_∷_ {e = pin _} _ run) = machine-values z l run
  machine-values z l (_∷_ {e = end} (((x , _) , _) , _) run) with run-past-end x run
  ... | refl = refl

  lane-ends : ∀ q i (ys : List B) {rs} → Ends (laneRows q i ys ++ rs) → Ends rs
  lane-ends q i []       e         = e
  lane-ends q i (y ∷ ys) (here ())
  lane-ends q i (y ∷ ys) (there e) = lane-ends q (suc i) ys e

  machine-ends : ∀ st rx → Ends (machineRows f st rx) → Ends rx
  machine-ends (z , l) ((q , out a) ∷ rx) e = there (machine-ends (f z a) rx (lane-ends q 0 (proj₂ (f z a)) e))
  machine-ends st      ((q , end) ∷ rx)   _ = here refl
  machine-ends st      ((q , skip) ∷ rx)  e = there (machine-ends st rx e)
  machine-ends st      ((q , pin _) ∷ rx) e = there (machine-ends st rx e)

  machine-read : ∀ z (s : SObs [] A) {rs} → Met (events (machine f z s)) rs
    → Σ _ λ rx → Met (events s) rx × Prefix _≡_ (values rs) (stepped f z (values rx)) × (Ends rs → Ends rx × values rs ≡ stepped f z (values rx))
  machine-read z s {rs} m = laid (from (machine-laid f z s) m)
    where
      laid : (Σ _ λ rx → Met (events s) rx × Prefix _≡_ rs (machineRows f (z , []) rx))
           → Σ _ λ rx → Met (events s) rx × Prefix _≡_ (values rs) (stepped f z (values rx)) × (Ends rs → Ends rx × values rs ≡ stepped f z (values rx))
      laid (rx , mx , p) = rx , mx , subst (Prefix _≡_ (values rs)) (machine-values z [] mx) (prefix-values p) , ended
        where
          ended : Ends rs → Ends rx × values rs ≡ stepped f z (values rx)
          ended e = machine-ends _ rx (subst Ends eq e) , trans (cong values eq) (machine-values z [] mx)
            where eq = prefix-end (onto (machine-laid f z s) mx) p e

------------------------------------------------------------------------
-- The values, then the completion

notices-read : ∀ {A} (s : SObs [] A) {rs} → Met (events (notices s)) rs → Σ _ λ rx → Met (events s) rx
  × ((¬ Ends rs × values rs ≡ L.map just (values rx)) ⊎ (Ends rx × values rs ≡ L.map just (values rx) ++ [ nothing ]))
notices-read {A} s {rs} m = made (joined (map just s) (of [ nothing ]) m)
  where
    Out = Σ _ λ rx → Met (events s) rx × ((¬ Ends rs × values rs ≡ L.map just (values rx)) ⊎ (Ends rx × values rs ≡ L.map just (values rx) ++ [ nothing ]))

    -- The one word is told, or nothing past the source's values is.
    word : ∀ {vs : List (Maybe A)} {rx} → Met (events s) rx → Ends rx → vs ≡ L.map just (values rx) → ∀ ws {us} → [ nothing ] ≡ ws ++ us → (Ends rs → ws ≡ [ nothing ]) → values rs ≡ vs ++ ws → Out
    word {rx = rx} mx ex refl []       _    n eq = rx , mx , inj₁ ((λ e → empty (n e)) , trans eq (++-identityʳ _))
      where
        empty : [] ≡ [ nothing {A = A} ] → ⊥
        empty ()
    word {rx = rx} mx ex refl (_ ∷ []) refl _ eq = rx , mx , inj₂ (ex , eq)

    made : Joined (map just s) (of [ nothing ]) rs → Out
    made (first n m₁ eq) = let (rx , mx , vals , _) = map-read just s m₁ in rx , mx , inj₁ (n , trans eq vals)
    made (both (r₁ , m₁ , e₁ , refl) m₂ eq ends) =
      let (rx , mx , vals , ex) = map-read just s m₁ ; (_ , all , full) = of-values [ nothing ] m₂ in
      word mx (ex e₁) vals _ all (λ e → full (ends e)) eq

------------------------------------------------------------------------
-- What the buffers hold

module _ {A : Set} (n : ℕ) where
  private
    fill = filled {A = A} n

  held-most : ∀ b (vs : List A) → Σ _ λ rest → b ++ vs ≡ concat (stepped fill b (L.map just vs)) ++ rest
  held-most b []       = b , ++-identityʳ b
  held-most b (a ∷ vs) with length (b ∷ʳ a) ≡ᵇ suc n
  ... | false = let (rest , eq) = held-most (b ∷ʳ a) vs in rest , trans (sym (++-assoc b [ a ] vs)) eq
  ... | true  = let (rest , eq) = held-most [] vs in
    rest , trans (sym (++-assoc b [ a ] vs)) (trans (cong ((b ∷ʳ a) ++_) eq) (sym (++-assoc (b ∷ʳ a) (concat (stepped fill [] (L.map just vs))) rest)))

  held-all : ∀ b (vs : List A) → concat (stepped fill b (L.map just vs ++ [ nothing ])) ≡ b ++ vs
  held-all []      []       = refl
  held-all (_ ∷ _) []       = refl
  held-all b       (a ∷ vs) with length (b ∷ʳ a) ≡ᵇ suc n
  ... | false = trans (held-all (b ∷ʳ a) vs) (++-assoc b [ a ] vs)
  ... | true  = trans (cong ((b ∷ʳ a) ++_) (held-all [] vs)) (++-assoc b [ a ] vs)

  sized-∷ : ∀ {b : List A} {bs} → length b ≡ suc n → Sized (suc n) bs → Sized (suc n) (b ∷ bs)
  sized-∷ {bs = []}    eq _ = subst (0 <_) (sym eq) (s≤s z≤n) , ≤-reflexive eq
  sized-∷ {bs = _ ∷ _} eq h = eq , h

  sized-pre : ∀ {xs ys : List (List A)} → Prefix _≡_ xs ys → Sized (suc n) ys → Sized (suc n) xs
  sized-pre []                               _        = tt
  sized-pre (refl ∷ [])                      h        = one h
    where
      one : ∀ {b : List A} {bs} → Sized (suc n) (b ∷ bs) → Sized (suc n) (b ∷ [])
      one {bs = []}    h        = h
      one {b} {_ ∷ _} (eq , _) = sized-∷ {b} {[]} eq tt
  sized-pre (refl ∷ (refl ∷ p))              (eq , h) = eq , sized-pre (refl ∷ p) h

  sized : ∀ b (vs : List A) {end} → end ≡ [] ⊎ end ≡ [ nothing ] → length b ≤ n → Sized (suc n) (stepped fill b (L.map just vs ++ end))
  sized b       []       (inj₁ refl) le = tt
  sized []      []       (inj₂ refl) le = tt
  sized (_ ∷ _) []       (inj₂ refl) le = s≤s z≤n , ≤-trans le (n≤1+n n)
  sized b       (a ∷ vs) h le with length (b ∷ʳ a) ≡ᵇ suc n in eq
  ... | true  = sized-∷ (≡ᵇ⇒≡ _ _ (subst T (sym eq) tt)) (sized [] vs h z≤n)
  ... | false = sized (b ∷ʳ a) vs h (s≤s⁻¹ (≤∧≢⇒< short λ e → subst T eq (≡⇒≡ᵇ _ _ e)))
    where
      short : length (b ∷ʳ a) ≤ suc n
      short = ≤-trans (≤-reflexive (trans (length-++ b) (+-comm (length b) 1))) (s≤s le)

concat-pre : ∀ {A : Set} {xs ys : List (List A)} → Prefix _≡_ xs ys → Prefix _≡_ (concat xs) (concat ys)
concat-pre []         = []
concat-pre {xs = x ∷ _} (refl ∷ p) = prefix-++ x (concat-pre p)

bufferCount-joins : ∀ {A} n (s : SObs [] A) {rs} → Met (events (bufferCount n s)) rs
  → Σ _ λ rs′ → Met (events s) rs′ × Prefix _≡_ (concat (values rs)) (values rs′)
              × (Ends rs → Ends rs′ × concat (values rs) ≡ values rs′)
bufferCount-joins {A} n s {rs} m = fed (machine-read (filled n) [] (notices s) m)
  where
    Out = Σ _ λ rs′ → Met (events s) rs′ × Prefix _≡_ (concat (values rs)) (values rs′) × (Ends rs → Ends rs′ × concat (values rs) ≡ values rs′)

    fed : (Σ _ λ rx → Met (events (notices s)) rx × Prefix _≡_ (values rs) (stepped (filled n) [] (values rx)) × (Ends rs → Ends rx × values rs ≡ stepped (filled n) [] (values rx))) → Out
    fed (rx , mx , p , ended) = told (notices-read s mx)
      where
        told : (Σ _ λ ry → Met (events s) ry × ((¬ Ends rx × values rx ≡ L.map just (values ry)) ⊎ (Ends ry × values rx ≡ L.map just (values ry) ++ [ nothing ]))) → Out
        told (ry , my , inj₁ (n′ , eq)) =
          ry , my , prefix-trans (concat-pre (subst (λ w → Prefix _≡_ (values rs) (stepped (filled n) [] w)) eq p)) (subst (Prefix _≡_ _) (sym (proj₂ most)) (begin-of _ _)) , λ e → ⊥-elim (n′ (proj₁ (ended e)))
          where
            most = held-most n [] (values ry)
            begin-of : ∀ (xs ys : List A) → Prefix _≡_ xs (xs ++ ys)
            begin-of []       ys = []
            begin-of (x ∷ xs) ys = refl ∷ begin-of xs ys
        told (ry , my , inj₂ (ey , eq)) =
          ry , my , subst (Prefix _≡_ _) all (concat-pre p) , λ e → ey , trans (cong concat (proj₂ (ended e))) all
          where
            all : concat (stepped (filled n) [] (values rx)) ≡ values ry
            all = trans (cong (λ w → concat (stepped (filled n) [] w)) eq) (held-all n [] (values ry))

bufferCount-sizes : ∀ {A} n (s : SObs [] A) {rs} → Met (events (bufferCount n s)) rs → Sized (suc n) (values rs)
bufferCount-sizes n s m with machine-read (filled n) [] (notices s) m
... | rx , mx , p , _ with notices-read s mx
...   | ry , _ , inj₁ (_ , eq) = sized-pre n p (subst (λ w → Sized (suc n) (stepped (filled n) [] w)) (trans (++-identityʳ _) (sym eq)) (sized n [] (values ry) (inj₁ refl) z≤n))
...   | ry , _ , inj₂ (_ , eq) = sized-pre n p (subst (λ w → Sized (suc n) (stepped (filled n) [] w)) (sym eq) (sized n [] (values ry) (inj₂ refl) z≤n))
