{-# OPTIONS --safe --guardedness #-}

-- BUFFERS HOLD EVERY VALUE ONCE.  A `bufferCount` is a machine over its
-- source's values and one word more at the completion, and what a machine
-- shows is a list function of what it was fed; so each law is a fact
-- about lists.
module composite.Buffers where

open import Data.Bool using (Bool; true; false; T; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; _∷ʳ_; [_]; concat; length; filterᵇ)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ʳ)
open import Data.List.Properties using (++-assoc; ++-identityʳ; length-++; map-∘; ∷-injective)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
import Data.List.Relation.Unary.All.Properties as All
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; suc; _≤_; _<_; _≡ᵇ_; z≤n; s≤s; s≤s⁻¹)
open import Data.Nat.Properties using (≡ᵇ⇒≡; ≡⇒≡ᵇ; ≤∧≢⇒<; ≤-reflexive; +-comm; ≤-trans; n≤1+n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
import Data.Sum as Sum
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (of; map; takeWhile; merge)
open import denotation.EmissionSet using (out; skip; end; pin; EmissionSet; map-out)
open import denotation.Read using (Run; []; _∷_)
open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import simultaneous.Layers using (seen-at; run-past-end; prefix-end; prefix-values; laneRows)
open import simultaneous.Prefixes using (prefix-trans; prefix-ext; prefix-++; prefix-self)
open import simultaneous.Relations using (events; Met; outs; values; values-++; Ends)
open import simultaneous.SObs using (SObs; plain)
open import composite.Beside using (left-read)
open import composite.Chain using (module Chain; in-outs)
open import composite.Layout using (Rows; from; onto; begins; map-laid; mapRows; takeRows; takeWhile-laid)
open import composite.Operators using (concatᵒ; notices; machine; bufferCount; filled; buffer; tokens; Token; item; cut; stop; going; held)
open import composite.Runs using (Finishes; timed)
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
      laid (rx , mx , p) = short (mapRows-begun rx p)
        where
          short : ∀ {rs} → (Σ _ λ rx′ → Prefix _≡_ rx′ rx × rs ≡ mapRows f rx′) → Σ _ λ rx → Met (events s) rx × values rs ≡ L.map f (values rx) × (Ends rs → Ends rx)
          short (rx′ , p′ , refl) = rx′ , begins p′ mx , mapRows-values (begins p′ mx) , mapRows-ends rx′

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

module _ {A B : Set} (f : A → B) (w : B) (s : SObs [] A) where
  -- What was told: some of the values, or all of them and the word.
  data Told (vs : List B) (done : Set) : Set where
    some : ∀ {rx} → Met (events s) rx → ¬ done → vs ≡ L.map f (values rx) → Told vs done
    all  : ∀ {rx} → Met (events s) rx → Ends rx → vs ≡ L.map f (values rx) ++ [ w ] → Told vs done

  told-read : ∀ {rs} → Met (events (concatᵒ (map f s) (of [ w ]))) rs → Told (values rs) (Ends rs)
  told-read {rs} m = made (joined (map f s) (of [ w ]) m)
    where
      -- The one word is told, or nothing past the source's values is.
      word : ∀ {vs : List B} {rx} → Met (events s) rx → Ends rx → vs ≡ L.map f (values rx) → ∀ ws {us} → [ w ] ≡ ws ++ us → (Ends rs → ws ≡ [ w ])
           → values rs ≡ vs ++ ws → Told (values rs) (Ends rs)
      word mx ex refl []       _    n eq = some mx (λ e → empty (n e)) (trans eq (++-identityʳ _))
        where
          empty : [] ≡ [ w ] → ⊥
          empty ()
      word mx ex refl (_ ∷ []) refl _ eq = all mx ex eq

      made : Joined (map f s) (of [ w ]) rs → Told (values rs) (Ends rs)
      made (first n m₁ eq) = let (rx , mx , vals , _) = map-read f s m₁ in some mx n (trans eq vals)
      made (both (r₁ , m₁ , e₁ , refl) m₂ eq ends) =
        let (rx , mx , vals , ex) = map-read f s m₁ ; (_ , whole , full) = of-values [ w ] m₂ in
        word mx (ex e₁) vals _ whole (λ e → full (ends e)) eq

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
    fed (rx , mx , p , ended) = by (told-read just nothing s mx)
      where
        by : Told just nothing s (values rx) (Ends rx) → Out
        by (some {ry} my n′ eq) =
          ry , my , prefix-trans (concat-pre (subst (λ w → Prefix _≡_ (values rs) (stepped (filled n) [] w)) eq p)) (subst (Prefix _≡_ _) (sym (proj₂ most)) (prefix-self _ _)) , λ e → ⊥-elim (n′ (proj₁ (ended e)))
          where
            most = held-most n [] (values ry)
        by (all {ry} my ey eq) =
          ry , my , subst (Prefix _≡_ _) every (concat-pre p) , λ e → ey , trans (cong concat (proj₂ (ended e))) every
          where
            every : concat (stepped (filled n) [] (values rx)) ≡ values ry
            every = trans (cong (λ w → concat (stepped (filled n) [] w)) eq) (held-all n [] (values ry))

bufferCount-sizes : ∀ {A} n (s : SObs [] A) {rs} → Met (events (bufferCount n s)) rs → Sized (suc n) (values rs)
bufferCount-sizes n s {rs} m = fed (machine-read (filled n) [] (notices s) m)
  where
    fed : (Σ _ λ rx → Met (events (notices s)) rx × Prefix _≡_ (values rs) (stepped (filled n) [] (values rx)) × _) → Sized (suc n) (values rs)
    fed (rx , mx , p , _) = by (told-read just nothing s mx)
      where
        by : Told just nothing s (values rx) (Ends rx) → Sized (suc n) (values rs)
        by (some {ry} _ _ eq) = sized-pre n p (subst (λ w → Sized (suc n) (stepped (filled n) [] w)) (trans (++-identityʳ _) (sym eq)) (sized n [] (values ry) (inj₁ refl) z≤n))
        by (all {ry} _ _ eq)  = sized-pre n p (subst (λ w → Sized (suc n) (stepped (filled n) [] w)) (sym eq) (sized n [] (values ry) (inj₂ refl) z≤n))

------------------------------------------------------------------------
-- `takeWhile` with its failing value

-- Up to the first value that fails, and it.
through : ∀ {X : Set} → (X → Bool) → List X → List X
through p []       = []
through p (x ∷ xs) = if p x then x ∷ through p xs else [ x ]

module _ {A : Set} (p : A → Bool) where
  takeRows-values : ∀ {t : EmissionSet A} {c rx} → Run t c rx → values (takeRows true p rx) ≡ through p (values rx)
  takeRows-values []                        = refl
  takeRows-values (_∷_ {e = out a} _ run) with p a
  ... | true  = cong (a ∷_) (takeRows-values run)
  ... | false = refl
  takeRows-values (_∷_ {e = skip} _ run)    = takeRows-values run
  takeRows-values (_∷_ {e = pin _} _ run)   = takeRows-values run
  takeRows-values (_∷_ {e = end} (((x , _) , _) , _) run) with run-past-end x run
  ... | refl = refl

  Halted : Rows A → Set
  Halted rx = Ends rx ⊎ Any (λ a → p a ≡ false) (values rx)

  takeRows-ends : ∀ rx → Ends (takeRows true p rx) → Halted rx
  takeRows-ends ((q , out a) ∷ rx) i with p a in eq
  ... | false = inj₂ (here eq)
  takeRows-ends ((q , out a) ∷ rx) (there i) | true = Sum.map there there (takeRows-ends rx i)
  takeRows-ends ((q , end) ∷ rx)   _ = inj₁ (here refl)
  takeRows-ends ((q , skip) ∷ rx)  i = Sum.map₁ there (takeRows-ends rx i)
  takeRows-ends ((q , pin _) ∷ rx) i = Sum.map₁ there (takeRows-ends rx i)

  through-read : ∀ (s : SObs [] A) {rs} → Met (events (takeWhile true p s)) rs
    → Σ _ λ rx → Met (events s) rx × Prefix _≡_ (values rs) (through p (values rx)) × (Ends rs → Halted rx × values rs ≡ through p (values rx))
  through-read s {rs} m = laid (from (takeWhile-laid true p s) m)
    where
      laid : (Σ _ λ rx → Met (events s) rx × Prefix _≡_ rs (takeRows true p rx))
           → Σ _ λ rx → Met (events s) rx × Prefix _≡_ (values rs) (through p (values rx)) × (Ends rs → Halted rx × values rs ≡ through p (values rx))
      laid (rx , mx , q) = rx , mx , subst (Prefix _≡_ (values rs)) (takeRows-values mx) (prefix-values q) , ended
        where
          ended : Ends rs → Halted rx × values rs ≡ through p (values rx)
          ended e = takeRows-ends rx (subst Ends eq e) , trans (cong values eq) (takeRows-values mx)
            where eq = prefix-end (onto (takeWhile-laid true p s) mx) q e

values-timed : ∀ {A : Set} (rs : Rows A) → values rs ≡ L.map proj₂ (timed rs)
values-timed rs = map-∘ (outs rs)

filter-map : ∀ {X : Set} {p : X → Bool} (xs : List (ℕ × X)) → L.map proj₂ (filterᵇ (λ r → p (proj₂ r)) xs) ≡ filterᵇ p (L.map proj₂ xs)
filter-map []                       = refl
filter-map {p = p} ((_ , x) ∷ xs) with p x
... | true  = cong (x ∷_) (filter-map xs)
... | false = filter-map xs

-- A value shown is in a run.
shown-in : ∀ {A} (t : SObs [] A) {q a} → events t q (out a) → Σ _ λ rs → Met (events t) rs × a ∈ values rs
shown-in t {q} {a} x = let (rx , m) = reach (plain t) (simulated (plain t)) [] (seen-at (plain t) x tt) tt tt in
  rx ++ [ (q , out a) ] , m , ∈-map⁺ proj₂ (in-outs (∈-++⁺ʳ rx (here refl)))

stepped-pre : ∀ {S A B : Set} (f : S → A → S × List B) z {xs ys} → Prefix _≡_ xs ys → Prefix _≡_ (stepped f z xs) (stepped f z ys)
stepped-pre f z []                          = []
stepped-pre f z (_∷_ {a = a} refl p) = prefix-++ (proj₂ (f z a)) (stepped-pre f (proj₁ (f z a)) p)

------------------------------------------------------------------------
-- What is held between the words

module _ {A : Set} where
  private
    mine : Token A → Bool
    mine cut = false
    mine _   = true

    hold : List A → List (Token A) → List (List A)
    hold = stepped held

  -- Whatever the source told so far, some of it is held yet.
  hold-most : ∀ b ts (vs : List A) → filterᵇ mine ts ≡ L.map item vs → Σ _ λ rest → b ++ vs ≡ concat (hold b (through going ts)) ++ rest
  hold-most b []            []       _  = b , ++-identityʳ b
  hold-most b (item a ∷ ts) (_ ∷ vs) eq with ∷-injective eq
  ... | refl , eq′ = let (rest , e) = hold-most (b ∷ʳ a) ts vs eq′ in rest , trans (sym (++-assoc b [ a ] vs)) e
  hold-most b (cut ∷ ts)    vs       eq =
    let (rest , e) = hold-most [] ts vs eq in rest , trans (cong (b ++_) e) (sym (++-assoc b (concat (hold [] (through going ts))) rest))
  hold-most b (stop ∷ ts)   []       ()
  hold-most b (stop ∷ ts)   (_ ∷ _)  ()

  -- All of it leaves once the source is told to have completed.
  hold-all : ∀ b ts (vs : List A) → filterᵇ mine ts ≡ L.map item vs ++ [ stop ] → concat (hold b (through going ts)) ≡ b ++ vs
  hold-all b (item a ∷ ts) []       ()
  hold-all b (item a ∷ ts) (_ ∷ vs) eq with ∷-injective eq
  ... | refl , eq′ = trans (hold-all (b ∷ʳ a) ts vs eq′) (++-assoc b [ a ] vs)
  hold-all b (cut ∷ ts)    vs       eq = cong (b ++_) (hold-all [] ts vs eq)
  hold-all b (stop ∷ ts)   []       _  = refl
  hold-all b (stop ∷ ts)   (_ ∷ _)  ()

  unstopped : ∀ ts (vs : List A) → filterᵇ mine ts ≡ L.map item vs → ¬ Any (λ t → going t ≡ false) ts
  unstopped (item a ∷ ts) (_ ∷ vs) eq (there i) = unstopped ts vs (proj₂ (∷-injective eq)) i
  unstopped (cut ∷ ts)    vs       eq (there i) = unstopped ts vs eq i
  unstopped (stop ∷ ts)   []       ()
  unstopped (stop ∷ ts)   (_ ∷ _)  ()

  module _ {X : Set} (c : SObs [] X) (s : SObs [] A) where
    private
      lhs rhs : SObs [] (Token A)
      lhs = concatᵒ (map item s) (of [ stop ])
      rhs = map (λ _ → cut) c

      ours : ∀ {q a} → events lhs q (out a) → mine a ≡ true
      ours x = let (rs , m , i) = shown-in lhs x in lookup (by (told-read item stop s m)) i
        where
          items : ∀ vs → All (λ t → mine t ≡ true) (L.map item vs)
          items []       = []
          items (_ ∷ vs) = refl ∷ items vs

          by : ∀ {ts D} → Told item stop s ts D → All (λ t → mine t ≡ true) ts
          by (some {rx} _ _ refl) = items (values rx)
          by (all {rx} _ _ refl)  = All.++⁺ (items (values rx)) (refl ∷ [])

      theirs : ∀ {q a} → events rhs q (out a) → mine a ≡ false
      theirs (map-out _ , _) = refl

      Out : List (List A) → Set → Set
      Out bs done = Σ _ λ rs′ → Met (events s) rs′ × Prefix _≡_ (concat bs) (values rs′) × (done → Ends rs′ × concat bs ≡ values rs′)

    -- What a buffer made of a run of the tokens.
    held-read : ∀ {rs ry r₁} → Prefix _≡_ (values rs) (hold [] (through going (values ry)))
      → (Ends rs → (Ends ry ⊎ Any (λ t → going t ≡ false) (values ry)) × values rs ≡ hold [] (through going (values ry)))
      → values r₁ ≡ filterᵇ mine (values ry) → (Ends ry → Ends r₁) → Told item stop s (values r₁) (Ends r₁) → Out (values rs) (Ends rs)
    held-read {ry = ry} p ended eq e₁ (some {rz} mz n told) =
      rz , mz , prefix-trans (concat-pre p) (subst (Prefix _≡_ _) (sym (proj₂ most)) (prefix-self _ _)) , λ e → ⊥-elim (still (proj₁ (ended e)))
      where
        told′ = trans (sym eq) told
        most  = hold-most [] (values ry) (values rz) told′

        still : Ends ry ⊎ Any (λ t → going t ≡ false) (values ry) → ⊥
        still (inj₁ e) = n (e₁ e)
        still (inj₂ i) = unstopped (values ry) (values rz) told′ i
    held-read {ry = ry} p ended eq e₁ (all {rz} mz ez told) =
      rz , mz , subst (Prefix _≡_ _) every (concat-pre p) , λ e → ez , trans (cong concat (proj₂ (ended e))) every
      where
        every = hold-all [] (values ry) (values rz) (trans (sym eq) told)

    buffer-joins : ∀ {rs} → Met (events (buffer c s)) rs → Out (values rs) (Ends rs)
    buffer-joins {rs} m = tokened (machine-read held [] (tokens c s) m)
      where
        tokened : (Σ _ λ rx → Met (events (tokens c s)) rx × Prefix _≡_ (values rs) (hold [] (values rx)) × (Ends rs → Ends rx × values rs ≡ hold [] (values rx))) → Out (values rs) (Ends rs)
        tokened (rx , mx , p , e) = cut-off (through-read going (merge lhs rhs) mx)
          where
            cut-off : (Σ _ λ ry → Met (events (merge lhs rhs)) ry × Prefix _≡_ (values rx) (through going (values ry))
                        × (Ends rx → (Ends ry ⊎ Any (λ t → going t ≡ false) (values ry)) × values rx ≡ through going (values ry))) → Out (values rs) (Ends rs)
            cut-off (ry , my , q , e′) = sided (left-read mine lhs rhs ours theirs my)
              where
                sided : (Σ _ λ r₁ → Met (events lhs) r₁ × timed r₁ ≡ filterᵇ (λ r → mine (proj₂ r)) (timed ry) × (Ends ry → Ends r₁)) → Out (values rs) (Ends rs)
                sided (r₁ , m₁ , eq , e₁) = held-read {rs} {ry} {r₁} (prefix-trans p (stepped-pre held [] q))
                  (λ e″ → let (ex , eqx) = e e″ ; (ey , eqy) = e′ ex in ey , trans eqx (cong (hold []) eqy))
                  (trans (values-timed r₁) (trans (cong (L.map proj₂) eq) (trans (filter-map (timed ry)) (cong (filterᵇ mine) (sym (values-timed ry)))))) e₁ (told-read item stop s m₁)
