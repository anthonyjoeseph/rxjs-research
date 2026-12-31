{-# OPTIONS --safe --guardedness #-}

-- BUFFERS HOLD EVERY VALUE ONCE.  A `bufferCount` is a machine over its
-- source's values and one word more at the completion, and what a machine
-- shows is a list function of what it was fed; so each law is a fact
-- about lists.
module composite.proof.buffer.Buffers where

open import Data.Bool using (Bool; true; false; T; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; _∷ʳ_; [_]; concat; length; filterᵇ)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ʳ)
open import Data.List.Properties using (++-assoc; ++-identityʳ; length-++; map-∘; map-id; map-++; ∷-injective)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
import Data.List.Relation.Unary.All.Properties as All
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; suc; _⊔_; _≤_; _<_; _≡ᵇ_; z≤n; s≤s; s≤s⁻¹)
open import Data.Nat.Properties using (≡ᵇ⇒≡; ≡⇒≡ᵇ; ≤∧≢⇒<; ≤-reflexive; +-comm; ≤-trans; n≤1+n; ⊔-identityʳ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
import Data.Sum as Sum
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)

open import Tree using (of; map; takeWhile; merge)
open import denotation.Position using (ix; last; _⊕_; root)
open import denotation.EmissionSet using (out; skip; end; pin; EmissionSet; map-out; map-skip; map-pin; map-end)
open import denotation.Read using (Run; []; _∷_)
open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import sobs.proof.common.Layers using (seen-at; run-past-end; prefix-end; prefix-values; laneRows)
open import library.Prefixes using (prefix-trans; prefix-ext; prefix-++; prefix-self)
open import library.Stamps using (Met; outs; outs-++; values; Ends)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.proof.common.Beside using (left-read)
open import composite.proof.common.Chain using (module Chain; in-outs; ends-snoc; later; at; Over)
open import composite.proof.common.Layout using (Rows; from; onto; begins; map-laid; mapRows; takeRows; takeWhile-laid)
open import composite.proof.common.Living using (live-of)
open import composite.proof.common.Onto using (chain-over)
open import composite.implementation.Operators using (concatᵒ; notices; machine; bufferCount; filled; buffer; tokens; Token; item; cut; stop; going; held)
open import composite.proof.flatMap.Turns using (values-timed; finished; over-finishes)
open import composite.proof.Runs using (Finishes; Live; timed)
open import composite.proof.Shapes using (Sized)
open import composite.proof.oneSource.Through using (ofRows; of-run; of-most; machineRows; machine-laid; lane-values)

------------------------------------------------------------------------
-- The values of the simplest programs

-- All of them at once.
instantly : ∀ {A : Set} → List A → List (ℕ × A)
instantly = L.map (0 ,_)

ofRows-timed : ∀ {A : Set} i (xs : List A) → timed (ofRows i xs) ≡ instantly xs
ofRows-timed i []       = refl
ofRows-timed i (x ∷ xs) = cong ((0 , x) ∷_) (ofRows-timed (suc i) xs)

timed-++ : ∀ {A : Set} (rs ss : Rows A) → timed (rs ++ ss) ≡ timed rs ++ timed ss
timed-++ rs ss = trans (cong at (outs-++ rs ss)) (map-++ _ (outs rs) (outs ss))

of-timed : ∀ {A} (xs : List A) {rx} → Met (events (of xs)) rx → Σ (List (ℕ × A)) λ ws → instantly xs ≡ timed rx ++ ws × (Ends rx → timed rx ≡ instantly xs)
of-timed xs {rx} m = begun (prefix-ext most)
  where
    most = of-most xs m

    begun : (Σ _ λ ws → ofRows 0 xs ≡ rx ++ ws) → Σ _ λ ws → instantly xs ≡ timed rx ++ ws × (Ends rx → timed rx ≡ instantly xs)
    begun (ws , eq) = timed ws , trans (sym (ofRows-timed 0 xs)) (trans (cong timed eq) (timed-++ rx ws)) ,
      λ e → trans (cong timed (prefix-end (of-run xs) most e)) (ofRows-timed 0 xs)

of-values : ∀ {A} (xs : List A) {rx} → Met (events (of xs)) rx → Σ (List A) λ ws → xs ≡ values rx ++ ws × (Ends rx → values rx ≡ xs)
of-values xs {rx} m = let (ws , eq , full) = of-timed xs m in
  L.map proj₂ ws , trans (sym (bare xs)) (trans (cong (L.map proj₂) eq) (trans (map-++ proj₂ (timed rx) ws) (cong (_++ L.map proj₂ ws) (sym (values-timed rx))))) ,
  λ e → trans (values-timed rx) (trans (cong (L.map proj₂) (full e)) (bare xs))
  where
    bare : ∀ {X : Set} (xs : List X) → L.map proj₂ (instantly xs) ≡ xs
    bare []       = refl
    bare (x ∷ xs) = cong (x ∷_) (bare xs)

module _ {A B : Set} (f : A → B) where
  -- A value put through, at its tick.
  apply : ℕ × A → ℕ × B
  apply r = proj₁ r , f (proj₂ r)

  mapRows-timed : ∀ {t : EmissionSet A} {c rx} → Run t c rx → timed (mapRows f rx) ≡ L.map apply (timed rx)
  mapRows-timed []                                          = refl
  mapRows-timed (_∷_ {e = out _} _ run)                     = cong (_ ∷_) (mapRows-timed run)
  mapRows-timed (_∷_ {e = skip} _ run)                      = mapRows-timed run
  mapRows-timed (_∷_ {e = pin _} _ run)                     = mapRows-timed run
  mapRows-timed (_∷_ {e = end} (((x , _) , _) , _) run) with run-past-end x run
  ... | refl = refl

  applied : ∀ ts → L.map proj₂ (L.map apply ts) ≡ L.map f (L.map proj₂ ts)
  applied ts = trans (sym (map-∘ ts)) (map-∘ ts)

  mapRows-values : ∀ {t : EmissionSet A} {c rx} → Run t c rx → values (mapRows f rx) ≡ L.map f (values rx)
  mapRows-values {rx = rx} run = trans (values-timed (mapRows f rx)) (trans (cong (L.map proj₂) (mapRows-timed run)) (trans (applied (timed rx)) (cong (L.map f) (sym (values-timed rx)))))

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

  map-read : ∀ (s : Unbatched [] A) {rs} → Met (events (map f s)) rs → Σ _ λ rx → Met (events s) rx × timed rs ≡ L.map apply (timed rx) × (Ends rs → Ends rx)
  map-read s m = laid (from (map-laid f s) m)
    where
      laid : ∀ {rs} → (Σ _ λ rx → Met (events s) rx × Prefix _≡_ rs (mapRows f rx)) → Σ _ λ rx → Met (events s) rx × timed rs ≡ L.map apply (timed rx) × (Ends rs → Ends rx)
      laid (rx , mx , p) = short (mapRows-begun rx p)
        where
          short : ∀ {rs} → (Σ _ λ rx′ → Prefix _≡_ rx′ rx × rs ≡ mapRows f rx′) → Σ _ λ rx → Met (events s) rx × timed rs ≡ L.map apply (timed rx) × (Ends rs → Ends rx)
          short (rx′ , p′ , refl) = rx′ , begins p′ mx , mapRows-timed (begins p′ mx) , mapRows-ends rx′

------------------------------------------------------------------------
-- One program after another

module _ {A : Set} (s t : Unbatched [] A) where

  -- What a run of `concatᵒ s t` is made of.
  data Joined (rs : Rows A) : Set where
    first : ∀ {r₁} → ¬ Ends rs → Met (events s) r₁ → timed rs ≡ timed r₁ → Joined rs
    both  : ∀ {vs d r₂} → Over s vs d → Met (events t) r₂ → timed rs ≡ vs ++ later d (timed r₂) → (Ends rs → Ends r₂) → Joined rs

  private
    f : Bool → Unbatched [] A
    f b = if b then s else t

    open Chain f (of (true ∷ false ∷ []))

    now : ∀ {X : Set} (xs : List (ℕ × X)) → later 0 xs ≡ xs
    now = map-id

    two : ∀ {vs bs u} → vs ≡ (0 , true) ∷ (0 , false) ∷ [] → Parts 0 vs bs u
        → Σ _ λ r₂ → Σ _ λ vs₁ → Σ ℕ λ d → Over s vs₁ d × Met (events t) r₂ × Ends r₂ × bs ≡ vs₁ ++ later d (timed r₂)
    two refl (_∷_ {vs = vs₁} {d = d} p ((r₂ , c₂ , m₂ , refl , _) ∷ [])) = _ , vs₁ , d , p , m₂ , ends-snoc r₂ ,
      cong₂ _++_ (now vs₁) (trans (++-identityʳ _) (cong (λ z → later z (timed (r₂ ++ [ (c₂ , end) ]))) (⊔-identityʳ d)))

    part : ∀ {rs r bs u t₀} as a {ws} → ¬ Ends rs → (0 , true) ∷ (0 , false) ∷ [] ≡ (as ∷ʳ (t₀ , a)) ++ ws → Parts 0 as bs u → Met (events (f a)) r
         → timed rs ≡ bs ++ later (u ⊔ t₀) (timed r) → Joined rs
    part []               _ n refl []                                 m eq = first n m (trans eq (now _))
    part (_ ∷ [])         _ n refl (_∷_ {vs = vs₁} {d = d} p [])      m eq =
      both p m (trans eq (cong₂ _++_ (trans (++-identityʳ _) (now vs₁)) (cong (λ z → later z _) (⊔-identityʳ d)))) (λ e → ⊥-elim (n e))
    part (_ ∷ _ ∷ [])     _ n ()   _                                  _ _
    part (_ ∷ _ ∷ _ ∷ _)  _ n ()   _                                  _ _

  joined : ∀ {rs} → Met (events (concatᵒ s t)) rs → Joined rs
  joined {rs} m = made (chain m)
    where
      made : Reads rs → Joined rs
      made (none refl)                                     = first (λ ()) [] refl
      made (within {as = as} {t₀} {a} n mx vals ps mr eq)  = let (ws , all , _) = of-timed _ mx in part as a n (trans all (cong (_++ ws) vals)) ps mr eq
      made (whole refl (rx , c , mx , refl , _) ps e _)    =
        let (_ , _ , all) = of-timed _ mx ; (_ , _ , _ , p , m₂ , e₂ , eq) = two (all (ends-snoc rx)) ps in both p m₂ (trans e eq) (λ _ → e₂)

------------------------------------------------------------------------
-- What a machine shows

stepped : ∀ {S A B : Set} → (S → A → S × List B) → S → List A → List B
stepped f z []       = []
stepped f z (a ∷ as) = proj₂ (f z a) ++ stepped f (proj₁ (f z a)) as

lane-ends : ∀ {B : Set} q i (ys : List B) {rs} → Ends (laneRows q i ys ++ rs) → Ends rs
lane-ends q i []       e         = e
lane-ends q i (y ∷ ys) (here ())
lane-ends q i (y ∷ ys) (there e) = lane-ends q (suc i) ys e

module _ {S A B : Set} (f : S → A → S × List B) where

  machine-values : ∀ {t : EmissionSet A} {c rx} z l → Run t c rx → values (machineRows f (z , l) rx) ≡ stepped f z (values rx)
  machine-values z l []                      = refl
  machine-values z l (_∷_ {q = q} {e = out a} {rs} _ run) =
    trans (lane-values q 0 (proj₂ (f z a)) (machineRows f (f z a) rs)) (cong (proj₂ (f z a) ++_) (machine-values (proj₁ (f z a)) (proj₂ (f z a)) run))
  machine-values z l (_∷_ {e = skip} _ run)  = machine-values z l run
  machine-values z l (_∷_ {e = pin _} _ run) = machine-values z l run
  machine-values z l (_∷_ {e = end} (((x , _) , _) , _) run) with run-past-end x run
  ... | refl = refl

  machine-ends : ∀ st rx → Ends (machineRows f st rx) → Ends rx
  machine-ends (z , l) ((q , out a) ∷ rx) e = there (machine-ends (f z a) rx (lane-ends q 0 (proj₂ (f z a)) e))
  machine-ends st      ((q , end) ∷ rx)   _ = here refl
  machine-ends st      ((q , skip) ∷ rx)  e = there (machine-ends st rx e)
  machine-ends st      ((q , pin _) ∷ rx) e = there (machine-ends st rx e)

  machine-read : ∀ z (s : Unbatched [] A) {rs} → Met (events (machine f z s)) rs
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

module _ {A B : Set} (f : A → B) (w : B) (s : Unbatched [] A) where
  -- What was told: some of the values, or all of them and the word.
  data Told (vs : List B) (done : Set) : Set where
    some : ∀ {rx} → Met (events s) rx → ¬ done → vs ≡ L.map f (values rx) → Told vs done
    all  : ∀ {rx} → Met (events s) rx → Ends rx → vs ≡ L.map f (values rx) ++ [ w ] → Told vs done

  -- The same with each at its tick, the word at some.
  data Timed (ts : List (ℕ × B)) (done : Set) : Set where
    some : ∀ {rx} → Met (events s) rx → ¬ done → ts ≡ L.map (apply f) (timed rx) → Timed ts done
    all  : ∀ {rx d} → Met (events s) rx → Ends rx → ts ≡ L.map (apply f) (timed rx) ++ [ (d , w) ] → Timed ts done

  told-timed : ∀ {rs} → Met (events (concatᵒ (map f s) (of [ w ]))) rs → Timed (timed rs) (Ends rs)
  told-timed {rs} m = made (joined (map f s) (of [ w ]) m)
    where
      -- The one word is told, or nothing past the source's values is.
      word : ∀ {vs d rx} → Met (events s) rx → Ends rx → vs ≡ L.map (apply f) (timed rx) → ∀ ws {us} → instantly [ w ] ≡ ws ++ us → (Ends rs → ws ≡ instantly [ w ])
           → timed rs ≡ vs ++ later d ws → Timed (timed rs) (Ends rs)
      word mx ex refl []       _    n eq = some mx (λ e → empty (n e)) (trans eq (++-identityʳ _))
        where
          empty : [] ≡ instantly [ w ] → ⊥
          empty ()
      word mx ex refl (_ ∷ []) refl _ eq = all mx ex eq

      made : Joined (map f s) (of [ w ]) rs → Timed (timed rs) (Ends rs)
      made (first n m₁ eq) = let (rx , mx , vals , _) = map-read f s m₁ in some mx n (trans eq vals)
      made (both (r₁ , c , m₁ , refl , _) m₂ eq ends) =
        let (rx , mx , vals , ex) = map-read f s m₁ ; (_ , whole , full) = of-timed [ w ] m₂ in
        word mx (ex (ends-snoc r₁)) vals _ whole (λ e → full (ends e)) eq

  told-read : ∀ {rs} → Met (events (concatᵒ (map f s) (of [ w ]))) rs → Told (values rs) (Ends rs)
  told-read {rs} m = bare (told-timed m)
    where
      vals : ∀ rx → L.map proj₂ (L.map (apply f) (timed rx)) ≡ L.map f (values rx)
      vals rx = trans (applied f (timed rx)) (cong (L.map f) (sym (values-timed rx)))

      bare : Timed (timed rs) (Ends rs) → Told (values rs) (Ends rs)
      bare (some {rx} mx n eq) = some mx n (trans (values-timed rs) (trans (cong (L.map proj₂) eq) (vals rx)))
      bare (all {rx} mx e eq)  = all mx e (trans (values-timed rs) (trans (cong (L.map proj₂) eq) (trans (map-++ proj₂ (L.map (apply f) (timed rx)) _) (cong (_++ [ w ]) (vals rx)))))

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

bufferCount-joins : ∀ {A} n (s : Unbatched [] A) {rs} → Met (events (bufferCount n s)) rs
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

live-map : ∀ {A B} (f : A → B) (s : Unbatched [] A) → Live s → Live (map f s)
live-map f s lv T = let (ks , h) = lv T in ks , λ { (map-out x , _) → h x ; (map-skip x , _) → h x ; (map-pin x , _) → h x ; (map-end x , _) → h x }

map-finishes : ∀ {A B} (f : A → B) (s : Unbatched [] A) {vs} → Finishes s vs → Finishes (map f s) (L.map f vs)
map-finishes f s (rs , m , e , refl) = _ , onto (map-laid f s) m , ended rs e , mapRows-values f m
  where
    ended : ∀ rx → Ends rx → Ends (mapRows f rx)
    ended ((_ , end) ∷ _)    _         = here refl
    ended ((_ , out _) ∷ rx) (there e) = there (ended rx e)
    ended ((_ , skip) ∷ rx)  (there e) = ended rx e
    ended ((_ , pin _) ∷ rx) (there e) = ended rx e

concat-finishes : ∀ {A} (s t : Unbatched [] A) {vs ws} → Live s → Live t → Finishes s vs → Finishes t ws → Finishes (concatᵒ s t) (vs ++ ws)
concat-finishes s t lvs lvt fs ft = go (finished s fs) (finished t ft)
  where
    f : Bool → Unbatched [] _
    f b = if b then s else t

    two : Unbatched [] Bool
    two = of (true ∷ false ∷ [])

    open Chain f two using ([]; _∷_)

    live : ∀ b → Live (f b)
    live true  = lvs
    live false = lvt

    go : ∀ {vs ws} → (Σ _ λ xs → Σ ℕ λ d → Over s xs d × L.map proj₂ xs ≡ vs) → (Σ _ λ ys → Σ ℕ λ e → Over t ys e × L.map proj₂ ys ≡ ws) → Finishes (concatᵒ s t) (vs ++ ws)
    go (xs , d , p , refl) (ys , e , q , refl) = subst (Finishes (concatᵒ s t)) same (over-finishes (concatᵒ s t) (chain-over f two (live-of _) (λ {_} {b} _ → live b) ((root ⊕ [ ix 0 ] , out true) ∷ (root ⊕ [ ix 1 ] , out false) ∷ [] , root ⊕ [ last ] , of-run _ , refl , refl) (p ∷ (q ∷ []))))
      where
        same : L.map proj₂ (later 0 xs ++ later (d ⊔ 0) ys ++ []) ≡ L.map proj₂ xs ++ L.map proj₂ ys
        same = trans (map-++ proj₂ (later 0 xs) _) (cong₂ _++_ (sym (map-∘ xs)) (trans (cong (L.map proj₂) (++-identityʳ _)) (sym (map-∘ ys))))

machine-finishes : ∀ {S A B} (f : S → A → S × List B) z (s : Unbatched [] A) {vs} → Finishes s vs → Finishes (machine f z s) (stepped f z vs)
machine-finishes f z s (rs , m , e , refl) = _ , onto (machine-laid f z s) m , ended (z , []) rs e , machine-values f z [] m
  where
    past : ∀ {B : Set} q i (ys : List B) {rs} → Ends rs → Ends (laneRows q i ys ++ rs)
    past q i []       e = e
    past q i (_ ∷ ys) e = there (past q (suc i) ys e)

    ended : ∀ st rx → Ends rx → Ends (machineRows f st rx)
    ended (z , l) ((q , out a) ∷ rx) (there e)  = past q 0 (proj₂ (f z a)) (ended (f z a) rx e)
    ended st      ((q , end) ∷ rx)   _          = here refl
    ended st      ((q , skip) ∷ rx)  (there e)  = ended st rx e
    ended st      ((q , pin _) ∷ rx) (there e)  = ended st rx e

bufferCount-finishes : ∀ {A} n (s : Unbatched [] A) {vs} → Live s → Finishes s vs → Σ _ λ bs → Finishes (bufferCount n s) bs × concat bs ≡ vs
bufferCount-finishes n s {vs} lv fin = _ , machine-finishes (filled n) [] (notices s) (concat-finishes (map just s) (of [ nothing ]) (live-map just s lv) (live-of _) (map-finishes just s fin) (_ , of-run _ , there (here refl) , refl)) , held-all n [] vs

bufferCount-sizes : ∀ {A} n (s : Unbatched [] A) {rs} → Met (events (bufferCount n s)) rs → Sized (suc n) (values rs)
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

  through-read : ∀ (s : Unbatched [] A) {rs} → Met (events (takeWhile true p s)) rs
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

filter-map : ∀ {X : Set} {p : X → Bool} (xs : List (ℕ × X)) → L.map proj₂ (filterᵇ (λ r → p (proj₂ r)) xs) ≡ filterᵇ p (L.map proj₂ xs)
filter-map []                       = refl
filter-map {p = p} ((_ , x) ∷ xs) with p x
... | true  = cong (x ∷_) (filter-map xs)
... | false = filter-map xs

-- A value shown is in a run.
shown-in : ∀ {A} (t : Unbatched [] A) {q a} → events t q (out a) → Σ _ λ rs → Met (events t) rs × a ∈ values rs
shown-in t {q} {a} x = let (rx , m) = reach (plain t) (simulated (plain t)) [] (seen-at (plain t) x tt) tt tt in
  rx ++ [ (q , out a) ] , m , ∈-map⁺ proj₂ (in-outs (∈-++⁺ʳ rx (here refl)))

stepped-pre : ∀ {S A B : Set} (f : S → A → S × List B) z {xs ys} → Prefix _≡_ xs ys → Prefix _≡_ (stepped f z xs) (stepped f z ys)
stepped-pre f z []                          = []
stepped-pre f z (_∷_ {a = a} refl p) = prefix-++ (proj₂ (f z a)) (stepped-pre f (proj₁ (f z a)) p)

------------------------------------------------------------------------
-- What is held between the words

module _ {A : Set} where
  -- The source's own words.
  mine : Token A → Bool
  mine cut = false
  mine _   = true

  private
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

  module _ {X : Set} (c : Unbatched [] X) (s : Unbatched [] A) where
    -- The source's words, and the notifier's.
    lhs rhs : Unbatched [] (Token A)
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

    private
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
