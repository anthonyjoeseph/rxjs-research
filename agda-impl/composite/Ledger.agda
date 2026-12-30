{-# OPTIONS --safe --guardedness #-}

-- COUNTING LANES BY THEIR REPORTS.  Every lane reports that it opened,
-- then what it says, then that it closed.  Given where each lane's
-- reports stand among the others', what a subscriber was shown is read
-- one row at a time, keeping a tally of the lanes opened and closed.
--
-- `Numbered`: lanes open in the order of their numbers, and one opens
-- only once enough before it have closed; never more than `n` are open.
-- `Lone`: a lane opens only once the last has closed.
-- `Newest`: a lane reports nothing once another has opened.
module composite.Ledger where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; pred; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (<-cmp; <-irrefl; ≤-trans; ≤-<-trans; +-suc; +-comm; +-cancelˡ-<; m≤n⇒m≤1+n; m<1+n⇒m<n∨m≡n; m<n⇒m<1+n; n<1+n; ≤-reflexive)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos)
open import denotation.EmissionSet using (out; skip; end; pin; EmissionSet; _≺_; _≼_)
open import denotation.Laws.Modulus using (≼-or-≻; ≼-split; ≼-refl; ≺-irrefl; ≺-trans; ≺→≼; ≼-≺-≺)
open import denotation.Laws.Worlds.Leaves using (out-inj)
open import denotation.Read using (After; Run; []; _∷_; Visible)
open import simultaneous.Layers using (run-past-end)
open import simultaneous.Relations using (values)
open import composite.Operators using (Report; opened; said; closed)
open import composite.Shapes using (AtMost; Latest; started)

private
  said≢opened : ∀ {A B : Set} {a c} {b : B} → said {A} a b ≡ opened c → ⊥
  said≢opened ()

  said≢closed : ∀ {A B : Set} {a c} {b : B} → said {A} a b ≡ closed c → ⊥
  said≢closed ()

  closed≢opened : ∀ {A B : Set} {a c : A} → closed {A} {B} a ≡ opened c → ⊥
  closed≢opened ()

-- Lanes named by `I`, and where in `t` each reports.
record Reports {A B : Set} (I : Set) (t : EmissionSet (Report A B)) : Set₁ where
  field
    Row     : I → Pos → Report A B → Set
    row-of  : ∀ {k r} → t k (out r) → Σ I λ i → Row i k r
    shown   : ∀ {k e i x r} → t k e → Visible e → Row i x r → x ≼ k → t x (out r)
    one-at  : ∀ {k r r′} → t k (out r) → t k (out r′) → r ≡ r′
    one-row : ∀ {i j k r r′} → Row i k r → Row j k r′ → i ≡ j

  Opens : I → Pos → Set
  Opens = λ i x → Σ A λ a → Row i x (opened a)

  Closes : I → Pos → Set
  Closes = λ i x → Σ A λ a → Row i x (closed a)

  field
    open-fun    : ∀ {i x y} → Opens i x → Opens i y → x ≡ y
    close-fun   : ∀ {i x y} → Closes i x → Closes i y → x ≡ y
    said-open   : ∀ {i k a b} → Row i k (said a b) → Σ Pos λ x → Row i x (opened a) × x ≺ k
    closed-open : ∀ {i k a} → Row i k (closed a) → Σ Pos λ x → Row i x (opened a) × x ≺ k
    said-close  : ∀ {i k a b y} → Row i k (said a b) → Closes i y → k ≺ y

-- A reader's place, moved to the next row it is shown.
module Step {A B I} {t : EmissionSet (Report A B)} (L : Reports I t) where
  open Reports L

  -- Met by a reader at `c`.
  Met? : Maybe Pos → Pos → Set
  Met? c x = ¬ After c x

  met-by : ∀ c {x y} → After c y → Met? c x → x ≺ y
  met-by nothing  aft m = ⊥-elim (m tt)
  met-by (just c) {x} {y} aft m = ≼-≺-≺ {x} {c} {y} m aft

  met-or : ∀ c x → Met? c x ⊎ After c x
  met-or nothing  x = inj₂ tt
  met-or (just c) x = ≼-or-≻ x c

  module Next {c y e} (y∈ : t y e) (vi : Visible e) (aft : After c y) (lst : ∀ {k e′} → t k e′ → Visible e′ → After c k → y ≼ k) where

    -- A report before the next row was met.
    old : ∀ {i x r} → Row i x r → x ≺ y → Met? c x
    old {x = x} w lt ax = lst (shown y∈ vi w (≺→≼ {x} {y} lt)) tt ax lt

    still : ∀ {x} → Met? c x → Met? (just y) x
    still {x} m = ≺→≼ {x} {y} (met-by c aft m)

    -- Met by now: met before, or the next row itself.
    newer : ∀ {i x r} → Row i x r → Met? (just y) x → Met? c x ⊎ x ≡ y
    newer {x = x} w m = [ (λ lt → inj₁ (old w lt)) , inj₂ ]′ (≼-split {x} {y} m)

    later : ∀ {i x r} → Row i x r → After c x → (x ≡ y → ⊥) → y ≺ x
    later {x = x} w ax ne = [ (λ le → ⊥-elim ([ (λ lt → old w lt ax) , ne ]′ (≼-split {x} {y} le))) , (λ lt → lt) ]′ (≼-or-≻ x y)

    -- The next row itself was not met.
    fresh : Met? c y → ⊥
    fresh m = m aft

  -- One place, one report.
  one-kind : ∀ {i k r r′} → t k (out r) → Row i k r′ → r ≡ r′
  one-kind {k = k} x w = one-at x (shown x tt w (≼-refl {k}))

------------------------------------------------------------------------
-- Numbered lanes, `n` at a time

-- At least `d` of the first `j` numbers.
data Some (P : ℕ → Set) : ℕ → ℕ → Set where
  none : Some P 0 0
  miss : ∀ {j d} → Some P j d → Some P (suc j) d
  hit  : ∀ {j d} → Some P j d → P j → Some P (suc j) (suc d)

-- These values were given to the lanes from `m` on.
data Given {A : Set} (Of : ℕ → A → Set) : ℕ → List A → Set where
  []  : ∀ {m} → Given Of m []
  _∷_ : ∀ {m a as} → Of m a → Given Of (suc m) as → Given Of m (a ∷ as)

module Numbered {A B} {t : EmissionSet (Report A B)} (L : Reports ℕ t) (n : ℕ)
  (order : ∀ {i j y} → Reports.Opens L j y → i < j → ¬ ¬ Σ Pos λ x → Reports.Opens L i x × x ≺ y)
  (full  : ∀ {j y} → Reports.Opens L j y → Σ ℕ λ d → Some (λ i → Σ Pos λ x → Reports.Closes L i x × x ≺ y) j d × j < n + d) where
  open Reports L
  open Step L

  -- `k` of the first `m` lanes have not been seen to close.
  data Live (c : Maybe Pos) : ℕ → ℕ → Set where
    nil  : Live c 0 0
    shut : ∀ {m k x} → Live c m k → Closes m x → Met? c x → Live c (suc m) k
    on   : ∀ {m k} → Live c m k → (∀ {x} → Closes m x → After c x) → Live c (suc m) (suc k)

  -- The first `m` have been seen to open, and no other.
  record At (c : Maybe Pos) (m k : ℕ) : Set where
    constructor at
    field
      begun : ∀ {i} → i < m → Σ Pos λ x → Opens i x × Met? c x
      only  : ∀ {i x} → Opens i x → Met? c x → i < m
      live  : Live c m k

  start : At nothing 0 0
  start = at (λ ()) (λ _ m → ⊥-elim (m tt)) nil

  -- Of the first `m`, those closed and those not.
  tally : ∀ {c m k d} {P : ℕ → Set} → (∀ {i} → P i → Σ Pos λ x → Closes i x × Met? c x) → Some P m d → Live c m k → d + k ≤ m
  tally g none nil                             = z≤n
  tally g (miss p) (shut l _ _)                = m≤n⇒m≤1+n (tally g p l)
  tally {k = suc k} {d} g (miss p) (on l _)    = ≤-trans (≤-reflexive (+-suc d k)) (s≤s (tally g p l))
  tally g (hit p _) (shut l _ _)               = s≤s (tally g p l)
  tally g (hit p q) (on l u)                   = let (_ , cl , m) = g q in ⊥-elim (m (u cl))

  open-one : ∀ {c m k j} → Live c m k → j < m → (∀ {x} → Closes j x → After c x) → 0 < k
  open-one (on _ _) _ _ = s≤s z≤n
  open-one {m = suc m} (shut l cl mt) lt u with m<1+n⇒m<n∨m≡n lt
  ... | inj₁ lt′  = open-one l lt′ u
  ... | inj₂ refl = ⊥-elim (mt (u cl))

  module _ {c y e} (y∈ : t y e) (vi : Visible e) (aft : After c y) (lst : ∀ {k e′} → t k e′ → Visible e′ → After c k → y ≼ k) where
    open Next {c} y∈ vi aft lst

    -- No lane closing here: the same are open.
    keep : ∀ {m k} → (∀ {i} → i < m → Closes i y → ⊥) → Live c m k → Live (just y) m k
    keep no nil            = nil
    keep no (shut l cl m)  = shut (keep (λ lt → no (m<n⇒m<1+n lt)) l) cl (still m)
    keep no (on {m} l u)   = on (keep (λ lt → no (m<n⇒m<1+n lt)) l) λ cl → later (proj₂ cl) (u cl) λ { refl → no (n<1+n m) cl }

    -- Lane `j` closing here: one fewer.
    drop : ∀ {m k j} → Closes j y → j < m → Live c m k → Σ ℕ λ k′ → k ≡ suc k′ × Live (just y) m k′
    drop {suc m} cl lt l with m<1+n⇒m<n∨m≡n lt
    drop {suc m} cl lt (shut l cl′ mt) | inj₂ refl = ⊥-elim (fresh (subst (Met? c) (close-fun cl′ cl) mt))
    drop {suc m} cl lt (on l u)        | inj₂ refl = _ , refl , shut (keep (λ {i} i<m cl′ → <-irrefl (one-row (proj₂ cl′) (proj₂ cl)) i<m) l) cl (≼-refl {y})
    drop {suc m} cl lt (shut l cl′ mt) | inj₁ lt′ = let (k′ , eq , l′) = drop cl lt′ l in k′ , eq , shut l′ cl′ (still mt)
    drop {suc m} {j = j} cl lt (on l u) | inj₁ lt′ = let (k′ , eq , l′) = drop cl lt′ l in
      suc k′ , cong suc eq , on l′ λ cl′ → later (proj₂ cl′) (u cl′) λ { refl → <-irrefl (one-row (proj₂ cl) (proj₂ cl′)) lt′ }

    -- A row where none opens leaves the lanes opened as they were.
    same : ∀ {m k k′} → (∀ {i} → Opens i y → ⊥) → At c m k → Live (just y) m k′ → At (just y) m k′
    same no a l = at (λ lt → let (x , op , mt) = At.begun a lt in x , op , still mt)
                     (λ op mt → [ At.only a op , (λ { refl → ⊥-elim (no op) }) ]′ (newer (proj₂ op) mt)) l

    -- The lane opening is the next in number.
    is-next : ∀ {m k j} → At c m k → Opens j y → j ≡ m
    is-next {m} {j = j} a op with <-cmp j m
    ... | tri≈ _ eq _ = eq
    ... | tri< lt _ _ = let (x , op′ , mt) = At.begun a lt in ⊥-elim (fresh (subst (Met? c) (open-fun op′ op) mt))
    ... | tri> _ _ gt = ⊥-elim (order op gt λ (x , op′ , lt) → <-irrefl refl (At.only a op′ (old (proj₂ op′) lt)))

    -- There was room for it.
    room-for : ∀ {m k} → At c m k → Opens m y → k < n
    room-for {m} {k} a op = let (d , so , lt) = full op in
      +-cancelˡ-< d k n (≤-<-trans (tally (λ (x , cl , lt) → x , cl , old (proj₂ cl) lt) so (At.live a)) (subst (m <_) (+-comm n d) lt))

    opening : ∀ {m k a} → At c m k → Row m y (opened a) → t y (out (opened a)) → At (just y) (suc m) (suc k)
    opening {m} {k} {a} s w x = at begun only (on (keep (λ _ cl → no-close cl) (At.live s)) λ cl → later-close cl)
      where
        no-close : ∀ {i} → Closes i y → ⊥
        no-close (_ , cl) with one-kind x cl
        ... | ()
        begun : ∀ {i} → i < suc m → Σ Pos λ x → Opens i x × Met? (just y) x
        begun lt with m<1+n⇒m<n∨m≡n lt
        ... | inj₁ lt′  = let (x , op , mt) = At.begun s lt′ in x , op , still mt
        ... | inj₂ refl = y , (a , w) , ≼-refl {y}
        only : ∀ {i x} → Opens i x → Met? (just y) x → i < suc m
        only {i} op mt with newer (proj₂ op) mt
        ... | inj₁ mt′  = m<n⇒m<1+n (At.only s op mt′)
        ... | inj₂ refl = subst (_< suc m) (one-row w (proj₂ op)) (n<1+n m)
        later-close : ∀ {z} → Closes m z → y ≺ z
        later-close {z} (_ , cl) = let (o , op , lt) = closed-open cl in subst (_≺ z) (open-fun (_ , op) (a , w)) lt

  -- What a subscriber is shown from here, `m` opened and `k` of them open.
  data Walk : ℕ → ℕ → List (Report A B) → Set where
    []    : ∀ {m k} → Walk m k []
    opens : ∀ {m k a rs} → k < n → (Σ Pos λ x → Row m x (opened a)) → Walk (suc m) (suc k) rs → Walk m k (opened a ∷ rs)
    says  : ∀ {m k a b rs} → 0 < k → Walk m k rs → Walk m k (said a b ∷ rs)
    shuts : ∀ {m k a rs} → Walk m k rs → Walk m (suc k) (closed a ∷ rs)

  walk : ∀ {c m k rs} → At c m k → Run t c rs → Walk m k (values rs)
  walk s [] = []
  walk s (_∷_ {e = skip} (_ , () , _) _)
  walk s (_∷_ {e = pin _} (_ , () , _) _)
  walk s (_∷_ {e = end} (((x , _) , _) , _) run) with run-past-end x run
  ... | refl = []
  walk {c} s (_∷_ {q = y} {e = out r} {rs} (((x , _) , _) , vi , aft , lst) run) = go (row-of x) x run
    where
      go : ∀ {r rs} → (Σ ℕ λ i → Row i y r) → t y (out r) → Run t (just y) rs → Walk _ _ (r ∷ values rs)
      go {opened a} (i , w) x run with is-next x vi aft lst s (a , w)
      ... | refl = opens (room-for x vi aft lst s (a , w)) (y , w) (walk (opening x vi aft lst s w x) run)
      go {said a b} (i , w) x run =
        let (z , op , lt) = said-open w in
        says (open-one (At.live s) (At.only s (a , op) (old op lt)) λ {z} cl → [ (λ m → ⊥-elim (≺-irrefl {y} (≺-trans {y} {z} {y} (said-close w cl) (met-by c aft m)))) , (λ a → a) ]′ (met-or c z))
             (walk (same x vi aft lst (λ (_ , op′) → said≢opened (one-kind x op′)) s (keep x vi aft lst (λ _ (_ , cl) → said≢closed (one-kind x cl)) (At.live s))) run)
        where open Next {c} x vi aft lst
      go {closed a} {rs} (i , w) x run = shutting (closed-open w)
        where
          open Next {c} x vi aft lst
          shutting : (Σ Pos λ z → Row i z (opened a) × z ≺ y) → Walk _ _ (closed a ∷ values rs)
          shutting (z , op , lt) with drop x vi aft lst (a , w) (At.only s (a , op) (old op lt)) (At.live s)
          ... | _ , refl , l = shuts (walk (same x vi aft lst (λ (_ , op′) → closed≢opened (one-kind x op′)) s l) run)

  -- NEVER MORE THAN `n` OPEN.
  bounded : ∀ {m k rs} → Walk m k rs → AtMost n k rs
  bounded []            = tt
  bounded (opens lt _ w) = lt , bounded w
  bounded (says lt w)   = lt , bounded w
  bounded (shuts w)     = s≤s z≤n , bounded w

  -- LANES OPEN IN ORDER.
  in-order : ∀ {m k rs} → Walk m k rs → Given (λ i a → Σ Pos λ x → Row i x (opened a)) m (started rs)
  in-order []           = []
  in-order (opens _ w r) = w ∷ in-order r
  in-order (says _ r)   = in-order r
  in-order (shuts r)    = in-order r

------------------------------------------------------------------------
-- One lane at a time

module Lone {A B I} {t : EmissionSet (Report A B)} (L : Reports I t)
  (lone : ∀ {i j x y} → Reports.Opens L i x → Reports.Opens L j y → x ≺ y → Σ Pos λ z → Reports.Closes L i z × z ≺ y) where
  open Reports L
  open Step L

  Shut : Maybe Pos → I → Set
  Shut c i = Σ Pos λ z → Closes i z × Met? c z

  -- Every lane seen to open has been seen to close, but perhaps one.
  data At (c : Maybe Pos) : ℕ → Set where
    idle : (∀ {i x} → Opens i x → Met? c x → Shut c i) → At c 0
    busy : ∀ {i x} → Opens i x → Met? c x → (∀ {z} → Closes i z → After c z)
         → (∀ {j x′} → Opens j x′ → Met? c x′ → j ≡ i ⊎ Shut c j) → At c 1

  start : At nothing 0
  start = idle λ _ m → ⊥-elim (m tt)

  walk : ∀ {c k rs} → At c k → Run t c rs → AtMost 1 k (values rs)
  walk s [] = tt
  walk s (_∷_ {e = skip} (_ , () , _) _)
  walk s (_∷_ {e = pin _} (_ , () , _) _)
  walk s (_∷_ {e = end} (((x , _) , _) , _) run) with run-past-end x run
  ... | refl = tt
  walk {c} s (_∷_ {q = y} {e = out r} (((x , _) , _) , vi , aft , lst) run) = go (row-of x) x s run
    where
      open Next {c} x vi aft lst

      hold : ∀ {i} → Shut c i → Shut (just y) i
      hold (z , cl , m) = z , cl , still m

      go : ∀ {r k rs} → (Σ I λ i → Row i y r) → t y (out r) → At c k → Run t (just y) rs → AtMost 1 k (r ∷ values rs)
      go {opened a} (i , w) x (busy op mt un _) run = let (z , cl , lt) = lone op (a , w) (met-by c aft mt) in ⊥-elim (old (proj₂ cl) lt (un cl))
      go {opened a} (i , w) x (idle all) run = s≤s z≤n , walk now run
        where
          now : At (just y) 1
          now = busy (a , w) (≼-refl {y}) (λ {z} (_ , cl) → let (o , op , lt) = closed-open cl in subst (_≺ z) (open-fun (_ , op) (a , w)) lt)
            λ op mt → [ (λ mt′ → inj₂ (hold (all op mt′))) , (λ { refl → inj₁ (one-row (proj₂ op) w) }) ]′ (newer (proj₂ op) mt)
      go {said a b} {rs = rs} (i , w) x s run = by (said-open w) s
        where
          over : Shut c i → ⊥
          over (v , cl , m) = ≺-irrefl {y} (≺-trans {y} {v} {y} (said-close w cl) (met-by c aft m))

          by : ∀ {k} → (Σ Pos λ z → Row i z (opened a) × z ≺ y) → At c k → AtMost 1 k (said a b ∷ values rs)
          by (z , op , lt) (idle all) = ⊥-elim (over (all (a , op) (old op lt)))
          by _ (busy op mt un all) = s≤s z≤n , walk (busy op (still mt) (λ cl → later (proj₂ cl) (un cl) λ { refl → said≢closed (one-kind x (proj₂ cl)) })
            λ op′ mt′ → [ (λ m → [ inj₁ , (λ h → inj₂ (hold h)) ]′ (all op′ m)) , (λ { refl → ⊥-elim (said≢opened (one-kind x (proj₂ op′))) }) ]′ (newer (proj₂ op′) mt′)) run
      go {closed a} {rs = rs} (i , w) x s run = by (closed-open w) s
        where
          gone : ∀ {v} → Closes i v → Met? c v → ⊥
          gone cl m = fresh (subst (Met? c) (close-fun cl (a , w)) m)

          by : ∀ {k} → (Σ Pos λ z → Row i z (opened a) × z ≺ y) → At c k → AtMost 1 k (closed a ∷ values rs)
          by (z , op , lt) (idle all) = ⊥-elim (gone (proj₁ (proj₂ (all (a , op) (old op lt)))) (proj₂ (proj₂ (all (a , op) (old op lt)))))
          by (z , op , lt) (busy {i₀} _ _ _ all) = s≤s z≤n , walk (idle λ op′ mt′ → shut op′ ([ (λ m → m) , (λ { refl → ⊥-elim (closed≢opened (one-kind x (proj₂ op′))) }) ]′ (newer (proj₂ op′) mt′))) run
            where
              own : i ≡ i₀ ⊎ Shut c i → i ≡ i₀
              own (inj₁ e)            = e
              own (inj₂ (_ , cl , m)) = ⊥-elim (gone cl m)

              shut : ∀ {j x′} → Opens j x′ → Met? c x′ → Shut (just y) j
              shut {j} op′ m = [ (λ e → subst (Shut (just y)) (trans (own (all (a , op) (old op lt))) (sym e)) (y , (a , w) , ≼-refl {y})) , hold ]′ (all op′ m)

------------------------------------------------------------------------
-- The newest lane alone

module Newest {A B I} {t : EmissionSet (Report A B)} (L : Reports I t)
  (cut  : ∀ {i j x y k r} → Reports.Opens L i x → Reports.Opens L j y → x ≺ y → Reports.Row L i k r → y ≺ k → ⊥) where
  open Reports L
  open Step L

  -- The lane last seen to open.
  data At (c : Maybe Pos) : Maybe A → Set where
    none : (∀ {i x} → Opens i x → After c x) → At c nothing
    last : ∀ {i x a} → Row i x (opened a) → Met? c x → (∀ {j x′} → Opens j x′ → Met? c x′ → x′ ≼ x) → At c (just a)

  start : At nothing nothing
  start = none λ _ → tt

  walk : ∀ {c m rs} → At c m → Run t c rs → Latest m (values rs)
  walk s [] = tt
  walk s (_∷_ {e = skip} (_ , () , _) _)
  walk s (_∷_ {e = pin _} (_ , () , _) _)
  walk s (_∷_ {e = end} (((x , _) , _) , _) run) with run-past-end x run
  ... | refl = tt
  walk {c} s (_∷_ {q = y} {e = out r} (((x , _) , _) , vi , aft , lst) run) = go (row-of x) x run
    where
      open Next {c} x vi aft lst

      -- A lane reporting now is the one last seen to open.
      its : ∀ {i a m r} → Row i y r → t y (out r) → (∀ {a} → r ≡ opened a → ⊥) → (Σ Pos λ z → Row i z (opened a) × z ≺ y) → At c m → m ≡ just a × At (just y) m
      its w x no (z , op , lt) (none all) = ⊥-elim (old op lt (all (_ , op)))
      its {i} {a} w x no (z , op , lt) (last {i₀} {x₀} {a₀} op₀ mt all) = by (≼-split {z} {x₀} (all (_ , op) (old op lt)))
        where
          by : z ≺ x₀ ⊎ z ≡ x₀ → just a₀ ≡ just a × At (just y) (just a₀)
          by (inj₁ lt′)  = ⊥-elim (cut (_ , op) (_ , op₀) lt′ w (met-by c aft mt))
          by (inj₂ refl) = cong just (sym (same-name (one-at (shown x tt op (≺→≼ {z} {y} lt)) (shown x tt op₀ (≺→≼ {z} {y} lt)))))
                         , last op₀ (still mt) λ op′ mt′ → [ all op′ , (λ { refl → ⊥-elim (no (one-kind x (proj₂ op′))) }) ]′ (newer (proj₂ op′) mt′)
            where
              same-name : opened a ≡ opened a₀ → a ≡ a₀
              same-name refl = refl

      go : ∀ {r rs} → (Σ I λ i → Row i y r) → t y (out r) → Run t (just y) rs → Latest _ (r ∷ values rs)
      go {opened a} (i , w) x run = walk (last w (≼-refl {y}) λ {_} {x′} op mt → mt) run
      go {said a b} (i , w) x run = let (e , s′) = its w x said≢opened (said-open w) s in e , walk s′ run
      go {closed a} (i , w) x run = let (e , s′) = its w x closed≢opened (closed-open w) s in e , walk s′ run
