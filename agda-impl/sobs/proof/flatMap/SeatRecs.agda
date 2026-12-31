{-# OPTIONS --safe --guardedness #-}

-- A SEATING'S RECORDS, BUILT ENTRY BY ENTRY (`Recs`): each entry's
-- records read against those of the entries before it.  A record is
-- tagged with its entry's value (`recsT`), and every tagged record is one
-- an entry built at its place in the list, against the records before
-- that place.
--
-- The bounded merge's listing grows its levels in order (`levels-rising`),
-- so an entry of a lower level lies before every entry of a higher one
-- (`rising-before`); and a lane's start is one position (`starts-unique`).
module sobs.proof.flatMap.SeatRecs where

open import Data.List using (List; []; _∷_; _++_; [_]) renaming (map to mapL)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-map⁺; ∈-map⁻)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
import Data.Maybe as M
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _∸_)
open import Data.Nat.Properties using (≤-refl; n≤1+n; ≤-trans; <⇒≱; <-irrefl)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Data.List.Properties using (++-assoc; ++-identityʳ; map-++)

open import denotation.Position using (Pos; ix; _⊕_; _≟ᵖ_)
open import Relation.Nullary using (yes; no)
open import denotation.EmissionSet using (EmissionSet; Den; _≺_; out; skip; end; pin; module Bounded)
open import denotation.Laws.Modulus using (≺-trans; ≼-≺-≺; ≼-or-≻; ≼-split)
open import quickcheck.Tabled using (Row; Listed; mapM; values; rows; module BoundedL; module Order)
open import quickcheck.Tabled.Exact.Base using (bind⁻)
open import library.TableKit using (TR)
open import sobs.proof.flatMap.TableFlat using (module TabRows)
open TabRows using (endIn; endsAt)

------------------------------------------------------------------------
-- A list rising in its levels

Rising : ∀ {X : Set} → List (ℕ × X) → Set
Rising []       = ⊤
Rising (x ∷ xs) = All (λ y → proj₁ x ≤ proj₁ y) xs × Rising xs

-- What follows an element lies at its level or past.
rising-split : ∀ {X : Set} pre {x : ℕ × X} {post y} → Rising (pre ++ x ∷ post) → y ∈ post → proj₁ x ≤ proj₁ y
rising-split []        (al , _) m = All.lookup al m
rising-split (_ ∷ pre) (_ , r)  m = rising-split pre r m

-- An element of a lower level lies before.
rising-before : ∀ {X : Set} pre {x : ℕ × X} {post y} → Rising (pre ++ x ∷ post) → y ∈ (pre ++ x ∷ post) → proj₁ y < proj₁ x → y ∈ pre
rising-before pre r m lt with ∈-++⁻ pre m
... | inj₁ h          = h
... | inj₂ (here refl) = ⊥-elim (<-irrefl refl lt)
... | inj₂ (there h)   = ⊥-elim (<⇒≱ lt (rising-split pre r h))

-- A member, the list split at it.
split : ∀ {ℓ} {X : Set ℓ} {x : X} xs → x ∈ xs → Σ (List X) λ pre → Σ (List X) λ post → xs ≡ pre ++ x ∷ post
split (_ ∷ xs) (here refl) = [] , xs , refl
split (y ∷ xs) (there m) with split xs m
... | pre , post , refl = y ∷ pre , post , refl

-- A member of an optional singleton.
maybe-∈ : ∀ {ℓ ℓ′} {X : Set ℓ′} {Y : Set ℓ} {g : X → Y} (m : Maybe X) {y} → y ∈ maybe′ (λ x → g x ∷ []) [] m
        → Σ X λ x → m ≡ just x × y ≡ g x
maybe-∈ (just x) (here refl) = x , refl , refl
maybe-∈ (just x) (there ())
maybe-∈ nothing  ()

-- Nothing is not something.
no-just : ∀ {ℓ} {X : Set ℓ} {x : X} → nothing ≡ just x → ⊥
no-just ()

-- An end among some rows is found.
mutual
  endIn-some : ∀ {X : Set} (rs : List (Row X)) {c} → (c , end) ∈ rs → Σ ((c , end) ∈ rs) λ m → endIn rs c ≡ just m
  endIn-some ((k , out _) ∷ rs) (here ())
  endIn-some ((k , out _) ∷ rs) (there m) = there-of rs m
  endIn-some ((k , skip) ∷ rs)  (here ())
  endIn-some ((k , skip) ∷ rs)  (there m) = there-of rs m
  endIn-some ((k , pin _) ∷ rs) (here ())
  endIn-some ((k , pin _) ∷ rs) (there m) = there-of rs m
  endIn-some ((k , end) ∷ rs) {c} m with k ≟ᵖ c
  ... | yes refl = here refl , refl
  endIn-some ((k , end) ∷ rs) (here refl) | no ne = ⊥-elim (ne refl)
  endIn-some ((k , end) ∷ rs) (there m)   | no ne = there-of rs m

  there-of : ∀ {X : Set} {r : Row X} (rs : List (Row X)) {c} → (c , end) ∈ rs → Σ ((c , end) ∈ (r ∷ rs)) λ m → M.map there (endIn rs c) ≡ just m
  there-of rs m = there (proj₁ (endIn-some rs m)) , cong (M.map there) (proj₂ (endIn-some rs m))

-- A table's end is found.
endsAt-some : ∀ {X : Set} {m : Maybe (Listed X)} {c} → TR m c end → Σ (TR m c end) λ x → endsAt m c ≡ just x
endsAt-some {X} {c = c} (Lx , refl , r) = (Lx , refl , proj₁ E) , cong (M.map g) (proj₂ E)
  where
    E = endIn-some (rows Lx) r
    g : (c , end) ∈ rows Lx → TR (just Lx) c end
    g e = Lx , refl , e

module LevelsRise {A B : Set} (n : ℕ) (ln : A → Pos → Maybe (Listed B)) (o : Listed A) where
  open BoundedL n ln o using (Entry; entry; endsOf; levels)

  private
    same : ∀ i (gs : List Entry) → All (λ y → i ≤ proj₁ y) (mapL (i ,_) gs)
    same i []       = []
    same i (g ∷ gs) = ≤-refl ∷ same i gs

    rise : ∀ i (gs : List Entry) {rest} → All (λ y → suc i ≤ proj₁ y) rest → Rising rest → Rising (mapL (i ,_) gs ++ rest)
    rise i []       al r = r
    rise i (g ∷ gs) al r = ++⁺ (same i gs) (All.map (≤-trans (n≤1+n i)) al) , rise i gs al r

  -- The listing's levels rise from the first.
  levels-rising : ∀ K i ess vs {G} → levels K i ess vs ≡ just G → All (λ y → i ≤ proj₁ y) G × Rising G
  levels-rising zero    i ess vs refl = [] , tt
  levels-rising (suc K) i ess vs e with bind⁻ {m = mapM (entry i ess) vs} e
  ... | gs , _ , e′ with bind⁻ {m = levels K (suc i) (endsOf gs ∷ ess) (Order.after (values (rows o)) vs)} e′
  ... | rest , er , refl =
    let (al , r) = levels-rising K (suc i) (endsOf gs ∷ ess) (Order.after (values (rows o)) vs) er
    in ++⁺ (same i gs) (All.map (≤-trans (n≤1+n i)) al) , rise i gs al r

------------------------------------------------------------------------
-- A lane's start is one position

module StartsOne {A B : Set} (n : ℕ) (f : A → Den B) (o : EmissionSet A) where
  open Bounded n f o using (Kth; Starts; room; freed; queued; Sched; Ends)

  kth-mono : ∀ {P Q : Pos → Set} → (∀ {c} → P c → Q c) → ∀ ls k → Kth P ls k → Kth Q ls k
  kth-mono g []       k       ()
  kth-mono g (l ∷ ls) zero    (inj₁ (c , lc , pc))        = inj₁ (c , lc , g pc)
  kth-mono g (l ∷ ls) zero    (inj₂ k′)                   = inj₂ (kth-mono g ls zero k′)
  kth-mono g (l ∷ ls) (suc k) (inj₁ ((c , lc , pc) , k′)) = inj₁ ((c , lc , g pc) , kth-mono g ls k k′)
  kth-mono g (l ∷ ls) (suc k) (inj₂ k′)                   = inj₂ (kth-mono g ls (suc k) k′)

  starts-unique : ∀ {i q ls s s′} → Starts i q ls s → Starts i q ls s′ → s ≡ s′
  starts-unique (room _)    (room _)    = refl
  starts-unique (room _)    (freed _ _) = refl
  starts-unique (freed _ _) (room _)    = refl
  starts-unique (freed _ _) (freed _ _) = refl
  starts-unique (room lt) (queued le _ _ _ _) = ⊥-elim (<⇒≱ lt le)
  starts-unique (queued le _ _ _ _) (room lt) = ⊥-elim (<⇒≱ lt le)
  starts-unique {i} {q} {ls} (freed _ kq) (queued {c} _ qc _ _ nk) = ⊥-elim (nk (kth-mono (λ {c′} h → ≺-trans {c′} {q} {c} h qc) ls (i ∸ n) kq))
  starts-unique {i} {q} {ls} (queued {c} _ qc _ _ nk) (freed _ kq) = ⊥-elim (nk (kth-mono (λ {c′} h → ≺-trans {c′} {q} {c} h qc) ls (i ∸ n) kq))
  starts-unique {i} {ls = ls} (queued {c} _ _ _ kc nc) (queued {c′} _ _ _ kc′ nc′) with ≼-or-≻ c c′
  ... | inj₂ lt = ⊥-elim (nc (kth-mono (λ {x} h → ≼-≺-≺ {x} {c′} {c} h lt) ls (i ∸ n) kc′))
  ... | inj₁ le with ≼-split {c} {c′} le
  ...   | inj₂ refl = refl
  ...   | inj₁ lt   = ⊥-elim (nc′ (kth-mono (λ {x} h → ≼-≺-≺ {x} {c} {c′} h lt) ls (i ∸ n) kc))

  -- A start at the value's own row, or queued at an end of a lane before.
  start-shape : ∀ {i q ls s} → Starts i q ls s → s ≡ q ⊕ [ ix 1 ] ⊎ Σ Pos λ c → s ≡ c ⊕ [ ix 1 ] × q ≺ c × Kth (_≡ c) ls 0
  start-shape (room _)               = inj₁ refl
  start-shape (freed _ _)            = inj₁ refl
  start-shape (queued {c} _ qc k₀ _ _) = inj₂ (c , refl , qc , k₀)

  -- A start is a second child.
  start-pos : ∀ {i q ls s} → Starts i q ls s → Σ Pos λ c → s ≡ c ⊕ [ ix 1 ]
  start-pos {q = q} (room _)    = q , refl
  start-pos {q = q} (freed _ _) = q , refl
  start-pos (queued {c} _ _ _ _ _) = c , refl

  -- An end among the lanes before lane j is one of a lower lane's.
  sched-end : ∀ j {c} → Kth (_≡ c) (Sched j) 0 → Σ ℕ λ j′ → j′ < j × Ends j′ (Sched j′) c
  sched-end zero    ()
  sched-end (suc j) (inj₁ (_ , e , refl)) = j , ≤-refl , e
  sched-end (suc j) (inj₂ k) = let (j′ , lt , e) = sched-end j k in j′ , ≤-trans lt (n≤1+n j) , e

------------------------------------------------------------------------
-- Records entry by entry

module Recs {A L : Set} {ℓ} {Rec : Set ℓ} (one : Pos → A → List Rec → Pos × L → List Rec) where
  Entry : Set
  Entry = ℕ × Pos × A × List (Pos × L)

  -- Some lists' records, one after another.
  cmap : ∀ {X : Set} → (X → List Rec) → List X → List Rec
  cmap g []       = []
  cmap g (x ∷ xs) = g x ++ cmap g xs

  cm⁺ : ∀ {X : Set} {g : X → List Rec} {xs x y} → x ∈ xs → y ∈ g x → y ∈ cmap g xs
  cm⁺ {xs = x ∷ xs} (here refl) h = ∈-++⁺ˡ h
  cm⁺ {g = g} {xs = x ∷ xs} (there m) h = ∈-++⁺ʳ (g x) (cm⁺ {g = g} m h)

  cm⁻ : ∀ {X : Set} {g : X → List Rec} {xs y} → y ∈ cmap g xs → Σ X λ x → x ∈ xs × y ∈ g x
  cm⁻ {g = g} {xs = x ∷ xs} m with ∈-++⁻ (g x) m
  ... | inj₁ h = x , here refl , h
  ... | inj₂ h with cm⁻ {g = g} {xs = xs} h
  ...   | x′ , m′ , h′ = x′ , there m′ , h′

  -- An entry's records, against those before it.
  new : List Rec → Entry → List Rec
  new acc (_ , q , a , ss) = cmap (one q a acc) ss

  recs : List Entry → List Rec → List Rec
  recs []       acc = acc
  recs (e ∷ es) acc = recs es (acc ++ new acc e)

  -- The same records, each tagged with its entry's value.
  recsT : List Entry → List Rec → List (Pos × Rec)
  recsT []                     acc = []
  recsT ((j , q , a , ss) ∷ es) acc = mapL (q ,_) (new acc (j , q , a , ss)) ++ recsT es (acc ++ new acc (j , q , a , ss))

  -- Records only accrue.
  recs-⊇ : ∀ es {acc R} → R ∈ acc → R ∈ recs es acc
  recs-⊇ []       m = m
  recs-⊇ (e ∷ es) m = recs-⊇ es (∈-++⁺ˡ m)

  recs-++ : ∀ pre {es acc} → recs (pre ++ es) acc ≡ recs es (recs pre acc)
  recs-++ []        = refl
  recs-++ (e ∷ pre) = recs-++ pre

  -- An entry's record, built at its place, is among the records.
  one-∈ : ∀ pre {post j q a ss acc sl R} → sl ∈ ss → R ∈ one q a (recs pre acc) sl → R ∈ recs (pre ++ (j , q , a , ss) ∷ post) acc
  one-∈ pre {post} {j} {q} {a} {ss} {acc} m h rewrite recs-++ pre {(j , q , a , ss) ∷ post} {acc} =
    recs-⊇ post (∈-++⁺ʳ (recs pre acc) (cm⁺ {g = one q a (recs pre acc)} {xs = ss} m h))

  -- A tagged record is one its value's entry built, at its place.
  Built : List Entry → List Rec → Pos → Rec → Set ℓ
  Built es acc q R = Σ (List Entry) λ pre → Σ ℕ λ j → Σ A λ a → Σ (List (Pos × L)) λ ss → Σ (List Entry) λ post
    → es ≡ pre ++ (j , q , a , ss) ∷ post × Σ (Pos × L) λ sl → sl ∈ ss × R ∈ one q a (recs pre acc) sl

  recsT-⁻ : ∀ es {acc q R} → (q , R) ∈ recsT es acc → Built es acc q R
  recsT-⁻ ((j , q , a , ss) ∷ es) {acc} m with ∈-++⁻ (mapL (q ,_) (new acc (j , q , a , ss))) m
  ... | inj₁ h with ∈-map⁻ (q ,_) h
  ...   | R , hR , refl with cm⁻ {g = one q a acc} {xs = ss} hR
  ...     | sl , sm , h′ = [] , j , a , ss , es , refl , sl , sm , h′
  recsT-⁻ ((j , q , a , ss) ∷ es) {acc} m | inj₂ h with recsT-⁻ es h
  ... | pre , j′ , a′ , ss′ , post , refl , sl , sm , h′ = (j , q , a , ss) ∷ pre , j′ , a′ , ss′ , post , refl , sl , sm , h′

  recsT-⁺ : ∀ pre {post j q a ss acc sl R} → sl ∈ ss → R ∈ one q a (recs pre acc) sl → (q , R) ∈ recsT (pre ++ (j , q , a , ss) ∷ post) acc
  recsT-⁺ [] {q = q} {a} {ss} {acc} m h = ∈-++⁺ˡ (∈-map⁺ (q ,_) (cm⁺ {g = one q a acc} {xs = ss} m h))
  recsT-⁺ ((j′ , q′ , a′ , ss′) ∷ pre) {acc = acc} m h = ∈-++⁺ʳ (mapL (q′ ,_) (new acc (j′ , q′ , a′ , ss′))) (recsT-⁺ pre m h)

  untag : ∀ (q : Pos) (xs : List Rec) → mapL proj₂ (mapL (q ,_) xs) ≡ xs
  untag q []       = refl
  untag q (x ∷ xs) = cong (x ∷_) (untag q xs)

  -- The records, untagged: those before, then the tagged ones.
  recs-T : ∀ es acc → recs es acc ≡ acc ++ mapL proj₂ (recsT es acc)
  recs-T []                     acc = sym (++-identityʳ acc)
  recs-T ((j , q , a , ss) ∷ es) acc =
    trans (recs-T es (acc ++ nw))
      (trans (++-assoc acc nw (mapL proj₂ (recsT es (acc ++ nw))))
        (cong (acc ++_) (trans (cong (_++ mapL proj₂ (recsT es (acc ++ nw))) (sym (untag q nw)))
                               (sym (map-++ proj₂ (mapL (q ,_) nw) (recsT es (acc ++ nw)))))))
    where nw = new acc (j , q , a , ss)
