{-# OPTIONS --safe --guardedness #-}

-- WHERE EVERY STARTED COLD IS.  A cold is named by the path to its leaf,
-- and no step of the machine moves one or drops one: unsubscribing marks
-- it, and a lane is only ever added after the last.  So a path handed to
-- a cold as it started finds it for the rest of the run (`Kept`),
-- and the one way the list grows is by a cold started (`around`).
module operation.Places (C : Set → Set₁) (L : Set → Set) where

open import Data.Bool using (Bool; true; false; not; _∨_; if_then_else_)
open import Data.List using (List; []; _∷_; [_]; _++_; _ʳ++_; length; reverse)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)
open import Data.List.Properties using (++-assoc; ++-identityʳ; reverse-involutive)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; pred; _+_; _<ᵇ_; _≡ᵇ_)
open import Data.Nat.Properties using (+-identityʳ; +-suc)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤)
open import Level using (Lift) renaming (suc to lsuc; zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import Tree using (Obs; mergeᶠ; switchᶠ; exhaustᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos)
import operation.Observable as O
open O.Shape C L

-- A started cold, and its path.
Place : Set₁
Place = List ℕ × Σ Set L

mutual
  places : ∀ {Γ A} → List ℕ → St Γ A → List Place
  places π (coldS b l)               = [ (π , _ , l) ]
  places π (mapS f s)                = places (π ++ [ 0 ]) s
  places π (scanS f z s)             = places (π ++ [ 0 ]) s
  places π (cutS l a s)              = places (π ++ [ 0 ]) s
  places π (lnS b s)                 = places (π ++ [ 0 ]) s
  places π (takeS i q w s)           = places (π ++ [ 0 ]) s
  places π (flatS op f ω d n q o ls) = places (π ++ [ 0 ]) o ++ placesL π 1 ls
  places π (connS k o b)             = places (π ++ [ 0 ]) o ++ places (π ++ [ 1 ]) b
  places π _                         = []

  placesL : ∀ {Γ A} → List ℕ → ℕ → List (St Γ A) → List Place
  placesL π i []       = []
  placesL π i (s ∷ ls) = places (π ++ [ i ]) s ++ placesL π (suc i) ls

-- A run's, from the root.
everyK : ∀ {R} → Conf R → List Place
everyK k = places [] (plug (Conf.ctx k) (Conf.foc k))

------------------------------------------------------------------------
-- Around a hole

before after : ∀ {R Γ A} → Ctx R Γ A → List Place
before top                                 = []
before (inMap f c)                         = before c
before (inScan f z c)                      = before c
before (inCut l a c)                       = before c
before (inLn b c)                          = before c
before (inTake i p w c)                    = before c
before (inOuter op f ω d n q ls c)         = before c
before (inLanes op f ω d n q o pre post c) = before c ++ places (dirs c ++ [ 0 ]) o ++ placesL (dirs c) 1 (pre ʳ++ [])
before (inSrc k b c)                       = before c
before (inBody k o c)                      = before c ++ places (dirs c ++ [ 0 ]) o

after top                                 = []
after (inMap f c)                         = after c
after (inScan f z c)                      = after c
after (inCut l a c)                       = after c
after (inLn b c)                          = after c
after (inTake i p w c)                    = after c
after (inOuter op f ω d n q ls c)         = placesL (dirs c) 1 ls ++ after c
after (inLanes op f ω d n q o pre post c) = placesL (dirs c) (suc (suc (length pre))) post ++ after c
after (inSrc k b c)                       = places (dirs c ++ [ 1 ]) b ++ after c
after (inBody k o c)                      = after c

private
  -- Lanes kept nearest first.
  rev : ∀ {Γ A} π i (pre : List (St Γ A)) ls → placesL π i (pre ʳ++ ls) ≡ placesL π i (pre ʳ++ []) ++ placesL π (length pre + i) ls
  rev π i []        ls = refl
  rev π i (t ∷ pre) ls =
    trans (rev π i pre (t ∷ ls))
      (trans (cong (λ z → placesL π i (pre ʳ++ []) ++ z ++ placesL π (suc (length pre + i)) ls) (sym (++-identityʳ _)))
        (trans (sym (++-assoc (placesL π i (pre ʳ++ [])) _ _)) (cong (_++ placesL π (suc (length pre + i)) ls) (sym (rev π i pre (t ∷ []))))))

  one-more : ∀ n → n + 1 ≡ suc n
  one-more n = trans (+-suc n 0) (cong suc (+-identityʳ n))

  in-assoc : ∀ (b x y z a : List Place) → b ++ (x ++ y ++ z) ++ a ≡ (b ++ x) ++ y ++ z ++ a
  in-assoc b x y z a = trans (cong (b ++_) (trans (++-assoc x (y ++ z) a) (cong (x ++_) (++-assoc y z a)))) (sym (++-assoc b x (y ++ z ++ a)))

-- Filling a hole leaves every other cold where it was.
around : ∀ {R Γ A} (c : Ctx R Γ A) s → places [] (plug c s) ≡ before c ++ places (dirs c) s ++ after c
around top                                 s = sym (++-identityʳ _)
around (inMap f c)                         s = around c (mapS f s)
around (inScan f z c)                      s = around c (scanS f z s)
around (inCut l a c)                       s = around c (cutS l a s)
around (inLn b c)                          s = around c (lnS b s)
around (inTake i p w c)                    s = around c (takeS i p w s)
around (inOuter op f ω d n q ls c)         s = trans (around c (flatS op f ω d n q s ls)) (cong (before c ++_) (++-assoc (places (dirs c ++ [ 0 ]) s) _ _))
around (inLanes op f ω d n q o pre post c) s =
  trans (around c (flatS op f ω d n q o (pre ʳ++ s ∷ post)))
    (trans (cong (λ z → before c ++ z ++ after c)
             (trans (cong (places (dirs c ++ [ 0 ]) o ++_) (trans (rev (dirs c) 1 pre (s ∷ post)) (cong (λ j → placesL (dirs c) 1 (pre ʳ++ []) ++ placesL (dirs c) j (s ∷ post)) (one-more (length pre)))))
               (sym (++-assoc (places (dirs c ++ [ 0 ]) o) _ _))))
      (in-assoc (before c) (places (dirs c ++ [ 0 ]) o ++ placesL (dirs c) 1 (pre ʳ++ [])) (places (dirs c ++ [ suc (length pre) ]) s)
        (placesL (dirs c) (suc (suc (length pre))) post) (after c)))
around (inSrc k b c)                       s = trans (around c (connS k s b)) (cong (before c ++_) (++-assoc (places (dirs c ++ [ 0 ]) s) _ _))
around (inBody k o c)                      s =
  trans (around c (connS k o s)) (trans (cong (before c ++_) (++-assoc (places (dirs c ++ [ 0 ]) o) _ _)) (sym (++-assoc (before c) _ _)))

-- So what a hole is filled with matters only by what colds it has.
refill : ∀ {R Γ A} (c : Ctx R Γ A) {s s′} → places (dirs c) s ≡ places (dirs c) s′ → places [] (plug c s) ≡ places [] (plug c s′)
refill c {s} {s′} e = trans (around c s) (trans (cong (λ z → before c ++ z ++ after c) e) (sym (around c s′)))

------------------------------------------------------------------------
-- A cold is found by its path

private
  pick : ∀ {Γ B} (pre ys : List (St Γ B)) j → pickL (length pre + j) [] (pre ʳ++ ys) ≡ pickL j pre ys
  pick []        ys j = refl
  pick (x ∷ pre) ys j = trans (cong (λ i → pickL i [] (pre ʳ++ (x ∷ ys))) (sym (+-suc (length pre) j))) (pick pre (x ∷ ys) (suc j))

  lane : ∀ {R Γ A B} (c : Ctx R Γ B) op (f : A → Obs C Γ B) ω d n q (o : St Γ A) ls i π {pre s post}
       → pickL i [] ls ≡ just (pre , s , post) → downs (suc i ∷ π) c (flatS op f ω d n q o ls) ≡ downs π (inLanes op f ω d n q o pre post c) s
  lane c op f ω d n q o ls zero    π e with pickL zero [] ls
  lane c op f ω d n q o ls zero    π refl | just _ = refl
  lane c op f ω d n q o ls (suc i) π e with pickL (suc i) [] ls
  lane c op f ω d n q o ls (suc i) π refl | just _ = refl

  downs-++ : ∀ {R Γ A} (c : Ctx R Γ A) s π → downs (dirs c ++ π) top (plug c s) ≡ downs π c s
  downs-++ top s π = refl
  downs-++ (inMap f c)                       s π rewrite ++-assoc (dirs c) [ 0 ] π = downs-++ c (mapS f s) (0 ∷ π)
  downs-++ (inScan f z c)                    s π rewrite ++-assoc (dirs c) [ 0 ] π = downs-++ c (scanS f z s) (0 ∷ π)
  downs-++ (inCut l a c)                     s π rewrite ++-assoc (dirs c) [ 0 ] π = downs-++ c (cutS l a s) (0 ∷ π)
  downs-++ (inLn b c)                        s π rewrite ++-assoc (dirs c) [ 0 ] π = downs-++ c (lnS b s) (0 ∷ π)
  downs-++ (inTake i q w c)                  s π rewrite ++-assoc (dirs c) [ 0 ] π = downs-++ c (takeS i q w s) (0 ∷ π)
  downs-++ (inOuter op f ω d n q ls c)       s π rewrite ++-assoc (dirs c) [ 0 ] π = downs-++ c (flatS op f ω d n q s ls) (0 ∷ π)
  downs-++ (inLanes op f ω d n q o pre post c) s π
    rewrite ++-assoc (dirs c) [ suc (length pre) ] π =
      trans (downs-++ c (flatS op f ω d n q o (pre ʳ++ s ∷ post)) (suc (length pre) ∷ π))
            (lane c op f ω d n q o (pre ʳ++ s ∷ post) (length pre) π
              (trans (cong (λ i → pickL i [] (pre ʳ++ s ∷ post)) (sym (+-identityʳ (length pre)))) (pick pre (s ∷ post) 0)))
  downs-++ (inSrc k b c)                     s π rewrite ++-assoc (dirs c) [ 0 ] π = downs-++ c (connS k s b) (0 ∷ π)
  downs-++ (inBody k o c)                    s π rewrite ++-assoc (dirs c) [ 1 ] π = downs-++ c (connS k o s) (1 ∷ π)

downs-dirs : ∀ {R Γ A} (c : Ctx R Γ A) s → downs (dirs c) top (plug c s) ≡ just (Γ , A , c , s)
downs-dirs c s = trans (cong (λ π → downs π top (plug c s)) (sym (++-identityʳ (dirs c)))) (downs-++ c s [])

-- A leaf taken from, where it is known to be.
at-leaf : ∀ {u R Γ A} → Ctx R Γ A → Bool → L A → Bool → Pos → Poke R
at-leaf {u} c b l x r = leaf b l x (λ e l′ b′ p′ → ⟨ c , coldS {u = u} b′ l′ , (if not x then rising e else absorbed) , p′ ⟩) (λ l′ → ⟨ c , coldS {u = u} b l′ , absorbed , r ⟩)

poke-leaf : ∀ {ν} {R Γ A Γ′ A′} (c : Ctx R Γ A) s {m p} (c′ : Ctx R Γ′ A′) b l → plug c′ (coldS {u = ν} b l) ≡ plug c s
          → poke (dirs c′) ⟨ c , s , m , p ⟩ ≡ at-leaf {ν} c′ b l (closed c′) p
poke-leaf {ν} c s c′ b l e rewrite sym e | downs-dirs c′ (coldS {u = ν} b l) = refl

-- A cold of a tree, as the hole it fills.
record Hole {R : Set} (t : St [] R) (π : List ℕ) {A : Set} (l : L A) : Set₁ where
  constructor hole
  field
    {Γ}  : List Set
    {from} : Pos
    ctx  : Ctx R Γ A
    live : Bool
    fits : plug ctx (coldS {u = from} live l) ≡ t
    at   : dirs ctx ≡ π

private mutual
  find : ∀ {R Γ A} (c : Ctx R Γ A) s {π B l} → (π , B , l) ∈ places (dirs c) s → Hole (plug c s) π l
  find c (coldS b l)               (here refl) = hole c b refl refl
  find c (mapS f s)                m = find (inMap f c) s m
  find c (scanS f z s)             m = find (inScan f z c) s m
  find c (cutS l a s)              m = find (inCut l a c) s m
  find c (lnS b s)                 m = find (inLn b c) s m
  find c (takeS i q w s)           m = find (inTake i q w c) s m
  find c (flatS op f ω d n q o ls) m with ∈-++⁻ (places (dirs c ++ [ 0 ]) o) m
  ... | inj₁ x = find (inOuter op f ω d n q ls c) o x
  ... | inj₂ y = find-lane c op f ω d n q o [] ls y
  find c (connS k o b)             m with ∈-++⁻ (places (dirs c ++ [ 0 ]) o) m
  ... | inj₁ x = find (inSrc k b c) o x
  ... | inj₂ y = find (inBody k o c) b y

  find-lane : ∀ {R Γ A B} (c : Ctx R Γ B) op (f : A → Obs C Γ B) ω d n q (o : St Γ A) pre ls {π D l}
            → (π , D , l) ∈ placesL (dirs c) (suc (length pre)) ls → Hole (plug c (flatS op f ω d n q o (pre ʳ++ ls))) π l
  find-lane c op f ω d n q o pre (s ∷ post) m with ∈-++⁻ (places (dirs c ++ [ suc (length pre) ]) s) m
  ... | inj₁ x = find (inLanes op f ω d n q o pre post c) s x
  ... | inj₂ y = find-lane c op f ω d n q o (s ∷ pre) post y

hole-of : ∀ {R} {t : St [] R} {π B l} → (π , B , l) ∈ places [] t → Hole t π l
hole-of {t = t} = find top t

------------------------------------------------------------------------
-- A step keeps every cold where it was

private mutual
  unsub-keeps : ∀ {Γ A} π (s : St Γ A) → places π (proj₁ (unsub s)) ≡ places π s
  unsub-keeps π (coldS b l)               = refl
  unsub-keeps π (mapS f s)                = unsub-keeps _ s
  unsub-keeps π (scanS f z s)             = unsub-keeps _ s
  unsub-keeps π (takeS i q w s)           = cut-keeps _ s
  unsub-keeps π (flatS op f ω d n q o ls) = cong₂ _++_ (cut-keeps _ o) (killAll-keeps π 1 ls)
  unsub-keeps π (connS k o b)             = cong₂ _++_ (unsubIf-keeps _ (CS.srcAtt k) o) (unsub-keeps _ b)
  unsub-keeps π (joinS j g x ib)          = refl
  unsub-keeps π (pend o q)                = refl
  unsub-keeps π (ofS i p xs)              = refl
  unsub-keeps π doneS                     = refl
  unsub-keeps π (cutS l a s)              = refl
  unsub-keeps π (lnS b s)                 = refl

  cut-keeps : ∀ {Γ A} π (s : St Γ A) → places π (proj₁ (cut s)) ≡ places π s
  cut-keeps π (cutS l attached s)       = unsub-keeps _ s
  cut-keeps π (cutS l (attAt p) s)      = off-keeps _ s
  cut-keeps π (coldS b l)               = refl
  cut-keeps π (mapS f s)                = refl
  cut-keeps π (scanS f z s)             = refl
  cut-keeps π (takeS i q w s)           = refl
  cut-keeps π (flatS op f ω d n q o ls) = refl
  cut-keeps π (connS k o b)             = refl
  cut-keeps π (joinS j g x ib)          = refl
  cut-keeps π (pend o q)                = refl
  cut-keeps π (ofS i p xs)              = refl
  cut-keeps π doneS                     = refl
  cut-keeps π (lnS b s)                 = refl

  off-keeps : ∀ {Γ A} π (s : St Γ A) → places π (off s) ≡ places π s
  off-keeps π (mapS f s)                = off-keeps _ s
  off-keeps π (scanS f z s)             = off-keeps _ s
  off-keeps π (cutS l a s)              = off-keeps _ s
  off-keeps π (lnS b s)                 = off-keeps _ s
  off-keeps π (takeS i q w s)           = off-keeps _ s
  off-keeps π (flatS op f ω d n q o ls) = cong₂ _++_ (off-keeps _ o) (offL-keeps π 1 ls)
  off-keeps π (connS k o b)             = cong₂ _++_ (offIf-keeps _ (CS.srcAtt k) o) (off-keeps _ b)
  off-keeps π (joinS j g x ib)          = refl
  off-keeps π (coldS b l)               = refl
  off-keeps π (pend o q)                = refl
  off-keeps π (ofS i p xs)              = refl
  off-keeps π doneS                     = refl

  offL-keeps : ∀ {Γ A} π i (ls : List (St Γ A)) → placesL π i (offL ls) ≡ placesL π i ls
  offL-keeps π i []       = refl
  offL-keeps π i (s ∷ ls) = cong₂ _++_ (off-keeps _ s) (offL-keeps π (suc i) ls)

  offIf-keeps : ∀ {Γ A} π b (s : St Γ A) → places π (offIf b s) ≡ places π s
  offIf-keeps π true  s = off-keeps π s
  offIf-keeps π false s = refl

  killAll-keeps : ∀ {Γ B} π i (ls : List (St Γ B)) → placesL π i (proj₁ (killAll ls)) ≡ placesL π i ls
  killAll-keeps π i []                              = refl
  killAll-keeps π i (lnS true s ∷ ls)               = cong₂ _++_ (cut-keeps _ s) (killAll-keeps π (suc i) ls)
  killAll-keeps π i (lnS false s ∷ ls)              = cong (_ ++_) (killAll-keeps π (suc i) ls)
  killAll-keeps π i (pend o q ∷ ls)                 = killAll-keeps π (suc i) ls
  killAll-keeps π i (coldS b l ∷ ls)                = cong (_ ∷_) (killAll-keeps π (suc i) ls)
  killAll-keeps π i (ofS _ p xs ∷ ls)               = killAll-keeps π (suc i) ls
  killAll-keeps π i (doneS ∷ ls)                    = killAll-keeps π (suc i) ls
  killAll-keeps π i (mapS f s ∷ ls)                 = cong (_ ++_) (killAll-keeps π (suc i) ls)
  killAll-keeps π i (scanS f z s ∷ ls)              = cong (_ ++_) (killAll-keeps π (suc i) ls)
  killAll-keeps π i (cutS l a s ∷ ls)               = cong (_ ++_) (killAll-keeps π (suc i) ls)
  killAll-keeps π i (takeS _ q w s ∷ ls)            = cong (_ ++_) (killAll-keeps π (suc i) ls)
  killAll-keeps π i (flatS op f ω d n q o ls′ ∷ ls) = cong (places (π ++ [ i ]) (flatS op f ω d n q o ls′) ++_) (killAll-keeps π (suc i) ls)
  killAll-keeps π i (connS k o b ∷ ls)              = cong (places (π ++ [ i ]) (connS k o b) ++_) (killAll-keeps π (suc i) ls)
  killAll-keeps π i (joinS j g x ib ∷ ls)           = killAll-keeps π (suc i) ls

  unsubIf-keeps : ∀ {Γ A} π b (s : St Γ A) → places π (proj₁ (unsubIf b s)) ≡ places π s
  unsubIf-keeps π true  s = unsub-keeps π s
  unsubIf-keeps π false s = refl

private mutual
  feed-keeps : ∀ {Γ X A} π (i : X ∈ Γ) p e (s : St Γ A) → places π (feed i p e s) ≡ places π s
  feed-keeps π i p e (mapS f s)                = feed-keeps _ i p e s
  feed-keeps π i p e (scanS f z s)             = feed-keeps _ i p e s
  feed-keeps π i p e (cutS l a s)              = feed-keeps _ i p e s
  feed-keeps π i p e (lnS b s)                 = feed-keeps _ i p e s
  feed-keeps π i p e (takeS j q w s)           = feed-keeps _ i p e s
  feed-keeps π i p e (flatS op f ω d n q o ls) = cong₂ _++_ (feed-keeps _ i p e o) (feedL-keeps π 1 i p e ls)
  feed-keeps π i p e (connS k o b)             = cong₂ _++_ (feed-keeps _ i p e o) (feed-keeps _ (there i) p e b)
  feed-keeps π i p e (joinS j false x ib)      = refl
  feed-keeps π i p e (joinS j true x ib) with same? i x
  ... | just refl = refl
  ... | nothing   = refl
  feed-keeps π i p e (coldS b l)               = refl
  feed-keeps π i p e (pend o q)                = refl
  feed-keeps π i p e (ofS _ _ _)               = refl
  feed-keeps π i p e doneS                     = refl

  feedL-keeps : ∀ {Γ X A} π j (i : X ∈ Γ) p e (ls : List (St Γ A)) → placesL π j (feedL i p e ls) ≡ placesL π j ls
  feedL-keeps π j i p e []       = refl
  feedL-keeps π j i p e (s ∷ ls) = cong₂ _++_ (feed-keeps _ i p e s) (feedL-keeps π (suc j) i p e ls)

-- What a step does to the colds: none but a cold begun moves any, and
-- that is put where the run then stands (`around`).
Kept : ∀ {R} → List Place → Stepped R → Set₁
Kept ps (moved k _ _)    = everyK k ≡ ps
Kept ps (starting _ _ _) = Lift (lsuc lzero) ⊥
Kept ps (turn _)         = Lift (lsuc lzero) ⊤
Kept ps quiet            = Lift (lsuc lzero) ⊤

-- A program begun: a cold, or its root in the tree.
data Begun {R Γ A} (c : Ctx R Γ A) (p : Pos) : Obs C Γ A → Set₁ where
  cold : ∀ x → Begun c p (cold x)
  node : ∀ {o} → Kept (places [] (plug c (pend o p))) (begin c o p) → Begun c p o

begin-keeps : ∀ {R Γ A} (c : Ctx R Γ A) (o : Obs C Γ A) p → Begun c p o
begin-keeps c (cold x)          p = cold x
begin-keeps c empty             p = node (refill c refl)
begin-keeps c (of xs)           p = node (refill c refl)
begin-keeps c (map f s)         p = node (refill c refl)
begin-keeps c (scan f z s)      p = node (refill c refl)
begin-keeps c (takeWhile i q s) p = node (refill c refl)
begin-keeps c (flatMap op f s)  p = node (refill c refl)
begin-keeps c (connect s b)     p = node (refill c refl)
begin-keeps c (connected x)     p = node joins
  where
    joins : Kept (places [] (plug c (pend (connected x) p))) (begin c (connected x) p)
    joins with closedUp c x
    ... | true  = refill c refl
    ... | false = refill c refl
begin-keeps c (defer l)         p = node (refill c refl)

private
  -- A lane begun goes after the last.
  added : ∀ {Γ A} π i (ls : List (St Γ A)) {s} → (∀ π → places π s ≡ []) → placesL π i (reverse ls ʳ++ s ∷ []) ≡ placesL π i ls
  added π i ls {s} e =
    trans (rev π i (reverse ls) (s ∷ []))
      (trans (cong₂ _++_ (cong (placesL π i) (reverse-involutive ls)) (trans (++-identityʳ _) (e _))) (++-identityʳ _))

  start-keeps : ∀ {R Γ A B} (c : Ctx R Γ B) op (f : A → Obs C Γ B) ω d n q o ls a p {ps}
              → places [] (plug c (flatS op f ω d n q o ls)) ≡ ps → everyK (start c op f ω d n q o ls a p) ≡ ps
  start-keeps c op f ω d n q o ls a p h with closed c
  ... | true  = h
  ... | false = trans (refill c (cong (places (dirs c ++ [ 0 ]) o ++_) (added (dirs c) 1 ls (λ _ → refl)))) h

  dequeue-keeps : ∀ {R Γ A B} (c : Ctx R Γ B) op (f : A → Obs C Γ B) ω d n q o ls p {ps}
                → places [] (plug c (flatS op f ω d n q o ls)) ≡ ps → everyK (dequeue c op f ω d n q o ls p) ≡ ps
  dequeue-keeps c op f ω d n []      o ls p h = h
  dequeue-keeps c op f ω d n (a ∷ q) o ls p h = start-keeps c op f ω d n q o ls a p (trans (refill c refl) h)

  admit-keeps : ∀ {R Γ A B} (c : Ctx R Γ B) op (f : A → Obs C Γ B) ω d n q o ls a p
              → Kept (places [] (plug c (flatS op f ω d n q o ls))) (admit c op f ω d n q o ls a p)
  admit-keeps c (mergeᶠ nothing)  f ω d n q o ls a p = start-keeps c (mergeᶠ nothing) f ω d n q o ls a p refl
  admit-keeps c (mergeᶠ (just m)) f ω d n q o ls a p with n <ᵇ m
  ... | true  = start-keeps c (mergeᶠ (just m)) f ω d n q o ls a p refl
  ... | false = refill c refl
  admit-keeps c switchᶠ           f ω d n q o ls a p with killAll ls | killAll-keeps (dirs c) 1 ls
  ... | ls′ , _ | e = start-keeps c switchᶠ f ω d 0 q o ls′ a p (refill c (cong (places (dirs c ++ [ 0 ]) o ++_) e))
  admit-keeps c exhaustᶠ          f ω d n q o ls a p with n ≡ᵇ 0
  ... | true  = start-keeps c exhaustᶠ f ω d n q o ls a p refl
  ... | false = refill c refl

  ended-keeps : ∀ {Γ B} π (s : St Γ B) → places π (ended s) ≡ places π s
  ended-keeps π (lnS b (cutS l a s))               = refl
  ended-keeps π (lnS b (pend o q)) = refl
  ended-keeps π (lnS b (coldS _ l)) = refl
  ended-keeps π (lnS b (ofS _ p xs)) = refl
  ended-keeps π (lnS b doneS) = refl
  ended-keeps π (lnS b (mapS f s)) = refl
  ended-keeps π (lnS b (scanS f z s)) = refl
  ended-keeps π (lnS b (lnS _ s)) = refl
  ended-keeps π (lnS b (takeS _ p w s)) = refl
  ended-keeps π (lnS b (flatS _ _ _ _ _ _ _ _)) = refl
  ended-keeps π (lnS b (connS _ _ _)) = refl
  ended-keeps π (lnS b (joinS _ _ _ _)) = refl
  ended-keeps π (pend o q) = refl
  ended-keeps π (coldS b l) = refl
  ended-keeps π (ofS _ p xs) = refl
  ended-keeps π doneS = refl
  ended-keeps π (mapS f s) = refl
  ended-keeps π (scanS f z s) = refl
  ended-keeps π (cutS l a s) = refl
  ended-keeps π (takeS _ p w s) = refl
  ended-keeps π (flatS _ _ _ _ _ _ _ _) = refl
  ended-keeps π (connS _ _ _) = refl
  ended-keeps π (joinS j g x ib) = refl

  swap : ∀ {Γ A} π i (pre : List (St Γ A)) {s s′} post → (∀ π → places π s ≡ places π s′) → placesL π i (pre ʳ++ s ∷ post) ≡ placesL π i (pre ʳ++ s′ ∷ post)
  swap π i pre {s} {s′} post e =
    trans (rev π i pre (s ∷ post)) (trans (cong (λ z → placesL π i (pre ʳ++ []) ++ z ++ placesL π (suc (length pre + i)) post) (e _)) (sym (rev π i pre (s′ ∷ post))))

rise-keeps : ∀ {R Γ A} (c : Ctx R Γ A) s (e : Ev A) p → Kept (places [] (plug c s)) (rise c s e p)
rise-keeps top s e p = refl
rise-keeps (inMap f c) s e p = refl
rise-keeps (inScan f z c) s (nx a) p = refill c refl
rise-keeps (inScan f z c) s cp     p = refl
rise-keeps (inCut l a c) s e p = refl
rise-keeps (inLn b c) s e p = refl
rise-keeps (inTake i q free c) s (nx a) p with q a | i
... | true  | _     = refl
... | false | true  = refill c refl
... | false | false = refill c refl
rise-keeps (inTake i q free c)       s cp p = refl
rise-keeps (inTake i q (cpAt r) c)   s e p  = refl
rise-keeps (inTake i q (cutAt r) c)  s e p  = refl
rise-keeps (inTake i q (overAt r) c) s e p  = refl
rise-keeps (inOuter op f ω d n q ls c) o (nx a) p = admit-keeps c op f ω d n q o ls a p
rise-keeps (inOuter op f ω d n q ls c) o cp     p = refill c refl
rise-keeps (inLanes op f ω d n q o pre post c) s (nx b) p with alive s
... | true  = refl
... | false = refl
rise-keeps (inLanes op f ω d n q o pre post c) s cp     p with alive s
... | true  = dequeue-keeps c op f ω d (pred n) q o (pre ʳ++ ended s ∷ post) p
                (refill c (cong (places (dirs c ++ [ 0 ]) o ++_) (swap (dirs c) 1 pre post (λ π → ended-keeps π s))))
... | false = refl
rise-keeps (inSrc k b c) s (nx a) p = refill c (cong (places (dirs c ++ [ 0 ]) s ++_) (feed-keeps _ (here refl) p (nx a) b))
rise-keeps (inSrc k b c) s cp     p = refill c (cong (places (dirs c ++ [ 0 ]) s ++_) (feed-keeps _ (here refl) p cp b))
rise-keeps (inBody k o c) s (nx b) p with CS.srcLive k
... | true  = refl
... | false = refl
rise-keeps (inBody k o c) s cp     p with CS.srcLive k
... | true  = refill c refl
... | false = refl

run-keeps : ∀ {R Γ A} (c : Ctx R Γ A) s m r → Kept (places [] (plug c s)) (run c s m r)
run-keeps c (ofS i p xs) ofM r with closed c | xs
... | true  | _     = refill c refl
... | false | []    = refill c refl
... | false | _ ∷ _ = refill c refl
run-keeps c (cutS l (attAt p) s) attM r with unsubIf (not l) s | unsubIf-keeps (dirs c ++ [ 0 ]) (not l) s
... | _ | e = refill c e
run-keeps c (takeS i q (cpAt p) s) cpM r = refill c refl
run-keeps c (takeS i q (cutAt p) s) cutM r with cut s | cut-keeps (dirs c ++ [ 0 ]) s
... | _ | e = refill c e
run-keeps c (connS k o b) bodyM r with CS.bodyAt k
... | just p  = refill c refl
... | nothing = refl
run-keeps c (connS k o b) srcAttM r with CS.attSrc k | unsubIf (not (CS.srcLive k) ∨ closed c) o | unsubIf-keeps (dirs c ++ [ 0 ]) (not (CS.srcLive k) ∨ closed c) o
... | just p  | _ | e = refill c (cong (_++ places (dirs c ++ [ 1 ]) b) e)
... | nothing | _ | _ = refl
run-keeps c (connS k o b) owedM r with CS.owedAt k | unsubIf (CS.srcAtt k) o | unsubIf-keeps (dirs c ++ [ 0 ]) (CS.srcAtt k) o
... | just p  | _ | e = refill c (cong (_++ places (dirs c ++ [ 1 ]) b) e)
... | nothing | _ | _ = refl
run-keeps c (joinS j g x ((q , nx a) ∷ ib)) joinM r = refill c refl
run-keeps c (joinS j g x ((q , cp) ∷ ib))   joinM r = refill c refl
run-keeps c (coldS b l) leafM r = _
-- no other mark is a node's
run-keeps c (pend o q) m r = refl
run-keeps c (doneS) m r = refl
run-keeps c (mapS f s) m r = refl
run-keeps c (scanS f z s) m r = refl
run-keeps c (cutS l attached s) m r = refl
run-keeps c (lnS b s) m r = refl
run-keeps c (takeS i q free s) m r = refl
run-keeps c (takeS i q (overAt p) s) m r = refl
run-keeps c (flatS op f ω d n q o ls) m r = refl
run-keeps c (joinS j g x []) m r = refl
run-keeps c (coldS b l) ofM r = refl
run-keeps c (coldS b l) attM r = refl
run-keeps c (coldS b l) bodyM r = refl
run-keeps c (coldS b l) srcAttM r = refl
run-keeps c (coldS b l) owedM r = refl
run-keeps c (coldS b l) cpM r = refl
run-keeps c (coldS b l) cutM r = refl
run-keeps c (coldS b l) joinM r = refl
run-keeps c (ofS i p xs) attM r = refl
run-keeps c (ofS i p xs) bodyM r = refl
run-keeps c (ofS i p xs) srcAttM r = refl
run-keeps c (ofS i p xs) owedM r = refl
run-keeps c (ofS i p xs) cpM r = refl
run-keeps c (ofS i p xs) cutM r = refl
run-keeps c (ofS i p xs) joinM r = refl
run-keeps c (ofS i p xs) leafM r = refl
run-keeps c (cutS l (attAt p) s) ofM r = refl
run-keeps c (cutS l (attAt p) s) bodyM r = refl
run-keeps c (cutS l (attAt p) s) srcAttM r = refl
run-keeps c (cutS l (attAt p) s) owedM r = refl
run-keeps c (cutS l (attAt p) s) cpM r = refl
run-keeps c (cutS l (attAt p) s) cutM r = refl
run-keeps c (cutS l (attAt p) s) joinM r = refl
run-keeps c (cutS l (attAt p) s) leafM r = refl
run-keeps c (takeS i q (cpAt p) s) ofM r = refl
run-keeps c (takeS i q (cpAt p) s) attM r = refl
run-keeps c (takeS i q (cpAt p) s) bodyM r = refl
run-keeps c (takeS i q (cpAt p) s) srcAttM r = refl
run-keeps c (takeS i q (cpAt p) s) owedM r = refl
run-keeps c (takeS i q (cpAt p) s) cutM r = refl
run-keeps c (takeS i q (cpAt p) s) joinM r = refl
run-keeps c (takeS i q (cpAt p) s) leafM r = refl
run-keeps c (takeS i q (cutAt p) s) ofM r = refl
run-keeps c (takeS i q (cutAt p) s) attM r = refl
run-keeps c (takeS i q (cutAt p) s) bodyM r = refl
run-keeps c (takeS i q (cutAt p) s) srcAttM r = refl
run-keeps c (takeS i q (cutAt p) s) owedM r = refl
run-keeps c (takeS i q (cutAt p) s) cpM r = refl
run-keeps c (takeS i q (cutAt p) s) joinM r = refl
run-keeps c (takeS i q (cutAt p) s) leafM r = refl
run-keeps c (connS k o b) ofM r = refl
run-keeps c (connS k o b) attM r = refl
run-keeps c (connS k o b) cpM r = refl
run-keeps c (connS k o b) cutM r = refl
run-keeps c (connS k o b) joinM r = refl
run-keeps c (connS k o b) leafM r = refl
run-keeps c (joinS j g x ((q , nx a) ∷ ib)) ofM r = refl
run-keeps c (joinS j g x ((q , nx a) ∷ ib)) attM r = refl
run-keeps c (joinS j g x ((q , nx a) ∷ ib)) bodyM r = refl
run-keeps c (joinS j g x ((q , nx a) ∷ ib)) srcAttM r = refl
run-keeps c (joinS j g x ((q , nx a) ∷ ib)) owedM r = refl
run-keeps c (joinS j g x ((q , nx a) ∷ ib)) cpM r = refl
run-keeps c (joinS j g x ((q , nx a) ∷ ib)) cutM r = refl
run-keeps c (joinS j g x ((q , nx a) ∷ ib)) leafM r = refl
run-keeps c (joinS j g x ((q , cp) ∷ ib)) ofM r = refl
run-keeps c (joinS j g x ((q , cp) ∷ ib)) attM r = refl
run-keeps c (joinS j g x ((q , cp) ∷ ib)) bodyM r = refl
run-keeps c (joinS j g x ((q , cp) ∷ ib)) srcAttM r = refl
run-keeps c (joinS j g x ((q , cp) ∷ ib)) owedM r = refl
run-keeps c (joinS j g x ((q , cp) ∷ ib)) cpM r = refl
run-keeps c (joinS j g x ((q , cp) ∷ ib)) cutM r = refl
run-keeps c (joinS j g x ((q , cp) ∷ ib)) leafM r = refl
