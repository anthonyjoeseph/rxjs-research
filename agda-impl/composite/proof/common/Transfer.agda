{-# OPTIONS --safe --guardedness #-}

-- THE FUNDAMENTAL THEOREM OF AN `Obs` TREE.  Two trees built alike over
-- related values, subscribed at related positions, show related rows, one
-- for one.  Every operator reads a position only by comparing it, and by
-- stepping below it, so any correspondence of positions keeping both will
-- do (`Shift`); and it hands a value only to the author's functions, so
-- any relation they keep will do.
--
-- Two readings.  With the values equal: a program is the same program
-- wherever and whenever it is subscribed.  With the positions equal: an
-- operator cannot tell its values apart, so it commutes with `map`.
--
-- EACH LEMMA IS PROVEN ONE WAY.  A correspondence and a relation flip,
-- and a pair of related sets flips with them, so the way back is the way
-- there of the flipped.
module composite.proof.common.Transfer where

open import Data.Bool using (Bool; T; not; true; false)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; [_]; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _∸_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂; swap)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong)

open import Tree using (mergeᶠ; switchᶠ; exhaustᶠ)
import denotation.Events as E
open import denotation.Events using (fixed; From; Frame; Frame∞; From∞; ofᴱ; frames; burst; start)
open import denotation.Position using (Pos; Root; Time; sub; last; tick; inside; _⊕_; nested; fired; _▸_)
open import denotation.EmissionSet using (After; Bare; module Bounded; module Connecting; DeferT; Den; Dep; EmissionSet; Ended; Ev; module ExhaustOn; InE; module Joining; LaneOf; MapT; module Op; Proper; Reach; Rejoin; module Scan; Spin; Superseded; module TakeWhile; Truncate; Unpinned; module Values; Work; _≺_; _≼_; at-end; at-out; at-skip; body; end; ended; enter; guard; heard; hot; late; map-end; map-out; map-pin; map-skip; on-out; on-skip; out; pin; shown; skip; spin)
open import denotation.Laws.Modulus using (≼-antisym; ≺-irrefl; entered-reach)
open import denotation.Laws.Worlds using (Plain; plain-ix; plain-last; notT)

------------------------------------------------------------------------
-- A correspondence of positions

record Shift : Set₁ where
  field
    _~_     : Pos → Pos → Set
    img     : List Pos → List Pos
    img-in  : ∀ {k k′ ks} → k ~ k′ → k ∈ ks → k′ ∈ img ks
    img-len : ∀ ks → length (img ks) ≤ length ks
    gmi     : List Pos → List Pos
    gmi-in  : ∀ {k k′ ks} → k ~ k′ → k′ ∈ ks → k ∈ gmi ks
    gmi-len : ∀ ks → length (gmi ks) ≤ length ks
    cmp     : ∀ {k k′ l l′} → k ~ k′ → l ~ l′ → (k ≺ l → k′ ≺ l′) × (k′ ≺ l′ → k ≺ l)
    ins     : ∀ {k k′ l l′} → k ~ k′ → l ~ l′ → (T (inside k l) → T (inside k′ l′)) × (T (inside k′ l′) → T (inside k l))
    step    : ∀ {k k′ l} → k ~ k′ → Plain l → (k ⊕ [ l ]) ~ (k′ ⊕ [ l ])
    deliver : ∀ {k k′ p p′} → k ~ k′ → p ~ p′ → (k ⊕ [ sub p ]) ~ (k′ ⊕ [ sub p′ ])
    fire    : ∀ {p p′ e e′ l} t → p ~ p′ → e ~ e′ → 0 < t → Plain l → (fired (tick p + t) e ▸ l) ~ (fired (tick p′ + t) e′ ▸ l)

flip : Shift → Shift
flip φ = record
  { _~_ = λ k k′ → k′ ~ k ; img = gmi ; img-in = gmi-in ; img-len = gmi-len ; gmi = img ; gmi-in = img-in ; gmi-len = img-len
  ; cmp = λ a b → swap (cmp a b) ; ins = λ a b → swap (ins a b) ; step = step ; deliver = deliver ; fire = fire }
  where open Shift φ

Rel : Set → Set → Set₁
Rel A B = A → B → Set

_⁻ : ∀ {A B} → Rel A B → Rel B A
(R ⁻) b a = R a b

module Kept (φ : Shift) where
  open Shift φ public

  lt : ∀ {k k′ l l′} → k ~ k′ → l ~ l′ → k ≺ l → k′ ≺ l′
  lt a b = proj₁ (cmp a b)

  tl : ∀ {k k′ l l′} → k ~ k′ → l ~ l′ → k′ ≺ l′ → k ≺ l
  tl a b = proj₂ (cmp a b)

  le : ∀ {k k′ l l′} → k ~ k′ → l ~ l′ → k ≼ l → k′ ≼ l′
  le a b h x = h (tl b a x)

  in′ : ∀ {k k′ l l′} → k ~ k′ → l ~ l′ → T (inside k l) → T (inside k′ l′)
  in′ a b = proj₁ (ins a b)

  ni : ∀ {k k′ l l′} → k ~ k′ → l ~ l′ → T (not (inside k l)) → T (not (inside k′ l′))
  ni {k} {k′} {l} {l′} a b n = no′ (λ i → notT (inside k l) n (proj₂ (ins a b) i))
    where
      no′ : ∀ {b} → (T b → ⊥) → T (not b)
      no′ {true}  h = h tt
      no′ {false} h = tt

  func : ∀ {k k′ k″} → k ~ k′ → k ~ k″ → k′ ≡ k″
  func {k} {k′} {k″} a b = ≼-antisym {k′} {k″} (λ x → ≺-irrefl {k} (tl b a x)) (λ x → ≺-irrefl {k} (tl a b x))

------------------------------------------------------------------------
-- Related rows

data EvR (φ : Shift) {A B} (R : Rel A B) : Ev A → Ev B → Set where
  out  : ∀ {a b} → R a b → EvR φ R (out a) (out b)
  skip : EvR φ R skip skip
  end  : EvR φ R end end
  pin  : ∀ {r r′} → Shift._~_ φ r r′ → EvR φ R (pin r) (pin r′)

-- Every row of the one answers to a row of the other.
Fwd : Shift → ∀ {A B} → Rel A B → EmissionSet A → EmissionSet B → Set
Fwd φ R X Y = ∀ {k e} → X k e → Σ Pos λ k′ → Σ _ λ e′ → Shift._~_ φ k k′ × EvR φ R e e′ × Y k′ e′

record Rows (φ : Shift) {A B} (R : Rel A B) (X : EmissionSet A) (Y : EmissionSet B) : Set where
  constructor rows
  field
    forth : Fwd φ R X Y
    back  : Fwd (flip φ) (R ⁻) Y X

open Rows public

turn : ∀ {φ A B} {R : Rel A B} {X Y} → Rows φ R X Y → Rows (flip φ) (R ⁻) Y X
turn w = rows (back w) (forth w)

-- Related at every pair of related subscriptions.
record DenR (φ : Shift) {A B} (R : Rel A B) (d : Den A) (d′ : Den B) : Set where
  constructor each
  field on : ∀ {p p′} → Shift._~_ φ p p′ → Rows φ R (enter d p) (enter d′ p′)

open DenR public

turnᴰ : ∀ {φ A B} {R : Rel A B} {d d′} → DenR φ R d d′ → DenR (flip φ) (R ⁻) d′ d
turnᴰ w .on c = turn (on w c)

evr⁻ : ∀ {φ A B} {R : Rel A B} {e e′} → EvR (flip φ) (R ⁻) e′ e → EvR φ R e e′
evr⁻ (out r) = out r
evr⁻ skip    = skip
evr⁻ end     = end
evr⁻ (pin r) = pin r

work : ∀ {φ A B} {R : Rel A B} {e e′} → EvR φ R e e′ → Work e → Work e′
work (out _) _ = tt
work skip    _ = tt
work (pin _) _ = tt

unpinned : ∀ {φ A B} {R : Rel A B} {e e′} → EvR φ R e e′ → Unpinned e → Unpinned e′
unpinned (out _) _ = tt
unpinned skip    _ = tt
unpinned end     _ = tt

bare : ∀ {φ A B} {R : Rel A B} {e e′} → EvR φ R e e′ → Bare e → Bare e′
bare (out _) _ = tt
bare skip    _ = tt

------------------------------------------------------------------------
-- Truncation

module _ (φ : Shift) {A B} {R : Rel A B} where
  open Kept φ

  dep : ∀ {q q′ e e′ k k′ f f′} → q ~ q′ → EvR φ R e e′ → k ~ k′ → EvR φ R f f′ → Dep q′ e′ k′ f′ → Dep q e k f
  dep qq (out _) kk ff d = tt
  dep qq skip    kk ff d = tt
  dep qq end     kk ff d = tt
  dep qq (pin rr) kk ff d i with d (in′ rr qq i)
  ... | inj₁ kr = inj₁ (tl kk rr kr)
  dep qq (pin rr) kk (pin ss) d i | inj₂ refl = inj₂ (cong pin (Kept.func (flip φ) ss rr))

  -- What the one waits on is the image of what the other does.
  reach-over : ∀ {X Y q q′ e e′} → Fwd (flip φ) (R ⁻) Y X → q ~ q′ → EvR φ R e e′ → ((ks , _) : Reach X q e)
             → Σ (Reach Y q′ e′) λ r → proj₁ r ≡ img ks
  reach-over bk qq ee (ks , h) = (img ks , λ y kq d → let (k , f , kk , ff , x) = bk y in
    img-in kk (h x (tl kk qq kq) (dep qq ee kk (evr⁻ {φ = φ} ff) d))) , refl

truncF : ∀ φ {A B} {R : Rel A B} {X Y} → Rows φ R X Y → Fwd φ R (Truncate X) (Truncate Y)
truncF φ w (x , r) = let (k′ , e′ , kk , ee , y) = forth w x in k′ , e′ , kk , ee , y , proj₁ (reach-over φ (back w) kk ee r)

trunc : ∀ φ {A B} {R : Rel A B} {X Y} → Rows φ R X Y → Rows φ R (Truncate X) (Truncate Y)
trunc φ w = rows (truncF φ w) (truncF (flip φ) (turn w))

------------------------------------------------------------------------
-- Leaves

module _ (φ : Shift) {A B} {R : Rel A B} where
  open Kept φ

  ofF : ∀ {p p′} i {xs ys} → p ~ p′ → Pointwise R xs ys → Fwd φ R (InE (ofᴱ p i xs)) (InE (ofᴱ p′ i ys))
  ofF i pp []       at-end     = _ , _ , step pp plain-last , end , at-end
  ofF i pp (r ∷ rs) at-out     = _ , _ , step pp plain-ix , out r , at-out
  ofF i pp (r ∷ rs) (on-out x) = let (k , e , kk , ee , y) = ofF (suc i) pp rs x in k , e , kk , ee , on-out y

module _ (φ : Shift) {A B} {R : Rel A B} where

  private
    flipʷ : ∀ {xs ys} → Pointwise R xs ys → Pointwise (R ⁻) ys xs
    flipʷ []       = []
    flipʷ (r ∷ rs) = r ∷ flipʷ rs

  ofᴿ : ∀ {xs ys} → Pointwise R xs ys → DenR φ R (Op.of xs) (Op.of ys)
  ofᴿ rs .on pp = trunc φ (rows (ofF φ 0 pp rs) (ofF (flip φ) 0 pp (flipʷ rs)))

emptyᴿ : ∀ φ {A B} {R : Rel A B} → DenR φ R Op.empty Op.empty
emptyᴿ φ {R = R} .on pp = trunc φ (rows (one φ R pp) (one (flip φ) (R ⁻) pp))
  where
    one : ∀ φ {A B} (R : Rel A B) {p p′} → Shift._~_ φ p p′ → Fwd φ R (InE (E.end (p ⊕ [ last ]))) (InE (E.end (p′ ⊕ [ last ])))
    one φ R pp at-end = _ , _ , Shift.step φ pp plain-last , end , at-end

⊥ᴿ : ∀ φ {A B} {R : Rel A B} → DenR φ R (Op.⊥ {A}) (Op.⊥ {B})
⊥ᴿ φ {R = R} .on pp = trunc φ (rows (one φ R pp) (one (flip φ) (R ⁻) pp))
  where
    one : ∀ φ {A B} (R : Rel A B) {p p′} → Shift._~_ φ p p′ → Fwd φ R (Spin p) (Spin p′)
    one φ R pp (spin i) = _ , _ , Shift.step φ pp plain-ix , skip , spin i

-- A TIMELINE FIXED RELATIVE TO ITS SUBSCRIPTION plays the same at both.
module _ (φ : Shift) {A} {R : Rel A A} (rfl : ∀ a → R a a) {p p′} (pp : Shift._~_ φ p p′) where
  open Kept φ

  data RootR (t : Time) : Root → Root → Set where
    sync  : t ≡ 0 → RootR t (nested p) (nested p′)
    async : ∀ {e e′} → 0 < t → e ~ e′ → RootR t (fired (tick p + t) e) (fired (tick p′ + t) e′)

  stepᴿ : ∀ {t r r′ l} → RootR t r r′ → Plain l → (r ▸ l) ~ (r′ ▸ l)
  stepᴿ (sync _)      b = step pp b
  stepᴿ (async 0t ee) b = fire _ pp ee 0t b

  mutual
    framesF : ∀ {t e e′} (m : From A t) → 0 < t → e ~ e′ → Fwd φ R (InE (frames (tick p) e m)) (InE (frames (tick p′) e′ m))
    framesF From.done         0t ee at-end = _ , _ , ee , end , at-end
    framesF (From.at t le₁ b) 0t ee x      = burstF 0 b (async (≤-trans 0t le₁) ee) x

    burstF : ∀ {t r r′} i (b : Frame A t) → RootR t r r′ → Fwd φ R (InE (burst (tick p) r i b)) (InE (burst (tick p′) r′ i b))
    burstF i (Frame.emit a k)  rr at-out      = _ , _ , stepᴿ rr plain-ix , out (rfl a) , at-out
    burstF i (Frame.emit a k)  rr (on-out x)  = let (k′ , e , kk , ee , y) = burstF (suc i) k rr x in k′ , e , kk , ee , on-out y
    burstF i (Frame.stall k)   rr at-skip     = _ , _ , stepᴿ rr plain-ix , skip , at-skip
    burstF i (Frame.stall k)   rr (on-skip x) = let (k′ , e , kk , ee , y) = burstF (suc i) (Frame∞.force k) rr x in k′ , e , kk , ee , on-skip y
    burstF i (Frame.close k)   rr at-skip     = _ , _ , stepᴿ rr plain-ix , skip , at-skip
    burstF i (Frame.close k)   rr (on-skip x) = let (k′ , e , kk , ee , y) = framesF (From∞.force k) (s≤s z≤n) (stepᴿ rr plain-last) x in k′ , e , kk , ee , on-skip y

  startF : (m : From A 0) → Fwd φ R (InE (start p m)) (InE (start p′ m))
  startF From.done                 at-end = _ , _ , step pp plain-last , end , at-end
  startF (From.at zero _ b)        x      = burstF 0 b (sync refl) x
  startF (From.at (suc t) _ b)     x      = burstF 0 b (async (s≤s z≤n) (step pp plain-last)) x

fixedᴿ : ∀ φ {A} {R : Rel A A} → (∀ a → R a a) → (m : From A 0) → DenR φ R (Op.cold (fixed m)) (Op.cold (fixed m))
fixedᴿ φ rfl m .on pp = trunc φ (rows (startF φ rfl pp m) (startF (flip φ) rfl pp m))

------------------------------------------------------------------------
-- One input

module _ (φ : Shift) {A B X Y} {R : Rel A B} {S : Rel X Y} {f : A → X} {g : B → Y} (fg : ∀ {a b} → R a b → S (f a) (g b)) where

  mapF : ∀ {t t′} → Fwd φ R t t′ → Fwd φ S (MapT f t) (MapT g t′)
  mapF w (map-out x)  with w x
  ... | _ , _ , kk , out r , y = _ , _ , kk , out (fg r) , map-out y
  mapF w (map-skip x) with w x
  ... | _ , _ , kk , skip , y = _ , _ , kk , skip , map-skip y
  mapF w (map-pin x)  with w x
  ... | _ , _ , kk , pin r , y = _ , _ , kk , pin r , map-pin y
  mapF w (map-end x)  with w x
  ... | _ , _ , kk , end , y = _ , _ , kk , end , map-end y

mapᴿ : ∀ φ {A B X Y} {R : Rel A B} {S : Rel X Y} {f : A → X} {g : B → Y} {d d′} → (∀ {a b} → R a b → S (f a) (g b))
     → DenR φ R d d′ → DenR φ S (Op.map f d) (Op.map g d′)
mapᴿ φ {R = R} {S} fg w .on pp = trunc φ (rows (mapF φ {R = R} {S} fg (forth (on w pp))) (mapF (flip φ) {R = R ⁻} {S ⁻} fg (back (on w pp))))

-- A `map` one side has alone.
mapʳᴿ : ∀ φ {A B Y} {R : Rel A B} {S : Rel A Y} {g : B → Y} {d d′} → (∀ {a b} → R a b → S a (g b))
      → DenR φ R d d′ → DenR φ S d (Op.map g d′)
mapʳᴿ φ {A} {B} {Y} {R} {S} {g} {d} {d′} fg w .on {p} {p′} pp = rows (λ x → forth tr (x , entered-reach d p x)) λ y → let (k , e , kk , ee , x) = back tr y in k , e , kk , ee , proj₁ x
  where
    fw : Fwd φ S (enter d p) (MapT g (enter d′ p′))
    fw x with forth (on w pp) x
    ... | _ , _ , kk , out r , y = _ , _ , kk , out (fg r) , map-out y
    ... | _ , _ , kk , skip , y  = _ , _ , kk , skip , map-skip y
    ... | _ , _ , kk , pin r , y = _ , _ , kk , pin r , map-pin y
    ... | _ , _ , kk , end , y   = _ , _ , kk , end , map-end y

    bw : Fwd (flip φ) (S ⁻) (MapT g (enter d′ p′)) (enter d p)
    bw (map-out y) with back (on w pp) y
    ... | _ , _ , kk , out r , x = _ , _ , kk , out (fg r) , x
    bw (map-skip y) with back (on w pp) y
    ... | _ , _ , kk , skip , x = _ , _ , kk , skip , x
    bw (map-pin y) with back (on w pp) y
    ... | _ , _ , kk , pin r , x = _ , _ , kk , pin r , x
    bw (map-end y) with back (on w pp) y
    ... | _ , _ , kk , end , x = _ , _ , kk , end , x

    tr : Rows φ S (Truncate (enter d p)) (Truncate (MapT g (enter d′ p′)))
    tr = trunc φ (rows fw bw)

module _ (φ : Shift) {A B} {R : Rel A B} {s : Den A} {s′ : Den B} where

  deferF : DenR φ R s s′ → ∀ {p p′} → Shift._~_ φ p p′ → Fwd φ R (DeferT s p) (DeferT s′ p′)
  deferF w pp guard    = _ , _ , Shift.step φ pp plain-ix , skip , guard
  deferF w pp (body x) = let (k , e , kk , ee , y) = forth (on w (Shift.step φ pp plain-ix)) x in k , e , kk , ee , body y

deferᴿ : ∀ φ {A B} {R : Rel A B} {d d′} → DenR φ R d d′ → DenR φ R (Op.defer d) (Op.defer d′)
deferᴿ φ w .on pp = trunc φ (rows (deferF φ w pp) (deferF (flip φ) (turnᴰ w) pp))

-- A value at one side, matched with one at the other.
module Match (φ : Shift) {A B} {R : Rel A B} {o : EmissionSet A} {o′ : EmissionSet B} (w : Rows φ R o o′) where
  open Kept φ

  val→ : ∀ {q a} → o q (out a) → Σ Pos λ q′ → Σ B λ b → q ~ q′ × R a b × o′ q′ (out b)
  val→ x with forth w x
  ... | q′ , out b , qq , out r , y = q′ , b , qq , r , y

  val← : ∀ {q′ b} → o′ q′ (out b) → Σ Pos λ q → Σ A λ a → q ~ q′ × R a b × o q (out a)
  val← y with back w y
  ... | q , out a , qq , out r , x = q , a , qq , r , x

  end→ : ∀ {q} → o q end → Σ Pos λ q′ → q ~ q′ × o′ q′ end
  end→ x with forth w x
  ... | q′ , end , qq , end , y = q′ , qq , y

  end← : ∀ {q′} → o′ q′ end → Σ Pos λ q → q ~ q′ × o q end
  end← y with back w y
  ... | q , end , qq , end , x = q , qq , x

  open Values using (Next; Nth; first; next)

  first→ : ∀ {q q′} → q ~ q′ → (∀ {k b} → o k (out b) → q ≼ k) → ∀ {k b} → o′ k (out b) → q′ ≼ k
  first→ qq h y = let (_ , _ , kk , _ , x) = val← y in le qq kk (h x)

  next→ : ∀ {q q′ r r′} → q ~ q′ → r ~ r′ → Next o q r → Next o′ q′ r′
  next→ qq rr h y lt′ = let (_ , _ , kk , _ , x) = val← y in le rr kk (h x (tl qq kk lt′))

  end-by→ : ∀ {c c′} → c ~ c′ → Ended o c → Ended o′ c′
  end-by→ cc (c₀ , x , l) = let (c₀′ , c₀c , y) = end→ x in c₀′ , y , le c₀c cc l

module _ (φ : Shift) {A B X Y} {R : Rel A B} {S : Rel X Y} {f : X → A → X} {g : Y → B → Y} {y₀ z₀}
         (fg : ∀ {x y a b} → S x y → R a b → S (f x a) (g y b)) (yz : S y₀ z₀) where

  scanF : ∀ {t t′} → Rows φ R t t′ → Fwd φ S (Scan.ScanT f y₀ t) (Scan.ScanT g z₀ t′)
  scanF {t} {t′} w = go
    where
      open Kept φ
      open Match φ w
      module I = Scan f y₀ t
      module J = Scan g z₀ t′

      acc→ : ∀ {q b} → I.Acc q b → Σ Pos λ q′ → Σ Y λ b′ → q ~ q′ × S b b′ × J.Acc q′ b′
      acc→ (I.acc₀ x mn) = let (q′ , b , qq , r , y) = val→ x in q′ , _ , qq , fg yz r , J.acc₀ y (first→ qq mn)
      acc→ (I.acc a x l nx) =
        let (q₁ , _ , qq₁ , s , a′) = acc→ a
            (q′ , b , qq , r , y)   = val→ x
        in q′ , _ , qq , fg s r , J.acc a′ y (lt qq₁ qq l) (next→ qq₁ qq nx)

      go : Fwd φ S I.ScanT J.ScanT
      go (I.sval a) = let (q′ , b , qq , s , a′) = acc→ a in q′ , _ , qq , out s , J.sval a′
      go (I.sstep x) with forth w x
      ... | _ , _ , kk , skip , y = _ , _ , kk , skip , J.sstep y
      go (I.spin x) with forth w x
      ... | _ , _ , kk , pin r , y = _ , _ , kk , pin r , J.spin y
      go (I.send x) with forth w x
      ... | _ , _ , kk , end , y = _ , _ , kk , end , J.send y

scanᴿ : ∀ φ {A B X Y} {R : Rel A B} {S : Rel X Y} {f : X → A → X} {g : Y → B → Y} {y₀ z₀ d d′}
      → (∀ {x y a b} → S x y → R a b → S (f x a) (g y b)) → S y₀ z₀ → DenR φ R d d′ → DenR φ S (Op.scan f y₀ d) (Op.scan g z₀ d′)
scanᴿ φ {R = R} {S} fg yz w .on pp = trunc φ (rows (scanF φ {R = R} {S} fg yz (on w pp)) (scanF (flip φ) {R = R ⁻} {S ⁻} fg yz (turn (on w pp))))

module _ (φ : Shift) {A B} {R : Rel A B} {p : A → Bool} {q : B → Bool} (i : Bool) (pq : ∀ {a b} → R a b → p a ≡ q b) where

  takeF : ∀ {t t′} → Rows φ R t t′ → Fwd φ R (TakeWhile.TakeT i p t) (TakeWhile.TakeT i q t′)
  takeF {t} {t′} w = go
    where
      open Kept φ
      open Match φ w
      module I = TakeWhile i p t
      module J = TakeWhile i q t′

      off : ∀ {k k′} → k ~ k′ → ¬ I.Failed k → ¬ J.Failed k′
      off kk h (_ , _ , y , no , l) =
        let (_ , _ , qq , r , x) = val← y in h (_ , _ , x , subst (λ z → T (not z)) (sym (pq r)) no , tl qq kk l)

      go : Fwd φ R I.TakeT J.TakeT
      go (I.pass x y h) = let (_ , _ , kk , r , x′) = val→ x in _ , _ , kk , out r , J.pass x′ (subst T (pq r) y) (off kk h)
      go (I.fail x n h inc) = let (_ , _ , kk , r , x′) = val→ x in
        _ , _ , step kk plain-ix , out r , J.fail x′ (subst (λ z → T (not z)) (pq r) n) (off kk h) inc
      go (I.stop x n h) = let (_ , _ , kk , r , x′) = val→ x in
        _ , _ , step kk plain-last , end , J.stop x′ (subst (λ z → T (not z)) (pq r) n) (off kk h)
      go (I.step x h) with forth w x
      ... | _ , _ , kk , skip , y = _ , _ , kk , skip , J.step y (off kk h)
      go (I.tend x h) with forth w x
      ... | _ , _ , kk , end , y = _ , _ , kk , end , J.tend y (off kk h)
      go (I.left x h j) with forth w x
      ... | _ , _ , kk , pin r , y = _ , _ , kk , pin r , J.left y (off r h) (in′ r kk j)

takeWhileᴿ : ∀ φ {A B} {R : Rel A B} {p : A → Bool} {q : B → Bool} {d d′} i → (∀ {a b} → R a b → p a ≡ q b)
           → DenR φ R d d′ → DenR φ R (Op.takeWhile i p d) (Op.takeWhile i q d′)
takeWhileᴿ φ {R = R} i pq w .on pp = trunc φ (rows (takeF φ {R = R} i pq (on w pp)) (takeF (flip φ) {R = R ⁻} i (λ r → sym (pq r)) (turn (on w pp))))

------------------------------------------------------------------------
-- A hot, joined

module _ (φ : Shift) {A B} {R : Rel A B} where
  open Kept φ

  properF : ∀ {t t′} → Rows φ R t t′ → Fwd φ R (Proper t) (Proper t′)
  properF w (x , h) = let (k , e , kk , ee , y) = forth w x in
    k , e , kk , ee , y , λ z → let (_ , cc , x′) = Match.end← φ w z in le kk cc (h x′)

  rejoinF : ∀ {t t′ p p′} → Rows φ R t t′ → p ~ p′ → Fwd φ R (Rejoin p t) (Rejoin p′ t′)
  rejoinF w pp (shown x b l) = let (_ , _ , kk , ee , y) = forth w x in _ , _ , deliver kk pp , ee , shown y (bare ee b) (lt pp kk l)
  rejoinF w pp (heard x l) with forth w x
  ... | _ , _ , kk , pin _ , y = _ , _ , deliver kk pp , skip , heard y (lt pp kk l)
  rejoinF w pp (ended x l) with forth w x
  ... | _ , _ , kk , end , y = _ , _ , deliver kk pp , end , ended y (lt pp kk l)
  rejoinF w pp (late x l) with forth w x
  ... | _ , _ , kk , end , y = _ , _ , step pp plain-last , end , late y (le kk pp l)

properᴿ : ∀ φ {A B} {R : Rel A B} {t t′} → Rows φ R t t′ → Rows φ R (Proper t) (Proper t′)
properᴿ φ w = rows (properF φ w) (properF (flip φ) (turn w))

hotᴿ : ∀ φ {A B} {R : Rel A B} {t t′} → Rows φ R t t′ → DenR φ R (hot t) (hot t′)
hotᴿ φ w .on pp = trunc φ (rows (rejoinF φ w pp) (rejoinF (flip φ) (turn w) pp))

------------------------------------------------------------------------
-- Connect

module _ (φ : Shift) {A B X Y} {R : Rel A B} {S : Rel X Y} where
  open Kept φ

  connF : ∀ {σ σ′ β β′ p p′} → Rows φ R σ σ′ → Rows φ S β β′ → p ~ p′ → Fwd φ S (Connecting.ConnT p σ β) (Connecting.ConnT p′ σ′ β′)
  connF {σ} {σ′} {β} {β′} {p} {p′} v w pp = go
    where
      module I = Connecting p σ β
      module J = Connecting p′ σ′ β′

      rr : I.r ~ J.r
      rr = step pp plain-ix

      alive : ∀ {k k′} → k ~ k′ → I.Alive k → J.Alive k′
      alive kk h z = let (_ , cc , y) = Match.end← φ w z in lt kk cc (h y)

      go : Fwd φ S I.ConnT J.ConnT
      go (I.body x)       = let (k , e , kk , ee , y) = forth w x in k , e , kk , ee , J.body y
      go (I.burst x i)    = let (_ , _ , kk , _ , y) = forth v x in _ , _ , step kk plain-ix , pin pp , J.burst y (in′ rr kk i)
      go (I.echo x a u i) = let (_ , _ , kk , ee , y) = forth v x in _ , _ , step kk plain-ix , skip , J.echo y (alive kk a) (unpinned ee u) (ni rr kk i)
      go (I.kept x a i j) with forth v x
      ... | _ , _ , kk , pin ss , y = _ , _ , step kk plain-ix , pin ss , J.kept y (alive ss a) (ni rr kk i) (in′ ss kk j)

connectᴿ : ∀ φ {A B X Y} {R : Rel A B} {S : Rel X Y} {s s′ F F′} → DenR φ R s s′
         → (∀ {t t′} → Rows φ R t t′ → DenR φ S (F (hot t)) (F′ (hot t′))) → DenR φ S (Op.connect s F) (Op.connect s′ F′)
connectᴿ φ {R = R} {S} v w .on pp = trunc φ (rows (connF φ {R = R} {S} σ β pp) (connF (flip φ) {R = R ⁻} {S ⁻} (turn σ) (turn β) pp))
  where
    σ = on v (Shift.step φ pp plain-ix)
    β = on (w (properᴿ φ σ)) (Shift.step φ pp plain-ix)

------------------------------------------------------------------------
-- Joiners

-- Each part of a joiner answers to the other's.
record Parts (φ : Shift) {A B X Y} (R : Rel A B) (S : Rel X Y) (o : EmissionSet A) (o′ : EmissionSet B)
             (L : Pos → A → EmissionSet X) (L′ : Pos → B → EmissionSet Y)
             (Runs Runs′ : Pos → Set) (Cut Cut′ : Pos → Pos → Set) (Hand Hand′ : Pos → Set) : Set where
  open Shift φ
  field
    outer : Rows φ R o o′
    lanes : ∀ {q q′ a b} → q ~ q′ → o q (out a) → o′ q′ (out b) → R a b → Rows φ S (L q a) (L′ q′ b)
    runs  : ∀ {q q′} → q ~ q′ → (Runs q → Runs′ q′) × (Runs′ q′ → Runs q)
    cuts  : ∀ {q q′ k k′} → q ~ q′ → k ~ k′ → (Cut q k → Cut′ q′ k′) × (Cut′ q′ k′ → Cut q k)
    hands : ∀ {c c′} → c ~ c′ → (Hand c → Hand′ c′) × (Hand′ c′ → Hand c)

turnᴾ : ∀ {φ A B X Y} {R : Rel A B} {S : Rel X Y} {o o′ L L′ Ru Ru′ C C′ H H′}
      → Parts φ R S o o′ L L′ Ru Ru′ C C′ H H′ → Parts (flip φ) (R ⁻) (S ⁻) o′ o L′ L Ru′ Ru C′ C H′ H
turnᴾ P = record
  { outer = turn outer ; lanes = λ qq y x r → turn (lanes qq x y r)
  ; runs = λ qq → proj₂ (runs qq) , proj₁ (runs qq) ; cuts = λ qq kk → proj₂ (cuts qq kk) , proj₁ (cuts qq kk)
  ; hands = λ cc → proj₂ (hands cc) , proj₁ (hands cc) }
  where open Parts P

module _ (φ : Shift) {A B X Y} {R : Rel A B} {S : Rel X Y} {o o′ L L′ Ru Ru′ C C′ H H′}
         (P : Parts φ R S o o′ L L′ Ru Ru′ C C′ H H′) where
  open Kept φ
  open Parts P
  open Match φ outer

  private
    module I = Joining L o (λ _ _ → ⊥) (Ended o) Ru C H
    module J = Joining L′ o′ (λ _ _ → ⊥) (Ended o′) Ru′ C′ H′

  done→ : ∀ {c c′} → c ~ c′ → I.Done c → J.Done c′
  done→ cc (ov , al) = end-by→ cc ov , λ y ru l nc →
    let (_ , _ , qq , r , x) = val← y in
    Match.end-by→ φ (lanes qq x y r) cc (al x (proj₂ (runs qq) ru) (tl qq cc l) λ h → nc (proj₁ (cuts qq cc) h))

module _ (φ : Shift) {A B X Y} {R : Rel A B} {S : Rel X Y} {o o′ L L′ Ru Ru′ C C′ H H′}
         (P : Parts φ R S o o′ L L′ Ru Ru′ C C′ H H′) where
  open Kept φ
  open Parts P
  open Match φ outer

  private
    module I = Joining L o (λ _ _ → ⊥) (Ended o) Ru C H
    module J = Joining L′ o′ (λ _ _ → ⊥) (Ended o′) Ru′ C′ H′

    dn : ∀ {c c′} → c ~ c′ → I.Done c → J.Done c′
    dn = done→ φ P

    nd : ∀ {c c′} → c ~ c′ → ¬ I.Done c → ¬ J.Done c′
    nd cc h d = h (done→ (flip φ) (turnᴾ P) cc d)

    nc : ∀ {q q′ k k′} → q ~ q′ → k ~ k′ → ¬ C q k → ¬ C′ q′ k′
    nc qq kk h c = h (proj₂ (cuts qq kk) c)

    nh : ∀ {c c′} → c ~ c′ → ¬ H c → ¬ H′ c′
    nh cc h c = h (proj₂ (hands cc) c)

    -- A lane's row, matched.
    row : ∀ {q a k e} → o q (out a) → L q a k e
        → Σ Pos λ q′ → Σ B λ b → q ~ q′ × o′ q′ (out b) × Σ Pos λ k′ → Σ (Ev Y) λ e′ → k ~ k′ × EvR φ S e e′ × L′ q′ b k′ e′
    row x l = let (q′ , b , qq , r , y) = val→ x in q′ , b , qq , y , forth (lanes qq x y r) l

  joinF : Fwd φ S I.JoinT J.JoinT
  joinF (I.val x) = let (_ , _ , qq , _ , y) = val→ x in _ , _ , step qq plain-ix , skip , J.val y
  joinF (I.step x) with forth outer x
  ... | _ , _ , kk , skip , y = _ , _ , kk , skip , J.step y
  joinF (I.opin x) with forth outer x
  ... | _ , _ , kk , pin r , y = _ , _ , kk , pin r , J.opin y
  joinF (I.oend x d) with forth outer x
  ... | _ , _ , kk , end , y = _ , _ , kk , end , J.oend y (dn kk d)
  joinF (I.opass x d) with forth outer x
  ... | _ , _ , kk , end , y = _ , _ , kk , skip , J.opass y (nd kk d)
  joinF (I.lane x ru l c w) with row x l
  ... | _ , _ , qq , y , _ , _ , kk , ee , m = _ , _ , kk , ee , J.lane y (proj₁ (runs qq) ru) m (nc qq kk c) (work ee w)
  joinF (I.lend x ru l c h d) with row x l
  ... | _ , _ , qq , y , _ , _ , kk , end , m = _ , _ , kk , end , J.lend y (proj₁ (runs qq) ru) m (nc qq kk c) (nh kk h) (dn kk d)
  joinF (I.lpass x ru l c h d) with row x l
  ... | _ , _ , qq , y , _ , _ , kk , end , m = _ , _ , kk , skip , J.lpass y (proj₁ (runs qq) ru) m (nc qq kk c) (nh kk h) (nd kk d)
  joinF (I.hand x ru l c h) with row x l
  ... | _ , _ , qq , y , _ , _ , kk , end , m = _ , _ , step kk plain-ix , skip , J.hand y (proj₁ (runs qq) ru) m (nc qq kk c) (proj₁ (hands kk) h)
  joinF (I.left x ru l c i) with row x l
  ... | _ , _ , qq , y , _ , _ , kk , pin ss , m = _ , _ , kk , pin ss , J.left y (proj₁ (runs qq) ru) m (nc qq ss c) (in′ ss kk i)
  joinF (I.run () _)
  joinF (I.rend () _ _)
  joinF (I.rpass () _ _)
  joinF (I.rhand () _)

joinᴿ : ∀ φ {A B X Y} {R : Rel A B} {S : Rel X Y} {o o′ L L′ Ru Ru′ C C′ H H′}
      → Parts φ R S o o′ L L′ Ru Ru′ C C′ H H′
      → Rows φ S (Truncate (Joining.JoinT L o (λ _ _ → ⊥) (Ended o) Ru C H)) (Truncate (Joining.JoinT L′ o′ (λ _ _ → ⊥) (Ended o′) Ru′ C′ H′))
joinᴿ φ P = trunc φ (rows (joinF φ P) (joinF (flip φ) (turnᴾ P)))

-- A lane read where its value arrived.
laneᴿ : ∀ φ {X Y} {S : Rel X Y} {d d′} → DenR φ S d d′ → ∀ {s s′} → Shift._~_ φ s s′
      → Rows φ S (After d s) (After d′ s′)
laneᴿ φ {S = S} {d} {d′} w {s} {s′} ss = rows (go φ {d = d} {d′} (forth (on w ss)) ss) (go (flip φ) {d = d′} {d} (back (on w ss)) ss)
  where
    go : ∀ φ {X Y} {S : Rel X Y} {d d′ s s′} → Fwd φ S (enter d s) (enter d′ s′) → Shift._~_ φ s s′ → Fwd φ S (After d s) (After d′ s′)
    go φ w ss (x , l) = let (k , e , kk , ee , y) = w x in k , e , kk , ee , y , Kept.lt φ ss kk l

-- Every value's lane at its second child, some run and some cut.
module _ (φ : Shift) {A B X Y} {R : Rel A B} {S : Rel X Y} {f : A → Den X} {g : B → Den Y} (fg : ∀ {a b} → R a b → DenR φ S (f a) (g b)) where
  open Shift φ

  lanesᴿ : ∀ {q q′ a b} → q ~ q′ → R a b → Rows φ S (LaneOf f q a) (LaneOf g q′ b)
  lanesᴿ {a = a} {b} qq r = laneᴿ φ (fg r) (step qq plain-ix)

  joinerᴾ : ∀ {o o′ Ru Ru′ C C′} → Rows φ R o o′
          → (∀ {q q′} → q ~ q′ → (Ru q → Ru′ q′) × (Ru′ q′ → Ru q))
          → (∀ {q q′ k k′} → q ~ q′ → k ~ k′ → (C q k → C′ q′ k′) × (C′ q′ k′ → C q k))
          → Parts φ R S o o′ (LaneOf f) (LaneOf g) Ru Ru′ C C′ (λ _ → ⊥) (λ _ → ⊥)
  joinerᴾ w ru cu = record { outer = w ; lanes = λ qq _ _ r → lanesᴿ qq r ; runs = ru ; cuts = cu ; hands = λ _ → (λ ()) , (λ ()) }

supF : ∀ φ {A B} {R : Rel A B} {o o′} → Rows φ R o o′ → ∀ {q q′ k k′} → Shift._~_ φ q q′ → Shift._~_ φ k k′ → Superseded o q k → Superseded o′ q′ k′
supF φ w qq kk (_ , _ , x , l , m) = let (_ , _ , rr , _ , y) = Match.val→ φ w x in _ , _ , y , Kept.lt φ qq rr l , Kept.lt φ rr kk m

module _ (φ : Shift) {A B X Y} {R : Rel A B} {S : Rel X Y} {o o′} (w : Rows φ R o o′) {L : Pos → A → EmissionSet X} {L′ : Pos → B → EmissionSet Y}
         (lanes : ∀ {q q′ a b} → Shift._~_ φ q q′ → R a b → Rows φ S (L q a) (L′ q′ b)) where
  open Kept φ
  open Match φ w
  private
    module I = ExhaustOn L o
    module J = ExhaustOn L′ o′

  curF : ∀ {q r} → I.Cur q r → Σ Pos λ q′ → Σ Pos λ r′ → q ~ q′ × r ~ r′ × J.Cur q′ r′
  curF (I.cur₀ x mn) = let (_ , _ , qq , _ , y) = val→ x in _ , _ , qq , qq , J.cur₀ y (first→ qq mn)
  curF (I.run cu x l cl x₂ lt₂ nx) with curF cu | val→ x | val→ x₂
  ... | _ , _ , qq₁ , rr , cu′ | _ , _ , rr′ , r , y | _ , _ , qq₂ , _ , y₂ with func rr rr′ | Match.end→ φ (lanes rr′ r) l
  ...   | refl | _ , cc , l′ = _ , _ , qq₂ , qq₂ , J.run cu′ y l′ (lt cc qq₂ cl) y₂ (lt qq₁ qq₂ lt₂) (next→ qq₁ qq₂ nx)
  curF (I.drop cu x h x₂ lt₂ nx) with curF cu | val→ x | val→ x₂
  ... | _ , _ , qq₁ , rr , cu′ | _ , _ , rr′ , r , y | _ , _ , qq₂ , _ , y₂ with func rr rr′
  ...   | refl = _ , _ , qq₂ , rr , J.drop cu′ y (λ z → let (_ , cc , l) = Match.end← φ (lanes rr′ r) z in le qq₂ cc (h l)) y₂ (lt qq₁ qq₂ lt₂) (next→ qq₁ qq₂ nx)

  runF : ∀ {q q′} → q ~ q′ → I.Cur q q → J.Cur q′ q′
  runF qq cu with curF cu
  ... | _ , _ , a , b , cu′ with func qq a | func qq b
  ...   | refl | refl = cu′

------------------------------------------------------------------------
-- A bounded merge

module _ (φ : Shift) where
  open Kept φ

  -- Two lanes' ends, one for one.
  PredF PredR : (Pos → Set) → (Pos → Set) → Set
  PredF l l′ = ∀ {c} → l c → Σ Pos λ c′ → c ~ c′ × l′ c′
  PredR l l′ = PredF l l′ × (∀ {c′} → l′ c′ → Σ Pos λ c → c ~ c′ × l c)

module _ (φ : Shift) {A B X Y} {R : Rel A B} {S : Rel X Y} {f : A → Den X} {g : B → Den Y} (fg : ∀ {a b} → R a b → DenR φ S (f a) (g b))
         (n : ℕ) {o o′} (w : Rows φ R o o′) where
  open Kept φ
  open Match φ w
  open Values using (Nth; first; next)
  private
    module I = Bounded n f o
    module J = Bounded n g o′

  kthF : ∀ {P P′ : Pos → Set} {ls ls′} → (∀ {c c′} → c ~ c′ → P c → P′ c′) → Pointwise (PredF φ) ls ls′ → ∀ k → I.Kth P ls k → J.Kth P′ ls′ k
  kthF h (l ∷ ls) zero    (inj₁ (_ , x , p)) = let (_ , cc , y) = l x in inj₁ (_ , y , h cc p)
  kthF h (l ∷ ls) zero    (inj₂ r)           = inj₂ (kthF h ls zero r)
  kthF h (l ∷ ls) (suc k) (inj₁ ((_ , x , p) , r)) = let (_ , cc , y) = l x in inj₁ ((_ , y , h cc p) , kthF h ls k r)
  kthF h (l ∷ ls) (suc k) (inj₂ r)           = inj₂ (kthF h ls (suc k) r)

  -- The i-th value, matched with a given one.
  nthF : ∀ {i q a} → Nth o i q a → Σ Pos λ q′ → Σ B λ b → q ~ q′ × R a b × Nth o′ i q′ b
  nthF (first x mn) = let (_ , _ , qq , r , y) = val→ x in _ , _ , qq , r , first y (first→ qq mn)
  nthF (next m x l nx) = let (_ , _ , qq₁ , _ , m′) = nthF m ; (_ , _ , qq , r , y) = val→ x in
    _ , _ , qq , r , next m′ y (lt qq₁ qq l) (next→ qq₁ qq nx)

  nth-at : ∀ {i q q′ a b} → Nth o i q a → q ~ q′ → o′ q′ (out b) → Nth o′ i q′ b
  nth-at (first x mn)    qq y = first y (first→ qq mn)
  nth-at (next m x l nx) qq y = let (_ , _ , qq₁ , _ , m′) = nthF m in next m′ y (lt qq₁ qq l) (next→ qq₁ qq nx)

module _ (φ : Shift) {A B X Y} {R : Rel A B} {S : Rel X Y} {f : A → Den X} {g : B → Den Y} (fg : ∀ {a b} → R a b → DenR φ S (f a) (g b))
         (n : ℕ) {o o′} (w : Rows φ R o o′) where
  open Kept φ
  private
    module I = Bounded n f o
    module J = Bounded n g o′

    fw : ∀ {ls ls′} → Pointwise (PredR φ) ls ls′ → Pointwise (PredF φ) ls ls′
    fw []       = []
    fw (l ∷ ls) = proj₁ l ∷ fw ls

    bw : ∀ {ls ls′} → Pointwise (PredR φ) ls ls′ → Pointwise (PredF (flip φ)) ls′ ls
    bw []       = []
    bw (l ∷ ls) = proj₂ l ∷ bw ls

  startsF : ∀ {i q q′ ls ls′ s} → q ~ q′ → Pointwise (PredR φ) ls ls′ → I.Starts i q ls s → Σ Pos λ s′ → s ~ s′ × J.Starts i q′ ls′ s′
  startsF qq ll (I.room l)      = _ , step qq plain-ix , J.room l
  startsF {i} qq ll (I.freed l k) = _ , step qq plain-ix , J.freed l (kthF φ fg n w (λ cc → lt cc qq) (fw ll) (i ∸ n) k)
  startsF {i} qq ll (I.queued {c} l qc at by nb) with ended-at at (fw ll)
    where
      -- Where a lane ends, one does.
      ended-at : ∀ {ls ls′ c} → I.Kth (_≡ c) ls 0 → Pointwise (PredF φ) ls ls′ → Σ Pos λ c′ → c ~ c′
      ended-at (inj₁ (_ , x , refl)) (l ∷ _)  = let (c′ , cc , _) = l x in c′ , cc
      ended-at (inj₂ r)              (_ ∷ ls) = ended-at r ls
  ... | c′ , cc = _ , step cc plain-ix , J.queued l (lt qq cc qc)
    (kthF φ fg n w (λ { dd refl → func dd cc }) (fw ll) 0 at)
    (kthF φ fg n w (λ dd → le dd cc) (fw ll) (i ∸ n) by)
    λ k → nb (kthF (flip φ) (λ r → turnᴰ (fg r)) n (turn w) (λ dd → tl dd cc) (bw ll) (i ∸ n) k)

  endsF : ∀ {i ls ls′} → Pointwise (PredR φ) ls ls′ → PredF φ (I.Ends i ls) (J.Ends i ls′)
  endsF ll (q , a , s , nt , st , x , l) =
    let (_ , b , qq , r , nt′) = nthF φ fg n w nt
        (s′ , ss , st′)        = startsF qq ll st
        (c′ , _ , cc , ee , y)  = forth (laneᴿ φ (fg r) ss) (x , l)
    in _ , cc , _ , _ , _ , nt′ , st′ , ending (After (g b) s′ c′) ee y
    where
      ending : ∀ {e′} (Z : Ev Y → Set) → EvR φ S end e′ → Z e′ → Z end
      ending Z end y = y

module _ (φ : Shift) {A B X Y} {R : Rel A B} {S : Rel X Y} {f : A → Den X} {g : B → Den Y} (fg : ∀ {a b} → R a b → DenR φ S (f a) (g b))
         (n : ℕ) {o o′} (w : Rows φ R o o′) where
  open Kept φ
  private
    module I = Bounded n f o
    module J = Bounded n g o′

    turnˡ : ∀ {ls ls′} → Pointwise (PredR φ) ls ls′ → Pointwise (PredR (flip φ)) ls′ ls
    turnˡ []       = []
    turnˡ (l ∷ ls) = (proj₂ l , proj₁ l) ∷ turnˡ ls

  schedᴿ : ∀ i → Pointwise (PredR φ) (I.Sched i) (J.Sched i)
  schedᴿ zero    = []
  schedᴿ (suc i) = (endsF φ fg n w (schedᴿ i) , endsF (flip φ) (λ r → turnᴰ (fg r)) n (turn w) (turnˡ (schedᴿ i))) ∷ schedᴿ i

  subF : ∀ {i q q′ s a b} → q ~ q′ → o′ q′ (out b) → I.Sub i q s a → Σ Pos λ s′ → s ~ s′ × J.Sub i q′ s′ b
  subF {i} qq y (nt , st) = let (_ , ss , st′) = startsF φ fg n w qq (schedᴿ i) st in _ , ss , nth-at φ fg n w nt qq y , st′

module _ (φ : Shift) {A B X Y} {R : Rel A B} {S : Rel X Y} {f : A → Den X} {g : B → Den Y} (fg : ∀ {a b} → R a b → DenR φ S (f a) (g b))
         (n : ℕ) {o o′} (w : Rows φ R o o′) where
  open Kept φ
  private
    module I = Bounded n f o
    module J = Bounded n g o′

  bLaneF : ∀ {q q′ a b} → q ~ q′ → o′ q′ (out b) → R a b → Fwd φ S (I.Lane q a) (J.Lane q′ b)
  bLaneF qq y r (i , s , sb , z) =
    let (s′ , ss , sb′)        = subF φ fg n w qq y sb
        (k′ , e′ , kk , ee , z′) = forth (laneᴿ φ (fg r) ss) z
    in k′ , e′ , kk , ee , i , s′ , sb′ , z′

  idxF : ∀ {q q′} → q ~ q′ → I.Indexed q → J.Indexed q′
  idxF qq (i , a , nt) with nthF φ fg n w nt
  ... | _ , b , qq′ , _ , nt′ with func qq qq′
  ...   | refl = i , b , nt′

  queuedF : ∀ {c c′} → c ~ c′ → I.Queued c → J.Queued c′
  queuedF cc (i , q , a , nt , st) with nthF φ fg n w nt
  ... | q′ , b , qq , _ , nt′ with startsF φ fg n w qq (schedᴿ φ fg n w i) st
  ...   | _ , ss , st′ with func ss (step cc plain-ix)
  ...     | refl = i , q′ , b , nt′ , st′

------------------------------------------------------------------------
-- FlatMap

flatMapᴿ : ∀ φ {A B X Y} {R : Rel A B} {S : Rel X Y} {f : A → Den X} {g : B → Den Y} {d d′} op
         → (∀ {a b} → R a b → DenR φ S (f a) (g b)) → DenR φ R d d′ → DenR φ S (Op.flatMap op f d) (Op.flatMap op g d′)
flatMapᴿ φ (mergeᶠ nothing) fg w .on pp = joinᴿ φ (joinerᴾ φ fg (on w pp) (λ _ → (λ x → x) , (λ x → x)) (λ _ _ → (λ ()) , (λ ())))
flatMapᴿ φ {R = R} {S} {f} {g} (mergeᶠ (just n)) fg w .on pp = joinᴿ φ record
  { outer = v
  ; lanes = λ qq x y r → rows (bLaneF φ fg n v qq y r) (bLaneF (flip φ) gf n (turn v) qq x r)
  ; runs  = λ qq → idxF φ fg n v qq , idxF (flip φ) gf n (turn v) qq
  ; cuts  = λ _ _ → (λ ()) , (λ ())
  ; hands = λ cc → queuedF φ fg n v cc , queuedF (flip φ) gf n (turn v) cc }
  where
    v = on w pp
    gf : ∀ {b a} → (R ⁻) b a → DenR (flip φ) (S ⁻) (g b) (f a)
    gf r = turnᴰ (fg r)
flatMapᴿ φ switchᶠ fg w .on pp =
  joinᴿ φ (joinerᴾ φ fg (on w pp) (λ _ → (λ x → x) , (λ x → x)) (λ qq kk → supF φ (on w pp) qq kk , supF (flip φ) (turn (on w pp)) qq kk))
flatMapᴿ φ {R = R} {S} {f} {g} exhaustᶠ fg w .on pp = joinᴿ φ (joinerᴾ φ fg (on w pp)
  (λ qq → runF φ {R = R} {S} (on w pp) {L = LaneOf f} {LaneOf g} (λ {_} {_} {a} {b} rr r → lanesᴿ φ {R = R} fg {a = a} {b} rr r) qq
        , runF (flip φ) {R = R ⁻} {S ⁻} (turn (on w pp)) {LaneOf g} {LaneOf f} (λ {_} {_} {b} {a} rr r → turn (lanesᴿ φ {R = R} fg {a = a} {b} rr r)) qq) (λ _ _ → (λ ()) , (λ ())))
