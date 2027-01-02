{-# OPTIONS --safe --guardedness #-}

-- THE MACHINE SETTLING, in the live run: a step of its own, or a cold
-- started — its cell a new one, its first frame to run, every other leaf
-- past it — or none left, and the call returns (`settle-next`).
open import operation.driver.Scripted using (Memory; module Scripted)
open import operation.driver.Pure using (PureObs; due; opening; module Machine; module World)
open import Data.List using (List; []; _∷_; [_]; _++_; map; length)

module adequacy.Lived.Settles (V : Memory) (R : Set) (o : PureObs [] R) where

open import Data.Bool using (true; false)
open import Data.Empty using (⊥)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (length-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_; tabulate; zipWith) renaming (map to all-map; lookup to all-look)
open import Data.List.Relation.Unary.All.Properties using (++⁺; ++⁻ˡ; ++⁻ʳ)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Maybe using (just)
open import Data.Nat using (suc; _≤_; s≤s)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; n≤1+n; m≤n+m; <-irrefl)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Tree using (cold)
open import denotation.Events using (Timeline; fixed; seat; tape) renaming (ending to endingᵀ)
open import denotation.Position using (Time; instant; nested; ix; shutAt)
open import operation.Key using (Key; after; _<ᴷ_; clash; at-after) renaming (at to atᴷ)
open import operation.Live using (Inbox; Leaf; made; told; opened)
open import operation.driver.Scripted using (Script; script)
import operation.Places as Places
import operation.Reread as Reread
open import adequacy.KeyOrder using (module Driver)
open import adequacy.Path using (path)
open import adequacy.Pushed.Nest using (Local)
open import adequacy.Pushed.Search using (Sinceᵀ)
open import adequacy.Pushed.Reach using (Reached; reached; same; onto; pop-by; open-by; step-by; hush-by; none-left) renaming (goes to onwards; last to finally)
open import adequacy.Pushed.Tapes using (at-all; begun; burst-done)
import adequacy.Pushed.Tapes as Tapes
open import adequacy.Pushed.Under using (Below; below-under; below-not; under-refl; shut-past)
open import adequacy.Lived.Moves V R o using (module P; module L; Live; live; one; freely; turned-on; quietly; Halts; halts-free; Loops; ends; first; level-in; settling; looping; Next; stops; falls; steps)
open import adequacy.Lived.Reads V R using (see; unsee; K-as; apart-out)
open import adequacy.Lived.Sane V R using (Place; places; everyK; Level; level; within; seen; ref; Apart; Stands; first; fits; Each; Sane; others; Wrote; grown; told-in; made-in; made; told)
open import adequacy.Lived.Turn V R using (K; pure; stops; goes; starts; settled-as; Hushed)
import adequacy.Lived.Word as Word
open import adequacy.Lived.Word using (Near; Ahead; Told; near-opening; open-far; told-new)

open Memory V using (Mem; at; size; read; new; new-at; new-size; new-read; new-else)
open Scripted V R using (Made; view; Sim; sim; viewed; module Liveᴹ)
open Scripted.Live V R using (module Ends)
open Liveᴹ using (Conf; Shown; ⟨_,_,_,_⟩; Ctx; St; plug; dirs; pend; coldS; absorbed; subscribing; rising; poke)
open Places Timeline (Leaf Made) using (before; around; hole; hole-of; poke-leaf) renaming (after to afterᶜ)
open Driver R using (outcome)
private
  module Lᴸ = Scripted.Live.Loop V R
  Own = λ {A} (r : Made A) m → Inbox.own (read r m)

------------------------------------------------------------------------
-- What each needs

longer : ∀ hs {ls : List L.Frame} → length ls ≤ length (hs ++ ls)
longer hs {ls} = ≤-trans (m≤n+m (length ls) (length hs)) (≤-reflexive (sym (length-++ hs)))

-- A loop of pushes has the machine at rest.
rested : ∀ {I rs q fs k₀ m} (k : Conf R) → Reached o I rs (P.burst q ∷ fs) k₀ (K m k) → Conf.mode k ≡ absorbed
rested ⟨ _ , _ , absorbed    , _ ⟩ _ = refl
rested ⟨ _ , _ , subscribing , _ ⟩ (reached _ _ ())
rested ⟨ _ , _ , rising _    , _ ⟩ (reached _ _ ())

-- With what one script has left as it was, the run reads as it did.
K-same : ∀ {m m₁ π A} {r : Made A} {s} (k : Conf R) → AllPairs Apart (map ref (everyK k)) → (π , A , made r) ∈ everyK k → Wrote r s m m₁
       → Script.left s ≡ view m (made r) → K m k ≡ K m₁ k
K-same {m} {m₁} {r = r} k ap mem w e = K-as k (all-map alike (others ap mem))
  where
    alike : ∀ {y} → y ≡ (_ , _ , made r) ⊎ Apart (just (at r)) (ref y) → seen m y ≡ seen m₁ y
    alike (inj₁ refl) = trans (sym e) (sym (cong Script.left (Wrote.own′ w)))
    alike {_ , _ , made r′} (inj₂ ne) = sym (cong (λ b → Script.left (Inbox.own b)) (Wrote.else′ w r′ ne))
    alike {_ , _ , told _}  (inj₂ ne) = refl

-- The chain's side of a push with nothing to say.
quelled : ∀ {I rs π fs k₀ k m A} {r : Made A} {s′ m₁} → Reached o I rs (P.push π ∷ fs) k₀ (K m k) → Hushed k m π r s′ m₁
        → Σ Time λ t → Σ (Machine.Conf R) λ k₁ → Driver.step R k₀ ≡ outcome [] t k₁ × Reached o I (rs ++ []) fs k₁ (K m₁ k)
quelled R₁ h with step-by o R₁ (λ ()) (Hushed.push h)
... | onwards {t = t} e _ R₂ = t , _ , e , onto o (pop-by o R₂ (hush-by o R₁ (Hushed.push h) (Hushed.rests h))) (Hushed.near h)

-- The leaf at a hole, and all else.
at-hole : ∀ {ν} {Γ A Γ′ B} (c : Ctx R Γ A) s {md q} (c′ : Ctx R Γ′ B) b l → plug c′ (coldS {u = ν} b l) ≡ plug c s
        → everyK ⟨ c , s , md , q ⟩ ≡ before c′ ++ (dirs c′ , B , l) ∷ afterᶜ c′
at-hole {ν} c s c′ b l fit = trans (cong (places []) (sym fit)) (around c′ (coldS {u = ν} b l))

apart-at : ∀ {ν} {φ Lv Γ A Γ′ B} (c : Ctx R Γ A) s {md q m} (c′ : Ctx R Γ′ B) b (r : Made B) → plug c′ (coldS {u = ν} b (made r)) ≡ plug c s
         → Sane φ Lv m (everyK ⟨ c , s , md , q ⟩) → All (λ y → Apart (just (at r)) (ref y)) (before c′ ++ afterᶜ c′)
apart-at c s {md} {q} c′ b r fit S = apart-out (before c′) (subst (λ ps → AllPairs Apart (map ref ps)) (at-hole c s {md} {q} c′ b (made r) fit) (Sane.apart S))

-- With something due, a cell has nothing waiting.
none-waits : ∀ {φ Lv m π A} {r : Made A} {κ} → Each φ Lv m (π , A , made r) → due (view m (made r)) ≡ just κ → Inbox.waiting (read r m) ≡ []
none-waits (made _ (fits (inj₁ w) _)) d = w
none-waits {r = r} (made _ (fits (inj₂ v) _)) d with trans (sym (cong due v)) d
... | ()

stands-at : ∀ {φ Lv m π A} {r : Made A} → Each φ Lv m (π , A , made r) → Stands π r (view m (made r)) φ Lv
stands-at (made _ (fits _ st)) = st

------------------------------------------------------------------------
-- A cold started

private
  -- The instant's end is told past all its subscriptions.
  no-shut : ∀ {q p} → Below q p → nested (shutAt p) ≡ nested q → ⊥
  no-shut {p = p} b refl = clash (at-after (shutAt p) [ ix 0 ]) (shut-past {shutAt p} {p} [ ix 0 ] (below-under b))

  -- What holds before and after a hole, and in it.
  fill : ∀ {T : Place → Set} B {As x} → All T (B ++ As) → T x → All T (B ++ x ∷ As)
  fill B h t = ++⁺ (++⁻ˡ B h) (t ∷ ++⁻ʳ B h)

  begun-at : ∀ {I rs b fs k₀ Γ A m} {c : Ctx R Γ A} {x p q} → let k = ⟨ c , pend (cold x) p , subscribing , q ⟩ in Reached o I rs (P.settle b ∷ fs) k₀ (K m k)
           → instant p ≡ I × (∀ {q} → P.burst (just q) ∈ fs → Below q p) × at-all (K m k) (Sinceᵀ (after p))
  begun-at (reached pth same i) = proj₂ (begun o (path pth) i)

  start-next : ∀ {I b hs ls fs Lv m rs k₀ Γ A} {c : Ctx R Γ A} (x : Timeline A) {p q ck} → let k = ⟨ c , pend (cold x) p , subscribing , q ⟩ in
               Halts hs → Loops ls fs Lv → Sane (within I) Lv m (everyK k) → Reached o I rs (P.settle b ∷ fs) k₀ (K m k)
             → (∀ h rs n → L.turned (L.settle b) (sim k m h rs n) ≡ L.settled b false (Liveᴹ.starting x p λ l → ⟨ c , coldS {u = p} true l , absorbed , p ⟩) (sim k m h rs n))
             → P.turned (P.settle b) (pure (K m k)) ≡ (P.burst (just p) ∷ P.settle b ∷ [] , World.sim Machine.⟨ Machine.Conf.ctx (K m k) , Machine.coldS {u = p} true (opening (seat x p) (tape x p)) , Machine.absorbed , p ⟩ ck [] 0)
             → Next (live (L.settle b ∷ hs ++ ls) k m) rs k₀
  start-next {I} {b} {fs = fs} {Lv} {m} {c = c} (endingᵀ a) {p} {q} H Ls S R₀ lv pu with begun-at {m = m} {c = c} {endingᵀ a} {p} {q} R₀ | step-by o R₀ (λ ()) pu
  ... | atI , below , olds | onwards e _ R₁ = steps (one (quietly tt id lv)) e tt (settling H Ls S₁ (pop-by o R₁ (burst-done o (K m k₁) past)))
    where
      t  = opening (shutAt p) (tape (endingᵀ a) p)
      k₁ : Conf R
      k₁ = ⟨ c , coldS {u = p} true (told t) , absorbed , p ⟩
      olds₁ : All (λ x → Sinceᵀ (after p) (seen m x)) (before c ++ afterᶜ c)
      olds₁ = subst (All _) (around c (pend (cold (endingᵀ a)) p)) (see ⟨ c , pend (cold (endingᵀ a)) p , subscribing , q ⟩ {T = Sinceᵀ (after p)} olds)
      past : at-all (K m k₁) (Sinceᵀ (after p))
      past = unsee k₁ {T = Sinceᵀ (after p)} (subst (All _) (sym (around c (coldS {u = p} true (told t)))) (fill (before c) olds₁ λ { refl → shut-past {p} {p} [ ix 0 ] (under-refl p) }))
      S₁ : Sane (within I) Lv m (everyK k₁)
      S₁ = subst (Sane _ Lv m) (sym (around c (coldS {u = p} true (told t))))
             (told-in (before c) (subst (Sane _ Lv m) (around c (pend (cold (endingᵀ a)) p)) S) (subst (λ J → Told J t) atI (told-new p a)) (λ i → no-shut (below (level-in Ls i))))
  start-next {I} {b} {fs = fs} {Lv} {m} {c = c} (fixed f) {p} {q} H Ls S R₀ lv pu with begun-at {m = m} {c = c} {fixed f} {p} {q} R₀ | step-by o R₀ (λ ()) pu
  ... | atI , below , olds | onwards {t = t} e _ R₁ = steps (one (quietly tt id lv)) e tt (looping (first r (dirs c) p b H Ls) S₁ (subst (Reached o _ _ _ _) K₁ R₁))
    where
      s₀ = script p p (opening p (f p))
      r  = proj₁ (new (opened p s₀) m)
      m₁ = proj₂ (new (opened p s₀) m)
      k₁ : Conf R
      k₁ = ⟨ c , coldS {u = p} true (made r) , absorbed , p ⟩
      got : read r m₁ ≡ opened p s₀
      got = new-read (opened p s₀) m
      S₀ : Sane (within I) Lv m (before c ++ afterᶜ c)
      S₀ = subst (Sane _ Lv m) (around c (pend (cold (fixed f)) p)) S
      -- Every other leaf's cell was there before.
      as-was : ∀ {y} → Each (within I) Lv m y → seen m₁ y ≡ seen m y
      as-was (made {r = r′} lt _) = cong (λ b → Script.left (Inbox.own b)) (new-else _ m r′ lt)
      as-was (told _)             = refl
      fresh : ∀ {y} → Each (within I) Lv m y → Apart (ref y) (just (at r))
      fresh (made lt _) e = <-irrefl (trans e (new-at _ m)) lt
      fresh (told _)      = tt
      still-past : ∀ {y} → Each (within I) Lv m y × Sinceᵀ (after p) (seen m y) → Sinceᵀ (after p) (seen m₁ y)
      still-past (ea , h) d = h (trans (sym (cong due (as-was ea))) d)
      olds₁ : All (λ x → Sinceᵀ (after p) (seen m₁ x)) (before c ++ afterᶜ c)
      olds₁ = zipWith still-past
                (Sane.each S₀ , subst (All _) (around c (pend (cold (fixed f)) p)) (see ⟨ c , pend (cold (fixed f)) p , subscribing , q ⟩ {T = Sinceᵀ (after p)} olds))
      here′ : view m₁ (made r) ≡ opening p (f p)
      here′ = cong (λ b → Script.left (Inbox.own b)) got
      opens : Local p (view m₁ (made r)) ⊎ Ahead I (view m₁ (made r))
      opens with open-far p (f p)
      ... | inj₁ lc = inj₁ (subst (Local p) (sym here′) lc)
      ... | inj₂ ah = inj₂ (subst (Ahead I) (sym here′) (subst (λ J → Ahead J (opening p (f p))) atI ah))
      S₁ : Sane (within I) (level r (dirs c) p ∷ Lv) m₁ (everyK k₁)
      S₁ = subst (Sane _ _ m₁) (sym (around c (coldS {u = p} true (made r))))
             (made-in (level r (dirs c) p) (before c) (grown S₀ (≤-trans (n≤1+n _) (≤-reflexive (sym (new-size _ m)))) (λ r′ → new-else _ m r′)) (all-map fresh (Sane.each S₀))
               (≤-reflexive (trans (cong suc (new-at _ m)) (sym (new-size _ m)))) (cong Inbox.waiting got) (cong (λ b → Script.from (Inbox.own b)) got) atI opens olds₁
               λ {l′} i h → below-not (subst (λ z → Below z p) (sym (near-opening (Level.from l′) p (f p) (subst (Near (Level.from l′)) here′ h))) (below (level-in Ls i))))
      K₁ : Machine.⟨ Machine.Conf.ctx (K m ⟨ c , pend (cold (fixed f)) p , subscribing , q ⟩) , Machine.coldS {u = p} true (opening p (f p)) , Machine.absorbed , p ⟩ ≡ K m₁ k₁
      K₁ = cong₂ (λ z t → Machine.⟨ z , Machine.coldS {u = p} true t , Machine.absorbed , p ⟩)
             (Reread.ctx-again Timeline (λ {A} → view m {A}) (λ {A} → view m₁ {A}) c (all-map (λ ea → sym (as-was ea)) (++⁻ˡ (before c) (Sane.each S₀))) (all-map (λ ea → sym (as-was ea)) (++⁻ʳ (before c) (Sane.each S₀))))
             (sym here′)

------------------------------------------------------------------------
-- The machine settling

settle-next : ∀ {I b hs ls fs Lv k m rs k₀} → Halts hs → Loops ls fs Lv → Sane (within I) Lv m (everyK k) → Reached o I rs (P.settle b ∷ fs) k₀ (K m k)
            → Next (live (L.settle b ∷ hs ++ ls) k m) rs k₀
settle-next {b = b} {hs} {k = k} {m} H Ls S R₀ with settled-as b k m
... | stops lv pu         = falls (one (freely (quietly tt id lv) (halts-free H))) (s≤s (longer hs)) (looping Ls S (pop-by o R₀ pu))
... | starts {x = x} refl lv pu = start-next x H Ls S R₀ lv pu
... | goes lv pu kp with step-by o R₀ (λ ()) pu
...   | onwards e o₁ R₁ = steps (one (turned-on tt id lv)) e o₁ (settling H Ls (subst (Sane _ _ _) (sym kp) S) R₁)
...   | finally e       = ends (one (turned-on tt id lv)) e
