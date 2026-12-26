{-# OPTIONS --safe --guardedness #-}

-- THE ROWS OF A CONCAT OF A LANE AND ONE VALUE AFTER IT (`cat-to`,
-- `cat-fr`), listed at any cut, the lane ending past the concat's own
-- outer if at all: a marker per item, the outer's end as a skip, the
-- lane's rows, and under the lane's end the hand-off, the value and the
-- end.  The value waits for the lane's end, and is over one step under
-- it.
module simultaneous.LateCat where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; s≤s; z≤n)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; mergeᶠ; flatMap; of)
open import denotation.Position using (Pos; ix; last; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Den; Ended; Work; After; _≺_; _≼_; module Values; module Bounded)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≺-trans; ≺-irrefl; ≺-absurd)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableKit using (TR)
open import simultaneous.ListTR using (laneD; ent; bounded-tr; Of1; Of2; o₀; o₁; oₑ; of1; of2)
open import simultaneous.ColdOrder using (down; dn2; part; ⊕1-inj; ≺-≢)

module CatRows {Θ : List Set} {X : Set} (K n : ℕ) (ρ : All Tb.Listed Θ) (uρ : UncutEnv ρ) (o₁ₛ : Obs Timeline Θ X) (z : X) (C₀ : Pos)
  (past : ∀ {k e} → TR (listC K n o₁ₛ ρ (C₀ ⊕ [ ix 0 ] ⊕ [ ix 1 ])) k e → (C₀ ⊕ [ ix 0 ] ⊕ [ ix 1 ]) ≺ k)
  (after : ∀ {c} → TR (listC K n o₁ₛ ρ (C₀ ⊕ [ ix 0 ] ⊕ [ ix 1 ])) c end → (C₀ ⊕ [ last ]) ≺ c)
  (one : ∀ {c c′} → TR (listC K n o₁ₛ ρ (C₀ ⊕ [ ix 0 ] ⊕ [ ix 1 ])) c end → TR (listC K n o₁ₛ ρ (C₀ ⊕ [ ix 0 ] ⊕ [ ix 1 ])) c′ end → c ≡ c′)
  (nopin : ∀ {k r} → TR (listC K n o₁ₛ ρ (C₀ ⊕ [ ix 0 ] ⊕ [ ix 1 ])) k (pin r) → ⊥) where

  R : Pos
  R = C₀ ⊕ [ ix 0 ] ⊕ [ ix 1 ]

  L₀ : EmissionSet X
  L₀ = TR (listC K n o₁ₛ ρ R)

  data CatRow : Pos → Ev X → Set where
    k-v₀   : CatRow (C₀ ⊕ [ ix 0 ] ⊕ [ ix 0 ]) skip
    k-v₁   : CatRow (C₀ ⊕ [ ix 1 ] ⊕ [ ix 0 ]) skip
    k-cl   : CatRow (C₀ ⊕ [ last ]) skip
    k-lane : ∀ {y e} → L₀ y e → Work e → CatRow y e
    k-hand : ∀ {c} → L₀ c end → CatRow (c ⊕ [ ix 0 ]) skip
    k-out  : ∀ {c} → L₀ c end → CatRow (c ⊕ [ ix 1 ] ⊕ [ ix 0 ]) (out z)
    k-end  : ∀ {c} → L₀ c end → CatRow (c ⊕ [ ix 1 ] ⊕ [ last ]) end

  fC : Bool → Obs Timeline Θ X
  fC b = if b then o₁ₛ else of (z ∷ [])

  catted : Obs Timeline Θ X
  catted = flatMap (mergeᶠ (just 1)) fC (of (true ∷ false ∷ []))

  private
    fD : Bool → Den X
    fD = laneD K n fC ρ

    O : EmissionSet Bool
    O = TR (listC K n (of (true ∷ false ∷ [])) ρ C₀)

  open Values O using (Nth; first; next; Next)
  open Bounded 1 fD O using (Kth; Starts; room; freed; queued; Ends; Sched; Queued; Lane; Indexed;
    JoinT; Done; val; step; opin; oend; opass; lane; lend; lpass; hand; left; run; rend; rpass; rhand)

  private
    lt01 : (C₀ ⊕ [ ix 0 ]) ≺ (C₀ ⊕ [ ix 1 ])
    lt01 = part C₀ [] [] refl

    lt0L : (C₀ ⊕ [ ix 0 ]) ≺ (C₀ ⊕ [ last ])
    lt0L = part C₀ [] [] refl

    lt1L : (C₀ ⊕ [ ix 1 ]) ≺ (C₀ ⊕ [ last ])
    lt1L = part C₀ [] [] refl

    after₁ : ∀ {k} → L₀ k end → (C₀ ⊕ [ ix 1 ]) ≺ k
    after₁ {k} x = ≺-trans {C₀ ⊕ [ ix 1 ]} {C₀ ⊕ [ last ]} {k} lt1L (after x)

    after₀ : ∀ {k} → L₀ k end → (C₀ ⊕ [ ix 0 ]) ≺ k
    after₀ {k} x = ≺-trans {C₀ ⊕ [ ix 0 ]} {C₀ ⊕ [ last ]} {k} lt0L (after x)

    o-to : ∀ {k e} → O k e → Of2 C₀ true false k e
    o-to = Equivalence.to (of2 K n true false {ρ = ρ} C₀)

    o-fr : ∀ {k e} → Of2 C₀ true false k e → O k e
    o-fr = Equivalence.from (of2 K n true false {ρ = ρ} C₀)

    o1-to : ∀ {s k e} → TR (listC K n (of (z ∷ [])) ρ s) k e → Of1 s z k e
    o1-to {s} = Equivalence.to (of1 K n z {ρ = ρ} s)

    o1-fr : ∀ {s k e} → Of1 s z k e → TR (listC K n (of (z ∷ [])) ρ s) k e
    o1-fr {s} = Equivalence.from (of1 K n z {ρ = ρ} s)

  -- The outer's two values.
  data NthV : ℕ → Pos → Bool → Set where
    nv₀ : NthV 0 (C₀ ⊕ [ ix 0 ]) true
    nv₁ : NthV 1 (C₀ ⊕ [ ix 1 ]) false

  private
    nth-inv : ∀ {i q a} → Nth i q a → NthV i q a
    nth-inv (first x mn) with o-to x
    ... | o₀ = nv₀
    ... | o₁ = ⊥-elim (mn (o-fr o₀) lt01)
    nth-inv (next N x lt _) with nth-inv N | o-to x
    ... | nv₀ | o₀ = ⊥-elim (≺-irrefl {C₀ ⊕ [ ix 0 ]} lt)
    ... | nv₀ | o₁ = nv₁
    ... | nv₁ | o₀ = ⊥-elim (≺-absurd {C₀ ⊕ [ ix 0 ]} {C₀ ⊕ [ ix 1 ]} lt01 lt)
    ... | nv₁ | o₁ = ⊥-elim (≺-irrefl {C₀ ⊕ [ ix 1 ]} lt)

    min₀ : ∀ {k b} → O k (out b) → (C₀ ⊕ [ ix 0 ]) ≼ k
    min₀ x with o-to x
    ... | o₀ = ≼-refl {C₀ ⊕ [ ix 0 ]}
    ... | o₁ = ≺→≼ {C₀ ⊕ [ ix 0 ]} {C₀ ⊕ [ ix 1 ]} lt01

    nx₁ : Next (C₀ ⊕ [ ix 0 ]) (C₀ ⊕ [ ix 1 ])
    nx₁ x lt with o-to x
    ... | o₀ = ⊥-elim (≺-irrefl {C₀ ⊕ [ ix 0 ]} lt)
    ... | o₁ = ≼-refl {C₀ ⊕ [ ix 1 ]}

    nth₀ : Nth 0 (C₀ ⊕ [ ix 0 ]) true
    nth₀ = first (o-fr o₀) min₀

    nth₁ : Nth 1 (C₀ ⊕ [ ix 1 ]) false
    nth₁ = next nth₀ (o-fr o₁) lt01 nx₁

    idx₀ : Indexed (C₀ ⊕ [ ix 0 ])
    idx₀ = 0 , true , nth₀

    idx₁ : Indexed (C₀ ⊕ [ ix 1 ])
    idx₁ = 1 , false , nth₁

    -- The schedule: the lane at once, the value one step under its end.
    aft₀ : ∀ {k e} → L₀ k e → After (fD true) R k e
    aft₀ x = ent K n o₁ₛ uρ R x , past x

    aft₁ : ∀ {s k e} → TR (listC K n (of (z ∷ [])) ρ s) k e → s ≺ k → After (fD false) s k e
    aft₁ {s} x lt = ent K n (of (z ∷ [])) uρ s x , lt

    st0 : ∀ {q s} → Starts 0 q [] s → s ≡ q ⊕ [ ix 1 ]
    st0 (room _)            = refl
    st0 (freed () _)
    st0 (queued () _ _ _ _)

    ends0-inv : ∀ {c} → Ends 0 [] c → L₀ c end
    ends0-inv (q , a , s , nt , st , aft) = go (nth-inv nt) st aft
      where
        go : ∀ {q a s c} → NthV 0 q a → Starts 0 q [] s → After (fD a) s c end → L₀ c end
        go nv₀ (room _) ((x , _) , _) = x
        go nv₀ (freed () _) _
        go nv₀ (queued () _ _ _ _) _

    e0 : ∀ {c} → L₀ c end → Ends 0 [] c
    e0 y = C₀ ⊕ [ ix 0 ] , true , R , nth₀ , room (s≤s z≤n) , aft₀ y

    st1 : ∀ {s} → Starts 1 (C₀ ⊕ [ ix 1 ]) (Sched 1) s → Σ Pos λ c → L₀ c end × s ≡ c ⊕ [ ix 1 ]
    st1 (room (s≤s ()))
    st1 (freed _ (inj₁ (c , e , lt))) = ⊥-elim (≺-absurd {c} {C₀ ⊕ [ ix 1 ]} lt (after₁ (ends0-inv e)))
    st1 (freed _ (inj₂ ()))
    st1 (queued _ _ (inj₁ (c , e , refl)) _ _) = c , ends0-inv e , refl
    st1 (queued _ _ (inj₂ ()) _ _)

    notK : ∀ {c} → L₀ c end → ¬ Kth (_≺ c) (Sched 1) 0
    notK {c} y (inj₁ (c′ , e , lt)) = ≺-≢ {c′} {c} lt (one (ends0-inv e) y)
    notK y (inj₂ ())

    qu : ∀ {c} → L₀ c end → Starts 1 (C₀ ⊕ [ ix 1 ]) (Sched 1) (c ⊕ [ ix 1 ])
    qu {c} y = queued (s≤s z≤n) (after₁ y) (inj₁ (c , e0 y , refl)) (inj₁ (c , e0 y , ≼-refl {c})) (notK y)

  -- Each lane's rows.
  data LV : Pos → Bool → Pos → Ev X → Set where
    v-row : ∀ {y e} → L₀ y e → LV (C₀ ⊕ [ ix 0 ]) true y e
    q-out : ∀ {c} → L₀ c end → LV (C₀ ⊕ [ ix 1 ]) false (c ⊕ [ ix 1 ] ⊕ [ ix 0 ]) (out z)
    q-end : ∀ {c} → L₀ c end → LV (C₀ ⊕ [ ix 1 ]) false (c ⊕ [ ix 1 ] ⊕ [ last ]) end

  private
    l1 : ∀ {c k e} → L₀ c end → Of1 (c ⊕ [ ix 1 ]) z k e → LV (C₀ ⊕ [ ix 1 ]) false k e
    l1 y o₀ = q-out y
    l1 y oₑ = q-end y

    lv′ : ∀ {i q a s k e} → NthV i q a → Starts i q (Sched i) s → After (fD a) s k e → LV q a k e
    lv′ nv₀ (room _) ((x , _) , _) = v-row x
    lv′ nv₀ (freed () _) _
    lv′ nv₀ (queued () _ _ _ _) _
    lv′ nv₁ st ((x , _) , _) with st1 st
    ... | (c , y , refl) = l1 y (o1-to x)

    lv : ∀ {q a k e} → Lane q a k e → LV q a k e
    lv (i , s , (nt , st) , aft) = lv′ (nth-inv nt) st aft

    vl : ∀ {q a k e} → LV q a k e → Lane q a k e
    vl (v-row y)     = 0 , R , (nth₀ , room (s≤s z≤n)) , aft₀ y
    vl (q-out {c} y) = 1 , _ , (nth₁ , qu y) , aft₁ {c ⊕ [ ix 1 ]} (o1-fr o₀) (down (c ⊕ [ ix 1 ]) (ix 0))
    vl (q-end {c} y) = 1 , _ , (nth₁ , qu y) , aft₁ {c ⊕ [ ix 1 ]} (o1-fr oₑ) (down (c ⊕ [ ix 1 ]) last)

    -- Where a lane is queued past: the lane's end, nowhere else one could
    -- end.
    queued-inv : ∀ {c} → Queued c → c ≡ C₀ ⊕ [ ix 0 ] ⊎ L₀ c end
    queued-inv (i , q , a , nt , st) = go (nth-inv nt) st
      where
        go : ∀ {i q a c} → NthV i q a → Starts i q (Sched i) (c ⊕ [ ix 1 ]) → c ≡ C₀ ⊕ [ ix 0 ] ⊎ L₀ c end
        go nv₀ st = inj₁ (⊕1-inj (st0 st))
        go nv₁ st with st1 st
        ... | (c′ , y , e) with ⊕1-inj e
        ...   | refl = inj₂ y

    queuedAt : ∀ {c} → L₀ c end → Queued c
    queuedAt y = 1 , C₀ ⊕ [ ix 1 ] , false , nth₁ , qu y

    noQ : ∀ {c} → L₀ c end → ¬ Queued (c ⊕ [ ix 1 ] ⊕ [ last ])
    noQ {c} y qd with queued-inv qd
    ... | inj₁ e  = ≺-≢ (≺-trans {C₀ ⊕ [ ix 0 ]} {c} {c ⊕ [ ix 1 ] ⊕ [ last ]} (after₀ y) (dn2 c (ix 1) last)) (sym e)
    ... | inj₂ y′ = ≺-≢ (dn2 c (ix 1) last) (one y y′)

    doneQ : ∀ {c} → L₀ c end → Done (c ⊕ [ ix 1 ] ⊕ [ last ])
    doneQ {c} y = (C₀ ⊕ [ last ] , o-fr oₑ , ≺→≼ {C₀ ⊕ [ last ]} {c ⊕ [ ix 1 ] ⊕ [ last ]}
                       (≺-trans {C₀ ⊕ [ last ]} {c} {c ⊕ [ ix 1 ] ⊕ [ last ]} (after y) (dn2 c (ix 1) last))) , ends
      where
        ends : ∀ {q a} → O q (out a) → Indexed q → q ≺ (c ⊕ [ ix 1 ] ⊕ [ last ]) → ¬ ⊥ → Ended (Lane q a) (c ⊕ [ ix 1 ] ⊕ [ last ])
        ends x _ _ _ with o-to x
        ... | o₀ = c , vl (v-row y) , ≺→≼ {c} {c ⊕ [ ix 1 ] ⊕ [ last ]} (dn2 c (ix 1) last)
        ... | o₁ = _ , vl (q-end y) , ≼-refl {c ⊕ [ ix 1 ] ⊕ [ last ]}

    -- The lane ends past the outer's end, if at all.
    notDone : ¬ Done (C₀ ⊕ [ last ])
    notDone D with proj₂ D (o-fr o₀) idx₀ lt0L (λ ())
    ... | c , l , le with lv l
    ...   | v-row y = le (after y)

    lane-to : ∀ {q a k e} → LV q a k e → Work e → CatRow k e
    lane-to (v-row y) w = k-lane y w
    lane-to (q-out y) _ = k-out y
    lane-to (q-end _) ()

    lend-to : ∀ {q a c} → LV q a c end → ¬ Queued c → CatRow c end
    lend-to (v-row y) nH = ⊥-elim (nH (queuedAt y))
    lend-to (q-end y) _  = k-end y

    lpass-to : ∀ {q a c} → LV q a c end → ¬ Queued c → ¬ Done c → CatRow c skip
    lpass-to (v-row y) nH _ = ⊥-elim (nH (queuedAt y))
    lpass-to (q-end y) _ nD = ⊥-elim (nD (doneQ y))

    hand-to : ∀ {q a c} → LV q a c end → Queued c → CatRow (c ⊕ [ ix 0 ]) skip
    hand-to (v-row y) _ = k-hand y
    hand-to (q-end y) H = ⊥-elim (noQ y H)

    cat-to′ : ∀ {k e} → JoinT k e → CatRow k e
    cat-to′ (val x) with o-to x
    ... | o₀ = k-v₀
    ... | o₁ = k-v₁
    cat-to′ (step x) with o-to x
    ... | ()
    cat-to′ (opin x) with o-to x
    ... | ()
    cat-to′ (oend x D) with o-to x
    ... | oₑ = ⊥-elim (notDone D)
    cat-to′ (opass x _) with o-to x
    ... | oₑ = k-cl
    cat-to′ (lane x _ l _ w)       = lane-to (lv l) w
    cat-to′ (lend x _ l _ nH _)    = lend-to (lv l) nH
    cat-to′ (lpass x _ l _ nH nD)  = lpass-to (lv l) nH nD
    cat-to′ (hand x _ l _ H)       = hand-to (lv l) H
    cat-to′ (left x _ l _ _) with lv l
    ... | v-row y = ⊥-elim (nopin y)
    cat-to′ (run () _)
    cat-to′ (rend () _ _)
    cat-to′ (rpass () _ _)
    cat-to′ (rhand () _)

    cat-fr′ : ∀ {k e} → CatRow k e → JoinT k e
    cat-fr′ k-v₀         = val (o-fr o₀)
    cat-fr′ k-v₁         = val (o-fr o₁)
    cat-fr′ k-cl         = opass (o-fr oₑ) notDone
    cat-fr′ (k-lane y w) = lane (o-fr o₀) idx₀ (vl (v-row y)) (λ ()) w
    cat-fr′ (k-hand y)   = hand (o-fr o₀) idx₀ (vl (v-row y)) (λ ()) (queuedAt y)
    cat-fr′ (k-out y)    = lane (o-fr o₁) idx₁ (vl (q-out y)) (λ ()) tt
    cat-fr′ (k-end y)    = lend (o-fr o₁) idx₁ (vl (q-end y)) (λ ()) (noQ y) (doneQ y)

  cat-to : ∀ {k e} → TR (listC K n catted ρ C₀) k e → CatRow k e
  cat-to x = cat-to′ (Equivalence.to (bounded-tr K n 1 fC (of (true ∷ false ∷ [])) uρ C₀) x)

  cat-fr : ∀ {k e} → CatRow k e → TR (listC K n catted ρ C₀) k e
  cat-fr r = Equivalence.from (bounded-tr K n 1 fC (of (true ∷ false ∷ [])) uρ C₀) (cat-fr′ r)
