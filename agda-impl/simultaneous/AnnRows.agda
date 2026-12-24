{-# OPTIONS --guardedness #-}

-- THE ANNOTATED SOURCE'S ROWS (`ann-to`, `ann-fr`), listed at any cut.
-- `annotate` connects its source, one label down, to a body reading the
-- source's hot to its end and then sending `nothing`: a concat of the
-- reader and an `of`, scanned to a running count of routes.  So each
-- source row shows twice.  Its hot row is read under the annotation's
-- reader `R`: a value with the routes held so far, a skip or a pin as a
-- skip, and the end handing its place to the `of`, whose value and end
-- lie one label down.  And the connect echoes it one label down: a pin
-- where the source's row is in the burst or is a pin, a skip elsewhere.
--
-- The rest is the concat's plumbing, in the annotation's burst: the two
-- markers and the outer's end, silent.
module simultaneous.AnnRows where

open import Data.Bool using (Bool; true; false; T; if_then_else_; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _+_; s≤s; z≤n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; mergeᶠ; flatMap; of; map; scan; connect; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Den; Unpinned; Rejoin; shown; heard; ended; late;
  Ended; Work; After; MapT; _≺_; _≼_; map-out; map-skip; map-pin; map-end; module Values;
  module Bounded; module Scan; module Connecting)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≺-trans; ≺-irrefl; ≺-absurd; ≺-≼-≺; ≼-≺-≺; ≼-or-≻)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Worlds using (module InvAt; ⊑-≼; inside-⊑)
open import Data.List.Membership.Propositional using (_∈_)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import quickcheck.Tabled.Exact using (rejoin-exact)
open import quickcheck.Tabled.Exact.Base using (sound; complete)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; listC-ok; connected-is; Uncut; UncutEnv)
open import simultaneous.TableKit using (TR; Rows)
open import simultaneous.ListTR using (laneD; ent; map-tr; scan-tr; tr-at; at-tr; bounded-tr; self-exact; Of1; Of2; o₀; o₁; oₑ; of1; of2; module NthAny; module AccOf)
open import simultaneous.HotRows using (hot-ex)
open import simultaneous.Horizon using (free; held; hold; module ConnBd)
open import simultaneous.HorizonTree using (Cut; srcL; bodyρ; bodyU; BdEnv; bd)
open import simultaneous.CutParts using (conn-tr→; conn-tr←)
open import simultaneous.ColdOrder using (down; dn2; part; ⊕1-inj; ≺-≢)
open import simultaneous.TablePos using (after-ok)
open import simultaneous.TableDen using (DenOf; Admits; admits-step; tab-at)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; annotate; annStep; Routes)
open ConnBd using (echoB; keptB)

------------------------------------------------------------------------
-- A reader

-- A reader's rows are its hot's, rejoined.
cd-tr : ∀ {Γ} {X : Set} K n (i : X ∈ Γ) {ρ : All Tb.Listed Γ} → UncutEnv ρ → ∀ p {k e}
  → TR (listC K n (connected i) ρ p) k e ⇔ Rejoin p (Rows (lookup ρ i)) k e
cd-tr {X = X} K n i {ρ} uρ p = go (listC-ok K n (connected i) uρ p)
  where
    go : Σ (Tb.Listed X) (λ x → listC K n (connected i) ρ p ≡ just x × Uncut x) → ∀ {k e} → TR (listC K n (connected i) ρ p) k e ⇔ Rejoin p (Rows (lookup ρ i)) k e
    go (_ , eq , u) with trans (sym (connected-is K n i p)) eq
    ... | refl = mk⇔ (λ x → sound ex (tr-at eq x)) (λ x → at-tr eq (complete ex x))
      where ex = rejoin-exact {l = lookup ρ i} {t = Rows (lookup ρ i)} (λ _ → record { sound = λ m → m ; complete = λ m → m }) p u

------------------------------------------------------------------------
-- A concat of a lane past the burst and an `of`

-- A LANE WHOSE ROWS ALL LIE PAST THE OUTER'S, AND ONE VALUE AFTER IT: the
-- value waits for the lane's end, and is over one step under it.
module LateCat {Θ : List Set} {X : Set} (K n : ℕ) (ρ : All Tb.Listed Θ) (uρ : UncutEnv ρ) (o₁ₛ : Obs Timeline Θ X) (z : X) (C₀ : Pos)
  (after : ∀ {k e} → TR (listC K n o₁ₛ ρ (C₀ ⊕ [ ix 0 ] ⊕ [ ix 1 ])) k e → (C₀ ⊕ [ last ]) ≺ k)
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

    after₁ : ∀ {k e} → L₀ k e → (C₀ ⊕ [ ix 1 ]) ≺ k
    after₁ {k} x = ≺-trans {C₀ ⊕ [ ix 1 ]} {C₀ ⊕ [ last ]} {k} lt1L (after x)

    after₀ : ∀ {k e} → L₀ k e → (C₀ ⊕ [ ix 0 ]) ≺ k
    after₀ {k} x = ≺-trans {C₀ ⊕ [ ix 0 ]} {C₀ ⊕ [ last ]} {k} lt0L (after x)

    past : ∀ {k e} → L₀ k e → R ≺ k
    past {k} x = ≺-trans {R} {C₀ ⊕ [ ix 1 ]} {k} (part′ C₀) (after₁ x)
      where
        part′ : ∀ C → (C ⊕ [ ix 0 ] ⊕ [ ix 1 ]) ≺ (C ⊕ [ ix 1 ])
        part′ C = subst (_≺ (C ⊕ [ ix 1 ])) (sym (nest2 C (ix 0) (ix 1))) (part C (ix 1 ∷ []) [] refl)
          where open import simultaneous.ColdOrder using (nest2)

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

------------------------------------------------------------------------
-- The annotation

module Ann {Δ : List Set} {A : Set} n (s : Obs Timeline Δ (IE A)) {ρ : ℕ → All Tb.Listed Δ} (uρ : ∀ N → UncutEnv (ρ N))
  (D : DenOf ρ) (P : Pos) (a : Admits D P) (N : ℕ) where

  -- The annotation's reader, its concat's first lane.
  C₀ R : Pos
  C₀ = P ⊕ [ ix 0 ]
  R  = C₀ ⊕ [ ix 0 ] ⊕ [ ix 1 ]

  -- The source, one label down.
  S : EmissionSet (IE A)
  S = Cut n s ρ (P ⊕ [ ix 1 ]) N

  data AnnRow : Pos → Ev (AIE A) → Set where
    a-v₀  : AnnRow (C₀ ⊕ [ ix 0 ] ⊕ [ ix 0 ]) skip
    a-v₁  : AnnRow (C₀ ⊕ [ ix 1 ] ⊕ [ ix 0 ]) skip
    a-cl  : AnnRow (C₀ ⊕ [ last ]) skip
    a-out : ∀ {l x r} → S l (out x) → AnnRow (l ⊕ [ sub R ]) (out (r , just x))
    a-skp : ∀ {l} → S l skip → AnnRow (l ⊕ [ sub R ]) skip
    a-pin : ∀ {l r} → S l (pin r) → (∀ {c} → S c end → l ≼ c) → AnnRow (l ⊕ [ sub R ]) skip
    a-hnd : ∀ {c} → S c end → AnnRow (c ⊕ [ sub R ] ⊕ [ ix 0 ]) skip
    a-nil : ∀ {c r} → S c end → AnnRow (c ⊕ [ sub R ] ⊕ [ ix 1 ] ⊕ [ ix 0 ]) (out (r , nothing))
    a-end : ∀ {c} → S c end → AnnRow (c ⊕ [ sub R ] ⊕ [ ix 1 ] ⊕ [ last ]) end
    a-brs : ∀ {k e} → S k e → T (inside (P ⊕ [ ix 1 ]) k) → AnnRow (k ⊕ [ ix 0 ]) (pin P)
    a-ech : ∀ {k e} → S k e → Unpinned e → T (not (inside (P ⊕ [ ix 1 ]) k)) → AnnRow (k ⊕ [ ix 0 ]) skip
    a-kep : ∀ {k r} → S k (pin r) → T (not (inside (P ⊕ [ ix 1 ]) k)) → T (inside r k) → AnnRow (k ⊕ [ ix 0 ]) (pin r)

  private
    src : Obs Timeline Δ (Maybe (IE A))
    src = map just s

    module I = InvAt (tab-at n s uρ D (admits-step D a) N)

    -- The scope the annotation's body reads.
    ρb : All Tb.Listed (Maybe (IE A) ∷ Δ)
    ρb = bodyρ n src uρ P N

    uρb : UncutEnv ρb
    uρb = bodyU n src uρ P N

    rd : Obs Timeline (Maybe (IE A) ∷ Δ) (Maybe (IE A))
    rd = connected (here refl)

    m-to : ∀ {k e} → Cut n src ρ (P ⊕ [ ix 1 ]) N k e → MapT just S k e
    m-to = Equivalence.to (map-tr (3 + N) n just s (uρ N) (P ⊕ [ ix 1 ]))

    m-fr : ∀ {k e} → MapT just S k e → Cut n src ρ (P ⊕ [ ix 1 ]) N k e
    m-fr = Equivalence.from (map-tr (3 + N) n just s (uρ N) (P ⊕ [ ix 1 ]))

    -- Every source row lies past the reader and the outer's end.
    C₀-r : ∀ zs → (P ⊕ [ ix 0 ] ⊕ zs) ≺ (P ⊕ [ ix 1 ])
    C₀-r zs = subst (_≺ (P ⊕ [ ix 1 ])) (sym (assoc P [ ix 0 ] zs)) (part P zs [] refl)
      where open import denotation.Laws.Worlds using () renaming (⊕-assoc to assoc)

    s-after : ∀ {k e} → S k e → ∀ zs → (P ⊕ [ ix 0 ] ⊕ zs) ≺ k
    s-after {k} x zs = ≺-≼-≺ {P ⊕ [ ix 0 ] ⊕ zs} {P ⊕ [ ix 1 ]} {k} (C₀-r zs) (after-ok (3 + N) n s (P ⊕ [ ix 1 ]) x)

    R≺ : ∀ {k e} → S k e → R ≺ k
    R≺ {k} x = subst (_≺ k) (sym (assoc C₀ [ ix 0 ] [ ix 1 ])) (s-after x (ix 0 ∷ ix 1 ∷ []))
      where open import denotation.Laws.Worlds using () renaming (⊕-assoc to assoc)

  -- What the reader lists.
  data RdRow : Pos → Ev (Maybe (IE A)) → Set where
    r-out : ∀ {l x} → S l (out x) → RdRow (l ⊕ [ sub R ]) (out (just x))
    r-skp : ∀ {l} → S l skip → RdRow (l ⊕ [ sub R ]) skip
    r-pin : ∀ {l r} → S l (pin r) → (∀ {c} → S c end → l ≼ c) → RdRow (l ⊕ [ sub R ]) skip
    r-end : ∀ {c} → S c end → RdRow (c ⊕ [ sub R ]) end

  private
    H : EmissionSet (Maybe (IE A))
    H = Rows (hotOf (srcL n src uρ P N))

    h-to : ∀ {k e} → H k e → MapT just S k e × (∀ {c} → S c end → k ≼ c)
    h-to {k} x with sound (hot-ex n src uρ P N) x
    ... | (y , pr) = m-to y , λ {c} e → pr (m-fr (map-end e))

    h-fr : ∀ {k e} → MapT just S k e → (∀ {c} → S c end → k ≼ c) → H k e
    h-fr {k} x pr = complete (hot-ex n src uρ P N) (m-fr x , λ e → pr (end⁻ (m-to e)))
      where
        end⁻ : ∀ {c} → MapT just S c end → S c end
        end⁻ (map-end e) = e

    -- An unpinned source row lies before its end.
    before : ∀ {k e} → S k e → Unpinned e → ∀ {c} → S c end → k ≼ c
    before {k} x un {c} xc with ≼-or-≻ k c
    ... | inj₁ le = le
    ... | inj₂ lt with I.quiet xc x lt
    ...   | _ , refl , _ = ⊥-elim un

    rd-to : ∀ {k e} → TR (listC (3 + N) n rd ρb R) k e → RdRow k e
    rd-to x = go (Equivalence.to (cd-tr (3 + N) n (here refl) uρb R) x)
      where
        go : ∀ {k e} → Rejoin R H k e → RdRow k e
        go (shown {e = out _} h _ _) with h-to h
        ... | map-out y , _ = r-out y
        go (shown {e = skip} h _ _) with h-to h
        ... | map-skip y , _ = r-skp y
        go (heard h _) with h-to h
        ... | map-pin y , pr = r-pin y (λ {c} → pr {c})
        go (ended h _) with h-to h
        ... | map-end y , _ = r-end y
        go (late {c} h le) with h-to h
        ... | map-end y , _ = ⊥-elim (≺-irrefl {R} (≺-≼-≺ {R} {c} {R} (R≺ y) le))

    rd-fr : ∀ {k e} → RdRow k e → TR (listC (3 + N) n rd ρb R) k e
    rd-fr r = Equivalence.from (cd-tr (3 + N) n (here refl) uρb R) (go r)
      where
        go : ∀ {k e} → RdRow k e → Rejoin R H k e
        go (r-out y)    = shown (h-fr (map-out y) (λ {c} → before y tt {c})) tt (R≺ y)
        go (r-skp y)    = shown (h-fr (map-skip y) (λ {c} → before y tt {c})) tt (R≺ y)
        go (r-pin y pr) = heard (h-fr (map-pin y) (λ {c} → pr {c})) (R≺ y)
        go (r-end y)    = ended (h-fr (map-end y) (λ {c} → before y tt {c})) (R≺ y)

    rd-after : ∀ {k e} → RdRow k e → (C₀ ⊕ [ last ]) ≺ k
    rd-after = λ { (r-out {l} y) → go l y ; (r-skp {l} y) → go l y ; (r-pin {l} y _) → go l y ; (r-end {l} y) → go l y }
      where
        go : ∀ l {e} → S l e → (C₀ ⊕ [ last ]) ≺ (l ⊕ [ sub R ])
        go l y = ≺-trans {C₀ ⊕ [ last ]} {l} {l ⊕ [ sub R ]} (s-after y [ last ]) (down l (sub R))

    rd-end : ∀ {c} → RdRow c end → Σ Pos λ c₀ → S c₀ end × c ≡ c₀ ⊕ [ sub R ]
    rd-end (r-end y) = _ , y , refl

    rd-one : ∀ {c c′} → RdRow c end → RdRow c′ end → c ≡ c′
    rd-one x y with rd-end x | rd-end y
    ... | (c₀ , e₀ , refl) | (c₁ , e₁ , refl) with end-uniq (tab-at n s uρ D (admits-step D a) N) e₀ e₁
    ...   | refl = refl

    rd-nopin : ∀ {k r} → RdRow k (pin r) → ⊥
    rd-nopin ()

    module C = LateCat (3 + N) n ρb uρb rd nothing C₀ (λ x → rd-after (rd-to x)) (λ x y → rd-one (rd-to x) (rd-to y)) (λ x → rd-nopin (rd-to x))

  -- The connect under the scan.
  data ConRow : Pos → Ev (Maybe (IE A)) → Set where
    c-cat : ∀ {k e} → C.CatRow k e → ConRow k e
    c-brs : ∀ {k e} → S k e → T (inside (P ⊕ [ ix 1 ]) k) → ConRow (k ⊕ [ ix 0 ]) (pin P)
    c-ech : ∀ {k e} → S k e → Unpinned e → T (not (inside (P ⊕ [ ix 1 ]) k)) → ConRow (k ⊕ [ ix 0 ]) skip
    c-kep : ∀ {k r} → S k (pin r) → T (not (inside (P ⊕ [ ix 1 ]) k)) → T (inside r k) → ConRow (k ⊕ [ ix 0 ]) (pin r)

  private
    con : Obs Timeline Δ (Maybe (IE A))
    con = connect src C.catted

    -- A mapped row is the source's, its pin kept.
    m-row : ∀ {k e} → MapT just S k e → Σ (Ev (IE A)) λ e₀ → S k e₀ × (Unpinned e → Unpinned e₀)
    m-row (map-out y)  = _ , y , λ _ → tt
    m-row (map-skip y) = _ , y , λ _ → tt
    m-row (map-pin y)  = _ , y , λ ()
    m-row (map-end y)  = _ , y , λ _ → tt

    row-m : ∀ {k e₀} → S k e₀ → Σ (Ev (Maybe (IE A))) λ e → MapT just S k e × (Unpinned e₀ → Unpinned e)
    row-m {e₀ = out _} y = _ , map-out y , λ _ → tt
    row-m {e₀ = skip}  y = _ , map-skip y , λ _ → tt
    row-m {e₀ = pin _} y = _ , map-pin y , λ ()
    row-m {e₀ = end}   y = _ , map-end y , λ _ → tt

    pin⁻ : ∀ {k r} → MapT just S k (pin r) → S k (pin r)
    pin⁻ (map-pin y) = y

    con-to : ∀ {k e} → TR (listC (3 + N) n con (ρ N) P) k e → ConRow k e
    con-to x with conn-tr→ n src C.catted uρ P {N} x
    ... | Connecting.body y       = c-cat (C.cat-to y)
    ... | Connecting.burst y i    = c-brs (proj₁ (proj₂ (m-row (m-to y)))) i
    ... | Connecting.echo y _ u i = let (_ , y₀ , un) = m-row (m-to y) in c-ech y₀ (un u) i
    ... | Connecting.kept y _ i j = c-kep (pin⁻ (m-to y)) i j

    -- The annotation's body ends past every unpinned source row.
    alive : ∀ {k} → (∀ {c} → S c end → k ≼ c) → ∀ {c} → Cut n C.catted (bodyρ n src uρ P) C₀ N c end → k ≺ c
    alive {k} le x with C.cat-to x
    ... | C.k-lane _ ()
    ... | C.k-end y with rd-end (rd-to y)
    ...   | (c₀ , e₀ , refl) = ≼-≺-≺ {k} {c₀} {c₀ ⊕ [ sub R ] ⊕ [ ix 1 ] ⊕ [ last ]} (le e₀)
              (≺-trans {c₀} {c₀ ⊕ [ sub R ]} {c₀ ⊕ [ sub R ] ⊕ [ ix 1 ] ⊕ [ last ]} (down c₀ (sub R)) (dn2 (c₀ ⊕ [ sub R ]) (ix 1) last))

    con-fr : ∀ {k e} → ConRow k e → TR (listC (3 + N) n con (ρ N) P) k e
    con-fr r = conn-tr← n src C.catted uρ P {N} (go r)
      where
        go : ∀ {k e} → ConRow k e → Connecting.ConnT P (Cut n src ρ (P ⊕ [ ix 1 ]) N) (Cut n C.catted (bodyρ n src uρ P) C₀ N) k e
        go (c-cat y)     = Connecting.body (C.cat-fr y)
        go (c-brs y i)   = Connecting.burst (m-fr (proj₁ (proj₂ (row-m y)))) i
        go (c-ech {k} y u i) = let (_ , y₀ , un) = row-m y in Connecting.echo (m-fr y₀) (λ {c} → alive {k} (before y u) {c}) (un u) i
        go (c-kep {k} {r} y i j) = Connecting.kept (m-fr (map-pin y)) (λ {c} → alive {r} le {c}) i j
          where
            le : ∀ {c} → S c end → r ≼ c
            le {c} e with ≼-or-≻ k c
            ... | inj₁ kc = ⊑-cut kc
              where
                ⊑-cut : k ≼ c → r ≼ c
                ⊑-cut kc′ = trans-≼ {r} {k} {c} (⊑-≼ (inside-⊑ r k j)) kc′
                  where open import denotation.Laws.Modulus using () renaming (≼-trans to trans-≼)
            ... | inj₂ lt with I.quiet e y lt
            ...   | _ , refl , rc = ≺→≼ {r} {c} rc

  -- An event with routes beside its value.
  data AEv : Ev (Maybe (IE A)) → Ev (AIE A) → Set where
    av : ∀ {v r} → AEv (out v) (out (r , v))
    as : AEv skip skip
    ap : ∀ {r} → AEv (pin r) (pin r)
    ae : AEv end end

  private
    z₀ : Routes × AIE A
    z₀ = (root , 0) , ((root , 0) , nothing)

    CT : EmissionSet (Maybe (IE A))
    CT = TR (listC (3 + N) n con (ρ N) P)

    scanned : Obs Timeline Δ (Routes × AIE A)
    scanned = scan annStep z₀ con

    step-val : ∀ (b : Routes × AIE A) v → Σ Routes λ r → proj₂ (annStep b v) ≡ (r , v)
    step-val b (just _) = _ , refl
    step-val b nothing  = _ , refl

    acc-val : ∀ {k b} → Scan.Acc annStep z₀ CT k b → Σ (Maybe (IE A)) λ v → Σ Routes λ r → CT k (out v) × proj₂ b ≡ (r , v)
    acc-val (Scan.acc₀ {a = v} x _)            = v , proj₁ (step-val z₀ v) , x , proj₂ (step-val z₀ v)
    acc-val (Scan.acc {b = b} {a′ = v} _ x _ _) = v , proj₁ (step-val b v) , x , proj₂ (step-val b v)

    sc-to : ∀ {k e} → MapT proj₂ (Scan.ScanT annStep z₀ CT) k e → Σ (Ev (Maybe (IE A))) λ e₁ → CT k e₁ × AEv e₁ e
    sc-to (map-out (Scan.sval A′)) with acc-val A′
    ... | (v , r , x , eq) = out v , x , subst (λ w → AEv (out v) (out w)) (sym eq) av
    sc-to (map-skip (Scan.sstep x)) = skip , x , as
    sc-to (map-pin (Scan.spin x))   = pin _ , x , ap
    sc-to (map-end (Scan.send x))   = end , x , ae

    sc-fr : ∀ {k e₁} → CT k e₁ → Σ (Ev (AIE A)) λ e → MapT proj₂ (Scan.ScanT annStep z₀ CT) k e × AEv e₁ e
    sc-fr {e₁ = out v} x with listC-ok (3 + N) n con (uρ N) P
    ... | (L , eq , u) with NthAny.nth-any (self-exact eq u) x
    ...   | (i , nt) with AccOf.acc-of annStep z₀ CT nt
    ...     | (b , A′) = _ , map-out (Scan.sval A′) , subst (λ w → AEv (out v) (out w)) (sym (proj₂ (step-val b v))) av
    sc-fr {e₁ = skip}  x = skip , map-skip (Scan.sstep x) , as
    sc-fr {e₁ = pin _} x = pin _ , map-pin (Scan.spin x) , ap
    sc-fr {e₁ = end}   x = end , map-end (Scan.send x) , ae

    t-to : ∀ {k e} → Cut n (annotate s) ρ P N k e → MapT proj₂ (Scan.ScanT annStep z₀ CT) k e
    t-to x with Equivalence.to (map-tr (3 + N) n proj₂ scanned (uρ N) P) x
    ... | map-out y  = map-out (Equivalence.to (scan-tr (3 + N) n annStep z₀ con (uρ N) P) y)
    ... | map-skip y = map-skip (Equivalence.to (scan-tr (3 + N) n annStep z₀ con (uρ N) P) y)
    ... | map-pin y  = map-pin (Equivalence.to (scan-tr (3 + N) n annStep z₀ con (uρ N) P) y)
    ... | map-end y  = map-end (Equivalence.to (scan-tr (3 + N) n annStep z₀ con (uρ N) P) y)

    t-fr : ∀ {k e} → MapT proj₂ (Scan.ScanT annStep z₀ CT) k e → Cut n (annotate s) ρ P N k e
    t-fr x = Equivalence.from (map-tr (3 + N) n proj₂ scanned (uρ N) P) (go x)
      where
        go : ∀ {k e} → MapT proj₂ (Scan.ScanT annStep z₀ CT) k e → MapT proj₂ (TR (listC (3 + N) n scanned (ρ N) P)) k e
        go (map-out y)  = map-out (Equivalence.from (scan-tr (3 + N) n annStep z₀ con (uρ N) P) y)
        go (map-skip y) = map-skip (Equivalence.from (scan-tr (3 + N) n annStep z₀ con (uρ N) P) y)
        go (map-pin y)  = map-pin (Equivalence.from (scan-tr (3 + N) n annStep z₀ con (uρ N) P) y)
        go (map-end y)  = map-end (Equivalence.from (scan-tr (3 + N) n annStep z₀ con (uρ N) P) y)

    -- A connect row, its value with any routes.
    ann-of : ∀ {k e₁ e} → ConRow k e₁ → AEv e₁ e → AnnRow k e
    ann-of (c-cat C.k-v₀) as = a-v₀
    ann-of (c-cat C.k-v₁) as = a-v₁
    ann-of (c-cat C.k-cl) as = a-cl
    ann-of (c-cat (C.k-lane x w)) v = go (rd-to x) w v
      where
        go : ∀ {k e₁ e} → RdRow k e₁ → Work e₁ → AEv e₁ e → AnnRow k e
        go (r-out y) _ av    = a-out y
        go (r-skp y) _ as    = a-skp y
        go (r-pin y pr) _ as = a-pin y (λ {c} → pr {c})
        go (r-end _) () _
    ann-of (c-cat (C.k-hand y)) as with rd-end (rd-to y)
    ... | (_ , e₀ , refl) = a-hnd e₀
    ann-of (c-cat (C.k-out y)) av with rd-end (rd-to y)
    ... | (_ , e₀ , refl) = a-nil e₀
    ann-of (c-cat (C.k-end y)) ae with rd-end (rd-to y)
    ... | (_ , e₀ , refl) = a-end e₀
    ann-of (c-brs y i) ap   = a-brs y i
    ann-of (c-ech y u i) as = a-ech y u i
    ann-of (c-kep y i j) ap = a-kep y i j

  -- EVERY ANNOTATED ROW IS ONE OF THESE.
  ann-to : ∀ {k e} → Cut n (annotate s) ρ P N k e → AnnRow k e
  ann-to x with sc-to (t-to x)
  ... | (_ , y , v) = ann-of (con-to y) v

  private
    con-ann : ∀ {k e₁} → ConRow k e₁ → Σ (Ev (AIE A)) λ e → Cut n (annotate s) ρ P N k e × AEv e₁ e
    con-ann r with sc-fr (con-fr r)
    ... | (e , y , v) = e , t-fr y , v

    rd-row : ∀ {k e₁} → RdRow k e₁ → Work e₁ → Σ (Ev (AIE A)) λ e → Cut n (annotate s) ρ P N k e × AEv e₁ e
    rd-row r w = con-ann (c-cat (C.k-lane (rd-fr r) w))

  -- AND EACH OF THESE IS ANNOTATED, a value with some routes: a source
  -- value.
  ann-val : ∀ {l x} → S l (out x) → Σ Routes λ r → Cut n (annotate s) ρ P N (l ⊕ [ sub R ]) (out (r , just x))
  ann-val y with rd-row (r-out y) tt
  ... | (_ , z , av) = _ , z

  -- A source skip, or a pin before the end.
  ann-skp : ∀ {l} → S l skip → Cut n (annotate s) ρ P N (l ⊕ [ sub R ]) skip
  ann-skp y with rd-row (r-skp y) tt
  ... | (_ , z , as) = z

  ann-pin : ∀ {l r} → S l (pin r) → (∀ {c} → S c end → l ≼ c) → Cut n (annotate s) ρ P N (l ⊕ [ sub R ]) skip
  ann-pin y le with rd-row (r-pin y le) tt
  ... | (_ , z , as) = z

  -- The source's end.
  ann-end : ∀ {c} → S c end → Cut n (annotate s) ρ P N (c ⊕ [ sub R ] ⊕ [ ix 1 ] ⊕ [ last ]) end
  ann-end y with con-ann (c-cat (C.k-end (rd-fr (r-end y))))
  ... | (_ , z , ae) = z

  -- The echoes.
  ann-brs : ∀ {k e} → S k e → T (inside (P ⊕ [ ix 1 ]) k) → Cut n (annotate s) ρ P N (k ⊕ [ ix 0 ]) (pin P)
  ann-brs y i with con-ann (c-brs y i)
  ... | (_ , z , ap) = z

  ann-ech : ∀ {k e} → S k e → Unpinned e → T (not (inside (P ⊕ [ ix 1 ]) k)) → Cut n (annotate s) ρ P N (k ⊕ [ ix 0 ]) skip
  ann-ech y u i with con-ann (c-ech y u i)
  ... | (_ , z , as) = z

  ann-kep : ∀ {k r} → S k (pin r) → T (not (inside (P ⊕ [ ix 1 ]) k)) → T (inside r k) → Cut n (annotate s) ρ P N (k ⊕ [ ix 0 ]) (pin r)
  ann-kep y i j with con-ann (c-kep y i j)
  ... | (_ , z , ap) = z

  -- A SOURCE BOUNDARY PAST THE BURST IS KEPT WITH ITS TAG, hanging before
  -- the source ends: the annotation's body ends past it.
  ann-hang : ∀ (β : BdEnv Δ) {b} g → bd n s ρ uρ β (P ⊕ [ ix 1 ]) N b g → T (not (inside (P ⊕ [ ix 1 ]) b)) → (∀ {c} → S c end → hold g b ≼ c)
           → bd n (annotate s) ρ uρ β P N b g
  ann-hang β {b} free     x nin le = echoB x nin (λ {c} → alive {b} le {c})
  ann-hang β     (held q) x nin le = keptB x nin (λ {c} → alive {q} le {c})
