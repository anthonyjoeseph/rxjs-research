{-# OPTIONS --safe --guardedness #-}

-- THE COMBINED SCAN'S CORRESPONDENCE (`CombCorr.comb-corr`): the lanes'
-- flatMap's carried through the scan and its connect as `CombImage` does
-- for any table, off what the scan shows of this one (`CombShows`), the
-- shared outer's and the closer's hots (`LayerHots`) and the watch over
-- the hots in scope.
module simultaneous.CombCorr where

open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin) renaming (zero to fz; suc to fs)
open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻; ∈-lookup; ∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.All using (All; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (T; false; if_then_else_)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

import Tree
open import Tree using (Obs; FlatOp; connected; flatMap)
open import denotation.Position using (Pos; Instant; root; _≟ᵖ_; _<ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; skip; pin; end; EmissionSet; _≺_; _≼_; Rejoin; shown; heard; ended; late; enter)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Cut using (capprox; capprox-is)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≼-trans; ≺-trans; ≺-irrefl; ≺-ext; ≼-≺-≺; ≺-≼-≺)
open import denotation.Laws.Reads using (row-is)
open import denotation.Laws.Worlds using (_⊑_; InvAt; PinBy)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf; rows; ends)
open import quickcheck.Tabled.Exact.Base using (ends⁻; ends⁺; fromT)
open import simultaneous.AnnRows using (cd-tr)
open import simultaneous.CombImage using (module Path; module Carry; PutC; echoEv)
open import simultaneous.CombShows using (module Showing)
open import simultaneous.FedRows using (hb; mapEv; mp-to; mp-fr)
open import simultaneous.Horizon using (sub-between)
open import simultaneous.HorizonTree using (Cut; bodyρ; bodyU; srcL)
open import simultaneous.HotSeat using (module Seat)
open import simultaneous.LaneEndSched using (tr-in; tr-out)
open import simultaneous.LayerHots using (module LayerHots)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.ListTR using (map-tr)
open import simultaneous.NoPins using (NoPin; watch-np)
open import simultaneous.Readings using (instantOf)
open import simultaneous.RowInst using (Within; under)
open import simultaneous.SObs using (lone; Branch; outerB; laneB; closeB; module Elaborate)
open import simultaneous.TableCorr using (Corr)
open import simultaneous.TableDen using (DenOf; den; den-ex; tab-at; tab-func; den-cons; Admits)
open import simultaneous.TableEnv using (EnvR; Heard; heard-in; lw; lw*)
open import simultaneous.TableFlat using (module Flat; in-if)
open import simultaneous.TableKit using (TR; Rows)
open import simultaneous.TablePos using (Ren; wk; _⊕ˡ_; ⊑-⊕ˡ; inst-ˡ)
open import simultaneous.TableRows using (part-≺)
open import simultaneous.TreeBounded using (listHot)
open import simultaneous.WatchInst using (watch-in)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; watch)

------------------------------------------------------------------------
-- The last of some positions

lastOf : Pos → List Pos → Pos
lastOf b xs = L.foldr (λ x y → if x <ᵖ y then y else x) b xs

last-ge : ∀ b {x} xs → x ∈ xs → x ≼ lastOf b xs
last-ge b (y ∷ xs) (here refl) = in-if (y <ᵖ lastOf b xs) (y ≼_) (λ eq → ≺→≼ {y} {lastOf b xs} (subst T (sym eq) tt)) (λ _ → ≼-refl {y})
last-ge b {x} (y ∷ xs) (there m) = in-if (y <ᵖ lastOf b xs) (x ≼_) (λ _ → last-ge b xs m)
  (λ eq → ≼-trans {x} {lastOf b xs} {y} (last-ge b xs m) (λ h → subst T eq h))

last-in : ∀ b xs → lastOf b xs ≡ b ⊎ lastOf b xs ∈ xs
last-in b []       = inj₁ refl
last-in b (y ∷ xs) = in-if (y <ᵖ lastOf b xs) (λ z → z ≡ b ⊎ z ∈ (y ∷ xs)) (λ _ → more (last-in b xs)) (λ _ → inj₂ (here refl))
  where
    more : lastOf b xs ≡ b ⊎ lastOf b xs ∈ xs → lastOf b xs ≡ b ⊎ lastOf b xs ∈ (y ∷ xs)
    more (inj₁ eq) = inj₁ eq
    more (inj₂ m)  = inj₂ (there m)

-- An end read at `r`: one `sub` down where it happens after, else the
-- reader's own last.
readAt : Pos → Pos → Pos
readAt r e = if r <ᵖ e then e ⊕ [ sub r ] else r ⊕ [ last ]

readEnd : Pos → List Pos → List Pos
readEnd r = L.map (readAt r)

read-is : ∀ r e → r ≺ e → readAt r e ≡ e ⊕ [ sub r ]
read-is r e lt = in-if (r <ᵖ e) (_≡ e ⊕ [ sub r ]) (λ _ → refl) (λ eq → ⊥-elim (subst T eq lt))

-- The last of three branches' ends, each read at its own seat, all past a
-- floor.
module LastEnd (HB : Branch → Pos → Set) (ls : Branch → List Pos) (to : ∀ b {e} → HB b e → e ∈ ls b) (fr : ∀ b {e} → e ∈ ls b → HB b e)
  (r : Branch → Pos) (r-past : ∀ b {e} → HB b e → r b ≺ e) (fl : Pos) (fl-past : ∀ {e} → HB laneB e → fl ≺ e) where

  lasts : List Pos
  lasts = readEnd (r outerB) (ls outerB) ++ readEnd (r laneB) (ls laneB) ++ readEnd (r closeB) (ls closeB)

  private
    into : ∀ b {x} → x ∈ readEnd (r b) (ls b) → x ∈ lasts
    into outerB m = ∈-++⁺ˡ m
    into laneB  m = ∈-++⁺ʳ (readEnd (r outerB) (ls outerB)) (∈-++⁺ˡ m)
    into closeB m = ∈-++⁺ʳ (readEnd (r outerB) (ls outerB)) (∈-++⁺ʳ (readEnd (r laneB) (ls laneB)) m)

    out-of : ∀ {x} → x ∈ lasts → Σ Branch λ b → x ∈ readEnd (r b) (ls b)
    out-of m with ∈-++⁻ (readEnd (r outerB) (ls outerB)) m
    ... | inj₁ m₀ = outerB , m₀
    ... | inj₂ m₁ with ∈-++⁻ (readEnd (r laneB) (ls laneB)) m₁
    ...   | inj₁ m₂ = laneB , m₂
    ...   | inj₂ m₂ = closeB , m₂

  -- A branch's end, read, lies at or before the last.
  by-last : ∀ b {e} → HB b e → (e ⊕ [ sub (r b) ]) ≼ lastOf fl lasts
  by-last b {e} y = subst (_≼ lastOf fl lasts) (read-is (r b) e (r-past b y)) (last-ge fl lasts (into b (∈-map⁺ (readAt (r b)) (to b y))))

  -- The last is a branch's, once the lanes' ends.
  from-last : ∀ {e} → HB laneB e → Σ Branch λ b → Σ Pos λ l → HB b l × lastOf fl lasts ≡ l ⊕ [ sub (r b) ]
  from-last {e} y with last-in fl lasts
  ... | inj₁ eq = ⊥-elim (subst (λ z → (e ⊕ [ sub (r laneB) ]) ≼ z) eq (by-last laneB y)
                    (≺-trans {fl} {e} {e ⊕ [ sub (r laneB) ]} (fl-past y) (≺-ext e [])))
  ... | inj₂ m with out-of m
  ...   | (b , mb) with ∈-map⁻ (readAt (r b)) mb
  ...     | (l , ml , eq) = b , l , fr b ml , trans eq (read-is (r b) l (r-past b (fr b ml)))

------------------------------------------------------------------------
-- The hots in scope

-- A hot in scope, by its number.
nth-in : ∀ {Γ X} (Q : ∀ {Y} → Y ∈ L.map AIE Γ → Set) (i : X ∈ L.map AIE Γ) → Q i → Σ (Fin (L.length Γ)) λ j → Q (∈-map⁺ AIE (∈-lookup {xs = Γ} j))
nth-in {_ ∷ Γ} Q (here refl) q = fz , q
nth-in {_ ∷ Γ} Q (there i)   q = let (j , q′) = nth-in {Γ} (λ i → Q (there i)) i q in fs j , q′

module _ {Δ} n {ρ* : ℕ → All Tb.Listed Δ} (uρ* : ∀ N → UncutEnv (ρ* N)) (D : DenOf ρ*) (N : ℕ) where
  -- A hot in scope, joined, is its listing's rows joined.
  hot-rj : ∀ {X} (i : X ∈ Δ) q {k e} → enter (lookup (den D N) i) q k e → Rejoin q (Rows (lookup (ρ* N) i)) k e
  hot-rj i q y = Equivalence.to (cd-tr (3 + N) n i (uρ* N) q)
    (tr-out (3 + N) n (connected i) (den-ex D N) (uρ* N) q (row-is (sym (capprox-is (3 + N) n (connected i) (den D N))) y))

  hot-np : ∀ {X} (i : X ∈ Δ) → NoPin (lookup (den D N) i)
  hot-np i q y with hot-rj i q y
  ... | shown _ () _

  hot-within : (P : Instant → Set) → ∀ {X} (i : X ∈ Δ) → Within P (Rows (lookup (ρ* N) i)) → ∀ q → P (instantOf q) → Within P (enter (lookup (den D N) i) q)
  hot-within P i h q pq y with hot-rj i q y
  ... | shown {l} x _ _ = under P l (sub q) (h x)
  ... | heard {l} x _   = under P l (sub q) (h x)
  ... | ended {l} x _   = under P l (sub q) (h x)
  ... | late _ _        = under P q last pq

-- The watch over some hots in scope, mapped: no pin, and every row in its
-- subscription's instant or a hot's.
module _ {Γ Δ} n (ρι : Ren Γ Δ) {ρ* : ℕ → All Tb.Listed Δ} (uρ* : ∀ N → UncutEnv (ρ* N)) (D : DenOf ρ*) (N : ℕ) (q : Pos)
  {X : Set} (g : ℕ × _ → X) where
  private
    row : ∀ {k e} → TR (listC (3 + N) n (Tree.map g (watch Γ ρι)) (ρ* N) q) k e → Σ _ λ e₀ → enter (capprox (3 + N) n (watch Γ ρι) (den D N)) q k e₀ × e ≡ mapEv g e₀
    row y = let (e₀ , y₀ , eq) = mp-to (Equivalence.to (map-tr (3 + N) n g (watch Γ ρι) (uρ* N) q) y) in
      e₀ , tr-in (3 + N) n (watch Γ ρι) (den-ex D N) (uρ* N) q y₀ , eq

  watch-nopin : ∀ {k r} → ¬ TR (listC (3 + N) n (Tree.map g (watch Γ ρι)) (ρ* N) q) k (pin r)
  watch-nopin y with row y
  ... | (pin _ , y₀ , _) = watch-np (3 + N) n (den D N) (hot-np n uρ* D N) Γ ρι q y₀
  ... | (out _ , _ , ())
  ... | (skip , _ , ())
  ... | (end , _ , ())

  watch-near : ∀ {c} → instantOf q ≡ instantOf c → ∀ {k e} → TR (listC (3 + N) n (Tree.map g (watch Γ ρι)) (ρ* N) q) k e → instantOf k ≡ instantOf c ⊎ Heard ρι ρ* N k
  watch-near {c} iq y = watch-in In (3 + N) n (den D N) Γ ρι (λ i q pq → hot-within n uρ* D N In (ρι i) (λ {h} {e} y → inj₂ (at i y)) q pq) q (inj₁ iq) (proj₁ (proj₂ (row y)))
    where
      HotIn : Instant → ∀ {Y} → Y ∈ L.map AIE Γ → Set
      HotIn x i = Σ Pos λ h → Σ _ λ e → Rows (lookup (ρ* N) (ρι i)) h e × instantOf h ≡ x

      In : Instant → Set
      In x = x ≡ instantOf c ⊎ Σ (Fin (L.length Γ)) λ i → HotIn x (∈-map⁺ AIE (∈-lookup {xs = Γ} i))

      at : ∀ {Y} (i : Y ∈ L.map AIE Γ) {h e} → Rows (lookup (ρ* N) (ρι i)) h e → Σ (Fin (L.length Γ)) λ j → HotIn (instantOf h) (∈-map⁺ AIE (∈-lookup {xs = Γ} j))
      at i {h} {e} y = nth-in {Γ} (HotIn (instantOf h)) i (h , e , y , refl)

-- What a record calls heard, renamed.
corr-hd : ∀ {A s s* φ Put Late} {Hd Hd′ : Pos → Set} {L : EmissionSet A} {L* : EmissionSet (IE A)} → (∀ {m} → Hd m → Hd′ m)
        → Corr s s* φ Put Late Hd L L* → Corr s s* φ Put Late Hd′ L L*
corr-hd h C = record
  { row→ = C.row→ ; late-put = C.late-put ; pin→ = C.pin→ ; put-before = C.put-before ; pin-before = C.pin-before ; shown← = C.shown←
  ; place = λ y lv → go (C.place y lv)
  ; mono = C.mono ; inst = C.inst ; home = C.home }
  where
    module C = Corr C
    go : ∀ {X : Set} {m} → X ⊎ _ → X ⊎ _
    go {m = m} (inj₁ x) = inj₁ x
    go {m = m} (inj₂ x) = inj₂ (h {m} x)

-- Which branch the last was, by where its end lies.
module Which (l es a r₀ r₁ c : Pos) (le : (l ⊕ [ sub r₁ ]) ≼ a) (el : (es ⊕ [ sub c ]) ≼ l) where
  last-outer : r₀ ≺ c → ¬ a ≡ es ⊕ [ sub r₀ ]
  last-outer lt eq = ≺-irrefl {l} (≺-trans {l} {l ⊕ [ sub r₁ ]} {l} (≺-ext l [])
    (≼-≺-≺ {l ⊕ [ sub r₁ ]} {es ⊕ [ sub r₀ ]} {l} (subst ((l ⊕ [ sub r₁ ]) ≼_) eq le)
      (≺-≼-≺ {es ⊕ [ sub r₀ ]} {es ⊕ [ sub c ]} {l} (part-≺ es {sub r₀} {sub c} [] [] (fromT lt)) el)))

  -- An end between two of the outer's readings lies under the outer's.
  last-under : ∀ {ls} → a ≡ es ⊕ˡ ls → es ⊑ l
  last-under {ls} eq = sub-between {es} {a} {l} (subst (es ⊑_) (sym eq) (⊑-⊕ˡ es ls))
    (≼-trans {es} {es ⊕ [ sub c ]} {l} (≺→≼ {es} {es ⊕ [ sub c ]} (≺-ext es [])) el)
    (≼-trans {l} {l ⊕ [ sub r₁ ]} {a} (≺→≼ {l} {l ⊕ [ sub r₁ ]} (≺-ext l [])) le)

------------------------------------------------------------------------
-- The scan over the lanes' flatMap

module CombCorr {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) (op : FlatOp) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open LayerHots n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (CoreQ; sh-past; sh-seat; cl-seat; cl-marks; cl-near; cl-end; cl-end-fr; cl-end-to; sh-near; sh-end-uniq; core-end; core-off; cb-row-under)

  tk : Obs Timeline (IE B ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ) _
  tk = watch Γ (wk (wk (wk (wk ρι))))

  -- The scan's three branches, under its concat's first lane: the
  -- outer, the lanes and the closer, each read at `rB`.
  cA : Pos
  cA = c₂ ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])

  rB : ℕ → Pos
  rB i = cA ⊕ˡ (ix i ∷ ix 1 ∷ [])

  -- Where the closer reads the outer.
  Rd : Pos
  Rd = c₃ ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ]

  core-hot : ℕ → Tb.Listed (IE B)
  core-hot N = hotOf (srcL n (core op) {ρ*c} uρ*c c₂ N)

  module Sw (N : ℕ) = Showing {A} {B} {⊤ ∷ Δ} n op tk (core op) {ρ*c} uρ*c Dc c₂ ad₂ N (sh-seat N) (cl-seat N)

  branchEnds : ℕ → Branch → List Pos
  branchEnds N outerB = ends (rows (sh-tab N))
  branchEnds N laneB  = ends (rows (core-hot N))
  branchEnds N closeB = ends (rows (cl-tab N))

  ----------------------------------------------------------------------
  -- The scan ends at the last of its branches' ends

  module Last (N : ℕ) where
    module S = Sw N

    HB : Branch → EmissionSet (IE B)
    HB = hb (bodyρ n (core op) {ρ*c} uρ*c c₂ N)

    private
      sh-end : ∀ {e} → HB outerB e end → (e , end) ∈ rows (sh-tab N)
      sh-end y with mp-to y
      ... | (end , y′ , _)    = y′
      ... | (out _ , _ , ())
      ... | (skip , _ , ())
      ... | (pin _ , _ , ())

      to-ends : ∀ b {e} → HB b e end → e ∈ branchEnds N b
      to-ends laneB  y = ends⁺ y
      to-ends closeB y = ends⁺ y
      to-ends outerB y = ends⁺ (sh-end y)

      fr-ends : ∀ b {e} → e ∈ branchEnds N b → HB b e end
      fr-ends laneB  m = ends⁻ {rs = rows (core-hot N)} m
      fr-ends closeB m = ends⁻ {rs = rows (cl-tab N)} m
      fr-ends outerB m = mp-fr end (ends⁻ {rs = rows (sh-tab N)} m)

      rb-past : ∀ b {e} → HB b e end → S.rb b ≺ e
      rb-past outerB y = Seat.stat (S.seats outerB) y (ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])
      rb-past laneB  y = Seat.stat (S.seats laneB) y (ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 1 ∷ ix 1 ∷ [])
      rb-past closeB y = Seat.stat (S.seats closeB) y (ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 2 ∷ ix 1 ∷ [])

    open LastEnd (λ b e → HB b e end) (branchEnds N) to-ends fr-ends S.rb rb-past (cA ⊕ [ last ])
      (λ y → Seat.stat (S.seats laneB) y (ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ last ∷ [])) public

    aEnd : Pos
    aEnd = lastOf (cA ⊕ [ last ]) lasts

    a-bend : ∀ {l} → TR (CoreQ op N) l end → S.Bend (aEnd)
    a-bend {l} y = record { isEnd = from-last yl ; allEnd = alls }
      where
        yl : HB laneB l end
        yl = S.Fa.hears y tt
        es : Σ Pos λ es → (es , end) ∈ rows (sh-tab N) × (es ⊕ [ sub c₁ ]) ≼ l
        es = core-end op N y
        alls : ∀ b → Σ Pos λ l → HB b l end × (l ⊕ [ sub (S.rb b) ]) ≼ aEnd
        alls laneB  = l , yl , by-last laneB yl
        alls outerB = proj₁ es , mp-fr end (proj₁ (proj₂ es)) , by-last outerB (mp-fr end (proj₁ (proj₂ es)))
        alls closeB = cl-end (proj₁ es) , cl-end-fr N (proj₁ (proj₂ es)) , by-last closeB (cl-end-fr N (proj₁ (proj₂ es)))

    private
      -- The scope the watch reads, the hots in scope past three more.
      uρᵇ : ∀ N → UncutEnv (bodyρ n (core op) {ρ*c} uρ*c c₂ N)
      uρᵇ = bodyU n (core op) {ρ*c} uρ*c c₂

      Dᵇ : DenOf (bodyρ n (core op) {ρ*c} uρ*c c₂)
      Dᵇ = den-cons (listHot false n (core op) {ρ*c} uρ*c Dc c₂ ad₂)

      w-nopin : ∀ {k r} → ¬ S.Wt k (pin r)
      w-nopin = watch-nopin n (wk (wk (wk (wk ρι)))) {bodyρ n (core op) {ρ*c} uρ*c c₂} uρᵇ Dᵇ N S.watchAt (λ z → just (inj₂ z))

      module Fs = Showing.Facts {A} {B} {⊤ ∷ Δ} n op tk (core op) {ρ*c} uρ*c Dc c₂ ad₂ N (sh-seat N) (cl-seat N)
          (core-off op N) w-nopin aEnd a-bend

    -- A row of the lanes' flatMap is marked one label down, a pin a pin
    -- still; so a pin there stands for the same pin.
    pin-at : ∀ {l e r} → TR (CoreQ op N) l e → Cut n (inner op) ρ*c c₂ N (l ⊕ [ ix 0 ]) (pin r) → TR (CoreQ op N) l (pin r)
    pin-at {e = e} y z = go e y (tab-func n (inner op) uρ*c Dc ad₂ z (Fs.q-echo y))
      where
        go : ∀ {l r} e → TR (CoreQ op N) l e → pin r ≡ echoEv e → TR (CoreQ op N) l (pin r)
        go (pin _) y refl = y

    -- WHICH END THAT IS: the lanes' flatMap's own, read; or the closer's,
    -- under the outer's end `es`, where the lanes' flatMap ends reading
    -- `es` itself, no other row of its lying there.
    a-at : ∀ {l} → TR (CoreQ op N) l end
         → aEnd ≡ l ⊕ [ sub (S.rb laneB) ]
           ⊎ Σ Pos λ es → (es , end) ∈ rows (sh-tab N) × l ≡ es ⊕ [ sub c₁ ] × aEnd ≡ es ⊕ˡ (sub Rd ∷ ix 1 ∷ last ∷ sub (S.rb closeB) ∷ [])
    a-at {l} y = go (S.Bend.isEnd (a-bend y)) (core-end op N y)
      where
        module At {es} (el : (es ⊕ [ sub c₁ ]) ≼ l) = Which l es aEnd (S.rb outerB) (S.rb laneB) c₁ (Fs.a-past y) el

        Res = aEnd ≡ l ⊕ [ sub (S.rb laneB) ]
              ⊎ Σ Pos λ es → (es , end) ∈ rows (sh-tab N) × l ≡ es ⊕ [ sub c₁ ] × aEnd ≡ es ⊕ˡ (sub Rd ∷ ix 1 ∷ last ∷ sub (S.rb closeB) ∷ [])

        r₀ : S.rb outerB ≺ c₁
        r₀ = part-≺ c₂ {ix 0} {ix 1} (ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ []) [] refl

        outer : ∀ {l′ es} → HB outerB l′ end → aEnd ≡ l′ ⊕ [ sub (S.rb outerB) ] → (es , end) ∈ rows (sh-tab N) → (es ⊕ [ sub c₁ ]) ≼ l → Res
        outer h eq ms el with sh-end-uniq N (sh-end h) ms
        ... | refl = ⊥-elim (At.last-outer el r₀ eq)

        closer′ : ∀ {l′ es} → HB closeB l′ end → aEnd ≡ l′ ⊕ [ sub (S.rb closeB) ] → (es , end) ∈ rows (sh-tab N) → (es ⊕ [ sub c₁ ]) ≼ l → Res
        closer′ h eq ms el with cl-end-to N h
        ... | (es , h₀ , refl) with sh-end-uniq N h₀ ms
        ...   | refl = inj₂ (es , ms , cb-row-under op N y ms (At.last-under el {sub Rd ∷ ix 1 ∷ last ∷ sub (S.rb closeB) ∷ []} eq) , eq)

        go : (Σ Branch λ b → Σ Pos λ l → HB b l end × aEnd ≡ l ⊕ [ sub (S.rb b) ]) → (Σ Pos λ es → (es , end) ∈ rows (sh-tab N) × (es ⊕ [ sub c₁ ]) ≼ l) → Res
        go (outerB , _ , h , eq) (_ , ms , el) = outer h eq ms el
        go (closeB , _ , h , eq) (_ , ms , el) = closer′ h eq ms el
        go (laneB , l′ , h , eq) _ with end-uniq S.Fa.I (S.Fa.row h) y
        ... | refl = inj₁ eq

    -- That end lies in the lanes' flatMap's end's instant, under it or
    -- both under the outer's.
    a-inst : ∀ {l} → TR (CoreQ op N) l end → instantOf aEnd ≡ instantOf l
    a-inst {l} y = go (a-at y)
      where
        go : _ → instantOf aEnd ≡ instantOf l
        go (inj₁ eq)                  = trans (cong instantOf eq) (inst-ˡ l (sub (S.rb laneB) ∷ []))
        go (inj₂ (es , _ , refl , eq)) = trans (cong instantOf eq) (trans (inst-ˡ es (sub Rd ∷ ix 1 ∷ last ∷ sub (S.rb closeB) ∷ [])) (sym (inst-ˡ es (sub c₁ ∷ []))))

    -- THE COMBINED SCAN'S CORRESPONDENCE.
    comb-corr : ∀ {φ Put Late Hd} → (∀ {m} → Hd m → Heard ρι ρ* N m) → Corr p c₁ φ Put Late Hd (TR (Pd op N)) (TR (CoreQ op N))
              → Corr p c₂ (Path.image (rB 1) (Pd op N) aEnd φ) (PutC (TR (CoreQ op N)) Put) Late (Heard ρι ρ* N) (TR (Pd op N)) (Cut n (inner op) ρ*c c₂ N)
    comb-corr hd C = Ca.Go.carried shows S.Fa.I (trans (inst-ˡ c₂ (ix 1 ∷ [])) refl) (heard-in ρι ρ* {N}) (pd-func {op} {N}) quiet
      where
        module Ca = Carry (Pd op N) (CoreQ op N) p c₁ c₂ (S.rb laneB) aEnd (corr-hd hd C) (Cut n (inner op) ρ*c c₂ N)
        module Ne = Showing.Facts.Near {A} {B} {⊤ ∷ Δ} n op tk (core op) {ρ*c} uρ*c Dc c₂ ad₂ N (sh-seat N) (cl-seat N)
          (core-off op N) w-nopin aEnd a-bend
          (Heard ρι ρ* N) (heard-in ρι ρ* {N})
          (watch-near n (wk (wk (wk (wk ρι)))) {bodyρ n (core op) {ρ*c} uρ*c c₂} uρᵇ Dᵇ N S.watchAt (λ z → just (inj₂ z)) {c₂} (inst-ˡ c₂ (ix 0 ∷ ix 0 ∷ ix 1 ∷ []))) (sh-near op N) (cl-near N)

        shows : Ca.Shows
        shows = record { q-val = Fs.q-val ; q-echo = Fs.q-echo ; q-end = Fs.q-end ; q-shown = Fs.q-shown (cl-marks N) ; q-near = Ne.q-near ; a-past = Fs.a-past ; a-inst = a-inst }

        quiet : ∀ {c k e} → TR (Pd op N) c end → TR (Pd op N) k e → c ≺ k → PinBy c e
        quiet x y = InvAt.quiet (tab-at n (flatMap op f s) uρ (lw env) ad N) (pd-sub {op} {N} x) (pd-sub {op} {N} y)
