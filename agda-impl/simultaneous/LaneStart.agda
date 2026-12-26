{-# OPTIONS --safe --guardedness #-}

-- A LANE SHOWS ITS `laneStart` (`lane-start-row`), and its `laneDone`
-- FOLLOWS IT, both past its subscription (`lane-starts`).  Read down, the
-- `laneDone` is the lane part's: its frame's second or third piece,
-- scheduled after the first, whose mark is the `laneStart`.  Read back up,
-- that mark is a row of every layer, each with few rows before it: its
-- frame's first value and step, the scan's one-value split, and nothing of
-- the share, whose rows all lie past it.
module simultaneous.LaneStart where

open import Data.Bool using (true; false; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; s≤s; z≤n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; mergeᶠ; empty; of; flatMap; takeWhile)
open import denotation.Position using (Pos; ix; last; root; _≟ᵖ_; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; MapT; map-out; Den; DenEnv; hot; enter; out; Proper; at-out; on-out; at-end;
  _≺_; _≼_; Few; LaneOf; module Op; module Joining; module Values; module Bounded;
  module Merge; module Scan; module TakeWhile; module Connecting)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≼-refl; ≺→≼; ≺-irrefl; ≺-absurd)
open import denotation.Laws.Worlds using (notT)
open import denotation.Laws.Worlds.Leaves using (of-reach)
open import denotation.Laws.Cut using (ix-asc)
open import denotation.Laws.Count using (reach-down)
open import simultaneous.HeldComb using (ev)
open import simultaneous.DenRows using (conn-out; merge-out; map-out′; scan-out; bounded-out; hot-out; each-one)
open import simultaneous.LaneEndSched using (of-one; burst≢lane)
open import simultaneous.ElabUndone using (tell-undone; tell-back)
open import simultaneous.SObs using (lone; Part; lanePart; burstPart; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; laneStart; laneDone; begin; burstEnd)
open import simultaneous.LaneLayers using (Under; map-few; bd-lane-past; conn-few; few-row; few-tr; join-few; join-past; of-after;
  one-rows; scan-few; starts-after; take-few; under-ext; under-last; under-refl; under-trans;
  under-≺; under-⊕)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; laneˢ; laneSrc; laneStep; tell; undone; marked; piece; shareˢ; counted; framed)

------------------------------------------------------------------------
-- The lane, as layers of operators over its children

z₀ : ∀ {B} → Routes × IE B
z₀ = (root , 0) , marked begin

-- A lane's lane part, subscribed under its first value.
laneAt : Pos → Pos
laneAt s = (s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]

-- A LANE'S PIECES: each part's share and pieces, and what holds of their
-- rows.  One argument for every module over them: a telescope is copied
-- onto the type of each definition beneath it.
record LanePieces (B : Set) : Set₁ where
  no-eta-equality
  field
    SH : Part → Den ⊤ → Den (IE B)
    PC : Part → ℕ → Den ⊤ → Den (IE B) → Den (IE B)
    -- The lane part's first piece shows its mark at its first child,
    pc0    : ∀ h h′ s → enter (PC lanePart 0 h h′) s (s ⊕ [ ix 0 ]) (out (marked laneStart))
    -- and either part's shows only there, and ends no lane.
    pc0-at : ∀ k h h′ s {y a} → enter (PC k 0 h h′) s y (out a) → y ≡ s ⊕ [ ix 0 ] × T (undone a)
    -- The second piece reads the share.
    pc1    : ∀ k h h′ s {y a} → enter (PC k 1 h h′) s y (out a) → enter h′ s y (out a)
    -- The burst part's third piece shows nothing,
    pc2    : ∀ h h′ s {y a} → enter (PC burstPart 2 h h′) s y (out a) → ⊥
    -- nor does its share.
    sh-b   : ∀ h p {y a} → enter (SH burstPart h) p y (out a) → ⊥
    -- The burst part's first piece shows no `laneStart`, nor the lane part's third.
    pc0-b  : ∀ h h′ s {y n} → enter (PC burstPart 0 h h′) s y (out (instEmit (mark laneStart) n)) → ⊥
    pc2-l  : ∀ h h′ s {y n} → enter (PC lanePart 2 h h′) s y (out (instEmit (mark laneStart) n)) → ⊥
    -- Either part's first piece's rows are its mark and its end, the lane
    -- part's mark its `laneStart`.
    pc0-rows : ∀ k h h′ s {y e} → enter (PC k 0 h h′) s y e → y ≡ s ⊕ [ ix 0 ] ⊎ y ≡ s ⊕ [ last ]
    pc0-ls   : ∀ h h′ s {y a} → enter (PC lanePart 0 h h′) s y (out a) → a ≡ marked laneStart
    pc0-be   : ∀ h h′ s {y a} → enter (PC burstPart 0 h h′) s y (out a) → a ≡ marked burstEnd
    -- A share's rows lie past its subscription.
    sh-past  : ∀ k h p {y e} → enter (SH k h) p y e → p ≺ y

module Core {B : Set} (Π : LanePieces B) where
  open LanePieces Π

  ls : IE B
  ls = marked laneStart

  Fr : Part → Den ⊤ → Den (IE B) → Den (IE B)
  Fr k h h′ = Op.flatMap (mergeᶠ (just 1)) (λ j → PC k j h h′) (Op.of (0 ∷ 1 ∷ 2 ∷ []))

  Sc : Part → Den ⊤ → Den (IE B) → Den (Routes × IE B)
  Sc k h h′ = Op.scan laneStep z₀ (Fr k h h′)

  Ct : Part → Den ⊤ → Den (IE B) → Den (IE B)
  Ct k h h′ = Op.map proj₂ (Sc k h h′)

  Sv : Part → Den (IE B)
  Sv k = Op.connect Op.empty (λ h → Op.connect (SH k h) (λ h′ → Ct k h h′))

  MM : Den (IE B)
  MM = Op.flatMap (mergeᶠ nothing) Sv (Op.of (lanePart ∷ burstPart ∷ []))

  LaneD : Den (IE B)
  LaneD = Op.takeWhile true undone MM

  -- A part's lane, its connect at `P`.
  H₁ : Pos → Den ⊤
  H₁ P = hot (Proper (enter (Op.empty {⊤}) (P ⊕ [ ix 1 ])))

  H₂ : Pos → Part → Den (IE B)
  H₂ P k = hot (Proper (enter (SH k (H₁ P)) ((P ⊕ [ ix 0 ]) ⊕ [ ix 1 ])))

  Bp : Pos → Pos
  Bp P = (P ⊕ [ ix 0 ]) ⊕ [ ix 0 ]

  mid-out : ∀ k P {y a} → enter (Sv k) P y (out a) → enter (Op.connect (SH k (H₁ P)) (λ h′ → Ct k (H₁ P) h′)) (P ⊕ [ ix 0 ]) y (out a)
  mid-out k P r = conn-out Op.empty (λ h → Op.connect (SH k h) (λ h′ → Ct k h h′)) P r

  sv-out : ∀ k P {y a} → enter (Sv k) P y (out a) → enter (Ct k (H₁ P) (H₂ P k)) (Bp P) y (out a)
  sv-out k P r = conn-out (SH k (H₁ P)) (λ h′ → Ct k (H₁ P) h′) (P ⊕ [ ix 0 ]) (mid-out k P r)

  ----------------------------------------------------------------------
  -- The frame's schedule

  module Frame (k : Part) (h : Den ⊤) (h′ : Den (IE B)) (P : Pos) where
    O : EmissionSet ℕ
    O = enter (Op.of (0 ∷ 1 ∷ 2 ∷ [])) P

    f : ℕ → Den (IE B)
    f j = PC k j h h′

    module Bd = Bounded 1 f O
    open Values O using (Nth)

    ob₀ : O (P ⊕ [ ix 0 ]) (out 0)
    ob₀ = at-out , of-reach P 0 (0 ∷ 1 ∷ 2 ∷ []) {P ⊕ [ ix 0 ]} {out 0}

    ob-min : ∀ {q b} → O q (out b) → (P ⊕ [ ix 0 ]) ≼ q
    ob-min (at-out , _)                         = ≼-refl {P ⊕ [ ix 0 ]}
    ob-min (on-out at-out , _)                  = ≺→≼ {P ⊕ [ ix 0 ]} {P ⊕ [ ix 1 ]} (ix-asc P (s≤s z≤n))
    ob-min (on-out (on-out at-out) , _)         = ≺→≼ {P ⊕ [ ix 0 ]} {P ⊕ [ ix 2 ]} (ix-asc P (s≤s z≤n))
    ob-min (on-out (on-out (on-out ())) , _)

    nth₀ : Nth 0 (P ⊕ [ ix 0 ]) 0
    nth₀ = Values.first ob₀ ob-min

    S₀ : Pos
    S₀ = (P ⊕ [ ix 0 ]) ⊕ [ ix 1 ]

    sb₀ : Bd.Sub 0 (P ⊕ [ ix 0 ]) S₀ 0
    sb₀ = nth₀ , Bd.room (s≤s z≤n)

    -- No value precedes the first.
    nth-o : ∀ {i q a} → Nth i q a → O q (out a)
    nth-o (Values.first x _)    = x
    nth-o (Values.next _ x _ _) = x

    before-0 : ∀ {q a} → O q (out a) → q ≺ (P ⊕ [ ix 0 ]) → ⊥
    before-0 (at-out , _)                 lt = ≺-irrefl {P ⊕ [ ix 0 ]} lt
    before-0 (on-out at-out , _)          lt = ≺-absurd {P ⊕ [ ix 1 ]} {P ⊕ [ ix 0 ]} lt (ix-asc P (s≤s z≤n))
    before-0 (on-out (on-out at-out) , _) lt = ≺-absurd {P ⊕ [ ix 2 ]} {P ⊕ [ ix 0 ]} lt (ix-asc P (s≤s z≤n))
    before-0 (on-out (on-out (on-out ())) , _) _

    nth-zero : ∀ {i a} → Nth i (P ⊕ [ ix 0 ]) a → i ≡ 0
    nth-zero (Values.first _ _)       = refl
    nth-zero (Values.next n _ lt _)   = ⊥-elim (before-0 (nth-o n) lt)

    -- The first lane starts at its value's second child.
    starts-0 : ∀ {s} → Bd.Starts 0 (P ⊕ [ ix 0 ]) [] s → s ≡ S₀
    starts-0 (Bd.room _)        = refl
    starts-0 (Bd.freed () _)
    starts-0 (Bd.queued () _ _ _ _)

    -- The first piece's mark, a row of the frame,
    V₀ : Pos
    V₀ = S₀ ⊕ [ ix 0 ]

    u-V₀ : Under (P ⊕ [ ix 0 ]) V₀
    u-V₀ = under-⊕ (under-⊕ (under-refl (P ⊕ [ ix 0 ])) (ix 1)) (ix 0)

    fr₀ : k ≡ lanePart → Bd.JoinT V₀ (out ls)
    fr₀ refl = Joining.lane ob₀ (0 , 0 , nth₀) (0 , S₀ , sb₀ , (pc0 h h′ S₀ , ≺-ext S₀ [])) (λ ()) tt

    -- precedes every other.
    fr-min : ∀ {y b} → enter (Fr k h h′) P y (out b) → V₀ ≼ y
    fr-min r with bounded-out 1 f (Op.of (0 ∷ 1 ∷ 2 ∷ [])) P r
    ... | q , j , i , s , oq , sb , (l , sl) = go oq sb l sl
      where
        go : ∀ {q j i s y b} → O q (out j) → Bd.Sub i q s j → enter (f j) s y (out b) → s ≺ y → V₀ ≼ y
        go {i = i} {s} {y} (at-out , _) (nth , st) l _ with nth-zero nth
        ... | refl with starts-0 st
        ...   | refl with pc0-at k h h′ S₀ l
        ...     | refl , _ = ≼-refl {V₀}
        go {s = s} {y} (on-out at-out , _) (_ , st) _ sl =
          ≺→≼ {V₀} {y} (≺-trans {V₀} {P ⊕ [ ix 1 ]} {y} (under-≺ P (s≤s z≤n) u-V₀) (≺-trans {P ⊕ [ ix 1 ]} {s} {y} (starts-after st) sl))
        go {s = s} {y} (on-out (on-out at-out) , _) (_ , st) _ sl =
          ≺→≼ {V₀} {y} (≺-trans {V₀} {P ⊕ [ ix 2 ]} {y} (under-≺ P (s≤s z≤n) u-V₀) (≺-trans {P ⊕ [ ix 2 ]} {s} {y} (starts-after st) sl))
        go (on-out (on-out (on-out ())) , _) _ _ _

    -- Below the first piece's mark, the frame's rows are its first value,
    -- that value's step, and the mark.
    o-few : ∀ {v} → Under V₀ v → Few O v
    o-few {v} uv = [ P ⊕ [ ix 0 ] ] , go
      where
        u : Under (P ⊕ [ ix 0 ]) v
        u = under-trans u-V₀ uv

        go : ∀ {y e} → O y e → y ≺ v → y ∈ [ P ⊕ [ ix 0 ] ]
        go (at-out , _) _                                = here refl
        go (on-out at-out , _) lt                        = ⊥-elim (≺-absurd {v} {P ⊕ [ ix 1 ]} (under-≺ P (s≤s z≤n) u) lt)
        go (on-out (on-out at-out) , _) lt               = ⊥-elim (≺-absurd {v} {P ⊕ [ ix 2 ]} (under-≺ P (s≤s z≤n) u) lt)
        go (on-out (on-out (on-out at-end)) , _) lt      = ⊥-elim (≺-absurd {v} {P ⊕ [ last ]} (under-last P u) lt)

    l-few : ∀ {v} → Under V₀ v → ∀ {q j y e} → O q (out j) → Bd.Lane q j y e → y ≺ v → y ∈ [ V₀ ]
    l-few {v} uv (at-out , _) (_ , _ , (nth , st) , (l , _)) lt with nth-zero nth
    ... | refl with starts-0 st
    ...   | refl with pc0-rows k h h′ S₀ l
    ...     | inj₁ refl = here refl
    ...     | inj₂ refl = ⊥-elim (≺-absurd {v} {S₀ ⊕ [ last ]} (under-last S₀ uv) lt)
    l-few {v} uv {y = y} (on-out at-out , _) (_ , s , (_ , st) , (_ , sl)) lt =
      ⊥-elim (≺-absurd {v} {P ⊕ [ ix 1 ]} (under-≺ P (s≤s z≤n) (under-trans u-V₀ uv)) (≺-trans {P ⊕ [ ix 1 ]} {s} {v} (starts-after st) (≺-trans {s} {y} {v} sl lt)))
    l-few {v} uv {y = y} (on-out (on-out at-out) , _) (_ , s , (_ , st) , (_ , sl)) lt =
      ⊥-elim (≺-absurd {v} {P ⊕ [ ix 2 ]} (under-≺ P (s≤s z≤n) (under-trans u-V₀ uv)) (≺-trans {P ⊕ [ ix 2 ]} {s} {v} (starts-after st) (≺-trans {s} {y} {v} sl lt)))
    l-few uv (on-out (on-out (on-out ())) , _) _ _

    fr-few : ∀ {v} → Under V₀ v → Few Bd.JoinT v
    fr-few uv = join-few (o-few uv) ([ V₀ ] , l-few uv) ([] , λ ())

    -- What ends a lane in the frame is the lane part's second or third
    -- piece, past every position below the first value.
    fr-done : ∀ {y a} → enter (Fr k h h′) P y (out a) → T (not (undone a))
            → (k ≡ burstPart → (∀ {p y a} → enter h′ p y (out a) → ⊥)) → k ≡ lanePart × (∀ {u} → Under (P ⊕ [ ix 0 ]) u → u ≺ y)
    fr-done {a = a} r nu hb with bounded-out 1 f (Op.of (0 ∷ 1 ∷ 2 ∷ [])) P r
    ... | q , j , i , s , oq , sb , (l , sl) = go k refl oq sb l sl
      where
        go : ∀ k′ → k′ ≡ k → ∀ {q j i s y} → O q (out j) → Bd.Sub i q s j → enter (f j) s y (out a) → s ≺ y
           → k ≡ lanePart × (∀ {u} → Under (P ⊕ [ ix 0 ]) u → u ≺ y)
        go _ _ {s = s} (at-out , _) _ l _ = ⊥-elim (notT (undone a) nu (proj₂ (pc0-at k h h′ s l)))
        go lanePart refl {s = s} {y} (on-out at-out , _) (_ , st) _ sl =
          refl , λ {u} un → ≺-trans {u} {P ⊕ [ ix 1 ]} {y} (under-≺ P {0} {1} {u} (s≤s z≤n) un) (≺-trans {P ⊕ [ ix 1 ]} {s} {y} (starts-after st) sl)
        go burstPart refl {s = s} (on-out at-out , _) _ l _ = ⊥-elim (hb refl (pc1 burstPart h h′ s l))
        go lanePart refl {s = s} {y} (on-out (on-out at-out) , _) (_ , st) _ sl =
          refl , λ {u} un → ≺-trans {u} {P ⊕ [ ix 2 ]} {y} (under-≺ P {0} {2} {u} (s≤s z≤n) un) (≺-trans {P ⊕ [ ix 2 ]} {s} {y} (starts-after st) sl)
        go burstPart refl {s = s} (on-out (on-out at-out) , _) _ l _ = ⊥-elim (pc2 h h′ s l)
        go _ _ (on-out (on-out (on-out ())) , _) _ _ _

    -- What shows `laneStart` in the frame is the lane part's first piece's
    -- mark, when the share shows none.
    fr-start : ∀ {y n} → enter (Fr k h h′) P y (out (instEmit (mark laneStart) n)) → (∀ {p y n} → enter h′ p y (out (instEmit (mark laneStart) n)) → ⊥)
             → k ≡ lanePart × y ≡ V₀
    fr-start r hn with bounded-out 1 f (Op.of (0 ∷ 1 ∷ 2 ∷ [])) P r
    ... | q , j , i , s , oq , sb , (l , _) = go k refl oq sb l
      where
        go : ∀ k′ → k′ ≡ k → ∀ {q j i s y n} → O q (out j) → Bd.Sub i q s j → enter (f j) s y (out (instEmit (mark laneStart) n)) → k ≡ lanePart × y ≡ V₀
        go lanePart refl (at-out , _) (nth , st) l with nth-zero nth
        ... | refl with starts-0 st
        ...   | refl with pc0-at k h h′ S₀ l
        ...     | refl , _ = refl , refl
        go burstPart refl {s = s} (at-out , _) _ l = ⊥-elim (pc0-b h h′ s l)
        go _ _ {s = s} (on-out at-out , _) _ l = ⊥-elim (hn (pc1 k h h′ s l))
        go lanePart refl {s = s} (on-out (on-out at-out) , _) _ l = ⊥-elim (pc2-l h h′ s l)
        go burstPart refl {s = s} (on-out (on-out at-out) , _) _ l = ⊥-elim (pc2 h h′ s l)
        go _ _ (on-out (on-out (on-out ())) , _) _ _

    -- What the frame shows besides its pieces' marks is the lane part's
    -- second or third piece, past every position below the first value.
    fr-plain : ∀ {y a} → enter (Fr k h h′) P y (out a) → (a ≡ ls → ⊥) → (a ≡ marked burstEnd → ⊥)
             → (k ≡ burstPart → (∀ {p y a} → enter h′ p y (out a) → ⊥)) → k ≡ lanePart × (∀ {u} → Under (P ⊕ [ ix 0 ]) u → u ≺ y)
    fr-plain {a = a} r ne-ls ne-be hb with bounded-out 1 f (Op.of (0 ∷ 1 ∷ 2 ∷ [])) P r
    ... | q , j , i , s , oq , sb , (l , sl) = go k refl oq sb l sl
      where
        go : ∀ k′ → k′ ≡ k → ∀ {q j i s y} → O q (out j) → Bd.Sub i q s j → enter (f j) s y (out a) → s ≺ y
           → k ≡ lanePart × (∀ {u} → Under (P ⊕ [ ix 0 ]) u → u ≺ y)
        go lanePart refl {s = s} (at-out , _) _ l _ = ⊥-elim (ne-ls (pc0-ls h h′ s l))
        go burstPart refl {s = s} (at-out , _) _ l _ = ⊥-elim (ne-be (pc0-be h h′ s l))
        go lanePart refl {s = s} {y} (on-out at-out , _) (_ , st) _ sl =
          refl , λ {u} un → ≺-trans {u} {P ⊕ [ ix 1 ]} {y} (under-≺ P {0} {1} {u} (s≤s z≤n) un) (≺-trans {P ⊕ [ ix 1 ]} {s} {y} (starts-after st) sl)
        go burstPart refl {s = s} (on-out at-out , _) _ l _ = ⊥-elim (hb refl (pc1 burstPart h h′ s l))
        go lanePart refl {s = s} {y} (on-out (on-out at-out) , _) (_ , st) _ sl =
          refl , λ {u} un → ≺-trans {u} {P ⊕ [ ix 2 ]} {y} (under-≺ P {0} {2} {u} (s≤s z≤n) un) (≺-trans {P ⊕ [ ix 2 ]} {s} {y} (starts-after st) sl)
        go burstPart refl {s = s} (on-out (on-out at-out) , _) _ l _ = ⊥-elim (pc2 h h′ s l)
        go _ _ (on-out (on-out (on-out ())) , _) _ _ _

  ----------------------------------------------------------------------
  -- Down, then up

  -- What a part's connect shows is what its scan read, told.
  ct-read : ∀ k P {y a} → enter (Sv k) P y (out a)
          → Σ (Routes × IE B) λ st → Σ (IE B) λ a₀ → enter (Sc k (H₁ P) (H₂ P k)) (Bp P) y (out (laneStep st a₀))
            × enter (Fr k (H₁ P) (H₂ P k)) (Bp P) y (out a₀) × tell (proj₁ st) a₀ ≡ a
  ct-read k P svr =
    let (yst , scr , ya) = map-out′ proj₂ (Sc k (H₁ P) (H₂ P k)) (Bp P) (sv-out k P svr)
        (st , a₀ , fa , eq) = scan-out laneStep z₀ (Fr k (H₁ P) (H₂ P k)) (Bp P) scr
    in st , a₀ , subst (λ z → enter (Sc k (H₁ P) (H₂ P k)) (Bp P) _ (out z)) eq scr , fa , sym (trans ya (cong proj₂ eq))

  -- The `laneDone` a part's connect shows is the lane part's, past its
  -- frame's first piece.
  down : ∀ k P {e₂ a} → enter (Sv k) P e₂ (out a) → T (not (undone a))
       → k ≡ lanePart × Σ _ λ yst → Σ _ λ a₂ → enter (Sc k (H₁ P) (H₂ P k)) (Bp P) e₂ (out yst)
         × enter (Fr k (H₁ P) (H₂ P k)) (Bp P) e₂ (out a₂) × (∀ {u} → Under (Bp P ⊕ [ ix 0 ]) u → u ≺ e₂)
  down k P {e₂} svr nu =
    let (st , a₀ , scr , fa , ea) = ct-read k P svr
        nu₀ = subst (λ b → T (not b)) (tell-undone (proj₁ st) a₀) (subst (λ z → T (not (undone z))) (sym ea) nu)
        (ek , vlt) = Frame.fr-done k (H₁ P) (H₂ P k) (Bp P) fa nu₀
                       (λ { refl r → sh-b (H₁ P) _ (proj₁ (proj₁ (proj₂ (hot-out r)))) })
    in ek , _ , a₀ , scr , fa , vlt

  -- What a part's connect shows as `laneStart` is the lane part's frame's
  -- first mark, when its share shows none.
  down-start : ∀ k P {y n} → enter (Sv k) P y (out (instEmit (mark laneStart) n)) → (∀ {p y n} → enter (H₂ P k) p y (out (instEmit (mark laneStart) n)) → ⊥)
             → k ≡ lanePart × y ≡ Frame.V₀ k (H₁ P) (H₂ P k) (Bp P)
  down-start k P svr hn =
    let (st , a₀ , _ , fa , ea) = ct-read k P svr
    in Frame.fr-start k (H₁ P) (H₂ P k) (Bp P) (subst (λ a → enter (Fr k (H₁ P) (H₂ P k)) (Bp P) _ (out a)) (tell-back (proj₁ st) a₀ ea tt) fa) hn

  -- An undone row a part's connect shows, no piece's mark, is the lane
  -- part's, past its frame's first piece.
  down-plain : ∀ k P {e₂ a} → enter (Sv k) P e₂ (out a) → T (undone a) → (a ≡ ls → ⊥) → (a ≡ marked burstEnd → ⊥)
             → k ≡ lanePart × (∀ {u} → Under (Bp P ⊕ [ ix 0 ]) u → u ≺ e₂)
  down-plain k P {e₂} svr u nl nb =
    let (st , a₀ , _ , fa , ea) = ct-read k P svr
        back = tell-back (proj₁ st) a₀ ea u
    in Frame.fr-plain k (H₁ P) (H₂ P k) (Bp P) (subst (λ a → enter (Fr k (H₁ P) (H₂ P k)) (Bp P) e₂ (out a)) back fa)
         nl nb
         (λ { refl r → sh-b (H₁ P) _ (proj₁ (proj₁ (proj₂ (hot-out r)))) })

  h₂-no : ∀ P k → (∀ {y n} → enter (SH k (H₁ P)) ((P ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) y (out (instEmit (mark laneStart) n)) → ⊥)
        → ∀ {p y n} → enter (H₂ P k) p y (out (instEmit (mark laneStart) n)) → ⊥
  h₂-no P k hn r = hn (proj₁ (proj₁ (proj₂ (hot-out r))))

  -- Where a lane shows its `laneStart`.
  startAt : Pos → Pos
  startAt s = Frame.V₀ lanePart (H₁ (laneAt s)) (H₂ (laneAt s) lanePart) (Bp (laneAt s))

  -- A LANE SHOWS `laneStart` AT ONE PLACE, when its lane part's share shows
  -- none.
  start-at : ∀ s → (∀ {y n} → enter (SH lanePart (H₁ (laneAt s))) ((laneAt s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) y (out (instEmit (mark laneStart) n)) → ⊥)
           → ∀ {y n} → enter LaneD s y (out (instEmit (mark laneStart) n)) → y ≡ startAt s
  start-at s hn (TakeWhile.pass r _ _ , _) = part (merge-out Sv (Op.of (lanePart ∷ burstPart ∷ [])) s r)
    where
      part : ∀ {y n} → (Σ Pos λ kq → Σ Part λ k → enter (Op.of (lanePart ∷ burstPart ∷ [])) s kq (out k)
               × enter (Sv k) (kq ⊕ [ ix 1 ]) y (out (instEmit (mark laneStart) n)) × (kq ⊕ [ ix 1 ]) ≺ y) → y ≡ startAt s
      part (_ , _ , (at-out , _) , svr , _) = proj₂ (down-start lanePart (laneAt s) svr (h₂-no (laneAt s) lanePart hn))
      part (_ , _ , (on-out at-out , _) , svr , _) = ⊥-elim (burst≢lane (proj₁ (down-start burstPart _ svr (h₂-no _ burstPart (sh-b _ _)))))
      part (_ , _ , (on-out (on-out ()) , _) , _ , _)
  start-at s hn (TakeWhile.fail _ () _ _ , _)


  -- The lane part's split of its first mark, a row of every layer of its
  -- connect: each layer's rows before it are few.
  module Up (P : Pos) where
    open Frame lanePart (H₁ P) (H₂ P lanePart) (Bp P) using (V₀; u-V₀; fr₀; fr-min; fr-few)

    E₀ : Pos
    E₀ = V₀

    Q : Pos
    Q = P ⊕ [ ix 0 ]

    FrE : EmissionSet (IE B)
    FrE = enter (Fr lanePart (H₁ P) (H₂ P lanePart)) (Bp P)

    ScE : EmissionSet (Routes × IE B)
    ScE = enter (Sc lanePart (H₁ P) (H₂ P lanePart)) (Bp P)

    u-E₀ : Under (Bp P ⊕ [ ix 0 ]) E₀
    u-E₀ = u-V₀

    u-Bp : Under (Bp P) E₀
    u-Bp = under-trans (under-⊕ (under-refl (Bp P)) (ix 0)) u-E₀

    u-P : Under (P ⊕ [ ix 0 ]) E₀
    u-P = under-trans (under-⊕ (under-refl Q) (ix 0)) u-Bp

    sc-few : ∀ {v} → Under V₀ v → Few (Scan.ScanT laneStep z₀ FrE) v
    sc-few uv = scan-few laneStep z₀ FrE (few-tr (fr-few uv))

    ct-few : Few (MapT proj₂ ScE) E₀
    ct-few = map-few proj₂ ScE (few-tr (sc-few (under-refl V₀)))

    -- The share lies past it, as does the empty source.
    in-few : Few (Connecting.ConnT Q (enter (SH lanePart (H₁ P)) (Q ⊕ [ ix 1 ])) (enter (Ct lanePart (H₁ P) (H₂ P lanePart)) (Bp P))) E₀
    in-few = conn-few Q (enter (SH lanePart (H₁ P)) (Q ⊕ [ ix 1 ])) (enter (Ct lanePart (H₁ P) (H₂ P lanePart)) (Bp P))
               (λ {y} x → ≺-trans {E₀} {Q ⊕ [ ix 1 ]} {y} (under-≺ Q (s≤s z≤n) u-Bp) (sh-past lanePart (H₁ P) (Q ⊕ [ ix 1 ]) x))
               (few-tr ct-few)

    sv-few : Few (Connecting.ConnT P (enter (Op.empty {⊤}) (P ⊕ [ ix 1 ])) (enter (Op.connect (SH lanePart (H₁ P)) (λ h′ → Ct lanePart (H₁ P) h′)) Q)) E₀
    sv-few = conn-few P (enter (Op.empty {⊤}) (P ⊕ [ ix 1 ])) (enter (Op.connect (SH lanePart (H₁ P)) (λ h′ → Ct lanePart (H₁ P) h′)) Q) past (few-tr in-few)
      where
        past : ∀ {y e} → enter Op.empty (P ⊕ [ ix 1 ]) y e → E₀ ≺ y
        past (at-end , _) = ≺-trans {E₀} {P ⊕ [ ix 1 ]} {(P ⊕ [ ix 1 ]) ⊕ [ last ]} (under-≺ P (s≤s z≤n) u-P) (≺-ext (P ⊕ [ ix 1 ]) [])

    sc-row : ScE V₀ (out (laneStep z₀ ls))
    sc-row = few-row (Scan.sval (Scan.acc₀ (few-row (fr₀ refl) (fr-few (under-refl V₀))) fr-min)) (sc-few (under-refl V₀))

    ct-row : enter (Ct lanePart (H₁ P) (H₂ P lanePart)) (Bp P) E₀ (out ls)
    ct-row = few-row (map-out sc-row) ct-few

    sv-row : enter (Sv lanePart) P E₀ (out ls)
    sv-row = few-row (Connecting.body (few-row (Connecting.body ct-row) in-few)) sv-few

  -- A LANE SHOWS ITS `laneStart`, below its subscription's first child.
  start-row : ∀ s → enter LaneD s (startAt s) (out ls) × Under (s ⊕ [ ix 0 ]) (startAt s)
  start-row s = few-row (TakeWhile.pass mm-row tt nF) (take-few true undone (enter MM s) (few-tr mm-few)) , u-K
    where
      P : Pos
      P = laneAt s

      open Up P using (u-P; u-E₀; sv-few; sv-row)

      E₀ : Pos
      E₀ = startAt s

      K : Pos
      K = s ⊕ [ ix 0 ]

      u-K : Under K E₀
      u-K = under-trans (under-⊕ (under-⊕ (under-refl K) (ix 1)) (ix 0)) u-P

      OS : EmissionSet Part
      OS = enter (Op.of (lanePart ∷ burstPart ∷ [])) s

      o-few : Few OS E₀
      o-few = [ K ] , go
        where
          go : ∀ {k e} → OS k e → k ≺ E₀ → k ∈ [ K ]
          go (at-out , _) _                       = here refl
          go (on-out at-out , _) lt               = ⊥-elim (≺-absurd {E₀} {s ⊕ [ ix 1 ]} (under-≺ s (s≤s z≤n) u-K) lt)
          go (on-out (on-out at-end) , _) lt      = ⊥-elim (≺-absurd {E₀} {s ⊕ [ last ]} (under-last s u-K) lt)

      l-few : ∀ {q k y e} → OS q (out k) → LaneOf Sv q k y e → y ≺ E₀ → y ∈ proj₁ sv-few
      l-few (at-out , _) (l , _) lt = proj₂ sv-few (proj₁ l) lt
      l-few {y = y} (on-out at-out , _) (_ , ql) lt =
        ⊥-elim (≺-absurd {E₀} {s ⊕ [ ix 1 ]} (under-≺ s (s≤s z≤n) u-K)
          (≺-trans {s ⊕ [ ix 1 ]} {(s ⊕ [ ix 1 ]) ⊕ [ ix 1 ]} {E₀} (≺-ext (s ⊕ [ ix 1 ]) []) (≺-trans {(s ⊕ [ ix 1 ]) ⊕ [ ix 1 ]} {y} {E₀} ql lt)))
      l-few (on-out (on-out ()) , _) _ _

      mm-few : Few (Merge.JoinT Sv OS) E₀
      mm-few = join-few o-few (proj₁ sv-few , l-few) ([] , λ ())

      mm-row : enter MM s E₀ (out ls)
      mm-row = few-row (Joining.lane (at-out , of-reach s 0 (lanePart ∷ burstPart ∷ []) {K} {out lanePart}) tt
                 (sv-row , under-ext P u-P) (λ ()) tt) mm-few

      -- No `laneDone` comes before it.
      nF : ¬ TakeWhile.Failed true undone (enter MM s) E₀
      nF (q′ , a′ , x′ , nk′ , lt′) = late (merge-out Sv (Op.of (lanePart ∷ burstPart ∷ [])) s x′)
        where
          late : (Σ Pos λ kq → Σ Part λ k → OS kq (out k) × enter (Sv k) (kq ⊕ [ ix 1 ]) q′ (out a′) × (kq ⊕ [ ix 1 ]) ≺ q′) → ⊥
          late (_ , _ , (at-out , _) , svr , _) =
            let (_ , _ , _ , _ , _ , vlt) = down lanePart P svr nk′
            in ≺-absurd {E₀} {q′} (vlt u-E₀) lt′
          late (_ , _ , (on-out at-out , _) , svr , _) = burst≢lane (proj₁ (down burstPart _ svr nk′))
          late (_ , _ , (on-out (on-out ()) , _) , _ , _)

  -- A LANE'S UNDONE ROW, NO PIECE'S MARK, FOLLOWS ITS OWN `laneStart`,
  -- both past its subscription.
  core-plain : ∀ s {y a} → enter LaneD s y (out a) → T (undone a) → (a ≡ ls → ⊥) → (a ≡ marked burstEnd → ⊥)
             → Σ Pos λ y₀ → enter LaneD s y₀ (out ls) × s ≺ y₀ × y₀ ≺ y
  core-plain s (TakeWhile.fail _ nk _ _ , _) u _ _ = ⊥-elim (notT _ nk u)
  core-plain s {y} {a} x@(TakeWhile.pass r _ nF , _) u nl nb = part (merge-out Sv (Op.of (lanePart ∷ burstPart ∷ [])) s r)
    where
    fin : ∀ kq k → enter (Op.of (lanePart ∷ burstPart ∷ [])) s kq (out k)
        → (k ≡ lanePart × (∀ {u} → Under (Bp (kq ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) u → u ≺ y))
        → Σ Pos λ y₀ → enter LaneD s y₀ (out ls) × s ≺ y₀ × y₀ ≺ y
    fin kq k okq (refl , vlt) = E₀ , take₀ , s-E₀ , lt₀
     where
      P : Pos
      P = kq ⊕ [ ix 1 ]
      open Up P using (E₀; u-E₀; u-P; sv-row)

      lt₀ : E₀ ≺ y
      lt₀ = vlt u-E₀

      P-E₀ : P ≺ E₀
      P-E₀ = under-ext P u-P

      s-E₀ : s ≺ E₀
      s-E₀ = ≺-trans {s} {kq} {E₀} (of-after s (lanePart ∷ burstPart ∷ []) okq) (under-ext kq (under-trans (under-⊕ (under-refl P) (ix 0)) u-P))

      mm₀ : enter MM s E₀ (out ls)
      mm₀ = Joining.lane okq tt (sv-row , P-E₀) (λ ()) tt , reach-down {q = y} {w = E₀} {e = out a} {e₁ = out ls} (proj₂ r) lt₀ tt

      nF₀ : ¬ TakeWhile.Failed true undone (enter MM s) E₀
      nF₀ (q′ , a′ , x′ , nk′ , lt′) = nF (q′ , a′ , x′ , nk′ , ≺-trans {q′} {E₀} {y} lt′ lt₀)

      take₀ : enter LaneD s E₀ (out ls)
      take₀ = TakeWhile.pass mm₀ tt nF₀ , reach-down {q = y} {w = E₀} {e = out a} {e₁ = out ls} (proj₂ x) lt₀ tt

    part : (Σ Pos λ kq → Σ Part λ k → enter (Op.of (lanePart ∷ burstPart ∷ [])) s kq (out k)
             × enter (Sv k) (kq ⊕ [ ix 1 ]) y (out a) × (kq ⊕ [ ix 1 ]) ≺ y)
         → Σ Pos λ y₀ → enter LaneD s y₀ (out ls) × s ≺ y₀ × y₀ ≺ y
    part (kq , k , okq , svr , _) = fin kq k okq (down-plain k (kq ⊕ [ ix 1 ]) svr u nl nb)

  -- A LANE'S `laneDone` FOLLOWS ITS OWN `laneStart`, both past its
  -- subscription.
  core : ∀ s {y a} → enter LaneD s y (out a) → T (not (undone a))
       → Σ Pos λ y₀ → enter LaneD s y₀ (out ls) × s ≺ y₀ × y₀ ≺ y
  core s (TakeWhile.pass _ u _ , _) nu = ⊥-elim (notT _ nu u)
  core s {a = a} x@(TakeWhile.fail {q = q} r nk nF _ , _) _ = split (merge-out Sv (Op.of (lanePart ∷ burstPart ∷ [])) s r)
    where
    fin : ∀ kq k → enter (Op.of (lanePart ∷ burstPart ∷ [])) s kq (out k)
        → (k ≡ lanePart × (∀ {u} → Under (Bp (kq ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) u → u ≺ q))
        → Σ Pos λ y₀ → enter LaneD s y₀ (out ls) × s ≺ y₀ × y₀ ≺ (q ⊕ [ ix 0 ])
    fin kq k okq (refl , vlt) = E₀ , take₀ , s-E₀ , ≺-trans {E₀} {q} {q ⊕ [ ix 0 ]} lt₀ (≺-ext q [])
     where
      P : Pos
      P = kq ⊕ [ ix 1 ]
      open Up P using (E₀; u-E₀; u-P; sv-row)

      lt₀ : E₀ ≺ q
      lt₀ = vlt u-E₀

      P-E₀ : P ≺ E₀
      P-E₀ = under-ext P u-P

      s-E₀ : s ≺ E₀
      s-E₀ = ≺-trans {s} {kq} {E₀} (of-after s (lanePart ∷ burstPart ∷ []) okq) (under-ext kq (under-trans (under-⊕ (under-refl P) (ix 0)) u-P))

      mm₀ : enter MM s E₀ (out ls)
      mm₀ = Joining.lane okq tt (sv-row , P-E₀) (λ ()) tt , reach-down {q = q} {w = E₀} {e = out a} {e₁ = out ls} (proj₂ r) lt₀ tt

      nF₀ : ¬ TakeWhile.Failed true undone (enter MM s) E₀
      nF₀ (q′ , a′ , x′ , nk′ , lt′) = nF (q′ , a′ , x′ , nk′ , ≺-trans {q′} {E₀} {q} lt′ lt₀)

      take₀ : enter LaneD s E₀ (out ls)
      take₀ = TakeWhile.pass mm₀ tt nF₀ , reach-down {q = q ⊕ [ ix 0 ]} {w = E₀} {e = out a} {e₁ = out ls} (proj₂ x) (≺-trans {E₀} {q} {q ⊕ [ ix 0 ]} lt₀ (≺-ext q [])) tt

    split : (Σ Pos λ kq → Σ Part λ k → enter (Op.of (lanePart ∷ burstPart ∷ [])) s kq (out k)
               × enter (Sv k) (kq ⊕ [ ix 1 ]) q (out a) × (kq ⊕ [ ix 1 ]) ≺ q)
          → Σ Pos λ y₀ → enter LaneD s y₀ (out ls) × s ≺ y₀ × y₀ ≺ (q ⊕ [ ix 0 ])
    split (kq , k , okq , svr , _) =
      let (ek , _ , _ , _ , _ , vlt) = down k (kq ⊕ [ ix 1 ]) svr nk in fin kq k okq (ek , vlt)

------------------------------------------------------------------------
-- The lane, read at either meaning

-- Either meaning of an operator is the operator over its children's.
ev-tw : ∀ m {Γ A} i p (T : Obs Timeline Γ A) (ρ : DenEnv Γ) → ev m (takeWhile i p T) ρ ≡ Op.takeWhile i p (ev m T ρ)
ev-tw nothing  i p T ρ = refl
ev-tw (just _) i p T ρ = refl

ev-fm : ∀ m {Γ A X} op (F : X → Obs Timeline Γ A) (S : Obs Timeline Γ X) (ρ : DenEnv Γ)
      → ev m (flatMap op F S) ρ ≡ Op.flatMap op (λ a → ev m (F a) ρ) (ev m S ρ)
ev-fm nothing  op F S ρ = refl
ev-fm (just _) op F S ρ = refl

ev-of : ∀ m {Γ A} (xs : List A) (ρ : DenEnv Γ) → ev m (of xs) ρ ≡ Op.of xs
ev-of nothing  xs ρ = refl
ev-of (just _) xs ρ = refl

module _ {Θ B Γ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ′ → X ∈ ⊤ ∷ Θ) (o : Obs Timeline Γ′ B) (ρ : DenEnv Θ) where

  Sh : Part → Obs Timeline (⊤ ∷ Θ) (IE B)
  Sh k = flatMap (mergeᶠ (just 1)) (laneSrc ρ′ o k) (of (true ∷ false ∷ []))

  pc0 : ∀ m (h : Den ⊤) (h′ : Den (IE B)) s → enter (ev m (piece {B = B} lanePart 0) (h′ ∷ h ∷ ρ)) s (s ⊕ [ ix 0 ]) (out (marked laneStart))
  pc0 nothing  h h′ s = at-out , of-reach s 0 (marked laneStart ∷ []) {s ⊕ [ ix 0 ]} {out (marked laneStart)}
  pc0 (just _) h h′ s = at-out , of-reach s 0 (marked laneStart ∷ []) {s ⊕ [ ix 0 ]} {out (marked laneStart)}

  pc0-at : ∀ m k (h : Den ⊤) (h′ : Den (IE B)) s {y a} → enter (ev m (piece {B = B} k 0) (h′ ∷ h ∷ ρ)) s y (out a) → y ≡ s ⊕ [ ix 0 ] × T (undone a)
  pc0-at nothing  lanePart  h h′ s (r , _) with of-one s _ r
  ... | refl , refl = refl , tt
  pc0-at nothing  burstPart h h′ s (r , _) with of-one s _ r
  ... | refl , refl = refl , tt
  pc0-at (just _) lanePart  h h′ s (r , _) with of-one s _ r
  ... | refl , refl = refl , tt
  pc0-at (just _) burstPart h h′ s (r , _) with of-one s _ r
  ... | refl , refl = refl , tt

  pc1 : ∀ m k (h : Den ⊤) (h′ : Den (IE B)) s {y a} → enter (ev m (piece {B = B} k 1) (h′ ∷ h ∷ ρ)) s y (out a) → enter h′ s y (out a)
  pc1 nothing  lanePart  h h′ s r = r
  pc1 nothing  burstPart h h′ s r = r
  pc1 (just _) lanePart  h h′ s r = r
  pc1 (just _) burstPart h h′ s r = r

  pc2 : ∀ m (h : Den ⊤) (h′ : Den (IE B)) s {y a} → enter (ev m (piece {B = B} burstPart 2) (h′ ∷ h ∷ ρ)) s y (out a) → ⊥
  pc2 nothing  h h′ s (() , _)
  pc2 (just _) h h′ s (() , _)

  sh-b : ∀ m (h : Den ⊤) p {y a} → enter (ev m (Sh burstPart) (h ∷ ρ)) p y (out a) → ⊥
  sh-b m h p r with bounded-out 1 (λ c → ev m (laneSrc ρ′ o burstPart c) (h ∷ ρ)) (Op.of (true ∷ false ∷ [])) p (sh-at m r)
    where
      sh-at : ∀ m {y a} → enter (ev m (Sh burstPart) (h ∷ ρ)) p y (out a)
            → enter (Op.flatMap (mergeᶠ (just 1)) (λ c → ev m (laneSrc ρ′ o burstPart c) (h ∷ ρ)) (Op.of (true ∷ false ∷ []))) p y (out a)
      sh-at nothing  r = r
      sh-at (just _) r = r
  ... | _ , _ , _ , _ , (at-out , _) , _ , (l , _) = blk m l
    where
      blk : ∀ m {s y a} → enter (ev m (laneSrc ρ′ o burstPart true) (h ∷ ρ)) s y (out a) → ⊥
      blk nothing  {s} l with each-one (λ _ → []) h s l
      ... | _ , _ , _ , ()
      blk (just _) {s} l with each-one (λ _ → []) h s l
      ... | _ , _ , _ , ()
  ... | _ , _ , _ , _ , (on-out at-out , _) , _ , (l , _) = emp m l
    where
      emp : ∀ m {s y a} → enter (ev m (laneSrc ρ′ o burstPart false) (h ∷ ρ)) s y (out a) → ⊥
      emp nothing  (() , _)
      emp (just _) (() , _)
  ... | _ , _ , _ , _ , (on-out (on-out ()) , _) , _ , _

  pc0-b : ∀ m (h : Den ⊤) (h′ : Den (IE B)) s {y n} → enter (ev m (piece {B = B} burstPart 0) (h′ ∷ h ∷ ρ)) s y (out (instEmit (mark laneStart) n)) → ⊥
  pc0-b nothing  h h′ s (r , _) with of-one s _ r
  ... | _ , ()
  pc0-b (just _) h h′ s (r , _) with of-one s _ r
  ... | _ , ()

  pc2-l : ∀ m (h : Den ⊤) (h′ : Den (IE B)) s {y n} → enter (ev m (piece {B = B} lanePart 2) (h′ ∷ h ∷ ρ)) s y (out (instEmit (mark laneStart) n)) → ⊥
  pc2-l nothing  h h′ s (r , _) with of-one s _ r
  ... | _ , ()
  pc2-l (just _) h h′ s (r , _) with of-one s _ r
  ... | _ , ()

  pc0-rows : ∀ m k (h : Den ⊤) (h′ : Den (IE B)) s {y e} → enter (ev m (piece {B = B} k 0) (h′ ∷ h ∷ ρ)) s y e → y ≡ s ⊕ [ ix 0 ] ⊎ y ≡ s ⊕ [ last ]
  pc0-rows nothing  lanePart  h h′ s (r , _) = one-rows s _ r
  pc0-rows nothing  burstPart h h′ s (r , _) = one-rows s _ r
  pc0-rows (just _) lanePart  h h′ s (r , _) = one-rows s _ r
  pc0-rows (just _) burstPart h h′ s (r , _) = one-rows s _ r

  pc0-ls : ∀ m (h : Den ⊤) (h′ : Den (IE B)) s {y a} → enter (ev m (piece {B = B} lanePart 0) (h′ ∷ h ∷ ρ)) s y (out a) → a ≡ marked laneStart
  pc0-ls nothing  h h′ s (r , _) = proj₂ (of-one s _ r)
  pc0-ls (just _) h h′ s (r , _) = proj₂ (of-one s _ r)

  pc0-be : ∀ m (h : Den ⊤) (h′ : Den (IE B)) s {y a} → enter (ev m (piece {B = B} burstPart 0) (h′ ∷ h ∷ ρ)) s y (out a) → a ≡ marked burstEnd
  pc0-be nothing  h h′ s (r , _) = proj₂ (of-one s _ r)
  pc0-be (just _) h h′ s (r , _) = proj₂ (of-one s _ r)

  sh-past : ∀ m k (h : Den ⊤) p {y e} → enter (ev m (Sh k) (h ∷ ρ)) p y e → p ≺ y
  sh-past nothing  k h p (r , _) = join-past {p = p} (of-after p (true ∷ false ∷ [])) (λ _ → bd-lane-past) (λ ()) r
  sh-past (just _) k h p (r , _) = join-past {p = p} (of-after p (true ∷ false ∷ [])) (λ _ → bd-lane-past) (λ ()) r

  pieces : Maybe ℕ → LanePieces B
  LanePieces.SH       (pieces m) = λ k h → ev m (Sh k) (h ∷ ρ)
  LanePieces.PC       (pieces m) = λ k j h h′ → ev m (piece k j) (h′ ∷ h ∷ ρ)
  LanePieces.pc0      (pieces m) = pc0 m
  LanePieces.pc0-at   (pieces m) = pc0-at m
  LanePieces.pc1      (pieces m) = pc1 m
  LanePieces.pc2      (pieces m) = pc2 m
  LanePieces.sh-b     (pieces m) = sh-b m
  LanePieces.pc0-b    (pieces m) = pc0-b m
  LanePieces.pc2-l    (pieces m) = pc2-l m
  LanePieces.pc0-rows (pieces m) = pc0-rows m
  LanePieces.pc0-ls   (pieces m) = pc0-ls m
  LanePieces.pc0-be   (pieces m) = pc0-be m
  LanePieces.sh-past  (pieces m) = sh-past m

  module C (m : Maybe ℕ) = Core (pieces m)

  -- The elaborated lane IS the core's, paid once: each reading below
  -- moves along it, rather than re-converting its whole denotation.
  -- The lanes' merge, as elaborated.
  MMo : Obs Timeline Θ (IE B)
  MMo = flatMap (mergeᶠ nothing) (λ k → shareˢ (laneSrc ρ′ o k) (counted (framed k))) (of (lanePart ∷ burstPart ∷ []))

  -- The blocker's hot, as the elaboration builds it, is the core's.
  h₁-eq : ∀ m P → hot (Proper (enter (ev m empty ρ) (P ⊕ [ ix 1 ]))) ≡ C.H₁ m P
  h₁-eq nothing  P = refl
  h₁-eq (just _) P = refl

  sv-eq : ∀ m → (λ k → ev m (shareˢ (laneSrc ρ′ o k) (counted (framed k))) ρ) ≡ C.Sv m
  sv-eq nothing  = refl
  sv-eq (just _) = refl

  mm-eq : ∀ m → ev m MMo ρ ≡ C.MM m
  mm-eq m = trans (ev-fm m (mergeᶠ nothing) (λ k → shareˢ (laneSrc ρ′ o k) (counted (framed k))) (of (lanePart ∷ burstPart ∷ [])) ρ)
                  (cong₂ (Op.flatMap (mergeᶠ nothing)) (sv-eq m) (ev-of m (lanePart ∷ burstPart ∷ []) ρ))

  lane-eq : ∀ m → ev m (laneˢ (laneSrc ρ′ o)) ρ ≡ C.LaneD m
  lane-eq m = trans (ev-tw m true undone MMo ρ) (cong (Op.takeWhile true undone) (mm-eq m))

  -- A LANE'S `laneDone` FOLLOWS ITS OWN `laneStart`, both past its
  -- subscription.
  lane-starts : ∀ m s {y k n} → enter (ev m (laneˢ (laneSrc ρ′ o)) ρ) s y (out (instEmit (mark (laneDone k)) n))
              → Σ Pos λ y₀ → enter (ev m (laneˢ (laneSrc ρ′ o)) ρ) s y₀ (out (marked laneStart)) × s ≺ y₀ × y₀ ≺ y
  lane-starts m s {y} {k} {n} r = subst (λ d → Σ Pos λ y₀ → enter d s y₀ (out (marked laneStart)) × s ≺ y₀ × y₀ ≺ y) (sym (lane-eq m))
    (C.core m s (subst (λ d → enter d s y (out (instEmit (mark (laneDone k)) n))) (lane-eq m) r) tt)

  -- A LANE'S UNDONE ROW, NO PIECE'S MARK, FOLLOWS ITS OWN `laneStart`,
  -- both past its subscription.
  plain-starts : ∀ m s {y a} → enter (ev m (laneˢ (laneSrc ρ′ o)) ρ) s y (out a)
               → T (undone a) → (a ≡ marked laneStart → ⊥) → (a ≡ marked burstEnd → ⊥)
               → Σ Pos λ y₀ → enter (ev m (laneˢ (laneSrc ρ′ o)) ρ) s y₀ (out (marked laneStart)) × s ≺ y₀ × y₀ ≺ y
  plain-starts m s {y} {a} r u nl nb = subst (λ d → Σ Pos λ y₀ → enter d s y₀ (out (marked laneStart)) × s ≺ y₀ × y₀ ≺ y) (sym (lane-eq m))
    (C.core-plain m s (subst (λ d → enter d s y (out a)) (lane-eq m) r) u nl nb)

  -- A LANE SHOWS `laneStart` AT ONE PLACE, when its lane part's share shows
  -- none.
  lane-start-at : ∀ m s → (∀ {y n} → enter (ev m (Sh lanePart) (hot (Proper (enter (ev m empty ρ) (laneAt s ⊕ [ ix 1 ]))) ∷ ρ)) ((laneAt s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) y (out (instEmit (mark laneStart) n)) → ⊥)
                → ∀ {y n} → enter (ev m (laneˢ (laneSrc ρ′ o)) ρ) s y (out (instEmit (mark laneStart) n)) → y ≡ C.startAt m s
  lane-start-at nothing  s hn {y} {n} r = C.start-at nothing s hn (subst (λ d → enter d s y (out (instEmit (mark laneStart) n))) (lane-eq nothing) r)
  lane-start-at (just k) s hn {y} {n} r = C.start-at (just k) s hn (subst (λ d → enter d s y (out (instEmit (mark laneStart) n))) (lane-eq (just k)) r)

  -- A LANE SHOWS ITS `laneStart`, below its subscription's first child.
  lane-start-row : ∀ m s → enter (ev m (laneˢ (laneSrc ρ′ o)) ρ) s (C.startAt m s) (out (marked laneStart)) × Under (s ⊕ [ ix 0 ]) (C.startAt m s)
  lane-start-row m s = subst (λ d → enter d s (C.startAt m s) (out (marked laneStart)) × Under (s ⊕ [ ix 0 ]) (C.startAt m s)) (sym (lane-eq m)) (C.start-row m s)
