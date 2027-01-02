{-# OPTIONS --safe --guardedness #-}

-- THE LIVE RUN'S LEAVES AND THE TAPES THEY READ AS.  What holds of each
-- tape of a run read holds of each leaf seen, where it is; and what the
-- live run is asked — who goes next of the scripts, which end is told
-- next — is what the pure machine is asked of the run read (`viewed-as`,
-- `ends-as`).
open import operation.driver.Scripted using (Memory; module Scripted)

module adequacy.Lived.Reads (V : Memory) (R : Set) where

open import Data.Bool using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
open import Data.List.Relation.Unary.All using (All; []; _∷_; tabulate) renaming (map to all-map; lookup to all-look)
import Data.List.Relation.Unary.All.Properties as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing) renaming (map to mapᴹ)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; ≢-sym)
open import Relation.Nullary using (yes; no)

open import denotation.Events using (Timeline)
open import denotation.Position using (Pos; Instant; instant; _≟ⁱ_; _<ⁱ_)
open import denotation.Simultaneity using (reflⁱ)
open import operation.Key using (Key; _<ᴷ_; clash; ≮ᴷ-trans) renaming (at to atᴷ)
open import operation.Live using (Leaf; made; told)
open import operation.driver.Pure using (Tape; over; due; peek; module Machine)
import operation.Leaves as Leaves
import operation.Live as Live
import operation.Observable as O
import operation.Reread as Reread
import operation.Searches as Searches
open import adequacy.Found using (found-least)
open import adequacy.Least using (KeyIn; seek-none)
open import adequacy.Pushed.Owed using (each-owed)
open import adequacy.Pushed.Search using (agree-by)
open import adequacy.Pushed.Tapes using (at-all; key-at; ready-tape)
open import adequacy.Lived.Sane V R using (Apart; ref; Place; places; everyK; seen; Ended)
open import adequacy.Lived.Turn V R using (K)
open import adequacy.Lived.Word using (Ahead; ahead-past; Told; told-due)

open Memory V using (Mem)
open Scripted V R using (Made; view; viewed; module Liveᴹ)
open Scripted.Live V R using (module Ends)
open Liveᴹ using (Conf; ⟨_,_,_,_⟩; Ctx; St; plug; absorbed; subscribing; rising)
import operation.Places as Places
open Places Timeline (Leaf Made) using (before; after; around)
private
  module T = Places Timeline Tape

------------------------------------------------------------------------
-- A run's leaves, seen

tapes : Mem → (x : Place) → T.Place
tapes m (π , A , l) = π , A , view m l

-- The tree of a run read, and what it starts.
tree-as : ∀ m (k : Conf R) → T.everyK (K m k) ≡ map (tapes m) (everyK k)
tree-as m ⟨ c , s , _ , _ ⟩ = trans (cong (T.places []) (Leaves.Steady.plug-is Timeline (λ {A} → view m {A}) c s)) (Reread.places-read Timeline (λ {A} → view m {A}) [] (plug c s))

module _ {m} (k : Conf R) where
  see : {T : ∀ {A} → Tape A → Set} → at-all (K m k) T → All (λ x → T (seen m x)) (everyK k)
  see {T} h = All.map⁻ (subst (All (λ (_ , _ , l) → T l)) (tree-as m k) h)

  unsee : {T : ∀ {A} → Tape A → Set} → All (λ x → T (seen m x)) (everyK k) → at-all (K m k) T
  unsee {T} h = subst (All (λ (_ , _ , l) → T l)) (sym (tree-as m k)) (All.map⁺ h)

  tape-in : ∀ {x} → x ∈ everyK k → tapes m x ∈ T.everyK (K m k)
  tape-in i = subst (_ ∈_) (sym (tree-as m k)) (∈-map⁺ (tapes m) i)

  -- The leaf that goes next.
  next-in : ∀ {π κ} → Machine.ready (K m k) ≡ just (π , κ) → Σ Place λ x → x ∈ everyK k × proj₁ x ≡ π × due (seen m x) ≡ just κ
  next-in e with ready-tape (K m k) e
  ... | _ , _ , i , d with ∈-map⁻ (tapes m) (subst (_ ∈_) (tree-as m k) i)
  ...   | x , j , refl = x , j , refl , d

  viewed-as : Machine.ready (viewed m k) ≡ Machine.ready (K m k)
  viewed-as = by k
    where
      at : ∀ t (md : Machine.Mode R) p → Machine.Conf R
      at t md p = Machine.⟨ Machine.top , t , md , p ⟩
      by : ∀ k → Machine.ready (viewed m k) ≡ Machine.ready (K m k)
      by ⟨ c , s , _ , p ⟩ with Machine.search Machine.top (Machine.plug (Leaves.Read.ctx Timeline (λ {A} → view m {A}) c) (Leaves.Read.st Timeline (λ {A} → view m {A}) s))
                            | Machine.search Machine.top (Leaves.Read.st Timeline (λ {A} → view m {A}) (plug c s))
                            | cong (Machine.search Machine.top) (Leaves.Steady.plug-is Timeline (λ {A} → view m {A}) c s)
      ... | just (Machine.found _ Machine.leafM _)   | _ | refl = refl
      ... | just (Machine.found _ Machine.ofM _)     | _ | refl = refl
      ... | just (Machine.found _ Machine.attM _)    | _ | refl = refl
      ... | just (Machine.found _ Machine.bodyM _)   | _ | refl = refl
      ... | just (Machine.found _ Machine.srcAttM _) | _ | refl = refl
      ... | just (Machine.found _ Machine.owedM _)   | _ | refl = refl
      ... | just (Machine.found _ Machine.cpM _)     | _ | refl = refl
      ... | just (Machine.found _ Machine.cutM _)    | _ | refl = refl
      ... | just (Machine.found _ Machine.joinM _)   | _ | refl = refl
      ... | nothing                                  | _ | refl = refl

-- Two memories whose leaves are seen alike read the run alike.
K-as : ∀ {m m′} (k : Conf R) → All (λ x → seen m x ≡ seen m′ x) (everyK k) → K m k ≡ K m′ k
K-as {m} {m′} ⟨ c , s , md , p ⟩ h with subst (All _) (around c s) h
... | h′ with All.++⁻ˡ (before c) h′ | All.++⁻ʳ (before c) h′
...   | hb | hs with Reread.ctx-again Timeline (λ {A} → view m {A}) (λ {A} → view m′ {A}) c hb (All.++⁻ʳ (places (Liveᴹ.dirs c) s) hs)
                   | Reread.st-again Timeline (λ {A} → view m {A}) (λ {A} → view m′ {A}) {π = Liveᴹ.dirs c} s (All.++⁻ˡ (places (Liveᴹ.dirs c) s) hs)
...     | e | e′ rewrite e | e′ = refl

-- Every other leaf's cell is another than one's.
apart-out : ∀ B {z A} → AllPairs Apart (map ref (B ++ z ∷ A)) → All (λ y → Apart (ref z) (ref y)) (B ++ A)
apart-out []      (h ∷ _)  = All.map⁻ h
apart-out (b ∷ B) {z} {A} (h ∷ hs) = flip (ref b) (ref z) (all-look (All.map⁻ {xs = B ++ z ∷ A} h) (mid B)) ∷ apart-out B hs
  where
    mid : ∀ B → z ∈ B ++ z ∷ A
    mid []      = here refl
    mid (_ ∷ B) = there (mid B)
    flip : ∀ a b → Apart a b → Apart b a
    flip (just _) (just _) h = ≢-sym h
    flip (just _) nothing  h = tt
    flip nothing  (just _) h = tt
    flip nothing  nothing  h = tt

------------------------------------------------------------------------
-- Which end is told next

private
  -- A leaf seen with no script of a cold's.
  toldᵗ : ∀ {A} → Leaf Made A → Tape A
  toldᵗ (made _) = over
  toldᵗ (told t) = t

  module L₀ where
    open Searches.Alike Timeline {Leaf Made} {Tape} (λ {A} → toldᵗ {A}) Live.due Live.peek due peek public
    open Leaves.Steady Timeline {Leaf Made} {Tape} (λ {A} → toldᵗ {A}) public using (conf; ctx; st; plug-is)

  heard₀ : ∀ (k : Conf R) → L₀.Heard k
  heard₀ ⟨ c , s , _ , _ ⟩ = tabulate λ { {_ , _ , made _} _ → refl , λ () ; {_ , _ , told _} _ → refl , λ _ → refl }

  tree₀ : ∀ (k : Conf R) → T.everyK (L₀.conf k) ≡ map (λ (π , A , l) → π , A , toldᵗ l) (everyK k)
  tree₀ ⟨ c , s , _ , _ ⟩ = trans (cong (T.places []) (L₀.plug-is c s)) (Reread.places-read Timeline (λ {A} → toldᵗ {A}) [] (plug c s))

-- Every end told, none is next.
ends-none : ∀ (k : Conf R) → All Ended (everyK k) → Ends.ready k ≡ nothing
ends-none k h = trans (sym (L₀.ready-is k (heard₀ k))) (by (Machine.ready (L₀.conf k)) refl)
  where
    by : ∀ x → Machine.ready (L₀.conf k) ≡ x → x ≡ nothing
    by nothing        e = refl
    by (just (π , κ)) e with ready-tape (L₀.conf k) e
    ... | _ , _ , i , d with ∈-map⁻ _ (subst (_ ∈_) (tree₀ k) i)
    ...   | (_ , _ , made _) , j , refl with d
    ...     | ()
    by (just (π , κ)) e | _ , _ , i , d | (_ , _ , told _) , j , refl rewrite all-look h j with d
    ...     | ()

module _ (I : Instant) where
  private
    -- A tape due in the instant, and no other.
    here? : Maybe Key → Maybe Key
    here? (just (atᴷ y)) with instant y ≟ⁱ I
    ... | yes _ = just (atᴷ y)
    ... | no  _ = nothing
    here? _ = nothing

    dueᴵ : ∀ {A} → Tape A → Maybe Key
    dueᴵ t = here? (due t)

    here-at : ∀ y → instant y ≡ I → here? (just (atᴷ y)) ≡ just (atᴷ y)
    here-at y e with instant y ≟ⁱ I
    ... | yes _ = refl
    ... | no n  = ⊥-elim (n e)

    no-at : ∀ y → (instant y ≡ I → ⊥) → here? (just (atᴷ y)) ≡ nothing
    no-at y n with instant y ≟ⁱ I
    ... | yes e = ⊥-elim (n e)
    ... | no  _ = refl

  -- What a leaf seen within the instant says: a cold's is ahead, and an
  -- end's is the instant's.
  Within : Mem → Place → Set
  Within m (_ , _ , made r) = Ahead I (view m (made r))
  Within m (_ , _ , told t) = Told I t

  module _ {m : Mem} where
    private
      module L₁ where
        open Searches.Alike Timeline {Leaf Made} {Tape} (λ {A} → view m {A}) Live.due Live.peek dueᴵ peek public
      module Eᴵ = O.Engine Timeline Tape dueᴵ peek

      due-told : ∀ {A} {t : Tape A} → Told I t → dueᴵ t ≡ due t
      due-told {t = t} h with told-due h
      ... | inj₁ refl                  = refl
      ... | inj₂ (y , d , e) rewrite d = here-at y e

      due-made : ∀ {A} {t : Tape A} → Ahead I t → dueᴵ t ≡ nothing
      due-made {t = t} h = by (due t) refl
        where
          by : ∀ x → due t ≡ x → here? x ≡ nothing
          by nothing  d = refl
          by (just _) d with h d
          ... | J , refl , lt = no-at _ λ { refl → clash lt (irr J) }
            where
              irr : ∀ J → J <ⁱ J ≡ false
              irr J rewrite reflⁱ J = refl

      heard₁ : ∀ (k : Conf R) → All (Within m) (everyK k) → L₁.Heard k
      heard₁ ⟨ c , s , _ , _ ⟩ h = all-map hear h
        where
          hear : ∀ {x} → Within m x → L₁.Hears x
          hear {_ , _ , made r} w = due-made {t = view m (made r)} w , λ ()
          hear {_ , _ , told t} w = due-told w , λ _ → refl

      -- With what one search finds the other finding too, the same leaf is
      -- next.
      readies : ∀ k {fo} → Eᴵ.search Machine.top (Machine.plug (Machine.Conf.ctx k) (Machine.Conf.foc k)) ≡ just fo → Machine.search Machine.top (Machine.plug (Machine.Conf.ctx k) (Machine.Conf.foc k)) ≡ just fo
              → Eᴵ.ready k ≡ Machine.ready {R = R} k
      readies Machine.⟨ c , s , _ , _ ⟩ {fo} e e′ rewrite e | e′ with fo
      ... | Machine.found _ Machine.leafM _   = refl
      ... | Machine.found _ Machine.ofM _     = refl
      ... | Machine.found _ Machine.attM _    = refl
      ... | Machine.found _ Machine.bodyM _   = refl
      ... | Machine.found _ Machine.srcAttM _ = refl
      ... | Machine.found _ Machine.owedM _   = refl
      ... | Machine.found _ Machine.cpM _     = refl
      ... | Machine.found _ Machine.cutM _    = refl
      ... | Machine.found _ Machine.joinM _   = refl

    -- While an end is owed, the next told is the next of all.
    ends-as : ∀ (k : Conf R) {π A t κ} → All (Within m) (everyK k) → (π , A , told t) ∈ everyK k → due t ≡ just κ → Ends.ready k ≡ Machine.ready (K m k)
    ends-as k@(⟨ c , s , _ , _ ⟩) {t = t} {κ} h i d = trans (sym (L₁.ready-is k (heard₁ k h))) (by (Ends.search Liveᴹ.top (plug c s)) refl)
      where
        t₀ = Machine.plug (L₀.ctx c) (L₀.st s)
        t₁ = Machine.plug (Machine.Conf.ctx (K m k)) (Machine.Conf.foc (K m k))

        in₀ : KeyIn t₀ κ
        in₀ = key-at {t = t₀} (subst (_ ∈_) (sym (tree₀ k)) (∈-map⁺ (λ (π , A , l) → π , A , toldᵗ l) i)) d

        empty : ∀ x → Machine.seek Machine.top t₀ ≡ x → mapᴹ proj₁ (Machine.seek Machine.top t₀) ≡ nothing → ⊥
        empty nothing  e _ = seek-none Machine.top t₀ e in₀
        empty (just _) e f rewrite e with f
        ... | ()

        by : ∀ x → Ends.search Liveᴹ.top (plug c s) ≡ x → Eᴵ.ready (K m k) ≡ Machine.ready (K m k)
        by nothing e = ⊥-elim (empty _ refl (trans (L₀.search-is c s (heard₀ k)) (cong (mapᴹ L₀.seen) e)))
        by (just (Liveᴹ.found f mk κ₁)) e = readies (K m k) found₁ (agree-by dueᴵ peek t₁ (each-owed [] t₁ (unsee k (all-map far h))) found₁)
          where
            found₁ = trans (L₁.search-is c s (heard₁ k h)) (cong (mapᴹ L₁.seen) e)
            -- It is no later than the end owed.
            first : κ <ᴷ κ₁ ≡ false
            first = proj₂ (found-least {t = t₀} (trans (L₀.search-is c s (heard₀ k)) (cong (mapᴹ L₀.seen) e))) in₀

            later : ∀ {κ′} → κ <ᴷ κ′ ≡ true → κ₁ <ᴷ κ′ ≡ true
            later {κ′} lt with κ₁ <ᴷ κ′ in e′
            ... | true  = refl
            ... | false = ⊥-elim (clash lt (≮ᴷ-trans κ κ₁ κ′ first e′))

            far : ∀ {x} → Within m x → (dueᴵ (seen m x) ≡ nothing × (∀ {κ′} → due (seen m x) ≡ just κ′ → κ₁ <ᴷ κ′ ≡ true)) ⊎ due (seen m x) ≡ dueᴵ (seen m x)
            far {_ , _ , told t′} w = inj₂ (sym (due-told w))
            far {_ , _ , made r}  w = inj₁ (due-made w , λ d′ → later (ahead w d′))
              where
                ahead : Ahead I (view m (made r)) → ∀ {κ′} → due (view m (made r)) ≡ just κ′ → κ <ᴷ κ′ ≡ true
                ahead w d′ = past (told-due (all-look h i)) d
                  where
                    past : t ≡ over ⊎ (Σ Pos λ y → due t ≡ just (atᴷ y) × instant y ≡ I) → due t ≡ just κ → κ <ᴷ _ ≡ true
                    past (inj₁ refl)          ()
                    past (inj₂ (y , dy , ey)) d with trans (sym d) dy
                    ... | refl = ahead-past {t = view m (made r)} y w d′ ey
