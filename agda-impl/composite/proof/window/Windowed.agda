{-# OPTIONS --safe --guardedness #-}

-- A SOURCE CUT INTO WINDOWS, AND MERGED AGAIN.  Each opening starts a
-- reader of the source, over at the next shutting; so each item is shown
-- by one reader, that of the opening it lies in, and by no other.
module composite.proof.window.Windowed where

open import Data.Bool using (true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Tree using (of; takeWhile; connect; connected; mergeᶠ; flatMap)
open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import denotation.Position using (Pos; Path; ix; sub; last; root; tick; _⊕_)
open import denotation.Events using (ofᴱ)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; InE; at-out; on-out; at-end; Few; enter; ⟦_⟧; _≺_; _≼_;
  module Joining; module Connecting; module TakeWhile)
open import denotation.Laws.Modulus using (≼-or-≻; ≼-split; ≼-trans; ≺→≼; ≺-irrefl; ≺-absurd; ≺-trans; ≺-≼-≺; ≼-refl; ≺-ext)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Worlds using (Lawful; _⊑_; ⊑-≼; ⊑-trans; ⊑-snoc⁺)
open import denotation.Laws.Worlds.Leaves using (of-reach)
open import denotation.Read using (Run; []; _∷_; Visible)
open import sobs.proof.common.Layers using (inv-at; seen-at; run-row; run-past-end; laneRows; eachRows; module EachLayer)
open import library.Stamps using (Met; values; Ends)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.proof.common.Heard using (module Each; one-val)
open import composite.proof.common.Merged using (module Joined; whole; reached; few-part; few-visible) renaming (val-end to before-end)
open import composite.implementation.Operators using (Pane; item; shut; open′; opens; unshut; inPane; spread; filter)
open import composite.proof.window.Paned using (Paned; Clear; opener; between)
open import composite.proof.common.Layout using (onto; spread-laid)
open import composite.proof.common.Reading using (closed; Match; read-off; Read; []; keep; drop; at-root; module Elsewhere; ⊑-tick)
open import composite.proof.Runs using (timed)
open import composite.proof.common.Shared using (module Shared; module Ear)
open import composite.proof.common.Shifted using (Moved; delayed; under)
open import composite.proof.common.Strewn using (Strewn; strewn-merge; strewn-on; strewnˡ; strewnʳ; deeper; longer)
open import composite.proof.common.Transfer using (module Shift)

open TakeWhile using (TakeT; pass; fail; stop; step; tend; left)

module _ {A : Set} (s : Unbatched [] (Pane A)) (paned : ∀ {rs} → Met (events s) rs → Paned false (values rs)) where

  -- A window, the openings, and every window merged.
  pane : Unbatched (Pane A ∷ []) A
  pane = spread inPane (takeWhile false unshut (connected (here refl)))

  openings : Unbatched (Pane A ∷ []) (Pane A)
  openings = filter opens (connected (here refl))

  windows : Unbatched (Pane A ∷ []) A
  windows = flatMap (mergeᶠ nothing) (λ _ → pane) openings

  -- The items alone.
  items : Unbatched [] A
  items = spread inPane s

  private
    open Shared s windows
    module Op = Each s windows (λ a → if opens a then a ∷ [] else []) okP
    module W = Joined {ρ = ρ} good (λ _ → plain pane) (plain openings) okP
    module I = EachLayer inPane (⟦ plain s ⟧ []ᴬ) root (inv-at (plain s))

    -- Where the window of the opening at `o` is made, and subscribed.
    door seat : Pos → Pos
    door o = ((o ⊕ [ sub P ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]
    seat o = door o ⊕ [ ix 1 ]

    in-door : ∀ o → o ⊑ door o
    in-door o = ⊑-trans {o} (⊑-snoc⁺ o) (⊑-trans {o ⊕ [ sub P ]} (⊑-snoc⁺ (o ⊕ [ sub P ])) (⊑-snoc⁺ ((o ⊕ [ sub P ]) ⊕ [ ix 1 ])))
    in-seat : ∀ o → o ⊑ seat o
    in-seat o = ⊑-trans {o} (in-door o) (⊑-snoc⁺ (door o))

    -- Where it shows the item at `r`.
    spot : Pos → Pos → Pos
    spot o r = ((r ⊕ [ sub (seat o) ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

    in-spot : ∀ o r → r ⊑ spot o r
    in-spot o r = ⊑-trans {r} (⊑-snoc⁺ r) (⊑-trans {r ⊕ [ sub (seat o) ]} (⊑-snoc⁺ (r ⊕ [ sub (seat o) ])) (⊑-snoc⁺ ((r ⊕ [ sub (seat o) ]) ⊕ [ ix 1 ])))

    past-P : ∀ {q e} → H q e → P ≺ q
    past-P {q} h = ≺-trans {P} {R} {q} tt (from-R h)

    past-seat : ∀ {o r e e′} → H o e → H r e′ → o ≺ r → seat o ≺ r
    past-seat {o} {r} h h′ lt = go (in-seat o)
      where
        go : ∀ {z} → o ⊑ z → z ≺ r
        go (ys , refl) = past-under (proj₁ h) (proj₁ h′) lt ys

    ----------------------------------------------------------------------
    -- The openings read

    opened : ∀ {q x} → W.o q (out x) → Σ Pos λ o → H o (out open′) × q ≡ door o × x ≡ open′
    opened x = go (Op.value-of x)
      where
        is-open : ∀ (e : Pane A) → opens e ≡ true → e ≡ open′
        is-open open′    _ = refl
        is-open (item _) ()
        is-open shut     ()

        go : ∀ {q x} → (Σ Pos λ o → Σ (Pane A) λ a → H o (out a) × P ≺ o × InE (ofᴱ (Op.seat o) 0 (if opens a then a ∷ [] else [])) q (out x)) → Σ Pos λ o → H o (out open′) × q ≡ door o × x ≡ open′
        go (o , a , h , _ , i) with one-val (opens a) i
        ... | eq , val , refl = o , subst (λ a → H o (out a)) (is-open a eq) h , refl , trans val (is-open a eq)

    opened-at : ∀ {o v} → Few W.o v → door o ≼ v → H o (out open′) → W.o (door o) (out open′)
    opened-at fe le h = Op.value-to fe le h (past-P h) at-out

    ----------------------------------------------------------------------
    -- A window read

    module Win {o : Pos} (x : W.o (door o) (out open′)) (h : H o (out open′)) where
      okw = W.ok-lane x
      open Ear law few-src (seat o) public
      module V = Joined {ρ = ρ} good (λ a → plain (of (inPane a))) (plain (takeWhile false unshut (connected (here refl)))) okw

      -- Its rows lie at finitely many places about each of the source's.
      fs : List Pos
      fs = [ seat o ⊕ [ last ] ] ++ [ (seat o ⊕ [ last ]) ⊕ [ last ] ]
      ps : List Path
      ps = [ [ sub (seat o) ] ] ++ [ sub (seat o) ∷ [ last ] ]

      strewn-take : ∀ {k e} → TakeT false unshut Hears k e → Strewn Sources fs ps k
      strewn-take x = go x
        where
          at-row : ∀ {k e} → Hears k e → Strewn Sources fs ps k
          at-row y = strewnˡ (hears-strewn (λ (x , _) → _ , x) y)

          go : ∀ {k e} → TakeT false unshut Hears k e → Strewn Sources fs ps k
          go (pass y _ _)    = at-row y
          go (fail _ _ _ ())
          go (stop y _ _)    = strewnʳ {f = [ seat o ⊕ [ last ] ]} {p = [ [ sub (seat o) ] ]} (strewn-on [ last ] (hears-strewn (λ (x , _) → _ , x) y))
          go (step y _)      = at-row y
          go (tend y _)      = at-row y
          go (left y _ _)    = at-row y

      -- What it shows is an item with nothing shut since the opening.
      shows-item : ∀ {k a} → V.JoinT k (out a) → Σ Pos λ r → H r (out (item a)) × seat o ≺ r × Clear H o r × k ≡ spot o r
      shows-item (Joining.run () _)
      shows-item (Joining.lane (y , _) _ ((l , _) , _) _ _) = go y l
        where
          go : ∀ {q pa k a} → TakeT false unshut Hears q (out pa) → InE (ofᴱ (q ⊕ [ ix 1 ]) 0 (inPane pa)) k (out a) → Σ Pos λ r → H r (out (item a)) × seat o ≺ r × Clear H o r × k ≡ spot o r
          go (fail _ _ _ ())
          go (pass y _ nf) l = by (heard-of y) nf l
            where
              by : ∀ {q pa k a} → (Σ Pos λ r → H r (out pa) × seat o ≺ r × q ≡ r ⊕ [ sub (seat o) ]) → (TakeWhile.Failed false unshut Hears q → ⊥)
                 → InE (ofᴱ (q ⊕ [ ix 1 ]) 0 (inPane pa)) k (out a) → Σ Pos λ r → H r (out (item a)) × seat o ≺ r × Clear H o r × k ≡ spot o r
              by {pa = item _} (r , hr , lt , refl) nf at-out = r , hr , lt , clear , refl
                where
                  clear : Clear H o r
                  clear {z} hz oz zr = nf (z ⊕ [ sub (seat o) ] , shut , hears hz tt (past-seat h hz oz) , tt ,
                    ≺-≼-≺ {z ⊕ [ sub (seat o) ]} {r} {r ⊕ [ sub (seat o) ]} (past-under (proj₁ hz) (proj₁ hr) zr _) (⊑-≼ {r} (⊑-snoc⁺ r)))
              by {pa = item _} _ _ (on-out ())
              by {pa = shut} _ _ ()
              by {pa = open′} _ _ ()

      -- And every such item is shown.
      item-shown : ∀ {r a} → H r (out (item a)) → seat o ≺ r → Clear H o r → V.JoinT (spot o r) (out a)
      item-shown {r} {a} hr lt clear = V.J.lane y tt (V.past y (at-out , of-reach ((r ⊕ [ sub (seat o) ]) ⊕ [ ix 1 ]) 0 (a ∷ []) {e = out a})) (λ ()) tt
        where
          not-failed : TakeWhile.Failed false unshut Hears (r ⊕ [ sub (seat o) ]) → ⊥
          not-failed (q , item _ , _ , () , _)
          not-failed (q , open′ , _ , () , _)
          not-failed (q , shut , z , _ , zr) = go (heard-of z) zr
            where
              go : ∀ {q} → (Σ Pos λ z → H z (out shut) × seat o ≺ z × q ≡ z ⊕ [ sub (seat o) ]) → q ≺ (r ⊕ [ sub (seat o) ]) → ⊥
              go (z , hz , lt , refl) zr = by (apart hz hr (⊑-snoc⁺ z) (⊑-snoc⁺ r) zr)
                where
                  by : z ≺ r ⊎ z ≡ r → ⊥
                  by (inj₁ zr)   = clear hz (≺-trans {o} {seat o} {z} (above o) lt) zr
                    where
                      above : ∀ o → o ≺ seat o
                      above o = ≺-≼-≺ {o} {o ⊕ [ sub P ]} {seat o} (≺-ext o []) (⊑-≼ {o ⊕ [ sub P ]} (⊑-trans {o ⊕ [ sub P ]} (⊑-snoc⁺ (o ⊕ [ sub P ])) (⊑-trans {(o ⊕ [ sub P ]) ⊕ [ ix 1 ]} (⊑-snoc⁺ ((o ⊕ [ sub P ]) ⊕ [ ix 1 ])) (⊑-snoc⁺ (door o)))))
                  by (inj₂ refl) with Lawful.func law hz hr
                  ... | ()

          y : V.o (r ⊕ [ sub (seat o) ]) (out (item a))
          y = reached (few-near _ _ strewn-take hr tt [ sub (seat o) ]) (≼-refl {r ⊕ [ sub (seat o) ]}) (pass (hears hr tt lt) tt not-failed)

      fs₂ : List Pos
      fs₂ = fs ++ L.map (_⊕ [ ix 0 ]) (L.map (_⊕ [ ix 1 ]) fs) ++ L.map (_⊕ [ last ]) (L.map (_⊕ [ ix 1 ]) fs)
      ps₂ : List Path
      ps₂ = ps ++ L.map (_++ [ ix 0 ]) (L.map (_++ [ ix 1 ]) ps) ++ L.map (_++ [ last ]) (L.map (_++ [ ix 1 ]) ps)

      strewn-win : ∀ {k e} → V.JoinT k e → Strewn Sources (fs₂ ++ deeper fs₂) (ps₂ ++ longer ps₂) k
      strewn-win = strewn-merge {f = V.F} {fs = fs₂} {ps = ps₂} (λ (x , _) → strewnˡ (strewn-take x)) λ x ((l , _) , _) → lane _ (strewn-take (proj₁ x)) l
        where
          lane : ∀ pa {q k e} → Strewn Sources fs ps q → InE (ofᴱ (q ⊕ [ ix 1 ]) 0 (inPane pa)) k e → Strewn Sources fs₂ ps₂ k
          lane pa {q} z l = at (few-rows pa l)
            where
              few-rows : ∀ pa {s k e} → InE (ofᴱ s 0 (inPane {A = A} pa)) k e → k ≡ s ⊕ [ ix 0 ] ⊎ k ≡ s ⊕ [ last ]
              few-rows (item _) at-out          = inj₁ refl
              few-rows (item _) (on-out at-end) = inj₂ refl
              few-rows shut     at-end          = inj₂ refl
              few-rows open′    at-end          = inj₂ refl

              at : ∀ {k} → k ≡ (q ⊕ [ ix 1 ]) ⊕ [ ix 0 ] ⊎ k ≡ (q ⊕ [ ix 1 ]) ⊕ [ last ] → Strewn Sources fs₂ ps₂ k
              at (inj₁ refl) = strewnʳ {f = fs} {p = ps} (strewnˡ (strewn-on [ ix 0 ] (strewn-on [ ix 1 ] z)))
              at (inj₂ refl) = strewnʳ {f = fs} {p = ps} (strewnʳ {f = L.map (_⊕ [ ix 0 ]) (L.map (_⊕ [ ix 1 ]) fs)} {p = L.map (_++ [ ix 0 ]) (L.map (_++ [ ix 1 ]) ps)} (strewn-on [ last ] (strewn-on [ ix 1 ] z)))

    ----------------------------------------------------------------------
    -- What is shown, and by which window

    record Lies (k r : Pos) (a : A) : Set where
      constructor lies
      field
        {o}   : Pos
        at-o  : H o (out open′)
        at-r  : H r (out (item a))
        o-r   : o ≺ r
        clear : Clear H o r
        at    : k ≡ spot o r

    before-seat : ∀ o → o ≺ seat o
    before-seat o = ≺-≼-≺ {o} {o ⊕ [ sub P ]} {seat o} (≺-ext o [])
      (⊑-≼ {o ⊕ [ sub P ]} (⊑-trans {o ⊕ [ sub P ]} (⊑-snoc⁺ (o ⊕ [ sub P ])) (⊑-trans {(o ⊕ [ sub P ]) ⊕ [ ix 1 ]} (⊑-snoc⁺ ((o ⊕ [ sub P ]) ⊕ [ ix 1 ])) (⊑-snoc⁺ (door o)))))

    lies-in : ∀ {k a} → ConnT k (out a) → Σ Pos λ r → Lies k r a
    lies-in x = go (proj₁ (of-body x tt))
      where
        go : ∀ {k a} → W.JoinT k (out a) → Σ Pos λ r → Lies k r a
        go (Joining.run () _)
        go (Joining.lane y _ (l , _) _ _) = by (opened y) y l
          where
            by : ∀ {q x k a} → (Σ Pos λ o → H o (out open′) × q ≡ door o × x ≡ open′) → W.o q (out x) → enter (⟦ plain pane ⟧ ρ) (q ⊕ [ ix 1 ]) k (out a) → Σ Pos λ r → Lies k r a
            by {k = k} {a} (o , h , refl , refl) y (l , _) = laid (Win.shows-item y h l)
              where
                laid : (Σ Pos λ r → H r (out (item a)) × seat o ≺ r × Clear H o r × k ≡ spot o r) → Σ Pos λ r → Lies k r a
                laid (r , hr , lt , clear , eq) = r , lies h hr (≺-trans {o} {seat o} {r} (before-seat o) lt) clear eq

    ----------------------------------------------------------------------
    -- The source read at the root

    S₀ : EmissionSet (Pane A)
    S₀ = events s

    down : ∀ {q e} → H q e → Visible e → Σ Pos λ q₀ → Moved root R q₀ q × S₀ q₀ e
    down (x , _) vi = Elsewhere.from-there s at-root okR x vi

    up : ∀ {q₀ e} → S₀ q₀ e → Visible e → Σ Pos λ q → Moved root R q₀ q × H q e
    up x vi = let (q , m , y) = Elsewhere.to-there s at-root okR x vi in q , m , proper y vi

    cmp : ∀ {k k′ l l′} → Moved root R k k′ → Moved root R l l′ → (k ≺ l → k′ ≺ l′) × (k′ ≺ l′ → k ≺ l)
    cmp = Shift.cmp (under root R)

    -- Each item lies in an opening, and in one.
    lies-by : ∀ {r a} → H r (out (item a)) → Σ Pos λ o → H o (out open′) × o ≺ r × Clear H o r
    lies-by {r} {a} h = go (down h tt)
      where
        go : (Σ Pos λ r₀ → Moved root R r₀ r × S₀ r₀ (out (item a))) → Σ Pos λ o → H o (out open′) × o ≺ r × Clear H o r
        go (r₀ , mr , x) = back (opener s paned x)
          where
            back : (Σ Pos λ o₀ → S₀ o₀ (out open′) × o₀ ≺ r₀ × Clear S₀ o₀ r₀) → Σ Pos λ o → H o (out open′) × o ≺ r × Clear H o r
            back (o₀ , y , lt , clear) = at (up y tt)
              where
                at : (Σ Pos λ o → Moved root R o₀ o × H o (out open′)) → Σ Pos λ o → H o (out open′) × o ≺ r × Clear H o r
                at (o , mo , ho) = o , ho , proj₁ (cmp mo mr) lt , λ hz oz zr → let (z₀ , mz , z) = down hz tt in clear z (proj₂ (cmp mo mz) oz) (proj₂ (cmp mz mr) zr)

    shut-between : ∀ {o o′} → H o (out open′) → H o′ (out open′) → o ≺ o′ → Σ Pos λ z → H z (out shut) × o ≺ z × z ≺ o′
    shut-between {o} {o′} h h′ lt = go (down h tt) (down h′ tt)
      where
        go : (Σ Pos λ o₀ → Moved root R o₀ o × S₀ o₀ (out open′)) → (Σ Pos λ o₀ → Moved root R o₀ o′ × S₀ o₀ (out open′)) → Σ Pos λ z → H z (out shut) × o ≺ z × z ≺ o′
        go (o₀ , m , x) (o₀′ , m′ , x′) = back (between s paned x x′ (proj₂ (cmp m m′) lt))
          where
            back : (Σ Pos λ z₀ → S₀ z₀ (out shut) × o₀ ≺ z₀ × z₀ ≺ o₀′) → Σ Pos λ z → H z (out shut) × o ≺ z × z ≺ o′
            back (z₀ , y , oz , zo) = let (z , mz , hz) = up y tt in z , hz , proj₁ (cmp m mz) oz , proj₁ (cmp mz m′) zo

    one-door : ∀ {o o′ r} → H o (out open′) → H o′ (out open′) → o ≺ r → o′ ≺ r → Clear H o r → Clear H o′ r → o ≡ o′
    one-door {o} {o′} {r} h h′ or o′r clear clear′ = go (≼-or-≻ o o′)
      where
        absurd : ∀ {o o′} → H o (out open′) → H o′ (out open′) → o′ ≺ r → Clear H o r → o ≺ o′ → ⊥
        absurd {o} {o′} h h′ o′r clear lt = let (z , hz , oz , zo) = shut-between h h′ lt in clear hz oz (≺-trans {z} {o′} {r} zo o′r)

        go : o ≼ o′ ⊎ o′ ≺ o → o ≡ o′
        go (inj₂ gt) = ⊥-elim (absurd h′ h or clear′ gt)
        go (inj₁ le) = side (≼-split {o} {o′} le)
          where
            side : o ≺ o′ ⊎ o ≡ o′ → o ≡ o′
            side (inj₁ lt) = ⊥-elim (absurd h h′ o′r clear lt)
            side (inj₂ eq) = eq

    ----------------------------------------------------------------------
    -- An item is shown, before any row shown past it

    X Y : EmissionSet A
    X = events (connect s windows)
    Y = events items

    mate : ∀ {q e r r₂ e₂ a} → X q e → Visible e → H r (out (item a)) → H r₂ e₂ → r ≺ r₂ → r₂ ≼ q → Σ Pos λ k → Lies k r a × X k (out a)
    mate {q} {r = r} {r₂} {a = a} x vi h h₂ lt le = go (lies-by h)
      where
        few : Few W.JoinT q
        few = whole W.shows (few-body (few-visible x vi))

        go : (Σ Pos λ o → H o (out open′) × o ≺ r × Clear H o r) → Σ Pos λ k → Lies k r a × X k (out a)
        go (o , ho , or , clear) = spot o r , lies ho h or clear refl , reached (few-visible x vi) le-q (Connecting.body (reached few le-q (W.J.lane d tt (W.past d win) (λ ()) tt)))
          where
            le-q : spot o r ≼ q
            le-q = ≺→≼ {spot o r} {q} (≺-≼-≺ {spot o r} {r₂} {q} (under-row (in-spot o r)) le)
              where
                under-row : ∀ {z} → r ⊑ z → z ≺ r₂
                under-row (ys , refl) = past-under (proj₁ h) (proj₁ h₂) lt ys

            d : W.o (door o) (out open′)
            d = opened-at (W.few-outer few) (≺→≼ {door o} {q} (≺-≼-≺ {door o} {r₂} {q} (≺-trans {door o} {r} {r₂} (≺-trans {door o} {seat o} {r} (≺-ext (door o) []) (past-seat ho h or)) lt) le)) ho

            module Wn = Win d ho

            win : enter (⟦ plain pane ⟧ ρ) (seat o) (spot o r) (out a)
            win = reached (subst (Few Wn.V.JoinT) (sym (proj₂ (in-spot o r))) (few-near _ _ Wn.strewn-win h tt (proj₁ (in-spot o r)))) (≼-refl {spot o r}) (Wn.item-shown h (past-seat ho h or) clear)

    ----------------------------------------------------------------------
    -- Row for row the items

    laid-at : Pos → Pos
    laid-at r₀ = (r₀ ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

    in-laid : ∀ r₀ → r₀ ⊑ laid-at r₀
    in-laid r₀ = ⊑-trans {r₀} (⊑-snoc⁺ r₀) (⊑-snoc⁺ (r₀ ⊕ [ ix 1 ]))

    data At : Pos → Pos → Set where
      value : ∀ {k r r₀ a} → Lies k r a → X k (out a) → Moved root R r₀ r → S₀ r₀ (out (item a)) → At k (laid-at r₀)
      ends  : ∀ {k k′} → X k end → Y k′ end → At k k′

    run-to : ∀ {q e} → S₀ q e → Visible e → Σ _ λ rx → Met S₀ (rx ++ [ (q , e) ])
    run-to x vi = reach (plain s) (simulated (plain s)) [] (seen-at (plain s) x vi) vi tt

    laid-row : ∀ rx {q e} → Met Y (eachRows inPane rx) → (q , e) ∈ eachRows inPane rx → Y q e
    laid-row _ m i = proj₁ (run-row m i)

    ended : ∀ {c rx c₁ y} → Run S₀ c ((c₁ , end) ∷ rx ++ [ y ]) → ⊥
    ended {rx = rx} ((((x , _) , _) , _) ∷ run) = none rx (run-past-end x run)
      where
        none : ∀ (rx : List (Pos × Ev (Pane A))) {y} → rx ++ [ y ] ≡ [] → ⊥
        none []      ()
        none (_ ∷ _) ()

    item-in : ∀ {c} rx {r₀ a} → Run S₀ c (rx ++ [ (r₀ , out (item a)) ]) → (laid-at r₀ , out a) ∈ eachRows inPane (rx ++ [ (r₀ , out (item a)) ])
    item-in []                 _         = here refl
    item-in ((q , out p) ∷ rx) (_ ∷ run) = ∈-++⁺ʳ (laneRows q 0 (inPane p)) (item-in rx run)
    item-in ((_ , skip) ∷ rx)  (_ ∷ run) = item-in rx run
    item-in ((_ , pin _) ∷ rx) (_ ∷ run) = item-in rx run
    item-in ((_ , end) ∷ rx)   run       = ⊥-elim (ended run)

    end-in : ∀ {c} rx {c₀} → Run S₀ c (rx ++ [ (c₀ , end) ]) → (c₀ , end) ∈ eachRows inPane (rx ++ [ (c₀ , end) ])
    end-in []                 _         = here refl
    end-in ((q , out p) ∷ rx) (_ ∷ run) = ∈-++⁺ʳ (laneRows q 0 (inPane p)) (end-in rx run)
    end-in ((_ , skip) ∷ rx)  (_ ∷ run) = end-in rx run
    end-in ((_ , pin _) ∷ rx) (_ ∷ run) = end-in rx run
    end-in ((_ , end) ∷ rx)   run       = ⊥-elim (ended run)

    laid-item : ∀ {r₀ a} → S₀ r₀ (out (item a)) → Y (laid-at r₀) (out a)
    laid-item {r₀} {a} x = by (run-to x tt)
      where
        by : (Σ _ λ rx → Met S₀ (rx ++ [ (r₀ , out (item a)) ])) → Y (laid-at r₀) (out a)
        by (rx , m) = laid-row (rx ++ [ (r₀ , out (item a)) ]) (onto (spread-laid inPane s) m) (item-in rx m)

    laid-end : ∀ {c₀} → S₀ c₀ end → Y c₀ end
    laid-end {c₀} x = by (run-to x tt)
      where
        by : (Σ _ λ rx → Met S₀ (rx ++ [ (c₀ , end) ])) → Y c₀ end
        by (rx , m) = laid-row (rx ++ [ (c₀ , end) ]) (onto (spread-laid inPane s) m) (end-in rx m)

    from-laid : ∀ {k a} → Y k (out a) → Σ Pos λ r₀ → S₀ r₀ (out (item a)) × k ≡ laid-at r₀
    from-laid y = go (I.vis y tt)
      where
        go : ∀ {k a} → (Σ Pos λ q → I.Vis k q (out a)) → Σ Pos λ r₀ → S₀ r₀ (out (item a)) × k ≡ laid-at r₀
        go (q , I.vlane {a = item _} x at-out) = q , x , refl
        go (q , I.vlane {a = item _} x (on-out ()))
        go (q , I.vlane {a = shut} x ())
        go (q , I.vlane {a = open′} x ())

    -- The windows are over past the source's end.
    source-end : ∀ {k} → X k end → Σ Pos λ c → H c end × c ≼ k
    source-end {k} (x , _) = go (proj₁ (W.end-done (proj₁ (of-body x tt))))
      where
        go : (Σ Pos λ d → W.o d end × d ≼ k) → Σ Pos λ c → H c end × c ≼ k
        go (d , y , le) = by (Op.ends-of y) le
          where
            by : ∀ {d} → (Σ Pos λ c → H c end × (P ≺ c × d ≡ c ⊕ [ sub P ] ⊎ c ≼ P × d ≡ P ⊕ [ last ])) → d ≼ k → Σ Pos λ c → H c end × c ≼ k
            by (c , h , inj₁ (_ , refl)) le = c , h , ≼-trans {c} {c ⊕ [ sub P ]} {k} (⊑-≼ {c} (⊑-snoc⁺ c)) le
            by (c , h , inj₂ (le′ , _)) _   = ⊥-elim (le′ (past-P h))

    laid-up : ∀ {r₀ r₀′ e e′} → S₀ r₀ e → S₀ r₀′ e′ → r₀ ≺ r₀′ → laid-at r₀ ≺ laid-at r₀′
    laid-up {r₀} {r₀′} x x′ lt = go (in-laid r₀)
      where
        go : ∀ {z} → r₀ ⊑ z → z ≺ laid-at r₀′
        go (ys , refl) = ≺-≼-≺ {r₀ ⊕ ys} {r₀′} {laid-at r₀′} (I.past-under x x′ lt ys) (⊑-≼ {r₀′} (in-laid r₀′))

    -- A row of the items comes from one of the source, in order.
    root-apart : ∀ {r₀ r₀′ e e′} → S₀ r₀ e → S₀ r₀′ e′ → laid-at r₀ ≺ laid-at r₀′ → r₀ ≺ r₀′
    root-apart {r₀} {r₀′} x x′ lt = go (≼-or-≻ r₀ r₀′)
      where
        go : r₀ ≼ r₀′ ⊎ r₀′ ≺ r₀ → r₀ ≺ r₀′
        go (inj₂ gt) = ⊥-elim (≺-absurd {laid-at r₀} {laid-at r₀′} lt (laid-up x′ x gt))
        go (inj₁ le) = side (≼-split {r₀} {r₀′} le) lt
          where
            side : ∀ {r₀ r₀′} → r₀ ≺ r₀′ ⊎ r₀ ≡ r₀′ → laid-at r₀ ≺ laid-at r₀′ → r₀ ≺ r₀′
            side (inj₁ lt)         _  = lt
            side {r₀} (inj₂ refl) lt = ⊥-elim (≺-irrefl {laid-at r₀} lt)

    fwd : ∀ {q e e′} → X q e → Visible e → just e ≡ just e′ → Σ Pos λ q′ → At q q′ × Y q′ e′ × Visible e′
    fwd {q} {e = out a} x _ refl = go (lies-in (proj₁ x))
      where
        go : (Σ Pos λ r → Lies q r a) → Σ Pos λ q′ → At q q′ × Y q′ (out a) × Visible (out a)
        go (r , l) = let (r₀ , m , y) = down (Lies.at-r l) tt in laid-at r₀ , value l x m y , laid-item y , tt
    fwd {e = end} x _ refl = let (c , h , _) = source-end x ; (c₀ , _ , y) = down h tt in c₀ , ends x (laid-end y) , laid-end y , tt
    fwd {e = skip}  _ ()
    fwd {e = pin _} _ ()

    y-first : ∀ {k c a} → Y k (out a) → Y c end → k ≺ c
    y-first = before-end (inv-at (plain items))
    x-first : ∀ {k c a} → X k (out a) → X c end → k ≺ c
    x-first = before-end (inv-at (plain (connect s windows)))

    bwd : ∀ {q q′ e e′ k′ f′} → X q e → Visible e → just e ≡ just e′ → At q q′ → Y k′ f′ → Visible f′ → k′ ≺ q′
        → Σ Pos λ k → Σ (Ev A) λ f → At k k′ × X k f × Visible f × just f ≡ just f′
    bwd {q} {e = e} {f′ = out b} x vi _ at y _ lt = go (from-laid y) at lt
      where
        go : ∀ {k′ q′} → (Σ Pos λ r₀ → S₀ r₀ (out (item b)) × k′ ≡ laid-at r₀) → At q q′ → k′ ≺ q′ → Σ Pos λ k → Σ (Ev A) λ f → At k k′ × X k f × Visible f × just f ≡ just (out b)
        go (r₀ , z , refl) at lt = on (up z tt) at lt
          where
            made : ∀ {r} → Moved root R r₀ r → (Σ Pos λ k → Lies k r b × X k (out b)) → Σ Pos λ k → Σ (Ev A) λ f → At k (laid-at r₀) × X k f × Visible f × just f ≡ just (out b)
            made m (k , l , x′) = k , out b , value l x′ m z , x′ , tt , refl

            on : ∀ {q′} → (Σ Pos λ r → Moved root R r₀ r × H r (out (item b))) → At q q′ → laid-at r₀ ≺ q′ → Σ Pos λ k → Σ (Ev A) λ f → At k (laid-at r₀) × X k f × Visible f × just f ≡ just (out b)
            on (r , m , h) (value {r = r₂} l _ m₂ z₂) lt = made m (mate x vi h (Lies.at-r l) (proj₁ (cmp m m₂) (root-apart z z₂ lt)) (subst (r₂ ≼_) (sym (Lies.at l)) (⊑-≼ {r₂} (in-spot (Lies.o l) r₂))))
            on (r , m , h) (ends w _) _ = made m (let (c , hc , le) = source-end w in mate x vi h hc (before-end iσ (proj₁ h) (proj₁ hc)) le)
    bwd {q′ = q′} {k′ = k′} {f′ = end} _ _ _ (value _ _ _ z) y _ lt = ⊥-elim (≺-absurd {k′} {q′} lt (y-first (laid-item z) y))
    bwd {q′ = q′} {k′ = k′} {f′ = end} _ _ _ (ends _ y′)   y _ lt = ⊥-elim (≺-irrefl {k′} (subst (k′ ≺_) (end-uniq (inv-at (plain items)) y′ y) lt))
    bwd {f′ = skip} _ _ _ _ _ ()
    bwd {f′ = pin _} _ _ _ _ _ ()

    ord : ∀ {k k′ l l′} → At k k′ → At l l′ → (k ≺ l → k′ ≺ l′) × (k′ ≺ l′ → k ≺ l)
    ord {k} {l = l} (value {r = r} {r₀} a _ m z) (value {r = r′} {r₀′} b _ n w) = there-on , back-on
      where
        there-on : k ≺ l → laid-at r₀ ≺ laid-at r₀′
        there-on lt = go (apart (Lies.at-r a) (Lies.at-r b) (at-spot a) (at-spot b) lt)
          where
            at-spot : ∀ {k r a} (l : Lies k r a) → r ⊑ k
            at-spot {r = r} l = proj₁ (in-spot (Lies.o l) r) , trans (Lies.at l) (proj₂ (in-spot (Lies.o l) r))

            go : r ≺ r′ ⊎ r ≡ r′ → laid-at r₀ ≺ laid-at r₀′
            go (inj₁ lt)   = laid-up z w (proj₂ (cmp m n) lt)
            go (inj₂ refl) = ⊥-elim (≺-irrefl {k} (subst (k ≺_) (sym same) lt))
              where
                same : k ≡ l
                same = trans (Lies.at a) (trans (cong (λ o → spot o r) (one-door (Lies.at-o a) (Lies.at-o b) (Lies.o-r a) (Lies.o-r b) (Lies.clear a) (Lies.clear b))) (sym (Lies.at b)))

        back-on : laid-at r₀ ≺ laid-at r₀′ → k ≺ l
        back-on lt = subst (_≺ l) (sym (Lies.at a)) (subst (spot (Lies.o a) r ≺_) (sym (Lies.at b)) (≺-≼-≺ {spot (Lies.o a) r} {r′} {spot (Lies.o b) r′} (under-row (in-spot (Lies.o a) r)) (⊑-≼ {r′} (in-spot (Lies.o b) r′))))
          where
            under-row : ∀ {z} → r ⊑ z → z ≺ r′
            under-row (ys , refl) = past-under (proj₁ (Lies.at-r a)) (proj₁ (Lies.at-r b)) (proj₁ (cmp m n) (root-apart z w lt)) ys
    ord (value _ x _ z) (ends v w)  = (λ _ → y-first (laid-item z) w) , (λ _ → x-first x v)
    ord {k} {k′} {l} {l′} (ends v w) (value _ x _ z) = (λ lt → ⊥-elim (≺-absurd {k} {l} lt (x-first x v))) , (λ lt → ⊥-elim (≺-absurd {k′} {l′} lt (y-first (laid-item z) w)))
    ord {k} {k′} (ends v w) (ends v′ w′) = (λ lt → ⊥-elim (≺-irrefl {k} (subst (k ≺_) (end-uniq (inv-at (plain (connect s windows))) v′ v) lt)))
                                         , (λ lt → ⊥-elim (≺-irrefl {k′} (subst (k′ ≺_) (end-uniq (inv-at (plain items)) w′ w) lt)))

    on-time : ∀ {k k′ a b} → At k k′ → X k (out a) → Y k′ (out b) → tick k ≡ tick k′
    on-time (value {r = r} {r₀} l _ m _) _ _ = let (_ , a , b) = delayed m in
      trans (cong tick (Lies.at l)) (trans (⊑-tick (in-spot (Lies.o l) r)) (trans (trans b (sym a)) (sym (⊑-tick (in-laid r₀)))))
    on-time {k} (ends v _) x _ = ⊥-elim (≺-irrefl {k} (x-first x v))

    matched : Match just At X Y
    matched = record { fwd = fwd ; bwd = bwd ; ord = ord }

  -- Every run of the windows is one of the items, on time.
  windows-read : ∀ {rs} → Met (events (connect s windows)) rs → Σ _ λ rs′ → Met (events items) rs′ × timed rs ≡ timed rs′ × (Ends rs → Ends rs′)
  windows-read {rs} m = go (read-off (closed (connect s windows)) (closed items) matched m)
    where
      told : ∀ {c c′ rs r₁} → Run X c rs → Run Y c′ r₁ → Read just At rs r₁ → timed rs ≡ timed r₁
      told [] [] [] = refl
      told (_∷_ {e = out _} (((x , _) , _) , _) run) ((((y , _) , _) , _) ∷ run′) (keep mk refl r) = cong₂ _∷_ (cong (_, _) (on-time mk x y)) (told run run′ r)
      told (_∷_ {e = end} _ run) (_ ∷ run′) (keep _ refl r) = told run run′ r
      told (_∷_ {e = skip} (_ , () , _) _)
      told (_∷_ {e = pin _} (_ , () , _) _)

      over : ∀ {rs r₁} → Read just At rs r₁ → Ends rs → Ends r₁
      over (keep _ refl _) (here refl) = here refl
      over (keep _ _ r)    (there i)   = there (over r i)
      over (drop () _)     _

      go : (Σ _ λ rs′ → Met Y rs′ × Read just At rs rs′) → Σ _ λ rs′ → Met Y rs′ × timed rs ≡ timed rs′ × (Ends rs → Ends rs′)
      go (rs′ , m′ , r) = rs′ , m′ , told m m′ r , over r
