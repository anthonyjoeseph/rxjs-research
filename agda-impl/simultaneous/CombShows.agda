{-# OPTIONS --guardedness #-}

-- WHAT THE COMBINED SCAN SHOWS OF A SOURCE (`Showing.shows`), listed at
-- any cut and connected as the flatMap connects it: a value of the source
-- through the scan as it came, every other row of it a mark one child
-- down, its end at the last of the three branches' ends; and besides
-- those, marks only, each in the subscription's instant, a watched hot's
-- or a row of the source's.
--
-- The source is subscribed off the world of its own rows (`off`), so the
-- connect's burst pins none of them.
module simultaneous.CombShows where

open import Data.Bool using (T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; toℕ) renaming (zero to fz)
open import Data.List using (List; []; _∷_; [_]; length; lookup)
open import Data.List.Relation.Unary.All using (All; []; _∷_) renaming (lookup to lookupA)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; connect)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; EmissionSet; _≺_; _≼_; module Connecting)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Modulus using (≺→≼; ≺-trans; ≼-≺-≺; ≺-≼-≺; ≼-or-≻; ≺-ext)
open import denotation.Laws.Worlds using (_⊑_; inside-⊑; ⊑-≼; InvAt)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact.Base using (T-not)
open import simultaneous.Attribution using (One; Shown)
open import simultaneous.CombImage using (echoEv; module Carry)
open import simultaneous.CombRows using (module Comb)
open import simultaneous.CutParts using (conn-tr→; conn-tr←)
open import simultaneous.FedRows using (Scope; hb; mp-to)
open import simultaneous.HorizonTree using (Cut; bodyρ; bodyU)
open import simultaneous.HotSeat using (Seat; module HotFacts)
open import simultaneous.InstEmit using (instEmit; value; mark; valuesOf)
open import simultaneous.ListTR using (map-tr)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.Readings using (instantOf)
open import simultaneous.SObs using (lone; Branch; outerB; laneB; closeB; module Elaborate)
open import simultaneous.TableCorr using (Corr)
open import simultaneous.TableDen using (DenOf; Admits; admits-step; admits-body; listHot; den-cons)
open import simultaneous.TableKit using (Rows)
open import simultaneous.TablePos using (_⊕ˡ_; inst-ˡ)
open import simultaneous.TableRows using (part-≺)
open import simultaneous.WatchInst using (IsMark; Marks; opening-mark; react-mark; react-watch; react-val; mark-hid)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; Routes; react; combined; fed)

module Showing {A B Θ} n (op : FlatOp) (tk : Obs Timeline (Scope A B Θ) (ℕ × Routes)) (o : Obs Timeline (IE B ∷ IE A ∷ Θ) (IE B))
  {ρ : ℕ → All Tb.Listed (IE B ∷ IE A ∷ Θ)} (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) (c₂ : Pos) (ad : Admits D c₂) (N : ℕ)
  (shS : Seat (c₂ ⊕ [ ix 0 ]) (Rows (lookupA (ρ N) (there (here refl))))) (clS : Seat (c₂ ⊕ [ ix 0 ]) (Rows (lookupA (ρ N) (here refl)))) where

  c₀ c₁ : Pos
  c₀ = c₂ ⊕ [ ix 0 ]
  c₁ = c₂ ⊕ [ ix 1 ]

  Sh : EmissionSet (IE A)
  Sh = Rows (lookupA (ρ N) (there (here refl)))

  Cl : EmissionSet (IE B)
  Cl = Rows (lookupA (ρ N) (here refl))

  module Fa = HotFacts n o uρ D c₂ (admits-step D ad) N refl

  private
    seats : ∀ b → Seat c₀ (hb (bodyρ n o uρ c₂ N) b)
    seats laneB  = Fa.seat {c₀} (λ zs → part-≺ c₂ {ix 0} {ix 1} zs [] refl)
    seats closeB = clS
    seats outerB = record
      { stat = λ y zs → let (_ , y′ , _) = mp-to y in Seat.stat shS y′ zs
      ; one  = λ y y′ → Seat.one shS (sh-end y) (sh-end y′)
      ; ord  = λ y y′ z → let (_ , y₀ , _) = mp-to y in Seat.ord shS y₀ (sh-end y′) z }
      where
        sh-end : ∀ {k} → hb (bodyρ n o uρ c₂ N) outerB k end → Sh k end
        sh-end y with mp-to y
        ... | (end , y′ , _)    = y′
        ... | (out _ , _ , ())
        ... | (skip , _ , ())
        ... | (pin _ , _ , ())

  open Comb n op tk (bodyU n o uρ c₂) (den-cons (listHot false n o uρ D c₂ ad)) c₀ (admits-body false n o uρ D c₂ ad) N
    (λ b → Seat.stat (seats b)) (λ b → Seat.one (seats b)) (λ b → Seat.ord (seats b)) public

  -- The source's rows, and the connect's.
  K : EmissionSet (IE B)
  K = Fa.σ

  Q : EmissionSet (IE B)
  Q = Cut n (connect o (combined op tk)) ρ c₂ N

  module Facts (off : ∀ {l e} → K l e → ¬ c₁ ⊑ l) (np : ∀ {k r} → ¬ Wt k (pin r)) (a : Pos) (a-bend : ∀ {l} → K l end → Bend a) where
    private
      module I = InvAt Fa.I

      not-in : ∀ {l e} → K l e → T (not (inside c₁ l))
      not-in {l} y with T-not (λ h → off y (inside-⊑ c₁ l h))
      ... | eq = subst T (sym eq) tt

      -- The source's end, read by the scan at or before its own.
      cb-end : ∀ {c} → Cb c end → Σ Pos λ l → K l end × l ≺ c
      cb-end x with comb-to np x
      ... | c-end {c} be with Bend.allEnd be laneB
      ...   | (l , h , le) = l , Fa.row h , ≺-trans {l} {l ⊕ [ sub (rb laneB) ]} {c ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ last ]} (≺-ext l [])
                (≼-≺-≺ {l ⊕ [ sub (rb laneB) ]} {c} {c ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ last ]} le
                  (≺-trans {c} {c ⊕ [ ix 1 ]} {c ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ last ]} (≺-ext c [])
                    (≺-trans {c ⊕ [ ix 1 ]} {c ⊕ [ ix 1 ] ⊕ [ ix 0 ]} {c ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ last ]} (≺-ext (c ⊕ [ ix 1 ]) []) (≺-ext (c ⊕ [ ix 1 ] ⊕ [ ix 0 ]) []))))

      alive : ∀ {l e} → K l e → Unpinned e → ∀ {c} → Cb c end → l ≺ c
      alive {l} y un {c} xc with cb-end xc
      ... | (l′ , y′ , lt) with ≼-or-≻ l l′
      ...   | inj₁ le = ≼-≺-≺ {l} {l′} {c} le lt
      ...   | inj₂ gt with I.quiet y′ y gt
      ...     | (_ , refl , _) = ⊥-elim un

      alive-pin : ∀ {l r} → K l (pin r) → ∀ {c} → Cb c end → r ≺ c
      alive-pin {l} {r} y {c} xc with cb-end xc
      ... | (l′ , y′ , lt) with ≼-or-≻ l l′
      ...   | inj₁ le = ≼-≺-≺ {r} {l} {c} (⊑-≼ (inside-⊑ r l (proj₂ (I.pinned y)))) (≼-≺-≺ {l} {l′} {c} le lt)
      ...   | inj₂ gt with I.quiet y′ y gt
      ...     | (_ , refl , rl) = ≺-trans {r} {l′} {c} rl lt

      open Connecting c₂ K Cb using (ConnT)

      mk : ∀ {l e} → ConnT l e → Q l e
      mk = conn-tr← n o (combined op tk) uρ c₂

    -- WHAT IT SHOWS.
    q-val : ∀ {l x b} → K l (out x) → valuesOf x ≡ b ∷ [] → Q (l ⊕ˡ (sub (rb laneB) ∷ ix 1 ∷ ix 0 ∷ [])) (out x)
    q-val {l} {x} y vx with out-cb (val-fr laneB (Fa.hears y tt))
    ... | (st , f) = mk (Connecting.body (first (react-val op st laneB (λ m → mark-hid m vx)) f))
      where
        first : ∀ {xs} → xs ≡ x ∷ [] → (∀ (i : Fin (length xs)) → Cb (l ⊕ [ sub (rb laneB) ] ⊕ [ ix 1 ] ⊕ [ ix (toℕ i) ]) (out (lookup xs i)))
              → Cb (l ⊕ [ sub (rb laneB) ] ⊕ [ ix 1 ] ⊕ [ ix 0 ]) (out x)
        first refl g = g fz

    q-echo : ∀ {l e} → K l e → Q (l ⊕ [ ix 0 ]) (echoEv e)
    q-echo {e = out _} y = mk (Connecting.echo y (alive y tt) tt (not-in y))
    q-echo {e = skip}  y = mk (Connecting.echo y (alive y tt) tt (not-in y))
    q-echo {e = end}   y = mk (Connecting.echo y (alive y tt) tt (not-in y))
    q-echo {e = pin r} y = mk (Connecting.kept y (alive-pin y) (not-in y) (proj₂ (I.pinned y)))

    q-end : ∀ {l} → K l end → Q (a ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ [])) end
    q-end y = mk (Connecting.body (end-cb (a-bend y)))

    private
      at-mark : ∀ {xs : List (IE B)} → All IsMark xs → ∀ i → IsMark (lookup xs i)
      at-mark (m ∷ _)  fz              = m
      at-mark (_ ∷ ms) (Data.Fin.suc i) = at-mark ms i

      no-mark : ∀ {x : IE B} → IsMark x → ¬ One valuesOf x
      no-mark m (_ , vx) = mark-hid m vx

      hidden : ∀ {st v} → Marks (react op st v) → ∀ i → ¬ One valuesOf (lookup (proj₂ (react op st v)) i)
      hidden ms i = no-mark (at-mark ms i)

      wt-out : ∀ {k v} → Wt k (out v) → Σ (ℕ × Routes) λ z → v ≡ just (inj₂ z)
      wt-out y with mp-to (Equivalence.to (map-tr (3 + N) n (λ z → just (inj₂ z)) tk (bodyU n o uρ c₂ N) watchAt) y)
      ... | (out z , _ , refl) = z , refl
      ... | (skip , _ , ())
      ... | (pin _ , _ , ())
      ... | (end , _ , ())

      out-of : ∀ {k e} → hb (bodyρ n o uρ c₂ N) outerB k (out e) → IsMark e
      out-of y with mp-to y
      ... | (out x , _ , refl) = opening-mark x
      ... | (skip , _ , ())
      ... | (pin _ , _ , ())
      ... | (end , _ , ())

      Seen : Pos → IE B → Set
      Seen k z = Σ Pos λ l₀ → Σ (IE B) λ x → K l₀ (out x) × k ≡ l₀ ⊕ˡ (sub (rb laneB) ∷ ix 1 ∷ ix 0 ∷ []) × out z ≡ out x

      lane-seen : ∀ {l} x st i → K l (out x) → One valuesOf (lookup (proj₂ (react op st (just (inj₁ (laneB , x))))) i)
                → Seen (l ⊕ [ sub (rb laneB) ] ⊕ [ ix 1 ] ⊕ [ ix (toℕ i) ]) (lookup (proj₂ (react op st (just (inj₁ (laneB , x))))) i)
      lane-seen (instEmit (value v) m) st fz                y _  = _ , _ , y , refl , refl
      lane-seen (instEmit (value v) m) st (Data.Fin.suc ()) y _
      lane-seen (instEmit (mark w) m)  st i                 y sh = ⊥-elim (hidden (react-mark op st laneB _ (_ , _ , refl)) i sh)

    q-shown : (∀ {k x} → Cl k (out x) → IsMark x) → ∀ {l e} → Q l e → Shown (One valuesOf) e
            → (Σ Pos λ l₀ → Σ (IE B) λ x → K l₀ (out x) × l ≡ l₀ ⊕ˡ (sub (rb laneB) ∷ ix 1 ∷ ix 0 ∷ []) × e ≡ out x)
              ⊎ (e ≡ end × l ≡ a ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ []) × Σ Pos λ l₀ → K l₀ end)
    q-shown clm x sh with conn-tr→ n o (combined op tk) uρ c₂ x
    ... | Connecting.burst _ _    = ⊥-elim sh
    ... | Connecting.echo _ _ _ _ = ⊥-elim sh
    ... | Connecting.kept _ _ _ _ = ⊥-elim sh
    ... | Connecting.body y = go (comb-to np y) sh
      where
        go : ∀ {l e} → CombRow l e → Shown (One valuesOf) e
           → (Σ Pos λ l₀ → Σ (IE B) λ x → K l₀ (out x) × l ≡ l₀ ⊕ˡ (sub (rb laneB) ∷ ix 1 ∷ ix 0 ∷ []) × e ≡ out x)
             ⊎ (e ≡ end × l ≡ a ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ []) × Σ Pos λ l₀ → K l₀ end)
        go (c-skip _) ()
        go (c-in _)   ()
        go (c-last _) ()
        go (c-end be) _ with Bend.allEnd be laneB
        ... | (l₀ , h , _) with bend-one be (a-bend (Fa.row h))
        ...   | refl = inj₂ (refl , refl , l₀ , Fa.row h)
        go (c-out (s-wt y _) st i) s with wt-out y
        ... | (z , refl) = ⊥-elim (hidden (react-watch op st z) i s)
        go (c-out (s-br laneB {e₀ = out x} h _ refl) st i) s  = inj₁ (lane-seen x st i (Fa.row h) s)
        go (c-out (s-br outerB {e₀ = out x} h _ refl) st i) s = ⊥-elim (hidden (react-mark op st outerB x (out-of h)) i s)
        go (c-out (s-br closeB {e₀ = out x} h _ refl) st i) s = ⊥-elim (hidden (react-mark op st closeB x (clm h)) i s)
        go (c-out (s-br _ {e₀ = skip} _ _ ()) st i) s
        go (c-out (s-br _ {e₀ = pin _} _ _ ()) st i) s
        go (c-out (s-br _ {e₀ = end} _ () _) st i) s

    -- Where every row lies in time.
    module Near (Hd : Pos → Set) (hd-in : ∀ m m′ → instantOf m ≡ instantOf m′ → Hd m → Hd m′)
                (wt-near : ∀ {k e} → Wt k e → instantOf k ≡ instantOf c₂ ⊎ Hd k)
                (sh-near : ∀ {k e} → Sh k e → Σ Pos λ l → Σ (Ev (IE B)) λ e₀ → K l e₀ × instantOf l ≡ instantOf k)
                (cl-near : ∀ {k e} → Cl k e → instantOf k ≡ instantOf c₂ ⊎ Σ Pos λ h → Σ (Ev (IE A)) λ e₀ → Sh h e₀ × instantOf h ≡ instantOf k) where
      By : Pos → Set
      By m = instantOf m ≡ instantOf c₂ ⊎ Hd m ⊎ Σ Pos λ l → Σ (Ev (IE B)) λ e₀ → K l e₀ × instantOf l ≡ instantOf m

      private
        at : ∀ {k m} → instantOf k ≡ instantOf m → By k → By m
        at         eq (inj₁ x)                       = inj₁ (trans (sym eq) x)
        at {k} {m} eq (inj₂ (inj₁ h))                = inj₂ (inj₁ (hd-in k m eq h))
        at         eq (inj₂ (inj₂ (l , e , y , il))) = inj₂ (inj₂ (l , e , y , trans il eq))

        dn : ∀ {k} xs → By k → By (k ⊕ˡ xs)
        dn {k} xs = at (sym (inst-ˡ k xs))

        sh-by : ∀ {k e} → Sh k e → By k
        sh-by y = inj₂ (inj₂ (sh-near y))

        hb-by : ∀ b {k e} → hb (bodyρ n o uρ c₂ N) b k e → By k
        hb-by laneB  y = inj₂ (inj₂ (_ , _ , Fa.row y , refl))
        hb-by outerB y = let (_ , y′ , _) = mp-to y in sh-by y′
        hb-by closeB y with cl-near y
        ... | inj₁ eq                 = inj₁ eq
        ... | inj₂ (h , _ , y′ , eq) = at eq (sh-by y′)

        bend-by : ∀ {c} → Bend c → By c
        bend-by be with Bend.isEnd be
        ... | (b , l , h , refl) = dn {l} (sub (rb b) ∷ []) (hb-by b h)

        src-by : ∀ {k e} → SrcRow k e → By k
        src-by (s-st zs)     = inj₁ (trans (inst-ˡ c₀ zs) (inst-ˡ c₂ (ix 0 ∷ [])))
        src-by (s-wt y _)    = wt y
          where
            wt : ∀ {k e} → Wt k e → By k
            wt y with wt-near y
            ... | inj₁ eq = inj₁ eq
            ... | inj₂ h  = inj₂ (inj₁ h)
        src-by (s-we y) with wt-near y
        ... | inj₁ eq = inj₁ eq
        ... | inj₂ h  = inj₂ (inj₁ h)
        src-by (s-br b {l} h _ _) = dn {l} (sub (rb b) ∷ []) (hb-by b h)
        src-by (s-be b {l} h)     = dn {l} (sub (rb b) ∷ []) (hb-by b h)
        src-by (s-hd {c} be)      = dn {c} (ix 0 ∷ []) (bend-by be)
        src-by (s-end {c} be)     = dn {c} (ix 1 ∷ ix 0 ∷ last ∷ []) (bend-by be)

        cb-by : ∀ {k e} → CombRow k e → By k
        cb-by (c-skip y)          = src-by y
        cb-by (c-in {k} y)        = dn {k} (ix 0 ∷ []) (src-by y)
        cb-by (c-out {k} y _ i)   = dn {k} (ix 1 ∷ ix (toℕ i) ∷ []) (src-by y)
        cb-by (c-last {k} y)      = dn {k} (ix 1 ∷ last ∷ []) (src-by y)
        cb-by (c-end {c} be)      = dn {c} (ix 1 ∷ ix 0 ∷ last ∷ []) (bend-by be)

      q-near : ∀ {m e} → Q m e → By m
      q-near x with conn-tr→ n o (combined op tk) uρ c₂ x
      ... | Connecting.body y           = cb-by (comb-to np y)
      ... | Connecting.burst {k} y _    = dn {k} (ix 0 ∷ []) (inj₂ (inj₂ (_ , _ , y , refl)))
      ... | Connecting.echo {k} y _ _ _ = dn {k} (ix 0 ∷ []) (inj₂ (inj₂ (_ , _ , y , refl)))
      ... | Connecting.kept {k} y _ _ _ = dn {k} (ix 0 ∷ []) (inj₂ (inj₂ (_ , _ , y , refl)))

    -- The end of the source is read by the branches' last.
    a-past : ∀ {l} → K l end → (l ⊕ [ sub (rb laneB) ]) ≼ a
    a-past {l} y with Bend.allEnd (a-bend y) laneB
    ... | (l′ , h , le) with end-uniq Fa.I (Fa.row h) y
    ...   | refl = le
