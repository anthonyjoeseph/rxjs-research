{-# OPTIONS --safe --guardedness #-}

-- THE ANNOTATED SOURCE'S ROWS (`ann-to`), listed at any cut.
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

open import Data.Bool using (T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (_+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import Tree using (Obs; map; scan; connect; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Unpinned; Rejoin; shown; heard; ended; late; Work;
  MapT; _≺_; _≼_; map-out; map-skip; map-pin; map-end; module Scan; module Connecting)
open import denotation.Laws.Modulus using (≺→≼; ≺-trans; ≺-irrefl; ≺-≼-≺; ≼-≺-≺; ≼-or-≻)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Worlds using (module InvAt; ⊑-≼; inside-⊑)
open import Data.List.Membership.Propositional using (_∈_)
open import quickcheck.Tabled using (Table; proper)
open import quickcheck.Tabled.Exact using (rejoin-exact)
open import quickcheck.Tabled.Exact.Base using (sound; complete)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; connected-is)
open import simultaneous.TableKit using (TR)
open import simultaneous.ListTR using (by-step; map-tr; scan-tr; self-exact; module NthAny; module AccOf)
open import simultaneous.LateCat using (module CatRows)
open import simultaneous.TableRows using (part-≺)
open import simultaneous.Cut using (hot-ex)
open import simultaneous.Cut using (Cut; srcL; bodyρ)
open import simultaneous.CutParts using (conn-tr→; conn-tr←)
open import simultaneous.ColdOrder using (down; dn2; part)
open import simultaneous.TablePos using (after-ok)
open import simultaneous.TableDen using (DenOf; Admits; admits-step; tab-at)
open import simultaneous.Budget using (Tab; defers; leaves)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; annotate; annStep; Routes)

------------------------------------------------------------------------
-- A reader

-- A reader's rows are its hot's, rejoined.
cd-tr : ∀ {Γ} {X : Set} K n (i : X ∈ Γ) {ρ : All Table Γ} → ∀ p {k e}
  → TR (listC K n (connected i) ρ p) k e ⇔ Rejoin p (TR (lookup ρ i)) k e
cd-tr K n i {ρ} p = by-step (connected-is K n i p) (rejoin-exact {l = lookup ρ i} self-exact p)

------------------------------------------------------------------------
-- The annotation

module Ann {Δ : List Set} {A : Set} n (s : Obs Timeline Δ (IE A)) {ρ : All Table Δ}
  (D : DenOf ρ) (P : Pos) (a : Admits D P) where

  -- The annotation's reader, its concat's first lane.
  C₀ R : Pos
  C₀ = P ⊕ [ ix 0 ]
  R  = C₀ ⊕ [ ix 0 ] ⊕ [ ix 1 ]

  -- The source, one label down.
  S : EmissionSet (IE A)
  S = Cut n s ρ (P ⊕ [ ix 1 ])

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

    module I = InvAt (tab-at n s D (admits-step D a))

    -- The scope the annotation's body reads.
    ρb : All Table (Maybe (IE A) ∷ Δ)
    ρb = bodyρ n src ρ P


    rd : Obs Timeline (Maybe (IE A) ∷ Δ) (Maybe (IE A))
    rd = connected (here refl)

    m-to : ∀ {k e} → Cut n src ρ (P ⊕ [ ix 1 ]) k e → MapT just S k e
    m-to = Equivalence.to (map-tr (3 + leaves n) (defers n) just s (P ⊕ [ ix 1 ]))

    m-fr : ∀ {k e} → MapT just S k e → Cut n src ρ (P ⊕ [ ix 1 ]) k e
    m-fr = Equivalence.from (map-tr (3 + leaves n) (defers n) just s (P ⊕ [ ix 1 ]))

    -- Every source row lies past the reader and the outer's end.
    C₀-r : ∀ zs → (P ⊕ [ ix 0 ] ⊕ zs) ≺ (P ⊕ [ ix 1 ])
    C₀-r zs = subst (_≺ (P ⊕ [ ix 1 ])) (sym (assoc P [ ix 0 ] zs)) (part P zs [] refl)
      where open import denotation.Laws.Worlds using () renaming (⊕-assoc to assoc)

    s-after : ∀ {k e} → S k e → ∀ zs → (P ⊕ [ ix 0 ] ⊕ zs) ≺ k
    s-after {k} x zs = ≺-≼-≺ {P ⊕ [ ix 0 ] ⊕ zs} {P ⊕ [ ix 1 ]} {k} (C₀-r zs) (after-ok (3 + leaves n) (defers n) s (P ⊕ [ ix 1 ]) x)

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
    H = TR (proper (srcL n src ρ P))

    h-to : ∀ {k e} → H k e → MapT just S k e × (∀ {c} → S c end → k ≼ c)
    h-to {k} x with sound (hot-ex n src ρ P) x
    ... | (y , pr) = m-to y , λ {c} e → pr (m-fr (map-end e))

    h-fr : ∀ {k e} → MapT just S k e → (∀ {c} → S c end → k ≼ c) → H k e
    h-fr {k} x pr = complete (hot-ex n src ρ P) (m-fr x , λ e → pr (end⁻ (m-to e)))
      where
        end⁻ : ∀ {c} → MapT just S c end → S c end
        end⁻ (map-end e) = e

    -- An unpinned source row lies before its end.
    before : ∀ {k e} → S k e → Unpinned e → ∀ {c} → S c end → k ≼ c
    before {k} x un {c} xc with ≼-or-≻ k c
    ... | inj₁ le = le
    ... | inj₂ lt with I.quiet xc x lt
    ...   | _ , refl , _ = ⊥-elim un

    rd-to : ∀ {k e} → TR (Tab n rd ρb R) k e → RdRow k e
    rd-to x = go (Equivalence.to (cd-tr (3 + leaves n) (defers n) (here refl) R) x)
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

    rd-fr : ∀ {k e} → RdRow k e → TR (Tab n rd ρb R) k e
    rd-fr r = Equivalence.from (cd-tr (3 + leaves n) (defers n) (here refl) R) (go r)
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
    ... | (c₀ , e₀ , refl) | (c₁ , e₁ , refl) with end-uniq (tab-at n s D (admits-step D a)) e₀ e₁
    ...   | refl = refl

    rd-nopin : ∀ {k r} → RdRow k (pin r) → ⊥
    rd-nopin ()

    rd-past : ∀ {k e} → RdRow k e → R ≺ k
    rd-past {k} x = ≺-trans {R} {C₀ ⊕ [ last ]} {k} (part-≺ C₀ {ix 0} {last} (ix 1 ∷ []) [] refl) (rd-after x)

    module C = CatRows (3 + leaves n) (defers n) ρb rd nothing C₀ (λ x → rd-past (rd-to x)) (λ x → rd-after (rd-to x)) (λ x y → rd-one (rd-to x) (rd-to y)) (λ x → rd-nopin (rd-to x))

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

    con-to : ∀ {k e} → TR (Tab n con ρ P) k e → ConRow k e
    con-to x with conn-tr→ n src C.catted {ρ} P x
    ... | Connecting.body y       = c-cat (C.cat-to y)
    ... | Connecting.burst y i    = c-brs (proj₁ (proj₂ (m-row (m-to y)))) i
    ... | Connecting.echo y _ u i = let (_ , y₀ , un) = m-row (m-to y) in c-ech y₀ (un u) i
    ... | Connecting.kept y _ i j = c-kep (pin⁻ (m-to y)) i j

    -- The annotation's body ends past every unpinned source row.
    alive : ∀ {k} → (∀ {c} → S c end → k ≼ c) → ∀ {c} → Cut n C.catted (bodyρ n src ρ P) C₀ c end → k ≺ c
    alive {k} le x with C.cat-to x
    ... | C.k-lane _ ()
    ... | C.k-end y with rd-end (rd-to y)
    ...   | (c₀ , e₀ , refl) = ≼-≺-≺ {k} {c₀} {c₀ ⊕ [ sub R ] ⊕ [ ix 1 ] ⊕ [ last ]} (le e₀)
              (≺-trans {c₀} {c₀ ⊕ [ sub R ]} {c₀ ⊕ [ sub R ] ⊕ [ ix 1 ] ⊕ [ last ]} (down c₀ (sub R)) (dn2 (c₀ ⊕ [ sub R ]) (ix 1) last))

    con-fr : ∀ {k e} → ConRow k e → TR (Tab n con ρ P) k e
    con-fr r = conn-tr← n src C.catted {ρ} P (go r)
      where
        go : ∀ {k e} → ConRow k e → Connecting.ConnT P (Cut n src ρ (P ⊕ [ ix 1 ])) (Cut n C.catted (bodyρ n src ρ P) C₀) k e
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
    CT = TR (Tab n con ρ P)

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
    sc-fr {e₁ = out v} x with NthAny.nth-any {o = Tab n con ρ P} self-exact x
    ...   | (i , nt) with AccOf.acc-of annStep z₀ CT nt
    ...     | (b , A′) = _ , map-out (Scan.sval A′) , subst (λ w → AEv (out v) (out w)) (sym (proj₂ (step-val b v))) av
    sc-fr {e₁ = skip}  x = skip , map-skip (Scan.sstep x) , as
    sc-fr {e₁ = pin _} x = pin _ , map-pin (Scan.spin x) , ap
    sc-fr {e₁ = end}   x = end , map-end (Scan.send x) , ae

    t-to : ∀ {k e} → Cut n (annotate s) ρ P k e → MapT proj₂ (Scan.ScanT annStep z₀ CT) k e
    t-to x with Equivalence.to (map-tr (3 + leaves n) (defers n) proj₂ scanned P) x
    ... | map-out y  = map-out (Equivalence.to (scan-tr (3 + leaves n) (defers n) annStep z₀ con P) y)
    ... | map-skip y = map-skip (Equivalence.to (scan-tr (3 + leaves n) (defers n) annStep z₀ con P) y)
    ... | map-pin y  = map-pin (Equivalence.to (scan-tr (3 + leaves n) (defers n) annStep z₀ con P) y)
    ... | map-end y  = map-end (Equivalence.to (scan-tr (3 + leaves n) (defers n) annStep z₀ con P) y)

    t-fr : ∀ {k e} → MapT proj₂ (Scan.ScanT annStep z₀ CT) k e → Cut n (annotate s) ρ P k e
    t-fr x = Equivalence.from (map-tr (3 + leaves n) (defers n) proj₂ scanned P) (go x)
      where
        go : ∀ {k e} → MapT proj₂ (Scan.ScanT annStep z₀ CT) k e → MapT proj₂ (TR (Tab n scanned ρ P)) k e
        go (map-out y)  = map-out (Equivalence.from (scan-tr (3 + leaves n) (defers n) annStep z₀ con P) y)
        go (map-skip y) = map-skip (Equivalence.from (scan-tr (3 + leaves n) (defers n) annStep z₀ con P) y)
        go (map-pin y)  = map-pin (Equivalence.from (scan-tr (3 + leaves n) (defers n) annStep z₀ con P) y)
        go (map-end y)  = map-end (Equivalence.from (scan-tr (3 + leaves n) (defers n) annStep z₀ con P) y)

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
  ann-to : ∀ {k e} → Cut n (annotate s) ρ P k e → AnnRow k e
  ann-to x with sc-to (t-to x)
  ... | (_ , y , v) = ann-of (con-to y) v

  private
    con-ann : ∀ {k e₁} → ConRow k e₁ → Σ (Ev (AIE A)) λ e → Cut n (annotate s) ρ P k e × AEv e₁ e
    con-ann r with sc-fr (con-fr r)
    ... | (e , y , v) = e , t-fr y , v

    rd-row : ∀ {k e₁} → RdRow k e₁ → Work e₁ → Σ (Ev (AIE A)) λ e → Cut n (annotate s) ρ P k e × AEv e₁ e
    rd-row r w = con-ann (c-cat (C.k-lane (rd-fr r) w))

  -- AND EACH OF THESE IS ANNOTATED, a value with some routes: a source
  -- value.
  ann-val : ∀ {l x} → S l (out x) → Σ Routes λ r → Cut n (annotate s) ρ P (l ⊕ [ sub R ]) (out (r , just x))
  ann-val y with rd-row (r-out y) tt
  ... | (_ , z , av) = _ , z

  -- A source skip, or a pin before the end.
  ann-skp : ∀ {l} → S l skip → Cut n (annotate s) ρ P (l ⊕ [ sub R ]) skip
  ann-skp y with rd-row (r-skp y) tt
  ... | (_ , z , as) = z

  ann-pin : ∀ {l r} → S l (pin r) → (∀ {c} → S c end → l ≼ c) → Cut n (annotate s) ρ P (l ⊕ [ sub R ]) skip
  ann-pin y le with rd-row (r-pin y le) tt
  ... | (_ , z , as) = z

  -- The source's end.
  ann-end : ∀ {c} → S c end → Cut n (annotate s) ρ P (c ⊕ [ sub R ] ⊕ [ ix 1 ] ⊕ [ last ]) end
  ann-end y with con-ann (c-cat (C.k-end (rd-fr (r-end y))))
  ... | (_ , z , ae) = z

  -- The echoes.
  ann-brs : ∀ {k e} → S k e → T (inside (P ⊕ [ ix 1 ]) k) → Cut n (annotate s) ρ P (k ⊕ [ ix 0 ]) (pin P)
  ann-brs y i with con-ann (c-brs y i)
  ... | (_ , z , ap) = z

  ann-kep : ∀ {k r} → S k (pin r) → T (not (inside (P ⊕ [ ix 1 ]) k)) → T (inside r k) → Cut n (annotate s) ρ P (k ⊕ [ ix 0 ]) (pin r)
  ann-kep y i j with con-ann (c-kep y i j)
  ... | (_ , z , ap) = z
