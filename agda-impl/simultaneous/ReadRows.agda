{-# OPTIONS --guardedness #-}

-- A READER'S ROWS (`Read.rd-to`), listed at any cut.  A reader of an
-- annotated hot reads the hot's rows, rejoined; folds them to the joins
-- each sends and its emit; and sends the two from two lanes of their
-- own.  So each value of the hot shows its emit in its second lane, its
-- joins, all begins, in its first, and the lanes' plumbing under it,
-- silent; a skip stays; and the reader ends where the hot does, or in
-- its own subscribe if the hot had ended by then.
module simultaneous.ReadRows where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; toℕ; zero; suc)
open import Data.List using (List; []; _∷_; [_]; length; lookup)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-lookup)
open import Data.List.Relation.Unary.All using (All) renaming (lookup to look)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; of; scan; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Unpinned; Rejoin; shown; heard; ended; late; _≺_; _≼_; module Merge; module Scan)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≺-irrefl; ≺-≼-≺; ≺-ext; ≼-or-≻; ≼-split)
open import denotation.Laws.Worlds using (InvAt; ⊕-assoc; ⊕-identityʳ)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.Listing using (listC; listC-ok; UncutEnv)
open import simultaneous.TableKit using (TR; Rows)
open import simultaneous.TablePos using (_⊕ˡ_)
open import simultaneous.TableDen using (DenOf; Admits; tab-at; admits-row)
open import simultaneous.ListTR using (laneD; ent; merge-tr; scan-tr; self-exact; module NthAny; module AccOf)
open import simultaneous.MergeEach using (below-before)
open import simultaneous.OfRows using (OfRow; oi; oe; of-rows)
open import simultaneous.LaneEndSched using (emitAt)
open import simultaneous.AnnRows using (cd-tr)
open import simultaneous.HeldJoin using (jl-in)
open import simultaneous.HeldRead using (JS; js-join; ann-just; ann-none)
open import simultaneous.CombRows using (module EachOf)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; each; each₂; reader; joinStep)

------------------------------------------------------------------------
-- Two lists from each value, from two lanes of their own

module EachTwo {Γ} {X Y : Set} n (f g : X → List Y) (s : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N))
  (D : DenOf ρ) (q : Pos) (ad : Admits D q) (N : ℕ) where

  -- The source.
  O : EmissionSet X
  O = TR (listC (3 + N) n s (ρ N) q)

  data TwRow : Pos → Ev Y → Set where
    t-skip : ∀ {k} → O k skip → TwRow k skip
    t-pin  : ∀ {k r} → O k (pin r) → TwRow k (pin r)
    t-hid  : ∀ {k x m} → O k (out x) → ∀ zs → m ≡ k ⊕ zs → TwRow m skip
    t-fst  : ∀ {k x} → O k (out x) → (i : Fin (length (f x))) → TwRow (k ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ] ⊕ [ ix (toℕ i) ]) (out (lookup (f x) i))
    t-snd  : ∀ {k x} → O k (out x) → (i : Fin (length (g x))) → TwRow (k ⊕ [ ix 1 ] ⊕ [ ix 1 ] ⊕ [ ix 1 ] ⊕ [ ix (toℕ i) ]) (out (lookup (g x) i))
    t-end  : ∀ {k} → O k end → TwRow k end

  private
    module I = InvAt (tab-at n s uρ D ad N)

    pick : X → Bool → List Y
    pick x b = if b then f x else g x

    two : Obs Timeline Γ Bool
    two = of (true ∷ false ∷ [])

    h : X → Obs Timeline Γ Y
    h x = each (pick x) two

    open Merge (laneD (3 + N) n h (ρ N)) O using (JoinT; Done; val; step; opin; oend; opass; lane; lend; lpass; hand; left; run; rend; rpass; rhand)

    LaneT : X → Pos → EmissionSet Y
    LaneT x k = TR (listC (3 + N) n (h x) (ρ N) (k ⊕ [ ix 1 ]))

    data Inner (x : X) (k : Pos) : Pos → Ev Y → Set where
      i-hid : ∀ {m} zs → m ≡ k ⊕ zs → Inner x k m skip
      i-fst : (i : Fin (length (f x))) → Inner x k (k ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ] ⊕ [ ix (toℕ i) ]) (out (lookup (f x) i))
      i-snd : (i : Fin (length (g x))) → Inner x k (k ⊕ [ ix 1 ] ⊕ [ ix 1 ] ⊕ [ ix 1 ] ⊕ [ ix (toℕ i) ]) (out (lookup (g x) i))
      i-end : Inner x k (k ⊕ [ ix 1 ] ⊕ [ last ]) end

    module In {x k} (xo : O k (out x)) = EachOf n (pick x) two uρ D (k ⊕ [ ix 1 ]) (admits-row n s uρ D ad xo) N

    two→ : ∀ {q′ l b} → TR (listC (3 + N) n two (ρ N) q′) l b → OfRow q′ (true ∷ false ∷ []) l b
    two→ {q′} = Equivalence.to (of-rows (3 + N) n (true ∷ false ∷ []) q′)

    two← : ∀ {q′ l b} → OfRow q′ (true ∷ false ∷ []) l b → TR (listC (3 + N) n two (ρ N) q′) l b
    two← {q′} = Equivalence.from (of-rows (3 + N) n (true ∷ false ∷ []) q′)

    in-to : ∀ {x k l e} → O k (out x) → LaneT x k l e → Inner x k l e
    in-to {x} {k} xo y = go (In.ea-to xo y)
      where
        go : ∀ {l e} → In.EaRow xo l e → Inner x k l e
        go (EachOf.e-skip o) with two→ {k ⊕ [ ix 1 ]} o
        ... | ()
        go (EachOf.e-pin o) with two→ {k ⊕ [ ix 1 ]} o
        ... | ()
        go (EachOf.e-in o) with two→ {k ⊕ [ ix 1 ]} o
        ... | oi i = i-hid (ix 1 ∷ ix (toℕ i) ∷ ix 0 ∷ []) (trans (⊕-assoc (k ⊕ [ ix 1 ]) [ ix (toℕ i) ] [ ix 0 ]) (⊕-assoc k [ ix 1 ] (ix (toℕ i) ∷ ix 0 ∷ [])))
        go (EachOf.e-item o i) with two→ {k ⊕ [ ix 1 ]} o
        ... | oi zero       = i-fst i
        ... | oi (suc zero) = i-snd i
        go (EachOf.e-last o) with two→ {k ⊕ [ ix 1 ]} o
        ... | oi i = i-hid (ix 1 ∷ ix (toℕ i) ∷ ix 1 ∷ last ∷ [])
              (trans (cong (_⊕ [ last ]) (trans (⊕-assoc (k ⊕ [ ix 1 ]) [ ix (toℕ i) ] [ ix 1 ]) (⊕-assoc k [ ix 1 ] (ix (toℕ i) ∷ ix 1 ∷ []))))
                (⊕-assoc k (ix 1 ∷ ix (toℕ i) ∷ ix 1 ∷ []) [ last ]))
        go (EachOf.e-end o) with two→ {k ⊕ [ ix 1 ]} o
        ... | oe = i-end

    in-end : ∀ {x k} → O k (out x) → LaneT x k (k ⊕ [ ix 1 ] ⊕ [ last ]) end
    in-end {x} {k} xo = In.ea-fr xo (EachOf.e-end (two← {k ⊕ [ ix 1 ]} oe))

    in-snd : ∀ {x k} → O k (out x) → (i : Fin (length (g x))) → LaneT x k (k ⊕ [ ix 1 ] ⊕ [ ix 1 ] ⊕ [ ix 1 ] ⊕ [ ix (toℕ i) ]) (out (lookup (g x) i))
    in-snd {x} {k} xo i = In.ea-fr xo (EachOf.e-item (two← {k ⊕ [ ix 1 ]} (oi (suc zero))) i)

    before-end : ∀ {k x c} → O k (out x) → O c end → k ≺ c
    before-end {k} {x} {c} xo xc with ≼-or-≻ c k
    ... | inj₂ lt = lt
    ... | inj₁ le with ≼-split {c} {k} le
    ...   | inj₁ lt with I.quiet xc xo lt
    ...     | (_ , () , _)
    before-end {k} {x} {c} xo xc | inj₁ le | inj₂ refl with I.func xo xc
    ... | ()

    lane-early : ∀ {k x c} → O k (out x) → O c end → (k ⊕ [ ix 1 ] ⊕ [ last ]) ≺ c
    lane-early xo xc = below-before (tab-at n s uρ D ad N) xo xc (before-end xo xc) (ix 1) last

    ends-by : ∀ {k} → O k end → Done k
    ends-by {k} xc = (k , xc , ≼-refl {k}) , λ {c} {x} xo _ _ _ → c ⊕ [ ix 1 ] ⊕ [ last ] ,
      (ent (3 + N) n (h x) (uρ N) (c ⊕ [ ix 1 ]) (in-end xo) , ≺-ext (c ⊕ [ ix 1 ]) []) ,
      ≺→≼ {c ⊕ [ ix 1 ] ⊕ [ last ]} {k} (lane-early xo xc)

    no-done : ∀ {k x} → O k (out x) → ¬ Done (k ⊕ [ ix 1 ] ⊕ [ last ])
    no-done {k} xo ((c , xc , le) , _) = ≺-irrefl {k ⊕ [ ix 1 ] ⊕ [ last ]} (≺-≼-≺ {k ⊕ [ ix 1 ] ⊕ [ last ]} {c} {k ⊕ [ ix 1 ] ⊕ [ last ]} (lane-early xo xc) le)

    to′ : ∀ {k e} → JoinT k e → TwRow k e
    to′ (val x)      = t-hid x [ ix 0 ] refl
    to′ (step x)     = t-skip x
    to′ (opin x)     = t-pin x
    to′ (oend x _)   = t-end x
    to′ (opass x nd) = ⊥-elim (nd (ends-by x))
    to′ (lane x _ ((y , _) , _) _ w) with in-to x y
    ... | i-hid zs eq = t-hid x zs eq
    ... | i-fst i     = t-fst x i
    ... | i-snd i     = t-snd x i
    ... | i-end       = ⊥-elim w
    to′ (lend x _ ((y , _) , _) _ _ d) with in-to x y
    ... | i-end = ⊥-elim (no-done x d)
    to′ (lpass {q = k} x _ ((y , _) , _) _ _ _) with in-to x y
    ... | i-end = t-hid x (ix 1 ∷ last ∷ []) (⊕-assoc k [ ix 1 ] [ last ])
    to′ (hand _ _ _ _ ())
    to′ (left x _ ((y , _) , _) _ _) with in-to x y
    ... | ()
    to′ (run () _)
    to′ (rend () _ _)
    to′ (rpass () _ _)
    to′ (rhand () _)

    Two : EmissionSet Y
    Two = TR (listC (3 + N) n (each₂ f g s) (ρ N) q)

    fr′ : ∀ {k e} → JoinT k e → Two k e
    fr′ = Equivalence.from (merge-tr (3 + N) n h s (uρ N) q)

  tw-to : ∀ {k e} → TR (listC (3 + N) n (each₂ f g s) (ρ N) q) k e → TwRow k e
  tw-to x = to′ (Equivalence.to (merge-tr (3 + N) n h s (uρ N) q) x)

  tw-skip : ∀ {k} → O k skip → TR (listC (3 + N) n (each₂ f g s) (ρ N) q) k skip
  tw-skip x = fr′ (step x)

  tw-end : ∀ {k} → O k end → TR (listC (3 + N) n (each₂ f g s) (ρ N) q) k end
  tw-end x = fr′ (oend x (ends-by x))

  tw-snd : ∀ {k x} → O k (out x) → (i : Fin (length (g x)))
         → TR (listC (3 + N) n (each₂ f g s) (ρ N) q) (k ⊕ [ ix 1 ] ⊕ [ ix 1 ] ⊕ [ ix 1 ] ⊕ [ ix (toℕ i) ]) (out (lookup (g x) i))
  tw-snd {k} {x} xo i = fr′ (lane xo tt (ent (3 + N) n (h x) (uρ N) (k ⊕ [ ix 1 ]) (in-snd xo i) , past) (λ ()) tt)
    where
      past : (k ⊕ [ ix 1 ]) ≺ (k ⊕ [ ix 1 ] ⊕ [ ix 1 ] ⊕ [ ix 1 ] ⊕ [ ix (toℕ i) ])
      past = subst ((k ⊕ [ ix 1 ]) ≺_) (sym (trans (cong (_⊕ [ ix (toℕ i) ]) (⊕-assoc (k ⊕ [ ix 1 ]) [ ix 1 ] [ ix 1 ])) (⊕-assoc (k ⊕ [ ix 1 ]) (ix 1 ∷ ix 1 ∷ []) [ ix (toℕ i) ])))
               (≺-ext (k ⊕ [ ix 1 ]) (ix 1 ∷ ix (toℕ i) ∷ []))

------------------------------------------------------------------------
-- The reader

-- What a reader sends of itself: a begin.
Begin : ∀ {A} → IE A → Set
Begin x = Σ Pos λ m → x ≡ instEmit (mark begin) m

private
  fst-begin : ∀ {A} (st : JS A) a i → Begin (lookup (proj₁ (proj₂ (joinStep st a))) i)
  fst-begin st (r , just x)  i = _ , proj₁ (jl-in r (out x) (js-join st r (just x) ann-just (∈-lookup i)))
  fst-begin st (r , nothing) i = _ , proj₁ (jl-in r end (js-join st r nothing ann-none (∈-lookup i)))

  snd-just : ∀ {A} (st : JS A) r x → proj₂ (proj₂ (joinStep st (r , just x))) ≡ x ∷ []
  snd-just (true , _)  r x = refl
  snd-just (false , _) r x = refl

  snd-none : ∀ {A} (st : JS A) r → proj₂ (proj₂ (joinStep st (r , nothing))) ≡ []
  snd-none (true , _)  r = refl
  snd-none (false , _) r = refl

  only : ∀ {X : Set} {l : List X} {x} → l ≡ x ∷ [] → (i : Fin (length l)) → toℕ i ≡ 0 × lookup l i ≡ x
  only refl zero = refl , refl

  the : ∀ {X : Set} {l : List X} {x} → l ≡ x ∷ [] → Fin (length l)
  the refl = zero

  none : ∀ {X : Set} {l : List X} → l ≡ [] → Fin (length l) → ⊥
  none refl ()

module Read {Γ} {A : Set} n (i : AIE A ∈ Γ) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N))
  (D : DenOf ρ) (q : Pos) (ad : Admits D q) (N : ℕ) where

  -- The hot, rejoined.
  Rj : EmissionSet (AIE A)
  Rj = Rejoin q (Rows (look (ρ N) i))

  data RdRow : Pos → Ev (IE A) → Set where
    r-emit : ∀ {k r x} → Rj k (out (r , just x)) → RdRow (emitAt k) (out x)
    r-hid  : ∀ {k e m} → Rj k e → Unpinned e → ¬ e ≡ end → ∀ zs → m ≡ k ⊕ zs → RdRow m skip
    r-join : ∀ {k e m x} → Rj k e → ∀ zs → m ≡ k ⊕ zs → Begin x → RdRow m (out x)
    r-end  : ∀ {k} → Rj k end → RdRow k end

  private
    z₀ : JS A
    z₀ = true , ([] , [])

    C : EmissionSet (AIE A)
    C = TR (listC (3 + N) n (connected i) (ρ N) q)

    c→ : ∀ {k e} → C k e → Rj k e
    c→ = Equivalence.to (cd-tr (3 + N) n i (uρ N) q)

    c← : ∀ {k e} → Rj k e → C k e
    c← = Equivalence.from (cd-tr (3 + N) n i (uρ N) q)

    sc : Obs Timeline Γ (JS A)
    sc = scan joinStep z₀ (connected i)

    module E = EachTwo n (λ x → proj₁ (proj₂ x)) (λ x → proj₂ (proj₂ x)) sc uρ D q ad N

    sc→ : ∀ {k e} → E.O k e → Scan.ScanT joinStep z₀ C k e
    sc→ = Equivalence.to (scan-tr (3 + N) n joinStep z₀ (connected i) (uρ N) q)

    sc← : ∀ {k e} → Scan.ScanT joinStep z₀ C k e → E.O k e
    sc← = Equivalence.from (scan-tr (3 + N) n joinStep z₀ (connected i) (uρ N) q)

    acc-val : ∀ {k b} → Scan.Acc joinStep z₀ C k b → Σ (AIE A) λ a → Σ (JS A) λ st → C k (out a) × b ≡ joinStep st a
    acc-val (Scan.acc₀ {a = a} x _)             = a , z₀ , x , refl
    acc-val (Scan.acc {b = b} {a′ = a} _ x _ _) = a , b , x , refl

    o-val : ∀ {k b} → E.O k (out b) → Σ (AIE A) λ a → Σ (JS A) λ st → C k (out a) × b ≡ joinStep st a
    o-val o with sc→ o
    ... | Scan.sval A′ = acc-val A′

    -- the emit's place, spelt label by label
    at≡ : ∀ k → k ⊕ [ ix 1 ] ⊕ [ ix 1 ] ⊕ [ ix 1 ] ⊕ [ ix 0 ] ≡ emitAt k
    at≡ k = refl

    go : ∀ {k e} → E.TwRow k e → RdRow k e
    go (E.t-skip {k} o) with sc→ o
    ... | Scan.sstep x = r-hid (c→ x) tt (λ ()) [] (sym (⊕-identityʳ k))
    go (E.t-pin o) with sc→ o
    ... | Scan.spin x with c→ x
    ...   | shown _ () _
    go (E.t-hid o zs eq) with o-val o
    ... | _ , _ , x , _ = r-hid (c→ x) tt (λ ()) zs eq
    go (E.t-fst {k} o i) with o-val o
    ... | a , st , x , refl = r-join (c→ x) (ix 1 ∷ ix 0 ∷ ix 1 ∷ ix (toℕ i) ∷ []) (four k (ix 1) (ix 0) (ix 1) (ix (toℕ i))) (fst-begin st a i)
      where
        four : ∀ k a b c d → k ⊕ [ a ] ⊕ [ b ] ⊕ [ c ] ⊕ [ d ] ≡ k ⊕ (a ∷ b ∷ c ∷ d ∷ [])
        four k a b c d = trans (cong (λ z → z ⊕ [ c ] ⊕ [ d ]) (⊕-assoc k [ a ] [ b ])) (trans (cong (_⊕ [ d ]) (⊕-assoc k (a ∷ b ∷ []) [ c ])) (⊕-assoc k (a ∷ b ∷ c ∷ []) [ d ]))
    go (E.t-snd {k} o i) with o-val o
    ... | (r , nothing) , st , x , refl = ⊥-elim (none (snd-none st r) i)
    ... | (r , just y) , st , x , refl =
      let (iz , yy) = only (snd-just st r y) i in
      subst₂ RdRow (cong (λ j → k ⊕ [ ix 1 ] ⊕ [ ix 1 ] ⊕ [ ix 1 ] ⊕ [ ix j ]) (sym iz)) (cong out (sym yy)) (subst (λ z → RdRow z (out y)) (sym (at≡ k)) (r-emit (c→ x)))
    go (E.t-end o) with sc→ o
    ... | Scan.send x = r-end (c→ x)

  -- EVERY READER ROW IS ONE OF THESE.
  rd-to : ∀ {k e} → TR (listC (3 + N) n (reader (connected i)) (ρ N) q) k e → RdRow k e
  rd-to y = go (E.tw-to y)

  -- AND SHOWN: a value's emit,
  rd-emit : ∀ {k r x} → Rj k (out (r , just x)) → TR (listC (3 + N) n (reader (connected i)) (ρ N) q) (emitAt k) (out x)
  rd-emit {k} {r} {x} y with listC-ok (3 + N) n (connected i) (uρ N) q
  ... | (L , eq , u) with NthAny.nth-any (self-exact eq u) (c← y)
  ...   | (_ , nt) with AccOf.acc-of joinStep z₀ C nt
  ...     | (b , A′) =
    let is = snd-just b r x
        (iz , yy) = only is (the is) in
    subst₂ (TR (listC (3 + N) n (reader (connected i)) (ρ N) q)) (trans (cong (λ j → k ⊕ [ ix 1 ] ⊕ [ ix 1 ] ⊕ [ ix 1 ] ⊕ [ ix j ]) iz) (at≡ k)) (cong out yy)
      (E.tw-snd (sc← (Scan.sval A′)) (the is))

  -- a skip,
  rd-skip : ∀ {k} → Rj k skip → TR (listC (3 + N) n (reader (connected i)) (ρ N) q) k skip
  rd-skip y = E.tw-skip (sc← (Scan.sstep (c← y)))

  -- the end.
  rd-end : ∀ {k} → Rj k end → TR (listC (3 + N) n (reader (connected i)) (ρ N) q) k end
  rd-end y = E.tw-end (sc← (Scan.send (c← y)))
