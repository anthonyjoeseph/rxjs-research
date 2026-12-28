{-# OPTIONS --safe --guardedness #-}

-- THE POSITION MAP, PER SUBTERM.  A subterm's plain cuts and its
-- elaborated cuts, subscribed at `s` and `s*`, correspond along a map of
-- positions per cut (`Rel`), read off the cuts' tables and never
-- asserted: the map, the late placement, the correspondence of the two
-- tables at each cut, and that the elaborated overruns only where the
-- plain does.  `rel` builds the record by recursion over the tree,
-- each former's case from its children's, in any environment whose hots
-- are related as the record relates them (`simultaneous.TableEnv`): a
-- `connected` meets its hot through the environment, and a `connect`
-- relates the plain hot to its annotated, read one for its body.
--
-- Each case touches only its own operator: a one-to-one former carries
-- its child's record through its operator's table (`map-tab`,
-- `scan-tab`, `take-tab`, `defer-tab`) and its child's order facts
-- through the rows it keeps; `flatMap` and `connect` take their
-- children's records for every environment, so their cases never unfold
-- a child's elaboration.  The cuts are at least three rows deep, past
-- the elaboration's own leaves.
module simultaneous.TableRel where

open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (≤-reflexive)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; Later; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; From; fixed; fresh)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (bind; scanRows; mapRows)
open import Data.Maybe using (Maybe; just)
open import simultaneous.SObs using (SObs; fixedˢ; plain; plainˡ; lone; ext; module Elaborate)
open import simultaneous.Listing using (UncutEnv; listC; listC-ok; listC-at)
open import simultaneous.TableCorr using (Side; Rel; module Rel; same)
open import denotation.Up using (up)
open import simultaneous.TablePos using (Ren; Tab; Tab*; alike-l; alike-r; _⊕ˡ_)
open import simultaneous.TableDen using (Maps; Aligned; aligned-⊕; Admits; admits-step; admits-wk)
open import simultaneous.TableFair using (LinkedOn; linked-on)
open import simultaneous.TableEnv using (out-at; Out; EnvR; maps; lw; lw*; hot; Full)
open import simultaneous.TableMap using (map-tab)
open import simultaneous.PlaceRest using (map-order; scan-order)
open import simultaneous.TakeRest using (take-order)
open import simultaneous.TableTake using (take-tab; take-hears)
open import simultaneous.TableScan using (scan-tab)
open import simultaneous.TableDefer using (Deferred; defer-tab)
open import simultaneous.DeferRest using (defer-order)
open import simultaneous.TableSide using (tab-side; side-at)
open import simultaneous.TableSpin using (spin-tab; spin-order)
open import simultaneous.TableOf using (of-tab)
open import simultaneous.BurstRest using (of-order)
open import simultaneous.TableCold using (cold-tab; cold-order; linked-ticks)
open import simultaneous.LayerRest using (flat-rel)
open import simultaneous.TableFlat using (if-≡)
open import simultaneous.TableHot using (annZs; module ConnEnv)
open import simultaneous.ConnOld using (lk-tail)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.ConnCx using (ConnCx)
open import simultaneous.ConnRecord using (module ConnRec)
open import simultaneous.ConnOrder using (module ConnOrd)
open import simultaneous.InstEmit using (instEmit; value; begin)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; passes; mapIE; scanIE; marked)

------------------------------------------------------------------------
-- The connect

-- THE CONNECT'S CHILDREN: the source's record, two labels down, and the
-- body's, in the scope the source's hot extends.
module ConnRel {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) (Fs : Full n s) (Fb : Full n b)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*) {Sp} (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
  module CE = ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  module C  = Conn n s b ρ uρ ρι ρ* uρ* env p p* a a*

  -- The source's and the body's alignments and links, named so two
  -- environments' relations compare argument by argument.
  alS : Aligned (maps env) ρ Sp (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
  alS i N = alike-r (alike-r (alike-l (al i N) (ix 1) (λ _ _ ())) (ix 1)) (ix 1)

  lkS : LinkedOn (maps env) ρ Sp (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
  lkS = linked-on {Ψ = maps env} {y = p} {y* = p*} (ix 1 ∷ []) (ix 1 ∷ ix 1 ∷ []) lk

  Rs : CE.Src Sp
  Rs = Fs ρ uρ ρι ρ* uρ* env (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
         (admits-step (lw env) a) (admits-step (lw* env) (admits-step (lw* env) a*)) alS lkS

  lkB : LinkedOn (CE.Ψ′ Rs) CE.ρ′ Sp (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  lkB = ConnFair.body-lk n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk

  Ob : Out n b CE.ρ′ CE.uρ′ (ext ρι) CE.ρ*′ CE.uρ*′ (CE.Ψ′ Rs) Sp CE.D′ CE.D*′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  Ob = Fb CE.ρ′ CE.uρ′ (ext ρι) CE.ρ*′ CE.uρ*′ (C.env′ Rs al lk) (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
         CE.body-ad CE.body-ad* (C.al′ Rs al lk) lkB

  -- What the connect is proven from, as one record.
  cx : ConnCx Γ A B
  cx = record { n = n ; s = s ; b = b ; ρ = ρ ; uρ = uρ ; ρι = ρι ; ρ* = ρ* ; uρ* = uρ* ; env = env ; p = p ; p* = p*
              ; a = a ; a* = a* ; Rs = Rs ; Ob = Ob ; al = al ; lk = lk }

conn-rel : ∀ {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) → Full n s → Full n b → Full n (connect s b)
conn-rel {Γ} {A} n s b Fs Fb ρ uρ {Δ} ρι ρ* uρ* env p p* a a* {Sp} al lk =
  out (ConnRec.ct-rel cx) (ConnOrd.conn-order cx) (λ h → h)
  where open ConnRel n s b Fs Fb ρ uρ ρι ρ* uρ* env p p* a a* {Sp} al lk

------------------------------------------------------------------------
-- The one-to-one formers and `defer`, over any child

-- An elaborated scan's listings: its state scanned, then read off.
scanned-at : ∀ {Δ A B} n (f : B → A → B) z (s : Obs Timeline Δ (IE A)) (ρ : ℕ → All Tb.Listed Δ) p
           → (λ N → listC (3 + N) n (map proj₂ (scan (scanIE f) (z , marked begin) s)) (ρ N) p)
             ≡ (λ N → bind (bind (listC (3 + N) n s (ρ N) p) λ l → just (scanRows (scanIE f) (z , marked begin) l)) λ l → just (mapRows proj₂ l))
scanned-at n f z s ρ p = trans (listC-at (3 +_) n (map proj₂ (scan (scanIE f) (z , marked begin) s)) ρ p)
  (cong (λ (L : ℕ → Maybe (Tb.Listed _)) N → bind (L N) λ l → just (mapRows proj₂ l)) (listC-at (3 +_) n (scan (scanIE f) (z , marked begin) s) ρ p))

opaque
  map-rel : ∀ {Γ A B} n (f : A → B) (s : Obs Timeline Γ A) → Full n s → Full n (map f s)
  map-rel n f s Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let O  = Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk
        e  = listC-at (3 +_) n (map f s) ρ p
        e* = listC-at (3 +_) n (map (mapIE f) (elab ρι s)) ρ* p*
        S  = side-at e (tab-side n (map f s) ρ uρ (lw env) p a)
        S* = side-at e* (tab-side n (elab ρι (map f s)) ρ* uρ* (lw* env) p* a*)
    in out-at e e* (map-tab f (Out.rel O) S S*) (λ v → v) (λ v → v) (map-order f (Out.rel O) S S* (Out.rest O)) (Out.hears O)

  scan-rel : ∀ {Γ A B} n (f : B → A → B) (z : B) (s : Obs Timeline Γ A) → Full n s → Full n (scan f z s)
  scan-rel n f z s Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let O  = Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk
        e  = listC-at (3 +_) n (scan f z s) ρ p
        e* = scanned-at n f z (elab ρι s) ρ* p*
        S  = side-at e (tab-side n (scan f z s) ρ uρ (lw env) p a)
        S* = side-at e* (tab-side n (elab ρι (scan f z s)) ρ* uρ* (lw* env) p* a*)
        uP = λ N → listC-ok (3 + N) n s (uρ N) p
        uQ = λ N → listC-ok (3 + N) n (elab ρι s) (uρ* N) p*
    in out-at e e* (scan-tab f z (Out.rel O) uP uQ S S*) (λ v → v) (λ v → v) (scan-order f z (Out.rel O) uP uQ S S* (Out.rest O)) (Out.hears O)

  take-rel : ∀ {Γ A} n i (q : A → Bool) (s : Obs Timeline Γ A) → Full n s → Full n (takeWhile i q s)
  take-rel n i q s Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let O  = Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk
        e  = listC-at (3 +_) n (takeWhile i q s) ρ p
        e* = listC-at (3 +_) n (takeWhile i (passes q) (elab ρι s)) ρ* p*
        S  = side-at e (tab-side n (takeWhile i q s) ρ uρ (lw env) p a)
        S* = side-at e* (tab-side n (elab ρι (takeWhile i q s)) ρ* uρ* (lw* env) p* a*)
    in out-at e e* (take-tab i q (Out.rel O) S S*) (λ v → v) (λ v → v) (take-order i q (Out.rel O) S S* (Out.rest O)) (λ h → Out.hears O (take-hears i q (Out.rel O) S S* h))

-- THE DEFER'S BODY, one label down.
module DeferRel {Γ A} n (l : Later Timeline Γ A) (Fl : Full n (Later.force l))
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*) {Sp} (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where

  al₁ : Aligned (maps env) ρ Sp (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
  al₁ = aligned-⊕ {Ψ = maps env} {ρ = ρ} al (ix 1) (ix 1) (λ ())

  lk₁ : LinkedOn (maps env) ρ Sp (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
  lk₁ = linked-on {Ψ = maps env} {y = p} {y* = p*} (ix 1 ∷ []) (ix 1 ∷ []) lk

  O : Out n (Later.force l) ρ uρ ρι ρ* uρ* (maps env) Sp (lw env) (lw* env) (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
  O = Fl ρ uρ ρι ρ* uρ* env (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ]) (admits-step (lw env) a) (admits-step (lw* env) a*) al₁ lk₁

  S : Side (Deferred p (Tab n (Later.force l) ρ (p ⊕ [ ix 1 ]))) p
  S = side-at (listC-at (3 +_) (suc n) (defer l) ρ p) (tab-side (suc n) (defer l) ρ uρ (lw env) p a)

  S* : Side (Deferred p* (Tab* n ρι (Later.force l) ρ* (p* ⊕ [ ix 1 ]))) p*
  S* = side-at (listC-at (3 +_) (suc n) (elab ρι (defer l)) ρ* p*) (tab-side (suc n) (elab ρι (defer l)) ρ* uρ* (lw* env) p* a*)

opaque
  defer-rel : ∀ {Γ A} n (l : Later Timeline Γ A) → Full n (Later.force l) → Full (suc n) (defer l)
  defer-rel n l Fl ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    out-at (listC-at (3 +_) (suc n) (defer l) ρ p) (listC-at (3 +_) (suc n) (elab ρι (defer l)) ρ* p*) (defer-tab p p* (Out.rel O) S S*) (λ v → v) (λ v → v) (defer-order p p* (Out.rel O) S S* (Out.rest O) lk) (Out.hears O)
    where open DeferRel n l Fl ρ uρ ρι ρ* uρ* env p p* a a* al lk

------------------------------------------------------------------------
-- The leaves, whose maps read no environment

opaque
  cold-rel : ∀ {Γ A} n (m : From A 0) → Full {Γ} n (plain (cold (fixedˢ m)))
  cold-rel n m ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let e  = listC-at (3 +_) n (cold (fixed m)) ρ p
        S  = side-at e (tab-side n (cold (fixed m)) ρ uρ (lw env) p a)
        S* = tab-side n (elab ρι (cold (fixed m))) ρ* uρ* (lw* env) p* a*
    in out-at e refl (cold-tab m n ρ* uρ* (lw* env) p p* a* (linked-ticks {Ψ = maps env} {ρ} lk) S S*) (λ v → v) (λ v → v) (cold-order m n ρ* uρ* (lw* env) (maps env) p p* a* al lk S S*) (λ ())

  of-rel : ∀ {Γ A} n (xs : List A) → Full {Γ} n (of xs)
  of-rel n xs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let e  = listC-at (3 +_) n (of xs) ρ p
        e* = listC-at (3 +_) n (elab ρι (of xs)) ρ* p*
        S  = side-at e (tab-side n (of xs) ρ uρ (lw env) p a)
        S* = side-at e* (tab-side n (elab ρι (of xs)) ρ* uρ* (lw* env) p* a*)
    in out-at e e* (of-tab xs (λ x → instEmit (value x) root) (λ _ → refl) p p* S S*) (λ ()) (λ ()) (of-order xs _ _ (maps env) ρ p p* S S* al lk) (λ ())

  empty-rel : ∀ {Γ A} n → Full {Γ} {A} n empty
  empty-rel n ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let e  = listC-at (3 +_) n empty ρ p
        e* = listC-at (3 +_) n empty ρ* p*
        S  = side-at e (tab-side n empty ρ uρ (lw env) p a)
        S* = side-at e* (tab-side n empty ρ* uρ* (lw* env) p* a*)
    in out-at e e* (of-tab [] (λ x → instEmit (value x) root) (λ _ → refl) p p* S S*) (λ ()) (λ ()) (of-order [] _ _ (maps env) ρ p p* S S* al lk) (λ ())

  spin-rel : ∀ {Γ A} (l : Later Timeline Γ A) → Full zero (defer l)
  spin-rel l ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let e  = listC-at (3 +_) zero (defer l) ρ p
        e* = listC-at (3 +_) zero (elab ρι (defer l)) ρ* p*
        S  = side-at e (tab-side zero (defer l) ρ uρ (lw env) p a)
        S* = side-at e* (tab-side zero (elab ρι (defer l)) ρ* uρ* (lw* env) p* a*)
        le = λ N → ≤-reflexive (sym (linked-ticks {Ψ = maps env} {ρ} lk N))
    in out-at e e* (spin-tab p p* S S* le) (λ v → v) (λ v → v) (spin-order (maps env) ρ p p* S S* le al lk) (λ ())

------------------------------------------------------------------------
-- Every author subterm

-- EVERY AUTHOR SUBTERM'S CUTS CORRESPOND.  An author's cold only: a
-- `fresh` cold emits the position it is subscribed at, and its
-- elaboration is subscribed deeper, so no map matches its value to the
-- plain one.
rel : ∀ {Γ A} n (o : SObs Γ A) → Full n (plain o)

rel n (cold (fixedˢ m)) = cold-rel n m
rel n empty             = empty-rel n
rel n (of xs)           = of-rel n xs
rel n (map f s)         = map-rel n f (plain s) (rel n s)
rel n (scan f z s)      = scan-rel n f z (plain s) (rel n s)
rel n (takeWhile i q s) = take-rel n i q (plain s) (rel n s)
rel n (flatMap op f s)  = flat-rel n op (λ a → plain (f a)) (plain s) (rel n s) (λ a → rel n (f a))
rel n (connect s b)     = conn-rel n (plain s) (plain b) (rel n s) (rel n b)
rel n (connected i)     ρ uρ ρι ρ* uρ* env p p* a a* al lk = hot env i uρ uρ* n p p* a a* al lk
rel zero    (defer l)   = spin-rel (plainˡ l)
rel (suc n) (defer l)   = defer-rel n (plainˡ l) (rel n (Later.force l))
