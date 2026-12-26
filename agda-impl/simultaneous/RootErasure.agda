{-# OPTIONS --safe --guardedness #-}

-- THE ERASURE OVER CUT TABLES.  At each approximant, the elaborated run
-- attributes the plain one (`erasing`), read off finite tables: a row
-- with finitely many rows before it is a row of a cut program deep
-- enough (`denotation.Laws.Cut.cut-ne`), the cut program's rows are its
-- table's (`simultaneous.Listing.listC-exact`), and the two programs'
-- tables at one cut correspond along a map of positions
-- (`simultaneous.TableCorr.Corr`).
--
-- AN IMAGE IS READ OFF A CUT CLEAR OF ITS ROW (`Img`): one with every
-- boundary past the row.  Clear on one side is clear on the other
-- (`simultaneous.RootSame`), a clear cut agrees with the run
-- (`plain-run`, `elab-run`), and a cut deep enough is clear of a row with
-- few before it (`plain-deep`, `elab-deep`).
--
-- One row may have several images, one per clear cut.  What the
-- attribution reads of them holds at any two: a told row's agree, and any
-- row's lie in one instant.
--
-- DEAD ROUTE: the erasure as an invariant over the emission sets
--   themselves, by induction on the program, with no cut.  A row is a
--   run's only past finitely many rows (`Truncate`), and an open subterm
--   cannot decide that from its own few rows: a lane reading a hot past
--   an accumulation a takeWhile hid from it meets a later row iff the
--   accumulation is finite, so a scan over that lane and a timer has a
--   row at the timer whose state decides it.  An image is then
--   constructive only where the environment is listed, and a listing
--   exists only for a closed program cut finite.  A classical image
--   (`¬¬`) is not made constructive at the root by search: a value's
--   match is not decidable at an arbitrary value type.
-- RECOVERY: git show 5da952e2^ restores that route, its switch cut proven.
module simultaneous.RootErasure where

open import Data.Bool using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using ([])
import Data.List.Relation.Unary.Any as Any
open import Data.Maybe using (just)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; _<_; _⊔_; _+_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; m≤n+m; ≤-refl; ≤-trans; ≤-total; n≤1+n; ≤⇒≤′; ≤′⇒≤)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; _≟ⁱ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; skip; end; pin; Unpinned; EmissionSet; Few; _≺_; _≼_; enter; approx)
open import denotation.Laws.Modulus using (AgreeTo; upto; ≼-refl; ≺→≼; ≼-split; ≼-or-≻; ≺-irrefl; ≺-absurd; AgreeTo-trans; AgreeTo-sym)
open import denotation.Laws.Count using (AgC-sym; ag-cnt)
open import denotation.Laws.Cut using (capprox; cut-ne)
open import denotation.Laws.Worlds using (⊑-refl; Shows; Ok; Hots; module InvAt)
open import denotation.Laws.Shows using (k-shows; ∈-stable; few-down)
open import denotation.Laws.ShowsEv using (sk-approx)
open import denotation.Laws using (inv-approx)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact.Base using (Exact; sound; complete)
open import quickcheck.Tabled.Exact using ([])
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Instants using (_≺ⁱ_; triⁱ; frame-least; ≺-instant; instant-≺)
open import simultaneous.Relations using (Spent)
open import simultaneous.Listing using (Listing; listed-ag; listed-exact; listC; listC-ok; listC-exact)
open import simultaneous.Attribution using (Live; Every; One; Reads; Shown)
open import simultaneous.Attributed using (Attribution; Into; Told; Apart)
open import simultaneous.TableCorr using (Corr; Rel; module Rel; keys; in-keys; rel-put-pull) renaming (Every to Everyᶜ)
open import simultaneous.TableKit using (Rows; TR; M; ag-≃)
open import simultaneous.Horizon using (module Cuts)
open import simultaneous.HorizonCorr using (module Inter)
open import simultaneous.RootDeep using (few-clear; ok-root)
open import simultaneous.RootLead using (module Lead)
open import simultaneous.RootSame using (module Same)
open import simultaneous.TableTop using (Top; module Top; core₀)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; elaborate)

-- An approximant shows its hangs (`denotation.Laws.ShowsEv.sk-approx`).
shows-approx : ∀ {X} n (R : Obs Timeline [] X) {p} → Ok (Hots []) p → Shows (enter (approx n R []) p)
shows-approx n R {p} ok = k-shows (λ m → sk-approx m n R [] (λ ()) p ok)

-- Where every reached row before a position is listed, every row is: it
-- has few rows before it, not not, and membership is decidable.
reached-few : ∀ {X} n (R : Obs Timeline [] X) {p} → Ok (Hots []) p → ∀ q (ls : List Pos)
            → (∀ {y e} → enter (approx n R []) p y e → y ≺ q → Few (enter (approx n R []) p) y → y ∈ ls)
            → Few (enter (approx n R []) p) q
reached-few n R ok q ls h = ls , λ {y} x yq → ∈-stable λ ¬in →
  shows-approx n R ok {q} (ls , λ x′ fy yv → h x′ yv fy) λ fq → ¬in (h x yq (few-down fq (≺→≼ {y} {q} yq)))

-- Where every reached row is listed, every row is.
every-listed : ∀ {X} n (R : Obs Timeline [] X) {p} → Ok (Hots []) p → (ls : List Pos)
             → (∀ {y e} → enter (approx n R []) p y e → Few (enter (approx n R []) p) y → y ∈ ls)
             → ∀ {y e} → enter (approx n R []) p y e → y ∈ ls
every-listed n R ok ls h {y} x = ∈-stable λ ¬in → shows-approx n R ok {y} (ls , λ x′ fy _ → h x′ fy) λ fy → ¬in (h x fy)

-- Lists kept for each cut up to one.
module _ (f : ℕ → List Pos) where
  up-to : ℕ → List Pos
  up-to zero    = f zero
  up-to (suc M) = f (suc M) ++ up-to M

  in-up : ∀ {N M k} → N ≤ M → k ∈ f N → k ∈ up-to M
  in-up {M = zero}  z≤n x = x
  in-up {N} {suc M} le x with ≤⇒≤′ le
  ... | ≤′-refl    = ∈-++⁺ˡ x
  ... | ≤′-step le′ = ∈-++⁺ʳ (f (suc M)) (in-up (≤′⇒≤ le′) x)

-- A closed program's run, and its cuts at least three rows deep: past the
-- elaboration's own leaves.
module Cut (n : ℕ) {X : Set} (R : Obs Timeline [] X) (p : Pos) (ok : Ok (Hots []) p) where
  a : EmissionSet X
  a = enter (approx n R []) p

  -- A cut's table.
  At-cut : ℕ → EmissionSet X
  At-cut N = TR (listC (3 + N) n R [] p)

  private
    c : ℕ → EmissionSet X
    c N = enter (capprox (3 + N) n R []) p

    L : ℕ → Tb.Listed X
    L N = proj₁ (listC-ok (3 + N) n R tt p)

    ex : ∀ N → Exact (L N) (c N)
    ex N = listC-exact (3 + N) n R [] p (proj₁ (proj₂ (listC-ok (3 + N) n R tt p))) (proj₂ (proj₂ (listC-ok (3 + N) n R tt p)))

    eq : ∀ N → listC (3 + N) n R [] p ≡ just (L N)
    eq N = proj₁ (proj₂ (listC-ok (3 + N) n R tt p))

    c→ : ∀ {N k e} → c N k e → At-cut N k e
    c→ {N} x = L N , eq N , complete (ex N) x

    →c : ∀ {N k e} → At-cut N k e → c N k e
    →c {N} {k} {e} (L′ , q , r) = sound (ex N) (subst (λ l → Rows l k e) (just-injective (trans (sym q) (eq N))) r)

  -- A row with finitely many rows before it lies where every cut deep
  -- enough agrees.
  bound : ∀ {q} → Few a q → ℕ
  bound (ks , _) = suc (suc (length ks))

  cut-at : ∀ {q} (fw : Few a q) {N} → bound fw ≤ N → AgreeTo q a (At-cut N)
  cut-at {q} (ks , few) {N} le = ag-≃ (λ x → x) (λ x → x) (c→ {N}) (→c {N})
    (ag-cnt (AgC-sym (cut-ne {m = length ks} {3 + N} (≤-trans le (m≤n+m N 3)) n R [] (λ ()) p ok)) q
      (inj₁ (ks , ≤-refl , λ x lt → inj₂ (Any.map (λ { refl → ⊑-refl _ }) (few x lt)))))

  -- Where every deeper cut agrees with this one up to `l`, the run does,
  -- every reached row before `l` the cut's.
  agree-at : ∀ {N l} → (∀ {N′} → N ≤ N′ → AgreeTo l (At-cut N) (At-cut N′)) → AgreeTo l a (At-cut N)
  agree-at {N} {l} st = AgreeTo-trans (cut-at fq (m≤m⊔n (bound fq) N)) (AgreeTo-sym (st (m≤n⊔m (bound fq) N)))
    where
      fq : Few a l
      fq = reached-few n R ok l (keys (listC (3 + N) n R [] p)) λ {y} {e} x yl fy →
        let x′ = proj₁ (upto (cut-at fy {bound fy ⊔ N} (m≤m⊔n (bound fy) N)) {y} {e} (≼-refl {y})) x
        in in-keys (proj₂ (upto (st (m≤n⊔m (bound fy) N)) {y} {e} (≺→≼ {y} {l} yl)) x′)

  -- WHEREVER FINITELY MANY ROWS PRECEDE, THEY ARE LISTED, off a deep cut.
  listing : Listing a
  listing {q} fw = listed-ag (ag-≃ (λ x → x) (λ x → x) (→c {bound fw}) (c→ {bound fw}) (cut-at fw ≤-refl)) (listed-exact (ex (bound fw)) q)

-- A row that is not a pin is at or before every end.
live-plain : ∀ n {A : Set} (R : Obs Timeline [] A) {k e} → enter (approx n R []) root k e → Unpinned e → Live (enter (approx n R []) root) k
live-plain n R tk up {c} tc ck with InvAt.quiet (inv-approx n R [] (λ ()) root (tt , λ ())) tc tk ck
... | r , refl , _ = up

module Erased (n : ℕ) {A : Set} (P : Obs Timeline [] A) (Q : Obs Timeline [] (IE A)) (top : Top n P Q core₀) where
  t : EmissionSet A
  t = enter (approx n P []) root

  u : EmissionSet (IE A)
  u = enter (approx n Q []) core₀

  module CP = Cut n P root (tt , λ ())
  module CQ = Cut n Q core₀ (tt , λ ())

  open Top top using (deaf) renaming (rel to R)
  open Rel R using (φ; Put; Late; bk; in-bk; pb-few; bounded; bounded*; bcorr) renaming (corr to C)
  open Same R deaf
  open Lead n P top

  ------------------------------------------------------------------------
  -- Clear cuts and the runs

  -- A cut agrees with the run before its boundaries.
  plain-run : ∀ {N q} → ClP N q → AgreeTo q t (cP N)
  plain-run {N} {q} cl = CP.agree-at (Cuts.Bounded.fwd bounded {N} {q} cl)

  elab-run : ∀ {N q} → ClQ N q → AgreeTo q u (cQ N)
  elab-run {N} {q} cl = CQ.agree-at (Cuts.Bounded.fwd bounded* {N} {q} cl)

  P-in : ∀ {N k e} → ClP N k → t k e → cP N k e
  P-in {N} {k} cl = proj₁ (upto (plain-run {N} {k} cl) (≼-refl {k}))

  P-out : ∀ {N k e} → ClP N k → cP N k e → t k e
  P-out {N} {k} cl = proj₂ (upto (plain-run {N} {k} cl) (≼-refl {k}))

  Q-in : ∀ {N k e} → ClQ N k → u k e → cQ N k e
  Q-in {N} {k} cl = proj₁ (upto (elab-run {N} {k} cl) (≼-refl {k}))

  Q-out : ∀ {N k e} → ClQ N k → cQ N k e → u k e
  Q-out {N} {k} cl = proj₂ (upto (elab-run {N} {k} cl) (≼-refl {k}))

  -- So few rows of the run precede a row a cut is clear of.
  plain-few : ∀ {N q} → ClP N q → Few t q
  plain-few {N} {q} cl = keys (listC (3 + N) n P [] root) , λ {k} x kq → in-keys (proj₁ (upto (plain-run {N} {q} cl) (≺→≼ {k} {q} kq)) x)

  elab-few : ∀ {N q} → ClQ N q → Few u q
  elab-few {N} {q} cl = keys (listC (3 + N) n Q [] core₀) , λ {k} x kq → in-keys (proj₁ (upto (elab-run {N} {q} cl) (≺→≼ {k} {q} kq)) x)

  -- And a cut deep enough is clear of a row with few before it.
  deep : ∀ {k N} → suc (suc k) ≤ N → k < 3 + N
  deep {k} {N} le = ≤-trans (n≤1+n (suc k)) (≤-trans le (m≤n+m N 3))

  plain-deep : ∀ {q} (fw : Few t q) {N} → CP.bound fw ≤ N → ClP N q
  plain-deep {q} fw {N} le bd = few-clear true n P root ok-root (proj₁ fw) (deep le)
    (λ {y} x yq → proj₂ fw (proj₂ (upto (CP.cut-at fw le) (≺→≼ {y} {q} yq)) x) yq) (Top.bd-in top bd)

  elab-deep : ∀ {q} (fw : Few u q) {N} → CQ.bound fw ≤ N → ClQ N q
  elab-deep {q} fw {N} le bd = few-clear false n Q core₀ ((tt , λ { (_ , ()) }) , tt) (proj₁ fw) (deep le)
    (λ {y} x yq → proj₂ fw (proj₂ (upto (CQ.cut-at fw le) (≺→≼ {y} {q} yq)) x) yq) (Top.bd-in* top bd)

  -- Live in the run, live in a clear cut, and back.
  live-in : ∀ {N k} → ClP N k → Live t k → Live (cP N) k
  live-in {N} {k} cl lv {c} y with ≼-or-≻ k c
  ... | inj₁ kc = kc
  ... | inj₂ ck = lv (P-out {N} {c} (downP {N} {c} {k} (≺→≼ {c} {k} ck) cl) y)

  live-out : ∀ {N l} → ClQ N l → Live (cQ N) l → Live u l
  live-out {N} {l} cl lv {c} y with ≼-or-≻ l c
  ... | inj₁ lc = lc
  ... | inj₂ cl′ = lv (Q-in {N} {c} (downQ {N} {c} {l} (≺→≼ {c} {l} cl′) cl) y)

  live-in* : ∀ {N l} → ClQ N l → Live u l → Live (cQ N) l
  live-in* {N} {l} cl lv {c} y with ≼-or-≻ l c
  ... | inj₁ lc = lc
  ... | inj₂ cl′ = lv (Q-out {N} {c} (downQ {N} {c} {l} (≺→≼ {c} {l} cl′) cl) y)

  ------------------------------------------------------------------------
  -- Images

  -- A plain row on its image, along the map of a cut clear of it.
  Img : Pos → Pos → Set
  Img k l = Σ ℕ λ N → ClP N k × Mine N k × l ≡ φ N k

  PB : Pos → Pos → Set
  PB k l = Σ ℕ λ N → ClP N k × Σ (Ev A) (cP N k) × Put N k l

  -- The image and the place a clear cut gives.
  img-of : ∀ {N k} → ClP N k → Mine N k → Img k (φ N k)
  img-of {N} cl o₀ = N , (λ {b} {g} → cl {b} {g}) , o₀ , refl

  put-of : ∀ {N k e l} → ClP N k → cP N k e → Put N k l → PB k l
  put-of {N} cl x pk = N , (λ {b} {g} → cl {b} {g}) , (_ , x) , pk

  img-row : ∀ {k l} → Img k l → Σ (Ev A) λ e → t k e × Unpinned e
  img-row {k} (N , cl , (e , x , un , _) , _) = e , P-out {N} {k} cl x , un

  live-img : ∀ {N k} → ClP N k → Mine N k → Live (cP N) k
  live-img {N} {k} cl o = live-in {N} {k} cl (live-plain n P (P-out {N} {k} cl (proj₁ (proj₂ o))) (proj₁ (proj₂ (proj₂ o))))

  -- The image is a row of the run with few before it.
  img-at : ∀ {N k} → ClP N k → (o : Mine N k) → Σ (Ev (IE A)) λ e′ → u (φ N k) e′ × Few u (φ N k) × M (proj₁ o) e′
  img-at {N} {k} cl o =
    let (e′ , y , mt) = imaged o
        cl* = clear→ {N} {k} o cl
    in e′ , Q-out {N} {φ N k} cl* y , elab-few {N} {φ N k} cl* , mt

  into : ∀ {N k e} → ClP N k → cP N k e → Corr.PutAt (C N) k → Into Img u PB root k
  into {N} {k} cl x ((l , e′ , y , pk) , h) = (l , (e′ , Q-out {N} {l} (clear-put {N} {k} x pk cl) y) , put-of {N} {k} cl x pk) , homed h
    where
      homed : Corr.Homed (C N) k → instantOf k ≡ instantOf root ⊎ Σ Pos λ k₀ → Σ Pos λ l₀ → Img k₀ l₀ × Σ (Ev (IE A)) (u l₀) × Few u l₀ × instantOf k₀ ≡ instantOf k
      homed (inj₁ rt) = inj₁ rt
      homed (inj₂ (k₀ , e₀ , x₀ , un , nl , _ , lt , ie)) =
        let cl₀ = downP {N} {k₀} {k} (≺→≼ {k₀} {k} lt) cl
            o₀ : Mine N k₀
            o₀ = e₀ , x₀ , un , nl
            (e₁ , y₀ , fw , _) = img-at {N} {k₀} cl₀ o₀
        in inj₂ (k₀ , φ N k₀ , img-of {N} {k₀} cl₀ o₀ , (e₁ , y₀) , fw , ie)

  img : ∀ {k e} → t k e → Unpinned e → Live t k → Few t k
      → (Σ Pos λ l → Img k l × Σ (Ev (IE A)) λ e′ → u l e′ × Few u l × M e e′) ⊎ (e ≡ skip × Into Img u PB root k)
  img {k} x un _ fw = go (plain-deep {k} fw {N} ≤-refl)
    where
      N = CP.bound fw

      go : ClP N k → (Σ Pos λ l → Img k l × Σ (Ev (IE A)) λ e′ → u l e′ × Few u l × M _ e′) ⊎ (_ ≡ skip × Into Img u PB root k)
      go cl with Corr.row→ (C N) (P-in {N} {k} cl x) un
      ... | inj₂ (eq , _ , pa) = inj₂ (eq , into {N} {k} cl (P-in {N} {k} cl x) pa)
      ... | inj₁ (_ , nl)      = let o = _ , P-in {N} {k} cl x , un , nl in inj₁ (φ N k , img-of {N} {k} cl o , img-at {N} {k} cl o)

  pinned : ∀ {k p} → t k (pin p) → Live t k → Few t k → Into Img u PB root k
  pinned {k} x _ fw = go (plain-deep {k} fw {N} ≤-refl)
    where
      N = CP.bound fw

      go : ClP N k → Into Img u PB root k
      go cl with Corr.pin→ (C N) (P-in {N} {k} cl x)
      ... | (l , p′ , y , pk , _) , h = into {N} {k} cl (P-in {N} {k} cl x) ((l , pin p′ , y , pk) , h)

  shown-at : ∀ {N l e′} → ClQ N l → u l e′ → Shown (One valuesOf) e′ → Σ Pos λ k → Img k l × Σ (Ev A) λ e → t k e × M e e′
  shown-at {N} {l} cl* y sh with Corr.shown← (C N) (Q-in {N} {l} cl* y) sh
  ... | k , e , refl , x , un , nl , mt =
    let o = e , x , un , nl ; cl = clear← {N} {k} o cl* in k , img-of {N} {k} cl o , e , P-out {N} {k} cl x , mt

  shown : ∀ {l e′} → u l e′ → Shown (One valuesOf) e′ → Live u l → Few u l
        → Σ Pos λ k → Img k l × Σ (Ev A) λ e → t k e × M e e′
  shown {l} y sh _ fw = shown-at {CQ.bound fw} {l} (elab-deep {l} fw ≤-refl) y sh

  place : ∀ {m e} → u m e → Live u m → Few u m → instantOf m ≡ instantOf root ⊎ Σ Pos λ k → Σ Pos λ l → Img k l × instantOf l ≡ instantOf m
  place {m} y lv fw = go (elab-deep {m} fw {N} ≤-refl)
    where
      N = CQ.bound fw

      go : ClQ N m → instantOf m ≡ instantOf root ⊎ Σ Pos λ k → Σ Pos λ l → Img k l × instantOf l ≡ instantOf m
      go cl* with Corr.place (C N) (Q-in {N} {m} cl* y) (live-in* {N} {m} cl* lv) | instantOf m ≟ⁱ instantOf root
      ... | inj₂ hd        | _      = ⊥-elim (deaf hd)
      ... | inj₁ (inj₁ rt) | _      = inj₁ rt
      ... | inj₁ (inj₂ _)  | yes rt = inj₁ rt
      ... | inj₁ (inj₂ (k , e , x , un , nl , _ , at , ie)) | no nr = inj₂ (k , φ N k , img-of {N} {k} (cl at) o , ie)
        where
          o : Mine N k
          o = e , x , un , nl

          cl : φ N k ≼ m ⊎ Corr.Leads (C N) k → ClP N k
          cl (inj₁ km) = clear← {N} {k} o (downQ {N} {φ N k} {m} km cl*)
          cl (inj₂ ld) = lead {N} {k} {m} o ld (Q-in {N} {m} cl* y) (sym ie) nr cl*

  live : ∀ {k l} → Img k l → Live t k → Live u l
  live {k} (N , cl , o , refl) lv = live-out {N} {φ N k} (clear→ {N} {k} o cl) (live-row o (live-in {N} {k} cl lv))

  ------------------------------------------------------------------------
  -- Two images

  -- A row at a deeper cut standing for an image: in its row's instant,
  -- imaged in its instant; or both lie in the subscribe frame.
  Stands : ℕ → Pos → Pos → Set
  Stands N′ k l = (instantOf k ≡ instantOf root × instantOf l ≡ instantOf root)
                ⊎ Σ Pos λ x → Mine N′ x × instantOf x ≡ instantOf k × instantOf (φ N′ x) ≡ instantOf l

  stands : ∀ {N′ k l} (i : Img k l) → proj₁ i ≤ N′ → Stands N′ k l
  stands {N′} {k} (N , cl , o , refl) le with move {N} {N′} {k} le o cl (live-img {N} {k} cl o)
  ... | inj₁ rt                      = inj₁ (rt , home→ o rt)
  ... | inj₂ (x , ox , _ , ie , iφ) = inj₂ (x , ox , ie , iφ)

  Both : Pos → Pos → Pos → Pos → Set
  Both k k′ l l′ = instantOf l ≡ instantOf l′ ⇔ instantOf k ≡ instantOf k′

  home : ∀ {k l} → Img k l → (instantOf l ≡ instantOf root ⇔ instantOf k ≡ instantOf root)
  home (_ , _ , o , refl) = mk⇔ (home← o) (home→ o)

  meet : ∀ {k k′ l l′} (i : Img k l) (i′ : Img k′ l′) → Σ ℕ λ M → Stands M k l × Stands M k′ l′
  meet i i′ = proj₁ i ⊔ proj₁ i′ , stands i (m≤m⊔n (proj₁ i) (proj₁ i′)) , stands i′ (m≤n⊔m (proj₁ i) (proj₁ i′))

  inst : ∀ {k k′ l l′} → Img k l → Img k′ l′ → Both k k′ l l′
  inst i i′ with meet i i′
  ... | _ , inj₁ (rk , rl) , _ = mk⇔ (λ e → trans rk (sym (Equivalence.to (home i′) (trans (sym e) rl)))) (λ e → trans rl (sym (Equivalence.from (home i′) (trans (sym e) rk))))
  ... | _ , inj₂ _ , inj₁ (rk , rl) = mk⇔ (λ e → trans (Equivalence.to (home i) (trans e rl)) (sym rk)) (λ e → trans (Equivalence.from (home i) (trans e rk)) (sym rl))
  ... | _ , inj₂ (x , ox , ie , iφ) , inj₂ (x′ , ox′ , ie′ , iφ′) =
    mk⇔ (λ e → trans (sym ie) (trans (inst← ox ox′ (trans iφ (trans e (sym iφ′)))) ie′)) (λ e → trans (sym iφ) (trans (inst→ ox ox′ (trans ie (trans e (sym ie′)))) iφ′))

  -- A told row is imaged alike by any two clear cuts.
  told-at : ∀ {k l M} → Told t k → (i : Img k l) → proj₁ i ≤ M → l ≡ φ M k × Mine M k
  told-at {k} {M = M′} (e , x , v) (N , cl , _ , refl) le =
    let x₀ = P-in {N} {k} cl x in shown-same {N} {M′} {k} le cl x₀ v , proj₁ (shown-row (P→ {N} {M′} {k} le cl x₀) v)

  img-fun : ∀ {k l l′} → Told t k → Img k l → Img k l′ → l ≡ l′
  img-fun tk i i′ = trans (proj₁ (told-at tk i (m≤m⊔n (proj₁ i) (proj₁ i′)))) (sym (proj₁ (told-at tk i′ (m≤n⊔m (proj₁ i) (proj₁ i′)))))

  img-mono : ∀ {k k′ l l′} → Apart t k k′ → Img k l → Img k′ l′ → k ≺ k′ → l ≺ l′
  img-mono (inj₁ (tk , tk′)) i i′ lt =
    let (e , o) = told-at tk i (m≤m⊔n (proj₁ i) (proj₁ i′)) ; (e′ , o′) = told-at tk′ i′ (m≤n⊔m (proj₁ i) (proj₁ i′))
    in subst₂ _≺_ (sym e) (sym e′) (mono o o′ lt)
  img-mono {k} {k′} {l} {l′} (inj₂ ne) i i′ lt with triⁱ (instantOf l) (instantOf l′)
  ... | inj₁ ll        = instant-≺ l l′ ll
  ... | inj₂ (inj₁ eq) = ⊥-elim (ne (Equivalence.to (inst i i′) eq))
  ... | inj₂ (inj₂ gt) = ⊥-elim (wrong (meet i i′))
    where
      kk : instantOf k ≺ⁱ instantOf k′
      kk = ≺-instant k k′ lt ne

      wrong : Σ ℕ (λ M → Stands M k l × Stands M k′ l′) → ⊥
      wrong (_ , inj₁ (_ , rl) , _)            = frame-least (subst (instantOf l′ ≺ⁱ_) rl gt)
      wrong (_ , inj₂ _ , inj₁ (rk , _))       = frame-least (subst (instantOf k ≺ⁱ_) rk kk)
      wrong (M , inj₂ (x , ox , ie , iφ) , inj₂ (x′ , ox′ , ie′ , iφ′)) =
        ≺-absurd {φ M x} {φ M x′} (mono ox ox′ (instant-≺ x x′ (subst₂ _≺ⁱ_ (sym ie) (sym ie′) kk)))
          (instant-≺ (φ M x′) (φ M x) (subst₂ _≺ⁱ_ (sym iφ′) (sym iφ) gt))

  ------------------------------------------------------------------------
  -- Finitely many

  bk-few : ∀ {l e} → u l e → Few u l → Σ (List Pos) λ ks → ∀ {k} → Img k l → k ∈ ks
  bk-few {l} _ fw = up-to (λ N → bk N l) B , λ { (N , _ , o , eq) → [ (λ le → in-up (λ N → bk N l) le (own o eq)) , (λ le → in-up (λ N → bk N l) ≤-refl (back le o eq)) ]′ (≤-total N B) }
    where
      B = CQ.bound fw

      own : ∀ {N k} → Mine N k → l ≡ φ N k → k ∈ bk N l
      own {N} {k} (_ , x , un , nl) eq = subst (λ z → k ∈ bk N z) (sym eq) (in-bk x un nl)

      back : ∀ {N k} → B ≤ N → Mine N k → l ≡ φ N k → k ∈ bk B l
      back {N} {k} le o eq = let (o₀ , eq₀ , _) = pull {B} {N} {k} le o (subst (ClQ B) eq (elab-deep {l} fw ≤-refl)) in own o₀ (trans eq (sym eq₀))

  pb-list : ∀ {l e} → u l e → Few u l → Σ (List Pos) λ ks → ∀ {k} → PB k l → k ∈ ks
  pb-list {l} _ fw = up-to (λ N → proj₁ (pb-few N l)) B ,
    λ { (N , _ , (_ , x) , pk) → [ (λ le → in-up (λ N → proj₁ (pb-few N l)) le (proj₂ (pb-few N l) pk))
                                 , (λ le → in-up (λ N → proj₁ (pb-few N l)) ≤-refl (proj₂ (pb-few B l) (proj₁ (proj₂ (rel-put-pull R le x pk (elab-deep {l} fw ≤-refl)))))) ]′ (≤-total N B) }
    where
      B = CQ.bound fw

  -- A FINITE PLAIN RUN HAS A FINITE ELABORATED RUN: past its count no
  -- plain cut has a boundary, so nor has an elaborated one, and one cut's
  -- table lists every row.
  whole-ahead : (ks : List Pos) → (∀ {k e} → t k e → k ∈ ks) → Σ (List Pos) λ ls → ∀ {l e} → u l e → l ∈ ls
  whole-ahead ks every = keys (listC (3 + B) n Q [] core₀) , every-listed n Q (tt , λ ()) _ λ {y} x fy →
      in-keys (Q← {B} {CQ.bound fy ⊔ B} {y} (m≤n⊔m (CQ.bound fy) B) (λ bd → ⊥-elim (noQ bd)) (proj₁ (upto (CQ.cut-at fy (m≤m⊔n (CQ.bound fy) B)) (≼-refl {y})) x))
    where
      fw : ∀ q → Few t q
      fw q = ks , λ x _ → every x

      B : ℕ
      B = CP.bound (fw root)

      noP : ∀ {b g} → Rel.Bd R B b g → ⊥
      noP {b} bd = ≺-irrefl {b} (plain-deep {b} (fw b) ≤-refl bd)

      noQ : ∀ {b g} → Rel.Bd* R B b g → ⊥
      noQ bd* with Inter.BCorr.from (bcorr B) bd*
      ... | _ , _ , bd , _ = noP bd

  -- Past a row, a plain run with finitely many rows is all listed, and
  -- so is the elaborated run.
  spent : ∀ {k l} → Img k l → Spent t (just k) → (∀ {c} → t c end → ⊥) → Σ (List Pos) λ ls → ∀ {r e} → u r e → l ≺ r → r ∈ ls
  spent {k} (N , cl , _) (ks₂ , f₂) _ = proj₁ w , λ y _ → proj₂ w y
    where
    ks₁ = proj₁ (plain-few {N} {k} cl)
    f₁  = proj₂ (plain-few {N} {k} cl)

    every : ∀ {k′ e} → t k′ e → k′ ∈ k ∷ ks₁ ++ ks₂
    every {k′} x with ≼-or-≻ k′ k
    ... | inj₂ kk = there (∈-++⁺ʳ ks₁ (proj₁ (f₂ x kk)))
    ... | inj₁ kk with ≼-split {k′} {k} kk
    ...   | inj₁ lt = there (∈-++⁺ˡ (f₁ x lt))
    ...   | inj₂ refl = here refl

    w : Σ (List Pos) λ ls → ∀ {l e} → u l e → l ∈ ls
    w = whole-ahead _ every

  erasing : Attribution Every (One valuesOf) (Reads valuesOf) t u root root
  erasing = record
    { Img = Img ; PB = PB ; pb-few = pb-list ; img = img ; shown = shown ; img-row = img-row ; img-fun = img-fun ; img-mono = img-mono
    ; inst = inst ; home = home ; place = place ; live = live ; spent = spent ; bk-few = bk-few ; pinned = pinned }
