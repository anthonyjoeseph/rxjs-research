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
-- (`simultaneous.RootSame`); a clear cut agrees with the run, and a cut
-- deep enough is clear of a row with few before it, in either program
-- alike (`simultaneous.Settled.Run`).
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
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using ([])
import Data.List.Relation.Unary.Any as Any
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; _⊔_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; ≤-refl; ≤-total; ≤⇒≤′; ≤′⇒≤)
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
open import denotation.Laws.Limit using (at-stage; both)
open import denotation.Laws.Modulus using (upto; ≼-refl; ≺→≼; ≼-split; ≼-or-≻; ≺-irrefl; ≺-absurd; AgreeTo-sym)
open import denotation.Laws.Worlds using (module InvAt)
open import denotation.Laws using (inv-approx)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact using ([])
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Instants using (_≺ⁱ_; triⁱ; frame-least; ≺-instant; instant-≺)
open import simultaneous.Relations using (Spent)
open import simultaneous.Attribution using (Live; Every; One; Reads; Shown)
open import simultaneous.Carry using (live-ag)
open import simultaneous.Attributed using (Attribution; Into; Told; Apart)
open import simultaneous.TableCorr using (Corr; Rel; module Rel; keys; in-keys; rel-put-pull) renaming (Every to Everyᶜ)
open import simultaneous.TableKit using (M)
open import simultaneous.HorizonCorr using (module Inter)
open import simultaneous.RootDeep using (ok-root)
open import simultaneous.RootLead using (module Lead)
open import simultaneous.RootSame using (module Same)
open import simultaneous.Settled using (module Run)
open import simultaneous.TableTop using (Top; module Top; core₀)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; elaborate)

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

-- A row that is not a pin is at or before every end.
live-plain : ∀ n {A : Set} (R : Obs Timeline [] A) {k e} → enter (approx n R []) root k e → Unpinned e → Live (enter (approx n R []) root) k
live-plain n R tk up {c} tc ck with InvAt.quiet (inv-approx n R [] (λ ()) root (tt , λ ())) tc tk ck
... | r , refl , _ = up

module Erased (n : ℕ) {A : Set} (P : Obs Timeline [] A) (Q : Obs Timeline [] (IE A)) (top : Top n P Q core₀) where
  module TP = Run true n P root ok-root
  module TQ = Run false n Q core₀ ((tt , λ { (_ , ()) }) , tt)

  t : EmissionSet A
  t = TP.run

  u : EmissionSet (IE A)
  u = TQ.run

  open Top top using (deaf) renaming (rel to R)
  open Rel R using (φ; Put; Late; bounded; bounded*; bcorr) renaming (corr to C)
  open Same R deaf
  open Lead n P top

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
  img-row {k} (N , cl , (e , x , un , _) , _) = e , TP.back {N} {k} cl x , un

  live-img : ∀ {N k} → ClP N k → Mine N k → Live (cP N) k
  live-img {N} {k} cl o = live-ag (TP.agree {N} {k} cl) (≼-refl {k}) (live-plain n P (TP.back {N} {k} cl (proj₁ (proj₂ o))) (proj₁ (proj₂ (proj₂ o))))

  -- The image is a row of the run with few before it.
  img-at : ∀ {N k} → ClP N k → (o : Mine N k) → Σ (Ev (IE A)) λ e′ → u (φ N k) e′ × Few u (φ N k) × M (proj₁ o) e′
  img-at {N} {k} cl o =
    let (e′ , y , mt) = imaged o
        cl* = clear→ {N} {k} o cl
    in e′ , TQ.back {N} {φ N k} cl* y , TQ.few {N} {φ N k} cl* , mt

  into : ∀ {N k e} → ClP N k → cP N k e → Corr.PutAt (C N) k → Into Img u PB root k
  into {N} {k} cl x ((l , e′ , y , pk) , h) = (l , (e′ , TQ.back {N} {l} (clear-put {N} {k} x pk cl) y) , put-of {N} {k} cl x pk) , homed h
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
  img {k} x un _ fw = at-stage (TP.settle fw) go
    where
      go : ∀ N → ClP N k → (Σ Pos λ l → Img k l × Σ (Ev (IE A)) λ e′ → u l e′ × Few u l × M _ e′) ⊎ (_ ≡ skip × Into Img u PB root k)
      go N cl with Corr.row→ (C N) (TP.into {N} {k} cl x) un
      ... | inj₂ (eq , _ , pa) = inj₂ (eq , into {N} {k} cl (TP.into {N} {k} cl x) pa)
      ... | inj₁ (_ , nl)      = let o = _ , TP.into {N} {k} cl x , un , nl in inj₁ (φ N k , img-of {N} {k} cl o , img-at {N} {k} cl o)

  pinned : ∀ {k p} → t k (pin p) → Live t k → Few t k → Into Img u PB root k
  pinned {k} x _ fw = at-stage (TP.settle fw) go
    where
      go : ∀ N → ClP N k → Into Img u PB root k
      go N cl with Corr.pin→ (C N) (TP.into {N} {k} cl x)
      ... | (l , p′ , y , pk , _) , h = into {N} {k} cl (TP.into {N} {k} cl x) ((l , pin p′ , y , pk) , h)

  shown-at : ∀ {N l e′} → ClQ N l → u l e′ → Shown (One valuesOf) e′ → Σ Pos λ k → Img k l × Σ (Ev A) λ e → t k e × M e e′
  shown-at {N} {l} cl* y sh with Corr.shown← (C N) (TQ.into {N} {l} cl* y) sh
  ... | k , e , refl , x , un , nl , mt =
    let o = e , x , un , nl ; cl = clear← {N} {k} o cl* in k , img-of {N} {k} cl o , e , TP.back {N} {k} cl x , mt

  shown : ∀ {l e′} → u l e′ → Shown (One valuesOf) e′ → Live u l → Few u l
        → Σ Pos λ k → Img k l × Σ (Ev A) λ e → t k e × M e e′
  shown {l} y sh _ fw = at-stage (TQ.settle fw) λ N cl* → shown-at {N} {l} cl* y sh

  place : ∀ {m e} → u m e → Live u m → Few u m → instantOf m ≡ instantOf root ⊎ Σ Pos λ k → Σ Pos λ l → Img k l × instantOf l ≡ instantOf m
  place {m} y lv fw = at-stage (TQ.settle fw) go
    where
      go : ∀ N → ClQ N m → instantOf m ≡ instantOf root ⊎ Σ Pos λ k → Σ Pos λ l → Img k l × instantOf l ≡ instantOf m
      go N cl* with Corr.place (C N) (TQ.into {N} {m} cl* y) (live-ag (TQ.agree {N} {m} cl*) (≼-refl {m}) lv) | instantOf m ≟ⁱ instantOf root
      ... | inj₂ hd        | _      = ⊥-elim (deaf hd)
      ... | inj₁ (inj₁ rt) | _      = inj₁ rt
      ... | inj₁ (inj₂ _)  | yes rt = inj₁ rt
      ... | inj₁ (inj₂ (k , e , x , un , nl , _ , at , ie)) | no nr = inj₂ (k , φ N k , img-of {N} {k} (cl at) o , ie)
        where
          o : Mine N k
          o = e , x , un , nl

          cl : φ N k ≼ m ⊎ Corr.Leads (C N) k → ClP N k
          cl (inj₁ km) = clear← {N} {k} o (downQ {N} {φ N k} {m} km cl*)
          cl (inj₂ ld) = lead {N} {k} {m} o ld (TQ.into {N} {m} cl* y) (sym ie) nr cl*

  live : ∀ {k l} → Img k l → Live t k → Live u l
  live {k} (N , cl , o , refl) lv = live-ag (AgreeTo-sym (TQ.agree {N} {φ N k} (clear→ {N} {k} o cl))) (≼-refl {φ N k}) (live-row o (live-ag (TP.agree {N} {k} cl) (≼-refl {k}) lv))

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
    let x₀ = TP.into {N} {k} cl x in shown-same {N} {M′} {k} le cl x₀ v , proj₁ (shown-row (P→ {N} {M′} {k} le cl x₀) v)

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
  bk-few {l} _ fw = up-to TP.rows B , λ { (N , _ , o , eq) → [ (λ le → in-up TP.rows le (own o)) , (λ le → in-up TP.rows ≤-refl (back le o eq)) ]′ (≤-total N B) }
    where
      B = proj₁ (TQ.settle fw)

      own : ∀ {N k} → Mine N k → k ∈ TP.rows N
      own (_ , x , _) = in-keys x

      back : ∀ {N k} → B ≤ N → Mine N k → l ≡ φ N k → k ∈ TP.rows B
      back {N} {k} le o eq = own (proj₁ (pull {B} {N} {k} le o (subst (ClQ B) eq (proj₂ (TQ.settle fw) B ≤-refl))))

  pb-list : ∀ {l e} → u l e → Few u l → Σ (List Pos) λ ks → ∀ {k} → PB k l → k ∈ ks
  pb-list {l} _ fw = up-to TP.rows B ,
    λ { (N , _ , (_ , x) , pk) → [ (λ le → in-up TP.rows le (in-keys x)) , (λ le → in-up TP.rows ≤-refl (in-keys (proj₁ (rel-put-pull R le x pk (proj₂ (TQ.settle fw) B ≤-refl))))) ]′ (≤-total N B) }
    where
      B = proj₁ (TQ.settle fw)

  -- A FINITE PLAIN RUN HAS A FINITE ELABORATED RUN: past its count no
  -- plain cut has a boundary, so nor has an elaborated one, and one cut's
  -- table lists every row.
  whole-ahead : (ks : List Pos) → (∀ {k e} → t k e → k ∈ ks) → Σ (List Pos) λ ls → ∀ {l e} → u l e → l ∈ ls
  whole-ahead ks every = TQ.rows B , TQ.every-listed _ λ {y} x fy → at-stage (both (TQ.reach fy) (B , λ _ le → le)) λ N (ag , le) →
      in-keys (Q← {B} {N} {y} le (λ bd → ⊥-elim (noQ bd)) (proj₁ (upto ag (≼-refl {y})) x))
    where
      fw : ∀ q → Few t q
      fw q = ks , λ x _ → every x

      B : ℕ
      B = proj₁ (TP.settle (fw root))

      noP : ∀ {b g} → Rel.Bd R B b g → ⊥
      noP {b} bd = ≺-irrefl {b} (proj₂ (TP.settle (fw b)) B ≤-refl bd)

      noQ : ∀ {b g} → Rel.Bd* R B b g → ⊥
      noQ bd* with Inter.BCorr.from (bcorr B) bd*
      ... | _ , _ , bd , _ = noP bd

  -- Past a row, a plain run with finitely many rows is all listed, and
  -- so is the elaborated run.
  spent : ∀ {k l} → Img k l → Spent t (just k) → (∀ {c} → t c end → ⊥) → Σ (List Pos) λ ls → ∀ {r e} → u r e → l ≺ r → r ∈ ls
  spent {k} (N , cl , _) (ks₂ , f₂) _ = proj₁ w , λ y _ → proj₂ w y
    where
    ks₁ = proj₁ (TP.few {N} {k} cl)
    f₁  = proj₂ (TP.few {N} {k} cl)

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
