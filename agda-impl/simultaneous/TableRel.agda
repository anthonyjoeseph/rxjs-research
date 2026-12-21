{-# OPTIONS --guardedness #-}

-- THE POSITION MAP, PER SUBTERM.  A subterm's plain cuts and its
-- elaborated cuts, subscribed at `s` and `s*`, correspond along a map of
-- positions per cut (`Rel`), read off the cuts' tables and never
-- asserted: the map, the late placement, the correspondence of the two
-- tables at each cut, and the lifting facts that carry agreement between
-- cuts across it.  `rel` builds the record by recursion over the tree,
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

open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (Bool; true; false; T; if_then_else_)
open import Data.Empty using (⊥)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.Unit using (⊤; tt)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst; sym)
open import Relation.Nullary using (¬_; does)

open import Tree using (Obs; Later; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; inside; _⊕_)
open import denotation.Events using (Timeline; From; fresh; <ᵖ-part)
open import Data.Bool.Properties using (T-≡)
open import Function using (Equivalence)
open import denotation.EmissionSet using (Ev; end; skip; EmissionSet; Unpinned; pin; _≺_; _≼_; module Connecting)
open import denotation.Laws.Modulus using (≺-ext; ≺-≼-≺; ≺-irrefl)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; Ok; ⊑-≼; ⊕-assoc)
open import denotation.Laws.Count using (under-guard)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf; anyᵇ)
open import simultaneous.SObs using (SObs; fixedˢ; plain; plainˡ; lone; ext; module Elaborate)
open import simultaneous.Listing using (UncutEnv; listC; listC-ok)
open import simultaneous.TableCorr using (Rel; module Rel; OkAt; Stable; across-of; steady-of; Same; same; φ≡; nl→; put→; Corr; keys; in-keys)
open import simultaneous.TableKit using (Rows; TR; Got)
open import simultaneous.Horizon using (Tag; held; module Cuts; module ConnB; module ConnBd; module TakeBd; bounded-≃)
open import simultaneous.TreeBounded using (tree-bounded; tree-placed; src-out; src-held)
open import simultaneous.CutParts using (conn-tr→; conn-tr←)
open import simultaneous.HorizonTree using (bd; bdP; BdEnv)
open import simultaneous.HorizonConn using (Mark; module ConnPair)
open import simultaneous.HorizonCorr using (module Inter; module Sub; Own; OwnPut; Btw; PB; PA)
open import denotation.Up using (up)
open import simultaneous.TableEnv
  using (Ren; ψ; π; Tab; Tab*; got-ok; pin-ok; after-ok; pin-after-ok; Linked; Lvl; pl-sub;
  shownᵇ; Alike; alike; cut; cut-put; alike-l; alike-r; linked-l; linked-r; Maps; Aligned;
  aligned-⊕; alignedAt-⊕; AlignedAt; LinkedOn; linked-on; HotsLive; Rest; RestAt; Out; out; SameBd; sameBd; same-bd; HotR; EnvR; envR; EnvEq; CohAt; maps; lw; lw*;
  hot; hot-coh; EnvCut; Full; Coh; Admits; DenOf; dbd; admits-step; admits-wk; tab-func;
  tab-flat; BdFair; Fair; fair-wk; Parts; _⊕ˡ_; Twin; FairAll; HangTo; HangFrom)
open import simultaneous.TableMap using (map-tab)
open import simultaneous.TableTake using (take-tab; take-bd; take-bd*; take-cong)
open import simultaneous.TableScan using (scan-tab)
open import simultaneous.TableDefer using (defer-tab; defer-cong)
open import simultaneous.TableSpin using (spin-tab)
open import simultaneous.TableOf using (of-tab)
open import simultaneous.TableCold using (cold-tab)
open import simultaneous.LayerRest using (flat-rel; flat-coh)
open import simultaneous.TableFlat using (if-≡)
open import simultaneous.TableHot using (reader*; annZs; module ConnEnv; conn-hot; conn-hot-coh)
open import simultaneous.JoinRest using (lvl-sub*)
open import simultaneous.InstEmit using (instEmit; value)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; passes)

------------------------------------------------------------------------
-- The order facts each one-to-one former keeps

postulate
  -- A LEAF FORMER'S ROWS: a cold's, an `of`'s and a spin's rows lie at its
  -- subscription's instant or at steps of timers it created there, each
  -- imaged at the alike step of the elaborated subscription; so each row
  -- inherits its subscription's link and its cuts of the hots in scope.
  cold-order : ∀ {Γ A} (m : From A 0) n {Δ} {ρ : ℕ → All Tb.Listed Γ} (ρ* : ℕ → All Tb.Listed Δ) uρ* (D* : DenOf ρ*) (Ψ : Maps Γ) p p* (a* : Admits D* p*) {H} (ok : Ok H p)
            → ∀ {Sp} → Aligned Ψ ρ Sp p p* → LinkedOn Ψ Sp p p* → Rest Ψ ρ (cold-tab m n ρ* uρ* D* p p* a* ok {Sp})
  of-order   : ∀ {Γ A} (xs : List A) v vals (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) p p*
            → ∀ {Sp} → Aligned Ψ ρ Sp p p* → LinkedOn Ψ Sp p p* → Rest Ψ ρ (of-tab xs v vals p p* {Sp})
  spin-order : ∀ {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) p p*
            → ∀ {Sp} → Aligned Ψ ρ Sp p p* → LinkedOn Ψ Sp p p* → Rest Ψ ρ (spin-tab {A} p p* {Sp})

  -- A ONE-TO-ONE FORMER'S ROWS: map's and take's rows are the child's
  -- rows at the child's positions, along the child's map; scan's are the
  -- child's renamed in place.  Each order fact is the child's, read
  -- through the inversion of the former's rows.
  map-order  : ∀ {Γ A B} (f : A → B) {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {P Q s s* Sp} (R : Rel Sp P Q s s*)
            → Rest Ψ ρ R → Rest Ψ ρ (map-tab f R)
  scan-order : ∀ {Γ A B} (f : B → A → B) z {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {P Q s s* Sp} (R : Rel Sp P Q s s*) uP uQ
            → Rest Ψ ρ R → Rest Ψ ρ (scan-tab f z R uP uQ)
  take-order : ∀ {Γ A} i (q : A → Bool) {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {P Q s s* Sp} (R : Rel Sp P Q s s*)
            → Rest Ψ ρ R → Rest Ψ ρ (take-tab i q R)

  -- THE DEFER'S ROWS: its marker under its first label, then the body's,
  -- subscribed one label down.  A pair before the defer is before the
  -- body, and cuts it alike: the body's subscription is in the defer's
  -- instant, past it, and under neither of the pair.
  defer-order : ∀ {Γ A} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} p p* {P Q Sp} (R : Rel {A} Sp P Q (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ]))
             → Rest Ψ ρ R → Aligned Ψ ρ Sp p p* → LinkedOn Ψ Sp p p* → Rest Ψ ρ (defer-tab p p* R)

------------------------------------------------------------------------
-- Boundaries moved along their parts' pins

-- A take keeps a boundary by its rows alone, whichever names it.
keep-map : ∀ {A i q} {c : ℕ → EmissionSet A} {Bd Bd′ Bd₀ : ℕ → Pos → Tag → Set}
         → Bd₀ ≡ TakeBd.Bd′ i q c Bd → SameBd Bd Bd′ → SameBd Bd₀ (TakeBd.Bd′ i q c Bd′)
keep-map refl sb = sameBd (λ { (x , k) → SameBd.to sb x , k }) (λ { (x , k) → SameBd.from sb x , k })

-- A connect's boundaries are its parts', each kept by the rows alone.
cbd-map : ∀ {A B p} {σ : ℕ → EmissionSet A} {β : ℕ → EmissionSet B} {Bdσ Bdσ′ Bdβ Bdβ′ : ℕ → Pos → Tag → Set}
        → SameBd Bdσ Bdσ′ → SameBd Bdβ Bdβ′ → SameBd (ConnBd.CBd p σ β Bdσ Bdβ) (ConnBd.CBd p σ β Bdσ′ Bdβ′)
cbd-map {p = p} {σ} {β} sσ sβ = sameBd (go (SameBd.to sσ) (SameBd.to sβ)) (go (SameBd.from sσ) (SameBd.from sβ))
  where
    go : ∀ {X X′ Y Y′ : ℕ → Pos → Tag → Set} → (∀ {N b g} → X N b g → X′ N b g) → (∀ {N b g} → Y N b g → Y′ N b g)
       → ∀ {N b g} → ConnBd.CBd p σ β X Y N b g → ConnBd.CBd p σ β X′ Y′ N b g
    go f h (ConnBd.bodyB x)      = ConnBd.bodyB (h x)
    go f h (ConnBd.burstB x i)   = ConnBd.burstB (f x) i
    go f h (ConnBd.echoB x i a)  = ConnBd.echoB (f x) i a
    go f h (ConnBd.keptB x i a)  = ConnBd.keptB (f x) i a

------------------------------------------------------------------------
------------------------------------------------------------------------
-- The connect

postulate
  -- THE BODY CUTS ITS SOURCE ALIKE.  Subscribed first, at the first
  -- label, the body is past each creator up its instant exactly as its
  -- image is, and before both sources' subscriptions.  By induction on
  -- the link: each creator lies in an earlier instant than the position
  -- it creates.
  cut-body : ∀ {p p*} → Linked p p* → Lvl true (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]) (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])

-- A position at or past `p* ⊕ [ix 1] ⊕ [ix 1]` is past `p* ⊕ [ix 0]`,
-- the first label before the second.
src-past : ∀ {p* y*} → (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) ≼ y* → (p* ⊕ [ ix 0 ]) ≺ y*
src-past {p*} {y*} le = ≺-≼-≺ {p* ⊕ [ ix 0 ]} {p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]} {y*} lt le
  where
    lt : (p* ⊕ [ ix 0 ]) ≺ (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
    lt = subst ((p* ⊕ [ ix 0 ]) ≺_) (sym (⊕-assoc p* [ ix 1 ] [ ix 1 ])) (Equivalence.from T-≡ (<ᵖ-part p* [] [ ix 1 ] refl))

-- So not over it: what is over it precedes it.
past-src : ∀ {p* y*} → (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) ≼ y* → ¬ (y* ⊑ (p* ⊕ [ ix 0 ]))
past-src {p*} {y*} le u = ≺-irrefl {p* ⊕ [ ix 0 ]} (≺-≼-≺ {p* ⊕ [ ix 0 ]} {y*} {p* ⊕ [ ix 0 ]} (src-past {p*} {y*} le) (⊑-≼ {y*} {p* ⊕ [ ix 0 ]} u))

-- A subscription live in a scope is live in the scope's tail.
lk-tail : ∀ {Γ X} {Ψ : Maps (X ∷ Γ)} {Sp q q*} → LinkedOn Ψ Sp q q* → LinkedOn (λ i → Ψ (there i)) Sp q q*
lk-tail lk N = proj₁ (lk N) , λ i → proj₂ (lk N) (there i)

-- A case on a test, each branch by its own function.
if-case : ∀ (c : Bool) {X Y Z : Set} → (X → Z) → (Y → Z) → (if c then X else Y) → Z
if-case true  f _ x = f x
if-case false _ g y = g y

-- THE CONNECT: the body subscribed under the connect's first label, in
-- the environment the source's hot extends.
module Conn {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*) where
  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*

  postulate
    -- AN OLD HOT'S READER CUTS THE NEW HOT ALIKE.  The reader's rows are
    -- the old hot's, which the source's rows cut alike with their images
    -- (the source's `cuts`); seen from the other side, the old rows cut
    -- the source's alike, each creator chain compared at its own levels.
    --
    -- DEAD ROUTE: off the source's `cuts` and `al`.  A source row reading
    --   the old hot row `h` lies at `h ⊕ [ sub e ]` beside the reader's
    --   `h ⊕ [ sub q ]`, ordered by `e` against `q`; the source's record
    --   orders its images against `h`'s image only, never placing them as
    --   reads of it, so `e`'s elaborated subscription meets `q*` nowhere.
    conn-old-cut : ∀ {Sp₀} (Rs : Src Sp₀) → ∀ {X} (j : X ∈ Γ) n′ q q* (ad : Admits D′ q) (ad* : Admits D*′ q*) {Sp} (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) Sp q q*)
                 → let R = Out.rel (hot env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk)) in
                   ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Tab n′ (connected j) ρ q N) k e → T (shownᵇ e)
                 → Alike (Ψ′ Rs (here refl) N) (Rows (hotOf (σ N))) k (Rel.φ R N k)

    -- An old hot's reader's partners cut the new hot alike, with the old.
    conn-old-bcorr : ∀ {Sp₀} (Rs : Src Sp₀) → ∀ {X} (j : X ∈ Γ) n′ q q* (ad : Admits D′ q) (ad* : Admits D*′ q*) {Sp} (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) Sp q q*)
                   → let R = Out.rel (hot env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk)) in
                     ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (Tab n′ (connected j) ρ q N)) (Rel.Late R N)) (Rel.φ R N)
                                        (OwnPut (TR (Tab n′ (connected j) ρ q N)) (Rel.Put R N)) (Rel.Bd R N) (Rel.Bd* R N)
                                        (λ z z* → EnvCut (Ψ′ Rs) ρ′ N z z* × BdFair (Ψ′ Rs) ρ′ N q q* (TR (Tab n′ (connected j) ρ q N)) (Rel.φ R N) (Rel.Late R N) z z*)

    -- AN OLD HOT'S READER IS ANOTHER PART AS BEFORE, the new hot's rows
    -- among the hots it is fair against.
    conn-old-below : ∀ {Sp₀} (Rs : Src Sp₀) → ∀ {X} (j : X ∈ Γ) n′ q q* (ad : Admits D′ q) (ad* : Admits D*′ q*) {Sp} (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) Sp q q*)
                   → let R = Out.rel (hot env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk)) in
                     ∀ N ⦃ _ : OkAt Sp N ⦄ {y e l ls l* ls*} → TR (Tab n′ (connected j) ρ q N) y e → T (shownᵇ e) → ¬ Rel.Late R N y
                   → Parts (Ψ′ Rs) ρ′ R N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    conn-old-apart : ∀ {Sp₀} (Rs : Src Sp₀) → ∀ {X} (j : X ∈ Γ) n′ q q* (ad : Admits D′ q) (ad* : Admits D*′ q*) {Sp} (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) Sp q q*)
                   → let R = Out.rel (hot env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk)) in
                     ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Fair (Ψ′ Rs) ρ′ N q q* true w w* → Parts (Ψ′ Rs) ρ′ R N w w* (λ _ → ⊤)
    conn-old-mark  : ∀ {Sp₀} (Rs : Src Sp₀) → ∀ {X} (j : X ∈ Γ) n′ q q* (ad : Admits D′ q) (ad* : Admits D*′ q*) {Sp} (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) Sp q q*)
                   → let R = Out.rel (hot env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk)) in
                     ∀ N ⦃ _ : OkAt Sp N ⦄ {y e u u* w w*} → TR (Tab n′ (connected j) ρ q N) y e → T (shownᵇ e) → ¬ Rel.Late R N y → y ⊑ u → Rel.φ R N y ⊑ u*
                   → Linked u u* → Twin u u* w w* → Fair (Ψ′ Rs) ρ′ N w w* true u u*

  postulate
    -- EACH HOT'S HANGS ARE ITS IMAGE'S, the new hot's its source's: the
    -- source's partners, its hangs in its region, which every
    -- subscription in the body precedes in its instant, and an old hot's
    -- as before, the new hot's rows among those they are fair against.
    conn-hangs→ : ∀ {Sp₀} (Rs : Src Sp₀) → ∀ {X} (i : X ∈ A ∷ Γ) N {b g} → dbd D′ i N b g
                → Σ Pos λ b* → Σ Tag λ g* → dbd D*′ (ext ρι (∈-map⁺ AIE i)) N b* g* × FairAll (Ψ′ Rs) ρ′ D′ D*′ N b b* × HangTo (FairAll (Ψ′ Rs) ρ′ D′ D*′ N) g g*
    conn-hangs← : ∀ {Sp₀} (Rs : Src Sp₀) → ∀ {X} (i : X ∈ A ∷ Γ) N {b* g*} → dbd D*′ (ext ρι (∈-map⁺ AIE i)) N b* g*
                → Σ Pos λ b → Σ Tag λ g → dbd D′ i N b g × FairAll (Ψ′ Rs) ρ′ D′ D*′ N b b* × HangFrom (FairAll (Ψ′ Rs) ρ′ D′ D*′ N) g g*

  -- An old hot is read as before; its rows cut the new hot alike.
  old : ∀ {Sp₀} (Rs : Src Sp₀) → ∀ {X} (j : X ∈ Γ) → HotR (there j) ρ′ (ext ρι) ρ*′ (Ψ′ Rs) D′ D*′
  old Rs j _ _ n′ q q* ad ad* {Sp} al lk = out (Out.rel O) (record
    { linked    = RestAt.linked (Out.rest O)
    ; cuts      = cuts′
    ; seen      = λ N ⦃ o ⦄ al′ → RestAt.seen (Out.rest O) N (λ i → al′ (there i))
    ; bcorr-env = conn-old-bcorr Rs j n′ q q* ad ad* al lk
    ; apart     = RestAt.apart (Out.rest O)
    ; put-apart = RestAt.put-apart (Out.rest O)
    ; put-past  = RestAt.put-past (Out.rest O)
    ; twin      = λ N ⦃ o ⦄ fr → RestAt.twin (Out.rest O) N (fair-wk {Ψ = Ψ′ Rs} {t = λ N′ → hotOf (σ N′)} {ρ = ρ} fr)
    ; put-ahead = λ N ⦃ o ⦄ fr → RestAt.put-ahead (Out.rest O) N (fair-wk {Ψ = Ψ′ Rs} {t = λ N′ → hotOf (σ N′)} {ρ = ρ} fr)
    ; pin-fair  = λ N ⦃ o ⦄ fr → RestAt.pin-fair (Out.rest O) N (fair-wk {Ψ = Ψ′ Rs} {t = λ N′ → hotOf (σ N′)} {ρ = ρ} fr)
    ; fair-below = conn-old-below Rs j n′ q q* ad ad* al lk
    ; fair-apart = conn-old-apart Rs j n′ q q* ad ad* al lk
    ; fair-mark = conn-old-mark Rs j n′ q q* ad ad* al lk
    }) (Out.bd-pin O) (Out.bd-pin* O)
    where
      O = hot env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk)

      cuts′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Tab n′ (connected j) ρ q N) k e → T (shownᵇ e)
            → AlignedAt (Ψ′ Rs) ρ′ N k (Rel.φ (Out.rel O) N k)
      cuts′ N x sh (here refl) = conn-old-cut Rs j n′ q q* ad ad* al lk N x sh
      cuts′ N x sh (there i)   = RestAt.cuts (Out.rest O) N x sh i

  env′ : ∀ {Sp₀} → Src Sp₀ → EnvR ρ′ (ext ρι) ρ*′
  env′ Rs = envR (Ψ′ Rs) D′ D*′ hots hots-coh unended′ (conn-hangs→ Rs) (conn-hangs← Rs)
    where
      hots : ∀ {X} (i : X ∈ A ∷ Γ) → HotR i ρ′ (ext ρι) ρ*′ (Ψ′ Rs) D′ D*′
      hots (here refl) = conn-hot n s ρ uρ ρι ρ* uρ* env p p* a a* Rs
      hots (there j)   = old Rs j

      hots-coh : ∀ {X} (i : X ∈ A ∷ Γ) u u* n′ q q* (ad ad′ : Admits D′ q) (ad* ad*′ : Admits D*′ q*) {Sp Sp′} (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (al′ : Aligned (Ψ′ Rs) ρ′ Sp′ q q*)
                 (lk : LinkedOn (Ψ′ Rs) Sp q q*) (lk′ : LinkedOn (Ψ′ Rs) Sp′ q q*) N y
               → Same (Out.rel (hots i u u* n′ q q* ad ad* al lk)) (Out.rel (hots i u u* n′ q q* ad′ ad*′ al′ lk′)) N y
      hots-coh (here refl) = conn-hot-coh n s ρ uρ ρι ρ* uρ* env env p p* a a a* a* Rs Rs (λ _ _ → same refl (λ nl → nl) (λ pl → pl))
      hots-coh (there j) _ _ n′ q q* ad ad′ ad* ad*′ al al′ lk lk′ N y =
        let x = hot-coh env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD ad′) (admits-wk hD* ad*) (admits-wk hD* ad*′)
                  (λ i → al (there i)) (λ i → al′ (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk′) N y
        in same (φ≡ x) (nl→ x) (put→ x)

  -- The body's subscriptions cut the source's hot alike: the source sees
  -- the body's pair, before it and cutting it alike, cutting its rows
  -- alike; its images lie past the source, so under the annotation's
  -- reader they stay cut alike.
  conn-cut : ∀ {Sp} (Rs : Src Sp) → Aligned (maps env) ρ Sp p p* → LinkedOn (maps env) Sp p p*
           → ∀ N ⦃ _ : OkAt Sp N ⦄ → Alike (Ψ′ Rs (here refl) N) (Rows (hotOf (σ N))) (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  conn-cut Rs al lk N = alike
    (λ {k} x un nl → lvl-sub* (cut seen (src-row N x) un nl) (src-past {p*} {Rel.φ (Out.rel Rs) N k} (Rel.after-φ (Out.rel Rs) {N} (src-row N x) un nl)) (annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* k))
    (λ { x (l , (pt , e′ , y) , refl) → pl-sub (cut-put seen (src-row N x) (pt , e′ , y)) (past-src (Rel.after* (Out.rel Rs) y)) (sub (reader* p*)) })
    where
      seen = RestAt.seen (Out.rest Rs) N (alignedAt-⊕ {Ψ = maps env} {ρ = ρ} (λ i → al i N) (ix 0) (ix 0)) (cut-body (proj₁ (lk N))) (under-guard p (⊑-refl (p ⊕ [ ix 0 ])))

  ----------------------------------------------------------------------
  -- The connect's record

  P Q : ℕ → _
  P = Tab n (connect s b) ρ p
  Q = Tab* n ρι (connect s b) ρ* p*

  -- The body's tables.
  Bp : ℕ → Maybe (Tb.Listed B)
  Bp = Tab n b ρ′ (p ⊕ [ ix 0 ])

  isBody : ℕ → Pos → Bool
  isBody N y = anyᵇ (λ k → does (k ≟ᵖ y)) (keys (Bp N))

  -- THE CONNECT'S ROWS: the body's, then the source's own past the
  -- body's subscription, one label down, its subscribe burst as pins of
  -- the connect and the rest unsubscribed while the body runs.  A body
  -- row is imaged along the body's map; a source row at its annotated
  -- image, one label down, as the elaborated connect shows it.
  module ConnTab {Sp} (Rs : Src Sp) (Ob : Out n b ρ′ uρ′ (ext ρι) ρ*′ uρ*′ (Ψ′ Rs) Sp D′ D*′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])) where
    Rb : Rel Sp Bp (Tab* n (ext ρι) b ρ*′ (p* ⊕ [ ix 0 ])) (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
    Rb = Out.rel Ob

    φ′ : ℕ → Pos → Pos
    φ′ N y = if isBody N y then Rel.φ Rb N y else ψ (srcMap Rs N) (up y) ⊕ [ ix 0 ]

    -- A source row's skip, past the body's subscription, put at its image
    -- or where the hot's map puts the source's row.
    Put′ : ℕ → Pos → Pos → Set
    Put′ N y l = if isBody N y then Rel.Put Rb N y l
                 else (Σ _ λ e → TR (P N) y e) × (l ≡ φ′ N y ⊎ Σ Pos λ l′ → π (srcMap Rs N) (up y) l′ × l ≡ l′ ⊕ [ ix 0 ])

    -- A body row is late as the body says; a source row's skip is late
    -- where the source's row is late or a pin, whose image the source
    -- never placed.
    Late′ : ℕ → Pos → Set
    Late′ N y = if isBody N y then Rel.Late Rb N y
                else (Rel.Late (Out.rel Rs) N (up y) ⊎ Σ Pos λ r → TR (Tab n s ρ (p ⊕ [ ix 1 ]) N) (up y) (pin r))

    -- Few rows put on one image: a body row's through the body's, any
    -- other a plain row.
    ct-pb-few : ∀ N l → Σ (List Pos) λ ks → ∀ {k} → Put′ N k l → k ∈ ks
    ct-pb-few N l = proj₁ (Rel.pb-few Rb N l) ++ keys (P N) , λ {k} → go k
      where
        go : ∀ k → Put′ N k l → k ∈ proj₁ (Rel.pb-few Rb N l) ++ keys (P N)
        go k = if-case (isBody N k) (λ pt → ∈-++⁺ˡ (proj₂ (Rel.pb-few Rb N l) pt)) (λ pt → ∈-++⁺ʳ (proj₁ (Rel.pb-few Rb N l)) (in-keys (proj₂ (proj₁ pt))))

    bk′ : ℕ → Pos → List Pos
    bk′ N l = Rel.bk Rb N l ++ L.map (λ k → k ⊕ [ ix 0 ]) (Rel.bk (Out.rel Rs) N (up (up l)))

    postulate
      ct-corr        : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p p* (φ′ N) (Put′ N) (Late′ N) (TR (P N)) (TR (Q N))
      ct-in-bk       : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → Unpinned e → ¬ Late′ N k → k ∈ bk′ N (φ′ N k)
      ct-after-φ     : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → Unpinned e → ¬ Late′ N k → p* ≼ φ′ N k

    -- THE CONNECT'S HANGS: the body's boundaries, the source's subscribe
    -- burst, and the source's own kept past the body's (`ConnB`); each
    -- partnered with its image's (`ConnPair`).  Each table is a connect
    -- of its parts, the elaborated over the annotated source.
    RS : Rel Sp (Tab n s ρ (p ⊕ [ ix 1 ])) (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
    RS = Out.rel Rs

    σc : ℕ → EmissionSet A
    σc N = TR (Tab n s ρ (p ⊕ [ ix 1 ]) N)

    βc : ℕ → EmissionSet B
    βc N = TR (Bp N)

    σc* : ℕ → EmissionSet (AIE A)
    σc* N = TR (listC (3 + N) n (annotate (elab ρι s)) (ρ* N) (p* ⊕ [ ix 1 ]))

    βc* : ℕ → EmissionSet (IE B)
    βc* N = TR (Tab* n (ext ρι) b ρ*′ (p* ⊕ [ ix 0 ]) N)

    -- A source row's image: the hot's, under the annotation's reader;
    -- a late one placed where the hot puts it, or at that image.
    φσ : ℕ → Pos → Pos
    φσ N = ψ (srcMap Rs N)

    Pσ : ℕ → Pos → Pos → Set
    Pσ N k l = l ≡ ψ (srcMap Rs N) k ⊎ π (srcMap Rs N) k l

    -- The annotated source's hangs: its tree's.
    ct-ann-bd* : ℕ → Pos → Tag → Set
    ct-ann-bd* = bd n (annotate (elab ρι s)) ρ* uρ* (dbd (lw* env)) (p* ⊕ [ ix 1 ])

    ct-ann-bounded* : Cuts.Bounded σc* ct-ann-bd*
    ct-ann-bounded* = tree-bounded false n (annotate (elab ρι s)) ρ* uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*)

    ct-ann-out* : ∀ {N b g} → ct-ann-bd* N b g → b ≺ p* ⊎ (p* ⊕ [ ix 1 ]) ≺ b
    ct-ann-out* {N} {b} {g} = src-out false ρ* uρ* (lw* env) n (annotate (elab ρι s)) p* a* (tree-placed false n (annotate (elab ρι s)) ρ* uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*)) {N} {b} {g}

    ct-ann-held* : ∀ {N b q} → ct-ann-bd* N b (held q) → T (inside (p* ⊕ [ ix 1 ]) b) → (p* ⊕ [ ix 1 ]) ≼ q
    ct-ann-held* {N} {b} {q} = src-held false ρ* uρ* (lw* env) n (annotate (elab ρι s)) p* a* (tree-placed false n (annotate (elab ρι s)) ρ* uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*)) {N} {b} {q}

    ct-conn→  : ∀ {N y e} → TR (P N) y e → Connecting.ConnT p (σc N) (βc N) y e
    ct-conn→ {N} {y} {e} = conn-tr→ n s b uρ p {N} {y} {e}

    ct-conn←  : ∀ {N y e} → Connecting.ConnT p (σc N) (βc N) y e → TR (P N) y e
    ct-conn← {N} {y} {e} = conn-tr← n s b uρ p {N} {y} {e}

    ct-conn*→ : ∀ {N y e} → TR (Q N) y e → Connecting.ConnT p* (σc* N) (βc* N) y e
    ct-conn*→ {N} {y} {e} = conn-tr→ n (annotate (elab ρι s)) (elab (ext ρι) b) uρ* p* {N} {y} {e}

    ct-conn*← : ∀ {N y e} → Connecting.ConnT p* (σc* N) (βc* N) y e → TR (Q N) y e
    ct-conn*← {N} {y} {e} = conn-tr← n (annotate (elab ρι s)) (elab (ext ρι) b) uρ* p* {N} {y} {e}

    postulate
      ct-src-out  : ∀ {N b g} → Rel.Bd RS N b g → b ≺ p ⊎ (p ⊕ [ ix 1 ]) ≺ b
      ct-src-held : ∀ {N b q} → Rel.Bd RS N b (held q) → T (inside (p ⊕ [ ix 1 ]) b) → (p ⊕ [ ix 1 ]) ≼ q
      -- The source's boundaries and the body's rows, and back, both sides.
      ct-gap-sb  : ∀ {N b g y e} → Rel.Bd RS N b g → βc N y e → ¬ y ⊑ b
      ct-gap-bs  : ∀ {N b g k e} → Rel.Bd Rb N b g → σc N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ b
      ct-gap-sb* : ∀ {N b g y e} → ct-ann-bd* N b g → βc* N y e → ¬ y ⊑ b
      ct-gap-bs* : ∀ {N b g k e} → Rel.Bd* Rb N b g → σc* N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ b

    -- The body's rows lie past the connect.
    ct-body-after : ∀ {N c} → βc N c end → p ≺ c
    ct-body-after {N} {c} x = ≺-≼-≺ {p} {p ⊕ [ ix 0 ]} {c} (≺-ext p []) (Rel.after Rb x)

    ct-body-after* : ∀ {N c} → βc* N c end → p* ≺ c
    ct-body-after* {N} {c} x = ≺-≼-≺ {p*} {p* ⊕ [ ix 0 ]} {c} (≺-ext p* []) (Rel.after* Rb x)

    module CB  = ConnB p σc βc (Rel.Bd RS) (Rel.Bd Rb) (Rel.bounded RS) (Rel.bounded Rb)
      (λ {N} {b} {g} → ct-src-out {N} {b} {g}) (λ {N} {b} {q} → ct-src-held {N} {b} {q}) (λ {N} {c} → ct-body-after {N} {c})
      (λ {N} {b} {g} {y} {e} → ct-gap-sb {N} {b} {g} {y} {e}) (λ {N} {b} {g} {k} {e} → ct-gap-bs {N} {b} {g} {k} {e})
    module CB* = ConnB p* σc* βc* ct-ann-bd* (Rel.Bd* Rb) ct-ann-bounded* (Rel.bounded* Rb)
      (λ {N} {b} {g} → ct-ann-out* {N} {b} {g}) (λ {N} {b} {q} → ct-ann-held* {N} {b} {q}) (λ {N} {c} → ct-body-after* {N} {c})
      (λ {N} {b} {g} {y} {e} → ct-gap-sb* {N} {b} {g} {y} {e}) (λ {N} {b} {g} {k} {e} → ct-gap-bs* {N} {b} {g} {k} {e})
    module CP (N : ℕ) = ConnPair N p p* σc βc (Rel.Bd RS) (Rel.Bd Rb) (Rel.bounded RS) (Rel.bounded Rb)
      (λ {N} {b} {g} → ct-src-out {N} {b} {g}) (λ {N} {b} {q} → ct-src-held {N} {b} {q}) (λ {N} {c} → ct-body-after {N} {c})
      (λ {N} {b} {g} {y} {e} → ct-gap-sb {N} {b} {g} {y} {e}) (λ {N} {b} {g} {k} {e} → ct-gap-bs {N} {b} {g} {k} {e})
      σc* βc* ct-ann-bd* (Rel.Bd* Rb) ct-ann-bounded* (Rel.bounded* Rb)
      (λ {N} {b} {g} → ct-ann-out* {N} {b} {g}) (λ {N} {b} {q} → ct-ann-held* {N} {b} {q}) (λ {N} {c} → ct-body-after* {N} {c})
      (λ {N} {b} {g} {y} {e} → ct-gap-sb* {N} {b} {g} {y} {e}) (λ {N} {b} {g} {k} {e} → ct-gap-bs* {N} {b} {g} {k} {e})
      (λ _ → ⊥) (λ _ _ → ⊥) (φσ N) (Rel.φ Rb N) (φ′ N) (Rel.Late RS N) (Rel.Late Rb N) (Late′ N) (Pσ N) (Rel.Put Rb N) (Put′ N)

    -- WHAT THE PARTS OWE THE PAIR: the source's pair against the annotated
    -- source; one map and the parts' late rows and placements; the gaps; the
    -- body cutting each source mark pair alike; the burst holding
    -- partners together; the body's ends each other's images.
    postulate
      ct-src-bcorr  : ∀ N ⦃ _ : OkAt Sp N ⦄ → CP.IS.BCorr N
      ct-φc-body : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → βc N k e → φ′ N k ≡ Rel.φ Rb N k
      ct-φc-echo : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → σc N k e → φ′ N (k ⊕ [ ix 0 ]) ≡ φσ N k ⊕ [ ix 0 ]
      ct-late-body : ∀ {N k} ⦃ _ : OkAt Sp N ⦄ → Rel.Late Rb N k → Late′ N k
      ct-late-echo : ∀ {N k} ⦃ _ : OkAt Sp N ⦄ → Rel.Late RS N k → Late′ N (k ⊕ [ ix 0 ])
      ct-put-split : ∀ {N k e l} ⦃ _ : OkAt Sp N ⦄ → CB.Cc N k e → Put′ N k l
                   → (Σ (Ev B) λ e′ → βc N k e′ × Rel.Put Rb N k l)
                   ⊎ (Σ Pos λ j → Σ (Ev A) λ e′ → Σ Pos λ l₀ → σc N j e′ × k ≡ j ⊕ [ ix 0 ] × Pσ N j l₀ × l ≡ l₀ ⊕ [ ix 0 ])
      ct-img     : ∀ {N k} ⦃ _ : OkAt Sp N ⦄ → Own (CB.Cc N) (Late′ N) k → Σ (Ev (IE B)) (CB*.Cc N (φ′ N k))
      ct-put-row : ∀ {N k e l} ⦃ _ : OkAt Sp N ⦄ → CB.Cc N k e → Put′ N k l → Σ (Ev (IE B)) (CB*.Cc N l)
      ct-gap-src   : ∀ {N b g y e} → Rel.Bd RS N b g → CB.Cc N y e → ¬ y ⊑ b
      ct-gap-src*  : ∀ {N b g y e} → ct-ann-bd* N b g → CB*.Cc N y e → ¬ y ⊑ b
      ct-held-src  : ∀ {N b q y e} → Rel.Bd RS N b (held q) → CB.Cc N y e → ¬ y ⊑ q
      ct-held-src* : ∀ {N b q y e} → ct-ann-bd* N b (held q) → CB*.Cc N y e → ¬ y ⊑ q
      ct-held-body  : ∀ {N b q y e} → Rel.Bd Rb N b (held q) → CB.Cc N y e → ¬ y ⊑ q
      ct-held-body* : ∀ {N b q y e} → Rel.Bd* Rb N b (held q) → CB*.Cc N y e → ¬ y ⊑ q
      ct-body-src : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → CP.IS.Between N z z*
                  → Btw (Own (βc N) (Rel.Late Rb N)) (Rel.φ Rb N) z z*
      ct-body-src-put : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → CP.IS.PutBefore N z z*
                      → PB (OwnPut (βc N) (Rel.Put Rb N)) z z*
      ct-body-src-put← : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → CP.IS.PutAfter N z z*
                       → PA (OwnPut (βc N) (Rel.Put Rb N)) z z*
      ct-home→ : ∀ {N b b* g g*} ⦃ _ : OkAt Sp N ⦄ → Rel.Bd RS N b g → ct-ann-bd* N b* g* → CP.IS.Between N b b*
               → T (inside (p ⊕ [ ix 1 ]) b) → T (inside (p* ⊕ [ ix 1 ]) b*)
      ct-home← : ∀ {N b b* g g*} ⦃ _ : OkAt Sp N ⦄ → Rel.Bd RS N b g → ct-ann-bd* N b* g* → CP.IS.Between N b b*
               → T (inside (p* ⊕ [ ix 1 ]) b*) → T (inside (p ⊕ [ ix 1 ]) b)
      ct-end→ : ∀ {N c} ⦃ _ : OkAt Sp N ⦄ → βc N c end → ¬ Rel.Late Rb N c × βc* N (Rel.φ Rb N c) end
      ct-end← : ∀ {N c*} ⦃ _ : OkAt Sp N ⦄ → βc* N c* end → Σ Pos λ c → βc N c end × ¬ Rel.Late Rb N c × c* ≡ Rel.φ Rb N c
      ct-rows-after  : ∀ {N k e} → CB.Cc N k e → p ≺ k
      ct-rows-after* : ∀ {N k e} → CB*.Cc N k e → p* ≺ k

    -- THE BODY'S PAIR CUTS ITS SOURCE ALIKE: the source is the first hot
    -- of the body's scope, so the body's partners cut it alike
    -- (`RestAt.bcorr-env`).  Its rows are the source's table's, its images
    -- the annotated rows under the reader, its placements the source's.
    postulate
      -- No source row lies past the source's end.
      ct-src-hot : ∀ {N k e} → σc N k e → Rows (hotOf (σ N)) k e
      -- A source row that is pinned or late is placed at its image.
      ct-src-img : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → σc N k e → (Unpinned e × ¬ Rel.Late RS N k) ⊎ π (srcMap Rs N) k (φσ N k)

    src-cut : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → EnvCut (Ψ′ Rs) ρ′ N z z* → CP.SrcCut N z z*
    src-cut {N} {z} {z*} ((bs , pbs , pas) , _) = btw , pb , pa
      where
        btw : Btw (CP.SrcRow N) (φσ N) z z*
        btw (inj₁ (e , x , un , nl)) = bs (e , ct-src-hot x , un , nl)
        btw (inj₂ ())

        pb : PB (CP.SrcPut N) z z*
        pb (inj₁ ((e , x) , inj₂ pl)) kz = pbs ((e , ct-src-hot x) , pl) kz
        pb (inj₁ ((e , x) , inj₁ refl)) kz with ct-src-img x
        ... | inj₁ (un , nl) = proj₁ (bs (e , ct-src-hot x , un , nl)) kz
        ... | inj₂ pl        = pbs ((e , ct-src-hot x) , pl) kz
        pb (inj₂ ()) _

        pa : PA (CP.SrcPut N) z z*
        pa (inj₁ ((e , x) , inj₂ pl)) lz = pas ((e , ct-src-hot x) , pl) lz
        pa (inj₁ ((e , x) , inj₁ refl)) lz with ct-src-img x
        ... | inj₁ (un , nl) = proj₂ (bs (e , ct-src-hot x , un , nl)) lz
        ... | inj₂ pl        = pas ((e , ct-src-hot x) , pl) lz
        pa (inj₂ ()) _

    ct-body-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → CP.IB.BCorrX N (CP.SrcCut N)
    ct-body-bcorr N = Inter.weakenX _ _ _ _ _ (λ {z} {z*} x → src-cut {N} {z} {z*} (proj₁ x)) (RestAt.bcorr-env (Out.rest Ob) N)

    ct-bd ct-bd* : ℕ → Pos → Tag → Set
    ct-bd  = CB.CBd
    ct-bd* = CB*.CBd

    ct-bounded : Cuts.Bounded (λ N → TR (P N)) ct-bd
    ct-bounded = bounded-≃ (λ {N} {y} {e} → ct-conn← {N} {y} {e}) (λ {N} {y} {e} → ct-conn→ {N} {y} {e}) CB.bounded

    ct-bounded* : Cuts.Bounded (λ N → TR (Q N)) ct-bd*
    ct-bounded* = bounded-≃ (λ {N} {y} {e} → ct-conn*← {N} {y} {e}) (λ {N} {y} {e} → ct-conn*→ {N} {y} {e}) CB*.bounded

    postulate
      -- THE CONNECT'S HANGS ACROSS CUTS: its body's and its source's, as
      -- at one cut.
      ct-stable : Stable Sp (λ N → TR (P N)) (λ N → TR (Q N)) φ′ Put′ Late′ ct-bd ct-bd*

    -- A put skip is imaged as any row is, at a row of the elaborated
    -- connect, so over no boundary.
    ct-put-off* : ∀ {N k l b g} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k skip → ¬ Late′ N k → Put′ N k l → ct-bd* N b g → ¬ φ′ N k ⊑ b
    ct-put-off* x nl _ b₀ = Cuts.Bounded.gap CB*.bounded b₀ (proj₂ (ct-img (skip , ct-conn→ x , tt , nl)))

    ct-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (P N)) (Late′ N)) (φ′ N) (OwnPut (TR (P N)) (Put′ N)) (ct-bd N) (ct-bd* N)
    ct-bcorr N = Sub.restrict
      (λ { (e , x , un , nl) → inj₁ (e , ct-conn→ x , un , nl) })
      (λ { ((e , x) , pl) → inj₁ ((e , ct-conn→ x) , pl) })
      (CP.Pair.corr N (ct-src-bcorr N) (ct-body-bcorr N)
        (λ {k} {e} → ct-φc-body {N} {k} {e}) (λ {k} {e} → ct-φc-echo {N} {k} {e}) (λ ())
        (λ {k} → ct-late-body {N} {k}) (λ {k} → ct-late-echo {N} {k})
        (λ {k} {e} {l} → ct-put-split {N} {k} {e} {l}) (λ {k} → ct-img {N} {k}) (λ {k} {e} {l} → ct-put-row {N} {k} {e} {l})
        (λ {b} {g} {y} {e} → ct-gap-src {N} {b} {g} {y} {e}) (λ {b} {g} {y} {e} → ct-gap-src* {N} {b} {g} {y} {e})
        (λ {b} {q} {y} {e} → ct-held-src {N} {b} {q} {y} {e}) (λ {b} {q} {y} {e} → ct-held-src* {N} {b} {q} {y} {e})
        (λ {b} {q} {y} {e} → ct-held-body {N} {b} {q} {y} {e}) (λ {b} {q} {y} {e} → ct-held-body* {N} {b} {q} {y} {e})
        (λ {z} {z*} → ct-body-src {N} {z} {z*}) (λ {z} {z*} → ct-body-src-put {N} {z} {z*}) (λ {z} {z*} → ct-body-src-put← {N} {z} {z*})
        (λ {b} {b*} {g} {g*} → ct-home→ {N} {b} {b*} {g} {g*}) (λ {b} {b*} {g} {g*} → ct-home← {N} {b} {b*} {g} {g*})
        (λ {c} → ct-end→ {N} {c}) (λ {c*} → ct-end← {N} {c*})
        (λ {k} {e} → ct-rows-after {N} {k} {e}) (λ {k} {e} → ct-rows-after* {N} {k} {e}) (λ ()))

    -- One event at a position, none under another: each table is listed
    -- off its lawful emission set.
    ct-func : ∀ {N y e e′} → TR (P N) y e → TR (P N) y e′ → e ≡ e′
    ct-func = tab-func n (connect s b) uρ (lw env) a

    ct-func* : ∀ {N y e e′} → TR (Q N) y e → TR (Q N) y e′ → e ≡ e′
    ct-func* = tab-func n (elab ρι (connect s b)) uρ* (lw* env) a*

    ct-flat : ∀ {N y e l ys e′} → TR (P N) y e → TR (P N) (y ⊕ (l ∷ ys)) e′ → ⊥
    ct-flat = tab-flat n (connect s b) uρ (lw env) a

    ct-flat* : ∀ {N y e l ys e′} → TR (Q N) y e → TR (Q N) (y ⊕ (l ∷ ys)) e′ → ⊥
    ct-flat* = tab-flat n (elab ρι (connect s b)) uρ* (lw* env) a*

    ct-got : ∀ N → Got (P N)
    ct-got N = got-ok (3 + N) n (connect s b) {ρ N} (uρ N) p

    ct-pin-in : ∀ {N l r} → TR (P N) l (pin r) → T (inside r l)
    ct-pin-in {N} = pin-ok (3 + N) n (connect s b) {ρ N} p

    ct-after : ∀ {N k e} → TR (P N) k e → p ≼ k
    ct-after {N} = after-ok (3 + N) n (connect s b) {ρ N} p

    ct-got* : ∀ N → Got (Q N)
    ct-got* N = got-ok (3 + N) n (elab ρι (connect s b)) {ρ* N} (uρ* N) p*

    ct-pin-in* : ∀ {N l r} → TR (Q N) l (pin r) → T (inside r l)
    ct-pin-in* {N} = pin-ok (3 + N) n (elab ρι (connect s b)) {ρ* N} p*

    ct-after* : ∀ {N l e} → TR (Q N) l e → p* ≼ l
    ct-after* {N} = after-ok (3 + N) n (elab ρι (connect s b)) {ρ* N} p*

    ct-pin-after* : ∀ {N l r} → TR (Q N) l (pin r) → p* ≼ r
    ct-pin-after* {N} = pin-after-ok (3 + N) n (elab ρι (connect s b)) {ρ* N} p*

    rel′ : Rel Sp P Q p p*
    rel′ = record
      { φ = φ′ ; Put = Put′ ; Late = Late′ ; corr = ct-corr ; bk = bk′ ; in-bk = ct-in-bk ; pb-few = ct-pb-few
      ; func = ct-func ; func* = ct-func* ; flat = ct-flat ; flat* = ct-flat*
      ; pin-in = ct-pin-in ; pin-in* = ct-pin-in* ; got = ct-got ; got* = ct-got*
      ; after = ct-after ; after* = ct-after* ; after-φ = ct-after-φ ; pin-after* = ct-pin-after*
      ; Bd = ct-bd ; Bd* = ct-bd* ; bounded = ct-bounded ; bounded* = ct-bounded* ; bcorr = ct-bcorr ; across = across-of ct-bcorr ct-stable ; steady = steady-of ct-stable ; skip-off* = ct-put-off* }

  conn-tab : ∀ {Sp} (Rs : Src Sp) → Out n b ρ′ uρ′ (ext ρι) ρ*′ uρ*′ (Ψ′ Rs) Sp D′ D*′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]) → Rel Sp P Q p p*
  conn-tab = ConnTab.rel′

  postulate
    -- The connect's rows are the body's and the source's, each carrying
    -- its own order facts; the source's pins are its subscribe burst.
    conn-order : ∀ {Sp} (Rs : Src Sp) (Ob : Out n b ρ′ uρ′ (ext ρι) ρ*′ uρ*′ (Ψ′ Rs) Sp D′ D*′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]))
              → Aligned (maps env) ρ Sp p p* → LinkedOn (maps env) Sp p p* → Rest (maps env) ρ (conn-tab Rs Ob)

  -- The body's subscriptions cut every hot alike: the source's by
  -- `conn-cut`, the rest as the connect's did.
  al′ : ∀ {Sp} (Rs : Src Sp) → Aligned (maps env) ρ Sp p p* → LinkedOn (maps env) Sp p p* → Aligned (Ψ′ Rs) ρ′ Sp (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  al′ Rs al lk (here refl) N = conn-cut Rs al lk N
  al′ Rs al lk (there j)   N = aligned-⊕ {Ψ = maps env} {ρ = ρ} al (ix 0) (ix 0) j N

  -- The body is live where the connect is: the new hot is its source's,
  -- related at the connect's cuts.
  lk′ : ∀ {Sp} (Rs : Src Sp) → LinkedOn (maps env) Sp p p* → LinkedOn (Ψ′ Rs) Sp (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  lk′ Rs lk N ⦃ o ⦄ = linked-r (linked-l (proj₁ (lk N)) (ix 0)) (ix 0) , live′
    where
      live′ : HotsLive (Ψ′ Rs) N
      live′ (here refl) = o
      live′ (there j)   = proj₂ (lk N) j

-- THE CONNECT'S CHILDREN: the source's record, two labels down, and the
-- body's, in the scope the source's hot extends.
module ConnRel {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) (Fs : Full n s) (Fb : Full n b)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*) {Sp} (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*) where
  module CE = ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  module C  = Conn n s b ρ uρ ρι ρ* uρ* env p p* a a*

  -- The source's and the body's alignments and links, named so two
  -- environments' relations compare argument by argument.
  alS : Aligned (maps env) ρ Sp (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
  alS i N = alike-r (alike-r (alike-l (al i N) (ix 1)) (ix 1)) (ix 1)

  lkS : LinkedOn (maps env) Sp (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
  lkS = linked-on {Ψ = maps env} {y = p} {y* = p*} (λ l → linked-r (linked-r (linked-l l (ix 1)) (ix 1)) (ix 1)) lk

  Rs : CE.Src Sp
  Rs = Fs ρ uρ ρι ρ* uρ* env (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
         (admits-step (lw env) a) (admits-step (lw* env) (admits-step (lw* env) a*)) alS lkS

  lkB : LinkedOn (CE.Ψ′ Rs) Sp (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  lkB = C.lk′ Rs lk

  Ob : Out n b CE.ρ′ CE.uρ′ (ext ρι) CE.ρ*′ CE.uρ*′ (CE.Ψ′ Rs) Sp CE.D′ CE.D*′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  Ob = Fb CE.ρ′ CE.uρ′ (ext ρι) CE.ρ*′ CE.uρ*′ (C.env′ Rs) (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
         CE.body-ad CE.body-ad* (C.al′ Rs al lk) lkB

conn-rel : ∀ {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) → Full n s → Full n b → Full n (connect s b)
conn-rel {Γ} {A} n s b Fs Fb ρ uρ {Δ} ρι ρ* uρ* env p p* a a* {Sp} al lk =
  out (C.conn-tab Rs Ob) (C.conn-order Rs Ob al lk) (cbd-map (Out.bd-pin Rs) (subst (λ (β : BdEnv (A ∷ Γ)) → SameBd (Rel.Bd (Out.rel Ob)) (bdP n b CE.ρ′ CE.uρ′ β (p ⊕ [ ix 0 ]))) CE.D′-bd (Out.bd-pin Ob)))
      (cbd-map same-bd (subst (λ (β : BdEnv (AIE A ∷ Δ)) → SameBd (Rel.Bd* (Out.rel Ob)) (bd n (elab (ext ρι) b) CE.ρ*′ CE.uρ*′ β (p* ⊕ [ ix 0 ]))) CE.D*′-bd (Out.bd-pin* Ob)))
  where open ConnRel n s b Fs Fb ρ uρ ρι ρ* uρ* env p p* a a* {Sp} al lk

-- Rows late alike on each branch of a test are late alike under it.
put-if : ∀ (c : Bool) {A A′ B B′ : Set} → (c ≡ true → A → A′) → (c ≡ false → B → B′) → (if c then A else B) → (if c then A′ else B′)
put-if true  t _ = t refl
put-if false _ f = f refl

late-if : ∀ (c : Bool) {A A′ B B′ : Set} → (c ≡ true → ¬ A → ¬ A′) → (c ≡ false → ¬ B → ¬ B′)
        → ¬ (if c then A else B) → ¬ (if c then A′ else B′)
late-if true  t _ = t refl
late-if false _ f = f refl

-- A connect's two environments: its children's coherence at each.
module ConnCoh {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) (Fs : Full n s) (Fb : Full n b) (cs : Coh n s Fs) (cb : Coh n b Fb)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (E E′ : EnvR ρ ρι ρ*) (ee : EnvEq E E′) (p p* : Pos)
  (a : Admits (lw E) p) (a′ : Admits (lw E′) p) (a* : Admits (lw* E) p*) (a*′ : Admits (lw* E′) p*)
  {Sp Sp′} (al : Aligned (maps E) ρ Sp p p*) (al′ : Aligned (maps E′) ρ Sp′ p p*) (lk : LinkedOn (maps E) Sp p p*) (lk′ : LinkedOn (maps E′) Sp′ p p*) where

  sφ : ∀ N y → Same (Out.rel (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)) (Out.rel (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) N y
  sφ = cs ρ uρ ρι ρ* uρ* E E′ ee (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
         (admits-step (lw E) a) (admits-step (lw E′) a′)
         (admits-step (lw* E) (admits-step (lw* E) a*)) (admits-step (lw* E′) (admits-step (lw* E′) a*′)) (ConnRel.alS n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.alS n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.lkS n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.lkS n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)

  -- The two bodies' hot maps.
  Ψ₁ Ψ₁′ : Maps (A ∷ Γ)
  Ψ₁  = ConnRel.CE.Ψ′ n s b Fs Fb ρ uρ ρι ρ* uρ* E  p p* a  a*  al  lk  (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E  p p* a  a*  al  lk)
  Ψ₁′ = ConnRel.CE.Ψ′ n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′ (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)

  ee′ : EnvEq ((ConnRel.C.env′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)) ((ConnRel.C.env′ n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′))
  ee′ (here refl) = conn-hot-coh n s ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) sφ
  ee′ (there j) _ _ n′ q q* ad ad′ ad* ad*′ al₁ al₁′ lk₁ lk₁′ N′ y′ =
    let x = ee j uρ uρ* n′ q q* (admits-wk (ConnRel.CE.hD n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) ad) (admits-wk (ConnRel.CE.hD n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) ad′)
               (admits-wk (ConnRel.CE.hD* n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) ad*) (admits-wk (ConnRel.CE.hD* n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) ad*′) (λ i → al₁ (there i)) (λ i → al₁′ (there i)) (lk-tail {Ψ = Ψ₁} {q = q} {q* = q*} lk₁) (lk-tail {Ψ = Ψ₁′} {q = q} {q* = q*} lk₁′) N′ y′
    in same (φ≡ x) (nl→ x) (put→ x)

  bφ : ∀ N y → Same (Out.rel (ConnRel.Ob n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)) (Out.rel (ConnRel.Ob n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) N y
  bφ = cb (ConnRel.CE.ρ′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.CE.uρ′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ext ρι) (ConnRel.CE.ρ*′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.CE.uρ*′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) ((ConnRel.C.env′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)) ((ConnRel.C.env′ n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) ee′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
         (ConnRel.CE.body-ad n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.CE.body-ad n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.CE.body-ad* n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.CE.body-ad* n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) ((ConnRel.C.al′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) al lk) ((ConnRel.C.al′ n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) al′ lk′) (ConnRel.lkB n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.lkB n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)

  -- The map: the body's on the body's rows, the source's one label down
  -- on the rest.
  conn-φ : ∀ N y → Rel.φ (Out.rel (conn-rel n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)) N y
                 ≡ Rel.φ (Out.rel (conn-rel n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) N y
  conn-φ N y = if-≡ refl (λ _ → φ≡ (bφ N y)) (λ _ → cong (λ u → (u ⊕ˡ annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* (up y)) ⊕ [ ix 0 ]) (φ≡ (sφ N (up y))))

  -- The late rows, alike on each branch.
  conn-nl : ∀ N y → ¬ Rel.Late (Out.rel (conn-rel n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)) N y
                  → ¬ Rel.Late (Out.rel (conn-rel n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) N y
  conn-nl N y = late-if ((ConnRel.C.isBody n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) N y) (λ _ → nl→ (bφ N y))
                  (λ _ nl → [ (λ lt → nl→ (sφ N (up y)) (λ lt₀ → nl (inj₁ lt₀)) lt) , (λ pn → nl (inj₂ pn)) ]′)

  -- The placements, alike on each branch: the body's by the body's, a
  -- source row's at its image or through the source's placements.
  conn-put : ∀ N y {l} → Rel.Put (Out.rel (conn-rel n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)) N y l
                       → Rel.Put (Out.rel (conn-rel n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) N y l
  conn-put N y {l} = put-if ((ConnRel.C.isBody n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) N y) (λ _ → put→ (bφ N y))
    (λ _ → λ { (r , inj₁ e) → r , inj₁ (trans e (conn-φ N y))
             ; (r , inj₂ (l′ , (l₀ , (pu , y*) , e₀) , e)) → r , inj₂ (l′ , (l₀ , (put→ (sφ N (up y)) pu , y*) , e₀) , e) })

  -- Both, in the spelling `Coh` checks against.
  conn-same : ∀ N y → CohAt n (connect s b) (conn-rel n s b Fs Fb) ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ al al′ lk lk′ N y
  conn-same N y = same (conn-φ N y) (conn-nl N y) (conn-put N y)

-- A connect's map and late rows are its body's on the body's rows and
-- its source's one label down on the rest: coherent where both children are, the body's
-- scopes related by the hot's coherence and the outer environments'.
conn-coh : ∀ {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) (Fs : Full n s) (Fb : Full n b)
         → Coh n s Fs → Coh n b Fb → Coh n (connect s b) (conn-rel n s b Fs Fb)
conn-coh n s b Fs Fb cs cb ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ {Sp} {Sp′} al al′ lk lk′ = CC.conn-same
  where module CC = ConnCoh n s b Fs Fb cs cb ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ {Sp} {Sp′} al al′ lk lk′

------------------------------------------------------------------------
-- The one-to-one formers and `defer`, over any child

map-rel : ∀ {Γ A B} n (f : A → B) (s : Obs Timeline Γ A) → Full n s → Full n (map f s)
map-rel n f s Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
  let O = Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk in out (map-tab f (Out.rel O)) (map-order f (Out.rel O) (Out.rest O)) (Out.bd-pin O) (Out.bd-pin* O)

map-coh : ∀ {Γ A B} n (f : A → B) (s : Obs Timeline Γ A) (Fs : Full n s) → Coh n s Fs → Coh n (map f s) (map-rel n f s Fs)
map-coh n f s Fs cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y =
  let c = cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y in same (φ≡ c) (nl→ c) (put→ c)

scan-rel : ∀ {Γ A B} n (f : B → A → B) (z : B) (s : Obs Timeline Γ A) → Full n s → Full n (scan f z s)
scan-rel n f z s Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
  let O = Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk in out (scan-tab f z (Out.rel O) uP uQ) (scan-order f z (Out.rel O) uP uQ (Out.rest O)) (Out.bd-pin O) (Out.bd-pin* O)
  where
    uP = λ N → listC-ok (3 + N) n s (uρ N) p
    uQ = λ N → listC-ok (3 + N) n (elab ρι s) (uρ* N) p*

scan-coh : ∀ {Γ A B} n (f : B → A → B) (z : B) (s : Obs Timeline Γ A) (Fs : Full n s) → Coh n s Fs → Coh n (scan f z s) (scan-rel n f z s Fs)
scan-coh n f z s Fs cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y =
  let c = cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y in same (φ≡ c) (nl→ c) (put→ c)

take-rel : ∀ {Γ A} n i (q : A → Bool) (s : Obs Timeline Γ A) → Full n s → Full n (takeWhile i q s)
take-rel n i q s Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
  let O = Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk in out (take-tab i q (Out.rel O)) (take-order i q (Out.rel O) (Out.rest O)) (keep-map {i = i} {q = q} {c = λ N → TR (Tab n s ρ p N)} {Bd = Rel.Bd (Out.rel O)} (take-bd i q (Out.rel O)) (Out.bd-pin O))
      (keep-map {i = i} {q = passes q} {c = λ N → TR (Tab* n ρι s ρ* p* N)} {Bd = Rel.Bd* (Out.rel O)} (take-bd* i q (Out.rel O)) (Out.bd-pin* O))

take-coh : ∀ {Γ A} n i (q : A → Bool) (s : Obs Timeline Γ A) (Fs : Full n s) → Coh n s Fs → Coh n (takeWhile i q s) (take-rel n i q s Fs)
take-coh n i q s Fs cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ =
  take-cong i q (Out.rel (Fs ρ uρ ρι ρ* uρ* E p p* a a* al lk)) (Out.rel (Fs ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′))
    (cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′)

defer-rel : ∀ {Γ A} n (l : Later Timeline Γ A) → Full n (Later.force l) → Full (suc n) (defer l)
defer-rel n l Fl ρ uρ ρι ρ* uρ* env p p* a a* al lk =
  let O = Fl ρ uρ ρι ρ* uρ* env (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ]) (admits-step (lw env) a) (admits-step (lw* env) a*) (aligned-⊕ {Ψ = maps env} {ρ = ρ} al (ix 1) (ix 1)) (linked-on {Ψ = maps env} {y = p} {y* = p*} (λ l → linked-r (linked-l l (ix 1)) (ix 1)) lk)
  in out (defer-tab p p* (Out.rel O)) (defer-order p p* (Out.rel O) (Out.rest O) al lk) (Out.bd-pin O) (Out.bd-pin* O)

defer-coh : ∀ {Γ A} n (l : Later Timeline Γ A) (Fl : Full n (Later.force l)) → Coh n (Later.force l) Fl → Coh (suc n) (defer l) (defer-rel n l Fl)
defer-coh n l Fl cl ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ =
  defer-cong p p* (Out.rel (Fl ρ uρ ρι ρ* uρ* E (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ]) (admits-step (lw E) a) (admits-step (lw* E) a*) al₁ lk₁))
                  (Out.rel (Fl ρ uρ ρι ρ* uρ* E′ (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ]) (admits-step (lw E′) a′) (admits-step (lw* E′) a*′) al₁′ lk₁′))
    (cl ρ uρ ρι ρ* uρ* E E′ ee (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
      (admits-step (lw E) a) (admits-step (lw E′) a′) (admits-step (lw* E) a*) (admits-step (lw* E′) a*′) al₁ al₁′ lk₁ lk₁′)
  where
    al₁  = aligned-⊕ {Ψ = maps E}  {ρ = ρ} al  (ix 1) (ix 1)
    al₁′ = aligned-⊕ {Ψ = maps E′} {ρ = ρ} al′ (ix 1) (ix 1)
    lk₁  = linked-on {Ψ = maps E} {y = p} {y* = p*} (λ l → linked-r (linked-l l (ix 1)) (ix 1)) lk
    lk₁′ = linked-on {Ψ = maps E′} {y = p} {y* = p*} (λ l → linked-r (linked-l l (ix 1)) (ix 1)) lk′

------------------------------------------------------------------------
-- Every author subterm

-- EVERY AUTHOR SUBTERM'S CUTS CORRESPOND.  An author's cold only: a
-- `fresh` cold emits the position it is subscribed at, and its
-- elaboration is subscribed deeper, so no map matches its value to the
-- plain one.
rel : ∀ {Γ A} n (o : SObs Γ A) → Full n (plain o)

-- EVERY AUTHOR SUBTERM'S MAP AND LATE ROWS ARE ITS SUBSCRIPTIONS' (`Coh`): a leaf's map
-- reads no environment, a one-to-one former's is its child's through its
-- table, a `connected`'s is its hot's, and a `flatMap`'s and a
-- `connect`'s are their children's.
rel-coh : ∀ {Γ A} n (o : SObs Γ A) → Coh n (plain o) (rel n o)

rel n (cold (fixedˢ m)) ρ uρ ρι ρ* uρ* env p p* a a* al lk = out (cold-tab m n ρ* uρ* (lw* env) p p* a* (proj₁ a)) (cold-order m n ρ* uρ* (lw* env) (maps env) p p* a* (proj₁ a) al lk) same-bd same-bd
rel n empty             ρ uρ ρι ρ* uρ* env p p* a a* al lk =
  out (of-tab [] (λ x → instEmit (value x) root) (λ _ → refl) p p*) (of-order [] _ _ (maps env) ρ p p* al lk) same-bd same-bd
rel n (of xs)           ρ uρ ρι ρ* uρ* env p p* a a* al lk =
  out (of-tab xs (λ x → instEmit (value x) root) (λ _ → refl) p p*) (of-order xs _ _ (maps env) ρ p p* al lk) same-bd same-bd
rel n (map f s)         = map-rel n f (plain s) (rel n s)
rel n (scan f z s)      = scan-rel n f z (plain s) (rel n s)
rel n (takeWhile i q s) = take-rel n i q (plain s) (rel n s)
rel n (flatMap op f s)  = flat-rel n op (λ a → plain (f a)) (plain s) (rel n s) (λ a → rel n (f a)) (λ a → rel-coh n (f a))
rel n (connect s b)     = conn-rel n (plain s) (plain b) (rel n s) (rel n b)
rel n (connected i)     ρ uρ ρι ρ* uρ* env p p* a a* al lk = hot env i uρ uρ* n p p* a a* al lk
rel zero    (defer l)   ρ uρ ρι ρ* uρ* env p p* a a* al lk = out (spin-tab p p*) (spin-order (maps env) ρ p p* al lk) same-bd same-bd
rel (suc n) (defer l)   = defer-rel n (plainˡ l) (rel n (Later.force l))

rel-coh n (cold (fixedˢ m)) ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same refl (λ nl → nl) (λ pl → pl)
rel-coh n empty             ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same refl (λ nl → nl) (λ pl → pl)
rel-coh n (of xs)           ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same refl (λ nl → nl) (λ pl → pl)
rel-coh n (map f s)         = map-coh n f (plain s) (rel n s) (rel-coh n s)
rel-coh n (scan f z s)      = scan-coh n f z (plain s) (rel n s) (rel-coh n s)
rel-coh n (takeWhile i q s) = take-coh n i q (plain s) (rel n s) (rel-coh n s)
rel-coh n (flatMap op f s)  =
  flat-coh n op (λ a → plain (f a)) (plain s) (rel n s) (λ a → rel n (f a)) (λ a → rel-coh n (f a)) (rel-coh n s)
rel-coh n (connect s b)     = conn-coh n (plain s) (plain b) (rel n s) (rel n b) (rel-coh n s) (rel-coh n b)
rel-coh n (connected i)     ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ = ee i uρ uρ* n p p* a a′ a* a*′ al al′ lk lk′
rel-coh zero    (defer l)   ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same refl (λ nl → nl) (λ pl → pl)
rel-coh (suc n) (defer l)   = defer-coh n (plainˡ l) (rel n (Later.force l)) (rel-coh n (Later.force l))
