{-# OPTIONS --guardedness #-}

-- THE CONNECT'S RECORD: the body's rows, then the source's one label
-- down, its subscribe burst as pins (`Conn.ConnTab`); the body read in
-- the scope the source's hot extends (`Conn.env′`), subscribed under the
-- connect's first label.
module simultaneous.ConnTable where

open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (Bool; true; false; T; if_then_else_; _∨_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
open import Data.Unit using (⊤; tt)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst; sym)
open import Relation.Nullary using (¬_; does)

open import Tree using (Obs; Later; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; inside; _⊕_)
open import denotation.Events using (Timeline; From; fresh; <ᵖ-part)
open import Data.Bool.Properties using (T-≡; ∨-zeroʳ)
open import Function using (Equivalence)
open import denotation.EmissionSet using (Ev; end; skip; EmissionSet; Unpinned; pin; _≺_; _≼_; module Connecting)
open import denotation.Laws.Modulus using (≺-ext; ≺-≼-≺; ≺-irrefl; ≺-trans)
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
open import simultaneous.ConnPairX using (module ConnPairX)
open import simultaneous.HorizonCorr using (module Inter; module Sub; Own; OwnPut; Btw; PB; PA)
open import denotation.Up using (up; up-⊕)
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
open import simultaneous.TableFlat using (if-≡; any-≟)
open import quickcheck.Tabled.Exact.Base using (≟-refl)
open import simultaneous.TableHot using (reader*; annZs; module ConnEnv; conn-hot; conn-hot-coh)
open import simultaneous.JoinRest using (lvl-sub*)
open import simultaneous.InstEmit using (instEmit; value)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; passes)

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

-- A test known true or false picks its branch.
if-t : ∀ {X : Set} {c : Bool} {x y : X} → c ≡ true → (if c then x else y) ≡ x
if-t refl = refl

if-f : ∀ {X : Set} {c : Bool} {x y : X} → c ≡ false → (if c then x else y) ≡ y
if-f refl = refl

if-t→ : ∀ {c : Bool} {X Y : Set} → c ≡ true → (if c then X else Y) → X
if-t→ refl x = x

if-t← : ∀ {c : Bool} {X Y : Set} → c ≡ true → X → (if c then X else Y)
if-t← refl x = x

if-f→ : ∀ {c : Bool} {X Y : Set} → c ≡ false → (if c then X else Y) → Y
if-f→ refl y = y

if-f← : ∀ {c : Bool} {X Y : Set} → c ≡ false → Y → (if c then X else Y)
if-f← refl y = y

-- A position a list holds is found by the test.
any-in : ∀ {xs k} → k ∈ xs → anyᵇ (λ k′ → does (k′ ≟ᵖ k)) xs ≡ true
any-in {k = k} (here refl) rewrite ≟-refl k = refl
any-in {x ∷ _} (there m) rewrite any-in m = ∨-zeroʳ (does (x ≟ᵖ _))

-- A key of a table is one of its rows.
key-row : ∀ {X : Set} {m : Maybe (Tb.Listed X)} {k} → k ∈ keys m → Σ (Ev X) (TR m k)
key-row {m = just L} km with ∈-map⁻ proj₁ km
... | (k′ , e) , r , refl = e , L , refl , r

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

    -- A body row put where the body puts it, on the body's elaborated
    -- row; a source row's first child, past the body's subscription, at
    -- its image where the source's row is imaged, or where the hot's map
    -- puts the source's row.
    Put′ : ℕ → Pos → Pos → Set
    Put′ N y l = if isBody N y then Rel.Put Rb N y l × Σ _ (TR (Tab* n (ext ρι) b ρ*′ (p* ⊕ [ ix 0 ]) N) l)
                 else (Σ _ λ e → TR (P N) y e) × ((l ≡ φ′ N y × Own (TR (Tab n s ρ (p ⊕ [ ix 1 ]) N)) (Rel.Late (Out.rel Rs) N) (up y))
                                                 ⊎ Σ Pos λ l′ → π (srcMap Rs N) (up y) l′ × l ≡ l′ ⊕ [ ix 0 ])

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
        go k = if-case (isBody N k) (λ pt → ∈-++⁺ˡ (proj₂ (Rel.pb-few Rb N l) (proj₁ pt))) (λ pt → ∈-++⁺ʳ (proj₁ (Rel.pb-few Rb N l)) (in-keys (proj₂ (proj₁ pt))))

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

    -- The source's hangs: its tree's.
    ct-src-out  : ∀ {N b g} → Rel.Bd RS N b g → b ≺ p ⊎ (p ⊕ [ ix 1 ]) ≺ b
    ct-src-out {N} {b} {g} x = src-out true ρ uρ (lw env) n s p a (tree-placed true n s ρ uρ (lw env) (p ⊕ [ ix 1 ]) (admits-step (lw env) a)) {N} {b} {g}
      (SameBd.to (Out.bd-pin Rs) x)

    ct-src-held : ∀ {N b q} → Rel.Bd RS N b (held q) → T (inside (p ⊕ [ ix 1 ]) b) → (p ⊕ [ ix 1 ]) ≼ q
    ct-src-held {N} {b} {q} x = src-held true ρ uρ (lw env) n s p a (tree-placed true n s ρ uρ (lw env) (p ⊕ [ ix 1 ]) (admits-step (lw env) a)) {N} {b} {q}
      (SameBd.to (Out.bd-pin Rs) x)

    postulate
      -- The source's boundaries and the body's rows, and back, both sides.
      ct-gap-sb  : ∀ {N b g y e} → Rel.Bd RS N b g → βc N y e → ¬ y ⊑ b
      ct-gap-bs  : ∀ {N b g k e} → Rel.Bd Rb N b g → σc N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ b
      ct-gap-sb* : ∀ {N b g y e} → ct-ann-bd* N b g → βc* N y e → ¬ y ⊑ b
      ct-gap-bs* : ∀ {N b g k e} → Rel.Bd* Rb N b g → σc* N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ b

    postulate
      -- A BODY ROW AND A SOURCE ROW'S FIRST CHILD LIE APART, each side:
      -- the body's world meets the source's only through a source row the
      -- body joined (`denotation.Laws.Connect.Apart`), under its `sub`.
      ct-apart-bs  : ∀ {N y e k e₀} → βc N y e → σc N k e₀ → ¬ y ⊑ (k ⊕ [ ix 0 ]) × ¬ (k ⊕ [ ix 0 ]) ⊑ y
      ct-apart-bs* : ∀ {N y e k e₀} → βc* N y e → σc* N k e₀ → ¬ y ⊑ (k ⊕ [ ix 0 ]) × ¬ (k ⊕ [ ix 0 ]) ⊑ y

    -- A body row is a body key; a source row's first child is not.
    body-true : ∀ {N y e} → βc N y e → isBody N y ≡ true
    body-true x = any-in (in-keys x)

    echo-false : ∀ {N k e₀} → σc N k e₀ → isBody N (k ⊕ [ ix 0 ]) ≡ false
    echo-false {N} {k} x with isBody N (k ⊕ [ ix 0 ]) in eq
    ... | false = refl
    ... | true  = ⊥-elim (proj₂ (ct-apart-bs (proj₂ (key-row (any-≟ eq))) x) (⊑-refl (k ⊕ [ ix 0 ])))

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
    module CX (N : ℕ) = ConnPairX N p p* σc βc (Rel.Bd RS) (Rel.Bd Rb) (Rel.bounded RS) (Rel.bounded Rb)
      (λ {N} {b} {g} → ct-src-out {N} {b} {g}) (λ {N} {b} {q} → ct-src-held {N} {b} {q}) (λ {N} {c} → ct-body-after {N} {c})
      (λ {N} {b} {g} {y} {e} → ct-gap-sb {N} {b} {g} {y} {e}) (λ {N} {b} {g} {k} {e} → ct-gap-bs {N} {b} {g} {k} {e})
      σc* βc* ct-ann-bd* (Rel.Bd* Rb) ct-ann-bounded* (Rel.bounded* Rb)
      (λ {N} {b} {g} → ct-ann-out* {N} {b} {g}) (λ {N} {b} {q} → ct-ann-held* {N} {b} {q}) (λ {N} {c} → ct-body-after* {N} {c})
      (λ {N} {b} {g} {y} {e} → ct-gap-sb* {N} {b} {g} {y} {e}) (λ {N} {b} {g} {k} {e} → ct-gap-bs* {N} {b} {g} {k} {e})
      (λ _ → ⊥) (λ _ _ → ⊥) (φσ N) (Rel.φ Rb N) (φ′ N) (Rel.Late RS N) (Rel.Late Rb N) (Late′ N) (Pσ N) (Rel.Put Rb N) (Put′ N)

    -- What the source's partners cut alike: the scope, and the source's
    -- rows and the pairs fair to it.
    SrcX : ℕ → Pos → Pos → Set₁
    SrcX N z z* = EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) (σc N) (Rel.φ RS N) (Rel.Late RS N) z z*

    -- WHAT THE PARTS OWE THE PAIR: the source's pair against the annotated
    -- source; one map and the parts' late rows and placements; the gaps; the
    -- body cutting each source mark pair alike; the burst holding
    -- partners together; the body's ends each other's images.
    ct-φc-body : ∀ {N k e} → βc N k e → φ′ N k ≡ Rel.φ Rb N k
    ct-φc-body x = if-t (body-true x)

    ct-φc-echo : ∀ {N k e} → σc N k e → φ′ N (k ⊕ [ ix 0 ]) ≡ φσ N k ⊕ [ ix 0 ]
    ct-φc-echo {N} {k} x = trans (if-f (echo-false x)) (cong (λ z → ψ (srcMap Rs N) z ⊕ [ ix 0 ]) (up-⊕ k (ix 0)))

    -- The connect's rows lie past it: the body's past its first label,
    -- the source's first children past its second.
    src-after : ∀ {N j e₀} → σc N j e₀ → p ≺ (j ⊕ [ ix 0 ])
    src-after {N} {j} x = ≺-trans {p} {j} {j ⊕ [ ix 0 ]} (≺-≼-≺ {p} {p ⊕ [ ix 1 ]} {j} (≺-ext p []) (Rel.after RS x)) (≺-ext j [])

    src-after* : ∀ {N j e₀} → σc* N j e₀ → p* ≺ (j ⊕ [ ix 0 ])
    src-after* {N} {j} x = ≺-trans {p*} {j} {j ⊕ [ ix 0 ]}
      (≺-≼-≺ {p*} {p* ⊕ [ ix 1 ]} {j} (≺-ext p* []) (after-ok (3 + N) n (annotate (elab ρι s)) {ρ* N} (p* ⊕ [ ix 1 ]) x)) (≺-ext j [])

    ct-rows-after  : ∀ {N k e} → CB.Cc N k e → p ≺ k
    ct-rows-after {N} {k} (Connecting.body x) = ≺-≼-≺ {p} {p ⊕ [ ix 0 ]} {k} (≺-ext p []) (Rel.after Rb x)
    ct-rows-after (Connecting.burst x _)      = src-after x
    ct-rows-after (Connecting.echo x _ _ _)   = src-after x
    ct-rows-after (Connecting.kept x _ _ _)   = src-after x

    ct-rows-after* : ∀ {N k e} → CB*.Cc N k e → p* ≺ k
    ct-rows-after* {N} {k} (Connecting.body x) = ≺-≼-≺ {p*} {p* ⊕ [ ix 0 ]} {k} (≺-ext p* []) (Rel.after* Rb x)
    ct-rows-after* (Connecting.burst x _)      = src-after* x
    ct-rows-after* (Connecting.echo x _ _ _)   = src-after* x
    ct-rows-after* (Connecting.kept x _ _ _)   = src-after* x

    postulate
      ct-src-bcorr  : ∀ N ⦃ _ : OkAt Sp N ⦄ → CP.IS.BCorrX N (SrcX N)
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
      (CP.IC.forget N (CX.PairX.conn-corrX N (SrcX N) (ct-src-bcorr N) (CP.SrcCut N) (ct-body-bcorr N) (λ _ _ → ⊤)
        (λ x → x) (λ _ → tt) (λ _ _ _ _ → tt) tt
        (λ {k} {e} → ct-φc-body {N} {k} {e}) (λ {k} {e} → ct-φc-echo {N} {k} {e}) (λ ())
        (λ {k} → ct-late-body {N} {k}) (λ {k} → ct-late-echo {N} {k})
        (λ {k} {e} {l} → ct-put-split {N} {k} {e} {l}) (λ {k} → ct-img {N} {k}) (λ {k} {e} {l} → ct-put-row {N} {k} {e} {l})
        (λ {b} {g} {y} {e} → ct-gap-src {N} {b} {g} {y} {e}) (λ {b} {g} {y} {e} → ct-gap-src* {N} {b} {g} {y} {e})
        (λ {b} {q} {y} {e} → ct-held-src {N} {b} {q} {y} {e}) (λ {b} {q} {y} {e} → ct-held-src* {N} {b} {q} {y} {e})
        (λ {b} {q} {y} {e} → ct-held-body {N} {b} {q} {y} {e}) (λ {b} {q} {y} {e} → ct-held-body* {N} {b} {q} {y} {e})
        (λ {z} {z*} → ct-body-src {N} {z} {z*}) (λ {z} {z*} → ct-body-src-put {N} {z} {z*}) (λ {z} {z*} → ct-body-src-put← {N} {z} {z*})
        (λ {b} {b*} {g} {g*} → ct-home→ {N} {b} {b*} {g} {g*}) (λ {b} {b*} {g} {g*} → ct-home← {N} {b} {b*} {g} {g*})
        (λ {c} → ct-end→ {N} {c}) (λ {c*} → ct-end← {N} {c*})
        (λ {k} {e} → ct-rows-after {N} {k} {e}) (λ {k} {e} → ct-rows-after* {N} {k} {e}) (λ ())))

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

    ct-rel : Rel Sp P Q p p*
    ct-rel = record
      { φ = φ′ ; Put = Put′ ; Late = Late′ ; corr = ct-corr ; bk = bk′ ; in-bk = ct-in-bk ; pb-few = ct-pb-few
      ; func = ct-func ; func* = ct-func* ; flat = ct-flat ; flat* = ct-flat*
      ; pin-in = ct-pin-in ; pin-in* = ct-pin-in* ; got = ct-got ; got* = ct-got*
      ; after = ct-after ; after* = ct-after* ; after-φ = ct-after-φ ; pin-after* = ct-pin-after*
      ; Bd = ct-bd ; Bd* = ct-bd* ; bounded = ct-bounded ; bounded* = ct-bounded* ; bcorr = ct-bcorr ; across = across-of ct-bcorr ct-stable ; steady = steady-of ct-stable ; skip-off* = ct-put-off* }

  conn-tab : ∀ {Sp} (Rs : Src Sp) → Out n b ρ′ uρ′ (ext ρι) ρ*′ uρ*′ (Ψ′ Rs) Sp D′ D*′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]) → Rel Sp P Q p p*
  conn-tab = ConnTab.ct-rel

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
