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
open import Data.Bool using (Bool; true; false; T; if_then_else_; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; _+_)
open import simultaneous.SibPos using (sib-in; sib-out)
open import simultaneous.SibFair using (sib-fair)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
open import Data.Unit using (⊤; tt)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst; sym)
open import Relation.Nullary using (¬_; does)

open import Tree using (Obs; map; connect; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; inside; _⊕_; _∙_; last)
open import denotation.Events using (Timeline; fresh; <ᵖ-part)
open import Data.Bool.Properties using (T-≡; ∨-zeroʳ)
open import Function using (Equivalence; mk⇔)
open import denotation.EmissionSet using (Ev; end; skip; out; EmissionSet; Unpinned; pin; _≺_; _≼_; module Connecting)
open import denotation.Laws.Modulus using (≺-absurd; ≺-ext; ≺-≼-≺; ≺-irrefl; ≺-trans; ≼-or-≻; ≼-refl; ≼-trans; ≺→≼; ≼-split)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼; ⊕-assoc; ⊑-trans; ⊑-snoc⁺; InvAt; ⊑-snoc; ⊕-injʳ)
open import simultaneous.HotRows using (hot-ex)
open import denotation.Laws.Count using (under-guard)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf; anyᵇ)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.Listing using (UncutEnv; listC; connected-wk; read-wk)
open import simultaneous.TableCorr using (Rel; module Rel; OkAt; off*; off*-mark; Stable; across-of; steady-of; Same; same; φ≡; nl→; put→; Corr; keys; in-keys)
open import simultaneous.TableKit using (Rows; TR; Got; ends; M)
open import simultaneous.Horizon using (Tag; held; hold; module Cuts; module ConnB; bounded-≃)
open import simultaneous.TreeBounded using (tree-bounded; tree-placed; tree-ends; src-out; src-held; conn-gap-sb; conn-gap-bs; conn-apart)
open import simultaneous.CutParts using (conn-tr→; conn-tr←)
open import simultaneous.HorizonTree using (bd)
open import simultaneous.HorizonConn using (Mark; ConnParts; module ConnParts; PairOwes; module PairOwes; module ConnPair)
open import simultaneous.ConnPairX using (module ConnPairX)
open import simultaneous.HorizonCorr using (module Inter; module Sub; Own; OwnPut; Btw; PB; PA)
open import denotation.Up using (up; up-⊕)
open import simultaneous.TableEnv
  using (Ren; ψ; π; Tab; Tab*; got-ok; pin-ok; after-ok; pin-after-ok; Linked; Lvl; shownᵇ;
  Alike; alike; cut; cut-put; before-lane; Maps; Aligned; aligned-⊕; alignedAt-⊕; AlignedAt;
  LinkedOn; RestAt; Out; out-at; same-out; out-same; bd-read; SameBd; HotR; EnvR; envR; maps; lw; lw*; hot; hot-coh; EnvCut;
  Admits; dbd; admits-step; admits-wk; tab-func; tab-flat; BdFair; Fair; fair-wk; Parts; _⊕ˡ_;
  Twin; FairAll; HangTo; HangFrom; hbd; tab-at; ⊑-⊕ˡ; ⊑ˡ-up; seat-wk; seat-of; ns-ix)
open import simultaneous.TableFlat using (any-≟; module TabRows)
open import quickcheck.Tabled.Exact.Base using (≟-refl; complete; sound)
open import simultaneous.TableHot using (annotate-tag; annotate-to; reader*; annZs; endZs; end-false; annotate-bd; module ConnEnv; conn-hot; conn-hot-coh)
open import simultaneous.AnnRows using (module Ann)
open import simultaneous.LaneCorr using (m-end)
open TabRows using (endAt; endAt-I; endAt-E)
open import simultaneous.JoinRest using (lvl-sub*; pl-sub*)
open import simultaneous.JoinHang using (ext⇔)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; passes; joinStep)

------------------------------------------------------------------------
-- The connect

-- A position at or past `p* ⊕ [ix 1] ⊕ [ix 1]` is past `p* ⊕ [ix 0]`,
-- the first label before the second.
src-past : ∀ {p* y*} → (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) ≼ y* → (p* ⊕ [ ix 0 ]) ≺ y*
src-past {p*} {y*} le = ≺-≼-≺ {p* ⊕ [ ix 0 ]} {p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]} {y*} lt le
  where
    lt : (p* ⊕ [ ix 0 ]) ≺ (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
    lt = subst ((p* ⊕ [ ix 0 ]) ≺_) (sym (⊕-assoc p* [ ix 1 ] [ ix 1 ])) (Equivalence.from T-≡ (<ᵖ-part p* [] [ ix 1 ] refl))

-- No position lies under its own child.
child-⊑ : ∀ x {l} → ¬ (x ⊕ [ l ]) ⊑ x
child-⊑ x le = ≺-irrefl {x} (≺-≼-≺ {x} {x ⊕ [ _ ]} {x} (≺-ext x []) (⊑-≼ le))

-- THE BODY CUTS ITS SOURCE ALIKE.  Subscribed first, at the first label,
-- the body is before both sources' subscriptions, in their instant, and
-- under neither.
cut-body : ∀ p p* → Lvl (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]) (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
cut-body (i ∙ ps) (i* ∙ ps*) = (λ _ → src-past {i* ∙ ps*} {(i* ∙ ps*) ⊕ [ ix 1 ] ⊕ [ ix 1 ]} (≼-refl {(i* ∙ ps*) ⊕ [ ix 1 ] ⊕ [ ix 1 ]})) , (λ _ → lt)
                             , mk⇔ (λ _ → refl) (λ _ → refl) , nu₀ , nu₀* , nuo
  where
    lt : ((i ∙ ps) ⊕ [ ix 0 ]) ≺ ((i ∙ ps) ⊕ [ ix 1 ])
    lt = Equivalence.from T-≡ (<ᵖ-part (i ∙ ps) [] [] refl)

    nu₀ : ¬ ((i ∙ ps) ⊕ [ ix 0 ]) ⊑ ((i ∙ ps) ⊕ [ ix 1 ])
    nu₀ le with ⊑-snoc (i ∙ ps) le
    ... | inj₁ le′ = child-⊑ (i ∙ ps) le′
    ... | inj₂ e with ⊕-injʳ (i ∙ ps) (i ∙ ps) e
    ...   | ()

    nu₀* : ¬ ((i* ∙ ps*) ⊕ [ ix 0 ]) ⊑ ((i* ∙ ps*) ⊕ [ ix 1 ] ⊕ [ ix 1 ])
    nu₀* le with ⊑-snoc ((i* ∙ ps*) ⊕ [ ix 1 ]) le
    ... | inj₂ e with ⊕-injʳ (i* ∙ ps*) ((i* ∙ ps*) ⊕ [ ix 1 ]) e
    ...   | ()
    nu₀* le | inj₁ le′ with ⊑-snoc (i* ∙ ps*) le′
    ... | inj₁ le″ = child-⊑ (i* ∙ ps*) le″
    ... | inj₂ e with ⊕-injʳ (i* ∙ ps*) (i* ∙ ps*) e
    ...   | ()

    nuo : ((i* ∙ ps*) ⊕ [ ix 1 ] ⊕ [ ix 1 ]) ⊑ ((i* ∙ ps*) ⊕ [ ix 0 ]) → ((i ∙ ps) ⊕ [ ix 1 ]) ⊑ ((i ∙ ps) ⊕ [ ix 0 ])
    nuo le = ⊥-elim (≺-irrefl {(i* ∙ ps*) ⊕ [ ix 0 ]} (src-past {i* ∙ ps*} {(i* ∙ ps*) ⊕ [ ix 0 ]} (⊑-≼ le)))

-- A subscription live in a scope is live in the scope's tail.
lk-tail : ∀ {Γ X} {Ψ : Maps (X ∷ Γ)} {t : ℕ → Tb.Listed X} {ρ : ℕ → All Tb.Listed Γ} {Sp q q*}
        → LinkedOn Ψ (λ N → t N ∷ ρ N) Sp q q* → LinkedOn (λ i → Ψ (there i)) ρ Sp q q*
lk-tail {t = t} {ρ} lk N = proj₁ (lk N) , (λ i → proj₁ (proj₂ (lk N)) (there i)) , seat-wk {t = t} {ρ = ρ} (proj₂ (proj₂ (lk N)))

-- Alike records compose, over three subscriptions of one stream.
rel-same-trans : ∀ {A} {Sp₁ Sp₂ Sp₃ : ℕ → Set} {P₁ P₂ P₃ : ℕ → Maybe (Tb.Listed A)} {Q₁ Q₂ Q₃ : ℕ → Maybe (Tb.Listed (IE A))}
               {s₁ s₂ s₃ s₁* s₂* s₃*} {R₁ : Rel Sp₁ P₁ Q₁ s₁ s₁*} {R₂ : Rel Sp₂ P₂ Q₂ s₂ s₂*} {R₃ : Rel Sp₃ P₃ Q₃ s₃ s₃*} {N y}
               → Same R₁ R₂ N y → Same R₂ R₃ N y → Same R₁ R₃ N y
rel-same-trans a b = same (trans (φ≡ a) (φ≡ b)) (λ nl → nl→ b (nl→ a nl)) (λ pl → put→ b (put→ a pl))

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
    conn-old-cut : ∀ {Sp₀} (Rs : Src Sp₀) → ∀ {X} (j : X ∈ Γ) n′ q q* (ad : Admits D′ q) (ad* : Admits D*′ q*) {Sp} (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                 → let R = Out.rel (hot env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk)) in
                   ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Tab n′ (connected j) ρ q N) k e → T (shownᵇ e)
                 → Alike (Ψ′ Rs (here refl) N) (Rows (hotOf (σ N))) k (Rel.φ R N k)

    -- An old hot's reader's partners cut the new hot alike, with the old.
    conn-old-bcorr : ∀ {Sp₀} (Rs : Src Sp₀) → ∀ {X} (j : X ∈ Γ) n′ q q* (ad : Admits D′ q) (ad* : Admits D*′ q*) {Sp} (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                   → let R = Out.rel (hot env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk)) in
                     ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (Tab n′ (connected j) ρ q N)) (Rel.Late R N)) (Rel.φ R N)
                                        (OwnPut (TR (Tab n′ (connected j) ρ q N)) (Rel.Put R N)) (Rel.Bd R N) (Rel.Bd* R N)
                                        (λ z z* → EnvCut (Ψ′ Rs) ρ′ N z z* × BdFair (Ψ′ Rs) ρ′ N q q* (TR (Tab n′ (connected j) ρ q N)) (Rel.φ R N) (Rel.Late R N) z z*)

    -- AN OLD HOT'S READER IS ANOTHER PART AS BEFORE, the new hot's rows
    -- among the hots it is fair against.
    conn-old-below : ∀ {Sp₀} (Rs : Src Sp₀) → ∀ {X} (j : X ∈ Γ) n′ q q* (ad : Admits D′ q) (ad* : Admits D*′ q*) {Sp} (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                   → let R = Out.rel (hot env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk)) in
                     ∀ N ⦃ _ : OkAt Sp N ⦄ {y e l ls l* ls*} → TR (Tab n′ (connected j) ρ q N) y e → T (shownᵇ e) → ¬ Rel.Late R N y
                   → Parts (Ψ′ Rs) ρ′ R N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    conn-old-apart : ∀ {Sp₀} (Rs : Src Sp₀) → ∀ {X} (j : X ∈ Γ) n′ q q* (ad : Admits D′ q) (ad* : Admits D*′ q*) {Sp} (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                   → let R = Out.rel (hot env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk)) in
                     ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Fair (Ψ′ Rs) ρ′ N q q* true w w* → Parts (Ψ′ Rs) ρ′ R N w w* (λ _ → ⊤)
    conn-old-mark  : ∀ {Sp₀} (Rs : Src Sp₀) → ∀ {X} (j : X ∈ Γ) n′ q q* (ad : Admits D′ q) (ad* : Admits D*′ q*) {Sp} (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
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

  -- An old hot's elaborated reader lists as it did.
  old-reads : ∀ {X} (j : X ∈ Γ) n′ q* → Tab* n′ (ext ρι) (connected (there j)) ρ*′ q* ≡ Tab* n′ ρι (connected j) ρ* q*
  old-reads {X} j n′ q* = read-wk (3 +_) n′ (ρι (∈-map⁺ AIE j)) _ ρ* (λ x → proj₁ (proj₂ x)) (λ x → proj₂ (proj₂ x)) (joinStep {X}) (true , ([] , [])) q*

  -- An old hot is read as before; its rows cut the new hot alike.
  opaque
    old : ∀ {Sp₀} (Rs : Src Sp₀) → ∀ {X} (j : X ∈ Γ) → HotR (there j) ρ′ (ext ρι) ρ*′ (Ψ′ Rs) D′ D*′
    old Rs j _ u* n′ q q* ad ad* {Sp} al lk = out-at (connected-wk (3 +_) n′ j (λ N → hotOf (σ N)) ρ q) (old-reads j n′ q*) (Out.rel O) (record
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
      }) (Out.bd-pin O) (subst (SameBd _) (sym (bd-read n′ (ρι (∈-map⁺ AIE j)) _ ρ* u* (hbd hD*) (dbd (lw* env)) q*)) (Out.bd-pin* O))
      where
        O : Out n′ (connected j) ρ uρ ρι ρ* uρ* (maps env) Sp (lw env) (lw* env) q q*
        O = hot env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk)

        cuts′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Tab n′ (connected j) ρ q N) k e → T (shownᵇ e)
              → AlignedAt (Ψ′ Rs) ρ′ N k (Rel.φ (Out.rel O) N k)
        cuts′ N x sh (here refl) = conn-old-cut Rs j n′ q q* ad ad* al lk N x sh
        cuts′ N x sh (there i)   = RestAt.cuts (Out.rest O) N x sh i

    -- An old hot's record maps as it did before, and back.
    old-hot : ∀ {Sp₀} (Rs : Src Sp₀) → ∀ {X} (j : X ∈ Γ) u u* n′ q q* (ad : Admits D′ q) (ad* : Admits D*′ q*) {Sp} (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*) N y
            → Same (Out.rel (old Rs j u u* n′ q q* ad ad* al lk)) (Out.rel (hot env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk))) N y
    old-hot Rs j _ _ n′ q q* ad ad* al lk N y = same-out (connected-wk (3 +_) n′ j (λ N → hotOf (σ N)) ρ q) (old-reads j n′ q*)

    hot-old : ∀ {Sp₀} (Rs : Src Sp₀) → ∀ {X} (j : X ∈ Γ) u u* n′ q q* (ad : Admits D′ q) (ad* : Admits D*′ q*) {Sp} (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*) N y
            → Same (Out.rel (hot env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk))) (Out.rel (old Rs j u u* n′ q q* ad ad* al lk)) N y
    hot-old Rs j _ _ n′ q q* ad ad* al lk N y = out-same (connected-wk (3 +_) n′ j (λ N → hotOf (σ N)) ρ q) (old-reads j n′ q*)

  env′ : ∀ {Sp₀} → Src Sp₀ → EnvR ρ′ (ext ρι) ρ*′
  env′ Rs = envR (Ψ′ Rs) D′ D*′ hots hots-coh unended′ (conn-hangs→ Rs) (conn-hangs← Rs)
    where
      hots : ∀ {X} (i : X ∈ A ∷ Γ) → HotR i ρ′ (ext ρι) ρ*′ (Ψ′ Rs) D′ D*′
      hots (here refl) = conn-hot n s ρ uρ ρι ρ* uρ* env p p* a a* Rs
      hots (there j)   = old Rs j

      hots-coh : ∀ {X} (i : X ∈ A ∷ Γ) u u* n′ q q* (ad ad′ : Admits D′ q) (ad* ad*′ : Admits D*′ q*) {Sp Sp′} (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (al′ : Aligned (Ψ′ Rs) ρ′ Sp′ q q*)
                 (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*) (lk′ : LinkedOn (Ψ′ Rs) ρ′ Sp′ q q*) N y
               → Same (Out.rel (hots i u u* n′ q q* ad ad* al lk)) (Out.rel (hots i u u* n′ q q* ad′ ad*′ al′ lk′)) N y
      hots-coh (here refl) = conn-hot-coh n s ρ uρ ρι ρ* uρ* env env p p* a a a* a* Rs Rs (λ _ _ → same refl (λ nl → nl) (λ pl → pl))
      hots-coh (there j) u u* n′ q q* ad ad′ ad* ad*′ al al′ lk lk′ N y =
        rel-same-trans (old-hot Rs j u u* n′ q q* ad ad* al lk N y)
          (rel-same-trans (hot-coh env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD ad′) (admits-wk hD* ad*) (admits-wk hD* ad*′)
                        (λ i → al (there i)) (λ i → al′ (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk′) N y)
                      (hot-old Rs j u u* n′ q q* ad′ ad*′ al′ lk′ N y))

  -- The body's subscriptions cut the source's hot alike: the source sees
  -- the body's pair, before it and cutting it alike, cutting its rows
  -- alike; its images lie past the source, so under the annotation's
  -- reader they stay cut alike.
  conn-cut : ∀ {Sp} (Rs : Src Sp) → Aligned (maps env) ρ Sp p p* → LinkedOn (maps env) ρ Sp p p*
           → ∀ N ⦃ _ : OkAt Sp N ⦄ → Alike (Ψ′ Rs (here refl) N) (Rows (hotOf (σ N))) (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  conn-cut Rs al lk N = alike
    (λ {k} x un nl → lvl-sub* (cut seen (src-row N x) un nl) (src-past {p*} {Rel.φ (Out.rel Rs) N k} (Rel.after-φ (Out.rel Rs) {N} (src-row N x) un nl)) (annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* k))
    (λ { x (l , (pt , e′ , y) , _ , refl) → pl-sub* (cut-put seen (src-row N x) (pt , e′ , y)) (src-past {p*} {l} (Rel.after* (Out.rel Rs) y)) (annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l) })
    (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p ⊕ [ ix 1 ]} {k = k} {v = v} {ys = ys} (under-guard p (⊑-refl (p ⊕ [ ix 0 ]))) (Rel.after (Out.rel Rs) (src-row N x)) eq))
    where
      seen = RestAt.seen (Out.rest Rs) N (alignedAt-⊕ {Ψ = maps env} {ρ = ρ} (λ i → al i N) (ix 0) (ix 0) (λ ())) (cut-body p p*) (under-guard p (⊑-refl (p ⊕ [ ix 0 ])))

  ----------------------------------------------------------------------
  -- The connect's record

  P Q : ℕ → _
  P = Tab n (connect s b) ρ p
  Q = Tab* n ρι (connect s b) ρ* p*

  -- The body's tables.
  Bp : ℕ → Maybe (Tb.Listed B)
  Bp = Tab n b ρ′ (p ⊕ [ ix 0 ])

  -- Opaque: unfolded, it runs the body's listing wherever a row's
  -- image, put or lateness is compared.
  opaque
    isBody : ℕ → Pos → Bool
    isBody N y = anyᵇ (λ k → does (k ≟ᵖ y)) (keys (Bp N))

  -- The test reads the body's table alone, whatever the environment maps.
  opaque
    unfolding isBody
    isBody-is : ∀ N y → isBody N y ≡ anyᵇ (λ k → does (k ≟ᵖ y)) (keys (Bp N))
    isBody-is N y = refl

  -- THE CONNECT'S ROWS: the body's, then the source's own past the
  -- body's subscription, one label down, its subscribe burst as pins of
  -- the connect and the rest unsubscribed while the body runs.  A body
  -- row is imaged along the body's map; a source row at its annotated
  -- image, one label down, as the elaborated connect shows it.
  module ConnTab {Sp} (Rs : Src Sp) (Ob : Out n b ρ′ uρ′ (ext ρι) ρ*′ uρ*′ (Ψ′ Rs) Sp D′ D*′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]))
    (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    Rb : Rel Sp Bp (Tab* n (ext ρι) b ρ*′ (p* ⊕ [ ix 0 ])) (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
    Rb = Out.rel Ob

    RS : Rel Sp (Tab n s ρ (p ⊕ [ ix 1 ])) (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
    RS = Out.rel Rs

    σc : ℕ → EmissionSet A
    σc N = TR (Tab n s ρ (p ⊕ [ ix 1 ]) N)

    βc : ℕ → EmissionSet B
    βc N = TR (Bp N)

    -- The elaborated source's rows, and the elaborated body's.
    σe : ℕ → EmissionSet (IE A)
    σe N = TR (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N)

    βc* : ℕ → EmissionSet (IE B)
    βc* N = TR (Tab* n (ext ρι) b ρ*′ (p* ⊕ [ ix 0 ]) N)

    -- A source row's image: the hot's, under the annotation's reader.
    φσ : ℕ → Pos → Pos
    φσ N = ψ (srcMap Rs N)

    -- Where a source row is put: at its image, imaged; a skip
    -- where the hot puts it; and a pin one label under its elaborated
    -- pin, as the annotation's connect echoes it.
    --
    -- DEAD ROUTE: a pin put where the hot puts it.  The annotation's reader
    --   lists a pin as a skip, so the elaborated pin lies under no reader's
    --   lane, and the connect's pin there corresponds to none.
    Pσ : ℕ → Pos → Pos → Set
    Pσ N k l = (l ≡ φσ N k × Own (σc N) (Rel.Late RS N) k)
             ⊎ (σc N k skip × π (srcMap Rs N) k l)
             ⊎ (Σ Pos λ r → σc N k (pin r) × Σ Pos λ l₀ → Σ Pos λ r* → Rel.Put RS N k l₀ × σe N l₀ (pin r*) × l ≡ l₀ ⊕ [ ix 0 ])

    φ′ : ℕ → Pos → Pos
    φ′ N y = if isBody N y then Rel.φ Rb N y else ψ (srcMap Rs N) (up y) ⊕ [ ix 0 ]

    -- A body row put where the body puts it, on the body's elaborated
    -- row; a source row's first child, past the body's subscription, one
    -- label under where the source row is put.
    Put′ : ℕ → Pos → Pos → Set
    Put′ N y l = if isBody N y then Rel.Put Rb N y l × Σ _ (TR (Tab* n (ext ρι) b ρ*′ (p* ⊕ [ ix 0 ]) N) l)
                 else (Σ _ λ e → TR (P N) y e) × Σ Pos λ l₀ → Pσ N (up y) l₀ × l ≡ l₀ ⊕ [ ix 0 ]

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

    -- Each part's rows by image: a source row's first child's image lies
    -- two labels under its row's, or four for the end's.
    bk′ : ℕ → Pos → List Pos
    bk′ N l = Rel.bk Rb N l ++ L.map (λ k → k ⊕ [ ix 0 ]) (Rel.bk (Out.rel Rs) N (up (up l)) ++ Rel.bk (Out.rel Rs) N (up (up (up (up l)))))

    postulate
      ct-corr        : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p p* (φ′ N) (Put′ N) (Late′ N) (TR (P N)) (TR (Q N))

    -- THE CONNECT'S HANGS: the body's boundaries, the source's subscribe
    -- burst, and the source's own kept past the body's (`ConnB`); each
    -- partnered with its image's (`ConnPair`).  Each table is a connect
    -- of its parts, the elaborated over the annotated source.
    σc* : ℕ → EmissionSet (AIE A)
    σc* N = TR (listC (3 + N) n (annotate (elab ρι s)) (ρ* N) (p* ⊕ [ ix 1 ]))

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

    -- THE SOURCE'S BOUNDARIES AND THE BODY'S ROWS, and back, both sides:
    -- the tree's gaps (`conn-gap-sb`, `conn-gap-bs`), over the hot.
    ct-gap-sb : ∀ {N b g y e} → Rel.Bd RS N b g → βc N y e → ¬ y ⊑ b
    ct-gap-sb x y = conn-gap-sb true ρ uρ (lw env) n s b p a hD uρ′ body-ad hD-row
      (tree-placed true n s ρ uρ (lw env) (p ⊕ [ ix 1 ]) (admits-step (lw env) a)) (SameBd.to (Out.bd-pin Rs) x) y

    ct-gap-sb* : ∀ {N b g y e} → ct-ann-bd* N b g → βc* N y e → ¬ y ⊑ b
    ct-gap-sb* x y = conn-gap-sb false ρ* uρ* (lw* env) n (annotate (elab ρι s)) (elab (ext ρι) b) p* a* hD* uρ*′ body-ad* hD*-row
      (tree-placed false n (annotate (elab ρι s)) ρ* uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*)) x y

    ct-gap-bs : ∀ {N b g k e} → Rel.Bd Rb N b g → σc N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ b
    ct-gap-bs x k = conn-gap-bs true ρ uρ (lw env) n s b p a hD uρ′ body-ad hD-row sgap
      (tree-placed true n b ρ′ uρ′ D′ (p ⊕ [ ix 0 ]) body-ad) (SameBd.to (Out.bd-pin Ob) x) k
      where
        sgap : ∀ {N b′ g k e} → hbd hD N b′ g → TR (Tab n s ρ (p ⊕ [ ix 1 ]) N) k e → ¬ k ⊑ b′
        sgap {N} {b′} {g} x′ = Cuts.Bounded.gap (tree-bounded true n s ρ uρ (lw env) (p ⊕ [ ix 1 ]) (admits-step (lw env) a))
          (subst (λ B → B N b′ g) hD-bd x′)

    ct-gap-bs* : ∀ {N b g k e} → Rel.Bd* Rb N b g → σc* N k e → ¬ (k ⊕ [ ix 0 ]) ⊑ b
    ct-gap-bs* x k = conn-gap-bs false ρ* uρ* (lw* env) n (annotate (elab ρι s)) (elab (ext ρι) b) p* a* hD* uρ*′ body-ad* hD*-row sgap
      (tree-placed false n (elab (ext ρι) b) ρ*′ uρ*′ D*′ (p* ⊕ [ ix 0 ]) body-ad*) (SameBd.to (Out.bd-pin* Ob) x) k
      where
        sgap : ∀ {N b′ g k e} → hbd hD* N b′ g → σc* N k e → ¬ k ⊑ b′
        sgap {N} {b′} {g} x′ = Cuts.Bounded.gap ct-ann-bounded* (subst (λ B → B N b′ g) hD*-bd x′)

    -- A BODY ROW AND A SOURCE ROW'S FIRST CHILD LIE APART, each side.
    ct-apart-bs : ∀ {N y e k e₀} → βc N y e → σc N k e₀ → ¬ y ⊑ (k ⊕ [ ix 0 ]) × ¬ (k ⊕ [ ix 0 ]) ⊑ y
    ct-apart-bs = conn-apart ρ uρ (lw env) n s b p a hD uρ′ body-ad hD-row

    -- A body row is a body key; a source row's first child is not.
    opaque
      unfolding isBody

      body-true : ∀ {N y e} → βc N y e → isBody N y ≡ true
      body-true x = any-in (in-keys x)

      echo-false : ∀ {N k e₀} → σc N k e₀ → isBody N (k ⊕ [ ix 0 ]) ≡ false
      echo-false {N} {k} x with isBody N (k ⊕ [ ix 0 ]) in eq
      ... | false = refl
      ... | true  = ⊥-elim (proj₂ (ct-apart-bs (proj₂ (key-row (any-≟ eq))) x) (⊑-refl (k ⊕ [ ix 0 ])))

    -- A body row late as the body says; a source row's first child late
    -- where the source's row is.
    ct-late-body : ∀ {N k e} → βc N k e → Rel.Late Rb N k → Late′ N k
    ct-late-body x l = if-t← (body-true x) l

    ct-late-echo : ∀ {N k e} → σc N k e → Rel.Late RS N k → Late′ N (k ⊕ [ ix 0 ])
    ct-late-echo {N} {k} x l = if-f← (echo-false x) (inj₁ (subst (Rel.Late RS N) (sym (up-⊕ k (ix 0))) l))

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

    -- The two connects' parts, at a cut.
    conn-parts : ℕ → ConnParts _ _ _ _
    ConnParts.N        (conn-parts N) = N
    ConnParts.p        (conn-parts N) = p
    ConnParts.p*       (conn-parts N) = p*
    ConnParts.σ        (conn-parts N) = σc
    ConnParts.β        (conn-parts N) = βc
    ConnParts.Bdσ      (conn-parts N) = Rel.Bd RS
    ConnParts.Bdβ      (conn-parts N) = Rel.Bd Rb
    ConnParts.Bσ       (conn-parts N) = Rel.bounded RS
    ConnParts.Bβ       (conn-parts N) = Rel.bounded Rb
    ConnParts.σ-out    (conn-parts _) {N} {b} {g} = ct-src-out {N} {b} {g}
    ConnParts.σ-held   (conn-parts _) {N} {b} {q} = ct-src-held {N} {b} {q}
    ConnParts.β-after  (conn-parts _) {N} {c} = ct-body-after {N} {c}
    ConnParts.gap-sb   (conn-parts _) {N} {b} {g} {y} {e} = ct-gap-sb {N} {b} {g} {y} {e}
    ConnParts.gap-bs   (conn-parts _) {N} {b} {g} {k} {e} = ct-gap-bs {N} {b} {g} {k} {e}
    ConnParts.σ*       (conn-parts N) = σc*
    ConnParts.β*       (conn-parts N) = βc*
    ConnParts.Bdσ*     (conn-parts N) = ct-ann-bd*
    ConnParts.Bdβ*     (conn-parts N) = Rel.Bd* Rb
    ConnParts.Bσ*      (conn-parts N) = ct-ann-bounded*
    ConnParts.Bβ*      (conn-parts N) = Rel.bounded* Rb
    ConnParts.σ-out*   (conn-parts _) {N} {b} {g} = ct-ann-out* {N} {b} {g}
    ConnParts.σ-held*  (conn-parts _) {N} {b} {q} = ct-ann-held* {N} {b} {q}
    ConnParts.β-after* (conn-parts _) {N} {c} = ct-body-after* {N} {c}
    ConnParts.gap-sb*  (conn-parts _) {N} {b} {g} {y} {e} = ct-gap-sb* {N} {b} {g} {y} {e}
    ConnParts.gap-bs*  (conn-parts _) {N} {b} {g} {k} {e} = ct-gap-bs* {N} {b} {g} {k} {e}
    ConnParts.Env      (conn-parts N) = λ _ → ⊥
    ConnParts.EnvPut   (conn-parts N) = λ _ _ → ⊥
    ConnParts.φσ       (conn-parts N) = φσ N
    ConnParts.φβ       (conn-parts N) = Rel.φ Rb N
    ConnParts.φc       (conn-parts N) = φ′ N
    ConnParts.Lσ       (conn-parts N) = Rel.Late RS N
    ConnParts.Lβ       (conn-parts N) = Rel.Late Rb N
    ConnParts.Lc       (conn-parts N) = Late′ N
    ConnParts.Pσ       (conn-parts N) = Pσ N
    ConnParts.Pβ       (conn-parts N) = Rel.Put Rb N
    ConnParts.Pc       (conn-parts N) = Put′ N

    module CP (N : ℕ) = ConnPair (conn-parts N)
    module CX (N : ℕ) = ConnPairX (conn-parts N)

    -- What the source's partners cut alike: the scope, and the source's
    -- rows and the pairs fair to it.
    record SrcX (N : ℕ) (z z* : Pos) : Set₁ where
      no-eta-equality ; pattern
      constructor mkSrcX
      field
        sx-cut : EnvCut (maps env) ρ N z z*
        sx-bd  : BdFair (maps env) ρ N (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) (σc N) (Rel.φ RS N) (Rel.Late RS N) z z*

    -- WHAT THE PARTS OWE THE PAIR: the source's pair against the annotated
    -- source; one map and the parts' late rows and placements; the gaps; the
    -- body cutting each source mark pair alike; the burst holding
    -- partners together; the body's ends each other's images.
    ct-φc-body : ∀ {N k e} → βc N k e → φ′ N k ≡ Rel.φ Rb N k
    ct-φc-body x = if-t (body-true x)

    ct-φc-echo : ∀ {N k e} → σc N k e → φ′ N (k ⊕ [ ix 0 ]) ≡ φσ N k ⊕ [ ix 0 ]
    ct-φc-echo {N} {k} x = trans (if-f (echo-false x)) (cong (λ z → ψ (srcMap Rs N) z ⊕ [ ix 0 ]) (up-⊕ k (ix 0)))

    -- AN OWN CONNECT ROW'S IMAGE LIES PAST THE CONNECT: its part's image
    -- lies past the part's subscription.
    ct-after-φ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → Unpinned e → ¬ Late′ N k → p* ≼ φ′ N k
    ct-after-φ {N} {k} x un nl with ct-conn→ x
    ... | Connecting.body bx =
      subst (p* ≼_) (sym (ct-φc-body bx))
        (≺→≼ {p*} {Rel.φ Rb N k} (≺-≼-≺ {p*} {p* ⊕ [ ix 0 ]} {Rel.φ Rb N k} (≺-ext p* []) (Rel.after-φ Rb bx un (λ l → nl (ct-late-body bx l)))))
    ... | Connecting.burst _ _      = ⊥-elim un
    ... | Connecting.kept _ _ _ _   = ⊥-elim un
    ... | Connecting.echo {j} sx _ u₀ _ =
      subst (p* ≼_) (sym (ct-φc-echo sx))
        (≼-trans {p*} {Rel.φ RS N j} {φσ N j ⊕ [ ix 0 ]}
          (≼-trans {p*} {p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]} {Rel.φ RS N j}
            (⊑-≼ (⊑-trans (⊑-snoc⁺ p*) (⊑-snoc⁺ (p* ⊕ [ ix 1 ]))))
            (Rel.after-φ RS sx u₀ (λ l → nl (ct-late-echo sx l))))
          (⊑-≼ (⊑-trans (⊑-⊕ˡ (Rel.φ RS N j) (annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* j)) (⊑-snoc⁺ (φσ N j)))))

    -- AN OWN CONNECT ROW IS LISTED AT ITS IMAGE, as its part's row is.
    ct-in-bk : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → Unpinned e → ¬ Late′ N k → k ∈ bk′ N (φ′ N k)
    ct-in-bk {N} {k} x un nl with ct-conn→ x
    ... | Connecting.body bx =
      ∈-++⁺ˡ (subst (λ l → k ∈ Rel.bk Rb N l) (sym (ct-φc-body bx)) (Rel.in-bk Rb bx un (λ l → nl (ct-late-body bx l))))
    ... | Connecting.burst _ _      = ⊥-elim un
    ... | Connecting.kept _ _ _ _   = ⊥-elim un
    ... | Connecting.echo {j} sx _ u₀ _ =
      subst (λ l → (j ⊕ [ ix 0 ]) ∈ bk′ N l) (sym (ct-φc-echo sx)) (echo-bk sx u₀ (λ l → nl (ct-late-echo sx l)))
      where
        echo-bk : ∀ {e₀} → σc N j e₀ → Unpinned e₀ → ¬ Rel.Late RS N j → (j ⊕ [ ix 0 ]) ∈ bk′ N (φσ N j ⊕ [ ix 0 ])
        echo-bk {e₀} sx′ u₀′ nl₀ = ∈-++⁺ʳ (Rel.bk Rb N (φσ N j ⊕ [ ix 0 ])) (∈-map⁺ (λ k′ → k′ ⊕ [ ix 0 ]) (at e₀ sx′ u₀′))
          where
            mem : j ∈ Rel.bk RS N (Rel.φ RS N j)
            mem = Rel.in-bk RS sx′ u₀′ nl₀

            eq2 : ∀ {e′} → σc N j e′ → ¬ e′ ≡ end → up (up (φσ N j ⊕ [ ix 0 ])) ≡ Rel.φ RS N j
            eq2 y ne = trans (cong up (up-⊕ (φσ N j) (ix 0))) (trans (cong up (ψ-val Rs N y ne)) (up-⊕ _ (sub (reader* p*))))

            at : ∀ e′ → σc N j e′ → Unpinned e′
               → j ∈ (Rel.bk RS N (up (up (φσ N j ⊕ [ ix 0 ]))) ++ Rel.bk RS N (up (up (up (up (φσ N j ⊕ [ ix 0 ]))))))
            at end y _ = ∈-++⁺ʳ (Rel.bk RS N (up (up (φσ N j ⊕ [ ix 0 ])))) (subst (λ z → j ∈ Rel.bk RS N z) (sym eq4) mem)
              where
                eq4 : up (up (up (up (φσ N j ⊕ [ ix 0 ])))) ≡ Rel.φ RS N j
                eq4 = trans (cong (λ z → up (up (up z))) (up-⊕ (φσ N j) (ix 0)))
                       (trans (cong (λ z → up (up (up z))) (ψ-end Rs N y))
                         (trans (cong (λ z → up (up z)) (up-⊕ _ last)) (trans (cong up (up-⊕ _ (ix 1))) (up-⊕ _ (sub (reader* p*))))))
            at (pin _) _ ()
            at (Ev.out _) y _ = ∈-++⁺ˡ (subst (λ z → j ∈ Rel.bk RS N z) (sym (eq2 y (λ ()))) mem)
            at skip y _     = ∈-++⁺ˡ (subst (λ z → j ∈ Rel.bk RS N z) (sym (eq2 y (λ ()))) mem)


    -- A source row's first child put: at its image's first child, or
    -- under where the hot puts the row.
    echo-put : ∀ {N j e₀ l} → σc N j e₀ → Put′ N (j ⊕ [ ix 0 ]) l
             → Σ Pos λ j′ → Σ (Ev A) λ e′ → Σ Pos λ l₀ → σc N j′ e′ × j ⊕ [ ix 0 ] ≡ j′ ⊕ [ ix 0 ] × Pσ N j′ l₀ × l ≡ l₀ ⊕ [ ix 0 ]
    echo-put {N} {j} {e₀} x pu with proj₂ (if-f→ (echo-false x) pu)
    ... | l₀ , pl , eq = j , e₀ , l₀ , x , refl , subst (λ z → Pσ N z l₀) (up-⊕ j (ix 0)) pl , eq

    -- The connect's rows lie past it: the body's past its first label,
    -- the source's first children past its second.
    src-after : ∀ {N j e₀} → σc N j e₀ → p ≺ (j ⊕ [ ix 0 ])
    src-after {N} {j} x = ≺-trans {p} {j} {j ⊕ [ ix 0 ]} (≺-≼-≺ {p} {p ⊕ [ ix 1 ]} {j} (≺-ext p []) (Rel.after RS x)) (≺-ext j [])

    ct-rows-after  : ∀ {N k e} → CB.Cc N k e → p ≺ k
    ct-rows-after {N} {k} (Connecting.body x) = ≺-≼-≺ {p} {p ⊕ [ ix 0 ]} {k} (≺-ext p []) (Rel.after Rb x)
    ct-rows-after (Connecting.burst x _)      = src-after x
    ct-rows-after (Connecting.echo x _ _ _)   = src-after x
    ct-rows-after (Connecting.kept x _ _ _)   = src-after x


    -- The body's ends are each other's images: an end is imaged at an end,
    -- and an elaborated end shown is one's image.
    ct-end→ : ∀ {N c} ⦃ _ : OkAt Sp N ⦄ → βc N c end → ¬ Rel.Late Rb N c × βc* N (Rel.φ Rb N c) end
    ct-end→ {N} x with Corr.row→ (Rel.corr Rb N) x tt
    ... | inj₁ ((e′ , y , m) , nl) = nl , subst (βc* N (Rel.φ Rb N _)) (proj₁ m tt) y
    ... | inj₂ (() , _)

    ct-end← : ∀ {N c*} ⦃ _ : OkAt Sp N ⦄ → βc* N c* end → Σ Pos λ c → βc N c end × ¬ Rel.Late Rb N c × c* ≡ Rel.φ Rb N c
    ct-end← {N} y with Corr.shown← (Rel.corr Rb N) y tt
    ... | k , e , eq , x , un , nl , m = k , subst (βc N k) (ends un m) x , nl , eq

    -- NO CONNECT ROW LIES OVER A PART'S BOUNDARY, nor over a connect one
    -- waits on, which lies under it: a body row by the tree's gaps, a
    -- source row's first child by its row's.
    ct-gap-src : ∀ {N b g y e} → Rel.Bd RS N b g → CB.Cc N y e → ¬ y ⊑ b
    ct-gap-src x (Connecting.body y)                = ct-gap-sb x y
    ct-gap-src x (Connecting.burst {k} y _) le      = Cuts.Bounded.gap (Rel.bounded RS) x y (⊑-trans (⊑-snoc⁺ k) le)
    ct-gap-src x (Connecting.echo {k} y _ _ _) le   = Cuts.Bounded.gap (Rel.bounded RS) x y (⊑-trans (⊑-snoc⁺ k) le)
    ct-gap-src x (Connecting.kept {k} y _ _ _) le   = Cuts.Bounded.gap (Rel.bounded RS) x y (⊑-trans (⊑-snoc⁺ k) le)

    ct-gap-src* : ∀ {N b g y e} → ct-ann-bd* N b g → CB*.Cc N y e → ¬ y ⊑ b
    ct-gap-src* x (Connecting.body y)               = ct-gap-sb* x y
    ct-gap-src* x (Connecting.burst {k} y _) le     = Cuts.Bounded.gap ct-ann-bounded* x y (⊑-trans (⊑-snoc⁺ k) le)
    ct-gap-src* x (Connecting.echo {k} y _ _ _) le  = Cuts.Bounded.gap ct-ann-bounded* x y (⊑-trans (⊑-snoc⁺ k) le)
    ct-gap-src* x (Connecting.kept {k} y _ _ _) le  = Cuts.Bounded.gap ct-ann-bounded* x y (⊑-trans (⊑-snoc⁺ k) le)

    ct-gap-body : ∀ {N b g y e} → Rel.Bd Rb N b g → CB.Cc N y e → ¬ y ⊑ b
    ct-gap-body x (Connecting.body y)          = Cuts.Bounded.gap (Rel.bounded Rb) x y
    ct-gap-body x (Connecting.burst y _)       = ct-gap-bs x y
    ct-gap-body x (Connecting.echo y _ _ _)    = ct-gap-bs x y
    ct-gap-body x (Connecting.kept y _ _ _)    = ct-gap-bs x y

    ct-held-src : ∀ {N b q y e} → Rel.Bd RS N b (held q) → CB.Cc N y e → ¬ y ⊑ q
    ct-held-src x y le = ct-gap-src x y (⊑-trans le (Cuts.Bounded.held-under (Rel.bounded RS) x))

    ct-held-src* : ∀ {N b q y e} → ct-ann-bd* N b (held q) → CB*.Cc N y e → ¬ y ⊑ q
    ct-held-src* x y le = ct-gap-src* x y (⊑-trans le (Cuts.Bounded.held-under ct-ann-bounded* x))

    ct-held-body : ∀ {N b q y e} → Rel.Bd Rb N b (held q) → CB.Cc N y e → ¬ y ⊑ q
    ct-held-body x y le = ct-gap-body x y (⊑-trans le (Cuts.Bounded.held-under (Rel.bounded Rb) x))


    -- A CONNECT ROW'S PUT IS ITS PART'S: a body row's the body's, a source
    -- row's first child's one label under the source row's.
    ct-put-split : ∀ {N k e l} → CB.Cc N k e → Put′ N k l
                 → (Σ (Ev B) λ e′ → βc N k e′ × Rel.Put Rb N k l)
                 ⊎ (Σ Pos λ j → Σ (Ev A) λ e′ → Σ Pos λ l₀ → σc N j e′ × k ≡ j ⊕ [ ix 0 ] × Pσ N j l₀ × l ≡ l₀ ⊕ [ ix 0 ])
    ct-put-split (Connecting.body x) pu         = inj₁ (_ , x , proj₁ (if-t→ (body-true x) pu))
    ct-put-split (Connecting.burst x _) pu      = inj₂ (echo-put x pu)
    ct-put-split (Connecting.echo x _ _ _) pu   = inj₂ (echo-put x pu)
    ct-put-split (Connecting.kept x _ _ _) pu   = inj₂ (echo-put x pu)

    postulate
      ct-body-src : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → CP.IS.Between N z z*
                  → Btw (Own (βc N) (Rel.Late Rb N)) (Rel.φ Rb N) z z*
      ct-body-src-put : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → CP.IS.PutBefore N z z*
                      → PB (OwnPut (βc N) (Rel.Put Rb N)) z z*
      ct-body-src-put← : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → CP.IS.PutAfter N z z*
                       → PA (OwnPut (βc N) (Rel.Put Rb N)) z z*

    -- THE BODY'S PAIR CUTS ITS SOURCE ALIKE: the source is the first hot
    -- of the body's scope, so the body's partners cut it alike
    -- (`RestAt.bcorr-env`).  Its rows are the source's table's, its images
    -- the annotated rows under the reader, its placements the source's.
    -- AN UNPINNED SOURCE ROW IS THE HOT'S: only pins lie past the
    -- source's end (`InvAt.quiet`), and the hot lists the rest.
    ct-src-hot : ∀ {N k e} → σc N k e → Unpinned e → Rows (hotOf (σ N)) k e
    ct-src-hot {N} {k} {e} x un = complete (hot-ex n s uρ p N) (x , before)
      where
        before : ∀ {c} → σc N c end → k ≼ c
        before {c} xc with ≼-or-≻ k c
        ... | inj₁ le = le
        ... | inj₂ lt with InvAt.quiet (tab-at n s uρ (lw env) (admits-step (lw env) a) N) xc x lt
        ...   | _ , refl , _ = ⊥-elim un

    -- A source pin and its placement.
    PinPut : ℕ → Pos → Pos → Set
    PinPut N k l = Σ Pos λ r → σc N k (pin r) × Pσ N k l

    -- A body pair: cutting the body's scope alike, fair as the body's pairs
    -- are, and cutting the source's pins alike.
    record BodyX (N : ℕ) (z z* : Pos) : Set₁ where
      no-eta-equality ; pattern
      constructor mkBodyX
      field
        bx-cut : EnvCut (Ψ′ Rs) ρ′ N z z*
        bx-bd  : BdFair (Ψ′ Rs) ρ′ N (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]) (βc N) (Rel.φ Rb N) (Rel.Late Rb N) z z*
        bx-pb  : PB (PinPut N) z z*
        bx-pa  : PA (PinPut N) z z*

    postulate
      -- THE BODY'S PARTNERS CUT THE SOURCE'S PINS ALIKE, as they cut its
      -- hot.  The hot drops the pins past the source's end
      -- (`simultaneous.HotRows`), so the body's own record
      -- (`RestAt.bcorr-env`) says nothing of them; a connect still keeps
      -- them, placed where the source puts them.
      ct-body-pins : ∀ N ⦃ _ : OkAt Sp N ⦄ → CP.IB.BCorrX N (BodyX N)

    src-cut : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → EnvCut (Ψ′ Rs) ρ′ N z z* → PB (PinPut N) z z* → PA (PinPut N) z z* → CP.SrcCut N z z*
    src-cut {N} {z} {z*} ((bs , pbs , pas) , _) pbp pap = btw , pb , pa
      where
        btw : Btw (CP.SrcRow N) (φσ N) z z*
        btw (inj₁ (e , x , un , nl)) = bs (e , ct-src-hot x un , un , nl)
        btw (inj₂ ())

        pb : PB (CP.SrcPut N) z z*
        pb (inj₁ (_ , inj₁ (refl , (e , x , un , nl)))) kz = proj₁ (bs (e , ct-src-hot x un , un , nl)) kz
        pb (inj₁ (_ , inj₂ (inj₁ (x , pl)))) kz = pbs ((skip , ct-src-hot x tt) , pl) kz
        pb (inj₁ (_ , pσ@(inj₂ (inj₂ (r , x , _))))) kz = pbp (r , x , pσ) kz
        pb (inj₂ ()) _

        pa : PA (CP.SrcPut N) z z*
        pa (inj₁ (_ , inj₁ (refl , (e , x , un , nl)))) lz = proj₂ (bs (e , ct-src-hot x un , un , nl)) lz
        pa (inj₁ (_ , inj₂ (inj₁ (x , pl)))) lz = pas ((skip , ct-src-hot x tt) , pl) lz
        pa (inj₁ (_ , pσ@(inj₂ (inj₂ (r , x , _))))) lz = pap (r , x , pσ) lz
        pa (inj₂ ()) _

    -- The source's own partners (`RestAt.bcorr-env`).
    module SR (N : ℕ) = Inter (Own (σc N) (Rel.Late RS N)) (Rel.φ RS N) (OwnPut (σc N) (Rel.Put RS N)) (Rel.Bd RS N) (Rel.Bd* RS N)

    -- An annotated boundary is its elaborated source's.
    ann-src : ∀ {N b* g*} → ct-ann-bd* N b* g* → Σ Tag (Rel.Bd* RS N b*)
    ann-src x = let a = annotate-bd n (elab ρι s) ρ* uρ* (dbd (lw* env)) (p* ⊕ [ ix 1 ]) x in proj₁ a , SameBd.from (Out.bd-pin* Rs) (proj₂ a)

    -- A SOURCE HANGS BEFORE IT ENDS: its tree's.
    ct-src-ends : ∀ N → Cuts.EndsAt (λ N′ → TR (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N′)) (Rel.Bd* RS) N
    ct-src-ends N x = tree-ends false n (elab ρι s) ρ* uρ* (lw* env) ((p* ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) (admits-step (lw* env) (admits-step (lw* env) a*))
      {N} (SameBd.to (Out.bd-pin* Rs) x)

    -- THE ANNOTATION KEEPS ITS SOURCE'S BOUNDARIES OUT OF ITS BURST until
    -- the source ends: its body reads the source to its end.
    ct-ann-keep : ∀ {N b* g} ⦃ _ : OkAt Sp N ⦄ → Rel.Bd* RS N b* g → T (not (inside ((p* ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) b*))
                → (∀ {e} → TR (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) e end → hold g b* ≼ e) → ct-ann-bd* N b* g
    ct-ann-keep {N} {g = g} bd* = Ann.ann-hang n (elab ρι s) uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) N (dbd (lw* env)) g (SameBd.to (Out.bd-pin* Rs) bd*)

    -- THE CONNECT'S OTHER SUBSCRIPTIONS ARE FAIR TO ITS SOURCE: the
    -- source's subscription's siblings, on both sides.
    ct-sib-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {i} → ¬ i ≡ 1 → Fair (maps env) ρ N (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) true (p ⊕ [ ix i ]) (p* ⊕ [ ix i ])
    ct-sib-fair N ne =
      sib-fair {Ψ = maps env} {ρ = ρ} {N = N} {c = p} {c* = p*} (λ i → al i N) (proj₁ (lk N)) (seat-of {Ψ = maps env} {ρ = ρ} lk N)
        (λ e → ne (sym e)) [] (ix 1 ∷ []) ns-ix (λ { (here ()) ; (there (here ())) })

    -- TWINS OF BOTH SIBLINGS OF A SUBSCRIPTION LIE UNDER IT TOGETHER.
    home-by : ∀ c c* {b b*} → Twin (c ⊕ [ ix 0 ]) (c* ⊕ [ ix 0 ]) b b* → Twin (c ⊕ [ ix 2 ]) (c* ⊕ [ ix 2 ]) b b*
            → T (inside (c ⊕ [ ix 1 ]) b) → T (inside (c* ⊕ [ ix 1 ]) b*)
    home-by c c* {b} {b*} (o₀ , _ , _ , _ , u₀ , _) (o₂ , _ , _ , _ , u₂ , _) ins with sib-out c b ins
    ... | a₀ , b₂ = sib-in c* b* (Equivalence.to o₀ a₀) u₀ (λ lt → ≺-absurd {b} {c ⊕ [ ix 2 ]} b₂ (Equivalence.from o₂ lt)) u₂

    twin-swap : ∀ {u u* y y*} → Twin u u* y y* → Twin u* u y* y
    twin-swap (o , i , a , b′ , c′ , d) = mk⇔ (Equivalence.from o) (Equivalence.to o) , mk⇔ (Equivalence.from i) (Equivalence.to i) , c′ , d , a , b′

    -- PARTNERS IN THE SOURCE'S OWN SCOPE TOGETHER: fair to its
    -- subscription's siblings, so under it together.
    ct-src-home : ∀ {N b b*} ⦃ _ : OkAt Sp N ⦄ → SrcX N b b* → CX.Home N b b*
    ct-src-home {N} (mkSrcX _ (_ , ord , _)) =
      let t₀ = ord (ct-sib-fair N {0} (λ ())) ; t₂ = ord (ct-sib-fair N {2} (λ ()))
      in home-by p p* t₀ t₂ , home-by p* p (twin-swap t₀) (twin-swap t₂)

    -- AN ELABORATED SOURCE BOUNDARY IS ANNOTATED: in the burst, held by
    -- the annotation; past it, kept with its tag.
    ct-ann-to : ∀ {N b g b* g₀} ⦃ _ : OkAt Sp N ⦄ → Rel.Bd RS N b g → CX.Kept N b g → Rel.Bd* RS N b* g₀ → SR.Between N b b*
              → Σ Tag λ g* → ct-ann-bd* N b* g* × (T (not (inside (p* ⊕ [ ix 1 ]) b*)) → g* ≡ g₀)
    ct-ann-to {N} _ _ bd* _ = annotate-to n (elab ρι s) ρ* uρ* (dbd (lw* env)) (p* ⊕ [ ix 1 ]) (SameBd.to (Out.bd-pin* Rs) bd*)
      λ nin → ct-ann-keep bd* nin (λ {e} → ct-src-ends N {e = e} bd*)

    ct-ann-tag : ∀ {N b* g*} (x : ct-ann-bd* N b* g*) → T (not (inside (p* ⊕ [ ix 1 ]) b*)) → g* ≡ proj₁ (ann-src x)
    ct-ann-tag x = annotate-tag n (elab ρι s) ρ* uρ* (dbd (lw* env)) (p* ⊕ [ ix 1 ]) x

    -- A SOURCE PAIR ORDERS THE ANNOTATED IMAGES AS THE ELABORATED ONES: an
    -- annotated row lies under its elaborated one, which no mark lies under.
    src-btw : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd* RS N) z* → SR.Between N z z* → CP.IS.Between N z z*
    src-btw {N} m btw {k} (inj₁ o) =
      let ex = ext⇔ (annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* k) (off*-mark RS o m)
      in (λ lt → proj₁ ex (proj₁ (btw o) lt)) , (λ lt → proj₂ (btw o) (proj₂ ex lt))
    src-btw m btw (inj₂ ())

    -- NO ELABORATED SOURCE ROW LIES OVER A MARK, so no placement does.
    src-row-off : ∀ {N l e z*} → TR (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) l e → Mark (Rel.Bd* RS N) z* → ¬ l ⊑ z*
    src-row-off y (_ , _ , bd , inj₁ refl) = Cuts.Bounded.gap (Rel.bounded* RS) bd y
    src-row-off y (_ , _ , bd , inj₂ refl) le = Cuts.Bounded.gap (Rel.bounded* RS) bd y (⊑-trans le (Cuts.Bounded.held-under (Rel.bounded* RS) bd))

    -- A source put, any labels down: under the elaborated one, which no
    -- mark lies under, so ordered as it is.
    src-pb : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd* RS N) z* → SR.Between N z z* → SR.PutBefore N z z* → CP.IS.PutBefore N z z*
    src-pb m btw pb (inj₁ (_ , inj₁ (refl , o))) lt = proj₁ (src-btw m btw (inj₁ o)) lt
    src-pb {N} m btw pb (inj₁ (_ , inj₂ (inj₁ (x , l , (pl , _ , y) , _ , refl)))) lt =
      proj₁ (ext⇔ (annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l) (src-row-off y m)) (pb ((_ , x) , pl) lt)
    src-pb m btw pb (inj₁ (_ , inj₂ (inj₂ (_ , x , l , _ , pl , y , refl)))) lt = proj₁ (ext⇔ [ ix 0 ] (src-row-off y m)) (pb ((_ , x) , pl) lt)
    src-pb m btw pb (inj₂ ()) _

    src-pa : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → Mark (Rel.Bd* RS N) z* → SR.Between N z z* → SR.PutAfter N z z* → CP.IS.PutAfter N z z*
    src-pa m btw pa (inj₁ (_ , inj₁ (refl , o))) lt = proj₂ (src-btw m btw (inj₁ o)) lt
    src-pa {N} m btw pa (inj₁ (_ , inj₂ (inj₁ (x , l , (pl , _ , y) , _ , refl)))) lt =
      pa ((_ , x) , pl) (proj₂ (ext⇔ (annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l) (src-row-off y m)) lt)
    src-pa m btw pa (inj₁ (_ , inj₂ (inj₂ (_ , x , l , _ , pl , y , refl)))) lt = pa ((_ , x) , pl) (proj₂ (ext⇔ [ ix 0 ] (src-row-off y m)) lt)
    src-pa m btw pa (inj₂ ()) _

    -- THE SOURCE'S PARTNERS ARE ITS OWN RECORD'S, annotated.
    ct-src-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → CX.SrcCorr N (SrcX N)
    ct-src-bcorr N = CX.Annotated.src-corr N (SrcX N) (Rel.Bd* RS N) (Rel.φ RS N) (Rel.Put RS N)
      (Inter.weakenX _ _ _ _ _ (λ (ec , bf) → mkSrcX ec bf) (RestAt.bcorr-env (Out.rest Rs) N))
      (λ {z} {z*} → src-btw {N} {z} {z*}) (λ {z} {z*} → src-pb {N} {z} {z*}) (λ {z} {z*} → src-pa {N} {z} {z*}) (λ {b} {b*} → ct-src-home {N} {b} {b*})
      (λ {b} {g} {b*} {g₀} → ct-ann-to {N} {b} {g} {b*} {g₀}) (λ ab → proj₁ (ann-src ab) , proj₂ (ann-src ab) , ct-ann-tag ab)

    -- A BODY ROW'S IMAGE LIES OVER NO ANNOTATED SOURCE BOUNDARY: it is a row
    -- of the elaborated body.
    ct-body-img-src : ∀ {N k b* g*} ⦃ _ : OkAt Sp N ⦄ → Own (βc N) (Rel.Late Rb N) k → ct-ann-bd* N b* g* → ¬ Rel.φ Rb N k ⊑ b*
    ct-body-img-src {N} (_ , x , un , nl) bd with Corr.row→ (Rel.corr Rb N) x un
    ... | inj₁ ((_ , y , _) , _) = ct-gap-sb* bd y
    ... | inj₂ (_ , lt , _)      = ⊥-elim (nl lt)

    -- AN ELABORATED SOURCE ROW IS ANNOTATED: under the reader, its end at
    -- the annotation's; a pin past the end is not.
    ann-row : ∀ {N l e′} → σe N l e′ → (∀ {c} → σe N c end → l ≼ c)
            → Σ (Ev (AIE A)) (σc* N (l ⊕ˡ annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l))
    ann-row {N} {l} {e′} y le = at e′ y
      where
        t* = Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N

        val : ∀ {e₀} → σe N l e₀ → ¬ e₀ ≡ end → Σ (Ev (AIE A)) (σc* N (l ⊕ [ sub (reader* p*) ])) → Σ (Ev (AIE A)) (σc* N (l ⊕ˡ annZs t* p* l))
        val y₀ ne = subst (λ c → Σ (Ev (AIE A)) (σc* N (l ⊕ˡ (sub (reader* p*) ∷ endZs c)))) (sym (end-false t* (λ yc → ne (Rel.func* RS y₀ yc))))

        at : ∀ e₀ → σe N l e₀ → Σ (Ev (AIE A)) (σc* N (l ⊕ˡ annZs t* p* l))
        at (out _) y₀ = val y₀ (λ ()) (_ , proj₂ (Ann.ann-val n (elab ρι s) uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) N y₀))
        at skip    y₀ = val y₀ (λ ()) (_ , Ann.ann-skp n (elab ρι s) uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) N y₀)
        at (pin _) y₀ = val y₀ (λ ()) (_ , Ann.ann-pin n (elab ρι s) uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) N y₀ (λ {c} → le {c}))
        at end     y₀ = subst (λ c → Σ (Ev (AIE A)) (σc* N (l ⊕ˡ (sub (reader* p*) ∷ endZs c)))) (sym (endAt-I t* y₀))
                          (_ , Ann.ann-end n (elab ρι s) uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) N y₀)

    -- The source's ends are each other's images.
    σ-end→ : ∀ {N c} ⦃ _ : OkAt Sp N ⦄ → σc N c end → ¬ Rel.Late RS N c × σe N (Rel.φ RS N c) end
    σ-end→ {N} x with Corr.row→ (Rel.corr RS N) x tt
    ... | inj₁ ((e′ , y , m) , nl) = nl , subst (σe N (Rel.φ RS N _)) (proj₁ m tt) y
    ... | inj₂ (() , _)

    σ-end← : ∀ {N c*} ⦃ _ : OkAt Sp N ⦄ → σe N c* end → Σ Pos λ c → σc N c end × ¬ Rel.Late RS N c × c* ≡ Rel.φ RS N c
    σ-end← {N} y with Corr.shown← (Rel.corr RS N) y tt
    ... | k , e , eq , x , un , nl , m = k , subst (σc N k) (ends un m) x , nl , eq

    -- An unpinned source row lies at or before its end.
    σ-before : ∀ {N k e c} → σc N k e → Unpinned e → σc N c end → k ≼ c
    σ-before x un xc = proj₂ (sound (hot-ex n s uρ p _) (ct-src-hot x un)) xc

    -- So its image, and its placement, at or before the elaborated end.
    σ-img-before : ∀ {N j e c*} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Unpinned e → ¬ Rel.Late RS N j → σe N c* end → Rel.φ RS N j ≼ c*
    σ-img-before {N} {j} x un nl yc with σ-end← yc
    ... | c , xc , nlc , refl with ≼-split {j} {c} (σ-before x un xc)
    ...   | inj₁ lt   = ≺→≼ {Rel.φ RS N j} {Rel.φ RS N c} (Corr.mono (Rel.corr RS N) x xc un tt nl nlc lt)
    ...   | inj₂ refl = ≼-refl {Rel.φ RS N j}

    σ-put-before : ∀ {N j l c*} ⦃ _ : OkAt Sp N ⦄ → σc N j skip → Rel.Put RS N j l → σe N c* end → l ≼ c*
    σ-put-before {N} {j} x pl yc with σ-end← yc
    ... | c , xc , nlc , refl with ≼-split {j} {c} (σ-before x tt xc)
    ...   | inj₁ lt   = Corr.put-before (Rel.corr RS N) x pl xc tt nlc lt
    ...   | inj₂ refl with Rel.func RS x xc
    ...     | ()

    -- An imaged row ends the source where its image ends the elaborated
    -- one, so both are annotated down one path.
    annZs-img : ∀ {N j e e′} → σc N j e → σe N (Rel.φ RS N j) e′ → Unpinned e → M e e′
              → annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* j ≡ annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* (Rel.φ RS N j)
    annZs-img {N} {j} {e} {e′} x y un m = cong (λ c → sub (reader* p*) ∷ endZs c) (at (endAt S* (Rel.φ RS N j)) refl)
      where
        S  = Tab n s ρ (p ⊕ [ ix 1 ]) N
        S* = Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N

        true≢false : ¬ true ≡ false
        true≢false ()

        at : ∀ c → endAt S* (Rel.φ RS N j) ≡ c → endAt S j ≡ c
        at true  eq = endAt-I S (subst (σc N j) (ends un (subst (M e) (Rel.func* RS y (endAt-E S* eq)) m)) x)
        at false eq = end-false S (λ xc → true≢false (trans (sym (endAt-I S* (subst (σe N (Rel.φ RS N j)) (m-end m (Rel.func RS x xc)) y))) eq))

    -- A SOURCE ROW'S IMAGE IS AN ANNOTATED ROW.
    φσ-row : ∀ {N j e} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Unpinned e → ¬ Rel.Late RS N j → Σ (Ev (AIE A)) (σc* N (φσ N j))
    φσ-row {N} {j} x un nl with Corr.row→ (Rel.corr RS N) x un
    ... | inj₂ (_ , lt , _) = ⊥-elim (nl lt)
    ... | inj₁ ((e′ , y , m) , _) = subst (λ zs → Σ (Ev (AIE A)) (σc* N (Rel.φ RS N j ⊕ˡ zs))) (sym (annZs-img x y un m)) (ann-row y (λ yc → σ-img-before x un nl yc))

    ct-echo-img-body : ∀ {N j e b* g*} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Unpinned e → ¬ Rel.Late RS N j → Rel.Bd* Rb N b* g*
                     → ¬ (φσ N j ⊕ [ ix 0 ]) ⊑ b*
    ct-echo-img-body x un nl bd = ct-gap-bs* bd (proj₂ (φσ-row x un nl))

    -- An elaborated pin of the source is a pin of the annotated connect one
    -- label down: in its burst its own, past it the pin kept.
    pin-echo : ∀ {N l r*} → σe N l (pin r*) → Σ (Ev (AIE A)) (σc* N (l ⊕ [ ix 0 ]))
    pin-echo {N} {l} {r*} y = at (inside (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) l) refl
      where
        at : ∀ c → inside (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) l ≡ c → Σ (Ev (AIE A)) (σc* N (l ⊕ [ ix 0 ]))
        at true  eq = _ , Ann.ann-brs n (elab ρι s) uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) N y (subst T (sym eq) tt)
        at false eq = _ , Ann.ann-kep n (elab ρι s) uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) N y (subst (λ c → T (not c)) (sym eq) tt) (Rel.pin-in* RS y)

    ct-src-put-body : ∀ {N j e l₀ b* g*} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Pσ N j l₀ → Rel.Bd* Rb N b* g* → ¬ (l₀ ⊕ [ ix 0 ]) ⊑ b*
    ct-src-put-body _ (inj₁ (refl , (_ , x , un , nl))) bd = ct-echo-img-body x un nl bd
    ct-src-put-body _ (inj₂ (inj₁ (x , l , (pl , _ , y) , _ , refl))) bd = ct-gap-bs* bd (proj₂ (ann-row y (λ yc → σ-put-before x pl yc)))
    ct-src-put-body _ (inj₂ (inj₂ (_ , _ , l , _ , _ , y , refl))) bd = ct-gap-bs* bd (proj₂ (pin-echo y))

    -- A mark lies under its boundary.
    under-bd : ∀ {N z*} → Mark (CB*.CBd N) z* → Σ Pos λ b* → Σ Tag λ g* → CB*.CBd N b* g* × z* ⊑ b*
    under-bd (b* , g* , c , inj₁ refl) = b* , g* , c , ⊑-refl b*
    under-bd (b* , _ , c , inj₂ refl) = b* , _ , c , CB*.held-under c

    off-mark : ∀ {N x z*} → (∀ {b* g*} → CB*.CBd N b* g* → ¬ x ⊑ b*) → Mark (CB*.CBd N) z* → ¬ x ⊑ z*
    off-mark f m le with under-bd m
    ... | _ , _ , c , u = f c (⊑-trans le u)

    -- A SOURCE ROW'S ECHO lies under its elaborated image, which no
    -- elaborated source boundary lies under.
    src-img-off : ∀ {N j e b* g*} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Unpinned e → ¬ Rel.Late RS N j → ct-ann-bd* N b* g* → ¬ (φσ N j ⊕ [ ix 0 ]) ⊑ b*
    src-img-off {N} {j} x un nl bd* le =
      off* RS (_ , x , un , nl) (proj₂ (ann-src bd*)) (⊑ˡ-up (annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* j) (⊑ˡ-up [ ix 0 ] le))

    src-put-off : ∀ {N j e l₀ b* g*} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Pσ N j l₀ → ct-ann-bd* N b* g* → ¬ (l₀ ⊕ [ ix 0 ]) ⊑ b*
    src-put-off _ (inj₁ (refl , (_ , x , un , nl))) bd* = src-img-off x un nl bd*
    src-put-off {N} _ (inj₂ (inj₁ (_ , l , (_ , _ , y) , _ , refl))) bd* le =
      src-row-off y (_ , _ , proj₂ (ann-src bd*) , inj₁ refl) (⊑ˡ-up (annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l) (⊑ˡ-up [ ix 0 ] le))
    src-put-off _ (inj₂ (inj₂ (_ , _ , _ , _ , _ , y , refl))) bd* le =
      src-row-off y (_ , _ , proj₂ (ann-src bd*) , inj₁ refl) (⊑ˡ-up (ix 0 ∷ ix 0 ∷ []) le)

    body-off : ∀ {N k e b* g*} ⦃ _ : OkAt Sp N ⦄ → βc N k e → Unpinned e → ¬ Rel.Late Rb N k → CB*.CBd N b* g* → ¬ Rel.φ Rb N k ⊑ b*
    body-off x un nl (CB*.bodyB bd*)     = off* Rb (_ , x , un , nl) bd*
    body-off x un nl (CB*.burstB bd* _)  = ct-body-img-src (_ , x , un , nl) bd*
    body-off x un nl (CB*.echoB bd* _ _) = ct-body-img-src (_ , x , un , nl) bd*
    body-off x un nl (CB*.keptB bd* _ _) = ct-body-img-src (_ , x , un , nl) bd*

    echo-off : ∀ {N j e b* g*} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Unpinned e → ¬ Rel.Late RS N j → CB*.CBd N b* g* → ¬ (φσ N j ⊕ [ ix 0 ]) ⊑ b*
    echo-off x un nl (CB*.bodyB bd*)     = ct-echo-img-body x un nl bd*
    echo-off x un nl (CB*.burstB bd* _)  = src-img-off x un nl bd*
    echo-off x un nl (CB*.echoB bd* _ _) = src-img-off x un nl bd*
    echo-off x un nl (CB*.keptB bd* _ _) = src-img-off x un nl bd*

    -- NO CONNECT ROW'S IMAGE LIES OVER AN ELABORATED CONNECT BOUNDARY: a
    -- body row's is the body's, an echo's its source row's first child.
    img-off-bd : ∀ {N k b* g*} ⦃ _ : OkAt Sp N ⦄ → Own (CB.Cc N) (Late′ N) k → CB*.CBd N b* g* → ¬ φ′ N k ⊑ b*
    img-off-bd {b* = b*} (_ , Connecting.body x , un , nl) c le =
      body-off x un (λ l → nl (ct-late-body x l)) c (subst (λ w → w ⊑ b*) (ct-φc-body x) le)
    img-off-bd (_ , Connecting.burst _ _ , () , _)
    img-off-bd (_ , Connecting.kept _ _ _ _ , () , _)
    img-off-bd {b* = b*} (_ , Connecting.echo x _ un _ , _ , nl) c le =
      echo-off x un (λ l → nl (ct-late-echo x l)) c (subst (λ w → w ⊑ b*) (ct-φc-echo x) le)

    ct-img-off : ∀ {N k z*} ⦃ _ : OkAt Sp N ⦄ → Own (CB.Cc N) (Late′ N) k → Mark (CB*.CBd N) z* → ¬ φ′ N k ⊑ z*
    ct-img-off o = off-mark (img-off-bd o)

    ct-img-after : ∀ {N k} ⦃ _ : OkAt Sp N ⦄ → Own (CB.Cc N) (Late′ N) k → p* ≼ φ′ N k
    ct-img-after (_ , x , un , nl) = ct-after-φ (ct-conn← x) un nl

    -- Nor any connect placement: a body row's is a row of the elaborated
    -- connect, an echo's lies under its source row's.
    src-put-bd : ∀ {N j e l₀ b* g*} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Pσ N j l₀ → CB*.CBd N b* g* → ¬ (l₀ ⊕ [ ix 0 ]) ⊑ b*
    src-put-bd x pl (CB*.bodyB bd*)     = ct-src-put-body x pl bd*
    src-put-bd x pl (CB*.burstB bd* _)  = src-put-off x pl bd*
    src-put-bd x pl (CB*.echoB bd* _ _) = src-put-off x pl bd*
    src-put-bd x pl (CB*.keptB bd* _ _) = src-put-off x pl bd*

    echo-put-off : ∀ {N j e l b* g*} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Put′ N (j ⊕ [ ix 0 ]) l → CB*.CBd N b* g* → ¬ l ⊑ b*
    echo-put-off x pl c with echo-put x pl
    ... | _ , _ , _ , x′ , _ , pl′ , refl = src-put-bd x′ pl′ c

    put-off-bd : ∀ {N k e l b* g*} ⦃ _ : OkAt Sp N ⦄ → CB.Cc N k e → Put′ N k l → CB*.CBd N b* g* → ¬ l ⊑ b*
    put-off-bd (Connecting.body x) pl c         = Cuts.Bounded.gap CB*.bounded c (Connecting.body (proj₂ (proj₂ (if-t→ (body-true x) pl))))
    put-off-bd (Connecting.burst x _) pl c      = echo-put-off x pl c
    put-off-bd (Connecting.echo x _ _ _) pl c   = echo-put-off x pl c
    put-off-bd (Connecting.kept x _ _ _) pl c   = echo-put-off x pl c

    ct-put-off : ∀ {N k e l z*} ⦃ _ : OkAt Sp N ⦄ → CB.Cc N k e → Put′ N k l → Mark (CB*.CBd N) z* → ¬ l ⊑ z*
    ct-put-off y pl = off-mark (put-off-bd y pl)

    body-cut : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → BodyX N z z* → CP.SrcCut N z z*
    body-cut {N} {z} {z*} (mkBodyX ec _ pbp pap) = src-cut {N} {z} {z*} ec pbp pap

    ct-body-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → CP.IB.BCorrX N (CP.SrcCut N)
    ct-body-bcorr N = Inter.weakenX _ _ _ _ _ (λ {z} {z*} → body-cut {N} {z} {z*}) (ct-body-pins N)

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

    -- What the parts owe the pair, at a cut.
    ct-owes : ∀ N ⦃ _ : OkAt Sp N ⦄ → PairOwes (conn-parts N)
    PairOwes.φc-body    (ct-owes N) {k} {e} = ct-φc-body {N} {k} {e}
    PairOwes.φc-echo    (ct-owes N) {k} {e} = ct-φc-echo {N} {k} {e}
    PairOwes.φc-env     (ct-owes N) = λ ()
    PairOwes.late-body  (ct-owes N) {k} {e} = ct-late-body {N} {k} {e}
    PairOwes.late-echo  (ct-owes N) {k} {e} = ct-late-echo {N} {k} {e}
    PairOwes.put-split  (ct-owes N) {k} {e} {l} = ct-put-split {N} {k} {e} {l}
    PairOwes.img-off    (ct-owes N) {k} {z*} = ct-img-off {N} {k} {z*}
    PairOwes.img-after  (ct-owes N) {k} = ct-img-after {N} {k}
    PairOwes.put-off    (ct-owes N) {k} {e} {l} {z*} = ct-put-off {N} {k} {e} {l} {z*}
    PairOwes.body-src   (ct-owes N) {z} {z*} = ct-body-src {N} {z} {z*}
    PairOwes.end→       (ct-owes N) {c} = ct-end→ {N} {c}
    PairOwes.end←       (ct-owes N) {c*} = ct-end← {N} {c*}
    PairOwes.rows-after (ct-owes N) {k} {e} = ct-rows-after {N} {k} {e}
    PairOwes.env-p      (ct-owes N) = λ ()

    ct-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (P N)) (Late′ N)) (φ′ N) (OwnPut (TR (P N)) (Put′ N)) (ct-bd N) (ct-bd* N)
    ct-bcorr N = Sub.restrict
      (λ { (e , x , un , nl) → inj₁ (e , ct-conn→ x , un , nl) })
      (λ { ((e , x) , pl) → inj₁ ((e , ct-conn→ x) , pl) })
      (CP.IC.forget N (CX.PairX.conn-corrX N (SrcX N) (ct-src-bcorr N) (CP.SrcCut N) (ct-body-bcorr N) (λ _ _ → ⊤) (λ x → x) (λ _ → tt) (λ _ _ _ _ → tt) tt (ct-owes N)
        (λ {b} {g} {y} {e} → ct-gap-src {N} {b} {g} {y} {e})
        (λ {b} {g} {y} {e} → ct-gap-src* {N} {b} {g} {y} {e})
        (λ {b} {q} {y} {e} → ct-held-src {N} {b} {q} {y} {e})
        (λ {b} {q} {y} {e} → ct-held-src* {N} {b} {q} {y} {e})
        (λ {b} {q} {y} {e} → ct-held-body {N} {b} {q} {y} {e})
        (λ {z} {z*} → ct-body-src-put {N} {z} {z*})
        (λ {z} {z*} → ct-body-src-put← {N} {z} {z*})))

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
      ; Bd = ct-bd ; Bd* = ct-bd* ; bounded = ct-bounded ; bounded* = ct-bounded* ; bcorr = ct-bcorr ; across = across-of ct-bcorr ct-stable ; steady = steady-of ct-stable }

  -- The body's subscriptions cut every hot alike: the source's by
  -- `conn-cut`, the rest as the connect's did.
  al′ : ∀ {Sp} (Rs : Src Sp) → Aligned (maps env) ρ Sp p p* → LinkedOn (maps env) ρ Sp p p* → Aligned (Ψ′ Rs) ρ′ Sp (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  al′ Rs al lk (here refl) N = conn-cut Rs al lk N
  al′ Rs al lk (there j)   N = aligned-⊕ {Ψ = maps env} {ρ = ρ} al (ix 0) (ix 0) (λ ()) j N
