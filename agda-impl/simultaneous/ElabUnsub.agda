-- AN ELABORATED PROGRAM TELLS NO SUBSCRIBE where none of the hots it
-- reads does (`ev-unsub`): only `wrapped`, above every elaboration, mints
-- `subscribed`.  Every former passes on only what its children and hots
-- told, or sends values and routes of its own; the flatMap's scan passes
-- on a subscribe only where its input carries one, and no branch it reads
-- does.  Proved for each approximant (`us-ᵃ`) and for the meaning
-- (`us-⟦⟧`), whose one limit, a `defer`, holds what some approximant holds.
module simultaneous.ElabUnsub where

open import Data.Bool using (Bool; true; false; if_then_else_)
import Data.List as L
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (lookup) renaming (_∷_ to _∷ᴬ_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; trans; cong)

open import Tree using (Obs; Later; mergeᶠ; switchᶠ; exhaustᶠ; cold; empty; of; map; scan; takeWhile; flatMap;
  connect; connected; defer)
open import denotation.Position using (Pos; root; _≟ᵖ_; _⊕_; ix)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; out; Den; hot; Proper; DenEnv; enter; module Op; module DeferT; approx; ⟦_⟧; from)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; subscribed; valuesOf)
open import simultaneous.SObs using (lone; ext; flat; val; cdone; tick; Part; lanePart; burstPart; outerB; laneB; closeB;
  module Elaborate)
open import simultaneous.DenRows using (conn-out; merge-out; hot-out; map-out′; scan-out; take-row; of-mem; each-one)
open import simultaneous.ElabUndone using (module Sent; tell-back; ann-p⟦⟧; ann-pᵃ)
open import simultaneous.HeldComb using (ev)
open import simultaneous.RealView using (module View; join-out)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; E; AIE; Routes; elab; srcLane; laneSrc; annotate; undone;
  joinStep; reader; laneStep; laneˢ; shareˢ; framed; piece; counted; closer; closing; opening; branch; combined; react; Out; Input;
  going; fed; blockˢ; flatMapˢ; each; marked; passes; render; mapIE; scanIE; concatˢ)

------------------------------------------------------------------------
-- No subscribe

-- An emit that is no subscribe.
NoSub : ∀ {X} → IE X → Set
NoSub y = ∀ {n} → y ≡ instEmit (mark subscribed) n → ⊥

-- A program that never tells a subscribe.
Unsub : ∀ {X} → Den (IE X) → Set
Unsub d = ∀ p {k n} → enter d p k (out (instEmit (mark subscribed) n)) → ⊥

AUnsub : ∀ {X} → Den (AIE X) → Set
AUnsub d = ∀ p {k r n} → enter d p k (out (r , just (instEmit (mark subscribed) n))) → ⊥

-- No hot a program reads tells a subscribe.
EnvS : ∀ {Γ Δ} → (∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → DenEnv Δ → Set₁
EnvS {Γ} ρ env = ∀ {X} (i : X ∈ Γ) → AUnsub (lookup env (ρ (∈-map⁺ AIE i)))

-- Each row of `d` satisfies `P`.
Every : ∀ {X} → (X → Set) → Den X → Set
Every P d = ∀ p {k y} → enter d p k (out y) → P y

no-sub : ∀ {X} {d : Den (IE X)} → Unsub d → Every NoSub d
no-sub u p x refl = u p x

yes-sub : ∀ {X} {d : Den (IE X)} → Every NoSub d → Unsub d
yes-sub u p x = u p x refl

-- AN ANNOTATED SOURCE, READ HOT, TELLS NO SUBSCRIBE where the source
-- tells none: its marks are the source's (`ann-p⟦⟧`, `ann-pᵃ`).
ann-unsub : ∀ m {Θ X} (src : Obs Timeline Θ (IE X)) (env : DenEnv Θ) → Unsub (ev m src env)
          → ∀ q → AUnsub (hot (Proper (enter (ev m (annotate src) env) q)))
ann-unsub nothing src env u q p r =
  let (_ , (x , _) , _) = hot-out {t = Proper (enter (⟦ annotate src ⟧ env) q)} r
  in ann-p⟦⟧ NoSub src env (no-sub {d = ⟦ src ⟧ env} u) q x refl
ann-unsub (just n) src env u q p r =
  let (_ , (x , _) , _) = hot-out {t = Proper (enter (approx n (annotate src) env) q)} r
  in ann-pᵃ n NoSub src env (no-sub {d = approx n src env} u) q x refl

env-s : ∀ {Γ Δ A} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {h : Den (AIE A)}
      → AUnsub h → EnvS ρ env → EnvS {A ∷ Γ} (ext ρ) (h ∷ᴬ env)
env-s uh es (here refl) = uh
env-s uh es (there i)   = es i

-- Sending no subscribe.
module S {B : Set} = Sent {B} NoSub (λ _ ()) (λ _ ()) (λ _ ()) (λ _ _ ()) (λ _ ())

-- A flatMap scan's input carrying no subscribe.
NoSubIn : ∀ {B} → Maybe (Input B) → Set
NoSubIn {B} inp = ∀ br n → inp ≡ just (inj₁ (br , instEmit {A = B} (mark subscribed) n)) → ⊥

nsi-s : ∀ {B} {inp : Maybe (Input B)} → NoSubIn inp → ∀ {br m n} → inp ≡ just (inj₁ (br , instEmit (mark m) n)) → m ≡ subscribed
      → NoSub {B} (instEmit (mark m) n)
nsi-s h eq refl refl = h _ _ eq

------------------------------------------------------------------------
-- Emits

mapIE-ns : ∀ {A B} (f : A → B) {x} → NoSub x → NoSub (mapIE f x)
mapIE-ns f {instEmit (value _) _} _ ()
mapIE-ns f {instEmit (mark _) _}  h refl = h refl

scanIE-ns : ∀ {A B} (f : B → A → B) (st : B × IE B) {x} → NoSub x → NoSub (proj₂ (scanIE f st x))
scanIE-ns f (b , _) {instEmit (value _) _} _ ()
scanIE-ns f (b , _) {instEmit (mark _) _}  h refl = h refl

tell-ns : ∀ {A} (st : Routes × IE A) {a} → NoSub a → NoSub (proj₂ (laneStep st a))
tell-ns (r , _) {a} h eq = h (tell-back r a eq tt)

opening-ns : ∀ {A B} {x : IE A} → NoSub x → NoSub {B} (opening x)
opening-ns {x = instEmit (value _) _} _ ()
opening-ns {x = instEmit (mark _) _}  h refl = h refl

closing-s : ∀ {A B} (x : IE A) {n} → instEmit (mark subscribed) n ∈ closing {A} {B} x → ⊥
closing-s (instEmit (value _) _) (here ())
closing-s (instEmit (value _) _) (there ())
closing-s (instEmit (mark _) _) ()

vals-s : ∀ {A} (xs : List A) {n} → instEmit (mark subscribed) n ∈ L.map (λ x → instEmit (value x) root) xs → ⊥
vals-s xs i with ∈-map⁻ _ i
... | _ , _ , ()

wrap-ns : ∀ {B} {b} {e : IE B} → NoSub e → NoSubIn {B} (just (inj₁ (b , e)))
wrap-ns h _ _ refl = h refl

inj₂-ns : ∀ {B} {x} → ⊤ → NoSubIn {B} (just (inj₂ x))
inj₂-ns _ _ _ ()

nothing-ns : ∀ {B} → NoSubIn {B} nothing
nothing-ns _ _ ()

------------------------------------------------------------------------
-- One layer

via-r : ∀ {X} {P : X → Set} {d d′ : Den X} → d ≡ d′ → Every P d′ → Every P d
via-r refl u = u

any-r : ∀ {X} (d : Den X) → Every (λ _ → ⊤) d
any-r d p r = tt

hot-p : ∀ {X} {P : X → Set} (d : Den X) {q} → Every P d → Every P (hot (Proper (enter d q)))
hot-p d u z r = let (_ , (x , _) , _) = hot-out {t = Proper (enter d _)} r in u _ x

conn-p : ∀ {A B} {P : B → Set} (ds : Den A) (F : Den A → Den B) → (∀ q → Every P (F (hot (Proper (enter ds q))))) → Every P (Op.connect ds F)
conn-p ds F h p r = h (p ⊕ (ix 1 ∷ [])) (p ⊕ (ix 0 ∷ [])) (conn-out ds F p r)

map-p : ∀ {A B} {P : B → Set} {Q : A → Set} (g : A → B) (d : Den A) → (∀ {x} → Q x → P (g x)) → Every Q d → Every P (Op.map g d)
map-p g d gp u p r with map-out′ g d p r
... | _ , sx , refl = gp (u p sx)

mscan-p : ∀ {A C Y} {P : Y → Set} {Q : A → Set} (g : C × Y → A → C × Y) (z : C × Y) (d : Den A)
        → (∀ st {a} → Q a → P (proj₂ (g st a))) → Every Q d → Every P (Op.map proj₂ (Op.scan g z d))
mscan-p g z d gp u p r with map-out′ proj₂ (Op.scan g z d) p r
... | _ , sx , refl with scan-out g z d p sx
...   | st , _ , da , refl = gp st (u p da)

take-p : ∀ {A} {P : A → Set} i (keep : A → Bool) (d : Den A) → Every P d → Every P (Op.takeWhile i keep d)
take-p i keep d u p r = let (_ , sx) = take-row i keep d p r in u p sx

-- A flatMap's row is one of its lanes'.
private
  jn : ∀ op {A B} (F : A → Den B) (d : Den A) p {k e} → enter (Op.flatMap op F d) p k e → View.Join F (enter d p) op k e
  jn (mergeᶠ nothing)  F d p r = proj₁ r
  jn (mergeᶠ (just _)) F d p r = proj₁ r
  jn switchᶠ           F d p r = proj₁ r
  jn exhaustᶠ          F d p r = proj₁ r

  lane-row : ∀ op {A B} (F : A → Den B) (o : EmissionSet A) {q a k e} → View.Lane F o op q a k e → Σ Pos λ s → enter (F a) s k e
  lane-row (mergeᶠ nothing)  F o (r , _)             = _ , r
  lane-row (mergeᶠ (just _)) F o (_ , s , _ , r , _) = s , r
  lane-row switchᶠ           F o (r , _)             = _ , r
  lane-row exhaustᶠ          F o (r , _)             = _ , r

flat-p : ∀ op {A B} {P : B → Set} (F : A → Den B) (d : Den A) → (∀ x → Every P (F x)) → Every P (Op.flatMap op F d)
flat-p op F d u p r with join-out op F (enter d p) (jn op F d p r)
... | _ , a , _ , _ , l , _ = let (s , ls) = lane-row op F (enter d p) l in u a s ls

------------------------------------------------------------------------
-- Read as the meaning or an approximant

ev-map : ∀ m {Γ A B} (f : A → B) (s : Obs Timeline Γ A) (env : DenEnv Γ) → ev m (map f s) env ≡ Op.map f (ev m s env)
ev-map nothing  f s env = refl
ev-map (just _) f s env = refl

ev-mscan : ∀ m {Γ A C Y} (g : C × Y → A → C × Y) (z : C × Y) (s : Obs Timeline Γ A) (env : DenEnv Γ)
         → ev m (map proj₂ (scan g z s)) env ≡ Op.map proj₂ (Op.scan g z (ev m s env))
ev-mscan nothing  g z s env = refl
ev-mscan (just _) g z s env = refl

ev-take : ∀ m {Γ A} i (keep : A → Bool) (s : Obs Timeline Γ A) (env : DenEnv Γ) → ev m (takeWhile i keep s) env ≡ Op.takeWhile i keep (ev m s env)
ev-take nothing  i keep s env = refl
ev-take (just _) i keep s env = refl

ev-flat : ∀ m {Γ A B} op (g : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (env : DenEnv Γ)
        → ev m (flatMap op g s) env ≡ Op.flatMap op (λ a → ev m (g a) env) (ev m s env)
ev-flat nothing  op g s env = refl
ev-flat (just _) op g s env = refl

ev-conn : ∀ m {Γ A B} (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) (env : DenEnv Γ)
        → ev m (connect s b) env ≡ Op.connect (ev m s env) (λ h → ev m b (h ∷ᴬ env))
ev-conn nothing  s b env = refl
ev-conn (just _) s b env = refl

ev-cd : ∀ m {Γ A} (i : A ∈ Γ) (env : DenEnv Γ) → ev m (connected i) env ≡ lookup env i
ev-cd nothing  i env = refl
ev-cd (just _) i env = refl

ev-reader : ∀ m {Γ X} (i : AIE X ∈ Γ) (env : DenEnv Γ)
          → ev m (reader (connected i)) env
          ≡ Op.flatMap (mergeᶠ nothing) (λ x → Op.flatMap (mergeᶠ nothing) (λ b → Op.of (if b then proj₁ (proj₂ x) else proj₂ (proj₂ x))) (Op.of (true ∷ false ∷ [])))
              (Op.scan joinStep (true , ([] , [])) (lookup env i))
ev-reader nothing  i env = refl
ev-reader (just _) i env = refl

ev-comb : ∀ m {Γ A C Y} (g : C × List Y → A → C × List Y) (z : C × List Y) (s : Obs Timeline Γ A) (env : DenEnv Γ)
        → ev m (flatMap (mergeᶠ nothing) (λ x → of (proj₂ x)) (scan g z s)) env ≡ Op.flatMap (mergeᶠ nothing) (λ x → Op.of (proj₂ x)) (Op.scan g z (ev m s env))
ev-comb nothing  g z s env = refl
ev-comb (just _) g z s env = refl

of-r : ∀ m {Γ X} {P : X → Set} (xs : List X) (env : DenEnv Γ) → (∀ {y} → y ∈ xs → P y) → Every P (ev m (of xs) env)
of-r nothing  xs env h p (r , _) = h (of-mem p 0 xs r)
of-r (just _) xs env h p (r , _) = h (of-mem p 0 xs r)

of-ns : ∀ m {Γ X} (xs : List (IE X)) (env : DenEnv Γ) → (∀ {n} → instEmit (mark subscribed) n ∈ xs → ⊥) → Every NoSub (ev m (of xs) env)
of-ns m xs env h = of-r m xs env λ i {_} eq → h (subst (_∈ xs) eq i)

empty-r : ∀ m {Γ X} {P : X → Set} (env : DenEnv Γ) → Every P (ev m empty env)
empty-r nothing  env p (() , _)
empty-r (just _) env p (() , _)

-- The layers above, read as the meaning or an approximant.
map-e : ∀ m {Γ A B} {P : B → Set} {Q : A → Set} (g : A → B) (s : Obs Timeline Γ A) (env : DenEnv Γ)
      → (∀ {x} → Q x → P (g x)) → Every Q (ev m s env) → Every P (ev m (map g s) env)
map-e m g s env gp u = via-r (ev-map m g s env) (map-p g (ev m s env) gp u)

mscan-e : ∀ m {Γ A C Y} {P : Y → Set} {Q : A → Set} (g : C × Y → A → C × Y) (z : C × Y) (s : Obs Timeline Γ A) (env : DenEnv Γ)
        → (∀ st {a} → Q a → P (proj₂ (g st a))) → Every Q (ev m s env) → Every P (ev m (map proj₂ (scan g z s)) env)
mscan-e m g z s env gp u = via-r (ev-mscan m g z s env) (mscan-p g z (ev m s env) gp u)

take-e : ∀ m {Γ A} {P : A → Set} i (keep : A → Bool) (s : Obs Timeline Γ A) (env : DenEnv Γ) → Every P (ev m s env) → Every P (ev m (takeWhile i keep s) env)
take-e m i keep s env u = via-r (ev-take m i keep s env) (take-p i keep (ev m s env) u)

flat-e : ∀ m {Γ A B} {P : B → Set} op (g : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (env : DenEnv Γ)
       → (∀ x → Every P (ev m (g x) env)) → Every P (ev m (flatMap op g s) env)
flat-e m op g s env u = via-r (ev-flat m op g s env) (flat-p op (λ a → ev m (g a) env) (ev m s env) u)

cd-e : ∀ m {Γ A} {P : A → Set} (i : A ∈ Γ) (env : DenEnv Γ) → Every P (lookup env i) → Every P (ev m (connected i) env)
cd-e m i env u = via-r (ev-cd m i env) u

conn-r : ∀ m {Γ X Y} (s : Obs Timeline Γ (IE X)) (b : Obs Timeline (IE X ∷ Γ) (IE Y)) (env : DenEnv Γ)
       → Every NoSub (ev m s env) → (∀ h → Every NoSub h → Every NoSub (ev m b (h ∷ᴬ env))) → Every NoSub (ev m (connect s b) env)
conn-r m s b env us ub = via-r (ev-conn m s b env) (conn-p (ev m s env) (λ h → ev m b (h ∷ᴬ env)) λ q → ub _ (hot-p (ev m s env) us))

cat-r : ∀ m {Γ X} {P : X → Set} (s t : Obs Timeline Γ X) (env : DenEnv Γ) → Every P (ev m s env) → Every P (ev m t env) → Every P (ev m (concatˢ s t) env)
cat-r m s t env us ut = flat-e m (mergeᶠ (just 1)) (λ b → if b then s else t) (of (true ∷ false ∷ [])) env λ { true → us ; false → ut }

------------------------------------------------------------------------
-- The flatMap's parts

block-r : ∀ m {Γ B} (env : DenEnv (⊤ ∷ Γ)) → Every NoSub (ev m (blockˢ {Γ} {IE B}) env)
block-r m env = flat-e m (mergeᶠ nothing) _ _ env λ x → of-r m [] env λ ()

-- A shared child: its concat's lanes, read hot by the body.
share-r : ∀ m {Γ X Y} (K : Bool → Obs Timeline (⊤ ∷ Γ) (IE X)) (b : Obs Timeline (IE X ∷ ⊤ ∷ Γ) (IE Y)) (env : DenEnv Γ)
        → (∀ c (h : Den ⊤) → Every NoSub (ev m (K c) (h ∷ᴬ env))) → (∀ h (h₁ : Den ⊤) → Every NoSub h → Every NoSub (ev m b (h ∷ᴬ h₁ ∷ᴬ env)))
        → Every NoSub (ev m (shareˢ K b) env)
share-r m K b env uK ub = via-r (ev-conn m empty B env) (conn-p (ev m empty env) (λ h → ev m B (h ∷ᴬ env)) λ q →
  conn-r m C b (_ ∷ᴬ env) (flat-e m (mergeᶠ (just 1)) K _ _ λ c → uK c _) λ h u → ub h _ u)
  where
    C = flatMap (mergeᶠ (just 1)) K (of (true ∷ false ∷ []))
    B = connect C b

closer-r : ∀ m {Δ A B} (env : DenEnv (IE A ∷ Δ)) → Every NoSub (ev m (closer {Δ} {A} {B}) env)
closer-r m env = cat-r m _ _ env
  (flat-e m (mergeᶠ nothing) _ _ env λ x → of-ns m _ env (closing-s x))
  (of-ns m _ env λ { (here ()) ; (there ()) })

piece-r : ∀ m (k : Part) (i : ℕ) {Θ B} (h : Den (IE B)) (env : DenEnv Θ) → Every NoSub h → Every NoSub (ev m (piece k i) (h ∷ᴬ env))
piece-r m lanePart  zero                h env u = of-ns m _ _ λ { (here ()) ; (there ()) }
piece-r m burstPart zero                h env u = of-ns m _ _ λ { (here ()) ; (there ()) }
piece-r m lanePart  (suc zero)          h env u = cd-e m (here refl) (h ∷ᴬ env) u
piece-r m burstPart (suc zero)          h env u = cd-e m (here refl) (h ∷ᴬ env) u
piece-r m lanePart  (suc (suc zero))    h env u = of-ns m _ _ λ { (here ()) ; (there ()) }
piece-r m burstPart (suc (suc zero))    h env u = empty-r m _
piece-r m lanePart  (suc (suc (suc _))) h env u = empty-r m _
piece-r m burstPart (suc (suc (suc _))) h env u = empty-r m _

framed-r : ∀ m (k : Part) {Θ B} (h : Den (IE B)) (env : DenEnv Θ) → Every NoSub h → Every NoSub (ev m (framed k) (h ∷ᴬ env))
framed-r m k h env u = flat-e m (mergeᶠ (just 1)) (piece k) _ (h ∷ᴬ env) λ i → piece-r m k i h env u

counted-r : ∀ m {Θ B} (s : Obs Timeline Θ (IE B)) (env : DenEnv Θ) → Every NoSub (ev m s env) → Every NoSub (ev m (counted s) env)
counted-r m s env u = mscan-e m laneStep _ s env (λ st → tell-ns st) u

-- A lane: its part's shared child, framed.
lanes-r : ∀ m {Θ B} (x : Part → Bool → Obs Timeline (⊤ ∷ Θ) (IE B)) (env : DenEnv Θ)
        → (∀ k c (h : Den ⊤) → Every NoSub (ev m (x k c) (h ∷ᴬ env))) → Every NoSub (ev m (laneˢ x) env)
lanes-r m x env ux = take-e m true undone _ env (flat-e m (mergeᶠ nothing) _ _ env λ k →
  share-r m (x k) (counted (framed k)) env (ux k) λ h h₁ u → counted-r m (framed k) _ (framed-r m k h _ u))

src-r : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ)
      → (∀ (h : Den ⊤) → Every NoSub (ev m (elab (λ i → there (ρ i)) s) (h ∷ᴬ env))) → ∀ c h → Every NoSub (ev m (srcLane ρ s c) (h ∷ᴬ env))
src-r m ρ s env ih true  h = block-r m (h ∷ᴬ env)
src-r m ρ s env ih false h = ih h

lsrc-r : ∀ m {Γ Θ B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ ⊤ ∷ Θ) (o : Obs Timeline Γ B) (env : DenEnv Θ)
       → (∀ (h : Den ⊤) → Every NoSub (ev m (elab ρ o) (h ∷ᴬ env))) → ∀ k c h → Every NoSub (ev m (laneSrc ρ o k c) (h ∷ᴬ env))
lsrc-r m ρ o env ih k         true  h = block-r m (h ∷ᴬ env)
lsrc-r m ρ o env ih lanePart  false h = ih h
lsrc-r m ρ o env ih burstPart false h = empty-r m _

-- THE SCAN TELLS NO SUBSCRIBE where its input carries none.
react-r : ∀ {B} op (z : Out B) (d : Den (Maybe (Input B))) → Every NoSubIn d
        → Every NoSub (Op.flatMap (mergeᶠ nothing) (λ x → Op.of (proj₂ x)) (Op.scan (react op) z d))
react-r op z d u p r with each-one proj₂ (Op.scan (react op) z d) p r
... | _ , x , dx , yi with scan-out (react op) z d p dx
...   | st , inp , di , eq = S.react-sends op st inp (nsi-s (u p di)) (subst (λ w → _ ∈ proj₂ w) eq yi)

-- No branch the scan reads tells a subscribe, nor does its tracker.
in-r : ∀ m {Δ A B} (tk : E (IE B ∷ IE B ∷ IE A ∷ Δ) (ℕ × Routes)) (h₄ h₃ : Den (IE B)) (h₂ : Den (IE A)) (env : DenEnv Δ)
     → Every NoSub h₄ → Every NoSub h₃ → Every NoSub h₂
     → Every NoSubIn (ev m (takeWhile false going (flatMap (mergeᶠ nothing) (fed tk) (of (true ∷ false ∷ [])))) (h₄ ∷ᴬ h₃ ∷ᴬ h₂ ∷ᴬ env))
in-r m tk h₄ h₃ h₂ env u₄ u₃ u₂ = take-e m false going _ e (flat-e m (mergeᶠ nothing) (fed tk) _ e λ
    { true  → map-e m _ tk e inj₂-ns (any-r (ev m tk e))
    ; false → cat-r m _ _ e
        (flat-e m (mergeᶠ nothing) _ _ e λ b → map-e m _ (branch b) e wrap-ns (br b))
        (of-r m (nothing ∷ []) e λ { (here refl) → nothing-ns ; (there ()) }) })
  where
    e = h₄ ∷ᴬ h₃ ∷ᴬ h₂ ∷ᴬ env
    br : ∀ b → Every NoSub (ev m (branch b) e)
    br outerB = map-e m opening _ e opening-ns (cd-e m (there (there (here refl))) e u₂)
    br laneB  = cd-e m (here refl) e u₄
    br closeB = cd-e m (there (here refl)) e u₃

comb-r : ∀ m {Δ A B} op (tk : E (IE B ∷ IE B ∷ IE A ∷ Δ) (ℕ × Routes)) (h₄ h₃ : Den (IE B)) (h₂ : Den (IE A)) (env : DenEnv Δ)
       → Every NoSub h₄ → Every NoSub h₃ → Every NoSub h₂ → Every NoSub (ev m (combined op tk) (h₄ ∷ᴬ h₃ ∷ᴬ h₂ ∷ᴬ env))
comb-r m op tk h₄ h₃ h₂ env u₄ u₃ u₂ =
  via-r (ev-comb m (react op) z₀ D e) (react-r op z₀ (ev m D e) (in-r m tk h₄ h₃ h₂ env u₄ u₃ u₂))
  where
    e  = h₄ ∷ᴬ h₃ ∷ᴬ h₂ ∷ᴬ env
    z₀ = flat root 0 0 false false false 0 0 0 0 [] , []
    D  = takeWhile false going (flatMap (mergeᶠ nothing) (fed tk) (of (true ∷ false ∷ [])))

------------------------------------------------------------------------
-- The formers

cold-r : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (c : Timeline A) (env : DenEnv Δ) → Every NoSub (ev m (elab {Γ} ρ (cold c)) env)
cold-r m ρ c env = flat-e m (mergeᶠ nothing) render _ env rd
  where
    rd : ∀ x → Every NoSub (ev m (render x) env)
    rd (false , val a) = of-ns m _ env λ { (here ()) ; (there ()) }
    rd (true , val a)  = flat-e m (mergeᶠ nothing) _ _ env λ n →
      of-ns m _ env λ { (here ()) ; (there (here ())) ; (there (there (here ()))) ; (there (there (there ()))) }
    rd (true , cdone)  = map-e m _ (cold (fresh (λ p → p))) env (λ {_} _ ()) (any-r (ev m (cold (fresh (λ p → p))) env))
    rd (false , cdone) = empty-r m env
    rd (false , tick)  = empty-r m env
    rd (true , tick)   = empty-r m env

cd-r : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (i : A ∈ Γ) (env : DenEnv Δ) → EnvS ρ env → Every NoSub (ev m (elab ρ (connected i)) env)
cd-r m ρ i env es = via-r (ev-reader m (ρ (∈-map⁺ AIE i)) env) (rd (lookup env (ρ (∈-map⁺ AIE i))) (es i))
  where
    rd : ∀ {X} (d : Den (AIE X)) → AUnsub d
       → Every NoSub (Op.flatMap (mergeᶠ nothing) (λ x → Op.flatMap (mergeᶠ nothing) (λ b → Op.of (if b then proj₁ (proj₂ x) else proj₂ (proj₂ x)))
                       (Op.of (true ∷ false ∷ []))) (Op.scan joinStep (true , ([] , [])) d))
    rd d u p r with merge-out (λ x → Op.flatMap (mergeᶠ nothing) (λ b → Op.of (if b then proj₁ (proj₂ x) else proj₂ (proj₂ x))) (Op.of (true ∷ false ∷ [])))
                              (Op.scan joinStep (true , ([] , [])) d) p r
    ... | _ , x , dx , l₁ , _ with merge-out (λ b → Op.of (if b then proj₁ (proj₂ x) else proj₂ (proj₂ x))) (Op.of (true ∷ false ∷ [])) _ l₁
    ...   | _ , b , _ , (l₂ , _) , _ with scan-out joinStep (true , ([] , [])) d p dx
    ...     | st , a , da , refl with S.join-u st a b (of-mem _ 0 _ l₂)
    ...       | inj₁ ns = ns
    ...       | inj₂ e  = λ eq → u p (subst (λ w → enter d p _ (out (proj₁ a , w))) (trans e (cong just eq)) da)

conn-ev : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) (env : DenEnv Δ) → EnvS ρ env
        → Every NoSub (ev m (elab ρ s) env) → (∀ e → EnvS (ext ρ) e → Every NoSub (ev m (elab (ext ρ) b) e))
        → Every NoSub (ev m (elab ρ (connect s b)) env)
conn-ev m ρ s b env es us ub = via-r (ev-conn m (annotate (elab ρ s)) (elab (ext ρ) b) env)
  (conn-p (ev m (annotate (elab ρ s)) env) (λ h → ev m (elab (ext ρ) b) (h ∷ᴬ env)) λ q → ub (hot (Proper (enter (ev m (annotate (elab ρ s)) env) q)) ∷ᴬ env) (env-s (ann-unsub m (elab ρ s) env (yes-sub {d = ev m (elab ρ s) env} us) q) es))

flat-ev : ∀ m {Δ A B} op (tk : E (IE B ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ) (ℕ × Routes)) (g : A → Part → Bool → E (⊤ ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ) (IE B))
          (K : Bool → E (⊤ ∷ Δ) (IE A)) (env : DenEnv Δ)
        → (∀ c (h : Den ⊤) → Every NoSub (ev m (K c) (h ∷ᴬ env)))
        → (∀ a k c (h : Den ⊤) (h₃ : Den (IE B)) (h₂ : Den (IE A)) (h₁ : Den ⊤) → Every NoSub (ev m (g a k c) (h ∷ᴬ h₃ ∷ᴬ h₂ ∷ᴬ h₁ ∷ᴬ env)))
        → Every NoSub (ev m (flatMapˢ op tk g K) env)
flat-ev m {Δ} {A} {B} op tk g K env ihK ihg =
  share-r m K (connect closer M) env ihK λ h₂ h₁ u₂ →
    conn-r m closer M (h₂ ∷ᴬ h₁ ∷ᴬ env) (closer-r m (h₂ ∷ᴬ h₁ ∷ᴬ env)) λ h₃ u₃ →
      conn-r m F (combined op tk) (h₃ ∷ᴬ h₂ ∷ᴬ h₁ ∷ᴬ env)
        (flat-e m op (λ a → laneˢ (g a)) V (h₃ ∷ᴬ h₂ ∷ᴬ h₁ ∷ᴬ env) λ a →
          lanes-r m (g a) (h₃ ∷ᴬ h₂ ∷ᴬ h₁ ∷ᴬ env) λ k c h → ihg a k c h h₃ h₂ h₁)
        λ h₄ u₄ → comb-r m op tk h₄ h₃ h₂ (h₁ ∷ᴬ env) u₄ u₃ u₂
  where
    V : E (IE B ∷ IE A ∷ ⊤ ∷ Δ) A
    V = each valuesOf (connected (there (here refl)))
    F : E (IE B ∷ IE A ∷ ⊤ ∷ Δ) (IE B)
    F = flatMap op (λ a → laneˢ (g a)) V
    M : E (IE B ∷ IE A ∷ ⊤ ∷ Δ) (IE B)
    M = connect F (combined op tk)

------------------------------------------------------------------------
-- The elaboration

-- The sweep is stated at an abstract `m`, pinned by an equation that only
-- `defer` opens: at a concrete `m` the approximant unfolds the whole
-- elaborated program on every conversion that meets it.
us-ᵃ : ∀ n m → m ≡ just n → ∀ {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (o : Obs Timeline Γ A) (env : DenEnv Δ) → EnvS ρ env
     → Every NoSub (ev m (elab ρ o) env)
us-ᵃ n m eq ρ (cold c)             env es = cold-r m ρ c env
us-ᵃ n m eq ρ empty                env es = empty-r m env
us-ᵃ n m eq ρ (of xs)              env es = of-ns m (L.map (λ x → instEmit (value x) root) xs) env (vals-s xs)
us-ᵃ n m eq ρ (map f s)            env es = map-e m (mapIE f) (elab ρ s) env (mapIE-ns f) (us-ᵃ n m eq ρ s env es)
us-ᵃ n m eq ρ (scan f z s)         env es = mscan-e m (scanIE f) (z , marked begin) (elab ρ s) env (scanIE-ns f) (us-ᵃ n m eq ρ s env es)
us-ᵃ n m eq ρ (takeWhile i keep s) env es = take-e m i (passes keep) (elab ρ s) env (us-ᵃ n m eq ρ s env es)
us-ᵃ n m eq ρ (flatMap op f s)     env es =
  flat-ev m op _ _ _ env (src-r m ρ s env λ h → us-ᵃ n m eq (λ i → there (ρ i)) s (h ∷ᴬ env) es)
    λ a k c h h₃ h₂ h₁ → lsrc-r m (λ i → there (there (there (there (ρ i))))) (f a) (h₃ ∷ᴬ h₂ ∷ᴬ h₁ ∷ᴬ env)
      (λ h′ → us-ᵃ n m eq (λ i → there (there (there (there (ρ i))))) (f a) (h′ ∷ᴬ h₃ ∷ᴬ h₂ ∷ᴬ h₁ ∷ᴬ env) es) k c h
us-ᵃ n m eq ρ (connect s b)        env es = conn-ev m ρ s b env es (us-ᵃ n m eq ρ s env es) (λ e′ es′ → us-ᵃ n m eq (ext ρ) b e′ es′)
us-ᵃ n m eq ρ (connected i)        env es = cd-r m ρ i env es
us-ᵃ zero    _ refl ρ (defer l) env es p (() , _)
us-ᵃ (suc n) _ refl ρ (defer l) env es p (DeferT.body r , _) = us-ᵃ n (just n) refl ρ (Later.force l) env es _ r

us-⟦⟧ : ∀ m → m ≡ nothing → ∀ {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (o : Obs Timeline Γ A) (env : DenEnv Δ) → EnvS ρ env
      → Every NoSub (ev m (elab ρ o) env)
us-⟦⟧ m eq ρ (cold c)             env es = cold-r m ρ c env
us-⟦⟧ m eq ρ empty                env es = empty-r m env
us-⟦⟧ m eq ρ (of xs)              env es = of-ns m (L.map (λ x → instEmit (value x) root) xs) env (vals-s xs)
us-⟦⟧ m eq ρ (map f s)            env es = map-e m (mapIE f) (elab ρ s) env (mapIE-ns f) (us-⟦⟧ m eq ρ s env es)
us-⟦⟧ m eq ρ (scan f z s)         env es = mscan-e m (scanIE f) (z , marked begin) (elab ρ s) env (scanIE-ns f) (us-⟦⟧ m eq ρ s env es)
us-⟦⟧ m eq ρ (takeWhile i keep s) env es = take-e m i (passes keep) (elab ρ s) env (us-⟦⟧ m eq ρ s env es)
us-⟦⟧ m eq ρ (flatMap op f s)     env es =
  flat-ev m op _ _ _ env (src-r m ρ s env λ h → us-⟦⟧ m eq (λ i → there (ρ i)) s (h ∷ᴬ env) es)
    λ a k c h h₃ h₂ h₁ → lsrc-r m (λ i → there (there (there (there (ρ i))))) (f a) (h₃ ∷ᴬ h₂ ∷ᴬ h₁ ∷ᴬ env)
      (λ h′ → us-⟦⟧ m eq (λ i → there (there (there (there (ρ i))))) (f a) (h′ ∷ᴬ h₃ ∷ᴬ h₂ ∷ᴬ h₁ ∷ᴬ env) es) k c h
us-⟦⟧ m eq ρ (connect s b)        env es = conn-ev m ρ s b env es (us-⟦⟧ m eq ρ s env es) (λ e′ es′ → us-⟦⟧ m eq (ext ρ) b e′ es′)
us-⟦⟧ m eq ρ (connected i)        env es = cd-r m ρ i env es
us-⟦⟧ _ refl ρ (defer l) env es p (from N h , _) = us-ᵃ N (just N) refl ρ (defer l) env es p (h N ≤-refl)

-- AN ELABORATED PROGRAM TELLS NO SUBSCRIBE where its binders tell none.
ev-unsub : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (o : Obs Timeline Γ A) (env : DenEnv Δ) → EnvS ρ env
         → Unsub (ev m (elab ρ o) env)
ev-unsub nothing  ρ o env es = yes-sub {d = ⟦ elab ρ o ⟧ env} (us-⟦⟧ nothing refl ρ o env es)
ev-unsub (just n) ρ o env es = yes-sub {d = approx n (elab ρ o) env} (us-ᵃ n (just n) refl ρ o env es)
