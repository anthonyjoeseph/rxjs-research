{-# OPTIONS --safe --guardedness #-}

-- ONE CUT'S TAKES CORRESPOND (`corr-take`): a plain takeWhile and the
-- elaborated one, over two runs corresponding along `φ`, correspond
-- along `φ′`, which is `φ` on the plain run's rows and moves the first
-- failing value's two rows under its image.
--
-- A failure is reflected across the map: a plain row has one before it
-- exactly where its image has one (`fail→`, `fail←`), since every
-- elaborated failing value is shown, so imaged.  A skip put late keeps
-- its place unless put on the elaborated failing value, which the
-- elaborated take drops: it is put on what the take puts under it
-- instead (`Put′`).  Where the elaborated row a plain one leads to fails
-- before it, the plain row is the first failure, and leads its instant
-- through the row put under it.
module simultaneous.TakeCut where

open import Data.Bool using (Bool; T; not)
open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)

open import denotation.Position using (Pos; root; _≟ᵖ_; ix; last; _∙_; _⊕_)
open import denotation.Laws.Worlds using (_⊑_; inside-⊑)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; EmissionSet; Few; _≺_; _≼_; module TakeWhile)
open import denotation.Laws.Modulus using (T-not; ≺-trans; ≺-irrefl; ≺-absurd; ≼-refl; ≺→≼; ≼-trans; ≼-or-≻; ≼-split; ≼-≺-≺; ≺-ext)
open import simultaneous.InstEmit using (valuesOf; value; begin)
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.Readings using (instantOf)
open import denotation.Simultaneity using (between)
open import simultaneous.Attribution using (One; Shown; Live)
open import simultaneous.TableCorr using (Corr; Muted; muted-out)
open import simultaneous.TableKit using (M; m-back; m-val; m-ee)
open import simultaneous.TakeKit using (Run; Lab; lab; snoc-≺; apart; module Take)
open import simultaneous.Horizon using (sub-between)

open Elaborate {C = Timeline} ending using (IE; passes)

inst-⊕ : ∀ x ys → instantOf (x ⊕ ys) ≡ instantOf x
inst-⊕ (_ ∙ _) _ = refl

-- ONE CUT'S TAKES, apart from how their runs correspond.
module TakeCut₀ {A : Set} (incl : Bool) (keep : A → Bool) {s : Pos} {Late : Pos → Set}
  {t : EmissionSet A} {u : EmissionSet (IE A)} (R : Run t) (R* : Run u)
  (fin : ∀ q → Few t q) (fin* : ∀ q → Few u q)
  (dec : ∀ w → Dec (TakeWhile.Failed incl keep t w)) (dec* : ∀ w → Dec (TakeWhile.Failed incl (passes keep) u w))
  (φ′ : Pos → Pos) {Put : Pos → Pos → Set}
  where

  module Tp = Take incl keep
  module Te = Take incl (passes keep)
  module W  = TakeWhile incl keep t
  module W* = TakeWhile incl (passes keep) u
  module O  = Take.One incl keep
    R
  module O* = Take.One incl (passes keep)
    R*

  open W using (Failed)


  TT : EmissionSet A
  TT = W.TakeT

  UU : EmissionSet (IE A)
  UU = W*.TakeT

  fst : O.First
  fst = O.first dec fin

  fst* : O*.First
  fst* = O*.first dec* fin*

  ----------------------------------------------------------------------
  -- Late rows: the child's, which the take keeps where they are

  Late′ : Pos → Set
  Late′ k = Σ (Ev A) (t k) × Late k

  nl-kept : ∀ {k e} → t k e → ¬ Late′ k → ¬ Late k
  nl-kept x nl lt = nl ((_ , x) , lt)

  nl-up : ∀ {k} → ¬ Late k → ¬ Late′ k
  nl-up nl (_ , lt) = nl lt

  -- A row made under a value is not the child's.
  nl-new : ∀ {o a l} → t o (out a) → ¬ Late′ (o ⊕ [ l ])
  nl-new x ((_ , x′) , _) = Run.flat R x x′

  ----------------------------------------------------------------------
  -- Values read across

  vals-passes : ∀ {x a} → valuesOf x ≡ a ∷ [] → passes keep x ≡ keep a
  vals-passes {value b} refl = refl
  vals-passes {begin} ()

  nk* : ∀ {x a} → valuesOf x ≡ a ∷ [] → T (not (keep a)) → T (not (passes keep x))
  nk* rd nk = subst (λ b → T (not b)) (sym (vals-passes rd)) nk

  fail-shown : ∀ {x} → T (not (passes keep x)) → Shown (One valuesOf) (out x)
  fail-shown {value b} _ = b , refl
  fail-shown {begin} ()

  ----------------------------------------------------------------------
  -- Images and placements carried into the takes

  Imaged′ : Pos → Ev A → Set
  Imaged′ k e = Σ (Ev (IE A)) λ e′ → UU (φ′ k) e′ × M e e′

  Homed′ : Pos → Set
  Homed′ k = instantOf k ≡ instantOf s
           ⊎ Σ Pos λ k₀ → Σ (Ev A) λ e₀ → TT k₀ e₀ × Unpinned e₀ × ¬ Late′ k₀ × Imaged′ k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

  Leads′ : Pos → Set
  Leads′ k = ∀ {k′ e′} → TT k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′

  -- A LATE PLACEMENT.  Of a row no failure precedes, the child's, on a row
  -- that is neither past a failure nor one (`stays`), or under the elaborated failing
  -- value it was put on (`moves`).  Of a pin past the failure, whose
  -- connect no failure precedes, the child's, on such a pin (`outlives`).
  data Put′ (k l : Pos) : Set where
    stays    : ∀ {e e′} → t k e → ¬ Failed k → Put k l → u l e′ → ¬ W*.Failed l → (∀ {x} → e′ ≡ out x → T (passes keep x)) → Put′ k l
    moves    : ∀ {e y x} → t k e → ¬ Failed k → Put k y → u y (out x) → T (not (passes keep x)) → ¬ W*.Failed y → l ≡ y ⊕ [ lab incl ] → Put′ k l
    outlives : ∀ {r r*} → t k (pin r) → ¬ Failed r → Failed k → Put k l → u l (pin r*) → ¬ W*.Failed r* → Put′ k l

-- THE TAKE'S CORRESPONDENCE AT ONE CUT, over the structure above.
module TakeCut {A : Set} (incl : Bool) (keep : A → Bool) {s s* : Pos} {φ : Pos → Pos} {Put : Pos → Pos → Set} {Late Hd : Pos → Set}
  {t : EmissionSet A} {u : EmissionSet (IE A)} (C : Corr s s* φ Put Late Hd t u) (R : Run t) (R* : Run u)
  (fin : ∀ q → Few t q) (fin* : ∀ q → Few u q)
  (dec : ∀ w → Dec (TakeWhile.Failed incl keep t w)) (dec* : ∀ w → Dec (TakeWhile.Failed incl (passes keep) u w))
  (φ′ : Pos → Pos) (φ-old : ∀ {k e} → t k e → φ′ k ≡ φ k)
  (φ-new : ∀ {y a l} → t y (out a) → T (not (keep a)) → Lab l → φ′ (y ⊕ [ l ]) ≡ φ y ⊕ [ l ])
  where

  module C  = Corr C

  open TakeCut₀ incl keep {s} {Late} {t} {u} R R* fin fin* dec dec* φ′ {Put} public
  open W using (Failed)


  -- A value is never late.
  nl-out : ∀ {k a} → t k (out a) → ¬ Late k
  nl-out x lt with C.late-put lt x
  ... | () , _

  -- A plain value's image: a value read the same.
  img-out : ∀ {k a} → t k (out a) → Σ (IE A) λ x → u (φ k) (out x) × valuesOf x ≡ a ∷ []
  img-out x with C.row→ x tt
  ... | inj₁ ((e′ , y , m) , _) with proj₁ m tt
  ...   | x′ , refl , rd = x′ , y , rd
  img-out x | inj₂ (() , _)

  -- An elaborated failing value: a plain failing value's image.
  shown-fail : ∀ {l x} → u l (out x) → T (not (passes keep x))
             → Σ Pos λ k → Σ A λ a → l ≡ φ k × t k (out a) × T (not (keep a)) × valuesOf x ≡ a ∷ []
  shown-fail y nk with C.shown← y (fail-shown nk)
  ... | k , e , eq , x , un , _ , m with m-back un m (fail-shown nk)
  ...   | a , refl , rd = k , a , eq , x , subst (λ b → T (not b)) (vals-passes rd) nk , rd

  -- The map is one-to-one on unpinned rows.
  φ-inj : ∀ {k k′ e e′} → t k e → t k′ e′ → Unpinned e → Unpinned e′ → ¬ Late k → ¬ Late k′ → φ k ≡ φ k′ → k ≡ k′
  φ-inj {k} {k′} x x′ un un′ nl nl′ eq with ≼-or-≻ k k′
  ... | inj₂ lt = ⊥-elim (≺-irrefl {φ k′} (subst (φ k′ ≺_) eq (C.mono x′ x un′ un nl′ nl lt)))
  ... | inj₁ le with ≼-split {k} {k′} le
  ...   | inj₁ lt = ⊥-elim (≺-irrefl {φ k′} (subst (_≺ φ k′) eq (C.mono x x′ un un′ nl nl′ lt)))
  ...   | inj₂ e  = e

  ----------------------------------------------------------------------
  -- A failure reflected across the map

  fail→ : ∀ {k e} → t k e → Unpinned e → ¬ Late k → Failed k → W*.Failed (φ k)
  fail→ x un nl (q , a , xq , nk , qk) with img-out xq
  ... | x′ , y , rd = φ q , x′ , y , nk* rd nk , C.mono xq x tt un (nl-out xq) nl qk

  fail← : ∀ {k e} → t k e → Unpinned e → ¬ Late k → W*.Failed (φ k) → Failed k
  fail← {k} x un nl (l , x′ , y , nk , lt) with shown-fail y nk
  ... | k₀ , a , refl , x₀ , nk₀ , _ with ≼-or-≻ k k₀
  ...   | inj₂ k₀k = k₀ , a , x₀ , nk₀ , k₀k
  ...   | inj₁ kk₀ with ≼-split {k} {k₀} kk₀
  ...     | inj₁ lt′ = ⊥-elim (≺-absurd {φ k} {φ k₀} (C.mono x x₀ un tt nl (nl-out x₀) lt′) lt)
  ...     | inj₂ refl = ⊥-elim (≺-irrefl {φ k} lt)

  -- A kept plain row's image holds no failing value.
  img-nofail : ∀ {k e} → t k e → Unpinned e → ¬ Late k → O.NoFail k → O*.NoFail (φ k)
  img-nofail x un nl nf {x′} y with Te.dec-keep x′
  ... | inj₁ p  = p
  ... | inj₂ nk with shown-fail y nk
  ...   | k₀ , a , eq , x₀ , nk₀ , _ with φ-inj x x₀ un tt nl (nl-out x₀) eq
  ...     | refl = ⊥-elim (T-not (nf x₀) nk₀)

  -- A kept plain row lies before every failing value.
  before-fail : ∀ {k e o a} → t k e → ¬ Failed k → O.NoFail k → t o (out a) → T (not (keep a)) → k ≺ o
  before-fail {k} {o = o} {a} x nF nf x₀ nk with ≼-or-≻ k o
  ... | inj₂ ok = ⊥-elim (nF (o , a , x₀ , nk , ok))
  ... | inj₁ ko with ≼-split {k} {o} ko
  ...   | inj₁ lt   = lt
  ...   | inj₂ refl = ⊥-elim (T-not (nf x₀) nk)

  kept-img : ∀ {k e} → t k e → Unpinned e → ¬ Late k → ¬ Failed k → O.NoFail k → C.Imaged k e → Imaged′ k e
  kept-img {k} x un nl nF nf (e′ , y , m) =
    e′ , subst (λ z → UU z e′) (sym (φ-old x)) (O*.keep-row y (λ F → nF (fail← x un nl F)) (img-nofail x un nl nf)) , m

  made-img : ∀ {o a l e} → t o (out a) → T (not (keep a)) → ¬ Failed o → Tp.Made a l e → Imaged′ (o ⊕ [ l ]) e
  made-img {o} x nk nF (Tp.at0 i) with img-out x
  ... | x′ , y , rd = out x′ , subst (λ z → UU z (out x′)) (sym (φ-new x nk (inj₁ refl))) (W*.fail y (nk* rd nk) (λ F → nF (fail← x tt (nl-out x) F)) i) , m-val rd
  made-img {o} x nk nF Tp.atl with img-out x
  ... | x′ , y , rd = end , subst (λ z → UU z end) (sym (φ-new x nk (inj₂ refl))) (W*.stop y (nk* rd nk) (λ F → nF (fail← x tt (nl-out x) F))) , m-ee

  homed′ : ∀ {k} → ¬ Failed k → C.Homed k → Homed′ k
  homed′ nF (inj₁ eq) = inj₁ eq
  homed′ {k} nF (inj₂ (k₀ , e₀ , x , un , nl , im , lt , ie)) =
    inj₂ (k₀ , e₀ , O.keep-row x nF₀ nf₀ , un , nl-up nl , kept-img x un nl nF₀ nf₀ im , lt , ie)
    where
      nF₀ : ¬ Failed k₀
      nF₀ F = nF (O.failed-≼ (≺→≼ {k₀} {k} lt) F)

      nf₀ : O.NoFail k₀
      nf₀ = O.nofail< nF lt

  -- Nothing put on a plain skip or pin no failure precedes is past a
  -- failure.
  put-ok : ∀ {k l e} → t k e → (∀ {a} → e ≡ out a → ⊥) → ¬ Failed k
              → (∀ {k′ e′} → t k′ e′ → Unpinned e′ → ¬ Late k′ → k ≺ k′ → l ≼ φ k′) → ¬ W*.Failed l
  put-ok {k} {l} x ne nF bef (l₀ , x′ , y , nk , lt) with shown-fail y nk
  ... | k₀ , a , refl , x₀ , nk₀ , _ with ≼-or-≻ k k₀
  ...   | inj₂ k₀k = nF (k₀ , a , x₀ , nk₀ , k₀k)
  ...   | inj₁ kk₀ with ≼-split {k} {k₀} kk₀
  ...     | inj₁ lt′  = bef x₀ tt (nl-out x₀) lt′ lt
  ...     | inj₂ refl = ne (Run.func R x x₀)

  put-unfailed : ∀ {k l} → t k skip → ¬ Failed k → Put k l → ¬ W*.Failed l
  put-unfailed x nF pl = put-ok x (λ ()) nF (C.put-before x pl)

  pin-unfailed : ∀ {k r l} → t k (pin r) → ¬ Failed k → Put k l → ¬ W*.Failed l
  pin-unfailed x nF pl = put-ok x (λ ()) nF (C.pin-before x pl)

  ev-fail? : ∀ (e′ : Ev (IE A)) → (Σ (IE A) λ x → e′ ≡ out x × T (not (passes keep x))) ⊎ (∀ {x} → e′ ≡ out x → T (passes keep x))
  ev-fail? (out x) with Te.dec-keep x
  ... | inj₁ p = inj₂ λ { refl → p }
  ... | inj₂ n = inj₁ (x , refl , n)
  ev-fail? skip    = inj₂ λ ()
  ev-fail? end     = inj₂ λ ()
  ev-fail? (pin _) = inj₂ λ ()

  lab-row : ∀ {y x} → u y (out x) → T (not (passes keep x)) → ¬ W*.Failed y → Σ (Ev (IE A)) (UU (y ⊕ [ lab incl ]))
  lab-row {y} {x} yr nk nF with Te.lab-made x
  ... | e′ , m = e′ , O*.made-row yr nk nF m

  -- Where a plain skip is put late in the take.
  put-at : ∀ {k l e′} → t k skip → ¬ Failed k → Put k l → u l e′ → Σ Pos λ l′ → Σ (Ev (IE A)) λ e″ → UU l′ e″ × Put′ k l′
  put-at {k} {l} {e′} x nF pl y with ev-fail? e′
  ... | inj₁ (x′ , refl , nk) =
    let (e″ , r) = lab-row y nk (put-unfailed x nF pl)
    in l ⊕ [ lab incl ] , e″ , r , moves x nF pl y nk (put-unfailed x nF pl) refl
  ... | inj₂ ok = l , e′ , O*.keep-row y (put-unfailed x nF pl) (λ y′ → ok (Run.func R* y y′)) , stays x nF pl y (put-unfailed x nF pl) ok

  -- No unpinned row of the take lies past a failure.
  past-fail : ∀ {k e k′ e′} → t k e → Failed k → TT k′ e′ → Unpinned e′ → k ≺ k′ → ⊥
  past-fail {k} {k′ = k′} xk (q , a , xq , nk , qk) tk′ un′ lt with O.kind tk′ un′
  ... | O.kept _ nF′ _ = nF′ (q , a , xq , nk , ≺-trans {q} {k} {k′} qk lt)
  ... | O.made {o} xo _ nFo (l₀ , refl , _) =
    ≺-absurd {k} {o ⊕ [ l₀ ]} lt (apart R [ l₀ ] xo xk (≼-≺-≺ {o} {q} {k} oq qk))
    where
      oq : o ≼ q
      oq = [ (λ le → le) , (λ lt′ → ⊥-elim (nFo (q , a , xq , nk , lt′))) ]′ (≼-or-≻ o q)

  -- A pin past the take's failure lies in the failure's instant: its
  -- connect, which no failure precedes, lies above the failing value
  -- too; so it is homed on the take's end.
  failed-homed : ∀ {k p} → TT k (pin p) → Failed k → Homed′ k
  failed-homed {k} {p} (W.left x nFp ins) (q , a , xq , nk , qk) =
    inj₂ (f ⊕ [ last ] , end , W.stop xf nkf nFf , tt , nl-new xf , made-img xf nkf nFf Tp.atl , apart R [ last ] xf x fk , ie)
    where
      fs = fst xq nk
      f : Pos
      f = proj₁ fs
      b = proj₁ (proj₂ fs)
      xf = proj₁ (proj₂ (proj₂ fs))
      nkf = proj₁ (proj₂ (proj₂ (proj₂ fs)))
      nFf = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ fs))))
      fk : f ≺ k
      fk = ≼-≺-≺ {f} {q} {k} (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ fs))))) qk
      pf : p ≼ f
      pf = [ (λ le → le) , (λ lt → ⊥-elim (nFp (f , b , xf , nkf , lt))) ]′ (≼-or-≻ p f)
      pk : p ⊑ k
      pk = inside-⊑ p k ins
      under : ∀ {z} → p ⊑ z → instantOf z ≡ instantOf p
      under u = trans (cong instantOf (proj₂ u)) (inst-⊕ p (proj₁ u))
      ie : instantOf (f ⊕ [ last ]) ≡ instantOf k
      ie = trans (inst-⊕ f [ last ]) (trans (under (sub-between {p} {k} {f} pk pf (≺→≼ {f} {k} fk))) (sym (under pk)))

  ----------------------------------------------------------------------
  -- The correspondence

  row→′ : ∀ {k e} → TT k e → Unpinned e → (Imaged′ k e × ¬ Late′ k) ⊎ (e ≡ skip × Late′ k × ((Σ Pos λ l → Σ (Ev (IE A)) λ e′ → UU l e′ × Put′ k l) × Homed′ k))
  row→′ tk un with O.kind tk un
  ... | O.kept x nF nf with C.row→ x un
  ...   | inj₁ (im , nl) = inj₁ (kept-img x un nl nF nf im , nl-up nl)
  ...   | inj₂ (refl , lt , ((l , e′ , y , pl) , h)) = inj₂ (refl , ((_ , x) , lt) , put-at x nF pl y , homed′ nF h)
  row→′ tk un | O.made x nk nF (l , refl , m) = inj₁ (made-img x nk nF m , nl-new x)

  pin→′ : ∀ {k p} → TT k (pin p)
        → (Σ Pos λ l → Σ Pos λ p′ → UU l (pin p′) × Put′ k l × (∀ {k₀ a} → TT k₀ (out a) → φ′ k₀ ≺ p′ → k₀ ≺ p)) × Homed′ k
  pin→′ {k} {p} tk@(W.left x nFp ins) with C.pin→ x
  ... | (l , p′ , y , pl , past) , h = (l , p′ , W*.left y nF* (Run.pin-in R* y) , kp (dec k) , past′) , hm (dec k)
    where
      hm : Dec (Failed k) → Homed′ k
      hm (no nFk) = homed′ nFk h
      hm (yes F)  = failed-homed tk F

      nF* : ¬ W*.Failed p′
      nF* (l₀ , x′ , y₀ , nk , lt) with shown-fail y₀ nk
      ... | k₀ , a , refl , x₀ , nk₀ , _ = nFp (k₀ , a , x₀ , nk₀ , past x₀ lt)

      kp : Dec (Failed k) → Put′ k l
      kp (no nFk) = stays x nFk pl y (pin-unfailed x nFk pl) (λ ())
      kp (yes F)  = outlives x nFp F pl y nF*

      past′ : ∀ {k₀ a} → TT k₀ (out a) → φ′ k₀ ≺ p′ → k₀ ≺ p
      past′ tk₀ lt with O.kind tk₀ tt
      ... | O.kept x₀ _ _ = past x₀ (subst (_≺ p′) (φ-old x₀) lt)
      ... | O.made {o} {a} x₀ nk₀ _ (l₀ , refl , m) =
        ⊥-elim (nFp (o , a , x₀ , nk₀ , past x₀ (≺-trans {φ o} {φ o ⊕ [ l₀ ]} {p′} (≺-ext (φ o) []) (subst (_≺ p′) (φ-new x₀ nk₀ (Tp.made-lab m)) lt))))

  -- A row put late, a skip or a pin: no later than any later row's image.
  module Before {k e} (x : t k e) (nfk : O.NoFail k) (nFk : ¬ Failed k)
    (bef : ∀ {l k′ e′} → Put k l → t k′ e′ → Unpinned e′ → ¬ Late k′ → k ≺ k′ → l ≼ φ k′) where
    before′ : ∀ {l k′ e′} → Put′ k l → TT k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′ → l ≼ φ′ k′
    before′ (outlives _ _ F _ _ _) _ _ _ _ = ⊥-elim (nFk F)
    before′ (stays _ _ _ _ _ _) tk′ un′ nl′ lt with O.kind tk′ un′
    before′ {l} (stays _ _ pl _ _ _) tk′ un′ nl′ lt | O.kept x′ _ _ =
      subst (l ≼_) (sym (φ-old x′)) (bef pl x′ un′ (nl-kept x′ nl′) lt)
    before′ {l} (stays _ _ pl _ _ _) tk′ un′ nl′ lt | O.made {o} x₀ nk₀ _ (l₀ , refl , m) =
      subst (l ≼_) (sym (φ-new x₀ nk₀ (Tp.made-lab m)))
        (≼-trans {l} {φ o} {φ o ⊕ [ l₀ ]} (bef pl x₀ tt (nl-out x₀) (before-fail x nFk nfk x₀ nk₀)) (≺→≼ {φ o} {φ o ⊕ [ l₀ ]} (≺-ext (φ o) [])))
    before′ (moves _ _ pl yr nk* _ refl) tk′ un′ nl′ lt with O.kind tk′ un′ | shown-fail yr nk*
    ... | O.kept x′ nF′ nf′ | kf , a , refl , xf , nkf , _ =
      ⊥-elim (bef pl x′ un′ (nl-kept x′ nl′) lt (C.mono x′ xf un′ tt (nl-kept x′ nl′) (nl-out xf) (before-fail x′ nF′ nf′ xf nkf)))
    ... | O.made {o} x₀ nk₀ nF₀ (l₀ , refl , m) | kf , a′ , refl , xf , nkf , _ =
      subst ((φ kf ⊕ [ lab incl ]) ≼_) (sym (φ-new x₀ nk₀ (Tp.made-lab m))) (go (≼-or-≻ kf o))
      where
        go : kf ≼ o ⊎ o ≺ kf → (φ kf ⊕ [ lab incl ]) ≼ (φ o ⊕ [ l₀ ])
        go (inj₂ okf) = ⊥-elim (bef pl x₀ tt (nl-out x₀) (before-fail x nFk nfk x₀ nk₀) (C.mono x₀ xf tt tt (nl-out x₀) (nl-out xf) okf))
        go (inj₁ kfo) with ≼-split {kf} {o} kfo
        ... | inj₁ lt′  = ⊥-elim (nF₀ (kf , a′ , xf , nkf , lt′))
        ... | inj₂ refl = Tp.lab-≼ {φ kf} m

  put-before′ : ∀ {k l k′ e′} → TT k skip → Put′ k l → TT k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′ → l ≼ φ′ k′
  put-before′ tk pt tk′ un′ nl′ lt with O.kind tk tt
  ... | O.made _ _ _ (_ , _ , ())
  ... | O.kept x nFk nf = Before.before′ x nf nFk (λ pl x′ un′ nl′ lt → C.put-before x pl x′ un′ nl′ lt) pt tk′ un′ nl′ lt

  put-mute′ : ∀ {k l} → TT k skip → Put′ k l → Σ (Ev (IE A)) λ e* → UU l e* × Muted e*
  put-mute′ tk pt with O.kind tk tt
  ... | O.made _ _ _ (_ , _ , ())
  ... | O.kept x _ _ = on pt
    where
      on : ∀ {l} → Put′ _ l → Σ (Ev (IE A)) λ e* → UU l e* × Muted e*
      on (stays _ _ pl _ nF _) = let (e* , y , mu) = C.put-mute x pl in
        e* , O*.keep-row y nF (λ y′ → ⊥-elim (muted-out mu (Run.func R* y y′))) , mu
      on (moves _ _ pl y _ _ refl) = let (_ , y′ , mu) = C.put-mute x pl in ⊥-elim (muted-out mu (Run.func R* y′ y))
      on (outlives x′ _ _ _ _ _) with Run.func R x x′
      ... | ()

  pin-before′ : ∀ {k p l k′ e′} → TT k (pin p) → Put′ k l → TT k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′ → l ≼ φ′ k′
  pin-before′ {k} (W.left x nFp ins) pt tk′ un′ nl′ lt with dec k
  ... | yes F  = ⊥-elim (past-fail x F tk′ un′ lt)
  ... | no nFk =
    Before.before′ x (λ x′ → ⊥-elim (pin≢ (Run.func R x x′))) nFk (λ pl x′ un′ nl′ lt → C.pin-before x pl x′ un′ nl′ lt) pt tk′ un′ nl′ lt
    where
      pin≢ : ∀ {p a} → pin p ≡ out a → ⊥
      pin≢ ()

  shown←′ : ∀ {l e′} → UU l e′ → Shown (One valuesOf) e′ → Σ Pos λ k → Σ (Ev A) λ e → l ≡ φ′ k × TT k e × Unpinned e × ¬ Late′ k × M e e′
  shown←′ {l} {e′} ul sh with O*.kind ul (shown-un e′ sh)
    where
      shown-un : ∀ (e′ : Ev (IE A)) → Shown (One valuesOf) e′ → Unpinned e′
      shown-un (out _) _ = tt
      shown-un end     _ = tt
  ... | O*.kept y nF* nf* with C.shown← y sh
  ...   | k , e , eq , x , un , nl , m =
    k , e , trans eq (sym (φ-old x)) , O.keep-row x nF nf , un , nl-up nl , m
    where
      nF : ¬ Failed k
      nF F = nF* (subst W*.Failed (sym eq) (fail→ x un nl F))

      nf : O.NoFail k
      nf {a} x′ with Tp.dec-keep a
      ... | inj₁ p = p
      ... | inj₂ nk with img-out x′
      ...   | x″ , y′ , rd = ⊥-elim (T-not (nf* (subst (λ z → u z (out x″)) (sym eq) y′)) (nk* rd nk))
  shown←′ ul sh | O*.made {o} y nk nF* (l₀ , refl , m*) with shown-fail y nk
  ... | kf , a , refl , xf , nkf , rd = move m*
    where
      nF : ¬ Failed kf
      nF F = nF* (fail→ xf tt (nl-out xf) F)

      at : ∀ {l} → Lab l → φ kf ⊕ [ l ] ≡ φ′ (kf ⊕ [ l ])
      at lb = sym (φ-new xf nkf lb)

      move : ∀ {e′} → Te.Made _ l₀ e′ → Σ Pos λ k → Σ (Ev A) λ e → (φ kf ⊕ [ l₀ ]) ≡ φ′ k × TT k e × Unpinned e × ¬ Late′ k × M e e′
      move (Te.at0 i) = kf ⊕ [ ix 0 ] , out a , at (inj₁ refl) , W.fail xf nkf nF i , tt , nl-new xf , m-val rd
      move Te.atl     = kf ⊕ [ last ] , end , at (inj₂ refl) , W.stop xf nkf nF , tt , nl-new xf , m-ee

  place′ : ∀ {m e′} → UU m e′ → Live UU m
         → (instantOf m ≡ instantOf s* ⊎ Σ Pos λ k → Σ (Ev A) λ e → TT k e × Unpinned e × ¬ Late′ k × Imaged′ k e × (φ′ k ≼ m ⊎ Leads′ k) × instantOf (φ′ k) ≡ instantOf m) ⊎ Hd m
  place′ {m} um lv with O*.from um
  place′ {m} um lv | O*.new {o} {x} y nk nF* (l , refl , m*) with shown-fail y nk
  ... | kf , a , refl , xf , nkf , rd = inj₁ (inj₂ (move m*))
    where
      nF : ¬ Failed kf
      nF F = nF* (fail→ xf tt (nl-out xf) F)

      move : ∀ {e′} → Te.Made x l e′ → Σ Pos λ k → Σ (Ev A) λ e → TT k e × Unpinned e × ¬ Late′ k × Imaged′ k e × (φ′ k ≼ (φ kf ⊕ [ l ]) ⊎ Leads′ k) × instantOf (φ′ k) ≡ instantOf (φ kf ⊕ [ l ])
      move (Te.at0 i) =
        let eq = φ-new xf nkf (inj₁ refl)
        in kf ⊕ [ ix 0 ] , out a , W.fail xf nkf nF i , tt , nl-new xf , made-img xf nkf nF (Tp.at0 i)
         , inj₁ (subst (_≼ (φ kf ⊕ [ ix 0 ])) (sym eq) (≼-refl {φ kf ⊕ [ ix 0 ]})) , cong instantOf eq
      move Te.atl =
        let eq = φ-new xf nkf (inj₂ refl)
        in kf ⊕ [ last ] , end , W.stop xf nkf nF , tt , nl-new xf , made-img xf nkf nF Tp.atl
         , inj₁ (subst (_≼ (φ kf ⊕ [ last ])) (sym eq) (≼-refl {φ kf ⊕ [ last ]})) , cong instantOf eq
  place′ {m} um lv | O*.self y _ with C.place y (O*.live← dec* fst* lv)
  ... | inj₂ h = inj₂ h
  ... | inj₁ (inj₁ eq) = inj₁ (inj₁ eq)
  ... | inj₁ (inj₂ (k , e , x , un , nl , im , at , ie)) = inj₁ (inj₂ (go at))
    where
      nFm : ¬ W*.Failed m
      nFm = O*.live-ok fst* y lv

      nfm : O*.NoFail m
      nfm = O*.nofail um nFm

      Out : Set
      Out = Σ Pos λ k → Σ (Ev A) λ e → TT k e × Unpinned e × ¬ Late′ k × Imaged′ k e × (φ′ k ≼ m ⊎ Leads′ k) × instantOf (φ′ k) ≡ instantOf m

      ie′ : instantOf (φ′ k) ≡ instantOf m
      ie′ = trans (cong instantOf (φ-old x)) ie

      -- A row put after `k`'s image fails nowhere before it.
      unfailed-at : φ k ≼ m → ¬ Failed k
      unfailed-at km F = nFm (O*.failed-≼ km (fail→ x un nl F))

      nofail-at : φ k ≼ m → O.NoFail k
      nofail-at km {a} x′ with Tp.dec-keep a
      ... | inj₁ p = p
      ... | inj₂ nk with img-out x′ | ≼-split {φ k} {m} km
      ...   | x″ , y′ , rd | inj₁ lt   = ⊥-elim (nFm (φ k , x″ , y′ , nk* rd nk , lt))
      ...   | x″ , y′ , rd | inj₂ refl = ⊥-elim (T-not (nfm y′) (nk* rd nk))

      leads′ : C.Leads k → Leads′ k
      leads′ ld tk′ un′ ie″ with O.kind tk′ un′
      ... | O.kept x′ _ _ = ld x′ un′ ie″
      ... | O.made {o} x₀ _ _ (l₀ , refl , _) =
        ≼-trans {k} {o} {o ⊕ [ l₀ ]} (ld x₀ tt (trans (sym (inst-⊕ o [ l₀ ])) ie″)) (≺→≼ {o} {o ⊕ [ l₀ ]} (≺-ext o []))

      -- `k` leads its instant and fails or is failed: it is the first
      -- failure, which leads through the row put under it.
      first-at : C.Leads k → (Σ A λ a → t k (out a) × T (not (keep a)) × ¬ Failed k) → Out
      first-at ld (a , xk , nk , nFk) with Tp.lab-made a
      ... | e₁ , mm =
        k ⊕ [ lab incl ] , e₁ , O.made-row xk nk nFk mm , Tp.made-un mm , nl-new xk , made-img xk nk nFk mm , inj₂ leads
        , trans (cong instantOf (φ-new xk nk (Tp.made-lab mm))) (trans (inst-⊕ (φ k) [ lab incl ]) ie)
        where
          leads : Leads′ (k ⊕ [ lab incl ])
          leads tk′ un′ ie″ with O.kind tk′ un′
          ... | O.kept x′ nF′ nf′ = ⊥-elim (nF′ (k , a , xk , nk , before-k))
            where
              before-k : k ≺ _
              before-k with ≼-split {k} (ld x′ un′ (trans ie″ (inst-⊕ k [ lab incl ])))
              ... | inj₁ lt = lt
              ... | inj₂ refl = ⊥-elim (T-not (nf′ xk) nk)
          ... | O.made x₀ nk₀ nF₀ (l₀ , refl , m₀) with O.first-uniq xk nk nFk x₀ nk₀ nF₀
          ...   | refl = Tp.lab-≼ {k} m₀

      -- Otherwise the first failure lies before `k`, in an earlier
      -- instant than `m`'s, which lies before its image.
      fails : C.Leads k → ∀ {f b} → t f (out b) → T (not (keep b)) → ¬ Failed f → f ≼ k → f ≡ k
      fails ld {f} xf nkf nFf fk with ≼-split {f} {k} fk
      ... | inj₂ e = e
      ... | inj₁ fk′ with img-out xf
      ...   | x′ , y′ , rd with ≼-or-≻ m (φ f)
      ...     | inj₂ fm = ⊥-elim (nFm (φ f , x′ , y′ , nk* rd nkf , fm))
      ...     | inj₁ mf with ≼-split {m} {φ f} mf
      ...       | inj₂ refl = ⊥-elim (T-not (nfm y′) (nk* rd nkf))
      ...       | inj₁ mf′ =
        let fkk = C.mono xf x tt un (nl-out xf) nl fk′
            if = between {m} {φ f} {φ k} (Equivalence.to T-≡ mf′) (Equivalence.to T-≡ fkk) (sym ie)
        in ⊥-elim (≺-irrefl {k} (≼-≺-≺ {k} {f} {k} (ld xf tt (Equivalence.to (C.inst xf x tt un (nl-out xf) nl) (trans if (sym ie)))) fk′))

      out-inj : ∀ {a b : A} → out a ≡ out b → a ≡ b
      out-inj refl = refl

      -- `k`'s row is a failing value, or no value at `k` fails.
      split : ∀ {e₀} → t k e₀ → Unpinned e₀ → O.NoFail k ⊎ (Σ A λ a → t k (out a) × T (not (keep a)))
      split {out a} xk _ with Tp.dec-keep a
      ... | inj₂ nk = inj₂ (a , xk , nk)
      ... | inj₁ kp = inj₁ (λ x′ → subst (λ z → T (keep z)) (out-inj (Run.func R xk x′)) kp)
      split {skip} xk _ = inj₁ λ x′ → skip≢ (Run.func R xk x′)
        where skip≢ : ∀ {a} → skip ≡ out a → _
              skip≢ ()
      split {end} xk _ = inj₁ λ x′ → end≢ (Run.func R xk x′)
        where end≢ : ∀ {a} → end ≡ out a → _
              end≢ ()

      go : φ k ≼ m ⊎ C.Leads k → Out
      go (inj₁ km) =
        k , e , O.keep-row x (unfailed-at km) (nofail-at km) , un , nl-up nl , kept-img x un nl (unfailed-at km) (nofail-at km) im
        , inj₁ (subst (_≼ m) (sym (φ-old x)) km) , ie′
      go (inj₂ ld) with dec k
      ... | yes (q , a , xq , nk , qk) with fst xq nk
      ...   | f , b , xf , nkf , nFf , fq with fails ld xf nkf nFf (≺→≼ {f} {k} (≼-≺-≺ {f} {q} {k} fq qk))
      ...     | refl = ⊥-elim (nFf (q , a , xq , nk , ≼-≺-≺ {q} {q} {f} (≼-refl {q}) qk))
      go (inj₂ ld) | no nFk with split x un
      ... | inj₂ (a , xk , nk) = first-at ld (a , xk , nk , nFk)
      ... | inj₁ nf = k , e , O.keep-row x nFk nf , un , nl-up nl , kept-img x un nl nFk nf im , inj₂ (leads′ ld) , ie′

  mono′ : ∀ {k k′ e e′} → TT k e → TT k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′ → k ≺ k′ → φ′ k ≺ φ′ k′
  mono′ {k} {k′} tk tk′ un un′ nl nl′ lt with O.kind tk un | O.kind tk′ un′
  ... | O.kept x _ _ | O.kept x′ _ _ = subst₂ _≺_ (sym (φ-old x)) (sym (φ-old x′)) (C.mono x x′ un un′ (nl-kept x nl) (nl-kept x′ nl′) lt)
  ... | O.kept x nF nf | O.made {o} x₀ nk₀ _ (l₀ , refl , m₀) =
    subst (φ′ k ≺_) (sym (φ-new x₀ nk₀ (Tp.made-lab m₀))) (subst (_≺ (φ o ⊕ [ l₀ ])) (sym (φ-old x))
      (≺-trans {φ k} {φ o} {φ o ⊕ [ l₀ ]} (C.mono x x₀ un tt (nl-kept x nl) (nl-out x₀) (before-fail x nF nf x₀ nk₀)) (≺-ext (φ o) [])))
  ... | O.made {o} x₀ nk₀ _ (l₀ , refl , _) | O.kept x′ nF′ nf′ =
    ⊥-elim (≺-irrefl {o} (≺-trans {o} {o ⊕ [ l₀ ]} {o} (≺-ext o []) (≺-trans {o ⊕ [ l₀ ]} {k′} {o} lt (before-fail x′ nF′ nf′ x₀ nk₀))))
  ... | O.made {o} x₀ nk₀ nF₀ (l₀ , refl , m₀) | O.made {o′} x₁ nk₁ nF₁ (l₁ , refl , m₁) with O.first-uniq x₀ nk₀ nF₀ x₁ nk₁ nF₁
  ...   | refl = subst₂ _≺_ (sym (φ-new x₀ nk₀ (Tp.made-lab m₀))) (sym (φ-new x₁ nk₁ (Tp.made-lab m₁)))
                   (snoc-≺ {o} {φ o} (Tp.made-lab m₀) (Tp.made-lab m₁) lt)

  -- A take's row stands for a plain row of its instant and its image's.
  Rep : Pos → Set
  Rep k = Σ Pos λ r → Σ (Ev A) λ e₀ → t r e₀ × Unpinned e₀ × ¬ Late r × instantOf k ≡ instantOf r × instantOf (φ′ k) ≡ instantOf (φ r)

  rep : ∀ {k e} → TT k e → Unpinned e → ¬ Late′ k → Rep k
  rep {k} {e} tk un nl with O.kind tk un
  ... | O.kept x _ _ = k , e , x , un , nl-kept x nl , refl , cong instantOf (φ-old x)
  ... | O.made {o} {a} x₀ nk₀ _ (l₀ , refl , m₀) =
    o , out a , x₀ , tt , nl-out x₀ , inst-⊕ o [ l₀ ] , trans (cong instantOf (φ-new x₀ nk₀ (Tp.made-lab m₀))) (inst-⊕ (φ o) [ l₀ ])

  inst′ : ∀ {k k′ e e′} → TT k e → TT k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′
        → (instantOf (φ′ k) ≡ instantOf (φ′ k′) ⇔ instantOf k ≡ instantOf k′)
  inst′ tk tk′ un un′ nl nl′ with rep tk un nl | rep tk′ un′ nl′
  ... | _ , _ , x , u , n , ik , iφ | _ , _ , x′ , u′ , n′ , ik′ , iφ′ =
    mk⇔ (λ h → trans ik (trans (Equivalence.to (C.inst x x′ u u′ n n′) (trans (sym iφ) (trans h iφ′))) (sym ik′)))
        (λ h → trans iφ (trans (Equivalence.from (C.inst x x′ u u′ n n′) (trans (sym ik) (trans h ik′))) (sym iφ′)))

  home′ : ∀ {k e} → TT k e → Unpinned e → ¬ Late′ k → (instantOf (φ′ k) ≡ instantOf s* ⇔ instantOf k ≡ instantOf s)
  home′ tk un nl with rep tk un nl
  ... | _ , _ , x , u , n , ik , iφ =
    mk⇔ (λ h → trans ik (Equivalence.to (C.home x u n) (trans (sym iφ) h)))
        (λ h → trans iφ (Equivalence.from (C.home x u n) (trans (sym ik) h)))

  -- A late row of the take: a kept skip, put where the child put it.
  late-put′ : ∀ {k e} → Late′ k → TT k e → e ≡ skip × ((Σ Pos λ l → Σ (Ev (IE A)) λ e′ → UU l e′ × Put′ k l) × Homed′ k)
  late-put′ ((e₀ , x₀) , lt) tk with C.late-put lt x₀
  ... | refl , ((l , e′ , y , pl) , h) with O.from tk
  ...   | O.new xo _ _ (_ , refl , _) = ⊥-elim (Run.flat R xo x₀)
  ...   | O.self x′ _ with Run.func R x₀ x′
  ...     | refl with O.kind tk tt
  ...       | O.made _ _ _ (_ , _ , ())
  ...       | O.kept x nF _ = refl , put-at x nF pl y , homed′ nF h

  corr-take : Corr s s* φ′ Put′ Late′ Hd TT UU
  corr-take = record
    { row→ = row→′ ; late-put = late-put′ ; pin→ = pin→′ ; put-before = put-before′ ; put-mute = put-mute′ ; pin-before = pin-before′ ; shown← = shown←′
    ; place = place′ ; mono = mono′ ; inst = inst′ ; home = home′ }

