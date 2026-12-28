{-# OPTIONS --safe --guardedness #-}

-- A BRANCH'S ROWS THE SCAN'S SOURCE MEETS ARE A RUN OF THE BRANCH.  The
-- source reads a branch of the flatMap's own (the outer, or the lanes)
-- through one reader, at a subscription fixed by its own `of`s, the value
-- read through `h` and the chain `D` below the branch's tag: so a branch
-- row it shows carries, level by level, as few rows before it as it has,
-- and any earlier branch row past that reader is shown too, at its own
-- place below.  A branch row the branch would show before the one the
-- source meets is then one the source would have met first.
module simultaneous.BranchSplit where

open import denotation.Laws.Instants using (Finite)
open import simultaneous.CutEnv using (full; fin-rejoin)
open import Data.Bool using (Bool; true; false; T)
open import Data.Nat using (ℕ; suc; s≤s; z≤n)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Effect.Monad using (RawMonad)
open import Level using () renaming (zero to lzero)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Negation using (¬¬-Monad)
open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_]; _++_)
import denotation.Read as Run
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)
open import Data.Sum using (_⊎_)

open import Tree using (mergeᶠ)
open import denotation.Position using (Pos; Path; ix; sub; root; _≟ᵖ_; _⊕_)
open import denotation.Events using (<ᵖ-step; Timeline; fresh; <ᵖ-down)
open import denotation.EmissionSet using (Ev; out; skip; pin; end; EmissionSet; Den; hot; enter; Reach; Rejoin; shown; heard; ended;
  late; Truncate; Seen; LaneOf; _≺_; _≼_; at-out; on-out; map-out; map-skip; map-pin; map-end;
  module Op; module TakeWhile; module Merge; module Bounded; module Values)
open import denotation.Read using (Run; Least; After; Visible; cursor)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≼-split; reach-few; ≺→≼; ≺-≼-≺; ≼-refl; ≺-irrefl)
open import denotation.Laws.Worlds using (⊑-refl; _⊑_; Lawful; ⊕-assoc)
open import denotation.Laws.Worlds.Leaves using (of-in; of-rows; of-reach)
open import denotation.Laws.Count using (em)
import denotation.Laws.Join as LJ
open import denotation.Laws.Rejoined using (lower; row-few)
open import denotation.Position using (_<ᵖ_)
import Data.List as L
open import simultaneous.SObs using (lone; module Elaborate; Branch; outerB; laneB; closeB)
open import simultaneous.FlatLanes using (Tg; brTag; tagged; BProj; keep; drop)
import simultaneous.FlatLanes as FL
open import simultaneous.DenRows using (module Cat)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; Input; going)

-- The flatMap's own branches, in the order its `of` emits them.
OwnOf : List Branch
OwnOf = outerB ∷ laneB ∷ closeB ∷ []

idx : Branch → ℕ
idx outerB = 0
idx laneB  = 1
idx closeB = 2

-- A branch's row of that `of` lies at its index.
of-at : ∀ b {s q} → enter (Op.of OwnOf) s q (out b) → q ≡ s ⊕ [ ix (idx b) ]
of-at outerB (at-out , _)                     = refl
of-at outerB (on-out (on-out (on-out ())) , _)
of-at laneB  (on-out at-out , _)              = refl
of-at laneB  (on-out (on-out (on-out ())) , _)
of-at closeB (on-out (on-out at-out) , _)     = refl
of-at closeB (on-out (on-out (on-out ())) , _)

of-own : ∀ b s → enter (Op.of OwnOf) s (s ⊕ [ ix (idx b) ]) (out b)
of-own outerB s = at-out , of-reach s 0 OwnOf {s ⊕ [ ix 0 ]} {out outerB}
of-own laneB  s = on-out at-out , of-reach s 0 OwnOf {s ⊕ [ ix 1 ]} {out laneB}
of-own closeB s = on-out (on-out at-out) , of-reach s 0 OwnOf {s ⊕ [ ix 2 ]} {out closeB}

-- Where the source's reader of a branch subscribes, under its own `of`s.
module Spots (P : Pos) (i : ℕ) where
  q₁ S₂ q₂ s₃ q₃ J : Pos
  q₁ = P ⊕ [ ix 1 ]
  S₂ = q₁ ⊕ [ ix 1 ]
  q₂ = S₂ ⊕ [ ix 0 ]
  s₃ = q₂ ⊕ [ ix 1 ]
  q₃ = s₃ ⊕ [ ix i ]
  J  = q₃ ⊕ [ ix 1 ]

  private
    ext : ∀ {x} → Σ Path (λ zs → x ≡ P ⊕ zs) → ∀ l → Σ Path (λ zs → x ⊕ [ l ] ≡ P ⊕ zs)
    ext (zs , refl) l = zs ++ [ l ] , ⊕-assoc P zs [ l ]

  J-under : Σ Path λ zs → J ≡ P ⊕ zs
  J-under = ext (ext (ext (ext (ext ([ ix 1 ] , refl) (ix 1)) (ix 0)) (ix 1)) (ix i)) (ix 1)

  s₃≺J : s₃ ≺ J
  s₃≺J = ≺-trans {s₃} {q₃} {J} (≺-ext s₃ []) (≺-ext q₃ [])

  S₂≺J : S₂ ≺ J
  S₂≺J = ≺-trans {S₂} {q₂} {J} (≺-ext S₂ []) (≺-trans {q₂} {s₃} {J} (≺-ext q₂ []) s₃≺J)

-- A row one step down at most: where a joiner lays a source row.
Step : Pos → Pos → Set
Step z y = y ≡ z ⊎ y ≡ z ⊕ [ ix 0 ]

step-⊑ : ∀ {z y} → Step z y → z ⊑ y
step-⊑ {z} (inj₁ refl) = ⊑-refl z
step-⊑     (inj₂ refl) = [ ix 0 ] , refl

-- A row one step down from one before `v` is no later than `v`.
step-≼ : ∀ {k z v} → Step k z → k ≺ v → z ≼ v
step-≼ {k} {v = v} (inj₁ refl) kv    = ≺→≼ {k} {v} kv
step-≼ {k} {v = v} (inj₂ refl) kv h′ = subst T (<ᵖ-step k v (Equivalence.to T-≡ kv)) h′

-- The source as operators: the trackers, then the flatMap's own branches
-- concatenated before a closing `nothing`.
SrcOf : ∀ {B} → (Bool → Den (Maybe (Input B))) → Pos → EmissionSet (Maybe (Input B))
SrcOf F P = enter (Op.takeWhile false going (Op.flatMap (mergeᶠ nothing) F (Op.of (true ∷ false ∷ [])))) P

-- Below a row it reaches few rows before, a level has as few.
tr↓ : ∀ {V} {t : EmissionSet V} Y a {K e} → Reach t Y (out a) → t K e → K ≺ Y → Truncate t K e
tr↓ Y a {K} (ks , h) r KY = r , ks , λ {k} x lt _ → h x (≺-trans {k} {K} {Y} lt KY) tt

-- The shapes a branch's row takes past the branch's reader.
data K {B : Set} (b : Branch) : Ev (Maybe (Input B)) → Set where
  kout  : ∀ x → K b (out (Tg b x))
  kskip : K b skip
  kend  : K b end

-- A joiner's row for a branch's: the same, or its end hushed.
data Same {X : Set} : Ev X → Ev X → Set where
  same : ∀ {e} → Same e e
  hush : Same end skip

same-out : ∀ {X} {e e′ : Ev X} {v} → Same e e′ → e ≡ out v → e′ ≡ out v
same-out same eq = eq
same-out hush ()

same-K : ∀ {B b} {e e′ : Ev (Maybe (Input B))} → Same e e′ → K b e → K b e′
same-K same k = k
same-K hush _ = kskip

-- The concat's, or its end handed to the next lane one step down.
data Moved {X : Set} (k : Pos) (e : Ev X) : Pos → Ev X → Set where
  kept   : ∀ {e′} → Same e e′ → Moved k e k e′
  handed : e ≡ end → Moved k e (k ⊕ [ ix 0 ]) skip

moved-step : ∀ {X k z} {e e′ : Ev X} → Moved k e z e′ → Step k z
moved-step (kept _)   = inj₁ refl
moved-step (handed _) = inj₂ refl

-- Which rows the source meets of a branch, and which it does not.
data BView {B : Set} (b : Branch) : Ev (Maybe (Input B)) → Set where
  isB  : ∀ x → BView b (out (Tg b x))
  notB : ∀ {e} → brTag b e ≡ nothing → BView b e

private
  bv : ∀ {B} b b′ (x : IE B) → BView b (out (just (inj₁ (b′ , x))))
  bv outerB outerB x = isB x
  bv laneB  laneB  x = isB x
  bv closeB closeB x = isB x
  bv outerB laneB  _ = notB refl
  bv outerB closeB _ = notB refl
  bv laneB  outerB _ = notB refl
  bv laneB  closeB _ = notB refl
  bv closeB outerB _ = notB refl
  bv closeB laneB  _ = notB refl

bview : ∀ {B} b (e : Ev (Maybe (Input B))) → BView b e
bview b (out (just (inj₁ (b′ , x)))) = bv b b′ x
bview b (out (just (inj₂ _)))        = notB refl
bview b (out nothing)                = notB refl
bview b skip                         = notB refl
bview b (pin _)                      = notB refl
bview b end                          = notB refl

------------------------------------------------------------------------
-- The branch's own reading, below its tag

module Hot {A : Set} (σ : EmissionSet (IE A)) (Lσ : Lawful σ) (J : Pos) (pastJ : ∀ {k e} → σ k e → J ≺ k) where
  open RawMonad (¬¬-Monad {lzero}) using (_>>=_; pure)

  under-J : ∀ {k} → J ≺ k → J ≺ (k ⊕ [ sub J ])
  under-J {k} jk = ≺-trans {J} {k} {k ⊕ [ sub J ]} jk (≺-ext k [])

  -- Two branch rows one label down keep their order.
  mono : ∀ {k e y e′} → σ k e → σ y e′ → k ≺ y → (k ⊕ [ sub J ]) ≺ (y ⊕ [ sub J ])
  mono {k} {e} {y} {e′} rk ry ky =
    Equivalence.from T-≡ (<ᵖ-down k y (sub J) (sub J) (Equivalence.to T-≡ ky) (λ l ls eq → Lawful.flat Lσ rk (subst (λ z → σ z e′) eq ry)))

  -- A BRANCH ROW A LEVEL SHOWS: the branch's row it shows, as few rows
  -- before it, and every earlier branch row past the reader shown too.
  Split : ∀ {V} → EmissionSet V → (IE A → V) → Pos → IE A → Set
  Split U g Y x = Σ Pos λ y → Y ≡ y ⊕ [ sub J ] × σ y (out x) × J ≺ y × Reach (Rejoin J σ) Y (out x)
                × (∀ {k x′} → σ k (out x′) → J ≺ k → (k ⊕ [ sub J ]) ≺ Y → U (k ⊕ [ sub J ]) (out (g x′)))

  -- A value a level shows, with the branch's value it reads.
  Level : ∀ {V} → EmissionSet V → (IE A → V) → Pos → V → Set
  Level U g Y v = Σ (IE A) λ x → g x ≡ v × Split U g Y x

  l-tr : ∀ {V} {d d′ : Den V} {s g Y v} → d ≡ d′ → Level (enter d s) g Y v → Level (enter d′ s) g Y v
  l-tr refl l = l

  s-hot : ∀ {Y v} → enter (hot σ) J Y (out v) → Level (enter (hot σ) J) (λ x → x) Y v
  s-hot {v = v} (shown {q = y} r _ jy , rch) = v , refl , y , refl , r , jy , rch , λ r′ jk KY → tr↓ (y ⊕ [ sub J ]) v rch (shown r′ tt jk) KY

  s-map : ∀ {X W : Set} (f : X → W) {d : Den X} {g : IE A → X}
        → (∀ {Y v} → enter d J Y (out v) → Level (enter d J) g Y v)
        → ∀ {Y v} → enter (Op.map f d) J Y (out v) → Level (enter (Op.map f d) J) (λ x → f (g x)) Y v
  s-map f {g = g} low {Y} (map-out r , rch) with low r
  ... | x , refl , y , eq , ry , jy , rr , dn = x , refl , y , eq , ry , jy , rr , λ r′ jk KY → tr↓ Y (f (g x)) rch (map-out (dn r′ jk KY)) KY

  rj-past : ∀ {k e} → Rejoin J σ k e → J ≺ k
  rj-past (shown _ _ jq) = under-J jq
  rj-past (heard _ jq)   = under-J jq
  rj-past (ended _ jc)   = under-J jc
  rj-past (late _ _)     = ≺-ext J []

  map-past : ∀ {X W : Set} (f : X → W) {d : Den X} → (∀ {k e} → enter d J k e → J ≺ k) → ∀ {k e} → enter (Op.map f d) J k e → J ≺ k
  map-past f p (map-out r , _)  = p r
  map-past f p (map-skip r , _) = p r
  map-past f p (map-pin r , _)  = p r
  map-past f p (map-end r , _)  = p r

  hot-past : ∀ {k e} → enter (hot σ) J k e → J ≺ k
  hot-past (r , _) = rj-past r

  -- The shapes a branch row takes at its reader.
  data K0 : Ev (IE A) → Set where
    k0out  : ∀ x → K0 (out x)
    k0skip : K0 skip
    k0end  : K0 end

  -- A branch row at the branch's reader.
  rj : ∀ {y e} → σ y e → Σ (Ev (IE A)) λ e₀ → Rejoin J σ (y ⊕ [ sub J ]) e₀ × K0 e₀ × (∀ {x} → e ≡ out x → e₀ ≡ out x)
  rj {e = out x} r = out x , shown r tt (pastJ r) , k0out x , λ { refl → refl }
  rj {e = skip}  r = skip , shown r tt (pastJ r) , k0skip , λ ()
  rj {e = pin _} r = skip , heard r (pastJ r) , k0skip , λ ()
  rj {e = end}   r = end , ended r (pastJ r) , k0end , λ ()

  -- The branch's row, as its reader shows it.
  t0-of : Finite σ → ∀ {y e₀} → Rejoin J σ (y ⊕ [ sub J ]) e₀ → enter (hot σ) J (y ⊕ [ sub J ]) e₀
  t0-of F = full (fin-rejoin J F)

------------------------------------------------------------------------
-- The branch, through the flatMap's own, the concat, the trackers' merge
-- and the source's takeWhile

module BranchSplit {A B : Set} (σ : EmissionSet (IE A)) (Lσ : Lawful σ) (P : Pos) (b : Branch) (h : IE A → IE B)
                   (F C : Bool → Den (Maybe (Input B))) (G : Branch → Den (Maybe (Input B))) (D : Den (Maybe (Input B)))
                   (eqF : F false ≡ Op.flatMap (mergeᶠ (just 1)) C (Op.of (true ∷ false ∷ [])))
                   (eqC : C true ≡ Op.flatMap (mergeᶠ nothing) G (Op.of OwnOf))
                   (eqG : G b ≡ D)
                   (noF : ∀ {s k x} → enter (F true) s k (out (Tg b x)) → ⊥)
                   (noC : ∀ {s k x} → enter (C false) s k (out (Tg b x)) → ⊥)
                   (noG : ∀ {b′ s k x} → enter (G b′) s k (out (Tg b x)) → b′ ≡ b)
                   (funcM : ∀ {y e e′} → SrcOf F P y e → SrcOf F P y e′ → e ≡ e′)
                   (past : ∀ zs {k e} → σ k e → (P ⊕ zs) ≺ k) where
  open Spots P (idx b) public

  pastJ : ∀ {k e} → σ k e → J ≺ k
  pastJ {k} r = subst (_≺ k) (sym (proj₂ J-under)) (past (proj₁ J-under) r)

  open Hot σ Lσ J pastJ public

  M′ : EmissionSet (Maybe (Input B))
  M′ = SrcOf F P

  -- What the source tags a branch value as.
  g : IE A → Maybe (Input B)
  g x = Tg b (h x)

  T1 : EmissionSet (Maybe (Input B))
  T1 = enter D J

  module Up (sD : ∀ {Y v} → T1 Y (out v) → Level T1 g Y v) where

    s-tag : ∀ {Y v} → enter (G b) J Y (out v) → Level (enter (G b) J) g Y v
    s-tag {Y} {v} r = l-tr (sym eqG) (sD (subst (λ d → enter d J Y (out v)) eqG r))

    -- The flatMap's own branches.
    private module M4 = Merge G (enter (Op.of OwnOf) s₃)

    Own′ : EmissionSet (Maybe (Input B))
    Own′ = enter (Op.flatMap (mergeᶠ nothing) G (Op.of OwnOf)) s₃

    own-b : ∀ b′ {q Y x′} → b′ ≡ b → enter (Op.of OwnOf) s₃ q (out b′)
          → enter (G b′) (q ⊕ [ ix 1 ]) Y (out (Tg b x′)) → Reach M4.JoinT Y (out (Tg b x′)) → Level Own′ g Y (Tg b x′)
    own-b _ {Y = Y} {x′} refl o r rch with of-at b o
    ... | refl with s-tag r
    ...   | x , ex , y , eq , ry , jy , rr , dn =
      x , ex , y , eq , ry , jy , rr , λ r′ jk KY → tr↓ Y (Tg b x′) rch (M4.lane o tt (dn r′ jk KY , under-J jk) (λ ()) tt) KY

    s-own : ∀ {Y x′} → Own′ Y (out (Tg b x′)) → Level Own′ g Y (Tg b x′)
    s-own (M4.lane {a = b′} o _ (r , _) _ _ , rch) = own-b b′ (noG r) o r rch
    s-own (M4.run () _ , _)

    -- The concat: the branches first.
    private module B3 = Bounded 1 C (enter (Op.of (true ∷ false ∷ [])) S₂)

    Cat′ : EmissionSet (Maybe (Input B))
    Cat′ = enter (Op.flatMap (mergeᶠ (just 1)) C (Op.of (true ∷ false ∷ []))) S₂

    cat-first : ∀ {q i s Y x′} → enter (Op.of (true ∷ false ∷ [])) S₂ q (out true) → B3.Indexed q → B3.Sub i q s true
              → enter (C true) s Y (out (Tg b x′)) → Reach B3.JoinT Y (out (Tg b x′)) → Level Cat′ g Y (Tg b x′)
    cat-first {Y = Y} {x′} o ixd sb r rch with Cat.first-sub C S₂ o sb
    ... | refl with l-tr (sym eqC) (s-own (subst (λ d → enter d s₃ Y (out (Tg b x′))) eqC r))
    ...   | x , ex , y , eq , ry , jy , rr , dn =
      x , ex , y , eq , ry , jy , rr , λ {k} r′ jk KY →
        tr↓ Y (Tg b x′) rch (B3.lane o ixd (_ , s₃ , sb , dn r′ jk KY , ≺-trans {s₃} {J} {k ⊕ [ sub J ]} s₃≺J (under-J jk)) (λ ()) tt) KY

    s-cat : ∀ {Y x′} → Cat′ Y (out (Tg b x′)) → Level Cat′ g Y (Tg b x′)
    s-cat (B3.lane {a = true} o ixd (_ , _ , sb , r , _) _ _ , rch) = cat-first o ixd sb r rch
    s-cat (B3.lane {a = false} _ _ (_ , _ , _ , r , _) _ _ , _)  = ⊥-elim (noC r)
    s-cat (B3.run () _ , _)

    -- The trackers and the flatMap's own: the second.
    private module M2 = Merge F (enter (Op.of (true ∷ false ∷ [])) P)

    Fed′ : EmissionSet (Maybe (Input B))
    Fed′ = enter (Op.flatMap (mergeᶠ nothing) F (Op.of (true ∷ false ∷ []))) P

    fed-own : ∀ {Y x′} → enter (F false) S₂ Y (out (Tg b x′)) → Level (enter (F false) S₂) g Y (Tg b x′)
    fed-own {Y} {x′} r = l-tr (sym eqF) (s-cat (subst (λ d → enter d S₂ Y (out (Tg b x′))) eqF r))

    s-fed : ∀ {Y x′} → Fed′ Y (out (Tg b x′)) → Level Fed′ g Y (Tg b x′)
    s-fed (M2.lane {a = true} _ _ (r , _) _ _ , _) = ⊥-elim (noF r)
    s-fed {Y} {x′} (M2.lane {a = false} o@(on-out at-out , _) _ (r , _) _ _ , rch) with fed-own r
    ... | x , ex , y , eq , ry , jy , rr , dn =
      x , ex , y , eq , ry , jy , rr , λ {k} r′ jk KY →
        tr↓ Y (Tg b x′) rch (M2.lane o tt (dn r′ jk KY , ≺-trans {S₂} {J} {k ⊕ [ sub J ]} S₂≺J (under-J jk)) (λ ()) tt) KY
    s-fed (M2.lane {a = false} (on-out (on-out ()) , _) _ _ _ _ , _)
    s-fed (M2.run () _ , _)

    private module TW = TakeWhile false going (enter (Op.flatMap (mergeᶠ nothing) F (Op.of (true ∷ false ∷ []))) P)

    split : ∀ {Y x′} → M′ Y (out (Tg b x′)) → Level M′ g Y (Tg b x′)
    split {Y} {x′} (TW.pass r _ nf , rch) with s-fed r
    ... | x , ex , y , eq , ry , jy , rr , dn =
      x , ex , y , eq , ry , jy , rr , λ {k} r′ jk KY →
        tr↓ Y (Tg b x′) rch (TW.pass (dn r′ jk KY) tt (λ { (q , a , rq , na , qK) → nf (q , a , rq , na , ≺-trans {q} {k ⊕ [ sub J ]} qK KY) })) KY
    split (TW.fail _ _ _ () , _)

    ------------------------------------------------------------------------
    -- The run

    -- WHAT THE TWO READERS HAVE MET: every branch row past the branch's
    -- cursor that the source shows lies past the source's cursor, and the
    -- source's cursor lies past the last branch row met.
    record Inv (cM cσ : Maybe Pos) : Set where
      field
        i1 : ∀ {k x} → σ k (out x) → After cσ k → M′ (k ⊕ [ sub J ]) (out (g x)) → After cM (k ⊕ [ sub J ])
        i2 : ∀ {y} → cσ ≡ just y → Σ (Ev (IE A)) (σ y) × (∀ {Z} → After cM Z → (y ⊕ [ sub J ]) ≺ Z)

    -- The branch row met next lies past the last one met.
    after-last : ∀ {cM y e} cσ → Inv cM cσ → σ y e → After cM (y ⊕ [ sub J ]) → After cσ y
    after-last nothing  _  _  _  = tt
    after-last (just y′) iv ry am with Inv.i2 iv refl
    ... | (_ , ry′) , f = lower Lσ ry ry′ (f am)

    -- Past the source's cursor, past the branch's.
    after-cσ : ∀ {cM q} cσ → Inv cM cσ → After cM q → After cσ q
    after-cσ nothing  _  _ = tt
    after-cσ {q = q} (just y) iv a = ≺-trans {y} {y ⊕ [ sub J ]} {q} (≺-ext y []) (proj₂ (Inv.i2 iv refl) a)

    -- Past a branch row met, both cursors there.
    iv-b : ∀ {y e} → σ y e → Inv (just (y ⊕ [ sub J ])) (just y)
    Inv.i1 (iv-b ry) rk yk _ = mono ry rk yk
    Inv.i2 (iv-b ry) refl    = (_ , ry) , λ z → z

    -- Past another row met, only the source's cursor moves: no branch row
    -- it shows lies there, since one event lies at a row.
    iv-other : ∀ {cM cσ q e} → Inv cM cσ → M′ q e → Least M′ cM q → brTag b e ≡ nothing → Inv (just q) cσ
    Inv.i1 (iv-other {q = q} {e} iv mq lst nl) {k} {x} rk ak mK
      with ≼-split {q} {k ⊕ [ sub J ]} (proj₂ lst mK tt (Inv.i1 iv rk ak mK))
    ... | inj₁ lt = lt
    ... | inj₂ eq = ⊥-elim (tagged b (subst (λ z → brTag b z ≡ nothing) (funcM (subst (λ z → M′ z e) eq mq) mK) nl))
    Inv.i2 (iv-other {q = q} iv mq lst nl) {y} eq with Inv.i2 iv eq
    ... | r , f = r , λ {Z} qZ → ≺-trans {y ⊕ [ sub J ]} {q} {Z} (f (proj₁ lst)) qZ

    tg-inj : ∀ {u v : IE B} → Tg b u ≡ Tg b v → u ≡ v
    tg-inj refl = refl

    -- THE BRANCH'S NEXT ROW, where the source's next row is the branch's:
    -- the branch's row it shows, reached, and the first past its cursor.
    next : ∀ {cM cσ q x′} → Inv cM cσ → M′ q (out (Tg b x′)) → Least M′ cM q
         → Σ Pos λ y → Σ (IE A) λ x → h x ≡ x′ × q ≡ y ⊕ [ sub J ] × Seen σ y (out x) × Least σ cσ y
    next {cσ = cσ} iv mq lst with split mq
    ... | x , ex , y , refl , ry , jy , rr , dn = y , x , tg-inj ex , refl , seen , after-last cσ iv ry (proj₁ lst) , least
      where
        seen : Seen σ y (out x)
        seen = (ry , λ c → Lawful.proper Lσ c ry) , row-few Lσ pastJ ry (reach-few {q = y ⊕ [ sub J ]} {e = out x} (λ {k} {e′} → tt) rr)

        least : ∀ {k e′} → σ k e′ → Visible e′ → After cσ k → y ≼ k
        least {k} {out x₀} rk _ ak ky = proj₂ lst mK tt (Inv.i1 iv rk ak mK) KY
          where
            KY = mono rk ry ky
            mK = dn rk (pastJ rk) KY
        least {e′ = end}   rk _ _ = Lawful.proper Lσ rk ry
        least {e′ = skip}  _ ()
        least {e′ = pin _} _ ()

    Runs : Maybe Pos → Maybe Pos → List (Pos × Ev (Maybe (Input B))) → Set
    Runs cM cσ rx = Σ _ λ rs → BProj b h J rx rs × Run σ cσ rs × Inv (cursor cM rx) (cursor cσ rs)

    mutual
      go : ∀ {cM rx} cσ → Run M′ cM rx → Inv cM cσ → Runs cM cσ rx
      go cσ Run.[] iv = [] , FL.[] , Run.[] , iv
      go cσ (Run._∷_ {e = e} row rest) iv = step cσ (bview b e) row rest iv

      step : ∀ {cM q e rx} cσ → BView b e → Seen M′ q e × Visible e × Least M′ cM q → Run M′ (just q) rx → Inv cM cσ
           → Runs cM cσ ((q , e) ∷ rx)
      step cσ (isB x)   (sn , _ , lst) rest iv = b-step cσ (proj₁ (proj₁ sn)) lst rest iv
      step cσ (notB nl) (sn , _ , lst) rest iv with go cσ rest (iv-other iv (proj₁ (proj₁ sn)) lst nl)
      ... | rs , pr , run , iv′ = rs , drop nl pr , run , iv′

      b-step : ∀ {cM q x′ rx} cσ → M′ q (out (Tg b x′)) → Least M′ cM q → Run M′ (just q) rx → Inv cM cσ
             → Runs cM cσ ((q , out (Tg b x′)) ∷ rx)
      b-step cσ mq lst rest iv with next iv mq lst
      ... | y , x , refl , refl , seen , least with go (just y) rest (iv-b (proj₁ (proj₁ seen)))
      ...   | rs , pr , run , iv′ = (y , out x) ∷ rs , keep pr , (seen , tt , least) Run.∷ run , iv′

    -- THE BRANCH'S ROWS A RUN OF THE SOURCE MEETS ARE A RUN OF THE BRANCH.
    run′ : ∀ {rx} → Run M′ nothing rx → Runs nothing nothing rx
    run′ r = go nothing r (record { i1 = λ _ _ _ → tt ; i2 = λ () })

    ------------------------------------------------------------------------
    -- Shown

    -- An of's rows lie past its subscription.
    of-past : ∀ {X : Set} s (xs : List X) {k e} → enter (Op.of xs) s k e → s ≺ k
    of-past {X} s xs (r , _) = rows 0 xs (of-in s 0 xs r)
      where
        rows : ∀ i (ys : List X) {k} → k ∈ of-rows s i ys → s ≺ k
        rows i []       (here refl) = ≺-ext s []
        rows i (_ ∷ _)  (here refl) = ≺-ext s []
        rows i (_ ∷ ys) (there m)   = rows (suc i) ys m

    -- The flatMap's own branches' rows lie past their outer's subscription.
    own-past : ∀ {k e} → Own′ k e → s₃ ≺ k
    own-past (M4.val {q} o , _)                    = ≺-trans {s₃} {q} {q ⊕ [ ix 0 ]} (of-past s₃ _ o) (≺-ext q [])
    own-past (M4.step o , _)                       = of-past s₃ _ o
    own-past (M4.opin o , _)                       = of-past s₃ _ o
    own-past (M4.oend o _ , _)                     = of-past s₃ _ o
    own-past (M4.opass o _ , _)                    = of-past s₃ _ o
    own-past (M4.lane {q} {k = k} o _ (_ , lt) _ _ , _) = ≺-trans {s₃} {q} {k} (of-past s₃ _ o) (≺-trans {q} {q ⊕ [ ix 1 ]} {k} (≺-ext q []) lt)
    own-past (M4.lend {q} {c = c} o _ (_ , lt) _ _ _ , _) = ≺-trans {s₃} {q} {c} (of-past s₃ _ o) (≺-trans {q} {q ⊕ [ ix 1 ]} {c} (≺-ext q []) lt)
    own-past (M4.lpass {q} {c = c} o _ (_ , lt) _ _ _ , _) = ≺-trans {s₃} {q} {c} (of-past s₃ _ o) (≺-trans {q} {q ⊕ [ ix 1 ]} {c} (≺-ext q []) lt)
    own-past (M4.hand {q} {c = c} o _ (_ , lt) _ () , _)
    own-past (M4.left {q} {k = k} o _ (_ , lt) _ _ , _) = ≺-trans {s₃} {q} {k} (of-past s₃ _ o) (≺-trans {q} {q ⊕ [ ix 1 ]} {k} (≺-ext q []) lt)
    own-past (M4.run () _ , _)
    own-past (M4.rend () _ _ , _)
    own-past (M4.rpass () _ _ , _)
    own-past (M4.rhand () _ , _)

    -- The concat's rows lie past its outer's subscription.
    cat-past : ∀ {k e} → Cat′ k e → S₂ ≺ k
    cat-past (B3.val {q} o , _)  = ≺-trans {S₂} {q} {q ⊕ [ ix 0 ]} (of-past S₂ _ o) (≺-ext q [])
    cat-past (B3.step o , _)     = of-past S₂ _ o
    cat-past (B3.opin o , _)     = of-past S₂ _ o
    cat-past (B3.oend o _ , _)   = of-past S₂ _ o
    cat-past (B3.opass o _ , _)  = of-past S₂ _ o
    cat-past (B3.lane {q} {k = k} o _ (_ , s , (_ , st) , (_ , sk)) _ _ , _) =
      ≺-trans {S₂} {q} {k} (of-past S₂ _ o) (≺-trans {q} {s} {k} (LJ.Join.BoundedJ.starts-past P 1 st) sk)
    cat-past (B3.lend {q} {c = c} o _ (_ , s , (_ , st) , (_ , sc)) _ _ _ , _) =
      ≺-trans {S₂} {q} {c} (of-past S₂ _ o) (≺-trans {q} {s} {c} (LJ.Join.BoundedJ.starts-past P 1 st) sc)
    cat-past (B3.lpass {q} {c = c} o _ (_ , s , (_ , st) , (_ , sc)) _ _ _ , _) =
      ≺-trans {S₂} {q} {c} (of-past S₂ _ o) (≺-trans {q} {s} {c} (LJ.Join.BoundedJ.starts-past P 1 st) sc)
    cat-past (B3.hand {q} {c = c} o _ (_ , s , (_ , st) , (_ , sc)) _ _ , _) =
      ≺-trans {S₂} {q} {c ⊕ [ ix 0 ]} (of-past S₂ _ o) (≺-trans {q} {s} {c ⊕ [ ix 0 ]} (LJ.Join.BoundedJ.starts-past P 1 st) (≺-trans {s} {c} {c ⊕ [ ix 0 ]} sc (≺-ext c [])))
    cat-past (B3.left {q} {k = k} o _ (_ , s , (_ , st) , (_ , sk)) _ _ , _) =
      ≺-trans {S₂} {q} {k} (of-past S₂ _ o) (≺-trans {q} {s} {k} (LJ.Join.BoundedJ.starts-past P 1 st) sk)
    cat-past (B3.run () _ , _)
    cat-past (B3.rend () _ _ , _)
    cat-past (B3.rpass () _ _ , _)
    cat-past (B3.rhand () _ , _)

    o₃ : enter (Op.of OwnOf) s₃ q₃ (out b)
    o₃ = of-own b s₃

    o₂ : enter (Op.of (true ∷ false ∷ [])) S₂ q₂ (out true)
    o₂ = at-out , of-reach S₂ 0 (true ∷ false ∷ []) {q₂} {out true}

    o₁ : enter (Op.of (true ∷ false ∷ [])) P q₁ (out false)
    o₁ = on-out at-out , of-reach P 0 (true ∷ false ∷ []) {q₁} {out false}

    ixd : B3.Indexed q₂
    ixd = 0 , true , Values.first o₂ (λ {k} {b} x → Cat.min0 C S₂ {k} {b} x)

    sb₀ : B3.Sub 0 q₂ s₃ true
    sb₀ = proj₂ (proj₂ ixd) , B3.room (s≤s z≤n)

    module Rows (dpast : ∀ {k e} → T1 k e → J ≺ k) where

      m4-lane : ∀ {k e} → T1 k e → LaneOf G q₃ b k e
      m4-lane {k} {e} t = subst (λ d → enter d J k e) (sym eqG) t , dpast t

      b3-lane : ∀ {k e} → Own′ k e → B3.Lane q₂ true k e
      b3-lane {k} {e} r = 0 , s₃ , sb₀ , subst (λ d → enter d s₃ k e) (sym eqC) r , own-past r

      m2-lane : ∀ {k e} → Cat′ k e → LaneOf F q₁ false k e
      m2-lane {k} {e} r = subst (λ d → enter d S₂ k e) (sym eqF) r , cat-past r

      m4-row : ∀ {k e} → T1 k e → ¬ ¬ Σ _ λ e′ → M4.JoinT k e′ × Same e e′
      m4-row {e = out _} t ¬j = ¬j (_ , M4.lane o₃ tt (m4-lane t) (λ ()) tt , same)
      m4-row {e = skip}  t ¬j = ¬j (_ , M4.lane o₃ tt (m4-lane t) (λ ()) tt , same)
      m4-row {e = pin _} t ¬j = ¬j (_ , M4.lane o₃ tt (m4-lane t) (λ ()) tt , same)
      m4-row {k} {end}   t    =
        em {P = M4.Done k} (λ d ¬j → ¬j (_ , M4.lend o₃ tt (m4-lane t) (λ ()) (λ ()) d , same))
                           (λ nd ¬j → ¬j (_ , M4.lpass o₃ tt (m4-lane t) (λ ()) (λ ()) nd , hush))

      b3-row : ∀ {k e} → Own′ k e → ¬ ¬ Σ Pos λ z → Σ _ λ e′ → B3.JoinT z e′ × Moved k e z e′
      b3-row {e = out _} r ¬j = ¬j (_ , _ , B3.lane o₂ ixd (b3-lane r) (λ ()) tt , kept same)
      b3-row {e = skip}  r ¬j = ¬j (_ , _ , B3.lane o₂ ixd (b3-lane r) (λ ()) tt , kept same)
      b3-row {e = pin _} r ¬j = ¬j (_ , _ , B3.lane o₂ ixd (b3-lane r) (λ ()) tt , kept same)
      b3-row {k} {end}   r    =
        em {P = B3.Queued k} (λ h′ ¬j → ¬j (_ , _ , B3.hand o₂ ixd (b3-lane r) (λ ()) h′ , handed refl)) λ nh →
        em {P = B3.Done k} (λ d ¬j → ¬j (_ , _ , B3.lend o₂ ixd (b3-lane r) (λ ()) nh d , kept same))
                           (λ nd ¬j → ¬j (_ , _ , B3.lpass o₂ ixd (b3-lane r) (λ ()) nh nd , kept hush))

      m2-row : ∀ {k e} → Cat′ k e → ¬ ¬ Σ _ λ e′ → M2.JoinT k e′ × Same e e′
      m2-row {e = out _} r ¬j = ¬j (_ , M2.lane o₁ tt (m2-lane r) (λ ()) tt , same)
      m2-row {e = skip}  r ¬j = ¬j (_ , M2.lane o₁ tt (m2-lane r) (λ ()) tt , same)
      m2-row {e = pin _} r ¬j = ¬j (_ , M2.lane o₁ tt (m2-lane r) (λ ()) tt , same)
      m2-row {k} {end}   r    =
        em {P = M2.Done k} (λ d ¬j → ¬j (_ , M2.lend o₁ tt (m2-lane r) (λ ()) (λ ()) d , same))
                           (λ nd ¬j → ¬j (_ , M2.lpass o₁ tt (m2-lane r) (λ ()) (λ ()) nd , hush))

      -- THE BRANCH'S ROWS UP TO A SOURCE VALUE ARE SHOWN, given how the
      -- chain below the tag shows its own.  Every level the source's
      -- reader passes through is finite, so a branch row lifts through
      -- each, the concat handing a lane's end on one step down.  A
      -- hand-off that would pass the value is the value itself.
      -- Up to any position the source's reader has not failed by.
      module Shown₀ (fM4 : Finite M4.JoinT) (fB3 : Finite B3.JoinT) (fM2 : Finite M2.JoinT) (fTW : Finite TW.TakeT)
                    {q} (nfq : ¬ TW.Failed q)
                    (dshow : ∀ {y e} → σ y e → Σ _ λ e₁ → T1 (y ⊕ [ sub J ]) e₁ × K b e₁ × (∀ {x} → e ≡ out x → e₁ ≡ out (g x))) where
        open RawMonad (¬¬-Monad {lzero}) using (_>>=_; pure)

        nf-mono : ∀ {r k} → r ≼ k → ¬ TW.Failed k → ¬ TW.Failed r
        nf-mono {r} {k} rk nk (w , b′ , x , nb , wr) = nk (w , b′ , x , nb , ≺-≼-≺ {w} {r} {k} wr rk)

        tw-lift : ∀ {z e} → K b e → Fed′ z e → z ≼ q → TW.TakeT z e
        tw-lift (kout x) r zq = TW.pass r tt (nf-mono zq nfq)
        tw-lift kskip    r zq = TW.step r (nf-mono zq nfq)
        tw-lift kend     r zq = TW.tend r (nf-mono zq nfq)

        -- Past the concat: the source's row there.
        past-cat : ∀ {z e} → K b e → Cat′ z e → z ≼ q → ¬ ¬ Σ _ λ e′ → M′ z e′ × Same e e′
        past-cat k t3 zq =
          m2-row t3 >>= λ (e′ , u4 , s) →
          pure (e′ , full fTW (tw-lift (same-K s k) (full fM2 u4) zq) , s)

        Lifted : Pos → Ev (Maybe (Input B)) → Set
        Lifted Y e = Σ Pos λ z → Σ _ λ e″ → M′ z e″ × Step Y z × z ≼ q × (∀ {v} → e ≡ out v → z ≡ Y × e″ ≡ out v)

        handed-on : ∀ {Y e z e′} → (Y ≡ q → ¬ ¬ Σ _ λ e″ → M′ q e″) → K b e → Moved Y e z e′ → B3.JoinT z e′ → Y ≼ q → ¬ ¬ Lifted Y e
        handed-on _ k (kept s) u3 Yq =
          past-cat (same-K s k) (full fB3 u3) Yq >>= λ (e″ , t5 , s′) →
          pure (_ , e″ , t5 , inj₁ refl , Yq , λ {_} eq → refl , same-out s′ (same-out s eq))
        handed-on {Y} atq k (handed refl) u3 Yq with ≼-split {Y} {q} Yq
        ... | inj₁ lt =
          past-cat kskip (full fB3 u3) zq >>= λ (e″ , t5 , _) →
          pure (_ , e″ , t5 , inj₂ refl , zq , λ {_} ())
          where
            zq : (Y ⊕ [ ix 0 ]) ≼ q
            zq = step-≼ {Y} {Y ⊕ [ ix 0 ]} {q} (inj₂ refl) lt
        ... | inj₂ eq = atq eq >>= λ (e″ , mq) → pure (q , e″ , mq , inj₁ (sym eq) , ≼-refl {q} , λ {_} ())

        lifted : ∀ {Y e} → (Y ≡ q → ¬ ¬ Σ _ λ e″ → M′ q e″) → K b e → T1 Y e → Y ≼ q → ¬ ¬ Lifted Y e
        lifted atq k t1 Yq =
          m4-row t1 >>= λ (e₂ , u2 , s) →
          b3-row (full fM4 u2) >>= λ (z , e₃ , u3 , mv) →
          handed-on atq (same-K s k) mv u3 Yq >>= λ (z′ , e″ , t5 , st , zq , pr) →
          pure (z′ , e″ , t5 , st , zq , λ {_} eq → pr (same-out s eq))

        -- A BRANCH ROW AT OR BEFORE THE POSITION, as the source shows it,
        -- given a source row there should the branch row land on it.
        shown-at : ∀ {y e} → ((y ⊕ [ sub J ]) ≡ q → ¬ ¬ Σ _ λ e″ → M′ q e″) → σ y e → (y ⊕ [ sub J ]) ≼ q
                 → ¬ ¬ Σ Pos λ z → Σ _ λ e″ → M′ z e″ × Step (y ⊕ [ sub J ]) z × z ≼ q × (∀ {x} → e ≡ out x → z ≡ y ⊕ [ sub J ] × e″ ≡ out (g x))
        shown-at atq ry Yq with dshow ry
        ... | e₁ , t1 , k1 , o1 =
          lifted atq k1 t1 Yq >>= λ (z , e″ , t5 , st , zq , pr) →
          pure (z , e″ , t5 , st , zq , λ {_} eq → pr (o1 eq))

        -- A BRANCH ROW STRICTLY BEFORE THE POSITION.
        shown-before : ∀ {y e} → σ y e → (y ⊕ [ sub J ]) ≺ q
                     → ¬ ¬ Σ Pos λ z → Σ _ λ e″ → M′ z e″ × Step (y ⊕ [ sub J ]) z × z ≼ q × (∀ {x} → e ≡ out x → z ≡ y ⊕ [ sub J ] × e″ ≡ out (g x))
        shown-before {y} ry Yq = shown-at (λ eq → ⊥-elim (≺-irrefl {q} (subst (_≺ q) eq Yq))) ry (≺→≼ {y ⊕ [ sub J ]} {q} Yq)

        -- AT THE POSITION, PAST THE SOURCE'S CURSOR, with every visible
        -- source row past that cursor at or past it: the branch's cursor
        -- lies before it, and no branch value past that cursor shows
        -- before it.
        gap₀ : ∀ {cM cσ} → Inv cM cσ → After cM q → (∀ {k e} → M′ k e → Visible e → After cM k → q ≼ k)
             → After cσ q × (∀ {y x} → σ y (out x) → After cσ y → q ≼ (y ⊕ [ sub J ]))
        gap₀ {cM} {cσ} iv aq lq = after-cσ cσ iv aq , least
          where
            least : ∀ {y x} → σ y (out x) → After cσ y → q ≼ (y ⊕ [ sub J ])
            least {y} {x} ry ay Yq = shown-before ry Yq λ { (_ , _ , m′ , _ , _ , ev) → met (ev refl) m′ }
              where
                met : ∀ {z e″} → z ≡ y ⊕ [ sub J ] × e″ ≡ out (g x) → M′ z e″ → ⊥
                met (refl , refl) m′ = lq m′ tt (Inv.i1 iv ry ay m′) Yq

      -- At a source value.
      module Shown (fM4 : Finite M4.JoinT) (fB3 : Finite B3.JoinT) (fM2 : Finite M2.JoinT) (fTW : Finite TW.TakeT)
                   {q a} (mq : M′ q (out a))
                   (dshow : ∀ {y e} → σ y e → Σ _ λ e₁ → T1 (y ⊕ [ sub J ]) e₁ × K b e₁ × (∀ {x} → e ≡ out x → e₁ ≡ out (g x))) where
        open RawMonad (¬¬-Monad {lzero}) using (pure)

        nf-of : ∀ {q a} → TW.TakeT q (out a) → ¬ TW.Failed q
        nf-of (TW.pass _ _ nf)   = nf
        nf-of (TW.fail _ _ _ ())

        module S₀ = Shown₀ fM4 fB3 fM2 fTW (nf-of (proj₁ mq)) dshow
        open S₀

        -- A BRANCH ROW AT OR BEFORE THE SOURCE'S VALUE, as the source shows it.
        shown′ : ∀ {y e} → σ y e → (y ⊕ [ sub J ]) ≼ q
               → ¬ ¬ Σ Pos λ z → Σ _ λ e″ → M′ z e″ × Step (y ⊕ [ sub J ]) z × z ≼ q × (∀ {x} → e ≡ out x → z ≡ y ⊕ [ sub J ] × e″ ≡ out (g x))
        shown′ = shown-at (λ _ → pure (out a , mq))

    ------------------------------------------------------------------------
    -- The branch's next row, past a run met

    -- Where the source's reader of the branch shows each branch row before
    -- one of its values, and no source value lies under a branch row before
    -- the reader joins it.
    module Next (shown : ∀ {y e q a} → σ y e → M′ q (out a) → (y ⊕ [ sub J ]) ≼ q
                         → ¬ ¬ Σ Pos λ z → Σ (Ev (Maybe (Input B))) λ e″ → M′ z e″ × Step (y ⊕ [ sub J ]) z × z ≼ q
                           × (∀ {x} → e ≡ out x → z ≡ y ⊕ [ sub J ] × e″ ≡ out (g x)))
                (under : ∀ {y e q a} → σ y e → M′ q (out a) → y ≺ q → (y ⊕ [ sub J ]) ≼ q) where

      -- WHERE THE SOURCE'S NEXT ROW IS NOT THE BRANCH'S, no branch value
      -- lies before it past the branch's cursor, as the source would have
      -- met it first.
      gap : ∀ {cM cσ q a rx₂} → Inv cM cσ → Run M′ cM ((q , out a) ∷ rx₂) → brTag b (out a) ≡ nothing
          → After cσ q × (∀ {y x} → σ y (out x) → After cσ y → q ≼ y)
      gap {cM} {cσ} {q} {a} iv ((((mq , _) , _) , _ , aft , lst) Run.∷ _) nl = after-cσ cσ iv aft , least
        where
          least : ∀ {y x} → σ y (out x) → After cσ y → q ≼ y
          least {y} {x} ry ay yq = shown ry mq J≼ λ { (_ , _ , m′ , _ , _ , ev) → met (ev refl) m′ }
            where
              J≼ : (y ⊕ [ sub J ]) ≼ q
              J≼ = under ry mq yq
              met : ∀ {z e″} → z ≡ y ⊕ [ sub J ] × e″ ≡ out (g x) → M′ z e″ → ⊥
              met (refl , refl) m′ with ≼-split {y ⊕ [ sub J ]} {q} J≼
              ... | inj₁ lt = lst m′ tt (Inv.i1 iv ry ay m′) lt
              ... | inj₂ eq = tagged b (subst (λ z → brTag b z ≡ nothing) (funcM mq (subst (λ z → M′ z (out (g x))) eq m′)) nl)

      -- Where the source's next row is not the branch's, the branch's end
      -- before it has no value after it.
      end-gap : ∀ {c q} → (∀ {y x} → σ y (out x) → After c y → q ≼ y)
              → ∀ {y} → σ y end → After c y → q ≼ y ⊎ (∀ {k x} → σ k (out x) → After c k → y ≼ k)
      end-gap {c} {q} outl {y} _ _ with y <ᵖ q in yq
      ... | true  = inj₂ λ {k} rk ak ky → outl rk ak (≺-trans {k} {y} {q} ky (Equivalence.from T-≡ yq))
      ... | false = inj₁ λ ()

      -- A position the branch's next value lies no earlier than, nor its
      -- end unless no value follows it.
      NextAt : Maybe Pos → Pos → Set
      NextAt c w = After c w × (∀ {y x} → σ y (out x) → After c y → w ≼ y)
                 × (∀ {y} → σ y end → After c y → w ≼ y ⊎ (∀ {k x} → σ k (out x) → After c k → y ≼ k))

      -- THE BRANCH'S NEXT ROW, past the run met before the source's next
      -- row: at that row, or the branch's row it shows.
      next-at : ∀ {rx₁ q a rx₂} → Runs nothing nothing rx₁ → Run M′ (cursor nothing rx₁) ((q , out a) ∷ rx₂) → BView b (out a)
              → Σ _ λ rs → BProj b h J rx₁ rs × Run σ nothing rs × Σ Pos λ w → (w ≡ q ⊎ q ≡ w ⊕ [ sub J ]) × NextAt (cursor nothing rs) w
      next-at (rs , pr , mr , iv) ((sn , _ , lst) Run.∷ _) (isB x) with next iv (proj₁ (proj₁ sn)) lst
      ... | y , _ , refl , refl , _ , af , least =
        rs , pr , mr , y , inj₂ refl , af , (λ ry ay → least ry tt ay) , (λ ry ay → inj₁ (least ry tt ay))
      next-at {q = q} (rs , pr , mr , iv) rn (notB nl) with gap iv rn nl
      ... | af , outl = rs , pr , mr , q , inj₁ refl , af , outl , end-gap {c = cursor nothing rs} outl

      -- With no end next, the branch's next visible row lies past `w`.
      idle-least : ∀ {c w} → (∀ {y} → σ y end → After c y → (∀ {k x} → σ k (out x) → After c k → y ≼ k) → ⊥)
                 → (∀ {y x} → σ y (out x) → After c y → w ≼ y)
                 → (∀ {y} → σ y end → After c y → w ≼ y ⊎ (∀ {k x} → σ k (out x) → After c k → y ≼ k))
                 → ∀ {y e′} → σ y e′ → Visible e′ → After c y → w ≼ y
      idle-least _    outl _    {e′ = out _} ry _ ay = outl ry ay
      idle-least shut _    endl {e′ = end}   ry _ ay with endl ry ay
      ... | inj₁ h′  = h′
      ... | inj₂ all = ⊥-elim (shut ry ay all)
