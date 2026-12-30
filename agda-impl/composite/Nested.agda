{-# OPTIONS --safe --guardedness #-}

-- LANES NESTED EITHER WAY: `s.pipe(mergeMap(f), mergeMap(g))` and
-- `s.pipe(mergeMap(a => f(a).pipe(mergeMap(g))))` subscribe each `f a`
-- and each `g b` at one position, so they are one set of rows.  Below a
-- point either of them reaches, neither hides a row of any part, so each
-- row of the one is found in the other part by part; and an end is shown
-- where the last part ends, whichever level tells it.
module composite.Nested where

open import Data.Empty using (⊥-elim)
open import Data.List using ([]; [_])
open import Data.List.Relation.Unary.All using ([])
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; ix; _⊕_; tick)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Den; _≺_; _≼_; Few; Truncate; Ended; LaneOf; enter;
  module Joining)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Modulus using (≼-split; ≺-irrefl; ≺→≼; ≼-refl; ≺-trans; ≺-ext; ≺-≼-≺; ≼-≺-≺; ≼-trans)
open import denotation.Laws.Shows using (few-down; few-via)
open import denotation.Read using (Visible)
open import simultaneous.Layers using (inv-at)
open import simultaneous.Relations using (events)
open import simultaneous.SObs using (SObs; plain)
open import composite.Merged using (module Merged; Quiet; whole; reached; val-end)
open import composite.Operators using (mergeMap)
open import composite.Reading using (module Total; carries; at-root)
open import composite.Runs using (_≈_)

-- One set of visible rows: one program.
same-visible : ∀ {A} (s t : SObs [] A) → (∀ {q e} → events s q e → Visible e → events t q e) → (∀ {q e} → events t q e → Visible e → events s q e) → s ≈ t
same-visible s t to fro = carries s t (cong tick) T.there-on , carries t s (λ m → sym (cong tick m)) T.back-on
  where module T = Total {M = _≡_} (λ x vi → _ , refl , to x vi) (λ y vi → _ , refl , fro y vi) (λ { refl refl → id , id })

module Nest {A B C : Set} (g : B → SObs [] C) (f : A → SObs [] B) (s : SObs [] A) where

  -- The left nesting's inner merge, its outer, and the right's.
  module MI = Merged f s at-root
  module ML = Merged g (mergeMap f s) at-root
  module MR = Merged (λ a → mergeMap g (f a)) s at-root

  -- A lane of the right nesting, itself a merge.
  module MK {q a} (x : MI.o q (out a)) = Merged g (f a) (MI.ok-lane x)

  L R : EmissionSet C
  L = ML.JoinT
  R = MR.JoinT

  private
    begun : ∀ {X Y : Set} (G : X → Den Y) {q a k e} → LaneOf G q a k e → q ≺ k
    begun _ {q} {k = k} (_ , lt) = ≺-trans {q} {q ⊕ [ ix 1 ]} {k} (≺-ext q []) lt

    ended-ends : ∀ {X} {t : EmissionSet X} {c d} → Ended t c → c ≼ d → Ended t d
    ended-ends {c = c} {d} (c₀ , y , le) cd = c₀ , y , ≼-trans {c₀} {c} {d} le cd

  ------------------------------------------------------------------------
  -- Few rows of the left

  module OfLeft {v} (fl : Few L v) where
    fi : Few MI.JoinT v
    fi = whole MI.shows (ML.few-outer fl)

    up : ∀ {k e} → MI.JoinT k e → k ≼ v → ML.o k e
    up x le = reached fi le x

    quiet : ∀ {k e} → MI.JoinT k e → Quiet e → k ≼ v → ¬ ¬ Σ (Ev C) (L k)
    quiet x qu le ¬r = ML.quiet-outer (up x le) qu λ (_ , y , _) → ¬r (_ , y)

    -- Each row of a right lane is where a row of the left is.
    inner : ∀ {q a k e} (x : MI.o q (out a)) → MK.JoinT x k e → k ≼ v → ¬ ¬ Σ (Ev C) (L k)
    inner {k = k} x = go
      where
        plainly : ∀ {k e} → enter (MI.F _) _ k e → Quiet e → k ≼ v → ¬ ¬ Σ (Ev C) (L k)
        plainly y qu le ¬r = MI.quiet-lane x (MI.past x y) qu λ (_ , z , qu′) → quiet z qu′ le ¬r

        value : ∀ {q₁ b} → enter (MI.F _) _ q₁ (out b) → q₁ ≼ v → ML.o q₁ (out b)
        value y le = up (MI.J.lane x tt (MI.past x y) (λ ()) tt) le

        early : ∀ {q₁ k} → q₁ ≺ k → k ≼ v → q₁ ≼ v
        early {q₁} {k} lt le = ≺→≼ {q₁} {v} (≺-≼-≺ {q₁} {k} {v} lt le)

        under : ∀ {q₁ b k e} → enter (MI.F _) _ q₁ (out b) → LaneOf ML.F q₁ b k e → k ≼ v → ¬ ¬ Σ (Ev C) (L k)
        under y l le = ML.lane-row (value y (early (begun ML.F l) le)) l

        go : ∀ {k e} → MK.JoinT x k e → k ≼ v → ¬ ¬ Σ (Ev C) (L k)
        go (Joining.val {q = q₁} y) le ¬r = ¬r (_ , ML.J.val (value y (early (≺-ext q₁ []) le)))
        go (Joining.step y) le              = plainly y tt le
        go (Joining.opin y) le              = plainly y tt le
        go (Joining.oend y _) le            = plainly y tt le
        go (Joining.opass y _) le           = plainly y tt le
        go (Joining.lane y _ l _ _) le      = under y l le
        go (Joining.lend y _ l _ _ _) le    = under y l le
        go (Joining.lpass y _ l _ _ _) le   = under y l le
        go (Joining.left y _ l _ _) le      = under y l le
        go (Joining.hand _ _ _ _ ()) _
        go (Joining.run () _) _
        go (Joining.rend () _ _) _
        go (Joining.rpass () _ _) _
        go (Joining.rhand () _) _

    to-left : ∀ {k e} → R k e → k ≼ v → ¬ ¬ Σ (Ev C) (L k)
    to-left (Joining.val x) le              = quiet (MI.J.val x) tt le
    to-left (Joining.step x) le ¬r          = MI.quiet-outer x tt λ (_ , y , qu) → quiet y qu le ¬r
    to-left (Joining.opin x) le ¬r          = MI.quiet-outer x tt λ (_ , y , qu) → quiet y qu le ¬r
    to-left (Joining.oend x _) le ¬r        = MI.quiet-outer x tt λ (_ , y , qu) → quiet y qu le ¬r
    to-left (Joining.opass x _) le ¬r       = MI.quiet-outer x tt λ (_ , y , qu) → quiet y qu le ¬r
    to-left (Joining.lane x _ l _ _) le     = inner x (proj₁ (proj₁ l)) le
    to-left (Joining.lend x _ l _ _ _) le   = inner x (proj₁ (proj₁ l)) le
    to-left (Joining.lpass x _ l _ _ _) le  = inner x (proj₁ (proj₁ l)) le
    to-left (Joining.left x _ l _ _) le     = inner x (proj₁ (proj₁ l)) le
    to-left (Joining.hand _ _ _ _ ()) _
    to-left (Joining.run () _) _
    to-left (Joining.rend () _ _) _
    to-left (Joining.rpass () _ _) _
    to-left (Joining.rhand () _) _

    few-right : Few R v
    few-right = few-via (λ {k} x lt → to-left x (≺→≼ {k} {v} lt)) fl

  ------------------------------------------------------------------------
  -- Few rows of the right

  module OfRight {v} (fr : Few R v) where
    fk : ∀ {q a} (x : MI.o q (out a)) → Few (MK.JoinT x) v
    fk x = whole (MK.shows x) (few-via (λ y _ → MR.lane-row x (MR.past x y)) fr)

    across : ∀ {q a k e} (x : MI.o q (out a)) → MK.JoinT x k e → k ≼ v → LaneOf MR.F q a k e
    across x y le = MR.past x (reached (fk x) le y)

    inside : ∀ {q a k e} (x : MI.o q (out a)) → MK.JoinT x k e → k ≼ v → ¬ ¬ Σ (Ev C) (R k)
    inside x y le = MR.lane-row x (across x y le)

    quiet : ∀ {k e} → MI.JoinT k e → Quiet e → k ≼ v → ¬ ¬ Σ (Ev C) (R k)
    quiet (Joining.val x) _ _ ¬r               = ¬r (_ , MR.J.val x)
    quiet (Joining.step x) _ _ ¬r              = MR.quiet-outer x tt λ (_ , y , _) → ¬r (_ , y)
    quiet (Joining.opin x) _ _ ¬r              = MR.quiet-outer x tt λ (_ , y , _) → ¬r (_ , y)
    quiet (Joining.oend x _) _ _ ¬r            = MR.quiet-outer x tt λ (_ , y , _) → ¬r (_ , y)
    quiet (Joining.opass x _) _ _ ¬r           = MR.quiet-outer x tt λ (_ , y , _) → ¬r (_ , y)
    quiet (Joining.lane x _ l _ _) qu le ¬r    = MK.quiet-outer x (proj₁ l) qu λ (_ , y , _) → inside x y le ¬r
    quiet (Joining.lend x _ l _ _ _) _ le ¬r   = MK.quiet-outer x (proj₁ l) tt λ (_ , y , _) → inside x y le ¬r
    quiet (Joining.lpass x _ l _ _ _) _ le ¬r  = MK.quiet-outer x (proj₁ l) tt λ (_ , y , _) → inside x y le ¬r
    quiet (Joining.left x _ l _ _) _ le ¬r     = MK.quiet-outer x (proj₁ l) tt λ (_ , y , _) → inside x y le ¬r
    quiet (Joining.hand _ _ _ _ ()) _ _
    quiet (Joining.run () _) _ _
    quiet (Joining.rend () _ _) _ _
    quiet (Joining.rpass () _ _) _ _
    quiet (Joining.rhand () _) _ _

    value : ∀ {q b} → MI.JoinT q (out b) → Σ Pos λ q₀ → Σ A λ a → Σ (MI.o q₀ (out a)) λ x → MK.o x q (out b)
    value (Joining.lane x _ l _ _) = _ , _ , x , proj₁ l
    value (Joining.run () _)

    under : ∀ {q b k e} → MI.JoinT q (out b) → LaneOf ML.F q b k e → k ≼ v → ¬ ¬ Σ (Ev C) (R k)
    under j l le ¬r = let (_ , _ , x , y) = value j in MK.lane-row x y l λ (_ , z) → inside x z le ¬r

    to-right : ∀ {k e} → L k e → k ≼ v → ¬ ¬ Σ (Ev C) (R k)
    to-right (Joining.val j) le             = let (_ , _ , x , y) = value (proj₁ j) in inside x (Joining.val y) le
    to-right (Joining.step j) le            = quiet (proj₁ j) tt le
    to-right (Joining.opin j) le            = quiet (proj₁ j) tt le
    to-right (Joining.oend j _) le          = quiet (proj₁ j) tt le
    to-right (Joining.opass j _) le         = quiet (proj₁ j) tt le
    to-right (Joining.lane j _ l _ _) le    = under (proj₁ j) l le
    to-right (Joining.lend j _ l _ _ _) le  = under (proj₁ j) l le
    to-right (Joining.lpass j _ l _ _ _) le = under (proj₁ j) l le
    to-right (Joining.left j _ l _ _) le    = under (proj₁ j) l le
    to-right (Joining.hand _ _ _ _ ()) _
    to-right (Joining.run () _) _
    to-right (Joining.rend () _ _) _
    to-right (Joining.rpass () _ _) _
    to-right (Joining.rhand () _) _

    few-left : Few L v
    few-left = few-via (λ {k} x lt → to-right x (≺→≼ {k} {v} lt)) fr

  ------------------------------------------------------------------------
  -- Few of both: the same values, and the same end

  module OfBoth {v} (fl : Few L v) (fr : Few R v) where
    open OfLeft fl using (up)
    open OfRight fr using (across; value)

    lane-into : ∀ {q a q₁ b} → (x : MI.o q (out a)) → MK.o x q₁ (out b) → q₁ ≼ v → ML.o q₁ (out b)
    lane-into x y le = up (MI.J.lane x tt (MI.past x y) (λ ()) tt) le

    -- The inner merge over by `c₀`, and each lane of its values by `v`.
    lane-over : ∀ {q a c₀} (x : MI.o q (out a)) → c₀ ≼ v → (∀ {q b} → ML.o q (out b) → q ≺ v → Ended (LaneOf ML.F q b) v)
              → Ended (LaneOf MI.F q a) c₀ → Ended (LaneOf MR.F q a) v
    lane-over {c₀ = c₀} x c₀v h (e₁ , (y₁ , _) , e₁c) = shown (MK.finished x {c = v} ((e₁ , y₁ , ≼-trans {e₁} {c₀} {v} e₁c c₀v) ,
        λ {q₁} y _ lt _ → h (lane-into x y (≺→≼ {q₁} {v} lt)) lt))
      where
        shown : Ended (MK.JoinT x) v → Ended (LaneOf MR.F _ _) v
        shown (c₁ , z , le) = c₁ , across x z le , le

    done-right : ML.Done v → MR.Done v
    done-right ((c₀ , (j , _) , c₀v) , h) = from (MI.end-done j)
      where
        from : MI.Done c₀ → MR.Done v
        from ((e₀ , y₀ , e₀c) , hi) = (e₀ , y₀ , ≼-trans {e₀} {c₀} {v} e₀c c₀v) , λ {q} x _ _ _ →
          lane-over x c₀v (λ z lt → h z tt lt (λ ())) (hi x tt (≺-≼-≺ {q} {e₀} {c₀} (val-end MI.io x y₀) e₀c) (λ ()))

    -- Where a right lane is over, and what it says of its own parts.
    Inner : ∀ {q a} → MI.o q (out a) → Set
    Inner x = Σ Pos λ c → MK.Done x c × c ≼ v

    inner-end : MR.Done v → ∀ {q a} (x : MI.o q (out a)) → Inner x
    inner-end ((e₀ , y₀ , e₀v) , h) {q} x = of-it (h x tt (≺-≼-≺ {q} {e₀} {v} (val-end MI.io x y₀) e₀v) (λ ()))
      where
        of-it : Ended (LaneOf MR.F q _) v → Inner x
        of-it (c , ((z , _) , _) , le) = c , MK.end-done x z , le

    left-over : ∀ {q b} → (Σ Pos λ q₀ → Σ A λ a → Σ (MI.o q₀ (out a)) λ x → MK.o x q (out b)) → (∀ {q a} (x : MI.o q (out a)) → Inner x) → Ended (LaneOf ML.F q b) v
    left-over {q} (_ , _ , x , y) ie = of-it (ie x)
      where
        of-it : Inner x → Ended (LaneOf ML.F q _) v
        of-it (c , ((e₁ , y₁ , e₁c) , hk) , le) = ended-ends {t = LaneOf ML.F q _} {c} {v} (hk y tt (≺-≼-≺ {q} {e₁} {c} (val-end (MK.io x) y y₁) e₁c) (λ ())) le

    done-left : MR.Done v → ML.Done v
    done-left d@((e₀ , y₀ , e₀v) , _) = outer (MI.finished {c = v} ((e₀ , y₀ , e₀v) , λ x _ _ _ → lane x (inner-end d x))) , λ j _ _ _ → left-over (value (proj₁ j)) (inner-end d)
      where
        lane : ∀ {q a} (x : MI.o q (out a)) → Inner x → Ended (LaneOf MI.F q a) v
        lane x (c , ((e₁ , y₁ , e₁c) , _) , le) = e₁ , MI.past x y₁ , ≼-trans {e₁} {c} {v} e₁c le

        outer : Ended MI.JoinT v → Ended ML.o v
        outer (c , j , le) = c , up j le , le

  ------------------------------------------------------------------------
  -- One set of visible rows

  private
    E D : SObs [] C
    E = mergeMap g (mergeMap f s)
    D = mergeMap (λ a → mergeMap g (f a)) s

  -- An end of either is an end of both, met no earlier in the other.
  private
    settle : ∀ {t u : EmissionSet C} {k} → (∀ {c d} → t c end → t d end → c ≼ k → d ≼ k → c ≡ d) → t k end
           → Ended u k → (∀ {c} → u c end → c ≼ k → Ended t c) → u k end
    settle {t} {u} {k} one z (c , w , le) back = at (≼-split {c} {k} le)
      where
        at : c ≺ k ⊎ c ≡ k → u k end
        at (inj₂ eq) = subst (λ x → u x end) eq w
        at (inj₁ lt) = no (back w le)
          where
            no : Ended t c → u k end
            no (d , y , le′) = ⊥-elim (≺-irrefl {k} (subst (_≺ k) (one y z (≺→≼ {d} {k} dk) (≼-refl {k})) dk))
              where
                dk : d ≺ k
                dk = ≼-≺-≺ {d} {c} {k} le′ lt

  end-right : ∀ {k} → Few L k → Few R k → L k end → R k end
  end-right {k} fl fr z = settle {L} {R} {k} (λ y y′ le le′ → end-uniq (inv-at (plain E)) (reached fl le y) (reached fl le′ y′)) z
    (MR.finished (OfBoth.done-right fl fr (ML.end-done z)))
    λ w le → ML.finished (OfBoth.done-left (few-down {X = L} fl le) (few-down {X = R} fr le) (MR.end-done w))

  end-left : ∀ {k} → Few L k → Few R k → R k end → L k end
  end-left {k} fl fr z = settle {R} {L} {k} (λ y y′ le le′ → end-uniq (inv-at (plain D)) (reached fr le y) (reached fr le′ y′)) z
    (ML.finished (OfBoth.done-left fl fr (MR.end-done z)))
    λ w le → MR.finished (OfBoth.done-right (few-down {X = L} fl le) (few-down {X = R} fr le) (ML.end-done w))

  out-right : ∀ {k c} → Few R k → L k (out c) → R k (out c)
  out-right {k} fr (Joining.lane j _ l _ _) =
    let (_ , _ , x , y) = OfRight.value fr (proj₁ j) in
    MR.J.lane x tt (OfRight.across fr x (Joining.lane y tt l (λ ()) tt) (≼-refl {k})) (λ ()) tt
  out-right _ (Joining.run () _)

  out-left : ∀ {k c} → Few L k → R k (out c) → L k (out c)
  out-left {k} fl (Joining.lane x _ (((Joining.lane {q = q} y _ l _ _) , _) , _) _ _) =
    ML.J.lane (OfLeft.up fl (MI.J.lane x tt (MI.past x y) (λ ()) tt) (≺→≼ {q} {k} (begun ML.F l))) tt l (λ ()) tt
  out-left _ (Joining.lane x _ ((Joining.run () _ , _) , _) _ _)
  out-left _ (Joining.run () _)

  few-visible : ∀ {X} {t : EmissionSet X} {k e} → Truncate t k e → Visible e → Few t k
  few-visible {e = out _} (_ , ks , h) _ = ks , λ x lt → h x lt tt
  few-visible {e = end}   (_ , ks , h) _ = ks , λ x lt → h x lt tt
  few-visible {e = skip}  _ ()
  few-visible {e = pin _} _ ()

  rightward : ∀ {k e} → events E k e → Visible e → events D k e
  rightward {k} {e} x vi = go x (few-visible x vi) vi
    where
      go : ∀ {e} → events E k e → Few L k → Visible e → events D k e
      go {out _} (x , _) fl _ = let fr = OfLeft.few-right fl in reached fr (≼-refl {k}) (out-right fr x)
      go {end}   (x , _) fl _ = let fr = OfLeft.few-right fl in reached fr (≼-refl {k}) (end-right fl fr x)
      go {skip}  _ _ ()
      go {pin _} _ _ ()

  leftward : ∀ {k e} → events D k e → Visible e → events E k e
  leftward {k} {e} x vi = go x (few-visible x vi) vi
    where
      go : ∀ {e} → events D k e → Few R k → Visible e → events E k e
      go {out _} (x , _) fr _ = let fl = OfRight.few-left fr in reached fl (≼-refl {k}) (out-left fl x)
      go {end}   (x , _) fr _ = let fl = OfRight.few-left fr in reached fl (≼-refl {k}) (end-left fl fr x)
      go {skip}  _ _ ()
      go {pin _} _ _ ()

  assoc : E ≈ D
  assoc = same-visible E D rightward leftward

mergeMap-assoc : ∀ {A B C} (g : B → SObs [] C) (f : A → SObs [] B) (s : SObs [] A)
  → mergeMap g (mergeMap f s) ≈ mergeMap (λ a → mergeMap g (f a)) s
mergeMap-assoc g f s = Nest.assoc g f s
