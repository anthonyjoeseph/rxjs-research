{-# OPTIONS --safe --guardedness #-}

-- THE FLATTENINGS AS A MONAD: `of` on either side of one is no program at
-- all, and where every lane completes in the call that subscribed it the
-- policy makes no difference.
module composite.Flatten where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _+_; z≤n)
open import Data.Nat.Properties using (≤-trans; ≤-<-trans; <-irrefl; m≤n+m; n≤0⇒n≡0; ≤-reflexive)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (id)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)

open import Tree using (mergeᶠ; switchᶠ; exhaustᶠ; flatMap; of; map)
open import denotation.Position using (Pos; frame; cascade; _∙_; ix; last; _⊕_; root; tick)
open import denotation.Simultaneity using (effect-tick)
open import denotation.EmissionSet using (out; skip; end; pin; EmissionSet; Den; at-out; on-out; at-end; _≺_; _≼_; Few; Truncate;
  Ended; LaneOf; enter; ⟦_⟧; MapT; map-out; map-skip; map-pin; map-end; module Joining;
  module Merge)
open import denotation.Laws.Modulus using (≼-split; ≺-irrefl; ≺→≼; ≼-refl; ≼-or-≻; ≺-absurd; ≺-≼-≺; ≼-≺-≺; entered-few; entered-reach)
open import denotation.Laws.Worlds using (InvAt; Ok; W; W⁼; step; timer; join; here; inW; ⊕-assoc; world-after) renaming (_⊑_ to _⊑ᵖ_; ⊑-refl to ⊑ᵖ-refl; ⊑-trans to ⊑ᵖ-trans; ⊑-snoc⁺ to ⊑ᵖ-snoc)
open import denotation.Laws.Worlds.Leaves using (of-reach; of-end-row)
open import denotation.Read using (Visible)
open import simultaneous.LaneHelp using (tick-≺; w-tick⁼)
open import simultaneous.Layers using (module EachLayer; inv-at)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Relations using (events)
open import simultaneous.SObs using (SObs; plain)
open import composite.Disjoint using (module Lanes)
open import composite.Merged using (module Merged)
open import composite.Operators using (mergeMap; concatMap)
open import composite.Reading using (module Total; carries; module Elsewhere; at-root)
open import composite.Runs using (_⊑_; _≈_; Live)
open import composite.Shapes using (Sync; SyncAt)
open import composite.Shifted using (Moved; module Image; elsewhere; delayed; under)
open import composite.Through using (mergeMap-of)
open import composite.Transfer using (back; module Shift; EvR; flip; _⁻)
open import denotation.Laws.BoundedInv using (end-uniq)
open import adequacy.SubOne using (map-reach)

------------------------------------------------------------------------
-- The same rows at the same positions

same-rows : ∀ {A} (s t : SObs [] A) → (∀ {q e} → events s q e → events t q e) → (∀ {q e} → events t q e → events s q e) → s ≈ t
same-rows s t to fro = carries s t (cong tick) T.there-on , carries t s (λ m → sym (cong tick m)) T.back-on
  where module T = Total {M = _≡_} (λ x _ → _ , refl , to x) (λ y _ → _ , refl , fro y) (λ { refl refl → id , id })

truncated : ∀ {A} {t u : EmissionSet A} → (∀ {q e} → t q e → u q e) → (∀ {q e} → u q e → t q e) → ∀ {q e} → Truncate t q e → Truncate u q e
truncated to fro (x , ks , h) = to x , ks , λ y → h (fro y)

-- Where lanes never meet, any flattening is the merge.
as-merge : ∀ {A B} op (f : A → SObs [] B) (s : SObs [] A) → op ≢ mergeᶠ (just 0) → Lanes.Apart f s → flatMap op f s ≈ mergeMap f s
as-merge (mergeᶠ nothing)        f s _ ap = same-rows (mergeMap f s) (mergeMap f s) id id
as-merge (mergeᶠ (just zero))    f s n ap = ⊥-elim (n refl)
as-merge (mergeᶠ (just (suc m))) f s _ ap = same-rows (flatMap (mergeᶠ (just (suc m))) f s) (mergeMap f s) (truncated B.to-merge B.from-merge) (truncated B.from-merge B.to-merge)
  where module B = Lanes.Same.Bd f s ap m
as-merge switchᶠ                 f s _ ap = same-rows (flatMap switchᶠ f s) (mergeMap f s) (truncated B.to-merge B.from-merge) (truncated B.from-merge B.to-merge)
  where module B = Lanes.Same.Sw f s ap
as-merge exhaustᶠ                f s _ ap = same-rows (flatMap exhaustᶠ f s) (mergeMap f s) (truncated B.to-merge B.from-merge) (truncated B.from-merge B.to-merge)
  where module B = Lanes.Same.Ex f s ap

------------------------------------------------------------------------
-- Lanes over in the call that subscribes them

-- What a subscription reaches lies under it, or in a later tick.
here-or-later : ∀ {p x} → W (λ _ → ⊥) p x → p ⊑ᵖ x ⊎ tick p < tick x
here-or-later⁼ : ∀ {p x} → W⁼ (λ _ → ⊥) p x → p ⊑ᵖ x ⊎ tick p < tick x

here-or-later (step {x} {l} w _) with here-or-later⁼ w
... | inj₁ u = inj₁ (⊑ᵖ-trans u (⊑ᵖ-snoc x))
... | inj₂ h = inj₂ (≤-trans h (≤-reflexive (sym (effect-tick x _))))
here-or-later (timer t w lt _) = inj₂ (≤-<-trans (w-tick⁼ w) lt)
here-or-later (join (inj₁ ()) _ _)
here-or-later (join {h} (inj₂ w) _ _) with here-or-later w
... | inj₁ u = inj₁ (⊑ᵖ-trans u (⊑ᵖ-snoc h))
... | inj₂ h′ = inj₂ (≤-trans h′ (≤-reflexive (sym (effect-tick h _))))

here-or-later⁼ {p} here = inj₁ (⊑ᵖ-refl p)
here-or-later⁼ (inW w)  = here-or-later w

tick-of : ∀ {p q} → instantOf p ≡ instantOf q → tick p ≡ tick q
tick-of {frame ∙ _}         {frame ∙ _}         refl = refl
tick-of {cascade _ _ _ ∙ _} {cascade _ _ _ ∙ _} refl = refl

sync-apart : ∀ {A B} (f : A → SObs [] B) (s : SObs [] A) → (∀ {q a} → events s q (out a) → SyncAt (f a) (q ⊕ [ ix 1 ])) → Lanes.Apart f s
sync-apart f s sy {q} {a} x with sy x
... | c , y , same = inj₁ (c , (y , after) , before)
  where
    open Merged f s at-root using (lane-inv)

    lies : (q ⊕ [ ix 1 ]) ⊑ᵖ c
    lies with here-or-later (InvAt.world (lane-inv x a) y)
    ... | inj₁ u  = u
    ... | inj₂ lt = ⊥-elim (<-irrefl (sym (tick-of {c} {q ⊕ [ ix 1 ]} same)) lt)

    after : (q ⊕ [ ix 1 ]) ≺ c
    after = world-after (InvAt.world (lane-inv x a) y) (InvAt.real (lane-inv x a) y)

    before : ∀ {q′ e} → events s q′ e → q ≺ q′ → c ≺ q′
    before {q′} x′ lt = subst (_≺ q′) (sym (trans (proj₂ lies) (⊕-assoc q [ ix 1 ] (proj₁ lies))))
      (EachLayer.past-under {Y = ⊥} (λ _ → []) (⟦ plain s ⟧ []) root (inv-at (plain s)) x x′ lt (ix 1 ∷ proj₁ lies))

concatMap-sync : ∀ {A B} (f : A → SObs [] B) (s : SObs [] A) → (∀ a → Sync (f a)) → concatMap f s ≈ mergeMap f s
concatMap-sync f s sy = as-merge (mergeᶠ (just 1)) f s (λ ()) (sync-apart f s λ {q} {a} _ → sy a (q ⊕ [ ix 1 ]))

-- So the lanes being over at once, one at a time is all at once, row for row.
module Synced {A B : Set} (f : A → SObs [] B) (s : SObs [] A) (sy : ∀ {q a} → events s q (out a) → SyncAt (f a) (q ⊕ [ ix 1 ])) where
  private module B = Lanes.Same.Bd f s (sync-apart f s sy) 0

  all-at-once : ∀ {q e} → events (concatMap f s) q e → events (mergeMap f s) q e
  all-at-once = truncated B.to-merge B.from-merge

  one-by-one : ∀ {q e} → events (mergeMap f s) q e → events (concatMap f s) q e
  one-by-one = truncated B.from-merge B.to-merge

of-sync : ∀ {A} (xs : List A) → Sync (of xs)
of-sync xs p = p ⊕ [ last ] , (of-end-row p 0 xs , of-reach p 0 xs {e = end}) , below p
  where
    below : ∀ p → instantOf (p ⊕ [ last ]) ≡ instantOf p
    below (_ ∙ _) = refl

⊑-trans : ∀ {A} (s t u : SObs [] A) → s ⊑ t → t ⊑ u → s ⊑ u
⊑-trans s t u f g m = let (_ , m′ , e) = f m ; (rs , m″ , e′) = g m′ in rs , m″ , trans e e′

≈-trans : ∀ {A} (s t u : SObs [] A) → s ≈ t → t ≈ u → s ≈ u
≈-trans s t u (a , b) (c , d) = ⊑-trans s t u a c , ⊑-trans u t s d b

flatMap-of-right : ∀ {A} op (s : SObs [] A) → op ≢ mergeᶠ (just 0) → flatMap op (λ a → of [ a ]) s ≈ s
flatMap-of-right op s n =
  ≈-trans (flatMap op (λ a → of [ a ]) s) (mergeMap (λ a → of [ a ]) s) s (as-merge op (λ a → of [ a ]) s n (sync-apart (λ a → of [ a ]) s λ {q} {a} _ → of-sync [ a ] (q ⊕ [ ix 1 ])))
    (≈-trans (mergeMap (λ a → of [ a ]) s) (map id s) s (mergeMap-of id s) (same-rows (map id s) s (λ { (map-out x , _) → x ; (map-skip x , _) → x ; (map-pin x , _) → x ; (map-end x , _) → x }) mapped))
  where
    mapped : ∀ {q e} → events s q e → events (map id s) q e
    mapped {q} {e} x = as x , map-reach (entered-reach (⟦ plain s ⟧ []) root) (as x)
      where
        as : ∀ {q e} → events s q e → MapT id (events s) q e
        as {e = out _} x = map-out x
        as {e = skip}  x = map-skip x
        as {e = pin _} x = map-pin x
        as {e = end}   x = map-end x

------------------------------------------------------------------------
-- What a live program shows by a tick, wherever it is subscribed

live-at : ∀ {A} (s : SObs [] A) → Live s → ∀ {p} → Ok (λ _ → ⊥) p → ∀ T → Σ (List Pos) λ ks → ∀ {k e} → enter (⟦ plain s ⟧ []) p k e → tick k ≤ T → k ∈ ks
live-at s lv {p} o T = L.map (Image.image root p) (proj₁ (lv T)) , λ x le → go (back (elsewhere s at-root o) x) le
  where
    go : ∀ {k e} → Σ Pos (λ q → Σ _ λ e′ → Moved root p q k × EvR (flip (under root p)) (_≡_ ⁻) e e′ × events s q e′) → tick k ≤ T → k ∈ L.map (Image.image root p) (proj₁ (lv T))
    go {k} (q , e′ , m , _ , x) le = Shift.img-in (under root p) m (proj₂ (lv T) x (early (delayed m)))
      where
        early : (Σ ℕ λ u → tick q ≡ u × tick k ≡ tick p + u) → tick q ≤ T
        early (u , a , b) = ≤-trans (≤-reflexive a) (≤-trans (≤-trans (m≤n+m u (tick p)) (≤-reflexive (sym b))) le)

------------------------------------------------------------------------
-- One lane

module One {A B : Set} (a : A) (f : A → SObs [] B) (lv : Live (f a)) where
  private
    F : A → Den B
    F a = ⟦ plain (f a) ⟧ []

    o  = events (of [ a ])
    q₀ = root ⊕ [ ix 0 ]
    e₀ = root ⊕ [ last ]
    start = q₀ ⊕ [ ix 1 ]

    module M = Merge F o

    X = events (mergeMap f (of [ a ]))
    Y = events (f a)

    x₀ : o q₀ (out a)
    x₀ = at-out , of-reach root 0 [ a ] {e = out a}

    y₀ : o e₀ end
    y₀ = on-out at-end , of-reach root 0 [ a ] {e = end}

    ok : Ok (λ _ → ⊥) start
    ok = Merged.ok-lane f (of [ a ]) at-root x₀

    open Elsewhere (f a) at-root ok using (to-there; from-there)

    L : EmissionSet B
    L = LaneOf F q₀ a

    past : ∀ {k e} → enter (F a) start k e → start ≺ k
    past x = world-after (InvAt.world (Merged.lane-inv f (of [ a ]) at-root x₀ a) x) (InvAt.real (Merged.lane-inv f (of [ a ]) at-root x₀ a) x)

    outer : ∀ {q e} → o q e → (q ≡ q₀ × e ≡ out a) ⊎ (q ≡ e₀ × e ≡ end)
    outer (at-out , _)        = inj₁ (refl , refl)
    outer (on-out at-end , _) = inj₂ (refl , refl)

    lane : ∀ {q b k e} → o q (out b) → LaneOf F q b k e → L k e
    lane x l with outer x
    ... | inj₁ (refl , refl) = l
    ... | inj₂ (_ , ())

    -- What comes before a point the lane reaches is finite.
    few : ∀ {w} → Few L w → Few M.JoinT w
    few {w} (ks , h) = (q₀ ⊕ [ ix 0 ]) ∷ q₀ ∷ e₀ ∷ ks , go
      where
        src : ∀ {k e} → o k e → k ∈ ((q₀ ⊕ [ ix 0 ]) ∷ q₀ ∷ e₀ ∷ ks)
        src x with outer x
        ... | inj₁ (refl , _) = there (here refl)
        ... | inj₂ (refl , _) = there (there (here refl))

        go : ∀ {k e} → M.JoinT k e → k ≺ w → k ∈ ((q₀ ⊕ [ ix 0 ]) ∷ q₀ ∷ e₀ ∷ ks)
        go (Joining.val x) _ with outer x
        ... | inj₁ (refl , _) = here refl
        ... | inj₂ (_ , ())
        go (Joining.step x) _              = src x
        go (Joining.opin x) _              = src x
        go (Joining.oend x _) _            = src x
        go (Joining.opass x _) _           = src x
        go (Joining.lane x _ l _ _) lt     = there (there (there (h (lane x l) lt)))
        go (Joining.lend x _ l _ _ _) lt   = there (there (there (h (lane x l) lt)))
        go (Joining.lpass x _ l _ _ _) lt  = there (there (there (h (lane x l) lt)))
        go (Joining.hand _ _ _ _ ()) _
        go (Joining.left x _ l _ _) lt     = there (there (there (h (lane x l) lt)))
        go (Joining.run () _) _
        go (Joining.rend () _ _) _
        go (Joining.rpass () _ _) _
        go (Joining.rhand () _) _

    few-at : ∀ {k e} → enter (F a) start k e → Visible e → Few L k
    few-at {e = out _} x _ = let (ks , h) = entered-few (F a) start tt x in ks , λ (y , _) → h y
    few-at {e = end}   x _ = let (ks , h) = entered-few (F a) start tt x in ks , λ (y , _) → h y
    few-at {e = skip}  _ ()
    few-at {e = pin _} _ ()

    few-e₀ : Few L e₀
    few-e₀ = let (ks , h) = live-at (f a) lv ok 0 in ks , λ {k} (y , _) lt → h y (tick-≺ {k} {e₀} lt)

    -- The merge's rows, and the lane's at the root.  The merge completes
    -- as the later of its source and its lane does.
    data At : Pos → Pos → Set where
      val  : ∀ {k k′ b} → enter (F a) start k (out b) → Moved root start k′ k → At k k′
      fin  : ∀ {c c′} → enter (F a) start c end → Moved root start c′ c → e₀ ≺ c → At c c′
      wait : ∀ {c c′} → enter (F a) start c end → Moved root start c′ c → c ≼ e₀ → At e₀ c′

    on-time : ∀ {k k′} → At k k′ → tick k ≡ tick k′
    on-time (val _ m)     = let (_ , e , e′) = delayed m in trans e′ (sym e)
    on-time (fin _ m _)   = let (_ , e , e′) = delayed m in trans e′ (sym e)
    on-time (wait {c} {c′} _ m le) = let (_ , e , e′) = delayed m in sym (trans e (trans (sym e′) (n≤0⇒n≡0 zero-c)))
      where
        zero-c : tick c ≤ 0
        zero-c with ≼-split {c} {e₀} le
        ... | inj₁ lt   = tick-≺ {c} {e₀} lt
        ... | inj₂ refl = z≤n

    cmp : ∀ {k k′ l l′} → Moved root start k′ k → Moved root start l′ l → (k ≺ l → k′ ≺ l′) × (k′ ≺ l′ → k ≺ l)
    cmp m n = let (g , h) = Shift.cmp (under root start) m n in h , g

    inv = Merged.lane-inv f (of [ a ]) at-root x₀ a

    val-end : ∀ {k c b} → enter (F a) start k (out b) → enter (F a) start c end → k ≺ c
    val-end {k} {c} x y with ≼-or-≻ c k
    ... | inj₂ lt = lt
    ... | inj₁ le with ≼-split {c} {k} le
    ...   | inj₁ lt with InvAt.quiet inv y x lt
    ...     | _ , () , _
    val-end x y | inj₁ le | inj₂ refl with InvAt.func inv x y
    ... | ()

    one-end : ∀ {c d} → enter (F a) start c end → enter (F a) start d end → c ≡ d
    one-end = end-uniq inv

    ord : ∀ {k k′ l l′} → At k k′ → At l l′ → (k ≺ l → k′ ≺ l′) × (k′ ≺ l′ → k ≺ l)
    ord (val _ m)      (val _ n)      = cmp m n
    ord (val x m)      (fin y n _)    = cmp m n
    ord (val {k} x m)  (wait {c} y n le) = (λ _ → proj₁ (cmp m n) (val-end x y)) , λ _ → ≺-≼-≺ {k} {c} {e₀} (val-end x y) le
    ord (fin y m _)    (val x n)      = cmp m n
    ord (fin y m _)    (fin z n _)    = cmp m n
    ord (fin {c} y m lt) (wait {d} z n le) with one-end y z
    ... | refl = ⊥-elim (le lt)
    ord (wait {c} y m le) (val {k} x n)  = (λ lt → ⊥-elim (≺-absurd {k} {c} (val-end x y) (≼-≺-≺ {c} {e₀} {k} le lt))) , λ lt → ⊥-elim (≺-absurd {k} {c} (val-end x y) (proj₂ (cmp m n) lt))
    ord (wait y m le) (fin z n lt) with one-end y z
    ... | refl = ⊥-elim (le lt)
    ord (wait {c} y m le) (wait {d} z n _) with one-end y z
    ... | refl = (λ lt → ⊥-elim (≺-irrefl {e₀} lt)) , λ lt → ⊥-elim (≺-irrefl {c} (proj₂ (cmp m n) lt))

    there-on : ∀ {k e} → X k e → Visible e → Σ Pos λ k′ → At k k′ × Y k′ e
    there-on (Joining.lane {e = out _} x _ l _ _ , _) _ =
      let (y , _) = lane x l ; (k′ , m , y′) = from-there y tt in k′ , val y m , y′
    there-on (Joining.lend {c = c} x _ l _ _ ((e , z , le) , _) , _) _ with lane x l | outer z
    ... | y , _ | inj₂ (refl , _) with from-there y tt | ≼-split {e₀} {c} le
    ...   | c′ , m , y′ | inj₁ lt   = c′ , fin y m lt , y′
    ...   | c′ , m , y′ | inj₂ refl = c′ , wait y m (≼-refl {e₀}) , y′
    there-on (Joining.oend z (_ , h) , _) _ with outer z
    ... | inj₁ (_ , ())
    ... | inj₂ (refl , _) = let (c , (y , _) , le) = h x₀ tt tt (λ ()) ; (c′ , m , y′) = from-there y tt in c′ , wait y m le , y′
    there-on (Joining.lane {e = skip} _ _ _ _ _ , _) ()
    there-on (Joining.lane {e = pin _} _ _ _ _ _ , _) ()
    there-on (Joining.lane {e = end} _ _ _ _ () , _) _
    there-on (Joining.val _ , _) ()
    there-on (Joining.step _ , _) ()
    there-on (Joining.opin _ , _) ()
    there-on (Joining.opass _ _ , _) ()
    there-on (Joining.lpass _ _ _ _ _ _ , _) ()
    there-on (Joining.hand _ _ _ _ _ , _) ()
    there-on (Joining.left _ _ _ _ _ , _) ()
    there-on (Joining.run () _ , _) _
    there-on (Joining.rend () _ _ , _) _
    there-on (Joining.rpass () _ _ , _) _
    there-on (Joining.rhand () _ , _) _

    reached : ∀ {k e} → M.JoinT k e → Few L k → X k e
    reached x fw = let (ks , h) = few fw in x , ks , λ y lt _ → h y lt

    done : ∀ {c d} → enter (F a) start c end → c ≼ d → e₀ ≼ d → M.Done d
    done {c} {d} y le le′ = (e₀ , y₀ , le′) , λ {q} x _ _ _ → by x
      where
        by : ∀ {q b} → o q (out b) → Ended (LaneOf F q b) d
        by x with outer x
        ... | inj₁ (refl , refl) = c , (y , past y) , le
        ... | inj₂ (_ , ())

    back-on : ∀ {k′ e} → Y k′ e → Visible e → Σ Pos λ k → At k k′ × X k e
    back-on {e = out _} y _ = let (k , m , x) = to-there y tt in
      k , val x m , reached (Joining.lane x₀ tt (x , past x) (λ ()) tt) (few-at x tt)
    back-on {e = end}   y _ with to-there y tt
    ... | c , m , x with ≼-or-≻ c e₀
    ...   | inj₁ le = e₀ , wait x m le , reached (Joining.oend y₀ (done {d = e₀} x le (≼-refl {e₀}))) few-e₀
    ...   | inj₂ lt = c , fin x m lt , reached (Joining.lend x₀ tt (x , past x) (λ ()) (λ ()) (done {d = c} x (≼-refl {c}) (≺→≼ {e₀} {c} lt))) (few-at x tt)
    back-on {e = skip}  _ ()
    back-on {e = pin _} _ ()

    module T = Total there-on back-on ord

  one-lane : mergeMap f (of [ a ]) ≈ f a
  one-lane = carries (mergeMap f (of [ a ])) (f a) on-time T.there-on , carries (f a) (mergeMap f (of [ a ])) (λ m → sym (on-time m)) T.back-on

flatMap-of-left : ∀ {A B} op (a : A) (f : A → SObs [] B) → Live (f a) → op ≢ mergeᶠ (just 0) → flatMap op f (of [ a ]) ≈ f a
flatMap-of-left op a f lv n = ≈-trans (flatMap op f (of [ a ])) (mergeMap f (of [ a ])) (f a) (as-merge op f (of [ a ]) n λ x → inj₂ (alone x)) (One.one-lane a f lv)
  where
    alone : ∀ {q b} → events (of [ a ]) q (out b) → ∀ {k c} → events (of [ a ]) k (out c) → k ≼ q
    alone (at-out , _) (at-out , _) = ≼-refl {root ⊕ [ ix 0 ]}
    alone (on-out () , _) (at-out , _)
    alone _ (on-out () , _)
