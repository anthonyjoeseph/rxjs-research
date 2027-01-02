{-# OPTIONS --safe --guardedness #-}

-- GLITCH-FREEDOM: `combineLatest(a, a.pipe(map(f)))` over one shared `a`.
-- Each value of `a` reaches the two readers one after the other in one
-- instant, so the pair the second makes is `(x , f x)`, and whatever the
-- first makes is not the last of its instant.
module composite.proof.combineLatest.Diamond where

open import Data.Bool using (T; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (of; map; scan; connected; merge)
open import denotation.Position using (Pos; Path; ix; sub; last; _⊕_)
open import denotation.Events using (ofᴱ; <ᵖ-part)
open import denotation.EmissionSet using (EmissionSet; Ev; out; InE; at-out; on-out; at-end; Few; Truncate; hot; MapT; map-out;
  map-skip; map-pin; map-end; LaneOf; enter; ⟦_⟧; _≺_; module Joining; module Connecting;
  module Scan)
open import denotation.Laws.Fold using (fold)
open import denotation.Laws.Modulus using (≼-refl; ≺-trans; ≺-irrefl; ≺-≼-≺; entered-few)
open import denotation.Laws using (inv-⟦⟧)
open import denotation.Laws.Shows using (few-reach)
open import denotation.Laws.Worlds using (InvAt; Lawful; _⊑_; ⊑-≼; ⊕-assoc)
open import denotation.Laws.Worlds.Leaves using (of-reach; out-inj)
open import denotation.Simultaneity using (effect-instant)
open import library.Readings using (instantOf)
open import library.Stamps using (Met; ranked; Left)
open import sobs.proof.Relations using (batched; stampedᴮ)
open import library.Programs using (steady; events; Unbatched; plain)
open import composite.proof.combineLatest.Lasting using (EndsIn)
open import composite.proof.combineLatest.Lasting using (batches-last)
open import library.Merged using (module Joined; reached)
open import composite.proof.common.Noticed using (few-map)
open import composite.implementation.Operators using (diamond; combineLatest; latest)
open import composite.proof.Shapes using (Settled)
open import library.Shared using (module Shared; module Ear)
open import library.Sides using (module Sides)
open import library.Strewn using (Strewn; strewn-merge; strewn-on; strewnˡ; strewnʳ; deeper; longer)

open Scan using (ScanT; sval; sstep; spin; send; acc₀; acc)

module _ {A B : Set} (f : A → B) (s : Unbatched steady [] A) where
  private
    heardˢ : Unbatched steady (A ∷ []) A
    heardˢ = connected (here refl)

    image : Unbatched steady (A ∷ []) B
    image = map f heardˢ

    first second both : Unbatched steady (A ∷ []) (A ⊎ B)
    first  = map inj₁ heardˢ
    second = map inj₂ image
    both   = merge first second

    Held : Set
    Held = (Maybe A × Maybe B) × List (A × B)

    step : Held → A ⊎ B → Held
    step st x = latest (proj₁ st) x

    none : Held
    none = (nothing , nothing) , []

    held : Unbatched steady (A ∷ []) Held
    held = scan step none both

    open Shared s (combineLatest heardˢ image)
    module Si = Sides {ρ = ρ} good first second okP
    open Si using (p₀; p₁; e₀; q₀; q₁)
    module E₀ = Ear law few-src p₀
    module E₁ = Ear law few-src p₁
    module Jo = Joined {ρ = ρ} good (λ st → plain {steady} (of (proj₂ st))) (plain held) okP

    -- What the scan reads, and its folds.
    I : EmissionSet (A ⊎ B)
    I = enter (⟦ plain both ⟧ ρ) P

    Acc : Pos → Held → Set
    Acc = Scan.Acc step none I

    past₀ : ∀ {q e} → H q e → p₀ ≺ q
    past₀ {q} h = ≺-trans {p₀} {R} {q} tt (from-R h)
    past₁ : ∀ {q e} → H q e → p₁ ≺ q
    past₁ {q} h = ≺-trans {p₁} {R} {q} tt (from-R h)

    -- The two readers hear in the order they joined.
    in-turn : ∀ q → (q ⊕ [ sub p₀ ]) ≺ (q ⊕ [ sub p₁ ])
    in-turn q = subst T (sym (<ᵖ-part q [] [] refl)) tt

    ----------------------------------------------------------------------
    -- What the scan reads is each source row, twice

    Read : Pos → A ⊎ B → Set
    Read k x = Σ Pos λ q → Σ A λ a → H q (out a) × (k ≡ q ⊕ [ sub p₀ ] × x ≡ inj₁ a ⊎ k ≡ q ⊕ [ sub p₁ ] × x ≡ inj₂ (f a))

    read : ∀ {k x} → I k (out x) → Read k x
    read (x , _) = go (Si.from-slot x)
      where
        go : ∀ {k x} → Si.S k (out x) ⊎ Si.T k (out x) → Read k x
        go (inj₁ (map-out y , _)) = by (E₀.heard-of y)
          where
            by : ∀ {k a} → (Σ Pos λ q → H q (out a) × p₀ ≺ q × k ≡ q ⊕ [ sub p₀ ]) → Read k (inj₁ a)
            by (q , h , _ , eq) = q , _ , h , inj₁ (eq , refl)
        go (inj₂ (map-out (map-out y , _) , _)) = by (E₁.heard-of y)
          where
            by : ∀ {k a} → (Σ Pos λ q → H q (out a) × p₁ ≺ q × k ≡ q ⊕ [ sub p₁ ]) → Read k (inj₂ (f a))
            by (q , h , _ , eq) = q , _ , h , inj₂ (eq , refl)

    ----------------------------------------------------------------------
    -- Few rows before anything a source row causes

    fixed : List Pos
    fixed = q₀ ∷ q₁ ∷ e₀ ∷ (p₀ ⊕ [ last ]) ∷ (p₁ ⊕ [ last ]) ∷ []
    paths : List Path
    paths = [ sub p₀ ] ∷ [ sub p₁ ] ∷ []

    ear₀ : ∀ {k e} → E₀.Hears k e → Strewn Sources fixed paths k
    ear₀ h = lift (E₀.hears-strewn (λ (x , _) → _ , x) h)
      where
        lift : ∀ {k} → Strewn Sources [ p₀ ⊕ [ last ] ] [ [ sub p₀ ] ] k → Strewn Sources fixed paths k
        lift (inj₁ (here eq))                  = inj₁ (there (there (there (here eq))))
        lift (inj₂ (y , b , zs , here eq , e)) = inj₂ (y , b , zs , here eq , e)

    ear₁ : ∀ {k e} → E₁.Hears k e → Strewn Sources fixed paths k
    ear₁ h = lift (E₁.hears-strewn (λ (x , _) → _ , x) h)
      where
        lift : ∀ {k} → Strewn Sources [ p₁ ⊕ [ last ] ] [ [ sub p₁ ] ] k → Strewn Sources fixed paths k
        lift (inj₁ (here eq))                  = inj₁ (there (there (there (there (here eq)))))
        lift (inj₂ (y , b , zs , here eq , e)) = inj₂ (y , b , zs , there (here eq) , e)

    of-map : ∀ {X Y : Set} {g : X → Y} {t : EmissionSet X} {k e} → MapT g t k e → Σ (Ev X) (t k)
    of-map (map-out x)  = _ , x
    of-map (map-skip x) = _ , x
    of-map (map-pin x)  = _ , x
    of-map (map-end x)  = _ , x

    fs₁ : List Pos
    fs₁ = fixed ++ deeper fixed
    ps₁ : List Path
    ps₁ = paths ++ longer paths

    strewn-both : ∀ {k e} → Si.JoinT k e → Strewn Sources fs₁ ps₁ k
    strewn-both = strewn-merge {f = Si.F} {fs = fixed} {ps = paths} outer (λ x (l , _) → lanes (Si.split x) l)
      where
        outer : ∀ {q e} → Si.o q e → Strewn Sources fixed paths q
        outer (at-out , _)                 = inj₁ (here refl)
        outer (on-out at-out , _)          = inj₁ (there (here refl))
        outer (on-out (on-out at-end) , _) = inj₁ (there (there (here refl)))

        lanes : ∀ {q b k e} → (q ≡ q₀ × b ≡ true) ⊎ (q ≡ q₁ × b ≡ false) → enter (⟦ plain (Si.pick b) ⟧ ρ) (q ⊕ [ ix 1 ]) k e → Strewn Sources fixed paths k
        lanes (inj₁ (refl , refl)) (x , _) = ear₀ (proj₂ (of-map x))
        lanes (inj₂ (refl , refl)) (x , _) = by (of-map x)
          where
            by : ∀ {k} → (Σ (Ev B) (enter (⟦ plain image ⟧ ρ) p₁ k)) → Strewn Sources fixed paths k
            by (_ , y , _) = ear₁ (proj₂ (of-map y))

    strewn-I : ∀ {k e} → I k e → Strewn Sources fs₁ ps₁ k
    strewn-I (x , _) = strewn-both x

    -- A fold stands at a row read, and shows one pair or none.
    of-acc : ∀ {k st} → Acc k st → (Σ (A ⊎ B) λ x → I k (out x)) × (Σ (Maybe A × Maybe B) λ m → Σ (A ⊎ B) λ x → st ≡ latest m x)
    of-acc (acc₀ x _)      = (_ , x) , _ , _ , refl
    of-acc (acc _ x _ _)   = (_ , x) , _ , _ , refl

    of-scan : ∀ {k e} → ScanT step none I k e → Σ (Ev (A ⊎ B)) (I k)
    of-scan (sval a)  = _ , proj₂ (proj₁ (of-acc a))
    of-scan (sstep x) = _ , x
    of-scan (spin x)  = _ , x
    of-scan (send x)  = _ , x

    -- The two places a pair, or the end of its list, may stand.
    paired : ∀ (m : Maybe A × Maybe B) x {s k e} → InE (ofᴱ s 0 (proj₂ (latest m x))) k e → k ≡ s ⊕ [ ix 0 ] ⊎ k ≡ s ⊕ [ last ]
    paired (_ , just _)  (inj₁ _) at-out          = inj₁ refl
    paired (_ , just _)  (inj₁ _) (on-out at-end) = inj₂ refl
    paired (_ , nothing) (inj₁ _) at-end          = inj₂ refl
    paired (just _ , _)  (inj₂ _) at-out          = inj₁ refl
    paired (just _ , _)  (inj₂ _) (on-out at-end) = inj₂ refl
    paired (nothing , _) (inj₂ _) at-end          = inj₂ refl

    fs₂ : List Pos
    fs₂ = fs₁ ++ L.map (_⊕ (ix 1 ∷ [ ix 0 ])) fs₁ ++ L.map (_⊕ (ix 1 ∷ [ last ])) fs₁
    ps₂ : List Path
    ps₂ = ps₁ ++ L.map (_++ (ix 1 ∷ [ ix 0 ])) ps₁ ++ L.map (_++ (ix 1 ∷ [ last ])) ps₁

    strewn-J : ∀ {k e} → Jo.JoinT k e → Strewn Sources (fs₂ ++ deeper fs₂) (ps₂ ++ longer ps₂) k
    strewn-J = strewn-merge {f = Jo.F} {fs = fs₂} {ps = ps₂} (λ (x , _) → strewnˡ (strewn-I (proj₂ (of-scan x)))) lanes
      where
        lanes : ∀ {q st k e} → Jo.o q (out st) → LaneOf Jo.F q st k e → Strewn Sources fs₂ ps₂ k
        lanes (sval ac , _) ((l , _) , _) = by (of-acc ac) l
          where
            by : ∀ {q st k e} → (Σ (A ⊎ B) λ x → I q (out x)) × (Σ (Maybe A × Maybe B) λ m → Σ (A ⊎ B) λ x → st ≡ latest m x)
               → InE (ofᴱ (q ⊕ [ ix 1 ]) 0 (proj₂ st)) k e → Strewn Sources fs₂ ps₂ k
            by {q} ((_ , x) , m , y , refl) l = at (paired m y l)
              where
                at : ∀ {k} → k ≡ (q ⊕ [ ix 1 ]) ⊕ [ ix 0 ] ⊎ k ≡ (q ⊕ [ ix 1 ]) ⊕ [ last ] → Strewn Sources fs₂ ps₂ k
                at (inj₁ refl) = subst (Strewn Sources fs₂ ps₂) (sym (⊕-assoc q [ ix 1 ] [ ix 0 ])) (strewnʳ {f = fs₁} {p = ps₁} (strewnˡ (strewn-on (ix 1 ∷ [ ix 0 ]) (strewn-I x))))
                at (inj₂ refl) = subst (Strewn Sources fs₂ ps₂) (sym (⊕-assoc q [ ix 1 ] [ last ]))
                  (strewnʳ {f = fs₁} {p = ps₁} (strewnʳ {f = L.map (_⊕ (ix 1 ∷ [ ix 0 ])) fs₁} {p = L.map (_++ (ix 1 ∷ [ ix 0 ])) ps₁} (strewn-on (ix 1 ∷ [ last ]) (strewn-I x))))

    ----------------------------------------------------------------------
    -- Each value of the source is read twice

    module _ {q : Pos} {a : A} (h : H q (out a)) where
      kept₀ : I (q ⊕ [ sub p₀ ]) (out (inj₁ a))
      kept₀ = reached (few-near _ _ strewn-both h tt [ sub p₀ ]) (≼-refl {q ⊕ [ sub p₀ ]})
        (Si.of-left (map-out y , few-reach {e = out (inj₁ a)} (few-map (entered-few (hot H) p₀ tt y))))
        where y = E₀.hears h tt (past₀ h)

      kept₁ : I (q ⊕ [ sub p₁ ]) (out (inj₂ (f a)))
      kept₁ = reached (few-near _ _ strewn-both h tt [ sub p₁ ]) (≼-refl {q ⊕ [ sub p₁ ]})
        (Si.of-right (map-out (map-out y , few-reach {e = out (f a)} fy) , few-reach {e = out (inj₂ (f a))} (few-map {f = inj₂} (few-enter fy))))
        where
          y = E₁.hears h tt (past₁ h)
          few-enter : ∀ {Y : Set} {t : EmissionSet Y} {k} → Few t k → Few (Truncate t) k
          few-enter (ks , c) = ks , λ (z , _) → c z
          fy = few-map {f = f} (entered-few (hot H) p₁ tt y)

    iI = inv-⟦⟧ (plain both) ρ good P okP

    read-one : ∀ {k x x′} → I k (out x) → I k (out x′) → x ≡ x′
    read-one x x′ = out-inj (InvAt.func iI x x′)

    -- A fold's last step is the row's.
    last-step : ∀ {k st x} → Acc k st → I k (out x) → Σ (Maybe A × Maybe B) λ m → st ≡ latest m x
    last-step (acc₀ y _)    x = _ , cong (latest _) (read-one y x)
    last-step (acc _ y _ _) x = _ , cong (latest _) (read-one y x)

    -- At the second reading the first has just been folded in.
    full : ∀ {k st q a} → Acc k st → H q (out a) → k ≡ q ⊕ [ sub p₁ ] → st ≡ ((just a , just (f a)) , [ (a , f a) ])
    full {q = q} (acc₀ _ least) h refl = ⊥-elim (least (kept₀ h) (in-turn q))
    full {q = q} {a} (acc {q = k′} {b = st′} before y lt next) h refl = by (read (proj₂ (proj₁ (of-acc before))))
      where
        ended : (Σ (Maybe A × Maybe B) λ m → st′ ≡ latest m (inj₁ a)) → latest (proj₁ st′) _ ≡ ((just a , just (f a)) , [ (a , f a) ])
        ended (_ , refl) = cong (latest _) (read-one y (kept₁ h))

        -- Nothing older is the row just before.
        older : ∀ {q′ a′ w} → H q′ (out a′) → k′ ≡ q′ ⊕ w → q′ ≺ q → ⊥
        older {q′} {w = w} h′ refl lt′ = next (kept₀ h) (≺-≼-≺ {q′ ⊕ w} {q} {q ⊕ [ sub p₀ ]} (past-under (proj₁ h′) (proj₁ h) lt′ w) (⊑-≼ {q} {q ⊕ [ sub p₀ ]} (_ , refl))) (in-turn q)

        same-value : ∀ {a′} → H q (out a′) → a′ ≡ a
        same-value h′ with Lawful.func law h′ h
        ... | refl = refl

        by : ∀ {x} → Read k′ x → latest (proj₁ st′) _ ≡ ((just a , just (f a)) , [ (a , f a) ])
        by (q′ , a′ , h′ , at) = go (apart h′ h (under at) (_ , refl) lt) at
          where
            under : ∀ {x} → (k′ ≡ q′ ⊕ [ sub p₀ ] × x ≡ inj₁ a′ ⊎ k′ ≡ q′ ⊕ [ sub p₁ ] × x ≡ inj₂ (f a′)) → q′ ⊑ k′
            under (inj₁ (eq , _)) = _ , eq
            under (inj₂ (eq , _)) = _ , eq

            go : ∀ {x} → q′ ≺ q ⊎ q′ ≡ q → (k′ ≡ q′ ⊕ [ sub p₀ ] × x ≡ inj₁ a′ ⊎ k′ ≡ q′ ⊕ [ sub p₁ ] × x ≡ inj₂ (f a′)) → latest (proj₁ st′) _ ≡ ((just a , just (f a)) , [ (a , f a) ])
            go (inj₁ lt′)  (inj₁ (eq , _)) = ⊥-elim (older h′ eq lt′)
            go (inj₁ lt′)  (inj₂ (eq , _)) = ⊥-elim (older h′ eq lt′)
            go (inj₂ refl) (inj₁ (eq , _)) = ended (last-step before (subst (λ k → I k (out (inj₁ a))) (sym eq) (kept₀ h)))
            go (inj₂ refl) (inj₂ (eq , _)) = ⊥-elim (≺-irrefl {q ⊕ [ sub p₁ ]} (subst (_≺ (q ⊕ [ sub p₁ ])) eq lt))

    ----------------------------------------------------------------------
    -- The pairs shown

    X : EmissionSet (A × B)
    X = events (diamond f s)

    pair-at : Pos → Pos
    pair-at q = ((q ⊕ [ sub p₁ ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

    pair-under : ∀ q → pair-at q ≡ q ⊕ (sub p₁ ∷ ix 1 ∷ ix 0 ∷ [])
    pair-under q = trans (⊕-assoc (q ⊕ [ sub p₁ ]) _ _) (⊕-assoc q _ _)

    -- Every source value's own pair is shown.
    settles : ∀ {q a} → H q (out a) → ¬ ¬ X (pair-at q) (out (a , f a))
    settles {q} {a} h ¬x = fold step none I (few-near _ _ strewn-I h tt [ sub p₁ ]) (kept₁ h) λ (st , ac) → ¬x (shown (full ac h refl) ac)
      where
        few-at : ∀ {Y : Set} {t : EmissionSet Y} (fs : List Pos) (ps : List Path) → (∀ {k e} → t k e → Strewn Sources fs ps k) → Few t (pair-at q)
        few-at {t = t} fs ps lay = subst (Few t) (sym (pair-under q)) (few-near fs ps lay h tt _)

        shown : ∀ {st} → st ≡ ((just a , just (f a)) , [ (a , f a) ]) → Acc (q ⊕ [ sub p₁ ]) st → X (pair-at q) (out (a , f a))
        shown refl ac = reached (few-at _ _ (strewn-conn λ (x , _) → strewn-J x)) (≼-refl {pair-at q})
          (Connecting.body (reached (few-at _ _ strewn-J) (≼-refl {pair-at q})
            (Jo.J.lane x tt (Jo.past x (at-out , of-reach ((q ⊕ [ sub p₁ ]) ⊕ [ ix 1 ]) 0 [ (a , f a) ] {e = out (a , f a)})) (λ ()) tt)))
          where
            x : Jo.o (q ⊕ [ sub p₁ ]) (out ((just a , just (f a)) , [ (a , f a) ]))
            x = reached (few-near _ _ (λ x → strewn-I (proj₂ (of-scan x))) h tt [ sub p₁ ]) (≼-refl {q ⊕ [ sub p₁ ]}) (sval ac)

    last-good : ∀ {k v} → X k (out v) → Left [_] X k → proj₂ v ≡ f (proj₁ v)
    last-good (x , _) left = from (proj₁ (of-body x tt)) left
      where
        from : ∀ {k v} → Jo.JoinT k (out v) → Left [_] X k → proj₂ v ≡ f (proj₁ v)
        from (Joining.run () _)
        from {k} {v} (Joining.lane (sval ac , _) _ ((l , _) , _) _ _) left = by (read (proj₂ (proj₁ (of-acc ac)))) ac l
          where
            by : ∀ {k₀ st x} → Read k₀ x → Acc k₀ st → InE (ofᴱ (k₀ ⊕ [ ix 1 ]) 0 (proj₂ st)) k (out v) → proj₂ v ≡ f (proj₁ v)
            by (q , a , h , inj₂ (refl , _)) ac l = its (full ac h refl) l
              where
                its : ∀ {st s} → st ≡ ((just a , just (f a)) , [ (a , f a) ]) → InE (ofᴱ s 0 (proj₂ st)) k (out v) → proj₂ v ≡ f (proj₁ v)
                its refl at-out      = refl
                its refl (on-out ())
            by (q , a , h , inj₁ (refl , _)) ac l = ⊥-elim (settles h λ y → more (at (proj₂ (of-acc ac)) l) y)
              where
                at : ∀ {st s} → (Σ (Maybe A × Maybe B) λ m → Σ (A ⊎ B) λ x → st ≡ latest m x) → InE (ofᴱ s 0 (proj₂ st)) k (out v) → k ≡ s ⊕ [ ix 0 ] ⊎ k ≡ s ⊕ [ last ]
                at (m , x , refl) = paired m x

                -- The second pair of the instant leaves after this one.
                after : ∀ zs → k ≡ (q ⊕ (sub p₀ ∷ zs)) → X (pair-at q) (out (a , f a)) → ⊥
                after zs refl y = none-left (left y
                  (subst ((q ⊕ (sub p₀ ∷ zs)) ≺_) (sym (pair-under q)) (subst T (sym (<ᵖ-part q zs (ix 1 ∷ ix 0 ∷ []) refl)) tt))
                  (trans (trans (cong instantOf (pair-under q)) (effect-instant q _)) (sym (effect-instant q _))))
                  where
                    none-left : ∀ {Y : Set} {y : Y} → [ y ] ≡ [] → ⊥
                    none-left ()

                more : k ≡ ((q ⊕ [ sub p₀ ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ] ⊎ k ≡ ((q ⊕ [ sub p₀ ]) ⊕ [ ix 1 ]) ⊕ [ last ] → X (pair-at q) (out (a , f a)) → ⊥
                more (inj₁ eq) = after _ (trans eq (trans (⊕-assoc (q ⊕ _) _ _) (⊕-assoc q _ _)))
                more (inj₂ eq) = after _ (trans eq (trans (⊕-assoc (q ⊕ _) _ _) (⊕-assoc q _ _)))

  settled : ∀ (ps : List (A × B)) → EndsIn (λ p → proj₂ p ≡ f (proj₁ p)) ps → Settled f ps
  settled []           _ = tt
  settled (_ ∷ [])     g = g
  settled (_ ∷ p ∷ ps) g = settled (p ∷ ps) g

  -- Each batch's last pair is a settled one.
  private
    Agreed : A × B → Set
    Agreed p = proj₂ p ≡ f (proj₁ p)

    batches-agree : ∀ {rs} → Met (ranked (batched (diamond f s))) rs → All (λ g → EndsIn Agreed (proj₂ g)) (stampedᴮ rs)
    batches-agree m = batches-last {A = A × B} Agreed (diamond f s) last-good m

  diamond-settles : ∀ {rs} → Met (ranked (batched (diamond f s))) rs → All (λ g → Settled f (proj₂ g)) (stampedᴮ rs)
  diamond-settles m = All.map (λ {g} → settled (proj₂ g)) (batches-agree m)
