{-# OPTIONS --guardedness #-}

-- NO LANE'S VALUE OF A DROPPED INSTANT: past the scan's last drop of its
-- live instant (`simultaneous.FlatDrop`), a lane's value of the instant
-- outside the exempt bursts would be read past the lane's burst, where the
-- lane holds a route of the instant (`lane-own`), or inside it.  Past its
-- burst the lane held that route already at the drop (`lane-kept`), and
-- the lanes counter keeps what a live lane holds (`lanes-floor-at`),
-- which the drop left empty.
module simultaneous.LaneDead where

import Data.List as L
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-∃++)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Any.Properties using (++⁺ˡ)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (DenEnv; Ev; out; enter; hot; _≺_)
open import denotation.Laws.Count using (em)
open import denotation.Laws.Truth using (instant-⊕)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; ⊕-injˡ)
open import simultaneous.SObs using (lone; module Elaborate; Flat; laneB)
open import simultaneous.InstEmit using (instEmit; mark; value; begin; over; stop; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed)
open import simultaneous.Readings using (rootOf)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (Held; Early; Placed; Ex; Sync; cnt; nameOf)
open import simultaneous.HeldTake using (ex-ext)
open import simultaneous.Counts using (Counts; pre)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.LaneSplit using (Ln)
open import simultaneous.HeldBase using (EnvHeld; module FlatHots; IH; Fresh)
open import simultaneous.HeldComb using (ev; init; outRows)
open import simultaneous.FlatDrop using (Dry)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.LaneHold using (module LaneHold)
open import simultaneous.LaneTot using (module LaneTot)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; count)

-- A list with a row in it is a row and a list.
private
  nonnil : ∀ {X : Set} (r₁ : List X) x r₂ → Σ X λ z → Σ (List X) λ w → r₁ ++ x ∷ r₂ ≡ z ∷ w
  nonnil []       x r₂ = x , r₂ , refl
  nonnil (z ∷ r₁) x r₂ = z , r₁ ++ x ∷ r₂ , refl

module LaneDead (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
               (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs)
               (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
               (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p)
               (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                          ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs))
               (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p))
               (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p))
               (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p))
               (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p))
               (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p))
                         (FlatHots.p₀₀ m ρ op f s env p))
               (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p))
               (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneHold m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneTot m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (sync?; row-emit; lanes-of)
  open Lanes {B} op Own (LaneMark laneStart) DoneMark act LaneEmit using (OC; oc-total)

  -- A lane's emit is one emit.
  private
    ln-inj : ∀ {v v′ : IE B} → out (Ln v) ≡ out (Ln v′) → v ≡ v′
    ln-inj refl = refl

    emit-same : ∀ {q x v v′} → LaneEmit q x v → LaneEmit q x v′ → v ≡ v′
    emit-same (_ , _ , _ , refl , _) (_ , _ , _ , e , _) = ln-inj (cong proj₂ e)

    -- A lane's emit a prefix met is among the rows it shows, as itself.
    in-rows′ : ∀ {q r c} (oc : OC q r c) {k v} → (k ⊕ [ sub LS.J ] , out (Ln v)) ∈ r → LaneEmit q (k ⊕ [ sub LS.J ] , out (Ln v)) v
             → (k , out v) ∈ lane-rows oc
    in-rows′ oc[] () _
    in-rows′ (oc-in {r} {x = x} {v = v′} oc (a′ , y , xo′ , x≡ , l′)) {k} i le with ∈-++⁻ r i
    ... | inj₁ i′ = ∈-++⁺ˡ (in-rows′ oc i′ le)
    ... | inj₂ (here eq) with ⊕-injˡ k y (cong proj₁ (trans eq x≡)) | ln-inj (cong proj₂ (trans eq x≡))
    ...   | refl | refl = ∈-++⁺ʳ (lane-rows oc) (here refl)
    in-rows′ {q} (oc-out {r} oc nl) {k} {v} i le with ∈-++⁻ r i
    ... | inj₁ i′ = in-rows′ oc i′ le
    ... | inj₂ (here eq) = ⊥-elim (nl (subst (λ x → LaneEmit q x v) eq le))

    rows-subst : ∀ {q xs xs′ c} (eq : xs ≡ xs′) (oc : OC q xs c) → lane-rows (subst (λ z → OC q z c) eq oc) ≡ lane-rows oc
    rows-subst refl oc = refl

    -- A lane's count read on, its rows only added to.
    ext : ∀ {q xs c} (oc : OC q xs c) ys
        → ¬ ¬ Σ Routes λ c′ → Σ (OC q (xs ++ ys) c′) λ oc′ → Σ (List (Pos × Ev (IE B))) λ ws → lane-rows oc′ ≡ lane-rows oc ++ ws
    ext {xs = xs} oc [] κ = κ (_ , subst (λ z → OC _ z _) (sym (++-identityʳ xs)) oc , [] , trans (rows-subst _ oc) (sym (++-identityʳ _)))
    ext {q} {xs} oc (y ∷ ys) κ = em {P = Σ (IE B) λ v → LaneEmit q y v}
      (λ { (v , le@(_ , k , _)) κ′ → ext (oc-in oc le) ys λ (c′ , oc′ , ws , eq) →
             κ′ (c′ , subst (λ z → OC q z c′) (++-assoc xs [ y ] ys) oc′ , (k , out v) ∷ ws ,
                 trans (rows-subst _ oc′) (trans eq (++-assoc (lane-rows oc) [ (k , out v) ] ws))) })
      (λ nl κ′ → ext (oc-out oc (λ l → nl (_ , l))) ys λ (c′ , oc′ , ws , eq) →
             κ′ (c′ , subst (λ z → OC q z c′) (++-assoc xs [ y ] ys) oc′ , ws , trans (rows-subst _ oc′) eq))
      κ

    -- A count's name is the last begin's.
    nm-count : ∀ (c : Routes) (v : IE B) → (Σ Pos λ m → v ≡ instEmit (mark begin) m × proj₁ (count c v) ≡ m)
             ⊎ (proj₁ (count c v) ≡ proj₁ c × ∀ {m} → v ≡ instEmit (mark begin) m → ⊥)
    nm-count (m′ , k) (instEmit (mark begin) m) with m ≟ᵖ m′
    ... | yes e = inj₁ (m , refl , sym e)
    ... | no _  = inj₁ (m , refl , refl)
    nm-count (m′ , k) (instEmit (mark stop) _)          = inj₂ (refl , λ ())
    nm-count (m′ , k) (instEmit (mark over) _)          = inj₂ (refl , λ ())
    nm-count (m′ , k) (instEmit (value _) _)            = inj₂ (refl , λ ())
    nm-count (m′ , k) (instEmit (mark outerOpen) _)     = inj₂ (refl , λ ())
    nm-count (m′ , k) (instEmit (mark outerClose) _)    = inj₂ (refl , λ ())
    nm-count (m′ , k) (instEmit (mark laneStart) _)     = inj₂ (refl , λ ())
    nm-count (m′ , k) (instEmit (mark (laneDone _)) _)  = inj₂ (refl , λ ())
    nm-count (m′ , k) (instEmit (mark burstEnd) _)      = inj₂ (refl , λ ())
    nm-count (m′ , k) (instEmit (mark outerDone) _)     = inj₂ (refl , λ ())
    nm-count (m′ , k) (instEmit (mark subscribed) _)    = inj₂ (refl , λ ())
    nm-count (m′ , k) (instEmit (mark completed) _)     = inj₂ (refl , λ ())

  -- PAST A LANE'S BEGIN OF AN INSTANT, ITS COUNT NAMES THAT INSTANT: every
  -- begin it meets later is of it.
  module Named (rx₀ : List Row) {W} (mw : Met M (rx₀ ++ W)) (Z : Pos) (bz : ∀ {k e′} → (k , e′) ∈ rx₀ → k ≺ Z) (Q : Pos) where
    open InstAt rx₀ mw Z bz using (In; begin-name; name-begin; in-after)

    begin-in : ∀ {u} → u ∈ rx₀ → LaneEmit Q u (instEmit (mark begin) (nameOf Z)) → In (proj₁ u)
    begin-in i (_ , _ , _ , refl , _) = name-begin i

    private
      x∈ : ∀ r {x} ys → (r ++ [ x ]) ++ ys ≡ rx₀ → x ∈ rx₀
      x∈ r {x} ys eq = subst (x ∈_) eq (∈-++⁺ˡ (∈-++⁺ʳ r (here refl)))

      in-x : ∀ r {x} ys → (r ++ [ x ]) ++ ys ≡ rx₀ → ∀ {u} → u ∈ r ++ [ x ] → LaneEmit Q u (instEmit (mark begin) (nameOf Z)) → In (proj₁ x)
      in-x r {x} ys eq i le with ∈-++⁻ r i
      ... | inj₂ (here refl) = begin-in (x∈ r ys eq) le
      ... | inj₁ i′ = in-after r ys (trans (sym eq) (++-assoc r [ x ] ys)) i′ (begin-in (subst (_ ∈_) eq (∈-++⁺ˡ (∈-++⁺ˡ i′))) le)

    name-at : ∀ {xs c} (oc : OC Q xs c) ys → xs ++ ys ≡ rx₀ → (Σ Row λ u → u ∈ xs × LaneEmit Q u (instEmit (mark begin) (nameOf Z)))
            → proj₁ c ≡ nameOf Z
    name-at oc[] _ _ (_ , () , _)
    name-at (oc-out {r} {x = x} oc nl) ys eq (u , i , le) with ∈-++⁻ r i
    ... | inj₁ i′ = name-at oc (x ∷ ys) (trans (++-assoc r [ x ] ys) eq) (u , i′ , le)
    ... | inj₂ (here refl) = ⊥-elim (nl le)
    name-at (oc-in {r} {c} {v = v} oc le′@(_ , y , _ , refl , _)) ys eq (u , i , le) with nm-count c v
    ... | inj₁ (m , refl , e) = trans e (begin-name (x∈ r ys eq) (in-x r ys eq i le))
    ... | inj₂ (e , nb) with ∈-++⁻ r i
    ...   | inj₁ i′ = trans e (name-at oc (_ ∷ ys) (trans (++-assoc r [ _ ] ys) eq) (u , i′ , le))
    ...   | inj₂ (here refl) = ⊥-elim (nb (emit-same le′ le))

  postulate
    -- WHERE A LANE READ PAST ITS BURST, PAST THE DROP, BEGAN ITS INSTANT:
    -- before the drop.  The instant's rows reach the scan through the
    -- stream whose world made its timer, or a binder's row, and the scan
    -- began the instant from them before the drop; a lane joining a
    -- binder past it finds none holding the instant.
    lane-began : ∀ rx₀ r₁ {y a j r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln (instEmit (value a) j))) ∷ r₂) → ∀ {n} → Dry (St rx₀) n
               → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
               → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out (instEmit (value a) j))) → ¬ Sync (sub-at xo l) y
               → ¬ Ex cs′ (y ⊕ [ sub LS.J ]) → nameOf (y ⊕ [ sub LS.J ]) ≡ n
               → Σ Row λ u → u ∈ rx₀ × LaneEmit Q u (instEmit (mark begin) n)

    -- NO LANE'S BURST OF A DROPPED INSTANT PAST THE DROP: the outer value
    -- that subscribed it, or the route a queued lane is handed, would be
    -- held at the drop.
    burst-dead : ∀ rx₀ r₁ {y a j r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln (instEmit (value a) j))) ∷ r₂) → ∀ {n} → Dry (St rx₀) n
               → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
               → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out (instEmit (value a) j))) → Sync (sub-at xo l) y
               → ¬ Ex cs′ (y ⊕ [ sub LS.J ]) → nameOf (y ⊕ [ sub LS.J ]) ≡ n → ⊥

  -- A LANE'S DEAD INSTANT STAYS DEAD, exempt for its burst: its
  -- program's does.
  lane-shut : ∀ {q a k e} (xo : RO q (out a)) (l : RV.Lane op q a k e) → ∀ {rs} → Met (RV.Lane op q a) rs → ∀ r₁ r₂ → rs ≡ r₁ ++ r₂
            → proj₂ (cnt r₁) ≡ 0 → ∀ {x} → (x , out (instEmit (mark begin) (proj₁ (cnt r₁)))) ∈ r₁
            → ∀ {y b j} → (y , out (instEmit (value b) j)) ∈ r₂ → rootOf y ≡ rootOf x → ¬ Sync (sub-at xo l) y → ¬ Ex cs y → ⊥
  lane-shut xo l {rs} m r₁ r₂ eq z bq vy iq ns nx with ∈-∃++ vy
  ... | r₂a , r₂b , refl =
    Counts.sht (lane-counts-own xo l) r₁ r₂a (pre (r₁ ++ r₂a) r₂b (subst (Met _) (trans eq (sym (++-assoc r₁ r₂a _))) m)) z bq iq [ ns , nx ]′

  -- A LANE READ PAST ITS BURST, PAST THE DROP, HELD ITS ROUTE AT THE
  -- DROP: it began the instant before the drop, so its count there names
  -- it, and a count it had stopped would leave the value dead.
  lane-kept : ∀ rx₀ r₁ {y a j r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln (instEmit (value a) j))) ∷ r₂) → ∀ {n} → Dry (St rx₀) n
            → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
            → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out (instEmit (value a) j))) → ¬ Sync (sub-at xo l) y
            → ¬ Ex cs′ (y ⊕ [ sub LS.J ]) → nameOf (y ⊕ [ sub LS.J ]) ≡ n
            → ∀ {c₀} → OC Q rx₀ c₀ → AC.Live [] rx₀ Q × proj₁ c₀ ≡ n × ¬ proj₂ c₀ ≡ 0
  lane-kept rx₀ r₁ {y} {a} {j} {r₂} mt d bk {Q} {a′} xo l ns nx nq {c₀} oc₀ with lane-began rx₀ r₁ mt d bk xo l ns nx nq
  ... | u , ui , leb@(_ , yb , _ , refl , _) = live₀ , trans nm₀ nq , nz
    where
      Z = y ⊕ [ sub LS.J ]

      mw : Met M (rx₀ ++ (r₁ ++ (Z , out (Ln (instEmit (value a) j))) ∷ r₂))
      mw = subst (Met M) (++-assoc rx₀ r₁ _) mt

      bz : ∀ {k′ e′} → (k′ , e′) ∈ rx₀ → k′ ≺ Z
      bz i = met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)

      open Named rx₀ mw Z bz Q using (name-at; begin-in)

      leZ : LaneEmit Q u (instEmit (mark begin) (nameOf Z))
      leZ = subst (λ m → LaneEmit Q u (instEmit (mark begin) m)) (sym nq) leb

      nm₀ : proj₁ c₀ ≡ nameOf Z
      nm₀ = name-at oc₀ [] (++-identityʳ rx₀) (u , ui , leZ)

      ley : LaneEmit Q (Z , out (Ln (instEmit (value a) j))) (instEmit (value a) j)
      ley = a′ , y , xo , refl , l

      live₀ : AC.Live [] rx₀ Q
      live₀ with ∈-∃++ ui
      ... | xs , ys , eq =
        let (own , si , _ , _) = emit-live rx₀ mw xs u ys eq leb
        in own , subst (AC.StartIn [] Q) (sym eq) (++⁺ˡ si) , (λ dn → done-final (rx₀ ++ r₁) mt ley (++⁺ˡ dn)) ,
           λ (a₁ , b₁ , e , sa , cb) → cut-final (rx₀ ++ r₁) mt ley (a₁ , b₁ ++ r₁ , trans (cong (_++ r₁) e) (++-assoc a₁ b₁ r₁) , sa , ++⁺ˡ cb)

      rt : rootOf y ≡ rootOf yb
      rt = cong (_∙ []) (trans (sym (instant-⊕ y [ sub LS.J ])) (trans (sym (begin-in ui leZ)) (instant-⊕ yb [ sub LS.J ])))

      nz : ¬ proj₂ c₀ ≡ 0
      nz z = ext oc₀ r₁ λ (c₁ , oc₁ , ws , eq) →
        lane-shut xo l (own-snoc (rx₀ ++ r₁) mt xo oc₁ ley) (lane-rows oc₀) (ws ++ [ (y , out (instEmit (value a) j)) ])
          (trans (cong (_++ [ (y , out (instEmit (value a) j)) ]) eq) (++-assoc (lane-rows oc₀) ws _))
          (trans (cong proj₂ (cnt-lane oc₀)) z)
          (subst (λ m → (yb , out (instEmit (mark begin) m)) ∈ lane-rows oc₀) (sym (trans (cong proj₁ (cnt-lane oc₀)) (trans nm₀ nq)))
            (in-rows′ oc₀ ui leb))
          (∈-++⁺ʳ ws (here refl)) rt ns
          (λ ex → nx (there (there (there (there (there (ex-ext [ sub LS.J ] ex)))))))

  -- A lane's value of the dropped instant past the drop.
  dead-row : ∀ rx₀ r₁ {q b j r₂} → Met M ((rx₀ ++ r₁) ++ (q , out (Ln (instEmit (value b) j))) ∷ r₂) → ∀ {n} → Dry (St rx₀) n
           → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀ → nameOf q ≡ n → ¬ Ex cs′ q → ⊥
  dead-row rx₀ r₁ {r₂ = r₂} mt d bk nq nx with row-emit (rx₀ ++ r₁) mt
  ... | Q , a , y , xo , refl , l with sync? (sub-at xo l) y
  ...   | yes sy = burst-dead rx₀ r₁ mt d bk xo l sy nx nq
  ...   | no ns  = oc-total Q rx₀ λ (c₀ , oc₀) →
          let (lv , cn , nz) = lane-kept rx₀ r₁ mt d bk xo l ns nx nq oc₀
              (z , w , eq) = nonnil r₁ (y ⊕ [ sub LS.J ] , _) r₂
              (_ , sp , t0 , _) = d
              mx₀ = subst (Met M) (trans (++-assoc rx₀ r₁ _) (cong (rx₀ ++_) eq)) mt
          in lanes-floor-at rx₀ {proj₁ z} {proj₂ z} {w} ⊤ mx₀ (y ⊕ [ sub LS.J ])
               (λ i → met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)) lv oc₀ (trans cn (sym nq)) nz (λ _ _ → tt) (λ _ → sp)
               (lanes-of {St rx₀} t0)

  -- DEAD PAST THE LAST DROP: where the scan, at its live instant, has
  -- stopped its last counted route finding no connect in scope holding
  -- the instant, having begun it, no lane's value of the instant follows
  -- outside the exempt bursts.
  dead-drop : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n} → Dry (St rx₀) n
            → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
            → ∀ {y a j} → (y , out (just (inj₁ (laneB , instEmit (value a) j)))) ∈ rest → nameOf y ≡ n → ¬ Ex cs′ y → ⊥
  dead-drop rx₀ mx d bk vy ny nx with ∈-∃++ vy
  ... | r₁ , r₂ , refl = dead-row rx₀ r₁ (subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx) d bk ny nx
