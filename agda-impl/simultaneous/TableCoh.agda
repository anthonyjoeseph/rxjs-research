{-# OPTIONS --safe --guardedness #-}

-- THE JOINERS' MAP ACROSS ENVIRONMENTS (`joiners-coh`): two
-- environments whose hots map alike give each joiner's lanes' flatMap
-- one map.  The lane lists are read off the plain tables, so the two
-- list the same lanes in order; a lane's map is read off its value, its
-- two subscriptions and its record, each alike by the source's and the
-- lanes' coherence.
module simultaneous.TableCoh where

open import Level using (Level)
open import Data.Bool using (Bool; true; false; T; if_then_else_)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
import Data.List as L
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_) renaming (++⁺ to pw-++)
open import Data.Maybe using (Maybe; just; nothing; maybe; is-just)
import Data.Maybe.Relation.Binary.Pointwise as MP
open MP using (just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (does; ¬_)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ)
open import denotation.Position using (Pos; _≟ᵖ_; root; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import simultaneous.SObs using (lone; module Elaborate)
open import denotation.EmissionSet using (end; pin; _≼_)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (same-trans; Same; module Same; same; Rel)
open import simultaneous.TableKit using (TR)
open import denotation.Up using (up)
open import simultaneous.TablePos using (Ren; Tab; _⊕ˡ_)
open import simultaneous.TableDen using (Aligned; Admits; HotD; den-cons)
open import simultaneous.TableFair using (LinkedOn; lv-of)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*; Out)
open import simultaneous.LaneEndSched using (laneX; readerR)
open import simultaneous.TableFlat using (module Flat; module Vals; module TabRows; if-≡; lastWith)
open import simultaneous.TableJoin using (module Joiners)
open import simultaneous.ConcatSeat using (module ConcatSeat)

open TabRows using (endAt; rowAt; endsAt)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (laneˢ; laneSrc)

----------------------------------------------------------------------
-- Lists related element by element

module _ {a b r : Level} {X : Set a} {Y : Set b} {R : X → Y → Set r} where
  maybe-pw : ∀ {w q : Level} {W W′ : Set w} {Q : W → W′ → Set q} {m m′} {g : W → List X} {g′ : W′ → List Y}
           → MP.Pointwise Q m m′ → (∀ {v v′} → Q v v′ → Pointwise R (g v) (g′ v′)) → Pointwise R (maybe g [] m) (maybe g′ [] m′)
  maybe-pw (just q) k = k q
  maybe-pw nothing  _ = []

  maybe-same : ∀ {w : Level} {W : Set w} {g : W → List X} {g′ : W → List Y} m → (∀ v → Pointwise R (g v) (g′ v))
             → Pointwise R (maybe g [] m) (maybe g′ [] m)
  maybe-same (just v) k = k v
  maybe-same nothing  _ = []

-- One table's ends, read twice.
endsAt-≡ : ∀ {X : Set} {m m′ : Maybe (Tb.Listed X)} → m ≡ m′ → ∀ c → MP.Pointwise (λ _ _ → ⊤) (endsAt m c) (endsAt m′ c)
endsAt-≡ {m = m} refl c with endsAt m c
... | just _  = just tt
... | nothing = nothing

-- Two picks of a subscription off alike tables at alike rows, falling
-- back alike, pick alike, however each admits it.
pick-x : ∀ {X : Set} {Ad Ad′ : Pos → Set} {m m′ : Maybe (Tb.Listed X)} {l l′} → m ≡ m′ → l ≡ l′
       → ∀ {b b′ g g′} {ad : ∀ {k e} → TR m k e → Ad (k ⊕ [ ix 1 ])} {ad′ : ∀ {k e} → TR m′ k e → Ad′ (k ⊕ [ ix 1 ])} {d : Σ Pos Ad} {d′ : Σ Pos Ad′}
       → b ≡ b′ → proj₁ d ≡ proj₁ d′ → proj₁ (TabRows.pickAt m l b g ad d) ≡ proj₁ (TabRows.pickAt m′ l′ b′ g′ ad′ d′)
pick-x refl refl {true}  refl _ = refl
pick-x refl refl {false} refl e = e

----------------------------------------------------------------------
-- Two environments

module Two {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (E E′ : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw E) p) (a′ : Admits (lw E′) p) (a* : Admits (lw* E) p*) (a*′ : Admits (lw* E′) p*) where

  module X  = Flat n f s ρ uρ ρι ρ* uρ* E  p p* a  a*
  module X′ = Flat n f s ρ uρ ρι ρ* uρ* E′ p p* a′ a*′
  open Vals n s ρ p using (S; ValAt; valAt; valsAt; valAtPos; isMarker)

  -- Two environments' lanes, mapping alike however their hots are
  -- recorded and their subscriptions admitted.
  LanesX : X.Lanes → X′.Lanes → Set₁
  LanesX Ls Ls′ = ∀ b t₁ t₂ t₃ t₄ u (h₄ : HotD (lw* E) t₄) (h₄′ : HotD (lw* E′) t₄) (h₃ : HotD (den-cons h₄) t₃) (h₃′ : HotD (den-cons h₄′) t₃)
                    (h₂ : HotD (den-cons h₃) t₂) (h₂′ : HotD (den-cons h₃′) t₂) (h₁ : HotD (den-cons h₂) t₁) (h₁′ : HotD (den-cons h₂′) t₁) q q*
                    (ad : Admits (lw E) q) (ad′ : Admits (lw E′) q)
                    (ad* : Admits (den-cons h₁) q*)
                    (ad*′ : Admits (den-cons h₁′) q*)
                    {Sp Sp′} (al : Aligned (maps E) ρ Sp q q*) (al′ : Aligned (maps E′) ρ Sp′ q q*) (lk : LinkedOn (maps E) ρ Sp q q*) (lk′ : LinkedOn (maps E′) ρ Sp′ q q*) N y
                → Same (Out.rel (Ls b t₁ t₂ t₃ t₄ u h₄ h₃ h₂ h₁ q q* ad ad* al lk)) (Out.rel (Ls′ b t₁ t₂ t₃ t₄ u h₄′ h₃′ h₂′ h₁′ q q* ad′ ad*′ al′ lk′)) N y

  module On {Sp Sp′} (Os : X.Src Sp) (Os′ : X′.Src Sp′) (Ls : X.Lanes) (Ls′ : X′.Lanes) (Lc : X.LanesCoh Ls) (Lc′ : X′.LanesCoh Ls′)
           (os≡ : ∀ N y → Same (Out.rel Os) (Out.rel Os′) N y) (ls≡ : LanesX Ls Ls′)
           (lk : LinkedOn (maps E) ρ Sp p p*) (lk′ : LinkedOn (maps E′) ρ Sp′ p p*) where
    module P  = Flat.Parts n f s ρ uρ ρι ρ* uρ* E  p p* a  a*
      Os Ls Lc (lv-of {Ψ = maps E} {y = p} {y* = p*} lk)
    module P′ = Flat.Parts n f s ρ uρ ρι ρ* uρ* E′ p p* a′ a*′
      Os′ Ls′ Lc′ (lv-of {Ψ = maps E′} {y = p} {y* = p*} lk′)

    -- TWO ENVIRONMENTS' RECORDS OF ONE LANE: one value, one pair of
    -- subscriptions, one map, late alike.
    record LaneX {N} (R : P.LaneRec N) (R′ : P′.LaneRec N) : Set where
      field
        a≡   : P.LaneRec.a R ≡ P′.LaneRec.a R′
        st≡  : P.LaneRec.st R ≡ P′.LaneRec.st R′
        stE≡ : P.LaneRec.stE R ≡ P′.LaneRec.stE R′
        φ≡   : ∀ y → Rel.φ (Out.rel (P.LaneRec.lane R)) N y ≡ Rel.φ (Out.rel (P′.LaneRec.lane R′)) N y
        late→ : ∀ y → ¬ Rel.Late (Out.rel (P.LaneRec.lane R)) N y → ¬ Rel.Late (Out.rel (P′.LaneRec.lane R′)) N y
        lt→  : ∀ y → Rel.Late (Out.rel (P.LaneRec.lane R)) N y → Rel.Late (Out.rel (P′.LaneRec.lane R′)) N y
        put→ : ∀ y {l} → Rel.Put (Out.rel (P.LaneRec.lane R)) N y l → Rel.Put (Out.rel (P′.LaneRec.lane R′)) N y l

    tab-x : ∀ {N} {R : P.LaneRec N} {R′ : P′.LaneRec N} → LaneX R R′ → P.LaneRec.tab R ≡ P′.LaneRec.tab R′
    tab-x {N} x = cong₂ (λ b q → Tab n (f b) ρ q N) (LaneX.a≡ x) (LaneX.st≡ x)

    out-x : ∀ {N} {R : P.LaneRec N} {R′ : P′.LaneRec N} → LaneX R R′ → ∀ y → P.LaneRec.outImage R y ≡ P′.LaneRec.outImage R′ y
    out-x x y = cong₂ (λ u v → u ⊕ [ sub (readerR v) ]) (LaneX.φ≡ x y) (LaneX.stE≡ x)

    end-x : ∀ {N} {R : P.LaneRec N} {R′ : P′.LaneRec N} → LaneX R R′ → ∀ y → P.LaneRec.endImage R y ≡ P′.LaneRec.endImage R′ y
    end-x x y = cong₂ (λ u v → (u ⊕ˡ (sub (readerR v) ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ last ])
                      (LaneX.φ≡ x y) (LaneX.stE≡ x)

    -- A lane at alike subscriptions maps alike and is late alike in the
    -- two environments.
    lane-x : ∀ {b q st st′} → st ≡ st′ → (ad* : Admits X.Dc st) (ad*′ : Admits X′.Dc st′)
           → (ad : Admits (lw E) q) (ad′ : Admits (lw E′) q)
           → ∀ {Sl Sl′} (al : Aligned (maps E) ρ Sl q (laneX st)) (al′ : Aligned (maps E′) ρ Sl′ q (laneX st′))
           → (lk : LinkedOn (maps E) ρ Sl q (laneX st)) (lk′ : LinkedOn (maps E′) ρ Sl′ q (laneX st′)) → ∀ N y
           → Same (Out.rel (P.to-lane ad* (Ls b (P.trig st) X.cl-tab X.sh-tab X.tt-tab (P.utrig st) X.ttD X.shD X.clD (P.trigD st ad*)
                                q (laneX st) ad (P.laneAdm st ad*) al lk)))
                  (Out.rel (P′.to-lane ad*′ (Ls′ b (P′.trig st′) X′.cl-tab X′.sh-tab X′.tt-tab (P′.utrig st′) X′.ttD X′.shD X′.clD (P′.trigD st′ ad*′)
                                q (laneX st′) ad′ (P′.laneAdm st′ ad*′) al′ lk′))) N y
    lane-x {b} {q} {st} refl ad* ad*′ ad ad′ {Sl} {Sl′} al al′ lk lk′ N y = same-trans (P.from-lane ad* _) (same-trans
     (ls≡ b (P.trig st) X.cl-tab X.sh-tab X.tt-tab (P.utrig st) X.ttD X′.ttD X.shD X′.shD X.clD X′.clD (P.trigD st ad*) (P′.trigD st ad*′)
          q (laneX st) ad ad′ (P.laneAdm st ad*) (P′.laneAdm st ad*′) {Sl} {Sl′} al al′ lk lk′ N y)
     (P′.onto-lane ad*′ _))

    -- A value's two lanes.
    valRec-x : ∀ {N} v → LaneX (P.valRec N v) (P′.valRec N v)
    valRec-x {N} v@(valAt q b x) = record { a≡ = refl ; st≡ = refl ; stE≡ = st≡ ; φ≡ = λ y → Same.φ≡ (lx y) ; late→ = λ y → Same.nl→ (lx y) ; lt→ = λ y → Same.lt→ (lx y) ; put→ = λ y → Same.put→ (lx y) }
      where
        st≡ : P.st* N q ≡ P′.st* N q
        v≡ : P.val* N q ≡ P′.val* N q
        v≡ = cong (_⊕ˡ (sub X.c₁ ∷ ix 1 ∷ ix 0 ∷ [])) (Same.φ≡ (os≡ N q))
        st≡ = pick-x refl v≡ (cong (TabRows.outAt (X.EachT N)) v≡) refl
        lx : ∀ y → Same (Out.rel (P.LaneRec.lane (P.valRec N v))) (Out.rel (P′.LaneRec.lane (P′.valRec N v))) N y
        lx = lane-x {b} {q ⊕ [ ix 1 ]} {P.st* N q} {P′.st* N q} st≡ (P.stAd* N q) (P′.stAd* N q) (P.valAd N x) (P′.valAd N x)
                (P.valAlX N q) (P′.valAlX N q) (P.valLkX N q) (P′.valLkX N q) N

    -- A queued value's two lanes, after two records of the lane it
    -- waited on.
    queuedRec-x : ∀ {N} {R : P.LaneRec N} {R′ : P′.LaneRec N} {c} → LaneX R R′ → (cx : TR (P.LaneRec.tab R) c end) (cx′ : TR (P′.LaneRec.tab R′) c end)
                → ∀ b → LaneX (P.queuedRec N R cx b) (P′.queuedRec N R′ cx′ b)
    queuedRec-x {N} {R} {R′} {c} x cx cx′ b = record { a≡ = refl ; st≡ = refl ; stE≡ = st≡ ; φ≡ = λ y → Same.φ≡ (lx y) ; late→ = λ y → Same.nl→ (lx y) ; lt→ = λ y → Same.lt→ (lx y) ; put→ = λ y → Same.put→ (lx y) }
      where
        st≡ : P.qSt R c ≡ P′.qSt R′ c
        t≡ : P.ETab R N ≡ P′.ETab R′ N
        t≡ = cong₂ (λ a u → Tab n (laneˢ (λ k c′ → laneSrc X.ρι⁴ (f a) k c′)) X.ρ*c u N) (LaneX.a≡ x) (LaneX.stE≡ x)
        st≡ = pick-x t≡ (end-x x c) (cong₂ endAt t≡ (end-x x c)) refl
        lx : ∀ y → Same (Out.rel (P.LaneRec.lane (P.queuedRec N R cx b))) (Out.rel (P′.LaneRec.lane (P′.queuedRec N R′ cx′ b))) N y
        lx = lane-x {b} {c ⊕ [ ix 1 ]} {P.qSt R c} {P′.qSt R′ c} st≡ (P.qAd* R c) (P′.qAd* R′ c) (P.qAd R cx) (P′.qAd R′ cx′)
                        (P.qAlX R c) (P′.qAlX R′ c) (P.qLkX R c) (P′.qLkX R′ c) N

    -- A lane's placement, alike.
    lput-x : ∀ {N y l} {R : P.LaneRec N} {R′ : P′.LaneRec N} → LaneX R R′ → P.lPut R y l → P′.lPut R′ y l
    lput-x {N} {y} {l} {R} {R′} x ((l′ , pu , e) , ne , sp) =
      (l′ , LaneX.put→ x y pu , via (LaneX.a≡ x) (LaneX.stE≡ x) e) , trans (cong (λ t → endAt t y) (sym (tab-x x))) ne
      , λ {e′} x′ → sp (tr x′)
      where
        tr : ∀ {e′} → TR (P′.LaneRec.tab R′) y e′ → TR (P.LaneRec.tab R) y e′
        tr {e′} x′ = subst (λ t → TR t y e′) (sym (tab-x x)) x′
        via : ∀ {b c u v} → b ≡ c → u ≡ v
            → (laneX u ≼ l′ × (l ≡ l′ ⊕ [ sub (readerR u) ] ⊎ l ≡ l′ ⊕ [ ix 0 ]) × Σ _ λ e* → TR (P.tabE b u N) l′ e* × (l ≡ l′ ⊕ [ sub (readerR u) ] → ¬ e* ≡ end)
                × (∀ {r} → TR (P.LaneRec.tab R) y (pin r) → Σ Pos λ p′ → e* ≡ pin p′ × l ≡ l′ ⊕ [ ix 0 ]))
            → laneX v ≼ l′ × (l ≡ l′ ⊕ [ sub (readerR v) ] ⊎ l ≡ l′ ⊕ [ ix 0 ]) × Σ _ λ e* → TR (P′.tabE c v N) l′ e* × (l ≡ l′ ⊕ [ sub (readerR v) ] → ¬ e* ≡ end)
                × (∀ {r} → TR (P′.LaneRec.tab R′) y (pin r) → Σ Pos λ p′ → e* ≡ pin p′ × l ≡ l′ ⊕ [ ix 0 ])
        via refl refl (bd , fm , e* , yr , nd , pn) = bd , fm , e* , yr , nd , λ x′ → pn (tr x′)

    LanesX′ : ∀ {N} → List (P.LaneRec N) → List (P′.LaneRec N) → Set₁
    LanesX′ = Pointwise LaneX

    PickX : ∀ {N} → Maybe (P.LaneRec N) → Maybe (P′.LaneRec N) → Set₁
    PickX = MP.Pointwise LaneX

    -- Alike lanes, picked alike, give alike picks.
    lastWith-x : ∀ {N} (h : P.LaneRec N → Bool) (h′ : P′.LaneRec N → Bool) → (∀ {R R′} → LaneX R R′ → h R ≡ h′ R′)
               → ∀ {Rs Rs′} → LanesX′ Rs Rs′ → PickX (lastWith h Rs) (lastWith h′ Rs′)
    lastWith-x h h′ hh [] = nothing
    lastWith-x {N} h h′ hh (_∷_ {R} {R′} {Rs} {Rs′} x xs) with lastWith h Rs | lastWith h′ Rs′ | lastWith-x h h′ hh xs
    ... | just _  | just _  | m       = m
    ... | nothing | nothing | nothing with h R | hh x
    ...   | true  | e = subst′ e (just x)
      where subst′ : ∀ {c} → true ≡ c → PickX {N} (just R) (just R′) → PickX {N} (just R) (if c then just R′ else nothing)
            subst′ refl m = m
    ...   | false | e = subst′ e nothing
      where subst′ : ∀ {c} → false ≡ c → PickX {N} nothing nothing → PickX {N} nothing (if c then just R′ else nothing)
            subst′ refl m = m

    -- The lane each list ends at a row on, alike.
    waitedOn-x : ∀ {N} {Rs : List (P.LaneRec N)} {Rs′ : List (P′.LaneRec N)} → LanesX′ Rs Rs′ → ∀ c
               → MP.Pointwise (λ w w′ → LaneX (proj₁ w) (proj₁ w′)) (P.waitedOn Rs c) (P′.waitedOn Rs′ c)
    waitedOn-x [] c = nothing
    waitedOn-x (_∷_ {R} {R′} x xs) c with endsAt (P.LaneRec.tab R) c | endsAt (P′.LaneRec.tab R′) c | endsAt-≡ (tab-x x) c
    ... | just _  | just _  | just _  = just x
    ... | nothing | nothing | nothing = waitedOn-x xs c

    -- THE MAP, ALIKE: alike picks of the holder and the lane ending above
    -- give one image, the source read through its alike map.
    module _ (op : FlatOp) (lanes : ∀ N → List (P.LaneRec N)) (lanes′ : ∀ N → List (P′.LaneRec N)) where
      rowφ-x : ∀ {N y m m′ e e′} → PickX m m′ → PickX e e′ → P.Tabs.rowφ op lanes N y m e ≡ P′.Tabs.rowφ op lanes′ N y m′ e′
      rowφ-x {N} {y} (just x) _ = if-≡ (cong (λ t → endAt t y) (tab-x x)) (λ _ → end-x x y) (λ _ → out-x x y)
      rowφ-x {N} {y} nothing (just x) = cong (_⊕ [ ix 0 ]) (end-x x (up y))
      rowφ-x {N} {y} nothing nothing =
        if-≡ {b = isMarker N y} {b′ = isMarker N y} refl (λ _ → cong (λ u → (u ⊕ˡ (sub X.c₁ ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ ix 0 ]) (Same.φ≡ (os≡ N (up y))))
                  (λ _ → cong (P.srcAt N) (Same.φ≡ (os≡ N y)))

      -- The holder late alike, or a source row late alike in the source.
      late-x : ∀ {N y m m′} → PickX m m′ → ¬ P.Tabs.lateAt op lanes N y m → ¬ P′.Tabs.lateAt op lanes′ N y m′
      late-x {y = y} (just x) nl = LaneX.late→ x y nl
      late-x {N} {y} nothing nl (r , lt) = Same.nl→ (os≡ N y) (λ lt₀ → nl (r , lt₀)) lt

      lt-x : ∀ {N y m m′} → PickX m m′ → P.Tabs.lateAt op lanes N y m → P′.Tabs.lateAt op lanes′ N y m′
      lt-x {y = y} (just x) l = LaneX.lt→ x y l
      lt-x {N} {y} nothing (r , lt) = r , Same.lt→ (os≡ N y) lt

      hold-x : ∀ {N} → LanesX′ (lanes N) (lanes′ N) → ∀ y → PickX (P.holder (lanes N) y) (P′.holder (lanes′ N) y)
      hold-x pw y = lastWith-x (λ R → rowAt (P.LaneRec.tab R) y) (λ R → rowAt (P′.LaneRec.tab R) y) (λ x → cong (λ t → rowAt t y) (tab-x x)) pw

      ends-x : ∀ {N} → LanesX′ (lanes N) (lanes′ N) → ∀ y → PickX (P.Tabs.ends-above op lanes y (lanes N)) (P′.Tabs.ends-above op lanes′ y (lanes′ N))
      ends-x pw y = lastWith-x (λ R → endAt (P.LaneRec.tab R) (up y)) (λ R → endAt (P′.LaneRec.tab R) (up y)) (λ x → cong (λ t → endAt t (up y)) (tab-x x)) pw

      tabs-x : ∀ {N} → LanesX′ (lanes N) (lanes′ N) → ∀ y → P.Tabs.φ′ op lanes N y ≡ P′.Tabs.φ′ op lanes′ N y
      tabs-x pw y = rowφ-x (hold-x pw y) (ends-x pw y)

      just-x : ∀ {N} {m : Maybe (P.LaneRec N)} {m′ : Maybe (P′.LaneRec N)} → PickX m m′ → T (is-just m) → T (is-just m′)
      just-x (just _) t = t
      just-x nothing  t = t

      -- The placements alike: the holder's, or a source row's through the
      -- source's, or a queue's skip on its alike image.
      put-x : ∀ {N} → LanesX′ (lanes N) (lanes′ N) → ∀ {y l m m′} → PickX m m′ → P.Tabs.putAt op lanes N y l m → P′.Tabs.putAt op lanes′ N y l m′
      put-x pw (just x) pu = lput-x x pu
      put-x {N} pw {y} nothing (inj₁ (l′ , sk , pu , e , r)) = inj₁ (l′ , sk , Same.put→ (os≡ N y) pu , e , r)
      put-x {N} pw {y} nothing (inj₂ (t , r , e)) = inj₂ (just-x (ends-x pw y) t , r , trans e (tabs-x pw y))

      tabs-put-x : ∀ {N} → LanesX′ (lanes N) (lanes′ N) → ∀ y {l} → P.Tabs.Put′ op lanes N y l → P′.Tabs.Put′ op lanes′ N y l
      tabs-put-x pw y = put-x pw (hold-x pw y)

      tabs-late-x : ∀ {N} → LanesX′ (lanes N) (lanes′ N) → ∀ y → ¬ P.Tabs.Late′ op lanes N y → ¬ P′.Tabs.Late′ op lanes′ N y
      tabs-late-x pw y = late-x (hold-x pw y)

      tabs-lt-x : ∀ {N} → LanesX′ (lanes N) (lanes′ N) → ∀ y → P.Tabs.Late′ op lanes N y → P′.Tabs.Late′ op lanes′ N y
      tabs-lt-x pw y = lt-x (hold-x pw y)

    -- Each value's lane, alike.
    map-x : ∀ N vs → LanesX′ (L.map (P.valRec N) vs) (L.map (P′.valRec N) vs)
    map-x N []       = []
    map-x N (v ∷ vs) = valRec-x v ∷ map-x N vs

    -- The bounded merge's entries are the listing's, whatever the environment.
    opaque
      unfolding ConcatSeat.entriesAt
      ent-same : ∀ k N → ConcatSeat.entriesAt n f s ρ uρ ρι ρ* uρ* E p p* a a* k N ≡ ConcatSeat.entriesAt n f s ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ k N
      ent-same k N = refl

    module _ (k : ℕ) (al : Aligned (maps E) ρ Sp p p*) (al′ : Aligned (maps E′) ρ Sp′ p p*) where
      module CS  = ConcatSeat.Seat n f s ρ uρ ρι ρ* uρ* E  p p* a  a*  Os  Ls  Lc  al  lk  k
      module CS′ = ConcatSeat.Seat n f s ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ Os′ Ls′ Lc′ al′ lk′ k

      -- The bounded merge's lanes, level by level, alike.
      recs-x : ∀ N es {acc acc′} → LanesX′ acc acc′ → LanesX′ (CS.SR.recs N es acc) (CS′.SR.recs N es acc′)
      recs-x N [] pw = pw
      recs-x N ((_ , q , b , ss) ∷ es) {acc} {acc′} pw = recs-x N es (pw-++ pw (new-x ss))
        where
          by-x : ∀ st bo → LanesX′ (CS.oneBy N q b acc st bo) (CS′.oneBy N q b acc′ st bo)
          by-x st true  = maybe-same (valAtPos N q) (λ v → valRec-x v ∷ [])
          by-x st false = maybe-pw (waitedOn-x pw (up st)) (λ {w} {w′} x → queuedRec-x x (proj₂ w) (proj₂ w′) b ∷ [])
          new-x : ∀ xs → LanesX′ (CS.SR.cmap N (CS.one N q b acc) xs) (CS′.SR.cmap N (CS′.one N q b acc′) xs)
          new-x [] = []
          new-x ((st , _) ∷ xs) = pw-++ (by-x st (does (st ≟ᵖ (q ⊕ [ ix 1 ])))) (new-x xs)

      concat-x : ∀ N y → Same (Joiners.flat-core n f s ρ uρ ρι ρ* uρ* E  p p* a  a*  (mergeᶠ (just k)) Os  Ls  Lc  al  lk)
                              (Joiners.flat-core n f s ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ (mergeᶠ (just k)) Os′ Ls′ Lc′ al′ lk′) N y
      concat-x N y = same (tabs-x (mergeᶠ (just k)) lanes lanes′ pw y) (tabs-late-x (mergeᶠ (just k)) lanes lanes′ pw y) (tabs-lt-x (mergeᶠ (just k)) lanes lanes′ pw y) (tabs-put-x (mergeᶠ (just k)) lanes lanes′ pw y)
        where
          lanes : ∀ N → List (P.LaneRec N)
          lanes N = CS.Seats N
          lanes′ : ∀ N → List (P′.LaneRec N)
          lanes′ N = CS′.Seats N
          pw : LanesX′ (lanes N) (lanes′ N)
          pw = subst (λ es → LanesX′ (lanes N) (CS′.SR.recs N es [])) (ent-same k N) (recs-x N (ConcatSeat.entriesAt n f s ρ uρ ρι ρ* uρ* E p p* a a* k N) [])

    -- Each value's lane, of either side.
    valLanes : ∀ N → List (P.LaneRec N)
    valLanes N = L.map (P.valRec N) (valsAt N)

    valLanes′ : ∀ N → List (P′.LaneRec N)
    valLanes′ N = L.map (P′.valRec N) (valsAt N)

    -- Each joiner's map and late rows are its subscriptions'.
    merge-coh : ∀ (al : Aligned (maps E) ρ Sp p p*) (al′ : Aligned (maps E′) ρ Sp′ p p*) N y
                → Same (Joiners.flat-core n f s ρ uρ ρι ρ* uρ* E  p p* a  a*  (mergeᶠ nothing) Os  Ls  Lc  al  lk)
                       (Joiners.flat-core n f s ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ (mergeᶠ nothing) Os′ Ls′ Lc′ al′ lk′) N y
    merge-coh al al′ N y =
      same (tabs-x (mergeᶠ nothing) valLanes valLanes′ (map-x N (valsAt N)) y) (tabs-late-x (mergeᶠ nothing) valLanes valLanes′ (map-x N (valsAt N)) y) (tabs-lt-x (mergeᶠ nothing) valLanes valLanes′ (map-x N (valsAt N)) y)
           (tabs-put-x (mergeᶠ nothing) valLanes valLanes′ (map-x N (valsAt N)) y)

    switch-coh : ∀ (al : Aligned (maps E) ρ Sp p p*) (al′ : Aligned (maps E′) ρ Sp′ p p*) N y
                → Same (Joiners.flat-core n f s ρ uρ ρι ρ* uρ* E  p p* a  a*  switchᶠ Os  Ls  Lc  al  lk)
                       (Joiners.flat-core n f s ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ switchᶠ Os′ Ls′ Lc′ al′ lk′) N y
    switch-coh al al′ N y =
      same (tabs-x switchᶠ valLanes valLanes′ (map-x N (valsAt N)) y) (tabs-late-x switchᶠ valLanes valLanes′ (map-x N (valsAt N)) y) (tabs-lt-x switchᶠ valLanes valLanes′ (map-x N (valsAt N)) y)
           (tabs-put-x switchᶠ valLanes valLanes′ (map-x N (valsAt N)) y)

    exhaust-coh : ∀ (al : Aligned (maps E) ρ Sp p p*) (al′ : Aligned (maps E′) ρ Sp′ p p*) N y
                → Same (Joiners.flat-core n f s ρ uρ ρι ρ* uρ* E  p p* a  a*  exhaustᶠ Os  Ls  Lc  al  lk)
                       (Joiners.flat-core n f s ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ exhaustᶠ Os′ Ls′ Lc′ al′ lk′) N y
    exhaust-coh al al′ N y =
      same (tabs-x exhaustᶠ valLanes valLanes′ (map-x N (valsAt N)) y) (tabs-late-x exhaustᶠ valLanes valLanes′ (map-x N (valsAt N)) y) (tabs-lt-x exhaustᶠ valLanes valLanes′ (map-x N (valsAt N)) y)
           (tabs-put-x exhaustᶠ valLanes valLanes′ (map-x N (valsAt N)) y)

    -- Each joiner's, at the hots' liveness its lanes read.
    joiners-coh′ : ∀ op (al : Aligned (maps E) ρ Sp p p*) (al′ : Aligned (maps E′) ρ Sp′ p p*) N y
                → Same (Joiners.flat-core n f s ρ uρ ρι ρ* uρ* E  p p* a  a*  op Os  Ls  Lc  al  lk)
                       (Joiners.flat-core n f s ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ op Os′ Ls′ Lc′ al′ lk′) N y
    joiners-coh′ (mergeᶠ nothing) = merge-coh
    joiners-coh′ (mergeᶠ (just k)) = concat-x k
    joiners-coh′ switchᶠ = switch-coh
    joiners-coh′ exhaustᶠ = exhaust-coh

    -- THE JOINERS' MAP AND LATE ROWS ARE THE SUBSCRIPTIONS', their hots
    -- live where each source's are.
  joiners-coh : ∀ {Sp Sp′} (Os : X.Src Sp) (Os′ : X′.Src Sp′) (Ls : X.Lanes) (Ls′ : X′.Lanes) (Lc : X.LanesCoh Ls) (Lc′ : X′.LanesCoh Ls′)
              → (∀ N y → Same (Out.rel Os) (Out.rel Os′) N y) → LanesX Ls Ls′
              → ∀ op (al : Aligned (maps E) ρ Sp p p*) (al′ : Aligned (maps E′) ρ Sp′ p p*) (lk : LinkedOn (maps E) ρ Sp p p*) (lk′ : LinkedOn (maps E′) ρ Sp′ p p*) N y
              → Same (Joiners.flat-core n f s ρ uρ ρι ρ* uρ* E  p p* a  a*  op Os  Ls  Lc  al  lk)
                     (Joiners.flat-core n f s ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ op Os′ Ls′ Lc′ al′ lk′) N y
  joiners-coh Os Os′ Ls Ls′ Lc Lc′ os≡ ls≡ op al al′ lk lk′ = On.joiners-coh′ Os Os′ Ls Ls′ Lc Lc′ os≡ ls≡ lk lk′ op al al′
