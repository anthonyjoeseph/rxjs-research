-- WHERE THE CLOSER'S ROWS LIE: its concat's own few rows, or a few
-- fixed steps below a row of the hot it reads.  The closer's first lane
-- reads the hot once; its second, one `of`, starts where the first ends,
-- and the first ends at the hot's end, at a lane's, or at once.
module simultaneous.CloserRows where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (s≤s; z≤n)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)

open import Tree using (mergeᶠ)
open import denotation.Position using (Pos; Path; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh; ofᴱ)
open import denotation.EmissionSet using (Den; EmissionSet; enter; DenEnv; Ev; out; end; hot; InE; at-out; at-end; on-out;
  shown; heard; ended; late; module Op; module Merge; module Bounded; module Values)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-≼-≺; ≺-trans)
open import denotation.Laws.Cut using (ix-asc)
open import denotation.Laws.Worlds using (⊕-assoc; ⊕-injˡ)
open import denotation.Laws.Worlds.Leaves using (of-reach; of-end; ine-pin)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.HeldComb using (ev)
open import simultaneous.CombSent using (assoc³)
open import simultaneous.InstEmit using (instEmit; value; mark; outerDone)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; closer; closing; marked)

-- Steps below a position, as one path.
a2 : ∀ y a b → (y ⊕ [ a ]) ⊕ [ b ] ≡ y ⊕ (a ∷ b ∷ [])
a2 y a b = ⊕-assoc y [ a ] [ b ]

a4 : ∀ y a b c d → (((y ⊕ [ a ]) ⊕ [ b ]) ⊕ [ c ]) ⊕ [ d ] ≡ y ⊕ (a ∷ b ∷ c ∷ d ∷ [])
a4 y a b c d = trans (cong (_⊕ [ d ]) (assoc³ y a b c)) (⊕-assoc y (a ∷ b ∷ c ∷ []) [ d ])

a5 : ∀ y a b c d f → ((((y ⊕ [ a ]) ⊕ [ b ]) ⊕ [ c ]) ⊕ [ d ]) ⊕ [ f ] ≡ y ⊕ (a ∷ b ∷ c ∷ d ∷ f ∷ [])
a5 y a b c d f = trans (cong (_⊕ [ f ]) (a4 y a b c d)) (⊕-assoc y (a ∷ b ∷ c ∷ d ∷ []) [ f ])

-- An `of` of at most one value: its value's row, then its end.
data Short {X : Set} : List X → Set where
  none : Short []
  one  : ∀ x → Short [ x ]

short-rows : ∀ {X} p {xs : List X} → Short xs → ∀ {k e} → InE (ofᴱ p 0 xs) k e → k ≡ p ⊕ [ ix 0 ] ⊎ k ≡ p ⊕ [ last ]
short-rows p none    at-end          = inj₂ refl
short-rows p (one x) at-out          = inj₁ refl
short-rows p (one x) (on-out at-end) = inj₂ refl

closing-short : ∀ {A B} (x : IE A) → Short (closing {A} {B} x)
closing-short (instEmit (value _) n) = one _
closing-short (instEmit (mark _) _)  = none

module _ {A B : Set} (σ : EmissionSet (IE A)) (s : Pos) where

  s₀ s₁ s₂ : Pos
  s₀ = s ⊕ [ ix 0 ]
  s₁ = s₀ ⊕ [ ix 1 ]
  s₂ = s ⊕ [ ix 1 ]

  -- The closer's first lane: an `each` over the hot it reads.
  Each : Den (IE B)
  Each = Op.flatMap (mergeᶠ nothing) (λ x → Op.of (closing {A} {B} x)) (hot σ)

  -- Where that lane ends.
  data EachEnd : Pos → Set where
    e-hot  : ∀ {y} → σ y end → EachEnd (y ⊕ [ sub s₁ ])
    e-late : EachEnd (s₁ ⊕ [ last ])
    e-lane : ∀ {y e′} → σ y e′ → EachEnd (((y ⊕ [ sub s₁ ]) ⊕ [ ix 1 ]) ⊕ [ last ])

  private module Mg = Merge (λ x → Op.of (closing {A} {B} x)) (enter (hot σ) s₁)

  each-end : ∀ {c} → enter Each s₁ c end → EachEnd c
  each-end (Mg.oend (ended y _ , _) _ , _)  = e-hot y
  each-end (Mg.oend (late _ _ , _) _ , _)   = e-late
  each-end (Mg.oend (shown _ () _ , _) _ , _)
  each-end (Mg.lane _ _ _ _ () , _)
  each-end (Mg.lend {a = x} (shown y _ _ , _) _ (l , _) _ _ _ , _) with of-end _ 0 (closing {A} {B} x) (proj₁ l)
  ... | refl = e-lane y
  each-end (Mg.run () _ , _)
  each-end (Mg.rend () _ _ , _)

  -- The concat's own rows.
  fs : List Pos
  fs = s₀ ∷ s₂ ∷ (s ⊕ [ last ]) ∷ (s₀ ⊕ [ ix 0 ]) ∷ (s₂ ⊕ [ ix 0 ]) ∷ (s₁ ⊕ [ last ])
     ∷ ((s₂ ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ∷ ((s₂ ⊕ [ ix 1 ]) ⊕ [ last ])
     ∷ ((s₁ ⊕ [ last ]) ⊕ [ ix 0 ]) ∷ (((s₁ ⊕ [ last ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ∷ (((s₁ ⊕ [ last ]) ⊕ [ ix 1 ]) ⊕ [ last ]) ∷ []

  -- The steps below a hot row.
  Z : List Path
  Z = (sub s₁ ∷ []) ∷ (sub s₁ ∷ ix 0 ∷ []) ∷ (sub s₁ ∷ ix 1 ∷ ix 0 ∷ []) ∷ (sub s₁ ∷ ix 1 ∷ last ∷ [])
    ∷ (sub s₁ ∷ ix 1 ∷ last ∷ ix 0 ∷ []) ∷ (sub s₁ ∷ ix 1 ∷ last ∷ ix 1 ∷ ix 0 ∷ []) ∷ (sub s₁ ∷ ix 1 ∷ last ∷ ix 1 ∷ last ∷ []) ∷ []

  Near : Pos → Set
  Near k = k ∈ fs ⊎ Σ Pos λ y → Σ (Ev (IE A)) λ e′ → σ y e′ × Σ Path λ zs → zs ∈ Z × k ≡ y ⊕ zs

  under : ∀ {y e′ zs k} → σ y e′ → zs ∈ Z → k ≡ y ⊕ zs → Near k
  under y z eq = inj₂ (_ , _ , y , _ , z , eq)

  -- Each of the first lane's rows.
  each-near : ∀ {k e} → enter Each s₁ k e → Near k
  each-near (Mg.val (shown y _ _ , _) , _)  = under y (there (here refl)) (a2 _ _ _)
  each-near (Mg.step (shown y _ _ , _) , _) = under y (here refl) refl
  each-near (Mg.step (heard y _ , _) , _)   = under y (here refl) refl
  each-near (Mg.opin (shown _ () _ , _) , _)
  each-near (Mg.oend (ended y _ , _) _ , _) = under y (here refl) refl
  each-near (Mg.oend (late _ _ , _) _ , _)  = inj₁ (there (there (there (there (there (here refl))))))
  each-near (Mg.oend (shown _ () _ , _) _ , _)
  each-near (Mg.opass (ended y _ , _) _ , _) = under y (here refl) refl
  each-near (Mg.opass (late _ _ , _) _ , _)  = inj₁ (there (there (there (there (there (here refl))))))
  each-near (Mg.opass (shown _ () _ , _) _ , _)
  each-near (Mg.lane {a = x} (shown y _ _ , _) _ (l , _) _ _ , _) with short-rows _ (closing-short {A} {B} x) (proj₁ l)
  ... | inj₁ refl = under y (there (there (here refl))) (assoc³ _ _ _ _)
  ... | inj₂ refl = under y (there (there (there (here refl)))) (assoc³ _ _ _ _)
  each-near (Mg.lend {a = x} (shown y _ _ , _) _ (l , _) _ _ _ , _) with of-end _ 0 (closing {A} {B} x) (proj₁ l)
  ... | refl = under y (there (there (there (here refl)))) (assoc³ _ _ _ _)
  each-near (Mg.lpass {a = x} (shown y _ _ , _) _ (l , _) _ _ _ , _) with of-end _ 0 (closing {A} {B} x) (proj₁ l)
  ... | refl = under y (there (there (there (here refl)))) (assoc³ _ _ _ _)
  each-near (Mg.hand _ _ _ _ () , _)
  each-near (Mg.left _ _ (l , _) _ _ , _) = ⊥-elim (ine-pin (proj₁ l))
  each-near (Mg.run () _ , _)
  each-near (Mg.rend () _ _ , _)
  each-near (Mg.rpass () _ _ , _)
  each-near (Mg.rhand () _ , _)

  -- The concat over the two lanes, `F true` the `each`, `F false` the `outerDone`.
  module Cat (F : Bool → Den (IE B))
             (FT : ∀ {p k e} → enter (F true) p k e → enter Each p k e)
             (FF : ∀ {p k e} → enter (F false) p k e → enter (Op.of (marked outerDone ∷ [])) p k e) where

    O : EmissionSet Bool
    O = enter (Op.of (true ∷ false ∷ [])) s

    private module Bd = Bounded 1 F O

    -- The two values, each at its own index.
    nth2 : ∀ {i q a} → Values.Nth O i q a → (i ≡ 0 × q ≡ s₀ × a ≡ true) ⊎ (i ≡ 1 × q ≡ s₂ × a ≡ false)
    nth2 (Values.first (at-out , _) _)           = inj₁ (refl , refl , refl)
    nth2 (Values.first (on-out at-out , _) mn)   =
      ⊥-elim (≺-irrefl {s₀} (≺-≼-≺ {s₀} {s₂} {s₀} (ix-asc s (s≤s z≤n)) (mn (at-out , of-reach s 0 (true ∷ false ∷ []) {s₀} {out true}))))
    nth2 (Values.next nt o lt _) with nth2 nt | o
    ... | inj₁ (refl , refl , refl) | (at-out , _)        = ⊥-elim (≺-irrefl {s₀} lt)
    ... | inj₁ (refl , refl , refl) | (on-out at-out , _) = inj₂ (refl , refl , refl)
    ... | inj₂ (refl , refl , refl) | (at-out , _)        = ⊥-elim (≺-irrefl {s₂} (≺-trans {s₂} {s₀} {s₂} lt (ix-asc s (s≤s z≤n))))
    ... | inj₂ (refl , refl , refl) | (on-out at-out , _) = ⊥-elim (≺-irrefl {s₂} lt)

    -- Where a lane starts: the first at once, the second where the first ends.
    data Start : Bool → Pos → Set where
      st-each  : Start true s₁
      st-freed : Start false (s₂ ⊕ [ ix 1 ])
      st-after : ∀ {c} → EachEnd c → Start false (c ⊕ [ ix 1 ])

    start : ∀ {i q a s′} → Bd.Sub i q s′ a → Start a s′
    start (nt , st) with nth2 nt
    start (_ , Bd.room _)                       | inj₁ (refl , refl , refl) = st-each
    start (_ , Bd.freed () _)                   | inj₁ (refl , refl , refl)
    start (_ , Bd.queued () _ _ _ _)            | inj₁ (refl , refl , refl)
    start (_ , Bd.room (s≤s ()))                | inj₂ (refl , refl , refl)
    start (_ , Bd.freed _ _)                    | inj₂ (refl , refl , refl) = st-freed
    start (_ , Bd.queued _ _ (inj₁ (_ , (_ , _ , _ , nt′ , st′ , (x , _)) , refl)) _ _) | inj₂ (refl , refl , refl)
      with nth2 nt′ | st′
    ... | inj₁ (refl , refl , refl) | Bd.room _ = st-after (each-end (FT x))
    ... | inj₁ (refl , refl , refl) | Bd.freed () _
    ... | inj₁ (refl , refl , refl) | Bd.queued () _ _ _ _
    ... | inj₂ (() , _) | _
    start (_ , Bd.queued _ _ (inj₂ ()) _ _) | inj₂ (refl , refl , refl)

    -- The second lane's rows, past its start.
    od-near : ∀ {s′ k e} → Start false s′ → InE (ofᴱ s′ 0 (marked {B} outerDone ∷ [])) k e → Near k
    od-near st r with short-rows _ (one (marked {B} outerDone)) r | st
    ... | inj₁ refl | st-freed           = inj₁ (there (there (there (there (there (there (here refl)))))))
    ... | inj₂ refl | st-freed           = inj₁ (there (there (there (there (there (there (there (here refl))))))))
    ... | inj₁ refl | st-after (e-hot y)  = under y (there (there (here refl))) (assoc³ _ _ _ _)
    ... | inj₂ refl | st-after (e-hot y)  = under y (there (there (there (here refl)))) (assoc³ _ _ _ _)
    ... | inj₁ refl | st-after e-late     = inj₁ (there (there (there (there (there (there (there (there (there (here refl))))))))))
    ... | inj₂ refl | st-after e-late     = inj₁ (there (there (there (there (there (there (there (there (there (there (here refl)))))))))))
    ... | inj₁ refl | st-after (e-lane y) = under y (there (there (there (there (there (here refl)))))) (a5 _ _ _ _ _ _)
    ... | inj₂ refl | st-after (e-lane y) = under y (there (there (there (there (there (there (here refl))))))) (a5 _ _ _ _ _ _)

    lane-near : ∀ {q a k e} → Bd.Lane q a k e → Near k
    lane-near (_ , _ , sb , (x , _)) with start sb
    ... | st-each        = each-near (FT x)
    ... | st@st-freed    = od-near st (proj₁ (FF x))
    ... | st@(st-after _) = od-near st (proj₁ (FF x))

    -- A hand-off's silent row, one step past the first lane's end.
    hand-near : ∀ {c} → Bd.Queued c → Near (c ⊕ [ ix 0 ])
    hand-near (_ , _ , _ , sb) = go (start sb) refl
      where
        go : ∀ {a s′ c} → Start a s′ → s′ ≡ c ⊕ [ ix 1 ] → Near (c ⊕ [ ix 0 ])
        go st-each eq with ⊕-injˡ s₀ _ eq
        ... | refl = inj₁ (there (there (there (here refl))))
        go st-freed eq with ⊕-injˡ s₂ _ eq
        ... | refl = inj₁ (there (there (there (there (here refl)))))
        go (st-after (e-hot y)) eq with ⊕-injˡ _ _ eq
        ... | refl = under y (there (here refl)) (a2 _ _ _)
        go (st-after e-late) eq with ⊕-injˡ _ _ eq
        ... | refl = inj₁ (there (there (there (there (there (there (there (there (here refl)))))))))
        go (st-after (e-lane y)) eq with ⊕-injˡ _ _ eq
        ... | refl = under y (there (there (there (there (here refl))))) (a4 _ _ _ _ _)

    cat-near : ∀ {k e} → enter (Op.flatMap (mergeᶠ (just 1)) F (Op.of (true ∷ false ∷ []))) s k e → Near k
    cat-near (Bd.val (at-out , _) , _)                      = inj₁ (there (there (there (here refl))))
    cat-near (Bd.val (on-out at-out , _) , _)               = inj₁ (there (there (there (there (here refl)))))
    cat-near (Bd.step (on-out (on-out ()) , _) , _)
    cat-near (Bd.opin (x , _) , _)                          = ⊥-elim (ine-pin x)
    cat-near (Bd.oend (on-out (on-out at-end) , _) _ , _)   = inj₁ (there (there (here refl)))
    cat-near (Bd.opass (on-out (on-out at-end) , _) _ , _)  = inj₁ (there (there (here refl)))
    cat-near (Bd.lane _ _ l _ _ , _)                        = lane-near l
    cat-near (Bd.lend _ _ l _ _ _ , _)                      = lane-near l
    cat-near (Bd.lpass _ _ l _ _ _ , _)                     = lane-near l
    cat-near (Bd.hand _ _ _ _ h , _)                        = hand-near h
    cat-near (Bd.left _ _ l _ _ , _)                        = lane-near l
    cat-near (Bd.run () _ , _)
    cat-near (Bd.rend () _ _ , _)
    cat-near (Bd.rpass () _ _ , _)
    cat-near (Bd.rhand () _ , _)

-- THE CLOSER'S ROWS, under every approximant as under the meaning.
closer-near : ∀ m {Δ A B} (σ : EmissionSet (IE A)) (env : DenEnv Δ) s {k e}
            → enter (ev m (closer {Δ} {A} {B}) (hot σ ∷ env)) s k e → Near {A} {B} σ s k
closer-near nothing  σ env s r = Cat.cat-near σ s _ (λ x → x) (λ x → x) r
closer-near (just n) σ env s r = Cat.cat-near σ s _ (λ x → x) (λ x → x) r
