{-# OPTIONS --safe --guardedness #-}

-- EVERY ELABORATED PROGRAM IS LED: past the instant it is subscribed in,
-- everything it shows follows a `begin` of the same instant.  By
-- induction over the program, whatever its handles are bound to, so long
-- as they are led.
--
-- FLATMAP IS WHERE A `begin` CHANGES HANDS.  Its outer is shared, and read
-- twice: once for its begins, by the lane subscribed first, and once for
-- its values.  A value starts an inner in the outer's instant, whose
-- `begin` the first reading has shown by then (`cross`).
module simultaneous.LedElab where

open import Data.Bool using (Bool; true; false; T)
open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; Later; FlatOp; mergeᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import Data.List.Relation.Unary.All using (_∷_; lookup)
open import denotation.Position using (Pos; Instant; instant; ix; last; sub; _⊕_)
open import denotation.Events using (Timeline; ending; <ᵖ-part)
open import denotation.EmissionSet using (EmissionSet; Den; Ev; DenEnv; hot; enter; approx; Proper; Few; Rejoin; shown; heard; ended; late; out; end; _≺_; _≼_;
  at-out; at-end; on-out; spin; Truncate; module Op; module Merge)
open import denotation.Read using (Visible)
open import denotation.Laws using (inv-approx; good-cons)
open import denotation.Laws.Modulus using (≺→≼; ≼-refl; ≼-trans; ≼-split; ≺-ext; ≺-trans; ≺-irrefl; ≺-≼-≺)
open import denotation.Laws.Rejoined using (row-reach)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import denotation.Laws.Worlds.Leaves using (of-reach)
open import denotation.Laws.Worlds using (GoodEnv; Hots; Ok; InvD; InvAt; Lawful; _∪ʰ_; ok-step; ok-in; step; here; plain-ix; real-snoc; ⊕-assoc)
open import simultaneous.InstEmit using (InstEmit; begin; value; valuesOf)
open import simultaneous.Instants using (_≺ⁱ_; triⁱ; irrⁱ; transⁱ; instant-≺)
open import simultaneous.LaneView using (join-out; join-end; join-in)
open import simultaneous.Led using (LedAt; By; raise; few-of; past-sub; under-≺; of-calm; map-led; scan-led; take-led; defer-led; connect-led; proper-led; hot-led; flat-led; flat-to;
  flat-from; module Joined; module Each)
open import simultaneous.LedCold using (IsBegin; both-calm; cold-led)
open import simultaneous.SObs using (ext; module Elaborate)
open import simultaneous.TakeCut using (inst-⊕)

open Elaborate {C = Timeline} ending using (IE; both; elab; srcLane; outLane; begins; beginsOf; blockˢ; values; scanIE; mapIE; passes; flatMapˢ)

-- Every handle is led, wherever it is read from `ι` on.
LedEnv : ∀ {Γ Δ} → Instant → DenEnv Δ → (∀ {X} → X ∈ L.map IE Γ → X ∈ Δ) → Set₁
LedEnv {Γ} ι ρ r = ∀ {X} (j : X ∈ Γ) p → ¬ instant p ≺ⁱ ι → LedAt IsBegin (instant p) (enter (lookup ρ (r (∈-map⁺ IE j))) p)

-- No earlier than an instant no earlier than another.
not-down : ∀ {i j k} → ¬ i ≺ⁱ j → ¬ j ≺ⁱ k → ¬ i ≺ⁱ k
not-down {i} {j} {k} ij jk ik with triⁱ j k
... | inj₁ a           = jk a
... | inj₂ (inj₁ refl) = ij ik
... | inj₂ (inj₂ b)    = ij (transⁱ ik b)

same-not : ∀ {i j} → i ≡ j → ¬ i ≺ⁱ j
same-not refl = irrⁱ

at-inst : ∀ {A i j} (t : EmissionSet (IE A)) → i ≡ j → LedAt IsBegin i t → LedAt IsBegin j t
at-inst t refl L {y} {e} = L {y} {e}

------------------------------------------------------------------------
-- FlatMap

module Flat {Γ Δ A B} (n : ℕ) (op : FlatOp) (f : A → Obs Timeline Γ B) (s₀ : Obs Timeline Γ A) (rn : ∀ {X} → X ∈ L.map IE Γ → X ∈ Δ)
            (ρ : DenEnv Δ) (g : GoodEnv ρ) (p : Pos) (ok : Ok (Hots ρ) p) where

  k : Bool → Obs Timeline (⊤ ∷ Δ) (IE A)
  k c = srcLane rn s₀ c

  m : Bool → Obs Timeline (IE A ∷ ⊤ ∷ Δ) (IE B)
  m c = outLane rn op f c

  src : Obs Timeline (⊤ ∷ Δ) (IE A)
  src = k false

  inner : A → Obs Timeline (IE A ∷ ⊤ ∷ Δ) (IE B)
  inner a = elab (λ i → there (there (rn i))) (f a)

  srcO : Obs Timeline (⊤ ∷ Δ) (IE A)
  srcO = flatMap (mergeᶠ (just 1)) k (of both)

  bodyO : Obs Timeline (IE A ∷ ⊤ ∷ Δ) (IE B)
  bodyO = flatMap (mergeᶠ nothing) m (of both)

  p₀ r b : Pos
  p₀ = p ⊕ [ ix 0 ]
  r  = p₀ ⊕ [ ix 1 ]
  b  = p₀ ⊕ [ ix 0 ]

  -- The trigger, and the outer shared under it.
  trig : EmissionSet ⊤
  trig = Proper (enter (Op.empty {⊤}) (p ⊕ [ ix 1 ]))

  ρ₁ : DenEnv (⊤ ∷ Δ)
  ρ₁ = hot trig ∷ ρ

  private
    F₀ : Den ⊤ → Den (IE B)
    F₀ h = approx n (connect srcO bodyO) (h ∷ ρ)

    I₀ : InvD (Hots ρ) (Op.empty {⊤})
    I₀ = inv-approx n empty ρ g

    IF₀ : ∀ {t} → Lawful t → InvD (Hots ρ ∪ʰ t) (F₀ (hot t))
    IF₀ L = inv-approx n (connect srcO bodyO) (hot _ ∷ ρ) (good-cons L g)

  g₁ : GoodEnv ρ₁
  g₁ = good-cons (src-lawful {s = Op.empty {⊤}} {F = F₀} I₀ IF₀ p ok) g

  ok₁ : Ok (Hots ρ₁) p₀
  ok₁ = body-ok {s = Op.empty {⊤}} {F = F₀} I₀ IF₀ p ok

  σ h : EmissionSet (IE A)
  σ = enter (approx n srcO ρ₁) r
  h = Proper σ

  ρ₂ : DenEnv (IE A ∷ ⊤ ∷ Δ)
  ρ₂ = hot h ∷ ρ₁

  private
    F₁ : Den (IE A) → Den (IE B)
    F₁ d = approx n bodyO (d ∷ ρ₁)

    I₁ : InvD (Hots ρ₁) (approx n srcO ρ₁)
    I₁ = inv-approx n srcO ρ₁ g₁

    IF₁ : ∀ {t} → Lawful t → InvD (Hots ρ₁ ∪ʰ t) (F₁ (hot t))
    IF₁ L = inv-approx n bodyO (hot _ ∷ ρ₁) (good-cons L g₁)

  Lw : Lawful h
  Lw = src-lawful {s = approx n srcO ρ₁} {F = F₁} I₁ IF₁ p₀ ok₁

  g₂ : GoodEnv ρ₂
  g₂ = good-cons Lw g₁

  ok₂ : Ok (Hots ρ₂) b
  ok₂ = body-ok {s = approx n srcO ρ₁} {F = F₁} I₁ IF₁ p₀ ok₁

  -- Everything is subscribed in `p`'s instant.
  i₀ : instant p₀ ≡ instant p
  i₀ = inst-⊕ p [ ix 0 ]

  ir : instant r ≡ instant p
  ir = trans (inst-⊕ p₀ [ ix 1 ]) i₀

  ib : instant b ≡ instant p
  ib = trans (inst-⊕ p₀ [ ix 0 ]) i₀

  -- The two readings' subscriptions, in order.
  p₁ p₂ : Pos
  p₁ = (b ⊕ [ ix 0 ]) ⊕ [ ix 1 ]
  p₂ = (b ⊕ [ ix 1 ]) ⊕ [ ix 1 ]

  i₁ : instant p₁ ≡ instant p
  i₁ = trans (inst-⊕ (b ⊕ [ ix 0 ]) [ ix 1 ]) (trans (inst-⊕ b [ ix 0 ]) ib)

  i₂ : instant p₂ ≡ instant p
  i₂ = trans (inst-⊕ (b ⊕ [ ix 1 ]) [ ix 1 ]) (trans (inst-⊕ b [ ix 1 ]) ib)

  p₁₂ : p₁ ≺ p₂
  p₁₂ = subst₂ _≺_ (sym (⊕-assoc b [ ix 0 ] [ ix 1 ])) (sym (⊕-assoc b [ ix 1 ] [ ix 1 ])) (Equivalence.from T-≡ (<ᵖ-part b [ ix 1 ] [ ix 1 ] refl))

  okp₁ : Ok (Hots ρ₂) p₁
  okp₁ = ok-step (b ⊕ [ ix 0 ]) (ok-in ok₂ (step here plain-ix) (real-snoc b plain-ix (proj₁ ok₂)))

  okp₂ : Ok (Hots ρ₂) p₂
  okp₂ = ok-step (b ⊕ [ ix 1 ]) (ok-step b ok₂)

  -- The trigger ends in `p`'s instant, and shows nothing past it.
  trig-calm : ∀ s → ¬ instant s ≺ⁱ instant p → ∀ {y e} → Rejoin s trig y e → instant s ≡ instant y
  trig-calm s ns {y} rj = go rj
    where
      at : ∀ {q e} → trig q e → instant q ≡ instant p
      at ((at-end , _) , _) = trans (inst-⊕ (p ⊕ [ ix 1 ]) [ last ]) (inst-⊕ p [ ix 1 ])

      same : ∀ {q} → instant q ≡ instant p → s ≺ q → instant s ≡ instant (q ⊕ [ sub s ])
      same {q} iq sq with triⁱ (instant s) (instant p)
      ... | inj₁ a           = ⊥-elim (ns a)
      ... | inj₂ (inj₁ e)    = trans e (trans (sym iq) (sym (inst-⊕ q [ sub s ])))
      ... | inj₂ (inj₂ a)    = ⊥-elim (irr (instant-≺ q s (subst (_≺ⁱ instant s) (sym iq) a)))
        where
          irr : q ≺ s → ⊥
          irr qs = ≺-irrefl {s} (≺-trans {s} {q} {s} sq qs)

      go : ∀ {y e} → Rejoin s trig y e → instant s ≡ instant y
      go (shown {q} x _ sq) = same {q} (at x) sq
      go (heard {q} x sq)   = same {q} (at x) sq
      go (ended {q} x sq)   = same {q} (at x) sq
      go (late _ _)         = sym (inst-⊕ s [ last ])

  block-led : ∀ s → ¬ instant s ≺ⁱ instant p → LedAt IsBegin (instant s) (enter (approx n (blockˢ {X = IE A}) ρ₁) s)
  block-led s ns rw v lt with Each.from-src (λ _ → []) (hot trig) s rw v
  ... | q , e′ , (x , _) , _ , iq , _ = ⊥-elim (irrⁱ (subst (instant s ≺ⁱ_) (sym (trans (trig-calm s ns x) iq)) lt))

  module _ (srcLed : ∀ s → Ok (Hots ρ₁) s → ¬ instant s ≺ⁱ instant p → LedAt IsBegin (instant s) (enter (approx n src ρ₁) s))
           (innerLed : ∀ a s → Ok (Hots ρ₂) s → ¬ instant s ≺ⁱ instant p → LedAt IsBegin (instant s) (enter (approx n (inner a) ρ₂) s)) where

    σ-led : LedAt IsBegin (instant r) σ
    σ-led = flat-led (mergeᶠ (just 1)) (Op.of both) (λ c → approx n (k c) ρ₁) (inv-approx n (of both) ρ₁ g₁) (λ c → inv-approx n (k c) ρ₁ g₁) r (ok-step p₀ ok₁) irrⁱ
      (λ x _ lt → both-calm r x lt) lane
      where
        lane : ∀ c s → Ok (Hots ρ₁) s → ¬ instant s ≺ⁱ instant r → LedAt IsBegin (instant s) (enter (approx n (k c) ρ₁) s)
        lane true  s oks ns = block-led s (λ lt → ns (subst (instant s ≺ⁱ_) (sym ir) lt))
        lane false s oks ns = srcLed s oks (λ lt → ns (subst (instant s ≺ⁱ_) (sym ir) lt))

    h-led : LedAt IsBegin (instant r) h
    h-led = proper-led σ-led

    Bᵇ : EmissionSet (IE B)
    Bᵇ = enter (approx n begins ρ₂) p₁

    private
      module Eb = Each (beginsOf {A} {B}) (hot h) p₁
      module Ev′ = Each (valuesOf {A}) (hot h) p₂

      hot-inv : InvAt (Hots ρ₂) p₁ (enter (hot h) p₁)
      hot-inv = inv-approx n (connected (here refl)) ρ₂ g₂ p₁ okp₁

    begins-led : LedAt IsBegin (instant p₁) Bᵇ
    begins-led = Eb.each-led hot-inv (λ { refl → begin , [] , refl , refl }) (hot-led Lw h-led p₁ (same-not (trans i₁ (sym ir))))

    -- A begin among the first reading's rows.
    K : Pos → Set
    K y = Bᵇ y (out begin)

    at-most : ∀ (a : IE A) → beginsOf {A} {B} a ≡ [] ⊎ Σ (IE B) λ c → beginsOf a ≡ c ∷ []
    at-most begin     = inj₂ (_ , refl)
    at-most (value _) = inj₁ refl

    -- What the second reading shows, the first has shown a begin before.
    cross : ∀ {q e} → enter (approx n (values {Δ = ⊤ ∷ Δ} {A = A}) ρ₂) p₂ q e → Visible e → instant p ≺ⁱ instant q → ¬ ¬ (Σ Pos λ y → K y × instant y ≡ instant q × y ≼ q)
    cross {q} x v lt ¬z with Ev′.from-src x v
    ... | q′ , e′ , (rj , _) , v′ , iq , le = go rj v′ iq le
      where
        from : ∀ {c e} → h c e → Visible e → instant (c ⊕ [ sub p₂ ]) ≡ instant q → (c ⊕ [ sub p₂ ]) ≼ q → ⊥
        from {c} xc vc iq le = h-led xc vc (subst₂ _≺ⁱ_ (sym ir) (sym ic) lt) λ (y , a , xy , wa , iy , yc) → found y a xy wa iy yc
          where
            ic : instant c ≡ instant q
            ic = trans (sym (inst-⊕ c [ sub p₂ ])) iq

            found : ∀ y a → h y (out a) → IsBegin a → instant y ≡ instant c → y ≼ c → ⊥
            found y a xy refl iy yc = ¬z (Eb.hd y₁ , Eb.hd-in hot-inv at-most row refl , trans (Eb.hd-inst y₁) (trans (inst-⊕ y [ sub p₁ ]) (trans iy ic)) ,
                ≺→≼ {Eb.hd y₁} {q} (≺-≼-≺ {Eb.hd y₁} {c ⊕ [ sub p₂ ]} {q} before le))
              where
                y₁ : Pos
                y₁ = y ⊕ [ sub p₁ ]

                past : p₁ ≺ y
                past = instant-≺ p₁ y (subst₂ _≺ⁱ_ (sym i₁) (sym (trans iy ic)) lt)

                few : Few h y
                few = let (ks , c) = few-of (approx n srcO ρ₁) r (proj₁ xy) tt in ks , λ z zy → c (proj₁ z) zy

                row : enter (hot h) p₁ y₁ (out begin)
                row = shown xy tt past , row-reach {j = p₁} Lw xy few past {out begin}

                at : Eb.hd y₁ ≡ y ⊕ (sub p₁ ∷ ix 1 ∷ ix 0 ∷ [])
                at = trans (Eb.hd-at y₁) (⊕-assoc y [ sub p₁ ] (ix 1 ∷ ix 0 ∷ []))

                before : Eb.hd y₁ ≺ (c ⊕ [ sub p₂ ])
                before = subst (_≺ (c ⊕ [ sub p₂ ])) (sym at) (split (≼-split {y} {c} yc))
                  where
                    split : y ≺ c ⊎ y ≡ c → (y ⊕ (sub p₁ ∷ ix 1 ∷ ix 0 ∷ [])) ≺ (c ⊕ [ sub p₂ ])
                    split (inj₁ yc′) = ≺-trans {y ⊕ (sub p₁ ∷ ix 1 ∷ ix 0 ∷ [])} {c} {c ⊕ [ sub p₂ ]}
                      (under-≺ {X = h} (Lawful.flat Lw) (sub p₁ ∷ ix 1 ∷ ix 0 ∷ []) xy xc yc′) (≺-ext c [])
                    split (inj₂ refl) = Equivalence.from T-≡ (<ᵖ-part y (ix 1 ∷ ix 0 ∷ []) [] (Equivalence.to T-≡ p₁₂))

        go : ∀ {q′ e′} → Rejoin p₂ h q′ e′ → Visible e′ → instant q′ ≡ instant q → q′ ≼ q → ⊥
        go (shown y _ _) v iq le = from y v iq le
        go (ended y _)   v iq le = from y tt iq le
        go (late _ _)    v iq le = irrⁱ (subst (_≺ⁱ instant q) (trans (sym (trans (inst-⊕ p₂ [ last ]) i₂)) iq) lt)

    -- The two readings merged.
    merged : LedAt IsBegin (instant p) (enter (approx n bodyO ρ₂) b)
    merged {y} {e} rw v lt ¬b = go {e} (proj₁ rw) v rw
      where
        mm : Bool → Den (IE B)
        mm c = approx n (m c) ρ₂

        O : EmissionSet Bool
        O = enter (Op.of both) b

        Mg : EmissionSet (IE B)
        Mg = Merge.JoinT mm O

        give : ∀ {g e s} → Truncate Mg y e → Visible e → ∀ c → O s (out c) → enter (mm c) (s ⊕ [ ix 1 ]) g (out begin) → (s ⊕ [ ix 1 ]) ≺ g
             → instant g ≡ instant y → g ≼ y → ⊥
        give {g} rw v c xs r sg ig le = ¬b (g , begin , raise {t = Mg} rw v le (join-in (mergeᶠ nothing) mm O xs tt (r , sg) (λ ()) tt) , refl , ig , le)

        x₁ : O (b ⊕ [ ix 0 ]) (out true)
        x₁ = at-out , of-reach b 0 both {b ⊕ [ ix 0 ]} {out true}

        first : ∀ {e} → Truncate Mg y e → Visible e → ∀ {g} → K g → instant g ≡ instant y → g ≼ y → ⊥
        first rw v {g} kg = give rw v true x₁ kg (past-sub (inv-approx n begins ρ₂ g₂ p₁ okp₁) kg)

        lane : ∀ {e e′ s c} → Truncate Mg y e → Visible e → O s (out c) → enter (mm c) (s ⊕ [ ix 1 ]) y e′ → Visible e′ → ⊥
        lane rw v (at-out , _) l v′ = begins-led l v′ (subst (_≺ⁱ instant y) (sym i₁) lt) λ { (g , .begin , kg , refl , ig , le) → first rw v kg ig le }
        lane rw v xs@(on-out at-out , _) l v′ = J.joined (λ x vx l → cross x vx (subst (_≺ⁱ _) i₂ l))
            (λ a s oks ns → innerLed a s oks (λ l → ns (subst (instant s ≺ⁱ_) (sym i₂) l)))
            (proj₁ (flat-to op inn (approx n values ρ₂) p₂ l)) v′ (subst (_≺ⁱ instant y) (sym i₂) lt) λ
              { (inj₁ (g , .begin , x , refl , ig , le)) → give rw v false xs (in-lane x le) (past-sub (inv-approx n (m false) ρ₂ g₂ p₂ okp₂) (in-lane x le)) ig le
              ; (inj₂ (g , kg , ig , le))                → first rw v kg ig le }
          where
            inn : A → Den (IE B)
            inn a = approx n (inner a) ρ₂
            module J = Joined op (approx n values ρ₂) inn (inv-approx n values ρ₂ g₂) (λ a → inv-approx n (inner a) ρ₂ g₂) p₂ okp₂ IsBegin (instant p₂) irrⁱ K
            in-lane : ∀ {g} → _ → g ≼ y → enter (mm false) p₂ g (out begin)
            in-lane x le = flat-from op inn (approx n values ρ₂) p₂ (raise (flat-to op inn (approx n values ρ₂) p₂ l) v′ le x)

        go : ∀ {e} → Mg y e → Visible e → Truncate Mg y e → ⊥
        go {out _} j v rw with join-out (mergeᶠ nothing) mm O j
        ... | s , c , xs , _ , (l , _) , _ = lane rw v xs l tt
        go {end} j v rw with join-end (mergeᶠ nothing) mm O j
        ... | inj₁ xe = both-calm b xe (subst (_≺ⁱ instant y) (sym ib) lt)
        ... | inj₂ (s , c , xs , _ , (l , _) , _) = lane rw v xs l tt

    flat : LedAt IsBegin (instant p) (enter (approx n (connect empty (connect srcO bodyO)) ρ) p)
    flat = connect-led (Op.empty {⊤}) F₀ p (connect-led (approx n srcO ρ₁) F₁ p₀ (at-inst (enter (approx n bodyO ρ₂) b) (sym ib) (λ {y} {e} → merged {y} {e})))

------------------------------------------------------------------------
-- Every program

elab-led : ∀ n {Γ Δ A} (o : Obs Timeline Γ A) (r : ∀ {X} → X ∈ L.map IE Γ → X ∈ Δ) (ρ : DenEnv Δ) → GoodEnv ρ → ∀ {ι} → LedEnv {Γ} ι ρ r
         → ∀ p → Ok (Hots ρ) p → ¬ instant p ≺ⁱ ι → LedAt IsBegin (instant p) (enter (approx n (elab r o) ρ) p)
elab-led n (cold c) r ρ g le p ok np = cold-led n ρ g c p ok
elab-led n empty r ρ g le p ok np (at-end , _) _ lt = ⊥-elim (irrⁱ (subst (instant p ≺ⁱ_) (inst-⊕ p [ last ]) lt))
elab-led n (of xs) r ρ g le p ok np = of-calm (L.map value xs) p
elab-led n (map f s) r ρ g le p ok np = map-led (mapIE f) (approx n (elab r s) ρ) p (λ { refl → refl }) (elab-led n s r ρ g le p ok np)
elab-led n (scan f z s) r ρ g le p ok np =
  map-led proj₂ (Op.scan (scanIE f) (z , begin) (approx n (elab r s) ρ)) p (λ e → e)
    (scan-led (scanIE f) (z , begin) (approx n (elab r s) ρ) p (λ { _ refl _ _ → refl }) (elab-led n s r ρ g le p ok np))
elab-led n (takeWhile i c s) r ρ g le p ok np = take-led i (passes c) (approx n (elab r s) ρ) p (λ { refl → tt }) (elab-led n s r ρ g le p ok np)
elab-led n (flatMap op f s) r ρ g {ι} le p ok np = Fl.flat
  (λ s′ oks ns → elab-led n s (λ i → there (r i)) Fl.ρ₁ Fl.g₁ le s′ oks (not-down ns np))
  (λ a s′ oks ns → elab-led n (f a) (λ i → there (there (r i))) Fl.ρ₂ Fl.g₂ le s′ oks (not-down ns np))
  where module Fl = Flat n op f s r ρ g p ok
elab-led n {Γ} (connect {A = X} s b) r ρ g {ι} le p ok np = connect-led ds F p (elab-led n b (ext r) (hot h ∷ ρ) (good-cons Lw g) env (p ⊕ [ ix 0 ])
    (body-ok {s = ds} {F = F} Is IF p ok) (same-not (inst-⊕ p [ ix 0 ])))
  where
    ds = approx n (elab r s) ρ
    F = λ d → approx n (elab (ext r) b) (d ∷ ρ)
    h = Proper (enter ds (p ⊕ [ ix 1 ]))
    Is = inv-approx n (elab r s) ρ g
    IF : ∀ {t} → Lawful t → InvD (Hots ρ ∪ʰ t) (F (hot t))
    IF L = inv-approx n (elab (ext r) b) (hot _ ∷ ρ) (good-cons L g)
    Lw = src-lawful {s = ds} {F = F} Is IF p ok
    env : LedEnv {X ∷ Γ} (instant p) (hot h ∷ ρ) (ext r)
    env (here refl) q nq = hot-led Lw (proper-led (elab-led n s r ρ g le (p ⊕ [ ix 1 ]) (ok-step p ok) (λ lt → np (subst (_≺ⁱ ι) (inst-⊕ p [ ix 1 ]) lt)))) q
      (λ lt → nq (subst (instant q ≺ⁱ_) (inst-⊕ p [ ix 1 ]) lt))
    env (there j) q nq = le j q (not-down nq np)
elab-led n (connected i) r ρ g le p ok np = le i p np
elab-led zero (defer l) r ρ g le p ok np (spin _ , _) () lt
elab-led (suc n) (defer l) r ρ g {ι} le p ok np = defer-led (approx n (elab r (Later.force l)) ρ) p (elab-led n (Later.force l) r ρ g le (p ⊕ [ ix 1 ]) (ok-step p ok)
  (λ lt → np (subst (_≺ⁱ ι) (inst-⊕ p [ ix 1 ]) lt)))
