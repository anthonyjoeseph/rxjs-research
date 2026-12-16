{-# OPTIONS --guardedness #-}

-- THE TIMER BINDER'S FIRST BEGIN OF AN INSTANT IS SHOWN BEFORE A LATER
-- REPORT NOT HOLDING IT, of a binder that held it at a reported row: that
-- binder stops holding the instant, or ends, only past the begin and
-- outside it, and the scan's world puts the reported row past where its
-- tracker reads.

module simultaneous.LaneFirst where

import Data.List as L
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; zero; suc) renaming (_≟_ to _ℕ≟_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Data.Bool using (true; false; _∨_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)
open import Relation.Nullary using (¬_; yes; no)
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_; _∙_; cascade; fired; _▸_; instant; cmpInstant) renaming (lt to lt′; eq to eq′; gt to gt′)
open import denotation.Simultaneity using (eqⁱ; reflⁱ; gtⁱ)
open import denotation.Laws.Truth using (instant-⊕)
open import denotation.Events using (Timeline; fresh; <ᵖ-apart)
open import denotation.EmissionSet using (DenEnv; Ev; out; end; skip; pin; enter; hot; _≺_; _≼_; Proper)
open import denotation.Read using (Visible)
open import denotation.Laws.Worlds using (⊑-≼; Hots; GoodEnv; Ok; Lawful; ⊕-injˡ; ⊕-injʳ; ⊕-identityʳ; W; step; timer; join; InvAt;
  plain-sub; step≢root; _⊑_)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-trans; ≺-ext; ≺-≼-≺; ≼-split)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.Routed using (Held; Early; Placed; ExI; atI)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldBase using (EnvHeld; Fresh; Bound; Ann; module Binds; Outside; Fits; f-skip; f-pin; f-begin; begins; quiet)
open import simultaneous.HeldFirst using (IH)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldReader using (sub-exI)
open import simultaneous.AnnHolds using (unflat; holds-suc)
open import simultaneous.ColdRuns using (beg-open)
open import simultaneous.HeldBack using (ann-proper)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.TrackHeld using (module CombTrack)
open import simultaneous.HeldReal using (module CombReal)
open import simultaneous.TrackShows using (Jt; pos)
open import simultaneous.TimerClimb using (SameIx; same; pos-inj; module Climb)
open import simultaneous.Layers using (from≺; to≺)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; holds)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using () renaming (past to routes-past)

-- A begin of an instant holds it past.
begin-holds : ∀ {X n} (af : AIE X) → proj₂ af ≡ just (instEmit (mark begin) n) → holds n (routes-past af) ≡ true
begin-holds {X} {n} (r , just _) refl = subst (λ c → holds n c ≡ true) (sym (proj₂ (beg-open {X} r n))) (holds-suc n (proj₁ (beg-open {X} r n)))

-- A position of a world one `sub` under another names a position before it.
w-sub : ∀ {H q z y e} → W H q z → z ≡ y ⊕ [ sub e ] → e ≺ y
w-sub (step {x} _ pl) eq = ⊥-elim (plain-sub pl (⊕-injʳ x _ eq))
w-sub {y = y} (timer {e′} {l} t _ _ _) eq = ⊥-elim (step≢root y (cascade t e′ l) (sym eq))
w-sub (join {h} _ _ eh′) eq with ⊕-injˡ h _ eq | ⊕-injʳ h _ eq
... | refl | refl = eh′

module LaneFirst (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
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
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (I-M; cs′)
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Tt; Tr; track-row; IAn; Td; module ReportPast; Report; Dropped; tr-shown)
  open CombReal m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (row-clear)
  open Binds eh using (BR)
  open Climb eh using (Timed; timed; timed-one; echo; begin-fits) renaming (climb to climb₀)

  -- The scan's exempt instants take in the environment's.
  un-cs : ∀ {y} → ¬ ExI cs′ y → ¬ ExI cs y
  un-cs nx x = nx (sub-exI (λ i → there (there (there (there (there i))))) x)

  climb : ∀ {X} (j : X ∈ Γ) {y} → BR j y → ¬ ExI cs′ y → Timed y
  climb j a nx = climb₀ j a (un-cs nx)

  -- A BINDER'S TRACKER SHOWS ITS ROW before a later row of the scan, the
  -- row past where the tracker reads: a report of it holds its routes,
  -- and a drop lies past every row of its binder.
  begin-shown : ∀ {X} (J : X ∈ Γ) {yf af} → Ann (EnvHeld.bound eh J) yf (out af) → Jt J Tt ≺ yf
              → ∀ {y″ a″} → M y″ (out a″) → (yf ⊕ [ sub (Jt J Tt) ]) ≺ y″
              → ¬ ¬ M (yf ⊕ [ sub (Jt J Tt) ]) (Tr (pos J) (routes-past af))
  begin-shown {X} J {yf} {af} fa jy my yy κ =
    tr-shown J (yf , af , fa , jy) pf (λ ()) jy (proj₁ (row-clear my)) (proj₂ (row-clear my)) yy
      λ (e′ , mz , v₁ , v₂) → shown (subst (M Z) (proj₂ (v₂ (v₁ tt))) mz)
    where
      Z : Pos
      Z = yf ⊕ [ sub (Jt J Tt) ]

      pf : Proper (Ann (EnvHeld.bound eh J)) yf (out af)
      pf = ann-proper (EnvHeld.bound eh J) fa tt

      R₀ : Report Z (pos J) (routes-past af)
      R₀ = record { j = J ; idx = refl ; ya = yf ; a = af ; ann = fa ; held = refl ; J = Jt J Tt ; sits = refl ; spot = refl ; jy = jy }

      ann-inj : ∀ {x y : AIE X} → _≡_ {A = Ev (AIE X)} (out x) (out y) → x ≡ y
      ann-inj refl = refl

      rgo : ∀ {Y} (j : Y ∈ Γ) {ya a r′ Jp} → SameIx J j → Ann (EnvHeld.bound eh j) ya (out a) → r′ ≡ routes-past a
          → Z ≡ ya ⊕ [ sub Jp ] → r′ ≡ routes-past af
      rgo _ {ya} {a} same aa held sits =
        trans held (cong routes-past (ann-inj (InvAt.func (IAn J) (subst (λ y → Ann (EnvHeld.bound eh J) y (out a)) (sym (⊕-injˡ yf ya sits)) aa) fa)))

      rep : ∀ {r′} → Report Z (pos J) r′ → r′ ≡ routes-past af
      rep record { j = j ; idx = idx ; ann = aa ; held = held ; sits = sits } = rgo j (pos-inj J j (sym idx)) aa held sits

      dgo : ∀ {Y} (j : Y ∈ Γ) → SameIx J j
          → ((∀ zs {k} → Proper (Ann (EnvHeld.bound eh j)) k end → (Jt j Td ⊕ zs) ≺ k)
             → ∀ {y′ a} → Proper (Ann (EnvHeld.bound eh j)) y′ (out a) → ∀ zs → (y′ ⊕ zs) ≺ Z) → ⊥
      dgo _ same cond = ≺-irrefl {Z} (cond (ReportPast.past R₀) pf [ sub (Jt J Tt) ])

      shown : ∀ {r′} → M Z (Tr (pos J) r′) → ⊥
      shown {r′} mz with track-row mz
      ... | inj₁ R                            = κ (subst (λ r → M Z (Tr (pos J) r)) (rep R) mz)
      ... | inj₂ (_ , _ , j , idx , cond , _) = dgo j (pos-inj J j (sym idx)) cond

  -- Two annotated rows of a binder in order one label under each: in order.
  snoc-≼ : ∀ {Y} (j : Y ∈ Γ) {x y ex ey l} → Ann (EnvHeld.bound eh j) x ex → Ann (EnvHeld.bound eh j) y ey
         → (x ⊕ [ l ]) ≼ (y ⊕ [ l ]) → x ≼ y
  snoc-≼ j {x} {y} {ex} {ey} {l} ax ay le yx = ≺-irrefl {y ⊕ [ l ]} (≺-≼-≺ {y ⊕ [ l ]} {x ⊕ [ l ]} {y ⊕ [ l ]}
    (≺-trans {y ⊕ [ l ]} {x} {x ⊕ [ l ]} (to≺ (y ⊕ [ l ]) x (<ᵖ-apart y x [ l ] (from≺ y x yx) ne)) (≺-ext x [])) le)
    where
      ne : ∀ ys → x ≡ y ⊕ ys → ⊥
      ne []       eq = ≺-irrefl {y} (subst (y ≺_) (trans eq (⊕-identityʳ y)) yx)
      ne (k ∷ ks) eq = InvAt.flat (IAn j) ay (subst (λ z → Ann (EnvHeld.bound eh j) z ex) eq ax)

  -- A binder's row holding no instant `n` past it: its end, or a row whose
  -- count past it does not hold `n`.
  data Stops {Y} (n : Pos) : Ev (AIE Y) → Set where
    s-end : Stops n end
    s-out : ∀ {a} → holds n (routes-past a) ≡ false → Stops n (out a)

  -- A begin fits no stop of its instant, and a silent row is none.
  fits-stop : ∀ {Y n} {e′ : Ev (AIE Y)} → Fits (begins n) e′ → Stops n e′ → ⊥
  fits-stop {Y} {n} (f-begin {r}) (s-out h) = tf (trans (sym (begin-holds {Y} {n} (r , just (instEmit (mark begin) n)) refl)) h)
    where
      tf : true ≡ false → ⊥
      tf ()
  fits-stop f-skip ()
  fits-stop f-pin  ()

  -- A quiet row is no stop.
  quiet-stop : ∀ {Y n} {e′ : Ev (AIE Y)} → Fits quiet e′ → Stops n e′ → ⊥
  quiet-stop f-skip ()
  quiet-stop f-pin  ()

  -- NO BINDER STOPS HOLDING A TIMER BINDER'S INSTANT UNDER ITS FIRST
  -- BEGIN, AT THAT INSTANT: the stop lies under a row of the instant's one
  -- timer binder, at or past the begin; past it, the stop is outside it.
  stop-at : ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
          → ∀ {n yf af} → Ann (EnvHeld.bound eh J) yf (out af) → proj₂ af ≡ just (instEmit (mark begin) n) → instant yf ≡ cascade t e l
          → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs′ y)
          → (∀ {y′ e′} → Ann (EnvHeld.bound eh J) y′ e′ → Visible e′ → instant y′ ≡ cascade t e l → yf ≼ y′)
          → ∀ {Y} (Js : Y ∈ Γ) {hq aq} → Ann (EnvHeld.bound eh Js) hq (out aq) → (holds n (proj₁ aq) ∨ holds n (routes-past aq)) ≡ true
          → instant hq ≡ cascade t e l → Jt Js Tt ≺ hq
          → ∀ {y′ e′} → Ann (EnvHeld.bound eh Js) y′ e′ → hq ≼ y′ → Stops n e′ → instant y′ ≡ cascade t e l
          → yf ≺ y′ × (∀ ys → y′ ≡ yf ⊕ ys → ⊥)
  stop-at J {t} {e} {l} w {n} {yf} {af} fa fb fi ex first Js {hq} {aq} aqa hh hi jq {y′} {e′} ay le st iy =
    go (climb Js (e′ , prop st) (ex iy))
    where
      prop : Stops n e′ → Proper (Ann (EnvHeld.bound eh Js)) y′ e′
      prop s-end     = ann-proper (EnvHeld.bound eh Js) ay tt
      prop (s-out _) = ann-proper (EnvHeld.bound eh Js) ay tt

      from-first : ∀ {y₀ e₀} → Ann (EnvHeld.bound eh J) y₀ e₀ → y₀ ⊑ y′ → yf ≼ y₀ → yf ≺ y′ × (∀ ys → y′ ≡ yf ⊕ ys → ⊥)
      from-first {y₀} a₀ u₀ le₀ with yf ≟ᵖ y₀
      ... | yes refl = ⊥-elim (fits-stop (echo J w (begins n) (ann-proper (EnvHeld.bound eh J) fa tt) (begin-fits af fb) fi (λ iy → un-cs (ex iy)) Js ay u₀) st)
      ... | no ne    = ≺-≼-≺ {yf} {y₀} {y′} lt (⊑-≼ u₀)
                     , λ ys q → ⊑-≼ u₀ (subst (_≺ y₀) (sym q) (to≺ (yf ⊕ ys) y₀ (<ᵖ-apart yf y₀ ys (from≺ yf y₀ lt)
                         λ ws q′ → unflat (IAn J) fa a₀ lt (ws , q′))))
        where
          lt : yf ≺ y₀
          lt = [ (λ x → x) , (λ q → ⊥-elim (ne q)) ]′ (≼-split le₀)

      -- A silent row of the timer binder has no stop under it.
      at-row : ∀ e₀ {y₀} → Proper (Ann (EnvHeld.bound eh J)) y₀ e₀ → y₀ ⊑ y′ → instant y₀ ≡ cascade t e l → yf ≺ y′ × (∀ ys → y′ ≡ yf ⊕ ys → ⊥)
      at-row skip    a₀ u₀ i₀ = ⊥-elim (quiet-stop (echo J w quiet a₀ f-skip i₀ (λ iy → un-cs (ex iy)) Js ay u₀) st)
      at-row (pin _) a₀ u₀ i₀ = ⊥-elim (quiet-stop (echo J w quiet a₀ f-pin i₀ (λ iy → un-cs (ex iy)) Js ay u₀) st)
      at-row (out _) a₀ u₀ i₀ = from-first (proj₁ a₀) u₀ (first (proj₁ a₀) tt i₀)
      at-row end     a₀ u₀ i₀ = from-first (proj₁ a₀) u₀ (first (proj₁ a₀) tt i₀)

      go : Timed y′ → yf ≺ y′ × (∀ ys → y′ ≡ yf ⊕ ys → ⊥)
      go (timed J′ r₀ u₀ i₀ w′ r′) with timed-one J J′ (out af , ann-proper (EnvHeld.bound eh J) fa tt) fi w r₀ (trans i₀ r′) w′ (trans (sym iy) r′)
      ... | same = at-row (proj₁ r₀) (proj₂ r₀) u₀ (trans i₀ iy)

  -- Instants are equal or not.
  inst-dec : ∀ i j → (i ≡ j) ⊎ (i ≡ j → ⊥)
  inst-dec i j with cmpInstant i j in ce
  ... | eq′ = inj₁ (eqⁱ i j ce)
  ... | lt′ = inj₂ λ { refl → lt≢eq (trans (sym ce) (reflⁱ i)) }
    where
      lt≢eq : lt′ ≡ eq′ → ⊥
      lt≢eq ()
  ... | gt′ = inj₂ λ { refl → gt≢eq (trans (sym ce) (reflⁱ i)) }
    where
      gt≢eq : gt′ ≡ eq′ → ⊥
      gt≢eq ()

  lt-≺ : ∀ {i j p q} → cmpInstant i j ≡ lt′ → (i ∙ p) ≺ (j ∙ q)
  lt-≺ e rewrite e = tt

  -- A row not before another, at another instant, is after it.
  later-inst : ∀ {x y} → (y ≺ x → ⊥) → (instant x ≡ instant y → ⊥) → x ≺ y
  later-inst {i ∙ ps} {j ∙ qs} nyx ne with cmpInstant i j in ce
  ... | lt′ = tt
  ... | eq′ = ⊥-elim (ne (eqⁱ i j ce))
  ... | gt′ = ⊥-elim (nyx (lt-≺ {j} {i} {qs} {ps} (gtⁱ i j ce)))

  -- A tracker reads at the scan's subscription instant.
  jt-inst : ∀ {Ls : List Set} {Z} (j : Z ∈ Ls) s → instant (Jt j s) ≡ instant s
  jt-inst (here _)  s = trans (instant-⊕ (s ⊕ [ ix 0 ]) [ ix 1 ]) (instant-⊕ s [ ix 0 ])
  jt-inst (there j) s = trans (jt-inst j ((s ⊕ [ ix 1 ]) ⊕ [ ix 1 ])) (trans (instant-⊕ (s ⊕ [ ix 1 ]) [ ix 1 ]) (instant-⊕ s [ ix 1 ]))

  tt-inst : instant Tt ≡ instant P
  tt-inst = trans (instant-⊕ (((P ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) [ ix 1 ]) (trans (instant-⊕ ((P ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) [ ix 0 ])
    (trans (instant-⊕ (P ⊕ [ ix 0 ]) [ ix 1 ]) (instant-⊕ P [ ix 0 ])))

  -- Rows of two instants are in the order of their instants.
  inst-≺ : ∀ {x y x′ y′} → x ≺ y → instant x′ ≡ instant x → instant y′ ≡ instant y → (instant x ≡ instant y → ⊥) → x′ ≺ y′
  inst-≺ {i ∙ _} {j ∙ _} {_ ∙ _} {_ ∙ _} h refl refl ne with cmpInstant i j in ce
  ... | lt′ = tt
  ... | eq′ = ⊥-elim (ne (eqⁱ i j ce))
  ... | gt′ = h

  -- NO BINDER STOPS HOLDING A TIMER BINDER'S INSTANT UNDER ITS FIRST
  -- BEGIN: a stop at a later instant lies past the begin and outside it.
  stop-outside : ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
               → ∀ {n yf af} → Ann (EnvHeld.bound eh J) yf (out af) → proj₂ af ≡ just (instEmit (mark begin) n) → instant yf ≡ cascade t e l
               → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs′ y)
               → (∀ {y′ e′} → Ann (EnvHeld.bound eh J) y′ e′ → Visible e′ → instant y′ ≡ cascade t e l → yf ≼ y′)
               → ∀ {Y} (Js : Y ∈ Γ) {hq aq} → Ann (EnvHeld.bound eh Js) hq (out aq) → (holds n (proj₁ aq) ∨ holds n (routes-past aq)) ≡ true
               → instant hq ≡ cascade t e l → Jt Js Tt ≺ hq
               → ∀ {y′ e′} → Ann (EnvHeld.bound eh Js) y′ e′ → hq ≼ y′ → Stops n e′
               → yf ≺ y′ × (∀ ys → y′ ≡ yf ⊕ ys → ⊥)
  stop-outside J {t} {e} {l} w {yf = yf} fa fb fi ex first Js {hq} aqa hh hi jq {y′} ay le st =
    [ stop-at J w fa fb fi ex first Js aqa hh hi jq ay le st , later ]′ (inst-dec (instant y′) (cascade t e l))
    where
      later : (instant y′ ≡ cascade t e l → ⊥) → yf ≺ y′ × (∀ ys → y′ ≡ yf ⊕ ys → ⊥)
      later ne = later-inst {yf} {y′} (λ yy → le (inst-≺ {y′} {yf} {y′} {hq} yy refl (trans hi (sym fi)) (λ q → ne (trans q fi))))
                   (λ q → ne (trans (sym q) fi))
               , λ ys q → ne (trans (cong instant q) (trans (instant-⊕ yf ys) fi))

  -- A TIMER BINDER'S BEGIN LIES PAST WHERE ITS TRACKER READS, AND NO BINDER
  -- STOPS HOLDING ITS INSTANT UNDER IT: the instant is not the scan's
  -- subscription's, which a row of another binder's lies past.
  begin-under : ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
              → ∀ {n yf af} → Ann (EnvHeld.bound eh J) yf (out af) → proj₂ af ≡ just (instEmit (mark begin) n) → instant yf ≡ cascade t e l
              → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs′ y)
              → (∀ {y′ e′} → Ann (EnvHeld.bound eh J) y′ e′ → Visible e′ → instant y′ ≡ cascade t e l → yf ≼ y′)
              → ∀ {Y} (Js : Y ∈ Γ) {hq aq} → Ann (EnvHeld.bound eh Js) hq (out aq) → (holds n (proj₁ aq) ∨ holds n (routes-past aq)) ≡ true
              → instant hq ≡ cascade t e l → Jt Js Tt ≺ hq
              → ∀ {y′ e′} → Ann (EnvHeld.bound eh Js) y′ e′ → hq ≼ y′ → Stops n e′
              → Jt J Tt ≺ yf × yf ≺ y′ × (∀ ys → y′ ≡ yf ⊕ ys → ⊥)
  begin-under J w {yf = yf} fa fb fi ex first Js {hq} aqa hh hi jq ay le st =
    inst-≺ {Jt Js Tt} {hq} {Jt J Tt} {yf} jq (trans (jt-inst J Tt) (sym (jt-inst Js Tt))) (trans fi (sym hi))
      (λ eq → ex {P} (trans (sym tt-inst) (trans (sym (jt-inst Js Tt)) (trans eq hi))) (atI refl))
    , stop-outside J w fa fb fi ex first Js aqa hh hi jq ay le st

  -- A LATER REPORT NOT HOLDING THE INSTANT, of a binder that held it at a
  -- reported row, lies past the timer binder's tracker's row of its first
  -- begin: a report is of a row of that binder that holds it no longer,
  -- and a drop lies under the binder's end.
  begin-before : ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
               → ∀ {n yf af} → Ann (EnvHeld.bound eh J) yf (out af) → proj₂ af ≡ just (instEmit (mark begin) n) → instant yf ≡ cascade t e l
               → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs′ y)
               → (∀ {y′ e′} → Ann (EnvHeld.bound eh J) y′ e′ → Visible e′ → instant y′ ≡ cascade t e l → yf ≼ y′)
               → ∀ {Y} (Js : Y ∈ Γ) {hq aq} → Ann (EnvHeld.bound eh Js) hq (out aq) → (holds n (proj₁ aq) ∨ holds n (routes-past aq)) ≡ true
               → instant hq ≡ cascade t e l → M (hq ⊕ [ sub (Jt Js Tt) ]) (Tr (pos Js) (routes-past aq))
               → ∀ {y″ r″} → M y″ (Tr (pos Js) r″) → holds n r″ ≡ false → (hq ⊕ [ sub (Jt Js Tt) ]) ≼ y″
               → Jt J Tt ≺ yf × (yf ⊕ [ sub (Jt J Tt) ]) ≺ y″
  begin-before J w {n} {yf} fa fb fi ex first Js {hq} {aq} aqa hh hi hm {y″} {r″} my nh hy =
    [ rep-case , (λ (_ , D) → drop-case D) ]′ (track-row my)
    where
      b = EnvHeld.bound eh Js

      jq : Jt Js Tt ≺ hq
      jq = w-sub (InvAt.world I-M hm) refl

      Rq : Report (hq ⊕ [ sub (Jt Js Tt) ]) (pos Js) (routes-past aq)
      Rq = record { j = Js ; idx = refl ; ya = hq ; a = aq ; ann = aqa ; held = refl ; J = Jt Js Tt ; sits = refl ; spot = refl ; jy = jq }

      under : ∀ {y′ e′} → Ann b y′ e′ → hq ≼ y′ → Stops n e′ → Jt J Tt ≺ yf × yf ≺ y′ × (∀ ys → y′ ≡ yf ⊕ ys → ⊥)
      under = begin-under J w fa fb fi ex first Js aqa hh hi jq

      Yf : Pos
      Yf = yf ⊕ [ sub (Jt J Tt) ]

      -- Past the begin and outside it: past its tracker's row.
      past-row : ∀ {y′} → yf ≺ y′ → (∀ ys → y′ ≡ yf ⊕ ys → ⊥) → Yf ≺ y′
      past-row {y′} lt ne = to≺ Yf y′ (<ᵖ-apart yf y′ [ sub (Jt J Tt) ] (from≺ yf y′ lt) ne)

      rgo : ∀ {Z} (j : Z ∈ Γ) {ya a Jp} → SameIx Js j → Ann (EnvHeld.bound eh j) ya (out a) → r″ ≡ routes-past a
          → y″ ≡ ya ⊕ [ sub Jp ] → Jp ≡ Jt j Tt → Jt J Tt ≺ yf × Yf ≺ y″
      rgo _ {ya} {a} same aa held sits refl =
        let (jy , lt , ne) = under aa (snoc-≼ Js aqa aa (subst ((hq ⊕ [ sub (Jt Js Tt) ]) ≼_) sits hy))
                                   (s-out (subst (λ r → holds n r ≡ false) held nh))
        in jy , subst (Yf ≺_) (sym sits) (≺-trans {Yf} {ya} {ya ⊕ [ sub (Jt Js Tt) ]} (past-row lt ne) (≺-ext ya []))

      rep-case : Report y″ (pos Js) r″ → Jt J Tt ≺ yf × Yf ≺ y″
      rep-case record { j = j ; idx = idx ; ann = aa ; held = held ; sits = sits ; spot = spot } =
        rgo j (pos-inj Js j (sym idx)) aa held sits spot

      dgo : ∀ {Z} (j : Z ∈ Γ) → SameIx Js j
          → ((∀ zs {k} → Proper (Ann (EnvHeld.bound eh j)) k end → (Jt j Td ⊕ zs) ≺ k)
             → Σ Pos λ w′ → Σ Pos λ yE → Proper (Ann (EnvHeld.bound eh j)) yE end × y″ ≡ yE ⊕ (sub w′ ∷ ix 1 ∷ ix 0 ∷ []))
          → Jt J Tt ≺ yf × Yf ≺ y″
      dgo _ same d =
        let (w′ , yE , pE , eE) = d (ReportPast.past Rq)
            (jy , lt , ne) = under (proj₁ pE) (proj₂ (ann-proper b aqa tt) (proj₁ pE)) s-end
        in jy , subst (Yf ≺_) (sym eE) (≺-trans {Yf} {yE} {yE ⊕ (sub w′ ∷ ix 1 ∷ ix 0 ∷ [])} (past-row lt ne) (≺-ext yE (ix 1 ∷ ix 0 ∷ [])))

      drop-case : Dropped y″ (pos Js) → Jt J Tt ≺ yf × Yf ≺ y″
      drop-case (_ , j , idx , _ , d , _) = dgo j (pos-inj Js j (sym idx)) d

  -- The timer binder's first begin is shown before a later report not
  -- holding its instant, of a binder that held it at a row its tracker
  -- reported.
  -- REFUTED: 86fab489 without the report of the holding row, by an instant
  --   wholly before the flatMap subscribes: no tracker shows the timer
  --   binder's begin, and a later report of the other binder holds a later
  --   instant.
  begin-first : ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
              → ∀ {n yf af} → Ann (EnvHeld.bound eh J) yf (out af) → proj₂ af ≡ just (instEmit (mark begin) n) → instant yf ≡ cascade t e l
              → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs′ y)
              → (∀ {y′ e′} → Ann (EnvHeld.bound eh J) y′ e′ → Visible e′ → instant y′ ≡ cascade t e l → yf ≼ y′)
              → ∀ {Y} (Js : Y ∈ Γ) {hq aq} → Ann (EnvHeld.bound eh Js) hq (out aq) → (holds n (proj₁ aq) ∨ holds n (routes-past aq)) ≡ true
              → instant hq ≡ cascade t e l → M (hq ⊕ [ sub (Jt Js Tt) ]) (Tr (pos Js) (routes-past aq))
              → ∀ {y″ r″} → M y″ (Tr (pos Js) r″) → holds n r″ ≡ false → (hq ⊕ [ sub (Jt Js Tt) ]) ≼ y″
              → ¬ ¬ (M (yf ⊕ [ sub (Jt J Tt) ]) (Tr (pos J) (routes-past af)) × (yf ⊕ [ sub (Jt J Tt) ]) ≺ y″)
  begin-first J w fa fb fi ex first Js aqa hh hi hm my nh hy κ =
    let (jy , yy) = begin-before J w fa fb fi ex first Js aqa hh hi hm my nh hy in
    begin-shown J fa jy my yy λ fm → κ (fm , yy)
