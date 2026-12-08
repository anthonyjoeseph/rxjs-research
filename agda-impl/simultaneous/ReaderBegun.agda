{-# OPTIONS --guardedness #-}

-- A READER KEEPS ITS FIRST BEGIN AHEAD OF A BINDER TIMER'S END: it
-- copies the binder's begins, whose first comes before the end
-- (`EnvHeld.first`), and shows every annotated row past its subscription;
-- a begin no later than the subscription shares the exempt instant, and
-- so does a join.  The copy lies before the end too: the end is no row
-- under the binder's begin, since one binder's annotation is flat, a
-- binder bound outside another has no row in an instant of the inner
-- one's own timer, and an inner binder's world holds no row of an outer
-- one's.
module simultaneous.ReaderBegun where

import Data.List as L
open import Data.List using ([]; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (lookup)
open import Data.Maybe using (just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Relation.Nullary as Nl
import Data.Nat.Properties as ℕP
open import Tree using (connected)
open import denotation.Position using (Pos; ix; sub; _⊕_; instant; fired; _▸_; cascade)
open import denotation.EmissionSet using (DenEnv; enter; out; end; _≺_)
open import denotation.Laws.Worlds using (GoodEnv; ok-step; ⊑-inside; W; InvAt; _⊑_; ⊑-≼; ⊑-snoc⁺; ⊑-trans)
open import denotation.Laws.Truth using (instant-⊑)
open import denotation.Laws.Modulus using (≼-or-≻; ≺-≼-≺)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.Routed using (ExI; atI; pastI; nameOf)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldBase using (EnvHeld; Bound; Ann; Outside; IH; ih; FirstBegun; FirstD;
  root-inst; under-root; apart-at; module Binds; Fresh; SendsD)
open import simultaneous.HeldRead using (read-at; Joined; Src; s₀; held-src; nameOf-rl; module AnnConn)
open import simultaneous.HeldRead using (read-end-at; ann-row; ann-just)
open import simultaneous.HeldComb using () renaming (run-row to run-row⁺)
open import simultaneous.HeldBase using (Binders; Rows; ann-hot; ann-hot-end)
open import simultaneous.Sends using (Sort; shape; ashape; sh-end; sh-mark; Derives; d-same; d-value; d-none; d-mark; begin?)
open import denotation.EmissionSet using (skip; pin)
open import denotation.Laws.Worlds using (join; here; step; plain-last; ⊑-cmp; ⊑-snoc; ⊑-refl)
open import simultaneous.InstEmit using (value)
open import Data.Sum using (_⊎_)
open import Data.Empty using (⊥-elim)
open import denotation.Laws.Worlds using (Ok; Hots)
open import simultaneous.Sends using (NoWrap)
open import simultaneous.HeldBack using (src-ann)
open import simultaneous.Layers using (run-row)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.TimerFirst using (name-eq)
open import simultaneous.Routed using (Held)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here)
open import denotation.EmissionSet using (EmissionSet)
open import simultaneous.HeldRead using (Rl-trans)
open import simultaneous.HeldReader using (module Reader; placed-connected; hots-one)
open import simultaneous.Readings using (rootOf)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldRead using (RD)
open import simultaneous.HeldShow using (module Show; to-rd)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.HeldBase using (sandwich; KeepsD; TookD)
open import denotation.Laws.Worlds using (⊕-identityʳ)
open import denotation.Laws.Modulus using (≼-split; ≺-irrefl; ≼-refl; ≺→≼)
open import simultaneous.Horizon using (past-sub)
open import simultaneous.HeldRead using (Rl)
open import denotation.Events using (<ᵖ-apart)
open import denotation.EmissionSet using (_≼_)
open import Data.Bool.Properties using (T-≡)
open import Function using (Equivalence)
open import simultaneous.Routed using (exI-ext)
open import simultaneous.TableEnv using (ok-mono)
open import simultaneous.HeldBack using (ann-proper)
open import simultaneous.WorldInst using (w-map)
open import simultaneous.TrackShows using (pos)
open import simultaneous.LaneFirst using (SameIx; same; pos-inj; outside-of)
open import simultaneous.SObs using (lone; module Elaborate)
open import denotation.Events using (Timeline; fresh)
open import denotation.Position using (root; _≟ᵖ_)
open import denotation.Position using (last)
open import denotation.Read using (Visible)
open import simultaneous.Counts using (Shuts)
open import simultaneous.Routed using (Early)
open import simultaneous.HeldBase using (Took; Leaves; lv-out; lv-end; binder)
open import denotation.Laws.Worlds using (⊕-injˡ; ⊕-injʳ)
open import Data.Maybe using (Maybe)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; elab; annotate)

module ReadBegun {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs)
                 {A} (i : A ∈ Γ) {p} (fr : Fresh eh p) where
  open Binds eh using (BR)

  b = EnvHeld.bound eh i
  ng = apart-at (proj₁ fr) i
  T′ = enter (RD (lookup env (ρ (∈-map⁺ AIE i)))) p
  IA = inv-ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b) (Bound.good b) (Bound.at b ⊕ [ ix 1 ]) (ok-step (Bound.at b) (Bound.ok b))

  ext : ∀ {q y} → q ⊑ y → ExI cs q → ExI cs y
  ext (zs , refl) x = exI-ext zs x

  -- Where the reader shows an annotated row.
  Wv : Pos → Pos
  Wv w = ((((w ⊕ [ sub p ]) ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

  wv : ∀ w → w ⊑ Wv w
  wv w = ⊑-trans (⊑-trans (⊑-trans (⊑-trans (⊑-snoc⁺ w) (⊑-snoc⁺ _)) (⊑-snoc⁺ _)) (⊑-snoc⁺ _)) (⊑-snoc⁺ _)

  -- A begin no later than the subscription, in the row's instant:
  -- the subscription is in that instant too.
  at-p : ∀ w {q} → w ≼ p → p ≺ q → instant w ≡ instant q → instant w ≡ instant p
  at-p w {q} le pq iw with ≼-split {w} {p} le
  ... | inj₁ wp   = sym (sandwich {w} {p} {q} wp pq (sym iw))
  ... | inj₂ refl = refl

  -- A row before another it does not lie over: shown before it too.
  past : ∀ w {q} → w ≺ q → (∀ l ls → q ≡ w ⊕ (l ∷ ls) → ⊥) → Wv w ≺ q
  past w {q} wq nu with wv w
  ... | zs , eq = subst (_≺ q) (sym eq) (Equivalence.from T-≡ (<ᵖ-apart w q zs (Equivalence.to T-≡ wq) noext))
    where
      noext : ∀ ys → q ≡ w ⊕ ys → ⊥
      noext []       eq′ = ≺-irrefl {w} (subst (w ≺_) (trans eq′ (⊕-identityʳ w)) wq)
      noext (l ∷ ls) eq′ = nu l ls eq′

  -- Two annotated rows lie apart, the annotation being flat.
  before : ∀ w {q e e′} → Ann b q e → w ≺ q → Ann b w e′ → Wv w ≺ q
  before w {q} {e} aq wq aw = past w wq λ l ls eq → InvAt.flat IA aw (subst (λ z → Ann b z e) eq aq)

  -- No binder's end lies under another's row in an instant of the end
  -- binder's own timer.
  over : ∀ {Y} (J : Y ∈ Γ) {tm ev′ l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev′ ▸ l′)
       → ∀ {w yE r′} → Ann b w (out r′) → Ann (EnvHeld.bound eh J) yE end → instant w ≡ cascade tm ev′ l′
       → ∀ l ls → yE ≡ w ⊕ (l ∷ ls) → ⊥
  over J wt {w} {yE} aw aE iw l ls eq with ℕP.<-cmp (pos J) (pos i)
  ... | tri< lt _ _ =
    proj₂ (ok-step (Bound.at (EnvHeld.bound eh J)) (Bound.ok (EnvHeld.bound eh J)))
      (EnvHeld.outside eh J (outside-of Γ BR J i lt (_ , ann-proper b aw tt)))
      (w-map (EnvHeld.outside eh J) wt) (⊑-inside (under-root w iw))
  ... | tri> _ _ gt =
    proj₂ (ok-step (Bound.at b) (Bound.ok b))
      (EnvHeld.outside eh i (outside-of Γ BR i J gt (end , ann-proper (EnvHeld.bound eh J) aE tt)))
      (w-map (EnvHeld.outside eh i) (EnvHeld.worlds eh i aw)) (⊑-inside (l ∷ ls , eq))
  ... | tri≈ _ q _ = flat (pos-inj i J (sym q)) aE
    where
      flat : ∀ {Y} {J′ : Y ∈ Γ} → SameIx i J′ → Ann (EnvHeld.bound eh J′) yE end → ⊥
      flat same aE′ = InvAt.flat IA aw (subst (λ z → Ann b z end) eq aE′)

  -- A binder's end lies under no annotated row in its timer's instant.
  off : ∀ {Y} (J : Y ∈ Γ) {tm ev′ l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev′ ▸ l′)
      → ∀ {w yE r′} → Ann b w (out r′) → Ann (EnvHeld.bound eh J) yE end → instant w ≡ cascade tm ev′ l′ → w ≺ yE → Nl.¬ w ⊑ yE
  off J wt {w} aw aE iw wE ([] , refl) = ≺-irrefl {w} (subst (w ≺_) (⊕-identityʳ w) wE)
  off J wt aw aE iw wE (l ∷ ls , refl) = over J wt aw aE iw l ls refl

  IS = inv-ev (Bound.m b) (Bound.src b) (Bound.env b) (Bound.good b) (s₀ b) (ok-step _ (ok-step (Bound.at b) (Bound.ok b)))

  -- A row before another of a flat stream, extended, is still before it.
  apart : ∀ {Z} {t : EmissionSet Z} → (∀ {y e l ys e′} → t y e → t (y ⊕ (l ∷ ys)) e′ → ⊥)
        → ∀ w {q e e′} zs → t q e → w ≺ q → t w e′ → (w ⊕ zs) ≺ q
  apart {t = t} fl w {q} {e} zs tq wq tw = Equivalence.from T-≡ (<ᵖ-apart w q zs (Equivalence.to T-≡ wq) noext)
    where
      noext : ∀ ys → q ≡ w ⊕ ys → ⊥
      noext []       eq′ = ≺-irrefl {w} (subst (w ≺_) (trans eq′ (⊕-identityʳ w)) wq)
      noext (l ∷ ls) eq′ = fl tw (subst (λ z → t z e) eq′ tq)

  -- A JOIN IS OF THE SUBSCRIPTION'S INSTANT: the source's begin of its
  -- name, annotated, lies no later than the subscription, the join being
  -- the reader's first row.
  joined : ∀ {q₁ r me y} → Ann b q₁ (out (r , me)) → p ≺ q₁ → Rl y (q₁ ⊕ [ sub p ]) → Joined b p q₁ y
         → Nl.¬ instant y ≡ instant p → ⊥
  joined {q₁} {y = y} aq pq yq (fst , pre , w , e , run , qw , q′ , i) ne = src-ann b sq′ λ (r′ , aw) → go r′ aw
    where
      sq′ : Src b q′ (out (instEmit (mark begin) (nameOf y)))
      sq′ = proj₁ (run-row run (∈-++⁺ˡ i))
      sw : Src b w e
      sw = proj₁ (run-row run (∈-++⁺ʳ pre (here refl)))
      w″ = q′ ⊕ [ sub (AnnConn.sb b) ]
      qy : q₁ ⊑ y
      qy = ⊑-trans (⊑-snoc⁺ q₁) yq
      iw : instant w″ ≡ instant q₁
      iw = trans (instant-⊑ (⊑-snoc⁺ q′))
             (name-eq {q′} {q₁} (trans (sym (Held.named (held-src b) sq′)) (nameOf-rl (Rl-trans yq ([ sub p ] , refl)))))
      wq : w″ ≺ q₁
      wq = ≺-≼-≺ {w″} {w} {q₁} (apart {t = Src b} (λ a c → InvAt.flat IS a c) q′ [ sub (AnnConn.sb b) ] sw (run-before pre run i) sq′) (⊑-≼ qw)
      go : ∀ r′ → Ann b w″ (out (r′ , just (instEmit (mark begin) (nameOf y)))) → ⊥
      go r′ aw with ≼-or-≻ w″ p
      ... | inj₁ le = ne (trans (instant-⊑ qy) (trans (sym iw) (at-p w″ le pq iw)))
      ... | inj₂ pw =
        fst (Show.hot-row b p ng pw aw)
          (≺-≼-≺ {w″ ⊕ [ sub p ]} {q₁} {q₁ ⊕ [ sub p ]} (apart {t = Ann b} (λ a c → InvAt.flat IA a c) w″ [ sub p ] aq wq aw) (⊑-≼ (⊑-snoc⁺ q₁)))

  -- A begin the reader copies from an annotated begin: the binder's first
  -- begin of the instant, copied, or the subscription's instant.
  from : ∀ {q₁ r n y} → Ann b q₁ (out (r , just (instEmit (mark begin) n))) → p ≺ q₁ → Rl y (q₁ ⊕ [ sub p ])
       → T′ y (out (instEmit (mark begin) n)) → Nl.¬ ExI (p ∷ cs) y
       → ∀ {Y} (J : Y ∈ Γ) {tm ev′ l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev′ ▸ l′)
       → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant y ≡ instant yE → instant yE ≡ cascade tm ev′ l′
       → Nl.¬ Nl.¬ Σ Pos λ w → T′ w (out (instEmit (mark begin) n)) × w ≼ y × w ≺ yE × instant w ≡ instant y
  from {q₁} {_} {n} {y} aq pq yq x nx J wt {yE} aE iy iE k =
    EnvHeld.first eh i J aq (λ e → nx (pastI (ext qy e))) wt aE iq iE λ (wb , r′ , ab , wq , wE , iw) →
    [ (λ le → nx (atI (root-inst {y} {p} (trans (instant-⊑ qy) (trans (sym iw) (at-p wb le pq iw))))))
    , (λ pw → pick pw ab wq wE iw)
    ]′ (≼-or-≻ wb p)
    where
      qy : q₁ ⊑ y
      qy = ⊑-trans (⊑-snoc⁺ q₁) yq
      iq : instant q₁ ≡ instant yE
      iq = trans (sym (instant-⊑ qy)) iy
      pick : ∀ {wb r′} → p ≺ wb → Ann b wb (out (r′ , just (instEmit (mark begin) n))) → wb ≼ q₁ → wb ≺ yE → instant wb ≡ instant q₁ → ⊥
      pick {wb} pw ab wq wE iw with ≼-split {wb} {q₁} wq
      ... | inj₂ refl = k (y , x , ≼-refl {y} , past-sub qy (≺→≼ {q₁} {yE} wE) (off J wt aq aE (trans iq iE) wE) , refl)
      ... | inj₁ lt   =
        k ( Wv wb , to-rd b p ng (Show.val-row b p ng pw ab) , ≺→≼ {Wv wb} {y} (≺-≼-≺ {Wv wb} {q₁} {y} (before wb aq lt ab) (⊑-≼ qy))
           , past wb wE (over J wt ab aE (trans iw (trans iq iE)))
           , trans (instant-⊑ (wv wb)) (trans iw (sym (instant-⊑ qy))) )

  first : FirstBegun eh T′ p
  first {y} x nx J wt aE iy iE κ with read-at b p x
  ... | q₁ , r , me , aq , pq , yq , inj₁ refl = from aq pq yq x nx J wt aE iy iE κ
  ... | q₁ , r , me , aq , pq , yq , inj₂ (refl , jn) = joined aq pq yq jn (λ e → nx (atI (root-inst {y} {p} e)))

first-connected : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (i : A ∈ Γ) (env : DenEnv Δ) cs → GoodEnv env
                → (eh : EnvHeld ρ env cs) → FirstD eh (ev m (elab ρ (connected i)) env)
first-connected nothing  ρ i env cs g eh p ok fr ep = ReadBegun.first eh i fr
first-connected (just n) ρ i env cs g eh p ok fr ep = ReadBegun.first eh i fr

-- A READ OF A BINDER SENDS ROWS OF EVERY SORT ITS BINDERS SEND: it shows
-- the binder's own rows, each a sort's when the binder's annotated row
-- is, under the binder's rows.
read-sends : ∀ {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (i : A ∈ Γ) (env : DenEnv Δ) {cs} (eh : EnvHeld ρ env cs) (S : Sort) p
           → Ok (Hots env) p
           → (∀ {X} (j : X ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → Sort.Fit S y (ashape e))
           → (∀ {y} s → NoWrap s → W (λ _ → ⊥) p y → Sort.Fit S y s)
           → (∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
           → ∀ {y e} → enter (RD (lookup env (ρ (∈-map⁺ AIE i)))) p y e → Sort.Fit S y (shape e)
read-sends {Γ} ρ i env eh S p ok bo own cl {y} {e} r = row e r
  where
    b = EnvHeld.bound eh i

    -- No binder row lies at or below a row the reader joins.
    no : ∀ {q h} → Hots env q → p ≺ q → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → (q ⊕ [ sub p ]) ⊑ h → ⊥
    no {q} {h} hq pq hb jh = proj₂ ok (Binds.bh-env eh hb) (join (inj₁ hq) here pq) (⊑-inside {q ⊕ [ sub p ]} {h} jh)

    clear : ∀ {q} → Hots env q → p ≺ q → (q ⊕ [ sub p ]) ⊑ y → Sort.Clear S q y
    clear {q} hq pq jy = cl λ {h} hb _ hy → cmp hb (⊑-cmp h (q ⊕ [ sub p ]) hy jy)
      where
        cmp : ∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → h ⊑ (q ⊕ [ sub p ]) ⊎ (q ⊕ [ sub p ]) ⊑ h → h ⊑ q
        cmp hb (inj₂ jh) = ⊥-elim (no hq pq hb jh)
        cmp hb (inj₁ hj) = snoc hb (⊑-snoc q hj)
          where
            snoc : ∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → h ⊑ q ⊎ h ≡ q ⊕ [ sub p ] → h ⊑ q
            snoc hb′ (inj₁ hq′) = hq′
            snoc hb′ (inj₂ refl) = ⊥-elim (no hq pq hb′ (⊑-refl (q ⊕ [ sub p ])))

    named-der : ∀ {n′ n} → n′ ≡ n → Derives (sh-mark begin n′) (sh-mark begin n)
    named-der refl = d-same

    -- A JOINED BEGIN is its binder's row: a gap, a value, a mark that is
    -- no begin, or a begin of the joining row's name.
    joined : ∀ {q₁ r} me → Ann b q₁ (out (r , me)) → Rl y (q₁ ⊕ [ sub p ])
           → Derives (ashape (out (r , me))) (sh-mark begin (nameOf y))
    joined nothing                          aq yq = d-none λ ()
    joined (just (instEmit (value _) _))    aq yq = d-value λ ()
    joined (just (instEmit (mark m′) n′))   aq yq with begin? m′
    ... | inj₂ nb   = d-mark nb λ ()
    ... | inj₁ refl with ann-row b aq
    ...   | pre , w , _ , run , _ , qw , ann-just =
      named-der (trans (Held.named (held-src b) (proj₁ (run-row⁺ pre run))) (sym (nameOf-rl (Rl-trans yq (Rl-trans ([ sub p ] , refl) qw)))))

    der : ∀ {q₁ r me x} → Ann b q₁ (out (r , me)) → Rl y (q₁ ⊕ [ sub p ])
        → (me ≡ just x ⊎ (x ≡ instEmit (mark begin) (nameOf y) × Joined b p q₁ y)) → Derives (ashape (out (r , me))) (shape (out x))
    der aq yq (inj₁ refl)          = d-same
    der aq yq (inj₂ (refl , _))    = joined _ aq yq

    row : ∀ e → enter (RD (lookup env (ρ (∈-map⁺ AIE i)))) p y e → Sort.Fit S y (shape e)
    row skip    _ = Sort.fit-skip S
    row (pin _) _ = Sort.fit-pin S
    row (out x) r′ with read-at b p r′
    ... | q₁ , _ , _ , aq , pq , yq , how =
      Sort.down S (clear (ann-hot eh i aq) pq yq) (Sort.derive S (bo i aq) (der aq yq how)) (⊑-trans (⊑-snoc⁺ q₁) yq)
    row end r′ with read-end-at b p r′
    ... | inj₁ (c , ce , pc , refl) = Sort.down S (clear (ann-hot-end eh i ce) pc (⊑-refl _)) (bo i ce) (⊑-snoc⁺ c)
    ... | inj₂ refl                 = own sh-end tt (step here plain-last)

sends-connected : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (i : A ∈ Γ) (env : DenEnv Δ) cs → GoodEnv env
                → (eh : EnvHeld ρ env cs) → SendsD eh (ev m (elab ρ (connected i)) env)
sends-connected nothing  ρ i env cs g eh S p ok fr ep = read-sends ρ i env eh S p ok
sends-connected (just n) ρ i env cs g eh S p ok fr ep = read-sends ρ i env eh S p ok

-- A READER KEEPS A HELD BINDER'S INSTANT: a row it leaves on under the
-- binder's end and a begin it took under the binder's row share the
-- binder's instant, and the reader keeps that instant as its source does.
keeps-read-at : ∀ {Γ Δ A} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} (i : A ∈ Γ) (env : DenEnv Δ) cs (eh : EnvHeld ρ env cs)
              → KeepsD eh (RD (lookup env (ρ (∈-map⁺ AIE i))))
keeps-read-at {ρ = ρ} i env cs eh p ok fr ep Js {h} aH {e₁} {y} hy lv nx {h₁} a1 i1 {yb} h1 rs₁ rs₂ mt zc bi =
  Reader.keeps-read (EnvHeld.bound eh i) p (apart-at (proj₁ fr) i) ep (ok-mono (hots-one env (ρ (∈-map⁺ AIE i))) ok)
    rs₁ rs₂ mt lv zc bi (trans (under h y hy) (sym (trans (under h₁ yb h1) (root-inst {h₁} {h} i1)))) nx
  where
    under : ∀ q v → (q ⊕ [ sub e₁ ]) ⊑ v → rootOf v ≡ rootOf q
    under q v (zs , refl) = trans (rootOf-ext (q ⊕ [ sub e₁ ]) zs) (rootOf-ext q [ sub e₁ ])

keeps-connected : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (i : A ∈ Γ)
                → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → KeepsD eh (ev m (elab ρ (connected i)) env)
keeps-connected nothing  ρ i env cs g eh = keeps-read-at i env cs eh
keeps-connected (just n) ρ i env cs g eh = keeps-read-at i env cs eh

-- A READER TOOK WHAT IT SHOWS of a held binder's instant.  Its row under
-- a reader's row of a binder's end is its own binder's row under that
-- reader's row, or its own end of that very end; a binder's row lies
-- under no join, two binders' rows never meet, and its end alone lies
-- under its subscription, which the law exempts.
module ReadTook {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs)
                {A} (i : A ∈ Γ) {p} (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p) where
  open Binds eh using (BR; BH)

  b = EnvHeld.bound eh i
  T′ = enter (RD (lookup env (ρ (∈-map⁺ AIE i)))) p
  IA = inv-ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b) (Bound.good b) (Bound.at b ⊕ [ ix 1 ]) (ok-step (Bound.at b) (Bound.ok b))

  -- What the law asks of a reader's row `y` under the end at `h`.
  Begun : ∀ {Y} → Y ∈ Γ → Pos → Pos → Pos → Set
  Begun {Y} Js h e₁ y = Σ Pos λ yb → T′ yb (out (instEmit (mark begin) (nameOf y))) × yb ≺ y
    × Σ Pos λ h₁ → Σ (AIE Y) λ a₁ → Ann (EnvHeld.bound eh Js) h₁ (out a₁) × instant h₁ ≡ instant h × (h₁ ⊕ [ sub e₁ ]) ⊑ yb

  -- Two binders' rows at one position are one binder's: the outer's row
  -- is hot to the inner, and lies in its own world.
  same-at : ∀ {Y} (J : Y ∈ Γ) {w e e′} → Ann b w e → Visible e → Ann (EnvHeld.bound eh J) w e′ → Visible e′ → SameIx i J
  same-at J {w} aw vw aJ vJ with ℕP.<-cmp (pos J) (pos i)
  ... | tri< lt _ _ =
    ⊥-elim (proj₂ (ok-step (Bound.at (EnvHeld.bound eh J)) (Bound.ok (EnvHeld.bound eh J)))
      (EnvHeld.outside eh J (outside-of Γ BR J i lt (_ , ann-proper b aw vw)))
      (w-map (EnvHeld.outside eh J) (EnvHeld.worlds eh J aJ)) (⊑-inside (⊑-refl w)))
  ... | tri> _ _ gt =
    ⊥-elim (proj₂ (ok-step (Bound.at b) (Bound.ok b))
      (EnvHeld.outside eh i (outside-of Γ BR i J gt (_ , ann-proper (EnvHeld.bound eh J) aJ vJ)))
      (w-map (EnvHeld.outside eh i) (EnvHeld.worlds eh i aw)) (⊑-inside (⊑-refl w)))
  ... | tri≈ _ q _ = pos-inj i J (sym q)

  -- One binder has no row and end at one position.
  clash : ∀ {Y} {J : Y ∈ Γ} → SameIx i J → ∀ {q a} → Ann b q (out a) → Ann (EnvHeld.bound eh J) q end → ⊥
  clash same aq aE with InvAt.func IA aq aE
  ... | ()

  -- No binder row lies at or below a row the reader joins.
  no : ∀ {q h} → Hots env q → p ≺ q → BH h → (q ⊕ [ sub p ]) ⊑ h → ⊥
  no {q} {h} hq pq hb jh = proj₂ ok (Binds.bh-env eh hb) (join (inj₁ hq) here pq) (⊑-inside {q ⊕ [ sub p ]} {h} jh)

  postulate
    -- A READER'S ROW OVER ITS BINDER'S LEAVING ROW, the row under a
    -- reader's row of another binder's end, outside the exempt instants,
    -- FOLLOWS A BEGIN UNDER THAT READER'S ROW OF AN EMIT OF THE INSTANT:
    -- the binder's source took the begin from the same reader (its
    -- `IH.took`, read through the annotation), and the reader forwards
    -- it, or, subscribed past it, replays it at its first row.
    took-under : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ c e′}
               → (e′ ≡ end ⊎ Σ Routes λ r → Σ (IE A) λ x → e′ ≡ out (r , just x) × Shuts x) → Ann b c e′ → p ≺ c
               → (h ⊕ [ sub e₁ ]) ⊑ c → Nl.¬ (h ⊕ [ sub e₁ ]) ⊑ p → ∀ {y} → (c ⊕ [ sub p ]) ⊑ y → Nl.¬ ExI cs y
               → Nl.¬ Nl.¬ Begun Js h e₁ y

    -- A READER'S END OF ITS BINDER'S END, outside the exempt instants,
    -- FOLLOWS ITS BEGIN OF THE INSTANT, UNDER ITS OWN ROW OF AN EMIT OF
    -- IT: subscribed before the binder's begin, it forwards it; past it,
    -- it replays it at its first row, which a binder's gap (`Fresh`)
    -- keeps short of the end.
    took-own : ∀ {h} → Ann b h end → p ≺ h → Nl.¬ ExI cs (h ⊕ [ sub p ]) → Nl.¬ Nl.¬ Begun i h p (h ⊕ [ sub p ])

  -- A shut row the reader forwards is its binder's row's.
  fwd : ∀ {r} {me : Maybe (IE A)} {x n} {P : Set} → Shuts x → (me ≡ just x ⊎ (x ≡ instEmit (mark begin) n × P))
      → Σ Routes λ r′ → Σ (IE A) λ x′ → out (r , me) ≡ out (r′ , just x′) × Shuts x′
  fwd sx (inj₁ refl)       = _ , _ , refl , sx
  fwd () (inj₂ (refl , _))

  -- Subscribed under the end's reader row, the reader's lone end owes nothing.
  lone-end : ∀ {h e₁} → Nl.¬ (h ⊕ [ sub e₁ ]) ⊑ p → (h ⊕ [ sub e₁ ]) ⊑ p ⊎ (h ⊕ [ sub e₁ ]) ≡ p ⊕ [ last ] → ⊥
  lone-end np (inj₁ u)  = np u
  lone-end {h} np (inj₂ eq) with ⊕-injʳ h p eq
  ... | ()

  -- The reader's end of its own binder's end.
  own : ∀ {Y} {J : Y ∈ Γ} → SameIx i J → ∀ {c h e₁ y} → Ann b c end → p ≺ c → h ≡ c → e₁ ≡ p → y ≡ c ⊕ [ sub p ]
      → Nl.¬ ExI cs y → Nl.¬ Nl.¬ Begun J h e₁ y
  own same ce pc refl refl refl nx = took-own ce pc nx

  sub-inj : ∀ {u v} → sub u ≡ sub v → u ≡ v
  sub-inj refl = refl

  took : Took eh T′ p
  took {Y} Js {h} aH {e₁} hz np lv ty nx = row hz nx lv ty
    where
      hb : BH h
      hb = binder Γ BR Js (end , ann-proper (EnvHeld.bound eh Js) aH tt)

      row : ∀ {y e} → (h ⊕ [ sub e₁ ]) ⊑ y → Nl.¬ ExI cs y → Leaves e → T′ y e → Nl.¬ Nl.¬ Begun Js h e₁ y
      row hz nx lv-end ty′ with read-end-at b p ty′
      ... | inj₂ refl = ⊥-elim (lone-end np (⊑-snoc p hz))
      ... | inj₁ (c , ce , pc , refl) with ⊑-snoc c hz
      ...   | inj₁ hc = took-under Js aH (inj₁ refl) ce pc hc np (⊑-refl _) nx
      ...   | inj₂ eq = own (same-at Js ce tt (subst (λ z → Ann (EnvHeld.bound eh Js) z end) (⊕-injˡ h c eq) aH) tt) ce pc (⊕-injˡ h c eq) (sub-inj (⊕-injʳ h c eq)) refl nx
      row hz nx (lv-out sx) ty′ with read-at b p ty′
      ... | q₁ , r , me , aq , pq , yq , how with ⊑-cmp (h ⊕ [ sub e₁ ]) (q₁ ⊕ [ sub p ]) hz yq
      ...   | inj₂ qh = [ (λ qh′ → ⊥-elim (no (ann-hot eh i aq) pq hb qh′))
                        , (λ eq → let aH′ = subst (λ z → Ann (EnvHeld.bound eh Js) z end) (sym (⊕-injˡ q₁ h eq)) aH in ⊥-elim (clash (same-at Js aq tt aH′ tt) aq aH′))
                        ]′ (⊑-snoc h qh)
      ...   | inj₁ hq = [ (λ hq′ → took-under Js aH (inj₂ (fwd sx how)) aq pq hq′ np yq nx)
                        , (λ eq → let aH′ = subst (λ z → Ann (EnvHeld.bound eh Js) z end) (⊕-injˡ h q₁ eq) aH in ⊥-elim (clash (same-at Js aq tt aH′ tt) aq aH′))
                        ]′ (⊑-snoc q₁ hq)

took-connected : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (i : A ∈ Γ)
               → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → TookD eh (ev m (elab ρ (connected i)) env)
took-connected nothing  ρ i env cs g eh p ok fr ep = ReadTook.took eh i ok fr ep
took-connected (just n) ρ i env cs g eh p ok fr ep = ReadTook.took eh i ok fr ep

held-connected : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (i : A ∈ Γ) → IH m ρ (connected i)
held-connected nothing  ρ i = ih (λ env cs g eh p ok fr ep → Reader.held (EnvHeld.bound eh i) p (apart-at (proj₁ fr) i) ep
                                 (ok-mono (hots-one env (ρ (∈-map⁺ AIE i))) ok)) (placed-connected nothing ρ i) (first-connected nothing ρ i)
                                 (sends-connected nothing ρ i)
                                 (keeps-connected nothing ρ i)
                                 (took-connected nothing ρ i)
held-connected (just n) ρ i = ih (λ env cs g eh p ok fr ep → Reader.held (EnvHeld.bound eh i) p (apart-at (proj₁ fr) i) ep
                                 (ok-mono (hots-one env (ρ (∈-map⁺ AIE i))) ok)) (placed-connected (just n) ρ i) (first-connected (just n) ρ i)
                                 (sends-connected (just n) ρ i)
                                 (keeps-connected (just n) ρ i)
                                 (took-connected (just n) ρ i)
