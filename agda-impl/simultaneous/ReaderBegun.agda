{-# OPTIONS --safe --guardedness #-}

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
open import denotation.Laws.Instants using (instant-⊑)
open import denotation.Laws.Modulus using (≼-or-≻; ≺-≼-≺)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.Routed using (ExI; atI; pastI; nameOf)
open import simultaneous.HeldComb using (ev)
open import simultaneous.Relations using (Met)
open import simultaneous.HeldBase using (EnvHeld; Bound; Ann; Outside; apart-at; module Binds; Fresh; Opened)
open import simultaneous.HeldFirst using (IH; ih; FirstBegun; FirstD; root-inst; under-root; SendsD)
open import simultaneous.HeldRead using (read-at; Joined; held-src; nameOf-rl; module AnnConn)
open import simultaneous.HeldBase using (Src; s₀)
open import simultaneous.HeldRead using (read-end-at; ann-row; ann-just; ann-end; AnnEv)
open import simultaneous.Counts using (Shuts)
open import simultaneous.HeldComb using () renaming (run-row to run-row⁺)
open import simultaneous.HeldBase using (Binders; Rows)
open import simultaneous.HeldFirst using (ann-hot; ann-hot-end)
open import simultaneous.Sends using (Sort; shape; ashape; sh-end; sh-mark; Derives; d-same; d-value; d-none; d-mark; begin?)
open import denotation.EmissionSet using (skip; pin)
open import denotation.Laws.Worlds using (join; here; step; plain-last; ⊑-cmp; ⊑-snoc; ⊑-refl)
open import simultaneous.InstEmit using (value)
open import Data.Sum using (_⊎_)
open import Data.Empty using (⊥-elim)
open import denotation.Laws.Worlds using (Ok; Hots)
open import simultaneous.Sends using (NoWrap; OwnRow)
open import simultaneous.HeldBack using (src-ann)
open import simultaneous.Layers using (run-row)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.TimerFirst using (name-eq)
open import simultaneous.Routed using (Held)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here)
open import denotation.EmissionSet using (EmissionSet; Proper; Ev)
open import simultaneous.HeldRead using (Rl-trans)
open import simultaneous.HeldReader using (module Reader; placed-connected; hots-one; rl-root)
open import simultaneous.Readings using (rootOf)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldRead using (RD)
open import simultaneous.HeldShow using (module Show; to-rd)
open import simultaneous.ReaderJoin using (join-begun; Covered; nx-cov; kept-cov; read-late)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.HeldBase using (BEx; KeptTo)
open import simultaneous.HeldFirst using (sandwich; Own; OwnD; OwnH; OwnHD; HeldRow; Begins; Before; End; LateRow; Through)
open import simultaneous.AnnHolds using (module Holds)
open import Relation.Nullary.Decidable.Core using (¬¬-excluded-middle)
open import simultaneous.HeldRead using (nameOf-rl)
open import denotation.Laws.Worlds using (⊕-identityʳ)
open import denotation.Laws.Modulus using (≼-split; ≺-irrefl; ≼-refl; ≺→≼)
open import simultaneous.PosUnder using (past-sub)
open import simultaneous.HeldRead using (Rl)
open import denotation.Events using (<ᵖ-apart)
open import denotation.EmissionSet using (_≼_)
open import Data.Bool using (true)
open import Data.Bool.Properties using (T-≡)
open import Function using (Equivalence)
open import simultaneous.Routed using (exI-ext)
open import denotation.Laws.Ticks using (ok-mono)
open import simultaneous.ReaderMoves using (off-world)
open import simultaneous.HeldBack using (ann-proper)
open import simultaneous.WorldInst using (w-map)
open import simultaneous.TrackShows using (pos)
open import simultaneous.TimerClimb using (SameIx; same; pos-inj; outside-of)
open import simultaneous.SObs using (lone; module Elaborate)
open import denotation.Events using (Timeline; fresh)
open import denotation.Position using (root; _≟ᵖ_)
open import denotation.Position using (last)
open import denotation.Read using (Visible)
open import simultaneous.Routed using (Early)
open import simultaneous.HeldBase using (Leaves; lv-out; lv-end; binder; Listed; UnlistedD; listed-≼; ann-after)
open import simultaneous.HeldBase using (⊑-between)
open import denotation.Laws.Modulus using (≼-trans; ≼-≺-≺)
open import denotation.Laws.Worlds using (W⁼)
open import denotation.Laws.Worlds using (⊕-injˡ; ⊕-injʳ; same-sub)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; elab; annotate; holds)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using () renaming (past to routes-past)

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
       → ∀ {w yE r′} → Ann b w (out r′) → Opened (EnvHeld.bound eh J) yE → instant w ≡ cascade tm ev′ l′
       → ∀ l ls → yE ≡ w ⊕ (l ∷ ls) → ⊥
  over J wt {w} {yE} aw aE iw l ls eq with ℕP.<-cmp (pos J) (pos i)
  ... | tri< lt _ _ =
    proj₂ (ok-step (Bound.at (EnvHeld.bound eh J)) (Bound.ok (EnvHeld.bound eh J)))
      (EnvHeld.outside eh J (outside-of Γ BR J i lt (_ , ann-proper b aw tt)))
      (w-map (EnvHeld.outside eh J) wt) (⊑-inside (under-root w iw))
  ... | tri> _ _ gt =
    proj₂ (ok-step (Bound.at b) (Bound.ok b))
      (EnvHeld.outside eh i (outside-of Γ BR i J gt (_ , ann-proper (EnvHeld.bound eh J) (Opened.ann aE) (Opened.vis aE))))
      (w-map (EnvHeld.outside eh i) (EnvHeld.worlds eh i aw)) (⊑-inside (l ∷ ls , eq))
  ... | tri≈ _ q _ = flat (pos-inj i J (sym q)) (Opened.ann aE)
    where
      flat : ∀ {Y} {J′ : Y ∈ Γ} → SameIx i J′ → ∀ {eE} → Ann (EnvHeld.bound eh J′) yE eE → ⊥
      flat same {eE} aE′ = InvAt.flat IA aw (subst (λ z → Ann b z eE) eq aE′)

  -- A binder's end lies under no annotated row in its timer's instant.
  off : ∀ {Y} (J : Y ∈ Γ) {tm ev′ l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev′ ▸ l′)
      → ∀ {w yE r′} → Ann b w (out r′) → Opened (EnvHeld.bound eh J) yE → instant w ≡ cascade tm ev′ l′ → w ≺ yE → Nl.¬ w ⊑ yE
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

  -- A JOIN COPIES AN ANNOTATED BEGIN OF ITS ROW'S INSTANT, before the
  -- row: the source's begin of its name.
  join-begin : ∀ {q₁ r me y} → Ann b q₁ (out (r , me)) → Rl y (q₁ ⊕ [ sub p ]) → Joined b p q₁ y
             → (∀ {w r′} → Ann b w (out (r′ , just (instEmit (mark begin) (nameOf y)))) → w ≺ q₁ → instant w ≡ instant q₁ → ⊥) → ⊥
  join-begin {q₁} {y = y} aq yq (_ , pre , w , e , run , qw , q′ , i) κ = src-ann b sq′ λ (r′ , aw) → κ aw wq iw
    where
      sq′ : Src b q′ (out (instEmit (mark begin) (nameOf y)))
      sq′ = proj₁ (run-row run (∈-++⁺ˡ i))
      sw : Src b w e
      sw = proj₁ (run-row run (∈-++⁺ʳ pre (here refl)))
      w″ = q′ ⊕ [ sub (AnnConn.sb b) ]
      iw : instant w″ ≡ instant q₁
      iw = trans (instant-⊑ (⊑-snoc⁺ q′))
             (name-eq {q′} {q₁} (trans (sym (Held.named (held-src b) sq′)) (nameOf-rl (Rl-trans yq ([ sub p ] , refl)))))
      wq : w″ ≺ q₁
      wq = ≺-≼-≺ {w″} {w} {q₁} (apart {t = Src b} (λ a c → InvAt.flat IS a c) q′ [ sub (AnnConn.sb b) ] sw (run-before pre run i) sq′) (⊑-≼ qw)

  -- A JOIN IS OF THE SUBSCRIPTION'S INSTANT: the begin it copies lies no
  -- later than the subscription, the join being the reader's first row.
  joined : ∀ {q₁ r me y} → Ann b q₁ (out (r , me)) → p ≺ q₁ → Rl y (q₁ ⊕ [ sub p ]) → Joined b p q₁ y
         → Nl.¬ instant y ≡ instant p → ⊥
  joined {q₁} {y = y} aq pq yq jn ne = join-begin aq yq jn go
    where
      qy : q₁ ⊑ y
      qy = ⊑-trans (⊑-snoc⁺ q₁) yq
      go : ∀ {w″ r′} → Ann b w″ (out (r′ , just (instEmit (mark begin) (nameOf y)))) → w″ ≺ q₁ → instant w″ ≡ instant q₁ → ⊥
      go {w″} aw wq iw with ≼-or-≻ w″ p
      ... | inj₁ le = ne (trans (instant-⊑ qy) (trans (sym iw) (at-p w″ le pq iw)))
      ... | inj₂ pw =
        proj₁ jn (Show.hot-row b p ng pw aw)
          (≺-≼-≺ {w″ ⊕ [ sub p ]} {q₁} {q₁ ⊕ [ sub p ]} (apart {t = Ann b} (λ a c → InvAt.flat IA a c) w″ [ sub p ] aq wq aw) (⊑-≼ (⊑-snoc⁺ q₁)))

  -- A begin the reader copies from an annotated begin: the binder's first
  -- begin of the instant, copied, or the subscription's instant.
  from : ∀ {q₁ r n y} → Ann b q₁ (out (r , just (instEmit (mark begin) n))) → p ≺ q₁ → Rl y (q₁ ⊕ [ sub p ])
       → T′ y (out (instEmit (mark begin) n)) → Nl.¬ ExI (p ∷ cs) y
       → ∀ {Y} (J : Y ∈ Γ) {tm ev′ l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev′ ▸ l′)
       → ∀ {yE} → Opened (EnvHeld.bound eh J) yE → instant y ≡ instant yE → instant yE ≡ cascade tm ev′ l′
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

  -- A READER BEGINS NO INSTANT UNDER A LISTED POSITION: its begins are
  -- the binder's, copied or joined past the subscription, and a binder
  -- begins under none.
  unlisted : ∀ {y n} → T′ y (out (instEmit (mark begin) n)) → ∀ {c} → Listed eh p c → c ⊑ y → ⊥
  unlisted x {c} L cy with read-at b p x
  ... | q₁ , r , me , aq , pq , yq , how with ⊑-cmp c q₁ cy (⊑-trans (⊑-snoc⁺ q₁) yq)
  ...   | inj₂ qc = ≺-irrefl {p} (≺-≼-≺ {p} {q₁} {p} pq (≼-trans {q₁} {c} {p} (⊑-≼ qc) (listed-≼ eh fr L)))
  ...   | inj₁ cq with how | L
  ...     | _                | inj₂ (_ , none) = none i aq cq
  ...     | inj₁ refl        | inj₁ ci         = EnvHeld.unlisted eh ci i aq cq
  ...     | inj₂ (refl , jn) | inj₁ ci         = join-begin aq yq jn λ {w} aw wq _ →
    EnvHeld.unlisted eh ci i aw (⊑-between (≼-≺-≺ {c} {Bound.at b} {w} (⊑-≼ (EnvHeld.within eh ci i aq cq)) (ann-after b aw)) wq cq)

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
           → (∀ {y} s → NoWrap s → OwnRow (Binders Γ (λ j → Rows (EnvHeld.bound eh j))) p y → Sort.Fit S y s)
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
    ... | inj₂ nb   = d-mark nb (λ ()) (λ ())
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
    ... | inj₂ refl                 = own sh-end tt (inj₁ (step here plain-last))

sends-connected : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (i : A ∈ Γ) (env : DenEnv Δ) cs → GoodEnv env
                → (eh : EnvHeld ρ env cs) → SendsD eh (ev m (elab ρ (connected i)) env)
sends-connected nothing  ρ i env cs g eh S p ok fr ep = read-sends ρ i env eh S p ok
sends-connected (just n) ρ i env cs g eh S p ok fr ep = read-sends ρ i env eh S p ok

-- A READER OWNS WHAT ITS BINDER GAVE IT IN ITS OWN INSTANT.  Its row
-- under a binder's end, read by its own world, is its own end of its
-- own binder's end: a binder's row lies under no join of the reader's
-- world, two binders' rows never meet, and its lone end lies under no
-- join of its world either.
module ReadOwn {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs)
               {A} (i : A ∈ Γ) {p} (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p) where
  open Binds eh using (BR; BH)

  b = EnvHeld.bound eh i
  T′ = enter (RD (lookup env (ρ (∈-map⁺ AIE i)))) p
  IA = inv-ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b) (Bound.good b) (Bound.at b ⊕ [ ix 1 ]) (ok-step (Bound.at b) (Bound.ok b))

  -- Two binders' rows at one position are one binder's: the outer's row
  -- is hot to the inner, and lies in its own world.
  same-atᵖ : ∀ {Y} (J : Y ∈ Γ) {w e e′} → Proper (Ann b) w e → Proper (Ann (EnvHeld.bound eh J)) w e′ → SameIx i J
  same-atᵖ J {w} aw aJ with ℕP.<-cmp (pos J) (pos i)
  ... | tri< lt _ _ =
    ⊥-elim (proj₂ (ok-step (Bound.at (EnvHeld.bound eh J)) (Bound.ok (EnvHeld.bound eh J)))
      (EnvHeld.outside eh J (outside-of Γ BR J i lt (_ , aw)))
      (w-map (EnvHeld.outside eh J) (EnvHeld.worlds eh J (proj₁ aJ))) (⊑-inside (⊑-refl w)))
  ... | tri> _ _ gt =
    ⊥-elim (proj₂ (ok-step (Bound.at b) (Bound.ok b))
      (EnvHeld.outside eh i (outside-of Γ BR i J gt (_ , aJ)))
      (w-map (EnvHeld.outside eh i) (EnvHeld.worlds eh i (proj₁ aw))) (⊑-inside (⊑-refl w)))
  ... | tri≈ _ q _ = pos-inj i J (sym q)

  same-at : ∀ {Y} (J : Y ∈ Γ) {w e e′} → Ann b w e → Visible e → Ann (EnvHeld.bound eh J) w e′ → Visible e′ → SameIx i J
  same-at J aw vw aJ vJ = same-atᵖ J (ann-proper b aw vw) (ann-proper (EnvHeld.bound eh J) aJ vJ)

  -- One binder has no row and end at one position.
  clash : ∀ {Y} {J : Y ∈ Γ} → SameIx i J → ∀ {q a} → Ann b q (out a) → Ann (EnvHeld.bound eh J) q end → ⊥
  clash same aq aE with InvAt.func IA aq aE
  ... | ()

  -- No binder row lies at or below a row the reader joins.
  no : ∀ {q h} → Hots env q → p ≺ q → BH h → (q ⊕ [ sub p ]) ⊑ h → ⊥
  no {q} {h} hq pq hb jh = proj₂ ok (Binds.bh-env eh hb) (join (inj₁ hq) here pq) (⊑-inside {q ⊕ [ sub p ]} {h} jh)

  -- No hot row lies at or below a join of the reader's world.
  above : ∀ {Y} (Js : Y ∈ Γ) {h e₁ c} → Ann (EnvHeld.bound eh Js) h end → W⁼ (Hots env) p e₁ → e₁ ≺ h
        → Hots env c → (h ⊕ [ sub e₁ ]) ⊑ c → ⊥
  above Js aH w lt hc hz = proj₂ ok hc (join (inj₁ (ann-hot-end eh Js aH)) w lt) (⊑-inside hz)

  -- The reader's lone end is no join.
  end-lone : ∀ {h e₁} → h ⊕ [ sub e₁ ] ≡ p ⊕ [ last ] → ⊥
  end-lone {h} eq with ⊕-injʳ h p eq
  ... | ()

  open ReadBegun eh i fr using (ng; Wv; wv; before; apart; IS)

  Begun : Pos → Set
  Begun c = Nl.¬ Nl.¬ Σ Pos λ yb → T′ yb (out (instEmit (mark begin) (nameOf (c ⊕ [ sub p ])))) × yb ≺ (c ⊕ [ sub p ]) × yb ≺ c
              × rootOf yb ≡ rootOf c

  -- A READER'S END OF ITS BINDER'S END IN ITS OWN INSTANT, the source's
  -- end covered, FOLLOWS ITS BEGIN OF THE INSTANT BEFORE THAT END: an
  -- annotated begin of it past the subscription, the reader shows, below
  -- it and before the end; with none, it joins.
  read-own : ∀ {c} → Ann b c end → p ≺ c → rootOf c ≡ rootOf p → Covered b → Begun c
  read-own {c} ce pc rc cov k =
    join-begun b p ng ce pc rc cov shows λ (yb , x , yc , ry) →
      k (yb , subst (λ n → T′ yb (out (instEmit (mark begin) n))) nm (to-rd b p ng x) , ≺-trans {yb} {c} {c ⊕ [ sub p ]} yc (≺-ext c []) , yc , ry)
    where
      nm : nameOf c ≡ nameOf (c ⊕ [ sub p ])
      nm = sym (nameOf-rl {c ⊕ [ sub p ]} {c} ([ sub p ] , refl))

      shows : ∀ {w r} → Ann b w (out (r , just (instEmit (mark begin) (nameOf c)))) → p ≺ w → w ≺ c → rootOf w ≡ rootOf c → ⊥
      shows {w} {r} aw pw wc rw = k ( Wv w , to-rd b p ng (Show.val-row b p ng pw aw′)
                                    , ≺-trans {Wv w} {c} {c ⊕ [ sub p ]} vc (≺-ext c []) , vc , trans (rl-root (wv w)) rw )
        where
          aw′ : Ann b w (out (r , just (instEmit (mark begin) (nameOf (c ⊕ [ sub p ])))))
          aw′ = subst (λ n → Ann b w (out (r , just (instEmit (mark begin) n)))) nm aw
          vc = before w ce wc aw′

  -- Its own end keeps the begin it follows: the reader keeps its source's
  -- instant.
  own-end : ∀ {Y} {J : Y ∈ Γ} → SameIx i J → ∀ {c h e₁ y} → Ann b c end → p ≺ c → h ≡ c → e₁ ≡ p → y ≡ c ⊕ [ sub p ]
          → rootOf y ≡ rootOf p → Nl.¬ ExI (BEx (EnvHeld.bound eh J)) y
          → Nl.¬ Nl.¬ Begins eh p T′ y end h
  own-end same {c} ce pc refl refl refl ry nx κ =
    read-own ce pc (trans (sym (rootOf-ext c [ sub p ])) ry) (nx-cov b p ng ce nx) λ (yb , xb , yby , ybc , iq) →
      κ (yb , xb , yby , inj₁ ybc , λ rs₁ rs₂ mt zc bi →
           Reader.keeps-read b p (apart-at (proj₁ fr) i) ep (ok-mono (hots-one env (ρ (∈-map⁺ AIE i))) ok)
             rs₁ rs₂ mt lv-end zc bi (trans (rootOf-ext c [ sub p ]) (sym iq)) nx)

  hot-of : ∀ {c e₀} → Ann b c e₀ → Visible e₀ → Hots env c
  hot-of {e₀ = out _} a _ = ann-hot eh i a
  hot-of {e₀ = end}   a _ = ann-hot-end eh i a
  hot-of {e₀ = skip}  _ ()
  hot-of {e₀ = pin _} _ ()

  no-begin : ∀ {n} → Shuts (instEmit {A = A} (mark begin) n) → ⊥
  no-begin ()

  sub-last : sub p ≡ last → ⊥
  sub-last ()

  -- A READER ROW BELOW ITS JOIN OF AN ANNOTATED ROW lies below that
  -- row's own source row: no binder row lies below a join of another.
  src-of : ∀ {c e₀} → Ann b c e₀ → Visible e₀ → p ≺ c → ∀ {y e} → (c ⊕ [ sub p ]) ⊑ y → Leaves e → T′ y e
         → Σ Pos λ w → Σ (Ev (IE A)) λ e₁ → w ⊑ c × Src b w e₁ × Leaves e₁
  src-of {c} {e₀} ac vc pc {y} hz lv-end ty = at (read-end-at b p ty)
    where
      at : (Σ Pos λ c′ → Ann b c′ end × p ≺ c′ × y ≡ c′ ⊕ [ sub p ]) ⊎ y ≡ p ⊕ [ last ]
         → Σ Pos λ w → Σ (Ev (IE A)) λ e₁ → w ⊑ c × Src b w e₁ × Leaves e₁
      at (inj₂ eq) = ⊥-elim ([ (λ cp → ≺-irrefl {p} (≺-≼-≺ {p} {c} {p} pc (⊑-≼ (⊑-trans {c} {c ⊕ [ sub p ]} {p} (⊑-snoc⁺ c) cp))))
                             , (λ e′ → sub-last (⊕-injʳ c p e′)) ]′ (⊑-snoc p (subst ((c ⊕ [ sub p ]) ⊑_) eq hz)))
      at (inj₁ (c′ , ce , pc′ , eq)) =
        [ (λ cc → ⊥-elim (no (hot-of ac vc) pc (binder Γ BR i (end , ann-proper b ce tt)) cc))
        , (λ ceq → fin (⊕-injˡ c c′ ceq) (ann-end b ce)) ]′ (⊑-snoc c′ (subst ((c ⊕ [ sub p ]) ⊑_) eq hz))
        where
          fin : c ≡ c′ → (Σ Pos λ w → Rl c′ w × Src b w end) → Σ Pos λ w → Σ (Ev (IE A)) λ e₁ → w ⊑ c × Src b w e₁ × Leaves e₁
          fin cc (w , wc , sw) = w , end , subst (w ⊑_) (sym cc) wc , sw , lv-end
  src-of {c} {e₀} ac vc pc {y} hz (lv-out {x} sx) ty =
    let (q₁ , _ , _ , aq , pq , yq , how) = read-at b p ty in at aq pq yq how
    where
      at : ∀ {q₁ r me} → Ann b q₁ (out (r , me)) → p ≺ q₁ → Rl y (q₁ ⊕ [ sub p ])
         → (me ≡ just x ⊎ (x ≡ instEmit (mark begin) (nameOf y) × Joined b p q₁ y))
         → Σ Pos λ w → Σ (Ev (IE A)) λ e₁ → w ⊑ c × Src b w e₁ × Leaves e₁
      at {q₁} {me = me} aq pq yq how = fin cq how
        where
          cq : c ≡ q₁
          cq = [ (λ cq′ → [ (λ c′ → ⊥-elim (no (hot-of ac vc) pc (binder Γ BR i (_ , ann-proper b aq tt)) c′))
                          , (λ eq → ⊕-injˡ c q₁ eq) ]′ (⊑-snoc q₁ cq′))
               , (λ qc → [ (λ q′ → ⊥-elim (no (ann-hot eh i aq) pq (binder Γ BR i (e₀ , ann-proper b ac vc)) q′))
                         , (λ eq → sym (⊕-injˡ q₁ c eq)) ]′ (⊑-snoc c qc))
               ]′ (⊑-cmp (c ⊕ [ sub p ]) (q₁ ⊕ [ sub p ]) {y} hz yq)

          lv-of : ∀ {e₁} → me ≡ just x → AnnEv me e₁ → Leaves e₁
          lv-of refl ann-just = lv-out sx

          fin : c ≡ q₁ → (me ≡ just x ⊎ (x ≡ instEmit (mark begin) (nameOf y) × Joined b p q₁ y))
              → Σ Pos λ w → Σ (Ev (IE A)) λ e₁ → w ⊑ c × Src b w e₁ × Leaves e₁
          fin cq′ (inj₂ (xeq , _)) = ⊥-elim (no-begin (subst Shuts xeq sx))
          fin cq′ (inj₁ meq) =
            let (pre , w , e₁ , run , _ , qw , ae) = ann-row b aq
            in w , e₁ , subst (w ⊑_) (sym cq′) qw , proj₁ (run-row⁺ pre run) , lv-of meq ae

  -- THE SOURCE'S BEGIN, ANNOTATED, the reader shows before the row and
  -- before `h`: the annotation is flat, and `h`, below the annotated
  -- row, lies below no source begin before that row's own source row.
  shown : ∀ {h c e₀} → Ann b c e₀ → h ⊑ c → ∀ {y e} → (c ⊕ [ sub p ]) ⊑ y → Leaves e → T′ y e
        → ∀ {w e₁ ys} → w ⊑ c → Src b w e₁ → Leaves e₁ → Src b ys (out (instEmit (mark begin) (nameOf w))) → ys ≺ w → Before eh p h ys
        → p ≺ (ys ⊕ [ sub (AnnConn.sb b) ]) → KeptTo (Src b) ys w e₁
        → ∀ {r} → Ann b (ys ⊕ [ sub (AnnConn.sb b) ]) (out (r , just (instEmit (mark begin) (nameOf w))))
        → Begins eh p T′ y e h
  shown {h} {c} ac hc {y} {e} hz lv ty {w} {e₁} {ys} wc sw l₁ sy ysw bh pa ks aa =
    Wv ya , xb , ay , [ (λ ysh → inj₁ (ah ysh)) , (λ (x , bx , xy) → inj₂ (x , bx , ⊑-trans {x} {ys} {Wv ya} xy ysa)) ]′ bh , Reader.keep-read b p ng ep (ok-mono (hots-one env (ρ (∈-map⁺ AIE i))) ok) sw sy ks wy lv (Rl-trans (wv ya) ([ sub (AnnConn.sb b) ] , refl))
    where
      ya : Pos
      ya = ys ⊕ [ sub (AnnConn.sb b) ]

      wy : w ⊑ y
      wy = ⊑-trans {w} {c} {y} wc (⊑-trans {c} {c ⊕ [ sub p ]} {y} (⊑-snoc⁺ c) hz)

      xb : T′ (Wv ya) (out (instEmit (mark begin) (nameOf y)))
      xb = subst (λ n → T′ (Wv ya) (out (instEmit (mark begin) n))) (sym (nameOf-rl {y} {w} wy))
             (to-rd b p ng (Show.val-row b p ng pa aa))

      yc : ya ≺ c
      yc = ≺-≼-≺ {ya} {w} {c} (apart {t = Src b} (λ s s′ → InvAt.flat IS s s′) ys [ sub (AnnConn.sb b) ] sw ysw sy) (⊑-≼ wc)

      ay : Wv ya ≺ y
      ay = ≺-≼-≺ {Wv ya} {c ⊕ [ sub p ]} {y} (≺-trans {Wv ya} {c} {c ⊕ [ sub p ]} (before ya ac yc aa) (≺-ext c [])) (⊑-≼ hz)

      ext-flat : ys ⊑ w → ⊥
      ext-flat ([] , e″)     = ≺-irrefl {ys} (subst (ys ≺_) (trans e″ (⊕-identityʳ ys)) ysw)
      ext-flat (_ ∷ _ , e″)  = InvAt.flat IS sy (subst (λ z → Src b z e₁) e″ sw)

      noext : ys ≺ h → ∀ ks → h ≡ ys ⊕ ks → ⊥
      noext ysh []       e′ = ≺-irrefl {ys} (subst (ys ≺_) (trans e′ (⊕-identityʳ ys)) ysh)
      noext ysh (l ∷ ls) e′ = [ ext-flat , (λ wy′ → ≺-irrefl {ys} (≺-≼-≺ {ys} {w} {ys} ysw (⊑-≼ wy′))) ]′
                                (⊑-cmp ys w {c} (⊑-trans {ys} {h} {c} (l ∷ ls , e′) hc) wc)

      ysa : ys ⊑ Wv ya
      ysa = ⊑-trans {ys} {ya} {Wv ya} (⊑-snoc⁺ ys) (wv ya)

      ah : ys ≺ h → Wv ya ≺ h
      ah ysh = let (zs , eq) = ysa
               in subst (_≺ h) (sym eq) (Equivalence.from T-≡ (<ᵖ-apart ys h zs (Equivalence.to T-≡ ysh) (noext ysh)))

  -- A READER OWNS WHAT ITS SOURCE OWNS: below its join of an annotated
  -- row, a row it leaves on follows a begin of its name before `h` whose
  -- count never falls to nothing, when each source row at or below that
  -- annotated row has a begin that does the same in the source.  A begin
  -- annotated past the subscription the reader shows (`shown`); one at
  -- or before it the reader joins late, at an annotated row past the
  -- subscription the source holds the instant through (`read-late`,
  -- `Holds.kept-through`), and keeps (`Reader.keep-late`).
  owns : ∀ {h c e₀} → Ann b c e₀ → Visible e₀ → p ≺ c → h ⊑ c
       → (∀ {g₀ e} → g₀ ⊑ c → Src b g₀ e → Leaves e
           → Nl.¬ Nl.¬ (Σ Pos λ yb → Src b yb (out (instEmit (mark begin) (nameOf g₀))) × yb ≺ g₀ × Before eh p h yb × KeptTo (Src b) yb g₀ e))
       → ∀ {y e} → (c ⊕ [ sub p ]) ⊑ y → rootOf y ≡ rootOf p → Leaves e → T′ y e
       → Nl.¬ Nl.¬ Begins eh p T′ y e h
  owns {h} {c} ac vc pc hc o {y} {e} hz ry lv ty κ =
    let (w , e₁ , wc , sw , l₁) = src-of ac vc pc hz lv ty
    in o wc sw l₁ λ (ys , sy , ysw , ysh , ks) → src-ann b sy λ (r , aa) →
         ¬¬-excluded-middle {A = p ≺ (ys ⊕ [ sub (AnnConn.sb b) ])} λ
           { (Nl.yes pa) → κ (shown ac hc hz lv ty wc sw l₁ sy ysw ysh pa ks aa)
           ; (Nl.no ap) → late wc sw l₁ sy ysw ks aa ap }
    where
      okb = ok-mono (hots-one env (ρ (∈-map⁺ AIE i))) ok

      late : ∀ {w e₁ ys} → w ⊑ c → Src b w e₁ → Leaves e₁ → Src b ys (out (instEmit (mark begin) (nameOf w))) → ys ≺ w
           → KeptTo (Src b) ys w e₁ → ∀ {r} → Ann b (ys ⊕ [ sub (AnnConn.sb b) ]) (out (r , just (instEmit (mark begin) (nameOf w))))
           → Nl.¬ (p ≺ (ys ⊕ [ sub (AnnConn.sb b) ])) → ⊥
      late {w} {e₁} {ys} wc sw l₁ sy ysw ks {r} aa ap =
        Holds.leaf-run b sw l₁ λ (_ , mtr) →
        read-late b p ng ac vc pc wc sw l₁ sy ysw ks np hz ry lv ty λ (q , a , aq , pq , qc , nq , yb , qb , tb , yby) →
          κ (yb , tb , yby , inj₂ (q , binder Γ (LateRow eh p) i (a , aq , ya , r , aq′ {q} nq , ap , ≼-≺-≺ {ya} {p} {q} ap pq , th {q = q} mtr nq qc) , qb)
            , Reader.keep-late b p ng ep okb sw sy ks np wy lv (trans (sym (nameOf-rl wy)) (Reader.named b p ng ep okb tb)))
        where
          ya = ys ⊕ [ sub (AnnConn.sb b) ]

          np : Nl.¬ (p ≺ ys)
          np pr = ap (≺-trans {p} {ys} {ya} pr (≺-ext ys []))

          wy : w ⊑ y
          wy = ⊑-trans {w} {c} {y} wc (⊑-trans {c} {c ⊕ [ sub p ]} {y} (⊑-snoc⁺ c) hz)

          aq′ : ∀ {q} → nameOf q ≡ nameOf w → Ann b ya (out (r , just (instEmit (mark begin) (nameOf q))))
          aq′ nq = subst (λ n → Ann b ya (out (r , just (instEmit (mark begin) n)))) (sym nq) aa

          th : ∀ {pr q} → Met (Src b) (pr L.++ [ (w , e₁) ]) → nameOf q ≡ nameOf w → q ≼ c → Through eh i ya q
          th {q = q} mtr nq qc {ya′} {a′} an f g =
            subst (λ n → holds n (routes-past a′) ≡ true) (sym nq)
              (Holds.kept-through b {g = c} wc sw l₁ aa ([ sub (AnnConn.sb b) ] , refl) sy ysw ks mtr an f (≼-trans {ya′} {q} {c} g qc))

  -- A HELD ROW AT THE READER'S OWN ANNOTATED ROW is its own binder's,
  -- and its source's ownership reads back through the reader.
  held : ∀ {h} → (hr : HeldRow eh p h)
       → ∀ {c e₀} → Ann b c e₀ → Visible e₀ → p ≺ c → HeldRow.g hr ≡ c → ∀ {e₁} → e₁ ≡ p
       → ∀ {y e} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf p → Leaves e → T′ y e
       → Nl.¬ Nl.¬ Begins eh p T′ y e h
  held {h} hr {c} ac vc pc refl refl {y} {e} hz ry lv ty =
    via (HeldRow.k hr) (same-atᵖ (HeldRow.k hr) (ann-proper b ac vc) (HeldRow.row hr)) (HeldRow.owns hr)
    where
      via : ∀ {Z} (k : Z ∈ Γ) → SameIx i k
          → (∀ {g₀ e} → g₀ ⊑ c → Src (EnvHeld.bound eh k) g₀ e → Leaves e
              → Nl.¬ Nl.¬ (Σ Pos λ yb → Src (EnvHeld.bound eh k) yb (out (instEmit (mark begin) (nameOf g₀))) × yb ≺ g₀ × Before eh p h yb × KeptTo (Src (EnvHeld.bound eh k)) yb g₀ e))
          → Nl.¬ Nl.¬ Begins eh p T′ y e h
      via .i same o = owns ac vc pc (⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr)) o hz ry lv ty

  -- A READER'S END OF ITS BINDER'S END, the binder's source keeping a
  -- begin from at or before the subscription to its own end: that end is
  -- covered, so the reader begins the instant before it, and every begin
  -- of it the reader makes it keeps to the end.
  joined-end : ∀ {c} → Ann b c end → p ≺ c → rootOf c ≡ rootOf p
             → ∀ {w ys} → w ⊑ c → Src b w end → Src b ys (out (instEmit (mark begin) (nameOf w))) → ys ≺ w → KeptTo (Src b) ys w end
             → Nl.¬ (p ≺ ys) → Nl.¬ Nl.¬ Begins eh p T′ (c ⊕ [ sub p ]) end c
  joined-end {c} ce pc rc {w} {ys} (zs , eq) sw sy ysw ks np κ =
    read-own ce pc rc (kept-cov b p ng sw sy ysw ks) λ (yb , xb , yby , ybc , _) → κ (yb , xb , yby , inj₁ ybc , kb xb)
    where
      yw : Rl (c ⊕ [ sub p ]) w
      yw = Rl-trans ([ sub p ] , refl) (zs , eq)

      kb : ∀ {yb} → T′ yb (out (instEmit (mark begin) (nameOf (c ⊕ [ sub p ])))) → KeptTo T′ yb (c ⊕ [ sub p ]) end
      kb tb = Reader.keep-late b p ng ep (ok-mono (hots-one env (ρ (∈-map⁺ AIE i))) ok) sw sy ks np yw lv-end
                (trans (sym (nameOf-rl yw)) (Reader.named b p ng ep (ok-mono (hots-one env (ρ (∈-map⁺ AIE i))) ok) tb))

  kept-end : ∀ {Z} (k : Z ∈ Γ) → SameIx i k → ∀ {c} → Ann b c end → p ≺ c → rootOf c ≡ rootOf p → T′ (c ⊕ [ sub p ]) end
           → (∀ {w} → w ⊑ c → Src (EnvHeld.bound eh k) w end
               → Nl.¬ Nl.¬ Σ Pos λ ys → Src (EnvHeld.bound eh k) ys (out (instEmit (mark begin) (nameOf w))) × ys ≺ w × KeptTo (Src (EnvHeld.bound eh k)) ys w end)
           → Nl.¬ Nl.¬ Begins eh p T′ (c ⊕ [ sub p ]) end c
  kept-end .i same {c} ce pc rc ty o κ =
    let (w , (zs , eq) , sw) = ann-end b ce
        wc : w ⊑ c
        wc = zs , eq
    in o wc sw λ (ys , sy , ysw , ks) →
         ¬¬-excluded-middle {A = p ≺ ys} λ
           { (Nl.yes pr) → src-ann b sy λ (r , aa) →
               κ (shown ce (⊑-refl c) (⊑-refl (c ⊕ [ sub p ])) lv-end ty wc sw lv-end sy ysw
                    (inj₁ (≺-≼-≺ {ys} {w} {c} ysw (⊑-≼ wc))) (≺-trans {p} {ys} {ys ⊕ [ sub (AnnConn.sb b) ]} pr (≺-ext ys [])) ks aa)
           ; (Nl.no np) → joined-end ce pc rc wc sw sy ysw ks np κ }

  own : Own eh T′ p
  own {Y} Js {h} E {e₁} w lt hz ry lv ty nx = row hz ry lv ty nx
    where
      K = End.K E
      aH = End.ends E

      hb : BH h
      hb = binder Γ BR K (end , ann-proper (EnvHeld.bound eh K) aH tt)

      end-via : _ → SameIx i K → ∀ {c y} → Ann b c end → p ≺ c → h ≡ c → e₁ ≡ p → y ≡ c ⊕ [ sub p ] → rootOf y ≡ rootOf p → T′ y end
              → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y → Nl.¬ Nl.¬ Begins eh p T′ y end h
      end-via (inj₁ f) sm ce pc hc ep′ yc ry′ _ nx″ = own-end sm ce pc hc ep′ yc ry′ (λ x → nx″ (f x))
      end-via (inj₂ o) sm {c} ce pc refl refl refl ry′ ty _ = kept-end K sm ce pc (trans (sym (rootOf-ext c [ sub p ])) ry′) ty o

      row : ∀ {y e} → (h ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf p → Leaves e → T′ y e → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
          → Nl.¬ Nl.¬ Begins eh p T′ y e h
      row hz ry lv-end ty′ nx′ with read-end-at b p ty′
      ... | inj₂ refl = ⊥-elim ([ off-world (proj₁ ok) w lt , end-lone ]′ (⊑-snoc p hz))
      ... | inj₁ (c , ce , pc , refl) with ⊑-snoc c hz
      ...   | inj₁ hc = ⊥-elim (above K aH w lt (ann-hot-end eh i ce) hc)
      ...   | inj₂ eq = end-via (End.via E) (same-at K ce tt (subst (λ z → Ann (EnvHeld.bound eh K) z end) (⊕-injˡ h c eq) aH) tt) ce pc
                          (⊕-injˡ h c eq) (same-sub eq) refl ry ty′ nx′
      row hz ry (lv-out sx) ty′ nx′ with read-at b p ty′
      ... | q₁ , r , me , aq , pq , yq , how with ⊑-cmp (h ⊕ [ sub e₁ ]) (q₁ ⊕ [ sub p ]) hz yq
      ...   | inj₂ qh = ⊥-elim ([ (λ qh′ → no (ann-hot eh i aq) pq hb qh′)
                                 , (λ eq → let aH′ = subst (λ z → Ann (EnvHeld.bound eh K) z end) (sym (⊕-injˡ q₁ h eq)) aH in clash (same-at K aq tt aH′ tt) aq aH′)
                                 ]′ (⊑-snoc h qh))
      ...   | inj₁ hq = ⊥-elim ([ (λ hq′ → above K aH w lt (ann-hot eh i aq) hq′)
                                 , (λ eq → let aH′ = subst (λ z → Ann (EnvHeld.bound eh K) z end) (⊕-injˡ h q₁ eq) aH in clash (same-at K aq tt aH′ tt) aq aH′)
                                 ]′ (⊑-snoc q₁ hq))


  -- A JOIN OF A HELD ROW THE READER LEAVES UNDER is its own join of
  -- its binder's row there: a hot row lies under no join of its world,
  -- and no join of its own lies under a hot row.
  own-h : OwnH eh T′ p
  own-h {Y} Js {h} _ hr {e₁} w lt = row
    where
      g : Pos
      g = HeldRow.g hr

      gh : Hots env g
      gh = HeldRow.g-hot hr

      row : ∀ {y e} → (g ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf p → Leaves e → T′ y e → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
          → Nl.¬ Nl.¬ Begins eh p T′ y e h
      row hz ry lv-end ty′ nx′ with read-end-at b p ty′
      ... | inj₂ refl = ⊥-elim ([ off-world (proj₁ ok) w lt , end-lone ]′ (⊑-snoc p hz))
      ... | inj₁ (c , ce , pc , refl) with ⊑-snoc c hz
      ...   | inj₁ hc = ⊥-elim (proj₂ ok (ann-hot-end eh i ce) (join (inj₁ gh) w lt) (⊑-inside hc))
      ...   | inj₂ eq = held hr ce tt pc (⊕-injˡ g c eq) (same-sub eq) hz ry lv-end ty′
      row hz ry (lv-out sx) ty′ nx′ with read-at b p ty′
      ... | q₁ , r , me , aq , pq , yq , how with ⊑-cmp (g ⊕ [ sub e₁ ]) (q₁ ⊕ [ sub p ]) hz yq
      ...   | inj₂ qh = [ (λ qh′ → ⊥-elim (proj₂ ok gh (join (inj₁ (ann-hot eh i aq)) here pq) (⊑-inside qh′)))
                        , (λ eq → held hr aq tt pq (sym (⊕-injˡ q₁ g eq)) (sym (same-sub eq)) hz ry (lv-out sx) ty′)
                        ]′ (⊑-snoc g qh)
      ...   | inj₁ hq = [ (λ hq′ → ⊥-elim (proj₂ ok (ann-hot eh i aq) (join (inj₁ gh) w lt) (⊑-inside hq′)))
                        , (λ eq → held hr aq tt pq (⊕-injˡ g q₁ eq) (same-sub eq) hz ry (lv-out sx) ty′)
                        ]′ (⊑-snoc q₁ hq)

own-connected : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (i : A ∈ Γ)
              → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → OwnD eh (ev m (elab ρ (connected i)) env)
own-connected nothing  ρ i env cs g eh p ok fr ep = ReadOwn.own eh i ok fr ep
own-connected (just n) ρ i env cs g eh p ok fr ep = ReadOwn.own eh i ok fr ep

unlisted-connected : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (i : A ∈ Γ)
                   → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → UnlistedD eh (ev m (elab ρ (connected i)) env)
unlisted-connected nothing  ρ i env cs g eh p ok fr ep = ReadBegun.unlisted eh i fr
unlisted-connected (just n) ρ i env cs g eh p ok fr ep = ReadBegun.unlisted eh i fr

own-held-connected : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (i : A ∈ Γ)
                   → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → OwnHD eh (ev m (elab ρ (connected i)) env)
own-held-connected nothing  ρ i env cs g eh p ok fr ep = ReadOwn.own-h eh i ok fr ep
own-held-connected (just n) ρ i env cs g eh p ok fr ep = ReadOwn.own-h eh i ok fr ep

held-connected : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (i : A ∈ Γ) → IH m ρ (connected i)
held-connected nothing  ρ i = ih (λ env cs g eh p ok fr ep → Reader.held (EnvHeld.bound eh i) p (apart-at (proj₁ fr) i) ep
                                 (ok-mono (hots-one env (ρ (∈-map⁺ AIE i))) ok)) (placed-connected nothing ρ i) (first-connected nothing ρ i)
                                 (sends-connected nothing ρ i)
                                 (own-connected nothing ρ i)
                                 (own-held-connected nothing ρ i)
                                 (unlisted-connected nothing ρ i)
held-connected (just n) ρ i = ih (λ env cs g eh p ok fr ep → Reader.held (EnvHeld.bound eh i) p (apart-at (proj₁ fr) i) ep
                                 (ok-mono (hots-one env (ρ (∈-map⁺ AIE i))) ok)) (placed-connected (just n) ρ i) (first-connected (just n) ρ i)
                                 (sends-connected (just n) ρ i)
                                 (own-connected (just n) ρ i)
                                 (own-held-connected (just n) ρ i)
                                 (unlisted-connected (just n) ρ i)
