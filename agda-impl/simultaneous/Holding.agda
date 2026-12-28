{-# OPTIONS --safe --guardedness #-}

-- A HELD BATCH IS RELEASED BEFORE THE RUN LEAVES ITS INSTANT, and the
-- batcher batches as the spec groups.  Past the last value, the marks the
-- batcher keeps are of the held instant, so a run met on releases at a
-- mark, or its held instant's route stays open while the reader is idle
-- past it, which `Held.idle` refutes.
module simultaneous.Holding where

open import Data.Bool using (Bool; true; false; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_]; concatMap)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.Maybe using (just; nothing)
open import Data.Bool.Properties using (T?)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix)
import Data.List.Relation.Binary.Prefix.Heterogeneous as Prefix
open import Data.List.Properties using (++-assoc; ++-identityʳ; ++-identityʳ-unique; ∷ʳ-injectiveʳ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Sum
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Data.Nat using (ℕ; suc; s≤s; _≟_)
import Data.List.Relation.Binary.Pointwise as Pointwise
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans; subst; subst₂)

open import Tree using (scan)
open import denotation.Position using (Path; Pos; root; frame; _∙_; _≟ᵖ_; _<ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Ev; out; skip; end; pin; Few; _≺_; _≼_; ⟦_⟧)
open import denotation.Read using (Run; []; _∷_; Visible; After; cursor)
open import denotation.Laws using (inv-⟦⟧)
open import denotation.Laws.Modulus using (≺-absurd; ≺-trans; ≼-split; ≼-trans; ≺→≼; ≼-≺-≺; ≺-ext)
open import denotation.Simultaneity using (between)
open import denotation.Laws.Instants using (instant-⊕)
open import simultaneous.InstEmit using (instEmit; value; mark; completed; valuesOf)
import simultaneous.InstEmit as Marks
open import simultaneous.SObs using (SObs; plain; Batching; lone; module Elaborate)
open import simultaneous.Readings using (stamped; closed; instantOf)
open import simultaneous.Protocol using (count-name; Stamps; stamps-of; carried-name; sub-frame; lastBegin; named; sub-first;
  done-last; sub-seen; done-before-end; sub-before; frame-closes; module Split)
open import simultaneous.Shut using (r₀)
open import simultaneous.HeldTop using (held)
open import simultaneous.Overrun using (FiniteInstants)
open import simultaneous.Routed using (Held; cnt; nameOf; c-value)
open import simultaneous.Reach using (module Reached)
open import simultaneous.CutLimit using (listed)
open import simultaneous.Project using (run-prefix)
import simultaneous.Spec as Spec
open Spec _≟ᵖ_ using (batchSimultaneousᴰ)
open import simultaneous.Prefixes using (prefix-≡; prefix-trans; prefix-++; closed-prefix)
open import simultaneous.Relations using (Met; Rank; values; values-++; ranked; Left; Exits; Over; Settles; lastValue; stampedᴮ;
  grouped; Closes; Batches; elaborated; batched)
open import simultaneous.Ranks using (unrank; Carries; carried-rel; closed-rel; module Relabel; ranks-x; ranks-b; name-rank; rank-name; rank-of; seen-ranked; before-rank; carry-before)
open import simultaneous.EnterFew using (enter-few)
open import simultaneous.Layers using (run-tail; scan-out; scan-in; each-out; each-in; run-row; at-func; cursor-in; run-has; run-det; prefix-split; last-in; from≺) renaming (at to rows-at)
open import simultaneous.Marking using (Marked; Kept; []; keep; Keeps; k-begin; k-stop; k-over; k-lane; kept-++; asEmits-[]; stays-empty; through; late-seen; last-val; module Along)
open import simultaneous.BatchRows using (scan-src; scan-has; scan-few; scan-met; module EachRows)
open import simultaneous.Batcher using (released; after; released-++; stamped-prefix; stamped-++; grouped-run; pending-one;
  closed-snoc)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elaborate; Step; bstep; bstart; pending; pendingOf; asEmits; mark-step; Routes; count)
open import Data.Nat using (_+_; _<_)
open import Data.Nat.Properties using (m≤m+n; m≤n+m; <-irrefl)
open import denotation.Position using (Instant; cascade; last; _≟ⁱ_; lt; isLt; lexi)
open import denotation.Simultaneity using (ℕ-lt)
open import simultaneous.Routed using (Routing; r-begin; r-stop; r-over; r-subscribed; r-completed; c-stop; c-over; c-done; name-inst)
open import simultaneous.Protocol using (Async; stamps-at; NameOk; sub-one)
open import simultaneous.HeldComb using (upto)
open import simultaneous.Closing using (last-at; Releases; now; wait; one≢[]; released-pending; after-++; row-of; split-at; module Open;
  cursor-≽; Covers; Dry; module Pass; few-past; maxᵖ; max-∈; max-≽; last-row; none-held; flush-settles; good-run)

open Pass using (pass<; pass)

-- Where a run met past `q` has left `q`'s instant: through a row of
-- another instant or the end, or with no visible row left.
data Gone {A : Set} (o : SObs [] A) (q : Pos) (rs : List (Pos × Ev (IE A))) : Set where
  moved : ∀ {k e} → elaborated o k e → Few (elaborated o) k → q ≺ k → (instantOf k ≢ instantOf q ⊎ e ≡ end) → Covers (elaborated o) rs k → Gone o q rs
  dry   : Dry (elaborated o) rs → (∀ {b} → Few (elaborated o) b) → Gone o q rs

------------------------------------------------------------------------
-- The batcher's walk past the last value

-- Walked on, the batcher keeps marks up to a value or the end.
Stuck : ∀ {A : Set} → Step A → List (IE A) → Set
Stuck {A} s ws = Σ _ λ ks → Σ _ λ rest → ws ≡ ks ++ rest × Kept s ks
               × (rest ≡ [] ⊎ Σ A λ a → Σ Pos λ j → Σ _ λ rest′ → rest ≡ instEmit (value a) j ∷ rest′)

-- Walked on, the batcher releases at a mark before any value, or is stuck.
walk : ∀ {A : Set} (s : Step A) ws → (Σ _ λ v₁ → Σ _ λ v₂ → ws ≡ v₁ ++ v₂ × Releases s v₁) ⊎ Stuck s ws
walk s []                          = inj₂ ([] , [] , refl , [] , inj₁ refl)
walk s (instEmit (value a) j ∷ ws) = inj₂ ([] , _ , refl , [] , inj₂ (a , j , ws , refl))
walk s (instEmit (mark m) n ∷ ws)  = at (proj₂ (bstep s (instEmit (mark m) n))) refl
  where
    w = instEmit (mark m) n

    at : ∀ es → proj₂ (bstep s w) ≡ es → (Σ _ λ v₁ → Σ _ λ v₂ → w ∷ ws ≡ v₁ ++ v₂ × Releases s v₁) ⊎ Stuck s (w ∷ ws)
    at (x ∷ xs) e = inj₁ ([ w ] , ws , refl , now (λ z → cons≢ (trans (sym e) z)))
      where
        cons≢ : x ∷ xs ≢ []
        cons≢ ()
    at [] e with walk (bstep s w) ws
    ... | inj₁ (v₁ , v₂ , eq , r)        = inj₁ (w ∷ v₁ , v₂ , cong (w ∷_) eq , wait e r)
    ... | inj₂ (ks , rest , eq , kp , t) = inj₂ (w ∷ ks , rest , cong (w ∷_) eq , keep e kp , t)

-- What is held stays held across marks kept.
kept-pending : ∀ {A : Set} (s : Step A) {ks} → Kept s ks → pending (proj₁ s) ≢ [] → pending (proj₁ (after s ks)) ≢ []
kept-pending s [] ne = ne
kept-pending (b , rel) (keep {m = m} {n} z kp) ne with mark-step (Batching.late b) m n b
... | inj₁ (_ , ep) = kept-pending _ kp (λ e → ne (trans (sym ep) e))
... | inj₂ (e , _)  = ⊥-elim (ne (asEmits-[] (pending b) (trans (sym e) z)))

-- Runs each ending in a value, one the other's prefix, their emits
-- alike, end at one row.
one-prefix : ∀ {A : Set} xs ys {q k} {v : A} → Prefix _≡_ (xs ++ [ (q , out v) ]) (ys ++ [ (k , out v) ]) → values xs ≡ values ys → q ≡ k
one-prefix {A} xs ys {q} {k} {v} p e with prefix-split p
... | inj₁ eq = cong proj₁ (∷ʳ-injectiveʳ xs ys eq)
... | inj₂ (z , zs , eq) = ⊥-elim (none (Split.in-val (z ∷ zs) (last-in ys (xs ++ [ (q , out v) ]) eq)))
  where
    left : values (z ∷ zs) ≡ []
    left = ++-identityʳ-unique (values xs ++ [ v ]) (trans (cong (_++ [ v ]) e) (trans (sym (values-++ ys [ (k , out v) ]))
      (trans (cong values eq) (trans (values-++ (xs ++ [ (q , out v) ]) (z ∷ zs)) (cong (_++ values (z ∷ zs)) (values-++ xs [ (q , out v) ]))))))
    none : v ∈ values (z ∷ zs) → ⊥
    none i with subst (v ∈_) left i
    ... | ()

-- One run met to two values, the emits before them alike, meets them at
-- one row.
one-row : ∀ {A : Set} {t : EmissionSet A} → (∀ {y e e′} → t y e → t y e′ → e ≡ e′) → ∀ r₁ s₁ {q k v}
        → Run t nothing (r₁ ++ [ (q , out v) ]) → Run t nothing (s₁ ++ [ (k , out v) ]) → values r₁ ≡ values s₁ → q ≡ k
one-row fu r₁ s₁ m m′ e with run-det (λ x _ x′ _ → fu x x′) m m′
... | inj₁ p = one-prefix r₁ s₁ p e
... | inj₂ p = sym (one-prefix s₁ r₁ p (sym e))

-- PAST THE LAST VALUE, THE BATCHER KEEPS MARKS OF ITS NAME (`Along`), so
-- the last begin stays the name the last value was stamped with.
kept-past : ∀ {A : Set} (o : SObs [] A) (fin : FiniteInstants (plain o)) {rx q} → Met (ranked (elaborated o)) rx → lastValue valuesOf rx ≡ just q
          → pending (proj₁ (after bstart (values (unrank rx)))) ≢ []
          → ∀ {r ks} → Met (elaborated o) r → values r ≡ values (unrank rx) ++ ks → Kept (after bstart (values (unrank rx))) ks
          → Σ A λ a → Σ Pos λ j → (q , out (instEmit (value a) j)) ∈ r × lastBegin root (values r) ≡ j
            × (∀ {c x} → (c , out x) ∈ r → q ≺ c → Keeps j x)
kept-past {A} o {rx} {q} mxr lv ne {r} {ks} mr vr kp with last-at rx lv
... | R₁ , a , j , R₂ , eqR , mk with Split.split r (values R₁) (instEmit (value a) j) (values R₂ ++ ks) vr′
  where
    vr′ : values r ≡ values R₁ ++ instEmit (value a) j ∷ values R₂ ++ ks
    vr′ = trans vr (trans (cong (_++ ks) (trans (cong values eqR) (values-++ R₁ ((q , out (instEmit (value a) j)) ∷ R₂))))
      (++-assoc (values R₁) (instEmit (value a) j ∷ values R₂) ks))
... | r₁ , r₂ , k , refl , e₁ , e₂ with one-row (at-func (elaborate (plain o))) R₁ r₁
          (run-prefix (R₁ ++ [ (q , out (instEmit (value a) j)) ]) (subst (Met (elaborated o)) (trans eqR (sym (++-assoc R₁ [ _ ] R₂))) (proj₂ (ranks-x o) mxr)))
          (run-prefix (r₁ ++ [ (k , out (instEmit (value a) j)) ]) (subst (Met (elaborated o)) (sym (++-assoc r₁ [ _ ] r₂)) mr)) (sym e₁)
... | refl = a , j , ∈-++⁺ʳ r₁ (here refl) , trans (cong (lastBegin root) v₁) (proj₁ names) , past
  where
    v = instEmit (value a) j

    v₁ : values (r₁ ++ (q , out v) ∷ r₂) ≡ values r₁ ++ v ∷ values r₂
    v₁ = values-++ r₁ ((q , out v) ∷ r₂)

    s₁ = after bstart (values R₁ ++ [ v ])

    st-R : after bstart (values (unrank rx)) ≡ after s₁ (values R₂)
    st-R = trans (cong (after bstart) (trans (cong values eqR) (trans (values-++ R₁ ((q , out v) ∷ R₂)) (sym (++-assoc (values R₁) [ v ] (values R₂))))))
      (after-++ bstart (values R₁ ++ [ v ]) (values R₂))

    kept : Kept (after bstart (values r₁ ++ [ v ])) (values r₂)
    kept = subst₂ (λ us ws → Kept (after bstart (us ++ [ v ])) ws) (sym e₁) (sym e₂)
      (kept-++ (proj₁ (through s₁ (values R₂) mk (λ z → ne (trans (cong (λ s → pending (proj₁ s)) st-R) z)))) (subst (λ s → Kept s ks) st-R kp))

    names : lastBegin root (values r₁ ++ v ∷ values r₂) ≡ j × (∀ {x} → x ∈ values r₂ → Keeps j x)
    names = Along.past-value o fin mr (values r₁) (values r₂) {[]} (trans v₁ (cong (λ zs → values r₁ ++ v ∷ zs) (sym (++-identityʳ (values r₂))))) kept

    past : ∀ {c x} → (c , out x) ∈ (r₁ ++ (q , out v) ∷ r₂) → q ≺ c → Keeps j x
    past {c} i qc with ∈-++⁻ r₁ i
    ... | inj₁ i₁          = ⊥-elim (≺-absurd {q} {c} qc (Split.run-before r₁ mr i₁))
    ... | inj₂ (here refl) = ⊥-elim (≺-absurd {q} {q} qc qc)
    ... | inj₂ (there i₂)  = proj₂ names (Split.in-val r₂ i₂)

-- THE BURST LASTS UNTIL THE SUBSCRIBE MARK: the batcher turns late there.
late-sub : ∀ {A : Set} {r : List (Pos × Ev (IE A))} → Batching.late (proj₁ (after bstart (values r))) ≡ false
         → ∀ {s n} → (s , out (instEmit (mark Marks.subscribed) n)) ∈ r → ⊥
late-sub {r = r} lf i with trans (sym (sub-seen false (values r) (Split.in-val r i))) (trans (sym (late-seen bstart (values r))) lf)
... | ()

------------------------------------------------------------------------
-- A position past every instant met

timeOf : Instant → ℕ
timeOf frame           = 0
timeOf (cascade t _ _) = t

-- Past `c`, in an instant other than `q`'s.
beyond : Pos → Pos → Pos
beyond (i ∙ _) (j ∙ _) = cascade (suc (timeOf i + timeOf j)) root last ∙ []

beyond-after : ∀ c q → c ≺ beyond c q
beyond-after (frame ∙ _)         (_ ∙ _) = tt
beyond-after (cascade t e l ∙ p) (j ∙ _) = bump (ℕ-lt (s≤s (m≤m+n t (timeOf j))))
  where
    bump : ∀ {c r s} → c ≡ lt → T (isLt (lexi (lexi c r) s))
    bump refl = tt

beyond-other : ∀ c q → instantOf (beyond c q) ≢ instantOf q
beyond-other (i ∙ _) (frame ∙ _)         ()
beyond-other (i ∙ _) (cascade t e l ∙ _) eq = <-irrefl refl (subst (t <_) (cong timeOf eq) (s≤s (m≤n+m t (timeOf i))))

-- A run met through a row has a last row, at its cursor.
cursor-row : ∀ {A} {t : EmissionSet A} {rs y e} → Run t nothing rs → (y , e) ∈ rs
           → Σ Pos λ c → Σ (Ev A) λ ec → cursor nothing rs ≡ just c × (c , ec) ∈ rs
cursor-row {rs = (k , e) ∷ xs} (_ ∷ run) _ = at (cursor-≽ xs run)
  where
    at : (Σ Pos λ c → cursor (just k) xs ≡ just c × k ≼ c) → Σ Pos λ c → Σ _ λ ec → cursor (just k) xs ≡ just c × (c , ec) ∈ (k , e) ∷ xs
    at (c , eq , _) = c , row (cursor-in (just k) xs eq)
      where
        row : (just k ≡ just c ⊎ Σ _ λ e′ → (c , e′) ∈ xs) → Σ _ λ ec → cursor (just k) xs ≡ just c × (c , ec) ∈ (k , e) ∷ xs
        row (inj₁ refl)     = e , eq , here refl
        row (inj₂ (e′ , m)) = e′ , eq , there m

------------------------------------------------------------------------
-- Past the last value, held

-- THE MARKS KEPT PAST THE LAST VALUE `q` ARE OF ITS INSTANT: a begin by
-- `Held.named`, a stop or over by `carried-name`, and no other mark
-- reaches the top (`Held.routing`).  So a run met on, holding, either
-- meets a value named for `q`'s instant, or holds a route of it open
-- (`Open`) while the reader is idle past it (`Held.idle`).
module Past {A : Set} (o : SObs [] A) (fin : FiniteInstants (plain o)) {rx q} (mxr : Met (ranked (elaborated o)) rx) (lv : lastValue valuesOf rx ≡ just q)
            (ne : pending (proj₁ (after bstart (values (unrank rx)))) ≢ [])
            {r ks} (mr : Met (elaborated o) r) (vr : values r ≡ values (unrank rx) ++ ks)
            (kp : Kept (after bstart (values (unrank rx))) ks) where
  X = elaborated o
  fu = at-func (elaborate (plain o))

  P = kept-past o fin mxr lv ne mr vr kp

  j : Pos
  j = proj₁ (proj₂ P)

  qm : (q , out (instEmit (value (proj₁ P)) j)) ∈ r
  qm = proj₁ (proj₂ (proj₂ P))

  lb : lastBegin root (values r) ≡ j
  lb = proj₁ (proj₂ (proj₂ (proj₂ P)))

  keeps : ∀ {c x} → (c , out x) ∈ r → q ≺ c → Keeps j x
  keeps = proj₂ (proj₂ (proj₂ (proj₂ P)))

  xq : X q (out (instEmit (value (proj₁ P)) j))
  xq = row-of o mr qm

  jq : j ≡ nameOf q
  jq = carried-name o fin xq c-value

  inst : ∀ {c} → j ≡ nameOf c → instantOf c ≡ instantOf q
  inst {c} jc = name-inst {c} {q} (trans (sym jc) jq)

  -- A mark kept past `q` is of `q`'s instant.
  kept-inst : ∀ {c x} → (c , out x) ∈ r → q ≺ c → instantOf c ≡ instantOf q
  kept-inst {c} cm qc = go (keeps cm qc) (row-of o mr cm)
    where
      go : ∀ {x} → Keeps j x → X c (out x) → instantOf c ≡ instantOf q
      go k-begin xc = inst {c} (Held.named (held o fin) xc)
      go k-stop      xc = inst {c} (carried-name o fin xc c-stop)
      go k-over      xc = inst {c} (carried-name o fin xc c-over)
      go (k-lane nr) xc = ⊥-elim (nr (Held.routing (held o fin) xc))

  -- Neither the subscribe mark nor the completion is kept past `q`.
  unkept : ∀ {c m n} → (c , out (instEmit (mark m) n)) ∈ r → q ≺ c → (m ≡ Marks.subscribed ⊎ m ≡ completed) → ⊥
  unkept cm qc (inj₁ refl) = sub′ (keeps cm qc)
    where
      sub′ : ∀ {n} → Keeps j (instEmit (mark Marks.subscribed) n) → ⊥
      sub′ (k-lane nr) = nr r-subscribed
  unkept cm qc (inj₂ refl) = done′ (keeps cm qc)
    where
      done′ : ∀ {n} → Keeps j (instEmit (mark completed) n) → ⊥
      done′ (k-lane nr) = nr r-completed

  -- Nothing met ends: the completion before the end would lie past `q`.
  no-end : ∀ {c} → (c , end) ∈ r → ⊥
  no-end {c} cm = at (done-before-end o fin (row-of o mr cm))
    where
      at : (Σ Pos λ d → Σ Pos λ n → X d (out (instEmit (mark completed) n)) × d ≺ c) → ⊥
      at (d , n , xd , dc) = unkept (run-has fu mr xd tt tt (≺→≼ {d} {c} dc) cm) (done-last o fin xq xd) (inj₂ refl)

  -- The count holds `q`'s name.
  cnt-name : proj₁ (cnt r) ≡ nameOf q
  cnt-name = trans (sym (count-name r₀ (values r))) (trans lb jq)

  held-r : pending (proj₁ (after bstart (values r))) ≢ []
  held-r = subst (λ ws → pending (proj₁ (after bstart ws)) ≢ []) (sym vr)
             (subst (λ s → pending (proj₁ s) ≢ []) (sym (after-++ bstart (values (unrank rx)) ks))
               (kept-pending (after bstart (values (unrank rx))) kp ne))

  Late : Bool → Set
  Late b = Batching.late (proj₁ (after bstart (values r))) ≡ b

  -- Past the burst, a route is open.
  routed : Late true → proj₂ (cnt r) ≢ 0
  routed lte z = zero≢suc (trans (sym z) (cong proj₂ (proj₂ (Open.held-open o fin mr held-r lte))))
    where
      zero≢suc : ∀ {n} → 0 ≢ suc n
      zero≢suc ()

  -- Idle past the run, the count's name is the next row's.
  idle-at : ∀ {w} → Few X w → After (cursor nothing r) w → (∀ {y e} → X y e → Visible e → After (cursor nothing r) y → w ≼ y)
          → Late true → instantOf w ≡ instantOf q
  idle-at {w} F aw all lte = [ (λ z → ⊥-elim (routed lte z)) , (λ e → name-inst {w} {q} (trans (sym e) cnt-name)) ]′ (Held.idle (held o fin) mr no-end F aw all)

  -- In the burst, `q` is the frame's.
  q-frame : Late false → instantOf q ≡ frame
  q-frame lf = dec (instantOf q ≟ⁱ frame)
    where
      dec : Dec (instantOf q ≡ frame) → instantOf q ≡ frame
      dec (yes fr) = fr
      dec (no nf)  = at (sub-before o fin xq (λ ()) nf)
        where
          at : (Σ Pos λ s → Σ Pos λ m → X s (out (instEmit (mark Marks.subscribed) m)) × s ≺ q) → instantOf q ≡ frame
          at (s , m , xs , sq) = ⊥-elim (late-sub lf (run-has fu mr xs tt tt (≺→≼ {s} {q} sq) qm))

  -- In the burst, a row of `q`'s instant past `q` is left unmet.
  closer : Late false → ∀ {b} → Async b → Few X b → Σ Pos λ s → Σ _ λ e → X s e × Visible e × q ≺ s × instantOf s ≡ instantOf q × ((s , e) ∈ r → ⊥)
  closer lf as F = at (frame-closes o fin xq (q-frame lf) as F)
    where
      at : (Σ Pos λ s → Σ Marks.Mark λ m → Σ Pos λ n → X s (out (instEmit (mark m) n))
             × (m ≡ Marks.subscribed ⊎ m ≡ completed) × q ≺ s × instantOf s ≡ frame)
         → Σ Pos λ s → Σ _ λ e → X s e × Visible e × q ≺ s × instantOf s ≡ instantOf q × ((s , e) ∈ r → ⊥)
      at (s , m , n , xs , mk , qs , sf) = s , _ , xs , tt , qs , trans sf (sym (q-frame lf)) , λ sm → unkept sm qs mk

  -- A value met next is of another instant, so `Left` leaves it nothing.
  value-next : ∀ {y a′ jy r₂} → Met X (r ++ (y , out (instEmit (value a′) jy)) ∷ r₂) → Left valuesOf X q → ⊥
  value-next {y} {a′} {jy} {r₂} m left = one≢[] (left xy (Split.run-before r m qm) (inst {y} (trans (sym (trans st lb)) (carried-name o fin xy c-value))))
    where
      xy : X y (out (instEmit (value a′) jy))
      xy = row-of o m (∈-++⁺ʳ r (here refl))
      st : jy ≡ lastBegin root (values r)
      st = stamps-at root (values r) (subst (Stamps root) (values-++ r ((y , out (instEmit (value a′) jy)) ∷ r₂)) (stamps-of o m))

  -- At the cursor `c`.
  module At (c : Pos) (ec : Ev (IE A)) (ceq : cursor nothing r ≡ just c) (cm : (c , ec) ∈ r) where
    c-inst : q ≺ c → instantOf c ≡ instantOf q
    c-inst qc = row ec cm (proj₂ (run-row mr cm))
      where
        row : ∀ ec → (c , ec) ∈ r → Visible ec → instantOf c ≡ instantOf q
        row (out x) m _ = kept-inst m qc
        row end     m _ = ⊥-elim (no-end m)
        row skip    _ ()
        row (pin _) _ ()

    -- Up to the cursor, past `q`, the instant is `q`'s.
    upto : ∀ {k} → q ≺ k → k ≼ c → instantOf k ≡ instantOf q
    upto {k} qk kc = [ (λ k<c → between {q} {k} {c} (from≺ q k qk) (from≺ k c k<c) (sym (c-inst (≺-trans {q} {k} {c} qk k<c))))
                     , (λ { refl → c-inst qk }) ]′ (≼-split {k} {c} kc)

    met : ∀ {s e} → X s e → Visible e → s ≼ c → (s , e) ∈ r
    met xs vs sc = run-has fu mr xs vs tt sc cm

    aft : ∀ {s} → c ≺ s → After (cursor nothing r) s
    aft {s} cs = subst (λ z → After z s) (sym ceq) cs

    -- However the run left `q`'s instant, it is no longer held.
    gone : Gone o q r → ⊥
    gone (moved {k} xk F qk (inj₂ refl) cov) = at (done-before-end o fin xk)
      where
        at : (Σ Pos λ d → Σ Pos λ n → X d (out (instEmit (mark completed) n)) × d ≺ k) → ⊥
        at (d , n , xd , dk) = unkept (met xd tt (λ cd → cov xd tt (≺→≼ {d} {k} dk) (aft cd))) (done-last o fin xq xd) (inj₂ refl)
    gone (moved {k} xk F qk (inj₁ nk) cov) = past (T? (c <ᵖ k))
      where
        past : Dec (c ≺ k) → ⊥
        past (no kc)  = nk (upto qk kc)
        past (yes ck) = late (Batching.late (proj₁ (after bstart (values r)))) refl
          where
            late : ∀ b → Late b → ⊥
            late true  lte = nk (idle-at F (aft ck) (λ {y} xy vy ay yk → cov xy vy (≺→≼ {y} {k} yk) ay) lte)
            late false lf = hold′ (closer lf (λ kf → nk (trans kf (sym (q-frame lf)))) F)
              where
                hold′ : (Σ Pos λ s → Σ _ λ e → X s e × Visible e × q ≺ s × instantOf s ≡ instantOf q × ((s , e) ∈ r → ⊥)) → ⊥
                hold′ (s , e , xs , vs , qs , sq , nmd) = sides (T? (c <ᵖ s)) (T? (k <ᵖ s))
                  where
                    sides : Dec (c ≺ s) → Dec (k ≺ s) → ⊥
                    sides (no sc)  _         = nmd (met xs vs sc)
                    sides (yes cs) (yes ks′) = nk (between {q} {k} {s} (from≺ q k qk) (from≺ k s ks′) (sym sq))
                    sides (yes cs) (no sk)   = cov xs vs sk (aft cs)
    gone (dry dr few) = late (Batching.late (proj₁ (after bstart (values r)))) refl
      where
        late : ∀ b → Late b → ⊥
        late true  lte = beyond-other c q (idle-at (few {beyond c q}) (aft (beyond-after c q)) (λ xy vy ay → ⊥-elim (dr xy vy ay)) lte)
        late false lf = hold′ (closer lf (λ bf → beyond-other c q (trans bf (sym (q-frame lf)))) (few {beyond c q}))
          where
            hold′ : (Σ Pos λ s → Σ _ λ e → X s e × Visible e × q ≺ s × instantOf s ≡ instantOf q × ((s , e) ∈ r → ⊥)) → ⊥
            hold′ (s , e , xs , vs , qs , sq , nmd) = nmd (met xs vs (λ cs → dr xs vs (aft cs)))

-- A HELD BATCH IS RELEASED BEFORE THE RUN LEAVES ITS INSTANT, by marks
-- only.  Walked past the last value, the batcher releases at a mark, or
-- is stuck at a value (named for the held instant, which `Left` leaves
-- nothing) or at the run's end (idle past the held instant, `Past.gone`).
release-on : ∀ {A : Set} (o : SObs [] A) (fin : FiniteInstants (plain o)) {rx q ext} → Met (ranked (elaborated o)) rx → lastValue valuesOf rx ≡ just q
           → Left valuesOf (elaborated o) q → Met (elaborated o) (unrank rx ++ ext) → Gone o q (unrank rx ++ ext)
           → pending (proj₁ (after bstart (values (unrank rx)))) ≢ []
           → Σ _ λ e₁ → Σ _ λ e₂ → ext ≡ e₁ ++ e₂ × Releases (after bstart (values (unrank rx))) (values e₁)
release-on {A} o {rx} {q} {ext} mxr lv left mx′ g ne = at (walk s₀ (values ext))
  where
    X = elaborated o
    R = unrank rx
    s₀ = after bstart (values R)

    at : (Σ _ λ v₁ → Σ _ λ v₂ → values ext ≡ v₁ ++ v₂ × Releases s₀ v₁) ⊎ Stuck s₀ (values ext)
       → Σ _ λ e₁ → Σ _ λ e₂ → ext ≡ e₁ ++ e₂ × Releases s₀ (values e₁)
    at (inj₁ (v₁ , v₂ , ev , rl)) = cut (split-at ext v₁ v₂ ev)
      where
        cut : (Σ _ λ e₁ → Σ _ λ e₂ → ext ≡ e₁ ++ e₂ × values e₁ ≡ v₁ × values e₂ ≡ v₂)
            → Σ _ λ e₁ → Σ _ λ e₂ → ext ≡ e₁ ++ e₂ × Releases s₀ (values e₁)
        cut (e₁ , e₂ , eq , ev₁ , _) = e₁ , e₂ , eq , subst (Releases s₀) (sym ev₁) rl
    at (inj₂ (ks , _ , ev , kp , inj₁ refl)) = ⊥-elim (ends (cursor-row mx′ qm))
      where
        vr : values (R ++ ext) ≡ values R ++ ks
        vr = trans (values-++ R ext) (cong (values R ++_) (trans ev (++-identityʳ ks)))
        open Past o fin mxr lv ne mx′ vr kp using (qm; module At)
        ends : (Σ Pos λ c → Σ _ λ ec → cursor nothing (R ++ ext) ≡ just c × (c , ec) ∈ R ++ ext) → ⊥
        ends (c , ec , ceq , cm) = At.gone c ec ceq cm g
    at (inj₂ (ks , _ , ev , kp , inj₂ (a′ , jy , rest′ , refl))) = ⊥-elim (val (Split.split (R ++ ext) (values R ++ ks) (instEmit (value a′) jy) rest′ ve))
      where
        ve : values (R ++ ext) ≡ (values R ++ ks) ++ instEmit (value a′) jy ∷ rest′
        ve = trans (values-++ R ext) (trans (cong (values R ++_) ev) (sym (++-assoc (values R) ks _)))
        val : (Σ _ λ r₁ → Σ _ λ r₂ → Σ Pos λ y → R ++ ext ≡ r₁ ++ (y , out (instEmit (value a′) jy)) ∷ r₂
                × values r₁ ≡ values R ++ ks × values r₂ ≡ rest′) → ⊥
        val (r₁ , r₂ , y , eq , v₁ , _) =
          Past.value-next o fin mxr lv ne (run-prefix r₁ (subst (Met X) eq mx′)) v₁ kp (subst (Met X) eq mx′) left

-- A CLOSED INSTANT IS RELEASED: met on, the run reaches a mark releasing
-- what is held, with no value before it.
releases : ∀ {A : Set} (o : SObs [] A) (fin : FiniteInstants (plain o)) {rx} → Met (ranked (elaborated o)) rx → Closes valuesOf (elaborated o) rx true
         → pending (proj₁ (after bstart (values (unrank rx)))) ≢ []
         → Σ _ λ ext → Met (elaborated o) (unrank rx ++ ext) × Releases (after bstart (values (unrank rx))) (values ext)
releases {A} o {rx} mxr cl ne = go (lastValue valuesOf rx) refl cl
  where
    X = elaborated o
    mx = proj₂ (ranks-x o) mxr
    open Reached (⟦ elaborate (plain o) ⟧ []ᴬ) root (inv-⟦⟧ (elaborate (plain o)) []ᴬ (λ ()) root (tt , λ ())) using (seen)

    leave : ∀ {q} → Σ (IE A) (λ x → X q (out x)) → Exits X q → Σ _ λ ext → Met X (unrank rx ++ ext) × Gone o q (unrank rx ++ ext)
    leave _ (inj₁ (k , e , ((xk , pk) , fk) , qk , ne′)) with pass o mx ((xk , pk) , fk)
    ... | ext , mx′ , cv = ext , mx′ , moved xk fk qk ne′ cv
    leave {q} (_ , xq) (inj₂ (ks , h)) with pass< o mx (few-past (proj₂ (seen xq tt)) (λ xy qy → proj₁ (h xy qy)) {maxᵖ q ks ⊕ [ ix 0 ]})
    ... | ext , mx′ , cv = ext , mx′ , dry (λ {k} xk vi ak →
      cv xk vi (≼-≺-≺ {k} {maxᵖ q ks} {maxᵖ q ks ⊕ [ ix 0 ]} (below k xk) (≺-ext (maxᵖ q ks) {ix 0} [])) ak)
      (few-past (proj₂ (seen xq tt)) (λ xy qy → proj₁ (h xy qy)))
      where
        below : ∀ k {e} → X k e → k ≼ maxᵖ q ks
        below k xk with T? (q <ᵖ k)
        ... | yes qk = max-∈ q ks (proj₁ (h xk qk))
        ... | no kq  = ≼-trans {k} {q} {maxᵖ q ks} kq (max-≽ q ks)

    go : ∀ v → lastValue valuesOf rx ≡ v → Over valuesOf X v
       → Σ _ λ ext → Met X (unrank rx ++ ext) × Releases (after bstart (values (unrank rx))) (values ext)
    go nothing  lv _ = ⊥-elim (ne (none-held rx lv))
    go (just q) lv (left , ex) with leave (last-row o mxr lv) ex
    ... | ext , mx′ , g with release-on o fin mxr lv left mx′ g ne
    ...   | e₁ , e₂ , refl , r = e₁ , run-prefix (unrank rx ++ e₁) (subst (Met X) (sym (++-assoc (unrank rx) e₁ e₂)) mx′) , r

-- Closed or not, what is held is released along some extension.
Flushes : ∀ {A : Set} (o : SObs [] A) → List (Pos × Ev (IE A)) → Bool → Set
Flushes o rx false = ⊤
Flushes o rx true  = Σ _ λ ext → Met (elaborated o) (rx ++ ext)
                   × Prefix _≡_ (pending (proj₁ (after bstart (values rx)))) (stamped (released (after bstart (values rx)) (values ext)))

closes-flush : ∀ {A : Set} (o : SObs [] A) (fin : FiniteInstants (plain o)) {rx} → Met (ranked (elaborated o)) rx → Closes valuesOf (elaborated o) rx true
             → Flushes o (unrank rx) true
closes-flush o fin {rx} mx cl with pending-one (proj₁ (after bstart (values (unrank rx))))
... | inj₁ e = [] , subst (Met (elaborated o)) (sym (++-identityʳ (unrank rx))) (proj₂ (ranks-x o) mx) , subst (λ P → Prefix _≡_ P _) (sym e) Prefix.[]
... | inj₂ (g , e) with releases o fin mx cl (λ e′ → one≢[] (trans (sym e) e′))
...   | ext , mx′ , r = ext , mx′ , released-pending _ r (λ e′ → one≢[] (trans (sym e) e′))

------------------------------------------------------------------------
-- The batch's instant

-- A BATCH LEAVES IN ITS OWN INSTANT: released when its instant is over,
-- it leaves within it, an instant holding a value of its name.
--
-- Where the batcher released it, holding, it named the batch for its last
-- begin, as it did a value it held (`Along`).  A stop, over or
-- completion releasing it is named so too (`carried-name`); the subscribe
-- mark releases the frame's; and a begin releases it only where the
-- reader, idle before the begin, finds the count named for it
-- (`Held.idle`).
Sent : ∀ {A : Set} (o : SObs [] A) → Pos → Pos → Set
Sent {A} o q p =
  Σ (List (Pos × Ev (IE A))) λ rx → Σ Pos λ k → Σ Marks.Mark λ m → Σ Pos λ n →
    Met (elaborated o) (rx ++ [ (k , out (instEmit (mark m) n)) ]) × instantOf k ≡ instantOf q
    × proj₂ (bstep (after bstart (values rx)) (instEmit (mark m) n)) ≢ []
    × p ≡ lastBegin root (values rx) × (∀ {c} → (c , end) ∈ rx → ⊥)
    × Σ Pos λ q′ → Σ A λ a → (q′ , out (instEmit (value a) p)) ∈ rx

private
  after-foldl : ∀ {A : Set} (s : Step A) xs → L.foldl bstep s xs ≡ after s xs
  after-foldl s []       = refl
  after-foldl s (x ∷ xs) = after-foldl (bstep s x) xs

  -- What is held goes out named for it.
  of-held : ∀ {A : Set} {vs : List A} {p} (P : List (Pos × List A)) → instEmit (value vs) p ∈ asEmits P → (p , vs) ∈ P
  of-held (_ ∷ P) (here refl) = here refl
  of-held (_ ∷ P) (there i)   = there (of-held P i)

  held-name : ∀ {A : Set} {vs : List A} {p} (b : Batching A Pos) → (p , vs) ∈ pending b → p ≡ Batching.at b × pending b ≢ []
  held-name b i with Batching.held b
  held-name b (here refl) | _ ∷ _ = refl , λ ()

  ∈-≢ : ∀ {X : Set} {x : X} {xs} → x ∈ xs → xs ≢ []
  ∈-≢ (here _)  ()
  ∈-≢ (there _) ()

  -- What a mark's step sends was held.
  sent-held : ∀ {A : Set} {vs : List A} {p} (s : Step A) m n → instEmit (value vs) p ∈ proj₂ (bstep s (instEmit (mark m) n))
            → p ≡ Batching.at (proj₁ s) × pending (proj₁ s) ≢ []
  sent-held {vs = vs} {p} (b , _) m n i with mark-step (Batching.late b) m n b
  ... | inj₁ (z , _) = ⊥-elim (∈-≢ i z)
  ... | inj₂ (z , _) = held-name b (of-held (pending b) (subst (instEmit (value vs) p ∈_) z i))

-- A run holding anything met a value of its last begin's name.
holding-met : ∀ {A : Set} (o : SObs [] A) (fin : FiniteInstants (plain o)) {rx} → Met (elaborated o) rx → pending (proj₁ (after bstart (values rx))) ≢ []
            → Σ Pos λ q′ → Σ A λ a → (q′ , out (instEmit (value a) (lastBegin root (values rx)))) ∈ rx
holding-met {A} o {rx} mrx ne = from-last (last-val (values rx))
  where
    from-last : (Marked (values rx) ⊎ Σ (List (IE A)) λ xs → Σ A λ a → Σ Pos λ j → Σ (List (IE A)) λ ms → values rx ≡ xs ++ instEmit (value a) j ∷ ms × Marked ms)
              → Σ Pos λ q′ → Σ A λ a → (q′ , out (instEmit (value a) (lastBegin root (values rx)))) ∈ rx
    from-last (inj₁ none) = ⊥-elim (ne (stays-empty bstart (values rx) refl none))
    from-last (inj₂ (xs , a , j , ms , e′ , mk′)) = proj₁ hit , a , subst (λ u → (proj₁ hit , out (instEmit (value a) u)) ∈ rx) (sym named-j) (proj₂ hit)
      where
        v = instEmit (value a) j

        hit : Σ Pos λ q′ → (q′ , out v) ∈ rx
        hit = Split.val-in rx (subst (v ∈_) (sym e′) (∈-++⁺ʳ xs (here refl)))

        st-v : after bstart (values rx) ≡ after (after bstart (xs ++ [ v ])) ms
        st-v = trans (cong (after bstart) (trans e′ (sym (++-assoc xs [ v ] ms)))) (after-++ bstart (xs ++ [ v ]) ms)

        kp : Kept (after bstart (xs ++ [ v ])) ms
        kp = proj₁ (through (after bstart (xs ++ [ v ])) ms mk′ (λ z → ne (trans (cong (λ s → pending (proj₁ s)) st-v) z)))

        named-j : lastBegin root (values rx) ≡ j
        named-j = trans (cong (lastBegin root) e′)
          (proj₁ (Along.past-value o fin mrx xs ms {[]} (trans e′ (cong (λ us → xs ++ v ∷ us) (sym (++-identityʳ ms)))) kp))

batch-release : ∀ {A : Set} (o : SObs [] A) (fin : FiniteInstants (plain o)) {q vs p} → batched o q (out (instEmit (value vs) p)) → Sent o q p
batch-release {A} o {q} {vs} {p} y = of-row (EachRows.home-val proj₂ (scan bstep bstart (elaborate (plain o))) y)
  where
    at-mark : ∀ {k rx} w → instantOf k ≡ instantOf q → Met (elaborated o) (rx ++ [ (k , out w) ]) → (∀ {c} → (c , end) ∈ rx → ⊥)
            → instEmit (value vs) p ∈ proj₂ (bstep (after bstart (values rx)) w) → Sent o q p
    at-mark (instEmit (value _) _) _ _ _ ()
    at-mark {k} {rx} (instEmit (mark m) n) ik mx noend i =
      rx , k , m , n , mx , ik , ∈-≢ i , p-last , noend ,
      subst (λ u → Σ Pos λ q′ → Σ A λ a → (q′ , out (instEmit (value a) u)) ∈ rx) (sym p-last) (holding-met o fin mrx (proj₂ hd))
      where
        hd : p ≡ Batching.at (proj₁ (after bstart (values rx))) × pending (proj₁ (after bstart (values rx))) ≢ []
        hd = sent-held (after bstart (values rx)) m n i

        mrx : Met (elaborated o) rx
        mrx = run-prefix rx mx

        p-last : p ≡ lastBegin root (values rx)
        p-last = trans (proj₁ hd) (Along.at-name o fin mrx (values rx) (sym (++-identityʳ (values rx))))

    of-step : ∀ {k st} → instantOf k ≡ instantOf q → instEmit (value vs) p ∈ proj₂ st
            → (Σ (List (Pos × Ev (IE A))) λ rx → Σ (IE A) λ w → Met (elaborated o) (rx ++ [ (k , out w) ])
                × st ≡ bstep (L.foldl bstep bstart (values rx)) w × (∀ {c} → (c , end) ∈ rx → ⊥))
            → Sent o q p
    of-step {k} ik bm (rx , w , mx , e , noend) =
      at-mark {k} {rx} w ik mx noend (subst (λ u → instEmit (value vs) p ∈ proj₂ u) (trans e (cong (λ s → bstep s w) (after-foldl bstart (values rx)))) bm)

    of-row : (Σ Pos λ k → Σ (Step A) λ st → rows-at (scan bstep bstart (elaborate (plain o))) k (out st)
               × instEmit (value vs) p ∈ proj₂ st × Σ Path λ zs → q ≡ k ⊕ zs)
           → Sent o q p
    of-row (k , st , ys , bm , (zs , eqk)) =
      of-step {k} {st} (trans (sym (instant-⊕ k zs)) (cong instantOf (sym eqk))) bm (scan-met bstep bstart (elaborate (plain o)) ys)

batch-home : ∀ {A} (o : SObs [] A) (fin : FiniteInstants (plain o)) {q vs p} → batched o q (out (instEmit (value vs) p))
           → Σ Pos λ q′ → Σ A λ v → elaborated o q′ (out (instEmit (value v) p)) × instantOf q′ ≡ instantOf q
batch-home {A} o {q} {vs} {p} xb = from-sent (batch-release o fin xb)
  where
    X = elaborated o
    fu = at-func (elaborate (plain o))

    from-sent : Sent o q p → Σ Pos λ q′ → Σ A λ v → X q′ (out (instEmit (value v) p)) × instantOf q′ ≡ instantOf q
    from-sent (rx , k , m , n , mk , kq , rel , pl , noend , q′ , a , q′m) =
      q′ , a , xq′ , trans (home (Held.routing (held o fin) xk) mk xk rel nk) kq
      where
        s = after bstart (values rx)

        mrx : Met X rx
        mrx = run-prefix rx mk

        xk : X k (out (instEmit (mark m) n))
        xk = row-of o mk (∈-++⁺ʳ rx (here refl))

        xq′ : X q′ (out (instEmit (value a) p))
        xq′ = row-of o mrx q′m

        q′k : q′ ≺ k
        q′k = Split.run-before rx mk q′m

        nk : NameOk (lastBegin root (values rx)) (instEmit {A = A} (mark m) n)
        nk = stamps-at root (values rx) (subst (Stamps root) (values-++ rx [ (k , out (instEmit (mark m) n)) ]) (stamps-of o mk))

        -- Named for the batch, `k` lies in the instant of its value.
        named-k : nameOf k ≡ p → instantOf q′ ≡ instantOf k
        named-k e = name-inst {q′} {k} (trans (sym (carried-name o fin xq′ c-value)) (sym e))

        -- A value before the subscribe mark is the frame's.
        q′-frame : ∀ {n′} → X k (out (instEmit (mark Marks.subscribed) n′)) → instantOf q′ ≡ frame
        q′-frame {n′} xs = dec (instantOf q′ ≟ⁱ frame)
          where
            dec : Dec (instantOf q′ ≡ frame) → instantOf q′ ≡ frame
            dec (yes fr) = fr
            dec (no nf)  = ⊥-elim (sub (sub-before o fin xq′ (λ ()) nf))
              where
                sub : (Σ Pos λ s₁ → Σ Pos λ m₁ → X s₁ (out (instEmit (mark Marks.subscribed) m₁)) × s₁ ≺ q′) → ⊥
                sub (s₁ , m₁ , x₁ , sq) = ≺-absurd {k} {q′} (subst (_≺ q′) (sub-one o fin x₁ xs) sq) q′k

        home : ∀ {m n} → Routing m → Met X (rx ++ [ (k , out (instEmit (mark m) n)) ]) → X k (out (instEmit (mark m) n)) → proj₂ (bstep s (instEmit (mark m) n)) ≢ []
             → NameOk (lastBegin root (values rx)) (instEmit {A = A} (mark m) n) → instantOf q′ ≡ instantOf k
        home r-stop       _ xk′ _ e = named-k (trans (sym (carried-name o fin xk′ c-stop)) (trans e (sym pl)))
        home r-over       _ xk′ _ e = named-k (trans (sym (carried-name o fin xk′ c-over)) (trans e (sym pl)))
        home r-completed  _ xk′ _ e = named-k (trans (sym (carried-name o fin xk′ c-done)) (trans e (sym pl)))
        home r-subscribed _ xk′ _ _ = trans (q′-frame xk′) (sym (sub-frame o fin xk′))
        home {n = n′} r-begin mk′ xk′ rl _ = lat (Batching.late (proj₁ s)) refl
          where
            lat : ∀ l → Batching.late (proj₁ s) ≡ l → instantOf q′ ≡ instantOf k
            lat false lf = ⊥-elim (sub (sub-first o fin xk′))
              where
                sub : (Σ Pos λ s₁ → Σ Pos λ m₁ → X s₁ (out (instEmit (mark Marks.subscribed) m₁)) × s₁ ≺ k) → ⊥
                sub (s₁ , m₁ , x₁ , sk) with ∈-++⁻ rx (run-has fu mk x₁ tt tt (≺→≼ {s₁} {k} sk) (∈-++⁺ʳ rx (here refl)))
                ... | inj₁ sm         = late-sub lf sm
                ... | inj₂ (here e)   = ≺-absurd {k} {k} kk kk
                  where
                    kk : k ≺ k
                    kk = subst (_≺ k) (cong proj₁ e) sk
                ... | inj₂ (there ())
            lat true lte = idle (run-tail rx mk′)
              where
                pend : pending (proj₁ s) ≢ []
                pend pe = [ (λ z → rl (proj₁ z)) , (λ e → rl (trans (proj₁ e) (cong asEmits pe))) ]′
                            (mark-step (Batching.late (proj₁ s)) Marks.begin n′ (proj₁ s))

                zero≢suc : ∀ {j} → 0 ≢ suc j
                zero≢suc ()

                idle : Run X (cursor nothing rx) [ (k , out (instEmit (mark Marks.begin) n′)) ] → instantOf q′ ≡ instantOf k
                idle ((((_ , _) , F) , _ , aft , lst) ∷ []) =
                  [ (λ z → ⊥-elim (zero≢suc (trans (sym z) (cong proj₂ (proj₂ (Open.held-open o fin mrx pend lte))))))
                  , (λ e → named-k (trans (sym e) (trans (sym (count-name r₀ (values rx))) (sym pl)))) ]′
                  (Held.idle (held o fin) mrx noend F aft lst)


-- THE BATCHER KEEPS THE INSTANTS: every row of it lies in an instant a
-- row of its source does, and every row of its source with few before it
-- in one of its own.
batch-instant : ∀ {A} (o : SObs [] A) {k e} → batched o k e
              → Σ Pos λ k′ → Σ (Ev (IE A)) λ e′ → elaborated o k′ e′ × instantOf k′ ≡ instantOf k
batch-instant o y with EachRows.home proj₂ (scan bstep bstart (elaborate (plain o))) y
... | q , _ , x , zs , refl = q , _ , proj₂ (scan-src bstep bstart (elaborate (plain o)) x) , sym (instant-⊕ q zs)

elab-instant : ∀ {A} (o : SObs [] A) {k e} → elaborated o k e → Few (elaborated o) k
             → Σ Pos λ k′ → Σ (Ev (IE (List A))) λ e′ → batched o k′ e′ × instantOf k′ ≡ instantOf k
elab-instant o {k} x F with EachRows.own proj₂ (scan bstep bstart (elaborate (plain o)))
  (proj₂ (scan-has bstep bstart (elaborate (plain o)) x)) (scan-few bstep bstart (elaborate (plain o)) F)
... | k′ , e′ , y , zs , refl = k′ , e′ , y , instant-⊕ k zs

-- The batch's rank is its home row's.
rank-home : ∀ {A} (o : SObs [] A) {q p n} → Rank (batched o) q n
          → (Σ Pos λ q′ → Σ A λ v → elaborated o q′ (out (instEmit (value v) p)) × instantOf q′ ≡ instantOf q)
          → Carries (elaborated o) p n
rank-home o rk (q′ , v , x , same) =
  q′ , v , seen-ranked (seen x tt)
    (subst (Rank (elaborated o) q′)
      (sym (before-rank (carry-before (λ {k} {e} y _ → batch-instant o {k} {e} y) (sym same)) (carry-before (λ {k} {e} y kq → elab-instant o {k} {e} y (few-below kq)) same) rk (proj₂ R))) (proj₂ R))
  where
    open Reached (⟦ elaborate (plain o) ⟧ []ᴬ) root (inv-⟦⟧ (elaborate (plain o)) []ᴬ (λ ()) root (tt , λ ())) using (seen)
    F = enter-few (⟦ elaborate (plain o) ⟧ []ᴬ) root x tt
    R = rank-of (listed (elaborate (plain o)) F)
    few-below : ∀ {k} → k ≺ q′ → Few (elaborated o) k
    few-below {k} kq = proj₁ F , λ {y} z yk → proj₂ F z (≺-trans {y} {k} {q′} yk kq)

-- So a batch leaves at the rank its values carry: the rows before it
-- lie in the instants the rows before them do.
batch-rank : ∀ {A} (o : SObs [] A) (fin : FiniteInstants (plain o)) {p n} → Carries (batched o) p n → Carries (elaborated o) p n
batch-rank o fin (q , vs , ((rb , rk) , _) , _) = rank-home o rk (batch-home o fin rb)

------------------------------------------------------------------------
-- The batcher batches as the spec groups

-- The batches, by name: what the batcher has released is the spec's
-- grouping of the run's values by name, the last group once nothing is held.
byName : ∀ {A : Set} → Bool → List (Pos × Ev (IE A)) → List (Pos × List A)
byName ov rx = closed ov (batchSimultaneousᴰ (stamped (values rx)))

-- A ranked run's values, relabelled along a map of what carries them.
carried-map : ∀ {X Y : Set} {t : EmissionSet (Marks.InstEmit Pos X)} {t′ : EmissionSet (Marks.InstEmit Pos Y)} {c rs} → (∀ {p n} → Carries t p n → Carries t′ p n)
            → Run (ranked t) c rs → Pointwise.Pointwise (Relabel.Lab _≟ᵖ_ _≟_ (Carries t′)) (stamped (values (unrank rs))) (stampedᴮ rs)
carried-map {t = t} {t′} g run = Pointwise.map rk (carried-rel run)
  where
    rk : ∀ {x y} → Relabel.Lab _≟ᵖ_ _≟_ (Carries t) x y → Relabel.Lab _≟ᵖ_ _≟_ (Carries t′) x y
    rk (c , e) = g c , e

batches : ∀ {A : Set} (o : SObs [] A) (fin : FiniteInstants (plain o)) → Batches (batched o) (elaborated o)
batches o fin = early , late
  where
    S = scan bstep bstart (elaborate (plain o))
    X = elaborated o
    B = batched o
    open Relabel _≟ᵖ_ _≟_ (Carries X) using (Lab; group-rel; prefix-rel)

    -- Names to ranks: the batches carry the ranks of the values they release.
    bs-rel : ∀ {rs} → Met (ranked B) rs → Pointwise.Pointwise Lab (stamped (values (unrank rs))) (stampedᴮ rs)
    bs-rel = carried-map (batch-rank o fin)

    groups : ∀ ov {rx} → Met (ranked X) rx → Pointwise.Pointwise Lab (byName ov (unrank rx)) (grouped ov (stampedᴮ rx))
    groups ov mx = closed-rel ov (group-rel (name-rank o fin) (rank-name o fin) (carried-rel {t = X} mx))

    opaque
      early₀ : ∀ {rs} → Met B rs → Σ _ λ rx → Met X rx
             × ((pending (proj₁ (after bstart (values rx))) ≡ [] × Prefix _≡_ (stamped (values rs)) (byName true rx))
               ⊎ Prefix _≡_ (stamped (values rs)) (byName false rx))
      early₀ {rs} mb =
        let sc , ms , pre , ok = each-out proj₂ S mb
            rx , mx , eqs , ok′ = scan-out bstep bstart (elaborate (plain o)) ms
            out⊑ = stamped-prefix (prefix-trans pre (prefix-≡ (cong (concatMap proj₂) eqs)))
            run = grouped-run bstart (values rx) (good-run o fin mx)
        in rx , mx , [ (λ e → inj₁ (e ,
                         prefix-trans out⊑ (prefix-≡ (trans (sym (++-identityʳ _)) (trans (cong (stamped (released bstart (values rx)) ++_) (sym e)) run)))))
                     , (λ { (g , e) → inj₂
                         (prefix-trans out⊑ (prefix-≡ (sym (trans (cong (closed false) (sym (trans (cong (stamped (released bstart (values rx)) ++_) (sym e)) run)))
                                                                  (closed-snoc (stamped (released bstart (values rx))) g))))) }) ]′
                     (pending-one (proj₁ (after bstart (values rx))))

    early : ∀ {rs} → Met (ranked B) rs → Σ _ λ rx → Σ Bool λ ov → Met (ranked X) rx × Settles valuesOf X rx ov
          × Prefix _≡_ (stampedᴮ rs) (grouped ov (stampedᴮ rx))
    early {rs} mbr = let rx₀ , mx , c = early₀ (proj₂ (ranks-b o) mbr) in to-ranks (proj₁ (ranks-x o) mx) c
      where
        -- What the batcher released, against the names met in `rx`.
        Released : List (Pos × Ev (IE _)) → Set
        Released rx = (pending (proj₁ (after bstart (values rx))) ≡ [] × Prefix _≡_ (stamped (values (unrank rs))) (byName true rx))
                    ⊎ Prefix _≡_ (stamped (values (unrank rs))) (byName false rx)

        Early : Set
        Early = Σ _ λ rx → Σ Bool λ ov → Met (ranked X) rx × Settles valuesOf X rx ov × Prefix _≡_ (stampedᴮ rs) (grouped ov (stampedᴮ rx))

        by : ∀ {rx} → Met (ranked X) rx → Released (unrank rx) → Early
        by mxr (inj₁ (e , pre)) = _ , true , mxr , flush-settles o fin mxr e , prefix-rel (name-rank o fin) (bs-rel mbr) (groups true mxr) pre
        by mxr (inj₂ pre)       = _ , false , mxr , tt , prefix-rel (name-rank o fin) (bs-rel mbr) (groups false mxr) pre

        to-ranks : ∀ {rx₀} → (Σ _ λ rx → Met (ranked X) rx × unrank rx ≡ rx₀) → Released rx₀ → Early
        to-ranks (_ , mxr , refl) c = by mxr c

    opaque
      -- what is met of the batched program, from what is met of the elaborated
      met-from : ∀ {rx} → Met X rx → Σ _ λ rs → Met B rs × stamped (values rs) ≡ stamped (released bstart (values rx))
      met-from mx =
        let sc , ms , eqs , ok = scan-in bstep bstart (elaborate (plain o)) mx
            rs , mb , eqb , ok′ = each-in proj₂ S ms
        in rs , mb , cong stamped (trans eqb (cong (concatMap proj₂) eqs))

      late₀ : ∀ {rs′ ov} → Met X rs′ → Flushes o rs′ ov → Σ _ λ rs → Met B rs × Prefix _≡_ (byName ov rs′) (stamped (values rs))
      late₀ {rs′} {false} mx _ =
        let rs , mb , eq = met-from mx
            run′ = grouped-run bstart (values rs′) (good-run o fin mx)
        in rs , mb ,
           [ (λ e → prefix-trans (closed-prefix false _)
                      (prefix-≡ (trans (sym run′) (trans (cong (stamped (released bstart (values rs′)) ++_) e) (trans (++-identityʳ _) (sym eq))))))
           , (λ { (g , e) → prefix-≡ (trans (cong (closed false) (sym (trans (cong (stamped (released bstart (values rs′)) ++_) (sym e)) run′)))
                                            (trans (closed-snoc _ g) (sym eq))) }) ]′
           (pending-one (proj₁ (after bstart (values rs′))))
      late₀ {rs′} {true} mx (ext , mx′ , pre) =
        let rs , mb , eq = met-from mx′ in rs , mb ,
            prefix-trans (prefix-≡ (sym (grouped-run bstart (values rs′) (good-run o fin mx))))
              (prefix-trans (prefix-++ (stamped (released bstart (values rs′))) pre)
                (prefix-≡ (sym (trans eq (trans (cong (λ ws → stamped (released bstart ws)) (values-++ rs′ ext))
                  (trans (cong stamped (released-++ bstart (values rs′) (values ext)))
                         (stamped-++ (released bstart (values rs′)) _)))))))

    flush : ∀ {rx} ov → Met (ranked X) rx → Closes valuesOf X rx ov → Flushes o (unrank rx) ov
    flush false _   _  = tt
    flush true  mxr cl = closes-flush o fin mxr cl

    late : ∀ {rx ov} → Met (ranked X) rx → Closes valuesOf X rx ov → Σ _ λ rs → Met (ranked B) rs × Prefix _≡_ (grouped ov (stampedᴮ rx)) (stampedᴮ rs)
    late {rx} {ov} mxr cl =
      let rs₀ , mb , pre = late₀ {unrank rx} {ov} (proj₂ (ranks-x o) mxr) (flush ov mxr cl)
          rs , mbr , eq = proj₁ (ranks-b o) mb
      in rs , mbr , prefix-rel (name-rank o fin) (groups ov mxr) (bs-rel mbr)
           (subst (λ r → Prefix _≡_ (byName ov (unrank rx)) (stamped (values r))) (sym eq) pre)
