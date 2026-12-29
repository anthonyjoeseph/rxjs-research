{-# OPTIONS --safe --guardedness #-}

-- A BINDER HOLDS AN INSTANT FROM ONE ANNOTATED ROW TO A LATER ONE when a
-- value or the end of the instant is shown after, outside its exempt
-- instants.  The annotated rows show rows of one run of the source, in
-- order.  Walking the count from the first: a begin of another instant
-- while the count holds this one is refused by `Idle`; a drop to zero,
-- followed by the shown value or end of the instant, by `Shut` and
-- `ShutEnd`.
module simultaneous.AnnHolds where

import Data.List as L
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Properties using (++-assoc; ++-identityʳ; ∷-injective; ∷ʳ-injectiveʳ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-∃++)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using ([]; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Bool using (true; false; _∨_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)
open import Relation.Nullary using (¬_; yes; no; Dec)

open import denotation.Position using (Pos; Path; root; _≟ᵖ_; _⊕_)
open import denotation.Events using (Timeline; fresh; <ᵖ-between; <ᵖ-apart)
open import denotation.EmissionSet using (EmissionSet; Den; Ev; out; end; skip; pin; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺-irrefl; ≼-split; ≺-ext; ≼-trans; ≺→≼; ≼-refl; ≼-≺-≺)
open import denotation.Laws.Worlds using (InvAt; ⊕-identityʳ; ⊑-cmp; _⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-≼; ⊕-assoc)
open import simultaneous.HeldBack using (src-ann; src-ann-end)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; value; begin; stop; over; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed)
open import simultaneous.Readings using (rootOf)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (Held; Routing; Ex; ExI; atI; pastI; exI-root; ex-exI; Carried; nm; cnt; nameOf; c-value; c-stop; c-over; c-done; c-end; cl-end; root-inj)
open import simultaneous.HeldReader using (sub-exI; ∈-exI)
open import denotation.Position using (ix; sub)
open import simultaneous.Shut using (r₀)
open import simultaneous.Counts using (s-value; s-done)
open import simultaneous.Project using (run-prefix)
open import simultaneous.Layers using (from≺; to≺; run-det; run-tail; run-after; run-row)
open import simultaneous.HeldComb using (from-++; from)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldJoin using (cnt-begin)
open import simultaneous.HeldBase using (Bound; Ann; Vis; v-value; v-end)
open import simultaneous.HeldRead using (Rl; ann-row; AnnEv; ann-just; ann-none; module AnnConn)
open import simultaneous.HeldBase using (Src; s₀; Leaves; lv-out; lv-end; KeptTo)
open import simultaneous.OpenRoute using (idle-row)
open import simultaneous.SrcLaws using (module SrcLaws)
open import simultaneous.ScanLive using (holds-at)
open import denotation.Read using () renaming (_∷_ to _∷ᴿ_)
open import simultaneous.ColdRuns using (beg-open)
open import simultaneous.Prefixes using (prefix-ext)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; count; holds)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using () renaming (past to routes-past)

-- Between a position and one below it: below it.
between : ∀ {p q} zs → p ≺ q → q ≺ (p ⊕ zs) → Σ Path λ ws → q ≡ p ⊕ ws
between {p} {q} zs pq qp = <ᵖ-between p q zs (from≺ p q pq) (from≺ q (p ⊕ zs) qp)

-- No row of a flat reading lies strictly below another.
unflat : ∀ {C} {X : EmissionSet C} {H q} → InvAt H q X → ∀ {u v e e′} → X u e → X v e′ → u ≺ v → Σ Path (λ ws → v ≡ u ⊕ ws) → ⊥
unflat I {u} xu xv uv ([] , refl)     = ≺-irrefl {u} (subst (u ≺_) (⊕-identityʳ u) uv)
unflat I xu xv uv (l ∷ ls , refl) = InvAt.flat I xu xv

-- Below a row of a flat set, before a later one not under it.
flat-past : ∀ {C} {X : EmissionSet C} {H z} → InvAt H z X → ∀ {u v e e′} → X u e → X v e′ → u ≺ v → ∀ zs → (u ⊕ zs) ≺ v
flat-past I {u} {v} xu xv uv zs = to≺ (u ⊕ zs) v (<ᵖ-apart u v zs (from≺ u v uv) λ ws eq → unflat I xu xv uv (ws , eq))

-- A position lies at or before any below it.
ext≼ : ∀ w zs → w ≼ (w ⊕ zs)
ext≼ w []       = subst (w ≼_) (sym (⊕-identityʳ w)) (≼-refl {w})
ext≼ w (l ∷ ls) = ≺→≼ {w} {w ⊕ (l ∷ ls)} (≺-ext w ls)

-- A list's last element lies past any cut before it.
last-in : ∀ {A : Set} (xs : List A) {a ys z zs} → xs ++ [ a ] ≡ ys ++ z ∷ zs → a ∈ z ∷ zs
last-in []       {ys = []}          refl = here refl
last-in []       {ys = _ ∷ []}      ()
last-in []       {ys = _ ∷ _ ∷ _}   ()
last-in (x ∷ xs) {ys = []}          refl = there (∈-++⁺ʳ xs (here refl))
last-in (x ∷ xs) {ys = _ ∷ ys}      eq   = last-in xs {ys = ys} (proj₂ (∷-injective eq))

holds-suc : ∀ n k → holds n (n , suc k) ≡ true
holds-suc n k with n ≟ᵖ n
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

held-false : ∀ n k → holds n (n , suc k) ≡ false → ⊥
held-false n k e with trans (sym (holds-suc n k)) e
... | ()

-- A count holding no instant `n` past one row that held it: a begin of
-- another instant, or a drop to zero of this one.
drop : ∀ {X n} (c : Routes) (x : IE X) → holds n c ≡ true → holds n (count c x) ≡ false
     → (Σ Pos λ n′ → x ≡ instEmit (mark begin) n′ × (n′ ≡ n → ⊥)) ⊎ (proj₁ (count c x) ≡ n × proj₂ (count c x) ≡ 0)
drop {X} {n} (m , k) x h h′ with holds-at {n} {m , k} h
... | refl , nz = go k nz x h′
  where
    go : ∀ k → (k ≡ 0 → ⊥) → (x : IE X) → holds n (count (n , k) x) ≡ false
       → (Σ Pos λ n′ → x ≡ instEmit (mark begin) n′ × (n′ ≡ n → ⊥)) ⊎ (proj₁ (count (n , k) x) ≡ n × proj₂ (count (n , k) x) ≡ 0)
    go zero    nz _ _ = ⊥-elim (nz refl)
    go (suc k) _  (instEmit (mark begin) n′) e = bc (beg-open {X} (n , suc k) n′) (n′ ≟ᵖ n)
      where
        bc : (Σ ℕ λ j → count {X} (n , suc k) (instEmit (mark begin) n′) ≡ (n′ , suc j)) → Dec (n′ ≡ n)
           → (Σ Pos λ n″ → instEmit (mark begin) n′ ≡ instEmit (mark begin) n″ × (n″ ≡ n → ⊥))
             ⊎ (proj₁ (count {X} (n , suc k) (instEmit (mark begin) n′)) ≡ n × proj₂ (count {X} (n , suc k) (instEmit (mark begin) n′)) ≡ 0)
        bc (j , ce) (yes eqn) = ⊥-elim (held-false n j
                                  (trans (cong (holds n) (trans (cong (λ m → (m , suc j)) (sym eqn)) (sym ce))) e))
        bc _        (no ne)   = inj₁ (n′ , refl , ne)
    go (suc zero)    _ (instEmit (mark stop) _) e = inj₂ (refl , refl)
    go (suc (suc k)) _ (instEmit (mark stop) _) e = ⊥-elim (held-false n k e)
    go (suc k) _ (instEmit (mark over) _)            e = inj₂ (refl , refl)
    go (suc k) _ (instEmit (mark outerOpen) _)       e = ⊥-elim (held-false n k e)
    go (suc k) _ (instEmit (mark outerClose) _)      e = ⊥-elim (held-false n k e)
    go (suc k) _ (instEmit (mark laneStart) _)       e = ⊥-elim (held-false n k e)
    go (suc k) _ (instEmit (mark (laneDone _)) _)    e = ⊥-elim (held-false n k e)
    go (suc k) _ (instEmit (mark burstEnd) _)        e = ⊥-elim (held-false n k e)
    go (suc k) _ (instEmit (mark outerDone) _)       e = ⊥-elim (held-false n k e)
    go (suc k) _ (instEmit (mark subscribed) _)      e = ⊥-elim (held-false n k e)
    go (suc k) _ (instEmit (mark completed) _)       e = ⊥-elim (held-false n k e)
    go (suc k) _ (instEmit (value _) _)              e = ⊥-elim (held-false n k e)

-- A row an annotated row shows past a lane.
data Kind {X : Set} : Ev (IE X) → Set where
  k-value : ∀ {a j} → Kind (out (instEmit (value a) j))
  k-end   : Kind end

kind : ∀ {X r me} {e : Ev (IE X)} → Vis (r , me) → AnnEv me e → Kind e
kind v-value ann-just = k-value
kind v-end   ann-none = k-end

module Holds {X} {d : Den (AIE X)} {cs} (b : Bound d cs) where

  open SrcLaws b using (HS; IS)

  Row : Set
  Row = Pos × Ev (IE X)

  cs₀ : List Pos
  cs₀ = s₀ b ∷ Bound.outer b

  -- The routes an annotated row tells past it: the count past the row it
  -- shows.
  past-cnt : ∀ {pre : List Row} {w} {e : Ev (IE X)} {r : Routes} {me} → r ≡ cnt pre → AnnEv me e → routes-past (r , me) ≡ cnt (pre ++ [ (w , e) ])
  past-cnt {pre} {w} {r = r} eq (ann-just {e = x}) = trans (cong (λ c → routes-past (c , just x)) eq) (sym (from-++ r₀ pre [ (w , out x) ]))
  past-cnt {pre} {w} {r = r} eq ann-none           = trans (cong (λ c → routes-past {X} (c , nothing)) eq) (sym (from-++ r₀ pre [ (w , end) ]))

  -- Two annotated rows in order show rows of one run in order.
  in-order : ∀ {pa wa ea pb wb eb ya yb} → Met (Src b) (pa ++ [ (wa , ea) ]) → Met (Src b) (pb ++ [ (wb , eb) ])
           → Rl ya wa → Rl yb wb → ya ≼ yb → Σ (List Row) λ zs → pb ++ [ (wb , eb) ] ≡ (pa ++ [ (wa , ea) ]) ++ zs
  in-order {pa} {wa} {ea} {pb} {wb} {eb} {ya} {yb} ma mb (za , refl) (zb , refl) ab
    with run-det (λ x _ x′ _ → InvAt.func IS x x′) ma mb
  ... | inj₁ p = prefix-ext p
  ... | inj₂ p with prefix-ext p
  ...   | [] , e = [] , trans (sym (++-identityʳ _)) (trans (sym e) (sym (++-identityʳ _)))
  ...   | z ∷ zs , e = ⊥-elim (unflat IS sb sa ba (between zb ba (back (≼-split {wa} {wb ⊕ zb} wab))))
    where
      run′ : Met (Src b) (pb ++ (wb , eb) ∷ (z ∷ zs))
      run′ = subst (Met (Src b)) (trans e (++-assoc pb [ (wb , eb) ] (z ∷ zs))) ma
      ba : wb ≺ wa
      ba with run-tail pb run′
      ... | _ ∷ᴿ rn = run-after rn (last-in pa e)
      sa = proj₁ (run-row ma (∈-++⁺ʳ pa (here refl)))
      sb = proj₁ (run-row mb (∈-++⁺ʳ pb (here refl)))
      wab : wa ≼ (wb ⊕ zb)
      wab = ≼-trans {wa} {wa ⊕ za} {wb ⊕ zb} (ext≼ wa za) ab
      back : wa ≺ (wb ⊕ zb) ⊎ wa ≡ wb ⊕ zb → wa ≺ (wb ⊕ zb)
      back (inj₁ lt) = lt
      back (inj₂ eq) = ⊥-elim (unflat IS sb sa ba (zb , eq))

  -- Past a row holding the instant, each row before a shown one of it
  -- holds it still.
  module Walk {n q} {rs : List Row} (mt : Met (Src b) rs)
              (fin : ∀ r₁ r₂ → rs ≡ r₁ ++ r₂ → proj₂ (cnt r₁) ≡ 0 → proj₁ (cnt r₁) ≡ n
                   → (q , out (instEmit (mark begin) n)) ∈ r₁ → ⊥) where

    fails : ∀ P {w e rest} → rs ≡ P ++ (w , e) ∷ rest → (q , out (instEmit (mark begin) n)) ∈ P
          → holds n (cnt P) ≡ true → holds n (cnt (P ++ [ (w , e) ])) ≡ false → ⊥
    fails P {w} {e} {rest} eq bq h h′ = go e eq h′
      where
        same : ∀ {e′} → cnt (P ++ [ (w , e′) ]) ≡ cnt P → holds n (cnt (P ++ [ (w , e′) ])) ≡ false → ⊥
        same s f with trans (sym h) (trans (sym (cong (holds n) s)) f)
        ... | ()
        go : ∀ e′ → rs ≡ P ++ (w , e′) ∷ rest → holds n (cnt (P ++ [ (w , e′) ])) ≡ false → ⊥
        go end     _ f = same (from-++ r₀ P [ (w , end) ]) f
        go skip    _ f = same (from-++ r₀ P [ (w , skip) ]) f
        go (pin x) _ f = same (from-++ r₀ P [ (w , pin x) ]) f
        go (out x) eq₁ f with drop (cnt P) x h (trans (sym (cong (holds n) (from-++ r₀ P [ (w , out x) ]))) f)
        ... | inj₁ (n′ , refl , ne) with idle-row HS P (run-prefix (P ++ [ (w , out x) ]) (subst (Met (Src b)) (trans eq₁ (sym (++-assoc P _ rest))) mt))
        ...   | inj₁ z  = proj₂ (holds-at {n} {cnt P} h) z
        ...   | inj₂ nw = ne (trans (Held.named HS (proj₁ (run-row mt (subst (_ ∈_) (sym eq₁) (∈-++⁺ʳ P (here refl))))))
                                    (trans (sym nw) (proj₁ (holds-at {n} {cnt P} h))))
        go (out x) eq₁ f | inj₂ (nm , z) =
          fin (P ++ [ (w , out x) ]) rest (trans eq₁ (sym (++-assoc P _ rest)))
              (trans (cong proj₂ (from-++ r₀ P [ (w , out x) ])) z) (trans (cong proj₁ (from-++ r₀ P [ (w , out x) ])) nm)
              (∈-++⁺ˡ bq)

    walk : ∀ P (M : List Row) {N} → rs ≡ (P ++ M) ++ N → (q , out (instEmit (mark begin) n)) ∈ P
         → holds n (cnt P) ≡ true → holds n (cnt (P ++ M)) ≡ true
    walk P [] eq bq h = subst (λ l → holds n (cnt l) ≡ true) (sym (++-identityʳ P)) h
    walk P ((w , e) ∷ M) {N} eq bq h with holds n (cnt (P ++ [ (w , e) ])) in hx
    ... | true  = subst (λ l → holds n (cnt l) ≡ true) (++-assoc P [ (w , e) ] M)
                    (walk (P ++ [ (w , e) ]) M (trans eq (cong (_++ N) (sym (++-assoc P [ (w , e) ] M)))) (∈-++⁺ˡ bq) hx)
    ... | false = ⊥-elim (fails P (trans eq (++-assoc P ((w , e) ∷ M) N)) bq h hx)

  -- A shown row of an instant past a drop of it, that began it: refused
  -- by `Shut` at a value, `ShutEnd` at the end, and by `covered` at the
  -- drop's own row.
  fin-at : ∀ {n q pr wr e} → Met (Src b) (pr ++ [ (wr , e) ]) → Kind e → nameOf wr ≡ n → ¬ ExI cs₀ wr
         → ∀ r₁ r₂ → pr ++ [ (wr , e) ] ≡ r₁ ++ r₂ → proj₂ (cnt r₁) ≡ 0 → proj₁ (cnt r₁) ≡ n
         → (q , out (instEmit (mark begin) n)) ∈ r₁ → ⊥
  fin-at {pr = pr} {wr} {e} mt k nw nx r₁ [] eq z _ _ =
    absurd (proj₂ (Held.covered HS mt pr [] refl (carried k) (λ ex → nx (ex-exI ex))))
      (trans (cong proj₂ (trans (sym (quiet k)) (cong cnt (trans eq (++-identityʳ r₁))))) z)
    where
      carried : Kind e → Carried e
      carried k-value = c-value
      carried k-end   = c-end
      quiet : Kind e → cnt (pr ++ [ (wr , e) ]) ≡ cnt pr
      quiet k-value = from-++ r₀ pr [ (wr , e) ]
      quiet k-end   = from-++ r₀ pr [ (wr , e) ]
      absurd : ∀ {c j} → cnt pr ≡ (c , suc j) → proj₂ (cnt pr) ≡ 0 → ⊥
      absurd e₁ e₂ with trans (sym (cong proj₂ e₁)) e₂
      ... | ()
  fin-at {n} {q} {pr} {wr} {e} mt k nw nx r₁ (u ∷ us) eq z nmq bq = go k (last-in pr eq)
    where
      rq : rootOf wr ≡ rootOf q
      rq = root-inj {wr} {q} (trans nw (Held.named HS (proj₁ (run-row mt (subst (_ ∈_) (sym eq) (∈-++⁺ˡ bq))))))
      bq′ : (q , out (instEmit (mark begin) (proj₁ (cnt r₁)))) ∈ r₁
      bq′ = subst (λ m → (q , out (instEmit (mark begin) m)) ∈ r₁) (sym nmq) bq
      go : Kind e → (wr , e) ∈ u ∷ us → ⊥
      go k-value win = Held.shut HS mt r₁ (u ∷ us) eq z bq′ win rq nx
      go k-end   win = Held.shut-end HS mt r₁ (u ∷ us) eq z bq′ win cl-end rq nx

  -- A BINDER HOLDING AN INSTANT PAST AN ANNOTATED ROW HOLDS IT PAST EACH
  -- LATER ONE UP TO A SHOWN ROW OF THE INSTANT, outside its exempt
  -- instants.
  ann-holds : ∀ {yf af ya a yr ar Z n}
            → Ann b yf (out af) → holds n (routes-past af) ≡ true
            → Ann b ya (out a) → yf ≺ ya → ya ≼ yr
            → Ann b yr (out ar) → Vis ar → rootOf Z ≡ rootOf yr → nameOf Z ≡ n → ¬ ExI cs₀ Z
            → holds n (routes-past a) ≡ true
  ann-holds {yf} {rf , mf} {ya} {ra , ma} {yr} {rr , mr} {Z} {n} af hf aa fa ay ar vr rZ nz nx
    with ann-row b af | ann-row b aa | ann-row b ar
  ... | pf , wf , ef , mtf , cf , lf , ef′ | pa , wa , ea , mta , ca , la , ea′ | pr , wr , er , mtr , cr , lr , er′
    with in-order mtf mta lf la (≺→≼ {yf} {ya} fa) | in-order mta mtr la lr ay
  ...   | M , eM | N , eN =
    subst (λ r → holds n r ≡ true) (sym (past-cnt {pre = pa} {w = wa} ca ea′))
      (subst (λ l → holds n (cnt l) ≡ true) (sym eM)
        (Walk.walk {n = n} {q = proj₁ Q} mtr fin Rf M (trans eN (cong (_++ N) eM)) bq hRf))
    where
      Rf = pf ++ [ (wf , ef) ]
      hRf : holds n (cnt Rf) ≡ true
      hRf = subst (λ r → holds n r ≡ true) (past-cnt {pre = pf} {w = wf} cf ef′) hf
      bq-of : (Σ Pos λ q → (q , out (instEmit (mark begin) (proj₁ (cnt Rf)))) ∈ Rf)
            ⊎ (proj₁ (cnt Rf) ≡ proj₁ r₀ × Σ ℕ λ i → proj₂ r₀ ≡ suc i) → Σ Pos λ q → (q , out (instEmit (mark begin) n)) ∈ Rf
      bq-of (inj₁ (q , i)) = q , subst (λ m → (q , out (instEmit (mark begin) m)) ∈ Rf) (proj₁ (holds-at {n} {cnt Rf} hRf)) i
      bq-of (inj₂ (_ , _ , ()))
      pos : Σ ℕ λ k → proj₂ (cnt Rf) ≡ suc k
      pos with proj₂ (cnt Rf) | proj₂ (holds-at {n} {cnt Rf} hRf)
      ... | zero  | nz = ⊥-elim (nz refl)
      ... | suc k | _  = k , refl
      Q = bq-of (cnt-begin r₀ Rf (proj₂ pos))
      bq = proj₂ Q
      -- The shown row: of the instant, not exempt.
      lZ : rootOf Z ≡ rootOf wr
      lZ = trans rZ (trans (cong rootOf (proj₂ lr)) (rootOf-ext wr (proj₁ lr)))
      nw : nameOf wr ≡ n
      nw = trans (cong nm (sym lZ)) nz
      nxw : ¬ ExI cs₀ wr
      nxw x = nx (exI-root (sym lZ) x)
      fin : ∀ r₁ r₂ → pr ++ [ (wr , er) ] ≡ r₁ ++ r₂ → proj₂ (cnt r₁) ≡ 0 → proj₁ (cnt r₁) ≡ n
          → (proj₁ Q , out (instEmit (mark begin) n)) ∈ r₁ → ⊥
      fin = fin-at {q = proj₁ Q} mtr (kind vr er′) nw nxw

  -- The source's exempt instants are the binder's.
  to-cs : ∀ {Z} → ExI cs₀ Z → ExI cs Z
  to-cs (atI r)   = ∈-exI (Bound.under b (here refl))
                      (trans r (trans (rootOf-ext (Bound.at b ⊕ [ ix 1 ]) [ ix 1 ]) (rootOf-ext (Bound.at b) [ ix 1 ])))
  to-cs (pastI e) = sub-exI (λ i → Bound.under b (there i)) e

  -- A SHOWN ROW HOLDS ITS NAME, outside the exempt instants: before it
  -- for a row the source carries (`Held.covered`), past it for a begin
  -- (`Held.named`).  The source tells no subscribe (`Bound.unsub`) and
  -- routes no other mark (`Held.routing`).
  row-held : ∀ {h r me} → Ann b h (out (r , me)) → ¬ ExI cs h
           → (holds (nameOf h) r ∨ holds (nameOf h) (routes-past (r , me))) ≡ true
  row-held {h} {r} {me} ah nx with ann-row b ah
  ... | pr , w , _ , mt , cr , lr , ae = go mt ae
    where
      rhw : rootOf h ≡ rootOf w
      rhw = trans (cong rootOf (proj₂ lr)) (rootOf-ext w (proj₁ lr))

      nhw : nameOf h ≡ nameOf w
      nhw = cong nm rhw

      nxw : ¬ Ex cs₀ w
      nxw ex = nx (to-cs (exI-root (sym rhw) (ex-exI ex)))

      or-l : ∀ {x y} → x ≡ true → (x ∨ y) ≡ true
      or-l refl = refl

      or-r : ∀ x {y} → y ≡ true → (x ∨ y) ≡ true
      or-r true  _ = refl
      or-r false e = e

      before : ∀ {e} → Met (Src b) (pr ++ [ (w , e) ]) → Carried e → holds (nameOf h) r ≡ true
      before mt′ c with Held.covered HS mt′ pr [] refl c nxw
      ... | k , ck = subst (λ q → holds (nameOf h) q ≡ true) (sym (trans cr ck))
                       (subst (λ n → holds n (nameOf w , suc k) ≡ true) (sym nhw) (holds-suc (nameOf w) k))

      sw : ∀ {e} → Met (Src b) (pr ++ [ (w , e) ]) → Src b w e
      sw mt′ = proj₁ (run-row mt′ (∈-++⁺ʳ pr (here refl)))

      go : ∀ {me′ e} → Met (Src b) (pr ++ [ (w , e) ]) → AnnEv me′ e
         → (holds (nameOf h) r ∨ holds (nameOf h) (routes-past (r , me′))) ≡ true
      go mt′ ann-none = or-l (before mt′ c-end)
      go mt′ (ann-just {e = instEmit (value _) _})        = or-l (before mt′ c-value)
      go mt′ (ann-just {e = instEmit (mark stop) _})      = or-l (before mt′ c-stop)
      go mt′ (ann-just {e = instEmit (mark over) _})      = or-l (before mt′ c-over)
      go mt′ (ann-just {e = instEmit (mark completed) _}) = or-l (before mt′ c-done)
      go mt′ (ann-just {e = instEmit (mark begin) n}) with beg-open {X} r n
      ... | k , ce = or-r (holds (nameOf h) r)
                       (subst (λ q → holds (nameOf h) q ≡ true) (sym ce)
                         (subst (λ m → holds m (n , suc k) ≡ true) (trans (Held.named HS (sw mt′)) (sym nhw)) (holds-suc n k)))
      go mt′ (ann-just {e = instEmit (mark subscribed) _}) = ⊥-elim (Bound.unsub b (s₀ b) (sw mt′))
      go mt′ (ann-just {e = instEmit (mark outerOpen) _}) with Held.routing HS (sw mt′)
      ... | ()
      go mt′ (ann-just {e = instEmit (mark outerClose) _}) with Held.routing HS (sw mt′)
      ... | ()
      go mt′ (ann-just {e = instEmit (mark laneStart) _}) with Held.routing HS (sw mt′)
      ... | ()
      go mt′ (ann-just {e = instEmit (mark (laneDone _)) _}) with Held.routing HS (sw mt′)
      ... | ()
      go mt′ (ann-just {e = instEmit (mark burstEnd) _}) with Held.routing HS (sw mt′)
      ... | ()
      go mt′ (ann-just {e = instEmit (mark outerDone) _}) with Held.routing HS (sw mt′)
      ... | ()

  -- A BINDER'S MARK IS A ROUTING MARK: its source's (`ann-row`), which
  -- routes no other (`Held.routing`).
  ann-routing : ∀ {h r m n} → Ann b h (out (r , just (instEmit (mark m) n))) → Routing m
  ann-routing ah with ann-row b ah
  ... | pr , _ , _ , mt , _ , _ , ann-just = Held.routing HS (proj₁ (run-row mt (∈-++⁺ʳ pr (here refl))))

  -- Two rows of the source at or above one position are one row: the
  -- source is flat.
  src-one : ∀ {u v x e e′} → Src b u e → Src b v e′ → Rl x u → Rl x v → u ≡ v
  src-one {u} {v} su sv xu xv with ⊑-cmp u v xu xv
  ... | inj₁ ([] , eq)       = sym (trans eq (⊕-identityʳ u))
  ... | inj₁ (_ ∷ _ , refl)  = ⊥-elim (InvAt.flat IS su sv)
  ... | inj₂ ([] , eq)       = trans eq (⊕-identityʳ v)
  ... | inj₂ (_ ∷ _ , refl)  = ⊥-elim (InvAt.flat IS sv su)

  -- A list past a row is not empty.
  nonempty : ∀ {A : Set} (r₂ : List A) x N → Σ A λ u → Σ (List A) λ us → r₂ ++ x ∷ N ≡ u ∷ us
  nonempty []       x N = x , N , refl
  nonempty (u ∷ us) x N = u , us ++ x ∷ N , refl

  -- A cut of a run before its last row is a cut of the run before it.
  init-cut : ∀ {A : Set} (xs : List A) {a ys z zs} → xs ++ [ a ] ≡ ys ++ z ∷ zs → Σ (List A) λ ws → xs ≡ ys ++ ws
  init-cut []       {ys = []}        refl = [] , refl
  init-cut []       {ys = _ ∷ []}    ()
  init-cut []       {ys = _ ∷ _ ∷ _} ()
  init-cut (x ∷ xs) {ys = []}        refl = x ∷ xs , refl
  init-cut (x ∷ xs) {ys = y ∷ ys}    eq with ∷-injective eq
  ... | refl , eq′ = let (ws , e) = init-cut xs {ys = ys} eq′ in ws , cong (x ∷_) e

  -- A row of a run lies at or before its last.
  met-le : ∀ pa {w e} → Met (Src b) (pa ++ [ (w , e) ]) → ∀ {r} → r ∈ pa ++ [ (w , e) ] → proj₁ r ≼ w
  met-le pa {w} {e} mt {r} i with ∈-++⁻ pa i
  ... | inj₂ (here refl) = ≼-refl {w}
  ... | inj₁ j with ∈-∃++ j
  ...   | a₁ , b₁ , refl with run-tail a₁ (subst (Met (Src b)) (++-assoc a₁ (r ∷ b₁) [ (w , e) ]) mt)
  ...     | _ ∷ᴿ rn = ≺→≼ {proj₁ r} {w} (run-after rn (∈-++⁺ʳ b₁ (here refl)))

  -- A BINDER HOLDS AN INSTANT FROM AN ANNOTATED BEGIN AT EACH LATER
  -- ANNOTATED ROW OF A SOURCE ROW BEFORE A LATER ONE, when the source's
  -- count never falls to nothing past that begin short of the later row:
  -- `Walk`, along the run up to the annotated row, needing no exemption.
  -- The run up to the later row extends the annotated row's by at least
  -- that row, so no cut reaches it.
  ann-held : ∀ {yf rf n yb ya a w e′ pr g₀ e}
           → Ann b yf (out (rf , just (instEmit (mark begin) n))) → Rl yf yb → Src b yb (out (instEmit (mark begin) n))
           → Ann b ya (out a) → yf ≼ ya → Rl ya w → Src b w e′ → w ≺ g₀ → Met (Src b) (pr ++ [ (g₀ , e) ])
           → (∀ rs₁ rs₂ → Met (Src b) ((rs₁ ++ rs₂) ++ [ (g₀ , e) ]) → proj₂ (cnt rs₁) ≡ 0
               → (yb , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥)
           → holds n (routes-past a) ≡ true
  ann-held {yf} {rf} {n} {yb} {ya} {ra , ma} {w} {e′} {pr} {g₀} {e} af fb sb aa fa aw sw wg mtr nz
    with ann-row b af | ann-row b aa
  ... | pf , wf , _ , mtf , cf , lf , ann-just | pa , wa , ea , mta , ca , la , ea′
    with src-one sb (proj₁ (run-row mtf (∈-++⁺ʳ pf (here refl)))) fb lf
       | src-one sw (proj₁ (run-row mta (∈-++⁺ʳ pa (here refl)))) aw la
  ... | refl | refl
    with in-order mtf mta lf la fa
  ...   | M , eM =
    subst (λ r → holds n r ≡ true) (sym (past-cnt {pre = pa} {w = w} ca ea′))
      (subst (λ l → holds n (cnt l) ≡ true) (sym eM)
        (Walk.walk {n = n} {q = yb} mta fin′ Rf M (trans eM (sym (++-identityʳ (Rf ++ M)))) (∈-++⁺ʳ pf (here refl)) hRf))
    where
      Rf = pf ++ [ (yb , out (instEmit (mark begin) n)) ]

      hRf : holds n (cnt Rf) ≡ true
      hRf = let (k , ce) = beg-open {X} rf n
            in subst (λ c → holds n c ≡ true) (trans (sym ce) (past-cnt {pre = pf} {w = yb} cf ann-just)) (holds-suc n k)

      Pa = pa ++ [ (w , ea) ]

      -- The later row's run, past the annotated row's by at least a row.
      ext : Σ Row λ x → Σ (List Row) λ N → pr ++ [ (g₀ , e) ] ≡ Pa ++ x ∷ N
      ext with run-det (λ x _ x′ _ → InvAt.func IS x x′) mta mtr
      ... | inj₂ pp = ⊥-elim (≺-irrefl {g₀} (≼-≺-≺ {g₀} {w} {g₀} (met-le pa mta (gi (prefix-ext pp))) wg))
        where
          gi : (Σ (List Row) λ zs → Pa ≡ (pr ++ [ (g₀ , e) ]) ++ zs) → (g₀ , e) ∈ Pa
          gi (zs , eq) = subst ((g₀ , e) ∈_) (sym eq) (∈-++⁺ˡ (∈-++⁺ʳ pr (here refl)))
      ... | inj₁ pp with prefix-ext pp
      ...   | x ∷ N , eq = x , N , eq
      ...   | [] , eq = ⊥-elim (≺-irrefl {w} (subst (w ≺_) (cong proj₁ (∷ʳ-injectiveʳ pr pa (trans eq (++-identityʳ Pa)))) wg))

      fin′ : ∀ r₁ r₂ → Pa ≡ r₁ ++ r₂ → proj₂ (cnt r₁) ≡ 0 → proj₁ (cnt r₁) ≡ n
           → (yb , out (instEmit (mark begin) n)) ∈ r₁ → ⊥
      fin′ r₁ r₂ eq z nm′ bi with nonempty r₂ (proj₁ ext) (proj₁ (proj₂ ext))
      ... | u , us , ne =
        let (ws , pe) = init-cut pr {ys = r₁} {z = u} {zs = us}
                          (trans (proj₂ (proj₂ ext)) (trans (cong (_++ _) eq) (trans (++-assoc r₁ r₂ _) (cong (r₁ ++_) ne))))
        in nz r₁ ws (subst (λ l → Met (Src b) (l ++ [ (g₀ , e) ])) pe mtr) z
              (subst (λ m → (yb , out (instEmit (mark begin) m)) ∈ r₁) (sym nm′) bi)

  -- …AND AT AN ANNOTATED ROW OF THE LATER ROW ITSELF, when that row leaves
  -- the count as it was: the count there is the one past every row before
  -- it, which `Walk` reaches as in `ann-held`.
  ann-held-at : ∀ {yf rf n yb ya a g₀ e}
              → Ann b yf (out (rf , just (instEmit (mark begin) n))) → Rl yf yb → Src b yb (out (instEmit (mark begin) n))
              → Ann b ya (out a) → yf ≼ ya → Rl ya g₀ → Src b g₀ e → yb ≺ g₀ → (∀ c → from c [ (g₀ , e) ] ≡ c)
              → (∀ rs₁ rs₂ → Met (Src b) ((rs₁ ++ rs₂) ++ [ (g₀ , e) ]) → proj₂ (cnt rs₁) ≡ 0
                  → (yb , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥)
              → holds n (routes-past a) ≡ true
  ann-held-at {yf} {rf} {n} {yb} {ya} {ra , ma} {g₀} {e} af fb sb aa fa ag sg ybg st nz
    with ann-row b af | ann-row b aa
  ... | pf , wf , _ , mtf , cf , lf , ann-just | pa , wa , ea , mta , ca , la , ea′
    with src-one sb (proj₁ (run-row mtf (∈-++⁺ʳ pf (here refl)))) fb lf
       | src-one sg (proj₁ (run-row mta (∈-++⁺ʳ pa (here refl)))) ag la
  ... | refl | refl
    with InvAt.func IS (proj₁ (run-row mta (∈-++⁺ʳ pa (here refl)))) sg
  ... | refl
    with in-order mtf mta lf la fa
  ...   | [] , eM = ⊥-elim (≺-irrefl {g₀} (subst (_≺ g₀) (sym (cong proj₁ (∷ʳ-injectiveʳ pa pf (trans eM (++-identityʳ _))))) ybg))
  ...   | u ∷ us , eM =
    subst (λ r → holds n r ≡ true) (sym (trans (past-cnt {pre = pa} {w = g₀} ca ea′) (trans (from-++ r₀ pa [ (g₀ , e) ]) (st (cnt pa)))))
      (subst (λ l → holds n (cnt l) ≡ true) (sym pe)
        (Walk.walk {n = n} {q = yb} mta fin Rf M (cong (_++ [ (g₀ , e) ]) pe) (∈-++⁺ʳ pf (here refl)) hRf))
    where
      Rf = pf ++ [ (yb , out (instEmit (mark begin) n)) ]

      hRf : holds n (cnt Rf) ≡ true
      hRf = let (k , ce) = beg-open {X} rf n
            in subst (λ c → holds n c ≡ true) (trans (sym ce) (past-cnt {pre = pf} {w = yb} cf ann-just)) (holds-suc n k)

      M : List Row
      M = proj₁ (init-cut pa {ys = Rf} {z = u} {zs = us} eM)

      pe : pa ≡ Rf ++ M
      pe = proj₂ (init-cut pa {ys = Rf} {z = u} {zs = us} eM)

      fin : ∀ r₁ r₂ → pa ++ [ (g₀ , e) ] ≡ r₁ ++ r₂ → proj₂ (cnt r₁) ≡ 0 → proj₁ (cnt r₁) ≡ n
          → (yb , out (instEmit (mark begin) n)) ∈ r₁ → ⊥
      fin r₁ (v ∷ vs) eq z nm′ bi =
        let (ws , pw) = init-cut pa {ys = r₁} {z = v} {zs = vs} eq
        in nz r₁ ws (subst (λ l → Met (Src b) (l ++ [ (g₀ , e) ])) pw mta) z
              (subst (λ m → (yb , out (instEmit (mark begin) m)) ∈ r₁) (sym nm′) bi)
      fin r₁ [] eq z nm′ bi with ∈-++⁻ pa (subst ((yb , out (instEmit (mark begin) n)) ∈_) (sym (trans eq (++-identityʳ r₁))) bi)
      ... | inj₂ (here e′) = ≺-irrefl {g₀} (subst (_≺ g₀) (cong proj₁ e′) ybg)
      ... | inj₁ i = nz pa [] (subst (λ l → Met (Src b) (l ++ [ (g₀ , e) ])) (sym (++-identityʳ pa)) mta) z′
                       (subst (λ m → (yb , out (instEmit (mark begin) m)) ∈ pa) (sym nm″) i)
        where
          same : cnt r₁ ≡ cnt pa
          same = trans (cong cnt (sym (trans eq (++-identityʳ r₁)))) (trans (from-++ r₀ pa [ (g₀ , e) ]) (st (cnt pa)))

          z′ : proj₂ (cnt pa) ≡ 0
          z′ = trans (cong proj₂ (sym same)) z

          nm″ : proj₁ (cnt pa) ≡ n
          nm″ = trans (cong proj₁ (sym same)) nm′

  -- A leaving row leaves the count as it was.
  steady : ∀ {g₀} {e : Ev (IE X)} → Leaves e → ∀ c → from c [ (g₀ , e) ] ≡ c
  steady (lv-out s-value) (m′ , k′) = refl
  steady (lv-out s-done)  (m′ , k′) = refl
  steady lv-end           c         = refl

  -- A KEPT BEGIN'S INSTANT IS HELD AT EVERY ANNOTATED ROW from the begin's
  -- up to a row at or past a leaving source row it is kept to: such an
  -- annotated row shows a source row at or before the kept one (`unflat`),
  -- whose count the keep holds (`ann-held`, `ann-held-at`).
  kept-through : ∀ {g g₀ e yb yf rf pr}
               → g₀ ⊑ g → Src b g₀ e → Leaves e
               → Ann b yf (out (rf , just (instEmit (mark begin) (nameOf g₀)))) → Rl yf yb
               → Src b yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → KeptTo (Src b) yb g₀ e
               → Met (Src b) (pr ++ [ (g₀ , e) ])
               → ∀ {ya a} → Ann b ya (out a) → yf ≼ ya → ya ≼ g → holds (nameOf g₀) (routes-past a) ≡ true
  kept-through {g} {g₀} gg sg lv af fb sy ybg kt mtr {ya} {ra , ma} ann′ fy yg with ann-row b ann′
  ... | pa , w , ea , mta , _ , la , _ = by (≼-split {w} {g₀} wg)
    where
      sw : Src b w ea
      sw = proj₁ (run-row mta (∈-++⁺ʳ pa (here refl)))

      wl : w ≺ (g ⊕ [ ix 0 ])
      wl = ≼-≺-≺ {w} {g} {g ⊕ [ ix 0 ]} (≼-trans {w} {ya} {g} (⊑-≼ {w} {ya} (proj₁ la , proj₂ la)) yg) (≺-ext g [])

      gl : g₀ ⊑ (g ⊕ [ ix 0 ])
      gl = ⊑-trans {g₀} gg (⊑-snoc⁺ g)

      wg : w ≼ g₀
      wg g₀w = unflat IS sg sw g₀w (between (proj₁ gl) g₀w (subst (w ≺_) (proj₂ gl) wl))

      by : w ≺ g₀ ⊎ w ≡ g₀ → holds (nameOf g₀) (routes-past (ra , ma)) ≡ true
      by (inj₁ lt) = ann-held af fb sy ann′ fy la sw lt mtr kt
      by (inj₂ wq) = ann-held-at af fb sy ann′ fy (subst (Rl ya) wq la) sg ybg (steady lv) kt

  -- A LEAVING ROW OF A SOURCE ENDS A RUN OF IT: the run its annotation
  -- shows (`src-ann`, `src-ann-end`).
  leaf-run : ∀ {g₀ e} → Src b g₀ e → Leaves e → ¬ ¬ (Σ (List Row) λ pr → Met (Src b) (pr ++ [ (g₀ , e) ]))
  leaf-run {g₀} sg (lv-out _) κ = src-ann b sg λ (_ , an) → shown an
    where
      shown : ∀ {r x} → Ann b (g₀ ⊕ [ sub (AnnConn.sb b) ]) (out (r , just x)) → ⊥
      shown an with ann-row b an
      ... | pre , _ , _ , mt , _ , rl , ann-just
        with src-one sg (proj₁ (run-row mt (∈-++⁺ʳ pre (here refl)))) ([ sub (AnnConn.sb b) ] , refl) rl
      ...   | refl with InvAt.func IS (proj₁ (run-row mt (∈-++⁺ʳ pre (here refl)))) sg
      ...     | refl = κ (pre , mt)
  leaf-run {g₀} sg lv-end κ = src-ann-end b sg λ (_ , an , _) → shown an
    where
      rg : ((g₀ ⊕ [ sub (AnnConn.sb b) ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ] ≡ g₀ ⊕ (sub (AnnConn.sb b) ∷ ix 1 ∷ ix 0 ∷ [])
      rg = trans (⊕-assoc (g₀ ⊕ [ sub (AnnConn.sb b) ]) [ ix 1 ] [ ix 0 ]) (⊕-assoc g₀ [ sub (AnnConn.sb b) ] (ix 1 ∷ ix 0 ∷ []))

      shown : ∀ {r} → Ann b (((g₀ ⊕ [ sub (AnnConn.sb b) ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) (out (r , nothing)) → ⊥
      shown an with ann-row b an
      ... | pre , _ , _ , mt , _ , rl , ann-none
        with src-one sg (proj₁ (run-row mt (∈-++⁺ʳ pre (here refl)))) (_ , rg) rl
      ...   | refl = κ (pre , mt)
