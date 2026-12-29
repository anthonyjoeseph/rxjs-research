{-# OPTIONS --safe --guardedness #-}

-- A READER WITH NO BEGIN TO SHOW OF ITS BINDER'S LAST INSTANT JOINS IT.
-- Its first annotated row past the subscription lies short of the
-- binder's end: the annotation's nothing does, which a binder's gap
-- keeps past the subscription.  That row's routes hold the end's
-- instant open: the source's end is covered, and with no begin of the
-- instant between that row and the end, nothing reopened it.  So the
-- reader's joins there are begins of the instant, below that row, before
-- the end.
module simultaneous.ReaderJoin where

import Data.List as L
open import simultaneous.OpenRoute using (run-has-ex; values-∈; rise)
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁺ˡ; ∈-++⁻; ∈-∃++)
open import Data.List.Properties using (++-assoc; ++-identityʳ; map-++; foldl-++; ∷-injectiveˡ; ∷-injectiveʳ)
open import Data.Maybe.Properties using (just-injective)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; zero; _<_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool using (true)
open import Data.Bool.Properties using (T-≡)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
import Relation.Nullary as Nl

open import denotation.Position using (Pos; ix; sub; last; _⊕_; _≟ᵖ_; root; instant; _∙_)
open import denotation.Events using (Timeline; fresh; <ᵖ-apart)
open import denotation.EmissionSet using (Den; Ev; out; end; skip; pin; enter; _≺_; _≼_)
open import denotation.Read using (Run; []; _∷_; Visible)
open import denotation.Laws.Worlds using (InvAt; ⊑-snoc⁺; ⊑-trans; ⊕-identityʳ; _⊑_; same-lead; ⊑-cmp; ⊑-≼; ⊕-cancelˡ; ⊕-assoc)
open import denotation.Laws.Modulus using (≼-split; ≺-irrefl; ≺-trans; entered-few; ticks; ≺-≼-≺; ≼-refl; ≺→≼; ≼-trans)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Relations using (Met; values; values-++)
open import simultaneous.Routed using (Held; ExI; atI; pastI; exI-ext; ex-exI; nameOf; nm; c-end; cnt)
open import simultaneous.Shut using (r₀)
open import simultaneous.InstEmit using (instEmit; mark; value; begin; over; stop; outerOpen; outerClose; laneStart; burstEnd;
  outerDone; laneDone; subscribed; completed)
open import simultaneous.CutEnv using (ev)
open import simultaneous.HeldComb using (begin-name)
open import simultaneous.HeldBase using (Bound; Ann; Gap; BEx; KeptTo; Leaves; lv-out; lv-end)
open import simultaneous.HeldFirst using (sandwich; root-inst)
open import simultaneous.Counts using (Shuts; s-value; s-done)
open import simultaneous.HeldShow using (module Show; to-rd)
open import simultaneous.HeldRead using (Rl; Rl-trans; AnnEv; ann-just; ann-none; ann-end; nameOf-rl; RD; read-emit; read-end-at)
open import simultaneous.HeldBase using (Src; s₀)
open import simultaneous.HeldBack using (ARows; []ᴬ; _∷ᴬ_; ann-gap; ann-run; ann-src; ann-last; ar-split; cut; mvh; late-in)
open import simultaneous.HeldReadBack using (module Back)
open import simultaneous.Layers using (module ScanLayer; scanRows; run-row; run-++; cursor-snoc; pinby-vis; before-last)
open import simultaneous.Project using (run-prefix)
open import simultaneous.ColdRuns using (run-order; after-in; name-by; beg-open)
open import simultaneous.HeldJoin using (cnt-++)
open import simultaneous.TimerFirst using (name-eq)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.Readings using (rootOf)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; annotate; joinStep; joins; count)

-- A source row an annotation lists has its annotated row above it.
ar-in : ∀ {X} {c ra} {sc : List (Pos × Ev (IE X))} {w x} → ARows c ra sc → (w , out x) ∈ sc
      → Σ Pos λ y → Σ Routes λ r → (y , out (r , just x)) ∈ ra × Rl y w
ar-in ((rl , ann-just) ∷ᴬ _) (here refl) = _ , _ , here refl , rl
ar-in ((rl , ann-none) ∷ᴬ _) (here ())
ar-in (_ ∷ᴬ ar) (there i) with ar-in ar i
... | y , r , j , rl = y , r , there j , rl

NoBegin : ∀ {X} → IE X → Set
NoBegin x = ∀ n → x ≡ instEmit (mark begin) n → ⊥

begin-or : ∀ {X} (x : IE X) → (Σ Pos λ n → x ≡ instEmit (mark begin) n) ⊎ NoBegin x
begin-or (instEmit (mark begin) n)        = inj₁ (n , refl)
begin-or (instEmit (value _) _)           = inj₂ λ _ ()
begin-or (instEmit (mark over) _)         = inj₂ λ _ ()
begin-or (instEmit (mark stop) _)         = inj₂ λ _ ()
begin-or (instEmit (mark outerOpen) _)    = inj₂ λ _ ()
begin-or (instEmit (mark outerClose) _)   = inj₂ λ _ ()
begin-or (instEmit (mark laneStart) _)    = inj₂ λ _ ()
begin-or (instEmit (mark burstEnd) _)     = inj₂ λ _ ()
begin-or (instEmit (mark outerDone) _)    = inj₂ λ _ ()
begin-or (instEmit (mark (laneDone _)) _) = inj₂ λ _ ()
begin-or (instEmit (mark subscribed) _)   = inj₂ λ _ ()
begin-or (instEmit (mark completed) _)    = inj₂ λ _ ()

-- Joins of open routes before an emit that is no begin: a begin of them first.
joins-open : ∀ {X} m j (x : IE X) → NoBegin x → joins (m , suc j) x ≡ instEmit (mark begin) m ∷ L.replicate j (instEmit (mark begin) m)
joins-open m j (instEmit (mark begin) n)        nb = ⊥-elim (nb n refl)
joins-open m j (instEmit (value _) _)           _  = refl
joins-open m j (instEmit (mark over) _)         _  = refl
joins-open m j (instEmit (mark stop) _)         _  = refl
joins-open m j (instEmit (mark outerOpen) _)    _  = refl
joins-open m j (instEmit (mark outerClose) _)   _  = refl
joins-open m j (instEmit (mark laneStart) _)    _  = refl
joins-open m j (instEmit (mark burstEnd) _)     _  = refl
joins-open m j (instEmit (mark outerDone) _)    _  = refl
joins-open m j (instEmit (mark (laneDone _)) _) _  = refl
joins-open m j (instEmit (mark subscribed) _)   _  = refl
joins-open m j (instEmit (mark completed) _)    _  = refl

-- A SOURCE WHOSE END IS COVERED: its routes are open for the end's
-- instant at it.
Covered : ∀ {X} {d : Den (AIE X)} {cs} → Bound d cs → Set
Covered {X} b = ∀ {r₁ : List (Pos × Ev (IE X))} {w′} → Met (Src b) (r₁ ++ [ (w′ , end) ]) → Σ ℕ λ k → cnt r₁ ≡ (nameOf w′ , suc k)

-- Its end not exempt where the reader's end is not.
nx-cov : ∀ {X} {d : Den (AIE X)} {cs} (b : Bound d cs) p (ng : Nl.¬ Gap b p) {c} → Ann b c end → Nl.¬ ExI (BEx b) (c ⊕ [ sub p ]) → Covered b
nx-cov b p ng {c} ce nx {r₁} {w′} mS = Held.covered (Bound.held b) mS r₁ [] refl c-end (λ ex → nxs rw (ex-exI ex))
  where
    open Back b p ng using (src-end)

    nxs : ∀ {w} → Rl c w → Nl.¬ ExI (s₀ b ∷ Bound.outer b) w
    nxs {w} (zs , refl) (atI r) =
      nx (atI (trans (rootOf-ext (w ⊕ zs) [ sub p ]) (trans (rootOf-ext w zs)
        (trans r (trans (rootOf-ext (Bound.at b ⊕ [ ix 1 ]) [ ix 1 ]) (rootOf-ext (Bound.at b) [ ix 1 ]))))))
    nxs (zs , refl) (pastI x) = nx (pastI (exI-ext [ sub p ] (exI-ext zs x)))

    rw : Rl c w′
    rw = subst (Rl c) (src-end (proj₂ (proj₂ (ann-end b ce))) (proj₁ (run-row mS (∈-++⁺ʳ r₁ (here refl))))) (proj₁ (proj₂ (ann-end b ce)))

-- A KEPT BEGIN HOLDS ITS INSTANT OPEN at every cut of the run between it
-- and the row it is kept to: the count is the begin's, and every begin
-- since is of the begin's instant.
kept-open : ∀ {X} {d : Den (AIE X)} {cs} (b : Bound d cs) {w e₁ ys}
          → Src b ys (out (instEmit (mark begin) (nameOf w))) → KeptTo (Src b) ys w e₁
          → ∀ r₁ mid → Met (Src b) ((r₁ ++ mid) ++ [ (w , e₁) ]) → (ys , out (instEmit (mark begin) (nameOf w))) ∈ r₁
          → Σ ℕ λ k → cnt r₁ ≡ (nameOf w , suc k)
kept-open {X} b {w} {e₁} {ys} sy ks r₁ mid mS yin = at (∈-∃++ yin)
  where
    I : Pos
    I = nameOf w

    full : Met (Src b) (r₁ ++ (mid ++ [ (w , e₁) ]))
    full = subst (Met (Src b)) (++-assoc r₁ mid [ (w , e₁) ]) mS

    iw : instant w ≡ instant ys
    iw = name-eq {w} {ys} (Held.named (Bound.held b) sy)

    at : (Σ _ λ A₀ → Σ _ λ B₀ → r₁ ≡ A₀ ++ [ (ys , out (instEmit (mark begin) I)) ] ++ B₀) → Σ ℕ λ k → cnt r₁ ≡ (I , suc k)
    at (A₀ , B₀ , refl) = fin (proj₂ (cnt R)) refl
      where
        R : List (Pos × Ev (IE X))
        R = A₀ ++ (ys , out (instEmit (mark begin) I)) ∷ B₀

        c₀ : Routes
        c₀ = count {X} (cnt A₀) (instEmit (mark begin) I)

        split : cnt R ≡ L.foldl count c₀ (values B₀)
        split = trans (cnt-++ A₀ ((ys , out (instEmit (mark begin) I)) ∷ B₀)) refl

        m′ : Met (Src b) (A₀ ++ (ys , out (instEmit (mark begin) I)) ∷ (B₀ ++ (mid ++ [ (w , e₁) ])))
        m′ = subst (Met (Src b)) (++-assoc A₀ ((ys , out (instEmit (mark begin) I)) ∷ B₀) (mid ++ [ (w , e₁) ])) full

        named-in : ∀ {n} → instEmit (mark begin) n ∈ values B₀ → n ≡ I
        named-in {n} i with values-∈ B₀ i
        ... | y′ , iy = trans (Held.named (Bound.held b) sy′) (cong nm (trans (root-inst {y′} {ys} iy′) (sym (root-inst {w} {ys} iw))))
          where
            sy′ : Src b y′ (out (instEmit (mark begin) n))
            sy′ = proj₁ (run-row m′ (∈-++⁺ʳ A₀ (there (∈-++⁺ˡ iy))))

            yy : ys ≺ y′
            yy = after-in A₀ m′ (∈-++⁺ˡ iy)

            yw : y′ ≺ w
            yw = run-order R full (∈-++⁺ʳ A₀ (there iy)) (∈-++⁺ʳ mid (here refl))

            iy′ : instant y′ ≡ instant ys
            iy′ = sandwich {ys} {y′} {w} yy yw iw

        proj₁-beg : ∀ c → proj₁ (count {X} c (instEmit (mark begin) I)) ≡ I
        proj₁-beg c = cong proj₁ (proj₂ (beg-open {X} c I))

        name : proj₁ (cnt R) ≡ I
        name with name-by c₀ (values B₀)
        ... | inj₁ e = trans (cong proj₁ split) (trans e (proj₁-beg (cnt A₀)))
        ... | inj₂ i = trans (cong proj₁ split) (named-in i)

        fin : ∀ k → proj₂ (cnt R) ≡ k → Σ ℕ λ k′ → cnt R ≡ (I , suc k′)
        fin zero    z = ⊥-elim (ks R mid mS z (subst (λ n → (ys , out (instEmit (mark begin) n)) ∈ R) (sym name) (∈-++⁺ʳ A₀ (here refl))))
        fin (suc k) e = k , cong₂ _,_ name e

-- Its kept begin reaching its end covers it (`kept-open`).
kept-cov : ∀ {X} {d : Den (AIE X)} {cs} (b : Bound d cs) p (ng : Nl.¬ Gap b p) {w ys} → Src b w end
         → Src b ys (out (instEmit (mark begin) (nameOf w))) → ys ≺ w → KeptTo (Src b) ys w end → Covered b
kept-cov {X} b p ng {w} {ys} sw sy ysw ks {r₁} {w′} mS =
  subst (λ v → Σ ℕ λ k → cnt r₁ ≡ (nameOf v , suc k)) ww (kept-open b sy ks r₁ [] mS′ yin)
  where
    open Back b p ng using (src-end; IS)

    I : Pos
    I = nameOf w

    ww : w ≡ w′
    ww = src-end sw (proj₁ (run-row mS (∈-++⁺ʳ r₁ (here refl))))

    mS′ : Met (Src b) ((r₁ ++ []) ++ [ (w , end) ])
    mS′ = subst (λ v → Met (Src b) ((r₁ ++ []) ++ [ (v , end) ])) (sym ww) (subst (λ S → Met (Src b) (S ++ [ (w′ , end) ])) (sym (++-identityʳ r₁)) mS)

    by : Src b ys (out (instEmit (mark begin) I)) → ∀ {e} → Src b ys e → e ≡ out (instEmit (mark begin) I)
    by s s′ = InvAt.func IS s′ s

    yin : (ys , out (instEmit (mark begin) I)) ∈ r₁
    yin with run-has-ex mS sy tt tt (λ wy → ≺-irrefl {ys} (≺-trans {ys} {w} {ys} ysw (subst (_≺ ys) (sym ww) wy))) (∈-++⁺ʳ r₁ (here refl))
    ... | e″ , i with ∈-++⁻ r₁ i
    ...   | inj₁ i₁ = subst (λ v → (ys , v) ∈ r₁) (by sy (proj₁ (run-row mS (∈-++⁺ˡ i₁)))) i₁
    ...   | inj₂ (here refl) = ⊥-elim (≺-irrefl {ys} (subst (ys ≺_) ww ysw))

-- Below a row's first child, before anything below its second.
ix-before : ∀ q zs zs′ → ((q ⊕ [ ix 0 ]) ⊕ zs) ≺ ((q ⊕ [ ix 1 ]) ⊕ zs′)
ix-before q zs zs′ = Equivalence.from T-≡ (<ᵖ-apart (q ⊕ [ ix 0 ]) ((q ⊕ [ ix 1 ]) ⊕ zs′) zs (Equivalence.to T-≡ lt) noext)
  where
    lt : (q ⊕ [ ix 0 ]) ≺ ((q ⊕ [ ix 1 ]) ⊕ zs′)
    lt = ≺-≼-≺ {q ⊕ [ ix 0 ]} {q ⊕ [ ix 1 ]} {(q ⊕ [ ix 1 ]) ⊕ zs′} (ticks q 0) (⊑-≼ {q ⊕ [ ix 1 ]} {(q ⊕ [ ix 1 ]) ⊕ zs′} (zs′ , refl))

    noext : ∀ ys → (q ⊕ [ ix 1 ]) ⊕ zs′ ≡ (q ⊕ [ ix 0 ]) ⊕ ys → ⊥
    noext ys eq with ⊕-cancelˡ q (ix 1 ∷ zs′) (ix 0 ∷ ys) (trans (sym (⊕-assoc q [ ix 1 ] zs′)) (trans eq (⊕-assoc q [ ix 0 ] ys)))
    ... | ()

-- Below a row before another no row lies below: before it.
below-past : ∀ {y c} zs → (∀ l ls → c ≡ y ⊕ (l ∷ ls) → ⊥) → y ≺ c → (y ⊕ zs) ≺ c
below-past {y} {c} zs fl yc = Equivalence.from T-≡ (<ᵖ-apart y c zs (Equivalence.to T-≡ yc) noext)
  where
    noext : ∀ ys → c ≡ y ⊕ ys → ⊥
    noext []       eq = ≺-irrefl {y} (subst (y ≺_) (trans eq (⊕-identityʳ y)) yc)
    noext (l ∷ ls) eq = fl l ls eq

-- WHERE A READER JOINS: its first join of an annotated row leads that
-- row's block.
module Joins {X} {d : Den (AIE X)} {cs} (b : Bound d cs) (p : Pos) (ng : Nl.¬ Gap b p) where
  open Back b p ng using (A; IA; lr)

  -- The joins of a step lead its block.
  lr-first : ∀ st l {x₀ js₀} → proj₁ (proj₂ st) ≡ x₀ ∷ js₀ → ((((l ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) , out x₀) ∈ lr st l
  lr-first (_ , (_ , _)) l refl = here refl

  -- Where the reader's first join of a row stands.
  Jp : Pos → Pos
  Jp y = ((((y ⊕ [ sub p ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

  jp-⊑ : ∀ y → y ⊑ Jp y
  jp-⊑ y = ⊑-trans (⊑-trans (⊑-trans (⊑-trans (⊑-snoc⁺ y) (⊑-snoc⁺ _)) (⊑-snoc⁺ _)) (⊑-snoc⁺ _)) (⊑-snoc⁺ _)

  -- Below an annotated row before another: before it, the annotation
  -- being flat.
  ann-past : ∀ {y e c e′} zs → A y e → A c e′ → y ≺ c → (y ⊕ zs) ≺ c
  ann-past zs ay ac = below-past zs (λ l ls eq → InvAt.flat IA ay (subst (λ z′ → A z′ _) eq ac))

module JoinAt {X} {d : Den (AIE X)} {cs} (b : Bound d cs) (p : Pos) (ng : Nl.¬ Gap b p)
              {c} (ce : Ann b c end) (pc : p ≺ c) (rc : rootOf c ≡ rootOf p) (cov : Covered b)
              (none : ∀ {w r} → Ann b w (out (r , just (instEmit (mark begin) (nameOf c)))) → p ≺ w → w ≺ c → rootOf w ≡ rootOf c → ⊥)
              (k : Nl.¬ (Σ Pos λ yb → Back.O.E b p ng yb (out (instEmit (mark begin) (nameOf c))) × yb ≺ c × rootOf yb ≡ rootOf c)) where
  open Back b p ng using (A; D; z; Sc; IA; LA; fuD; module O; lr; src-end)
  open Joins b p ng using (lr-first; Jp; jp-⊑; ann-past)

  I : Pos
  I = nameOf c

  -- Below an annotated row before the end: before the end.
  jp-before : ∀ {y e} → A y e → y ≺ c → Jp y ≺ c
  jp-before {y} ay yc = at (jp-⊑ y)
    where
      at : y ⊑ Jp y → Jp y ≺ c
      at (zs , eq) = subst (_≺ c) (sym eq) (ann-past zs ay ce yc)

  -- A row between the subscription and the end is of the end's root.
  ic : instant c ≡ instant p
  ic = cong (λ { (i ∙ _) → i }) rc

  root-of : ∀ {y} → p ≺ y → y ≺ c → rootOf (Jp y) ≡ rootOf c
  root-of {y} py yc = at (jp-⊑ y)
    where
      at : y ⊑ Jp y → rootOf (Jp y) ≡ rootOf c
      at (zs , eq) = trans (cong rootOf eq) (trans (rootOf-ext y zs) (trans (root-inst {y} {p} (sandwich {p} {y} {c} py yc ic)) (sym rc)))

  oe : ∀ {x : AIE X} → out x ≡ end → ⊥
  oe ()

  -- The annotation's nothing lies before its end.
  mc : ∀ {m r} → A m (out (r , nothing)) → m ≺ c
  mc {m} am = [ (λ lt → lt) , (λ eq → ⊥-elim (oe (InvAt.func IA (subst (λ z′ → A z′ (out _)) eq am) ce))) ]′
                (≼-split {m} {c} (λ cm → pinby-vis tt (InvAt.quiet IA ce am cm)))

  -- The source's end is the annotated end's, named as it is.
  name-end : ∀ {w′} → Src b w′ end → nameOf w′ ≡ I
  name-end sw′ = trans (cong nameOf (sym (src-end (proj₂ (proj₂ (ann-end b ce))) sw′))) (sym (nameOf-rl (proj₁ (proj₂ (ann-end b ce)))))

  -- PAST THE FIRST ROW, THE ROUTES CLOSE TO THE END'S INSTANT: the
  -- source's end is covered.
  covered-at′ : ∀ {sc₁} scA {w′} → Met (Src b) (sc₁ ++ (scA ++ (w′ , end) ∷ []))
              → Σ ℕ λ kk → L.foldl count (cnt sc₁) (values (scA ++ (w′ , end) ∷ [])) ≡ (I , suc kk)
  covered-at′ {sc₁} scA {w′} mS =
    fin (cov (subst (Met (Src b)) (sym (++-assoc sc₁ scA ((w′ , end) ∷ []))) mS))
    where
      sw′ : Src b w′ end
      sw′ = proj₁ (run-row mS (∈-++⁺ʳ sc₁ (∈-++⁺ʳ scA (here refl))))

      chain : L.foldl count (cnt sc₁) (values (scA ++ (w′ , end) ∷ [])) ≡ cnt (sc₁ ++ scA)
      chain = trans (cong (L.foldl count (cnt sc₁)) (trans (values-++ scA ((w′ , end) ∷ [])) (++-identityʳ (values scA))))
                (trans (sym (foldl-++ count r₀ (values sc₁) (values scA))) (cong (L.foldl count r₀) (sym (values-++ sc₁ scA))))

      fin : (Σ ℕ λ kk → cnt (sc₁ ++ scA) ≡ (nameOf w′ , suc kk)) → Σ ℕ λ kk → L.foldl count (cnt sc₁) (values (scA ++ (w′ , end) ∷ [])) ≡ (I , suc kk)
      fin (kk , eqk) = kk , trans chain (trans eqk (cong (_, suc kk) (name-end sw′)))

  covered-at : ∀ {sc₁ sc₂ : List (Pos × Ev (IE X))} {m r ra₂} → Met (Src b) (sc₁ ++ sc₂) → ARows (cnt sc₁) (ra₂ ++ [ (m , out (r , nothing)) ]) sc₂
             → Σ ℕ λ kk → L.foldl count (cnt sc₁) (values sc₂) ≡ (I , suc kk)
  covered-at {sc₁} {sc₂} {ra₂ = ra₂} mS ar₂ = split (ar-split ra₂ ar₂)
    where
      split : (Σ _ λ scA → Σ _ λ scB → sc₂ ≡ scA ++ scB × ARows (L.foldl count (cnt sc₁) (values scA)) _ scB)
            → Σ ℕ λ kk → L.foldl count (cnt sc₁) (values sc₂) ≡ (I , suc kk)
      split (scA , _ , eq , ((_ , ann-none) ∷ᴬ []ᴬ)) =
        subst (λ S → Σ ℕ λ kk → L.foldl count (cnt sc₁) (values S) ≡ (I , suc kk)) (sym eq)
          (covered-at′ {sc₁} scA (subst (λ S → Met (Src b) (sc₁ ++ S)) eq mS))

  -- NO BEGIN OF THE INSTANT PAST THE CUT: its annotation would lie past
  -- the subscription, before the end, in the end's instant.
  nob : ∀ {m r ra₁ ra₂} {sc₁ sc₂ : List (Pos × Ev (IE X))} → A m (out (r , nothing)) → Met A ((ra₁ ++ ra₂) ++ [ (m , out (r , nothing)) ]) → Met (Src b) (sc₁ ++ sc₂)
      → (∀ {y e′} → (y , e′) ∈ ra₂ → p ≺ y) → ARows (cnt sc₁) (ra₂ ++ [ (m , out (r , nothing)) ]) sc₂
      → instEmit (mark begin) I ∈ values sc₂ → ⊥
  nob {m} {r} {ra₁} {ra₂} {sc₁} {sc₂} am mA mS b₂ ar₂ i = at (values-∈ sc₂ i)
    where
      at : (Σ Pos λ w₂ → (w₂ , out (instEmit (mark begin) I)) ∈ sc₂) → ⊥
      at (w₂ , i₂) = row (ar-in ar₂ i₂)
        where
          sw₂ : Src b w₂ (out (instEmit (mark begin) I))
          sw₂ = proj₁ (run-row mS (∈-++⁺ʳ sc₁ i₂))

          inxm : ∀ {y : Pos} {r′ : Routes} → _∈_ {A = Pos × Ev (AIE X)} (y , out (r′ , just (instEmit (mark begin) I))) [ (m , out (r , nothing)) ] → ⊥
          inxm (here ())
          inxm (there ())

          inr₂ : ∀ {y r′} → Rl y w₂ → (y , out (r′ , just (instEmit (mark begin) I))) ∈ ra₂ → ⊥
          inr₂ {y} ry j = none (proj₁ (run-row mA (∈-++⁺ˡ (∈-++⁺ʳ ra₁ j)))) (b₂ j)
                            (≺-trans {y} {m} {c} (before-last (ra₁ ++ ra₂) mA (∈-++⁺ʳ ra₁ j)) (mc am))
                            (root-inst {y} {c} (name-eq {y} {c} (trans (nameOf-rl ry) (sym (Held.named (Bound.held b) sw₂)))))

          row : (Σ Pos λ y → Σ Routes λ r′ → (y , out (r′ , just (instEmit (mark begin) I))) ∈ ra₂ ++ [ (m , out (r , nothing)) ] × Rl y w₂) → ⊥
          row (y , r′ , j , ry) = [ inr₂ ry , inxm ]′ (∈-++⁻ ra₂ j)

  -- THE READER'S FIRST JOIN, a begin of the instant: it lies below the
  -- row, before the end.
  at-first : ∀ {y₁ R} (c₁ : Routes) (me₁ : Maybe (IE X)) → A y₁ (out (c₁ , me₁)) → p ≺ y₁ → y₁ ≺ c
           → Met O.E (O.flatRows (scanRows joinStep z ((y₁ ⊕ [ sub p ] , out (c₁ , me₁)) ∷ R)))
           → ∀ {js₀} → proj₁ (proj₂ (joinStep z (c₁ , me₁))) ≡ instEmit (mark begin) I ∷ js₀ → ⊥
  at-first {y₁} c₁ me₁ ay py yc mO eq =
    k (Jp y₁ , proj₁ (run-row mO (∈-++⁺ˡ (lr-first (joinStep z (c₁ , me₁)) ((y₁ ⊕ [ sub p ]) ⊕ [ ix 1 ]) eq))) , jp-before ay yc , root-of py yc)

  -- Routes open for the instant at the first row: its joins begin it.
  open-row : ∀ {y₁ R} (c₁ : Routes) (me₁ : Maybe (IE X)) → A y₁ (out (c₁ , me₁)) → p ≺ y₁ → y₁ ≺ c
           → Met O.E (O.flatRows (scanRows joinStep z ((y₁ ⊕ [ sub p ] , out (c₁ , me₁)) ∷ R)))
           → (∀ x → me₁ ≡ just x → NoBegin x) → proj₁ c₁ ≡ I → 0 < proj₂ c₁ → ⊥
  open-row (m₁ , zero)  _         _  _  _  _  _  _    ()
  open-row {R = R} (m₁ , suc j) nothing   ay py yc mO _  refl _ = at-first {R = R} (m₁ , suc j) nothing ay py yc mO refl
  open-row {R = R} (m₁ , suc j) (just x₁) ay py yc mO nb refl _ = at-first {R = R} (m₁ , suc j) (just x₁) ay py yc mO (joins-open m₁ j x₁ (nb x₁ refl))

  -- A first row the source wrapped: a begin of another instant closes
  -- the routes, so one of the end's follows; any other leaves them open.
  on-just : ∀ {y₁ R w₁ sc₂′ kk} (c₁ : Routes) (x₁ : IE X) → A y₁ (out (c₁ , just x₁)) → p ≺ y₁ → y₁ ≺ c
          → Met O.E (O.flatRows (scanRows joinStep z ((y₁ ⊕ [ sub p ] , out (c₁ , just x₁)) ∷ R)))
          → L.foldl count c₁ (values ((w₁ , out x₁) ∷ sc₂′)) ≡ (I , suc kk)
          → (instEmit (mark begin) I ∈ values ((w₁ , out x₁) ∷ sc₂′) → ⊥) → ⊥
  on-just {R = R} {w₁} {sc₂′} c₁ x₁ ay py yc mO eqV nb′ = [ isb , notb ]′ (begin-or x₁)
    where
      isb : (Σ Pos λ n → x₁ ≡ instEmit (mark begin) n) → ⊥
      isb (n , eqn) = [ (λ i → nb′ (there i)) , named ]′ (rise (count c₁ x₁) (values sc₂′) eqV)
        where
          named : proj₁ (count c₁ x₁) ≡ I × 0 < proj₂ (count c₁ x₁) → ⊥
          named (e′ , _) = nb′ (here (trans (cong (λ n′ → instEmit (mark begin) n′) (sym nI)) (sym eqn)))
            where
              nI : n ≡ I
              nI = trans (sym (begin-name {X} c₁ n)) (trans (cong (λ x → proj₁ (count {X} c₁ x)) (sym eqn)) e′)

      notb : NoBegin x₁ → ⊥
      notb nbx = [ nb′ , (λ (e′ , pos) → open-row {R = R} c₁ (just x₁) ay py yc mO (λ { _ refl → nbx }) e′ pos) ]′ (rise c₁ (values ((w₁ , out x₁) ∷ sc₂′)) eqV)

  -- The reader's rows past the cut, then its end.
  met-E : ∀ {m r ra₁ ra₂} → A m (out (r , nothing)) → p ≺ m → Met A ((ra₁ ++ ra₂) ++ [ (m , out (r , nothing)) ])
        → (∀ {y e′} → (y , e′) ∈ ra₁ → y ≼ p) → (∀ {y e′} → (y , e′) ∈ ra₂ → p ≺ y)
        → Met O.E (O.flatRows (scanRows joinStep z (L.map (mvh p) (ra₂ ++ [ (m , out (r , nothing)) ]) ++ [ (c ⊕ [ sub p ] , end) ])))
  met-E {m} {r} {ra₁} {ra₂} am pm mA b₁ b₂ = O.flat-in mSc
    where
      xm = (m , out (r , nothing))
      H = L.map (mvh p) (ra₂ ++ [ xm ])

      pc′ : ∀ {c′} → A c′ end → c ≼ c′
      pc′ ce′ lt = pinby-vis tt (InvAt.quiet IA ce′ ce lt)

      least : ∀ {k′ e′} → A k′ e′ → Visible e′ → m ≺ k′ → c ≼ k′
      least {e′ = out _} ak _ mk = ⊥-elim (ann-last b am ak mk)
      least {e′ = end}   ak _ _  = pc′ ak
      least {e′ = skip}  _ () _
      least {e′ = pin _} _ () _

      endrow : Run A (just m) ((c , end) ∷ [])
      endrow = (((ce , pc′) , entered-few (ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b)) (Bound.at b ⊕ [ ix 1 ]) (λ {k′} {e′} → tt) ce) , tt , mc am , least) ∷ []

      mA⁺ : Met A (ra₁ ++ ((ra₂ ++ [ xm ]) ++ [ (c , end) ]))
      mA⁺ = subst (Met A) (trans (cong (_++ [ (c , end) ]) (++-assoc ra₁ ra₂ [ xm ])) (++-assoc ra₁ (ra₂ ++ [ xm ]) [ (c , end) ]))
              (run-++ mA (subst (λ c′ → Run A c′ ((c , end) ∷ [])) (sym (cursor-snoc nothing (ra₁ ++ ra₂))) endrow))

      one : ∀ {q′} → p ≺ q′ → ∀ {y e′} {x : Ev (AIE X)} → (y , e′) ∈ [ (q′ , x) ] → p ≺ y
      one pq (here refl) = pq
      one pq (there ())

      past : ∀ {y e′} → (y , e′) ∈ (ra₂ ++ [ xm ]) ++ [ (c , end) ] → p ≺ y
      past i = [ (λ j → [ b₂ , one pm ]′ (∈-++⁻ ra₂ j)) , one pc ]′ (∈-++⁻ (ra₂ ++ [ xm ]) i)

      mD : Met (enter D p) (H ++ [ (c ⊕ [ sub p ] , end) ])
      mD = subst (Met (enter D p)) (map-++ (mvh p) (ra₂ ++ [ xm ]) [ (c , end) ]) (late-in LA p mA⁺ b₁ past)

      ig = ScanLayer.in-go joinStep z D p fuD ScanLayer.none mD

      mSc : Met (enter Sc p) (scanRows joinStep z (H ++ [ (c ⊕ [ sub p ] , end) ]))
      mSc = subst (Met (enter Sc p)) (proj₂ (proj₂ (proj₂ (proj₂ ig)))) (proj₁ (proj₂ ig))

  -- The first annotated row past the cut: the nothing, or a row before it.
  first : ∀ {m r ra₁ ra₂} {sc₁ sc₂ : List (Pos × Ev (IE X))} → A m (out (r , nothing)) → p ≺ m → Met A ((ra₁ ++ ra₂) ++ [ (m , out (r , nothing)) ])
        → (∀ {y e′} → (y , e′) ∈ ra₂ → p ≺ y) → ARows (cnt sc₁) (ra₂ ++ [ (m , out (r , nothing)) ]) sc₂
        → (Σ ℕ λ kk → L.foldl count (cnt sc₁) (values sc₂) ≡ (I , suc kk))
        → (instEmit (mark begin) I ∈ values sc₂ → ⊥)
        → Met O.E (O.flatRows (scanRows joinStep z (L.map (mvh p) (ra₂ ++ [ (m , out (r , nothing)) ]) ++ [ (c ⊕ [ sub p ] , end) ])))
        → ⊥
  first {ra₂ = []} {sc₁ = sc₁} am pm mA b₂ ((_ , ann-none) ∷ᴬ []ᴬ) (kk , eqV) nb′ mO =
    [ (λ ()) , (λ (e′ , pos) → open-row {R = [ (c ⊕ [ sub p ] , end) ]} (cnt sc₁) nothing am pm (mc am) mO (λ (x : IE X) ()) e′ pos) ]′ (rise {X} (cnt sc₁) [] eqV)
  first {m} {r} {ra₁} {(y₁ , e₁) ∷ ra₂′} {sc₁} {sc₂} am pm mA b₂ ((_ , ann-none) ∷ᴬ _) (kk , eqV) nb′ mO =
    [ nb′ , (λ (e′ , pos) → open-row {R = R} (cnt sc₁) nothing ay (b₂ (here refl)) yc mO (λ (x : IE X) ()) e′ pos) ]′ (rise (cnt sc₁) (values sc₂) eqV)
    where
      R = L.map (mvh p) (ra₂′ ++ [ (m , out (r , nothing)) ]) ++ [ (c ⊕ [ sub p ] , end) ]
      ay = proj₁ (run-row mA (∈-++⁺ˡ (∈-++⁺ʳ ra₁ (here refl))))
      yc = ≺-trans {y₁} (before-last (ra₁ ++ (y₁ , e₁) ∷ ra₂′) mA (∈-++⁺ʳ ra₁ (here refl))) (mc am)
  first {m} {r} {ra₁} {(y₁ , e₁) ∷ ra₂′} {sc₁} am pm mA b₂ (_∷ᴬ_ {w = w₁} {sc = sc₂′} (_ , ann-just {x₁}) _) (kk , eqV) nb′ mO =
    on-just {R = R} {w₁} {sc₂′} (cnt sc₁) x₁ ay (b₂ (here refl)) yc mO eqV nb′
    where
      R = L.map (mvh p) (ra₂′ ++ [ (m , out (r , nothing)) ]) ++ [ (c ⊕ [ sub p ] , end) ]
      ay = proj₁ (run-row mA (∈-++⁺ˡ (∈-++⁺ʳ ra₁ (here refl))))
      yc = ≺-trans {y₁} (before-last (ra₁ ++ (y₁ , e₁) ∷ ra₂′) mA (∈-++⁺ʳ ra₁ (here refl))) (mc am)

  run₃ : ∀ {m r ra₁ ra₂ sc} → A m (out (r , nothing)) → p ≺ m → Met A ((ra₁ ++ ra₂) ++ [ (m , out (r , nothing)) ]) → Met (Src b) sc
       → (∀ {y e′} → (y , e′) ∈ ra₁ → y ≼ p) → (∀ {y e′} → (y , e′) ∈ ra₂ → p ≺ y)
       → (Σ _ λ sc₁ → Σ _ λ sc₂ → sc ≡ sc₁ ++ sc₂ × ARows (cnt sc₁) (ra₂ ++ [ (m , out (r , nothing)) ]) sc₂) → ⊥
  run₃ am pm mA mS b₁ b₂ (sc₁ , sc₂ , refl , ar₂) =
    first {sc₁ = sc₁} am pm mA b₂ ar₂ (covered-at {sc₁ = sc₁} mS ar₂) (nob {sc₁ = sc₁} am mA mS b₂ ar₂) (met-E am pm mA b₁ b₂)

  run₂ : ∀ {m r ra} → A m (out (r , nothing)) → p ≺ m → Met A (ra ++ [ (m , out (r , nothing)) ])
       → (Σ _ λ sc → Met (Src b) sc × ARows r₀ (ra ++ [ (m , out (r , nothing)) ]) sc)
       → (Σ _ λ ra₁ → Σ _ λ ra₂ → ra ≡ ra₁ ++ ra₂ × (∀ {y e′} → (y , e′) ∈ ra₁ → y ≼ p) × (∀ {y e′} → (y , e′) ∈ ra₂ → p ≺ y))
       → ⊥
  run₂ {m} {r} am pm mA (sc , mS , ar) (ra₁ , ra₂ , refl , b₁ , b₂) =
    run₃ am pm mA mS b₁ b₂ (ar-split ra₁ (subst (λ R → ARows r₀ R sc) (++-assoc ra₁ ra₂ [ (m , out (r , nothing)) ]) ar))

  run₁ : ∀ {m r} → A m (out (r , nothing)) → p ≺ m → (Σ _ λ ra → Met A (ra ++ [ (m , out (r , nothing)) ])) → ⊥
  run₁ am pm (ra , mA) = run₂ am pm mA (ann-src b mA) (cut p ra (run-prefix ra mA))

  result : ⊥
  result = ann-gap b p ng ce pc λ (m , r , am , pm) → run₁ am pm (ann-run b am)

-- A READER WITH NO BEGIN TO SHOW BETWEEN ITS SUBSCRIPTION AND ITS BINDER'S
-- END IN ITS OWN INSTANT, that end covered, REPLAYS ONE BEFORE THAT END.
join-begun : ∀ {X} {d : Den (AIE X)} {cs} (b : Bound d cs) p (ng : Nl.¬ Gap b p) {c} → Ann b c end → p ≺ c → rootOf c ≡ rootOf p
           → Covered b
           → (∀ {w r} → Ann b w (out (r , just (instEmit (mark begin) (nameOf c)))) → p ≺ w → w ≺ c → rootOf w ≡ rootOf c → ⊥)
           → Nl.¬ Nl.¬ Σ Pos λ yb → Back.O.E b p ng yb (out (instEmit (mark begin) (nameOf c))) × yb ≺ c × rootOf yb ≡ rootOf c
join-begun b p ng ce pc rc cov none k = JoinAt.result b p ng ce pc rc cov none k

-- An annotation's first and last rows, read back to their source rows.
ar-head : ∀ {X} {c y₁ e ra} {sc : List (Pos × Ev (IE X))} → ARows c ((y₁ , e) ∷ ra) sc
        → Σ Pos λ w₁ → Σ (Ev (IE X)) λ ew → Σ (Maybe (IE X)) λ me → Σ _ λ sc′
          → sc ≡ (w₁ , ew) ∷ sc′ × e ≡ out (c , me) × Rl y₁ w₁ × AnnEv me ew
ar-head ((rl , an) ∷ᴬ _) = _ , _ , _ , _ , refl , refl , rl , an

ar-last : ∀ {X} {c} ra {m a} {sc : List (Pos × Ev (IE X))} → ARows c (ra ++ [ (m , out a) ]) sc
        → Σ _ λ mid → Σ Pos λ wm → Σ (Ev (IE X)) λ em → sc ≡ mid ++ [ (wm , em) ] × Rl m wm
          × Σ Routes λ r → Σ (Maybe (IE X)) λ me → a ≡ (r , me) × AnnEv me em
ar-last []       ((rl , an) ∷ᴬ []ᴬ) = [] , _ , _ , refl , rl , _ , _ , refl , an
ar-last (_ ∷ ra) ((rl , an) ∷ᴬ ar) with ar-last ra ar
... | mid , wm , em , refl , rm , r , me , eq , anm = _ ∷ mid , wm , em , refl , rm , r , me , eq , anm

nothing-just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
nothing-just ()

-- A row a reader leaves on is no begin.
shuts-nb : ∀ {X} {v : IE X} → Shuts v → NoBegin v
shuts-nb s-value _ ()
shuts-nb s-done  _ ()

out-me : ∀ {X} {r r′ : Routes} {me me′ : Maybe (IE X)} → _≡_ {A = Ev (AIE X)} (out (r , me)) (out (r′ , me′)) → me ≡ me′
out-me refl = refl

-- An end's subscription lies past no row that is not below it.
no-last : ∀ {p c} → p ≺ c → (c ⊕ [ sub p ]) ⊑ (p ⊕ [ last ]) → ⊥
no-last {p} {c} pc hl with ⊑-cmp c p (⊑-trans {c} {c ⊕ [ sub p ]} {p ⊕ [ last ]} (⊑-snoc⁺ c) hl) (⊑-snoc⁺ p)
... | inj₁ cp = ⊑-≼ cp pc
... | inj₂ (zs , eqc) =
  clash zs (proj₁ hl) (⊕-cancelˡ p [ last ] (zs ++ sub p ∷ proj₁ hl)
    (trans (proj₂ hl) (trans (cong (λ v → (v ⊕ [ sub p ]) ⊕ proj₁ hl) eqc)
      (trans (⊕-assoc (p ⊕ zs) [ sub p ] (proj₁ hl)) (⊕-assoc p zs (sub p ∷ proj₁ hl))))))
  where
    clash : ∀ zs ws → [ last ] ≡ zs ++ sub p ∷ ws → ⊥
    clash []          _ ()
    clash (_ ∷ [])    _ ()
    clash (_ ∷ _ ∷ _) _ ()

-- The joins of open routes, at a row that is no begin: a begin of their
-- instant first.
first-joins : ∀ {X} m₁ j (me₁ : Maybe (IE X)) → (∀ x → me₁ ≡ just x → NoBegin x)
            → Σ (List (IE X)) λ js₀ → proj₁ (proj₂ (joinStep (true , ([] , [])) ((m₁ , suc j) , me₁))) ≡ instEmit (mark begin) m₁ ∷ js₀
first-joins m₁ j nothing  _  = _ , refl
first-joins m₁ j (just x) nb = _ , joins-open m₁ j x (nb x refl)

-- One list's cons, read as another's snoc: the head is the last, or the
-- last follows it.
head-last : ∀ {A : Set} {u v : A} {T} mid → u ∷ T ≡ mid ++ [ v ] → u ≡ v ⊎ v ∈ T
head-last []        eq = inj₁ (∷-injectiveˡ eq)
head-last (_ ∷ mid) eq = inj₂ (subst (_ ∈_) (sym (∷-injectiveʳ eq)) (∈-++⁺ʳ mid (here refl)))

-- A member of a list cut at an element: before it, it, or after it.
cut-at : ∀ {A : Set} {x : A} xs {u} us → x ∈ xs ++ u ∷ us → (x ∈ xs ⊎ x ≡ u) ⊎ x ∈ us
cut-at xs us i = after (∈-++⁻ xs i)
  where
    after : _ → _
    after (inj₁ i₁)         = inj₁ (inj₁ i₁)
    after (inj₂ (here eq))  = inj₁ (inj₂ eq)
    after (inj₂ (there i₂)) = inj₂ i₂

module Late {X} {d : Den (AIE X)} {cs} (b : Bound d cs) (p : Pos) (ng : Nl.¬ Gap b p) {c e₀} (ac₀ : Ann b c e₀) (pc : p ≺ c)
            {w e₁ ys} (wc : w ⊑ c) (sw : Src b w e₁) (sy : Src b ys (out (instEmit (mark begin) (nameOf w))))
            (ysw : ys ≺ w) (ks : KeptTo (Src b) ys w e₁) (np : Nl.¬ (p ≺ ys))
            {y e} (hz : (c ⊕ [ sub p ]) ⊑ y) (lv : Leaves e) (ty : enter (RD d) p y e) where
  open Back b p ng using (A; D; z; IA; IS; module O; src-end)
  open Joins b p ng using (lr-first; Jp; jp-⊑; ann-past)
  module Sh = Show b p ng

  I : Pos
  I = nameOf w

  cy : c ⊑ y
  cy = ⊑-trans {c} {c ⊕ [ sub p ]} {y} (⊑-snoc⁺ c) hz

  ny : nameOf y ≡ I
  ny = nameOf-rl (Rl-trans cy wc)

  -- Where the reader emits a row's value.
  Em : Pos → ℕ → Pos
  Em q j = ((((q ⊕ [ sub p ]) ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) ⊕ [ ix j ]

  em-⊑ : ∀ q j → q ⊑ Em q j
  em-⊑ q j = ⊑-trans (⊑-trans (⊑-trans (⊑-trans (⊑-snoc⁺ q) (⊑-snoc⁺ _)) (⊑-snoc⁺ _)) (⊑-snoc⁺ _)) (⊑-snoc⁺ _)

  -- A row's first join leads its emits.
  jp-em : ∀ q j → Jp q ≺ Em q j
  jp-em q j = subst (Jp q ≺_) (sym (⊕-assoc (Q ⊕ [ ix 1 ]) [ ix 1 ] [ ix j ]))
                (subst (_≺ ((Q ⊕ [ ix 1 ]) ⊕ (ix 1 ∷ ix j ∷ []))) (sym (⊕-assoc (Q ⊕ [ ix 0 ]) [ ix 1 ] [ ix 0 ]))
                  (ix-before Q (ix 1 ∷ ix 0 ∷ []) (ix 1 ∷ ix j ∷ [])))
    where
      Q : Pos
      Q = (q ⊕ [ sub p ]) ⊕ [ ix 1 ]

  Goal : Set
  Goal = Σ Pos λ q → Σ (AIE X) λ a → Ann b q (out a) × p ≺ q × q ≼ c × nameOf q ≡ I
           × Σ Pos λ yb → q ⊑ yb × enter (RD d) p yb (out (instEmit (mark begin) (nameOf y))) × yb ≺ y

  -- Below an annotated row before the row: before the reader's.
  below : ∀ {q e′ e″ yb} → A c e″ → A q e′ → q ⊑ yb → q ≺ c → yb ≺ y
  below {q} ac aq (zs , refl) qc = ≺-≼-≺ {q ⊕ zs} {c} {y} (ann-past zs aq ac qc) (⊑-≼ cy)

  -- An annotated row above the reader's is the row.
  at-c : ∀ {q e′ e″} → A c e″ → A q e′ → q ⊑ y → c ≡ q
  at-c {q} ac aq qy = [ same-lead IA ac aq , (λ le → sym (same-lead IA aq ac le)) ]′ (⊑-cmp c q cy qy)

  oe : ∀ {x : AIE X} → out x ≡ end → ⊥
  oe ()

  -- THE READER'S ROW BELOW THE ROW ITSELF is an emit of a value it holds,
  -- no begin.
  y-at : ∀ {r₀ me₀ e′} → A c (out (r₀ , me₀)) → Leaves e′ → enter (RD d) p y e′
       → Σ (IE X) λ v → me₀ ≡ just v × NoBegin v × Σ ℕ λ j → y ≡ Em c j
  y-at ac (lv-out sh) ty′ with read-emit b p ty′ (shuts-nb sh)
  ... | q₁ , r′ , aq , _ , j , eq = _ , out-me (InvAt.func IA ac (subst (λ v → A v _) (sym cq) aq)) , shuts-nb sh , j , trans eq (cong (λ v → Em v j) (sym cq))
    where
      cq : c ≡ q₁
      cq = at-c ac aq (subst (q₁ ⊑_) (sym eq) (em-⊑ q₁ j))
  y-at ac lv-end ty′ with read-end-at b p ty′
  ... | inj₂ eq = ⊥-elim (no-last pc (subst ((c ⊕ [ sub p ]) ⊑_) eq hz))
  ... | inj₁ (c′ , ce′ , _ , eq) = ⊥-elim (oe (InvAt.func IA ac (subst (λ v → A v end) (sym (at-c ac ce′ ([ sub p ] , eq))) ce′)))

  -- Source rows past the cut answering an annotated row past it.
  Same : Pos → AIE X → Set
  Same m a = ∀ {wm r me em} → a ≡ (r , me) → Rl m wm → AnnEv me em → Src b wm em → wm ≡ w

  -- THE FIRST ANNOTATED ROW PAST THE CUT, read back to a source row past
  -- the kept begin or at it, shows the begin, or joins it.
  first : ∀ {y₁ me₁ w₁ ew sc₁ sc₂′ mid R} → A y₁ (out (cnt sc₁ , me₁)) → p ≺ y₁ → y₁ ≼ c → Rl y₁ w₁ → AnnEv me₁ ew
        → Met (Src b) (sc₁ ++ (w₁ , ew) ∷ sc₂′) → (w₁ , ew) ∷ sc₂′ ≡ mid ++ [ (w , e₁) ]
        → Met O.E (O.flatRows (scanRows joinStep z ((y₁ ⊕ [ sub p ] , out (cnt sc₁ , me₁)) ∷ R)))
        → Goal
  first {y₁} {me₁} {w₁} {ew} {sc₁} {sc₂′} {mid} ay py yc rl an mS eqm mO = route me₁ an refl
    where
      sw₁ : Src b w₁ ew
      sw₁ = proj₁ (run-row mS (∈-++⁺ʳ sc₁ (here refl)))

      wIn : (w , e₁) ∈ sc₁ ++ (w₁ , ew) ∷ sc₂′
      wIn = ∈-++⁺ʳ sc₁ (subst ((w , e₁) ∈_) (sym eqm) (∈-++⁺ʳ mid (here refl)))

      -- Past the first row's source row, a row past the row.
      past-y₁ : w₁ ≺ ys → y₁ ≺ ys
      past-y₁ lt = subst (_≺ ys) (sym (proj₂ rl)) (below-past (proj₁ rl) (λ l ls eq′ → InvAt.flat IS sw₁ (subst (λ v → Src b v _) eq′ sy)) lt)

      Ys : Set
      Ys = (ys , out (instEmit (mark begin) I)) ∈ sc₁ ⊎ ys ≡ w₁

      ys-cut : ∀ {e″} → ((ys , e″) ∈ sc₁ ⊎ (ys , e″) ≡ (w₁ , ew)) ⊎ (ys , e″) ∈ sc₂′ → Ys
      ys-cut (inj₁ (inj₁ i₁)) = inj₁ (subst (λ v → (ys , v) ∈ sc₁) (InvAt.func IS (proj₁ (run-row mS (∈-++⁺ˡ i₁))) sy) i₁)
      ys-cut (inj₁ (inj₂ eq)) = inj₂ (cong proj₁ eq)
      ys-cut (inj₂ i₂)        = ⊥-elim (np (≺-trans {p} {y₁} {ys} py (past-y₁ (after-in sc₁ mS i₂))))

      ys-in : Σ (Ev (IE X)) (λ e″ → (ys , e″) ∈ sc₁ ++ (w₁ , ew) ∷ sc₂′) → Ys
      ys-in (_ , i) = ys-cut (cut-at sc₁ sc₂′ i)

      ys-at : Ys
      ys-at = ys-in (run-has-ex mS sy tt tt (λ wy → ≺-irrefl {ys} (≺-trans {ys} {w} {ys} ysw wy)) wIn)

      iw : instant w ≡ instant ys
      iw = name-eq {w} {ys} (Held.named (Bound.held b) sy)

      w-name : (w₁ , ew) ≡ (w , e₁) ⊎ (w , e₁) ∈ sc₂′ → ys ≺ w₁ → nameOf w₁ ≡ I
      w-name (inj₁ eq) _   = cong (λ u → nameOf (proj₁ u)) eq
      w-name (inj₂ i) ysw₁ = cong nm (trans (root-inst {w₁} {ys} (sandwich {ys} {w₁} {w} ysw₁ (after-in sc₁ mS i) iw)) (sym (root-inst {w} {ys} iw)))

      w-at : Ys → nameOf w₁ ≡ I
      w-at (inj₁ i₁) = w-name (head-last mid eqm) (run-order sc₁ mS i₁ (here refl))
      w-at (inj₂ eq) = trans (cong nameOf (sym eq)) (sym (Held.named (Bound.held b) sy))

      wI : nameOf w₁ ≡ I
      wI = w-at ys-at

      nq : nameOf y₁ ≡ I
      nq = trans (nameOf-rl rl) wI

      -- Before the reader's row: below the row's past, or its emits.
      before : ∀ {yb} → y₁ ⊑ yb → (∀ {v} → me₁ ≡ just v → NoBegin v → ∀ j → y ≡ Em y₁ j → yb ≺ y) → yb ≺ y
      before {yb} yv at = split (≼-split {y₁} {c} yc)
        where
          fin : y₁ ≡ c → (Σ (IE X) λ v → me₁ ≡ just v × NoBegin v × Σ ℕ λ j → y ≡ Em c j) → yb ≺ y
          fin eq (v , ev , nb , j , ye) = at ev nb j (trans ye (cong (λ v′ → Em v′ j) (sym eq)))

          split : y₁ ≺ c ⊎ y₁ ≡ c → yb ≺ y
          split (inj₁ lt) = below ac₀ ay yv lt
          split (inj₂ eq) = fin eq (y-at (subst (λ v → A v _) eq ay) lv ty)

      -- A begin the row shows.
      shown : ∀ {n} → me₁ ≡ just (instEmit (mark begin) n) → Src b w₁ (out (instEmit (mark begin) n)) → Goal
      shown {n} refl sb = y₁ , _ , ay , py , yc , nq , Em y₁ 0 , em-⊑ y₁ 0 , tb ,
                          before (em-⊑ y₁ 0) (λ ev nb _ _ → ⊥-elim (nb n (sym (just-injective ev))))
        where
          nI : n ≡ nameOf y
          nI = trans (Held.named (Bound.held b) sb) (trans wI (sym ny))

          tb : enter (RD d) p (Em y₁ 0) (out (instEmit (mark begin) (nameOf y)))
          tb = subst (λ n′ → enter (RD d) p (Em y₁ 0) (out (instEmit (mark begin) n′))) nI (to-rd b p ng (Sh.val-row py ay))

      -- The routes held open at the row: its joins begin the instant.
      joined : (∀ x → me₁ ≡ just x → NoBegin x) → Goal
      joined nbm = y₁ , _ , ay , py , yc , nq , Jp y₁ , jp-⊑ y₁ , tb ,
                   before (jp-⊑ y₁) (λ {v} ev _ j ye → subst (Jp y₁ ≺_) (sym ye) (jp-em y₁ j))
        where
          shut : AnnEv me₁ ew → ew ≡ out (instEmit (mark begin) I) → ⊥
          shut ann-just refl = nbm _ refl I refl
          shut ann-none ()

          y-in : Ys → (ys , out (instEmit (mark begin) I)) ∈ sc₁
          y-in (inj₁ i₁) = i₁
          y-in (inj₂ eq) = ⊥-elim (shut an (InvAt.func IS sw₁ (subst (λ v → Src b v _) eq sy)))

          yin : (ys , out (instEmit (mark begin) I)) ∈ sc₁
          yin = y-in ys-at

          mS″ : Met (Src b) ((sc₁ ++ mid) ++ [ (w , e₁) ])
          mS″ = subst (Met (Src b)) (sym (++-assoc sc₁ mid [ (w , e₁) ])) (subst (λ S → Met (Src b) (sc₁ ++ S)) eqm mS)

          kk : Σ ℕ λ k → cnt sc₁ ≡ (I , suc k)
          kk = kept-open b sy ks sc₁ mid mS″ yin

          js : Σ (List (IE X)) λ js₀ → proj₁ (proj₂ (joinStep z (cnt sc₁ , me₁))) ≡ instEmit (mark begin) I ∷ js₀
          js = subst (λ c₁ → Σ (List (IE X)) λ js₀ → proj₁ (proj₂ (joinStep z (c₁ , me₁))) ≡ instEmit (mark begin) I ∷ js₀)
                 (sym (proj₂ kk)) (first-joins I (proj₁ kk) me₁ nbm)

          tb : enter (RD d) p (Jp y₁) (out (instEmit (mark begin) (nameOf y)))
          tb = subst (λ n′ → enter (RD d) p (Jp y₁) (out (instEmit (mark begin) n′))) (sym ny)
                 (to-rd b p ng (proj₁ (run-row mO (∈-++⁺ˡ (lr-first (joinStep z (cnt sc₁ , me₁)) ((y₁ ⊕ [ sub p ]) ⊕ [ ix 1 ]) (proj₂ js))))))

      sorted : ∀ {x} → me₁ ≡ just x → Src b w₁ (out x) → (Σ Pos λ n → x ≡ instEmit (mark begin) n) ⊎ NoBegin x → Goal
      sorted eq sx (inj₁ (n , refl)) = shown eq sx
      sorted eq _  (inj₂ nbx)        = joined λ x′ e′ → subst NoBegin (just-injective (trans (sym eq) e′)) nbx

      route : ∀ m′ → AnnEv m′ ew → me₁ ≡ m′ → Goal
      route nothing  _ eq = joined λ x e′ → ⊥-elim (nothing-just (trans (sym eq) e′))
      route (just x) ann-just eq = sorted eq sw₁ (begin-or x)


  -- The annotation's run to the row, cut at the subscription, read back.
  run₃ : ∀ {m a ra₁ ra₂ sc₁ sc₂} → A m (out a) → p ≺ m → m ≼ c → Same m a → Met A ((ra₁ ++ ra₂) ++ [ (m , out a) ])
       → Met (Src b) (sc₁ ++ sc₂) → (∀ {y′ e′} → (y′ , e′) ∈ ra₁ → y′ ≼ p) → (∀ {y′ e′} → (y′ , e′) ∈ ra₂ → p ≺ y′)
       → ARows (cnt sc₁) (ra₂ ++ [ (m , out a) ]) sc₂ → Goal
  run₃ {m} {a} {ra₁} {ra₂} {sc₁} {sc₂} am pm mc same mA mS b₁ b₂ ar₂ = go (hd ra₂ b₂ mA) (ar-last ra₂ ar₂)
    where
      hd : ∀ ra₂′ → (∀ {y′ e′} → (y′ , e′) ∈ ra₂′ → p ≺ y′) → Met A ((ra₁ ++ ra₂′) ++ [ (m , out a) ])
         → Σ Pos λ y₁ → Σ (Ev (AIE X)) λ e′ → Σ _ λ rest → ra₂′ ++ [ (m , out a) ] ≡ (y₁ , e′) ∷ rest × p ≺ y₁ × y₁ ≼ m
      hd []                _   _   = m , out a , [] , refl , pm , ≼-refl {m}
      hd ((y₁ , e′) ∷ ra′) b₂′ mA′ = y₁ , e′ , ra′ ++ [ (m , out a) ] , refl , b₂′ (here refl) ,
                                      ≺→≼ {y₁} {m} (before-last (ra₁ ++ (y₁ , e′) ∷ ra′) mA′ (∈-++⁺ʳ ra₁ (here refl)))

      go : (Σ Pos λ y₁ → Σ (Ev (AIE X)) λ e′ → Σ _ λ rest → ra₂ ++ [ (m , out a) ] ≡ (y₁ , e′) ∷ rest × p ≺ y₁ × y₁ ≼ m)
         → (Σ _ λ mid → Σ Pos λ wm → Σ (Ev (IE X)) λ em → sc₂ ≡ mid ++ [ (wm , em) ] × Rl m wm
              × Σ Routes λ r → Σ (Maybe (IE X)) λ me → a ≡ (r , me) × AnnEv me em)
         → Goal
      go (y₁ , e′ , rest , eqL , py , ym) (mid , wm , em , eqs , rlm , r , me , eqa , anm) = at (ar-head ar₂′)
        where
          wmIn : (wm , em) ∈ sc₁ ++ sc₂
          wmIn = ∈-++⁺ʳ sc₁ (subst ((wm , em) ∈_) (sym eqs) (∈-++⁺ʳ mid (here refl)))

          swm : Src b wm em
          swm = proj₁ (run-row mS wmIn)

          wmw : wm ≡ w
          wmw = same eqa rlm anm swm

          eme : em ≡ e₁
          eme = InvAt.func IS (subst (λ v → Src b v em) wmw swm) sw

          eqs′ : sc₂ ≡ mid ++ [ (w , e₁) ]
          eqs′ = trans eqs (cong₂ (λ u v → mid ++ [ (u , v) ]) wmw eme)

          ar₂′ : ARows (cnt sc₁) ((y₁ , e′) ∷ rest) sc₂
          ar₂′ = subst (λ L′ → ARows (cnt sc₁) L′ sc₂) eqL ar₂

          y₁In : (y₁ , e′) ∈ (ra₁ ++ ra₂) ++ [ (m , out a) ]
          y₁In = subst ((y₁ , e′) ∈_) (sym (++-assoc ra₁ ra₂ [ (m , out a) ])) (∈-++⁺ʳ ra₁ (subst ((y₁ , e′) ∈_) (sym eqL) (here refl)))

          mD : Met (enter D p) (L.map (mvh p) (ra₂ ++ [ (m , out a) ]))
          mD = subst (Met (enter D p)) (sym (map-++ (mvh p) ra₂ [ (m , out a) ])) (Sh.hot-run b₁ b₂ pm mA)

          at : (Σ Pos λ w₁ → Σ (Ev (IE X)) λ ew → Σ (Maybe (IE X)) λ me₁ → Σ _ λ sc₂′
                 → sc₂ ≡ (w₁ , ew) ∷ sc₂′ × e′ ≡ out (cnt sc₁ , me₁) × Rl y₁ w₁ × AnnEv me₁ ew) → Goal
          at (w₁ , ew , me₁ , sc₂′ , eqsc , eqe , rl , an) =
            first {R = L.map (mvh p) rest} (subst (A y₁) eqe (proj₁ (run-row mA y₁In))) py (≼-trans {y₁} {m} {c} ym mc) rl an
              (subst (λ S → Met (Src b) (sc₁ ++ S)) eqsc mS) (trans (sym eqsc) eqs′)
              (O.flat-in (Sh.scan-run (subst (Met (enter D p)) (trans (cong (L.map (mvh p)) eqL) (cong (λ e″ → (y₁ ⊕ [ sub p ] , e″) ∷ L.map (mvh p) rest) eqe)) mD)))

  run₂ : ∀ {m a ra} → A m (out a) → p ≺ m → m ≼ c → Same m a → Met A (ra ++ [ (m , out a) ])
       → (Σ _ λ sc → Met (Src b) sc × ARows r₀ (ra ++ [ (m , out a) ]) sc)
       → (Σ _ λ ra₁ → Σ _ λ ra₂ → ra ≡ ra₁ ++ ra₂ × (∀ {y′ e′} → (y′ , e′) ∈ ra₁ → y′ ≼ p) × (∀ {y′ e′} → (y′ , e′) ∈ ra₂ → p ≺ y′))
       → Goal
  run₂ {m} {a} am pm mc same mA (sc , mS , ar) (ra₁ , ra₂ , refl , b₁ , b₂) with ar-split ra₁ (subst (λ R → ARows r₀ R sc) (++-assoc ra₁ ra₂ [ (m , out a) ]) ar)
  ... | sc₁ , sc₂ , refl , ar₂ = run₃ {ra₁ = ra₁} {ra₂} {sc₁} am pm mc same mA mS b₁ b₂ ar₂

  run₁ : ∀ {m a} → A m (out a) → p ≺ m → m ≼ c → Same m a → (Σ _ λ ra → Met A (ra ++ [ (m , out a) ])) → Goal
  run₁ am pm mc same (ra , mA) = run₂ am pm mc same mA (ann-src b mA) (cut p ra (run-prefix ra mA))

  -- The row a value: the row itself, its source row the given one.
  at-out : ∀ {a₀} → A c (out a₀) → Goal
  at-out {a₀} ac = run₁ ac pc (≼-refl {c}) same (ann-run b ac)
    where
      same : Same c a₀
      same _ rlm _ swm = [ same-lead IS swm sw , (λ le → sym (same-lead IS sw swm le)) ]′ (⊑-cmp _ w rlm wc)

  -- The row an end: the annotation's nothing before it, its source row
  -- the source's end.
  at-end : A c end → Nl.¬ Nl.¬ Goal
  at-end ce κ = ann-gap b p ng ce pc λ (m , r , am , pm) → κ (run₁ am pm (mc am) (same {m} {r}) (ann-run b am))
    where
      mc : ∀ {m r} → A m (out (r , nothing)) → m ≼ c
      mc am cm = pinby-vis tt (InvAt.quiet IA ce am cm)

      w′ = proj₁ (ann-end b ce)
      sw′ = proj₂ (proj₂ (ann-end b ce))

      ww′ : w ≡ w′
      ww′ = [ same-lead IS sw sw′ , (λ le → sym (same-lead IS sw′ sw le)) ]′ (⊑-cmp w w′ wc (proj₁ (proj₂ (ann-end b ce))))

      same : ∀ {m r} → Same m (r , nothing)
      same refl _ ann-none swm = trans (src-end swm sw′) (sym ww′)

-- A READER JOINING ITS SOURCE PAST A BEGIN AT OR BEFORE ITS SUBSCRIPTION,
-- that begin kept to a source row it leaves on, BEGINS THE INSTANT BELOW
-- AN ANNOTATED ROW past the subscription, at or before that row's, and
-- before any row it leaves on below that row's join: at its first
-- annotated row past the subscription, the routes are open for the
-- instant, so either the row shows a begin of it or its joins begin it.
read-late : ∀ {X} {d : Den (AIE X)} {cs} (b : Bound d cs) p (ng : Nl.¬ Gap b p) {c e₀} → Ann b c e₀ → Visible e₀ → p ≺ c
          → ∀ {w e₁ ys} → w ⊑ c → Src b w e₁ → Leaves e₁ → Src b ys (out (instEmit (mark begin) (nameOf w))) → ys ≺ w
          → KeptTo (Src b) ys w e₁ → Nl.¬ (p ≺ ys)
          → ∀ {y e} → (c ⊕ [ sub p ]) ⊑ y → rootOf y ≡ rootOf p → Leaves e → enter (RD d) p y e
          → Nl.¬ Nl.¬ Σ Pos λ q → Σ (AIE X) λ a → Ann b q (out a) × p ≺ q × q ≼ c × nameOf q ≡ nameOf w
              × Σ Pos λ yb → q ⊑ yb × enter (RD d) p yb (out (instEmit (mark begin) (nameOf y))) × yb ≺ y
read-late b p ng {e₀ = out _} ac _ pc wc sw _ sy ysw ks np hz _ lv ty κ = κ (Late.at-out b p ng ac pc wc sw sy ysw ks np hz lv ty ac)
read-late b p ng {e₀ = end}   ac _ pc wc sw _ sy ysw ks np hz _ lv ty   = Late.at-end b p ng ac pc wc sw sy ysw ks np hz lv ty ac
read-late b p ng {e₀ = skip}  _ ()
read-late b p ng {e₀ = pin _} _ ()
