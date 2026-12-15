{-# OPTIONS --guardedness #-}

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
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁺ˡ; ∈-++⁻; ∈-∃++)
open import Data.List.Properties using (++-assoc; ++-identityʳ; map-++; foldl-++)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; zero; _<_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool.Properties using (T-≡)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
import Relation.Nullary as Nl

open import denotation.Position using (Pos; ix; sub; _⊕_; _≟ᵖ_; root; instant; _∙_)
open import denotation.Events using (Timeline; fresh; <ᵖ-apart)
open import denotation.EmissionSet using (Den; Ev; out; end; skip; pin; enter; _≺_; _≼_)
open import denotation.Read using (Run; []; _∷_; Visible)
open import denotation.Laws.Worlds using (InvAt; ⊑-snoc⁺; ⊑-trans; ⊕-identityʳ; _⊑_)
open import denotation.Laws.Modulus using (≼-split; ≺-irrefl; ≺-trans; entered-few)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Relations using (Met; values; values-++)
open import simultaneous.Routed using (Held; ExI; atI; pastI; exI-ext; ex-exI; nameOf; nm; c-end; cnt)
open import simultaneous.Shut using (r₀)
open import simultaneous.InstEmit using (instEmit; mark; value; begin; over; stop; outerOpen; outerClose; laneStart; burstEnd;
  outerDone; laneDone; subscribed; completed)
open import simultaneous.HeldComb using (ev; begin-name)
open import simultaneous.HeldBase using (Bound; Ann; Gap; BEx; sandwich; root-inst; KeptTo)
open import simultaneous.HeldRead using (Rl; ann-just; ann-none; ann-end; nameOf-rl)
open import simultaneous.HeldBase using (Src; s₀)
open import simultaneous.HeldBack using (ARows; []ᴬ; _∷ᴬ_; ann-gap; ann-run; ann-src; ann-last; ar-split; cut; mvh; late-in)
open import simultaneous.HeldReadBack using (module Back)
open import simultaneous.Layers using (module ScanLayer; scanRows; run-row; run-++; cursor-snoc; pinby-vis; before-last)
open import simultaneous.Project using (run-prefix)
open import simultaneous.ColdRuns using (rise; values-∈; run-has-ex; run-order; after-in; name-by; beg-open)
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

-- Its kept begin reaching its end: the count there is the begin's, and
-- every begin since is of the begin's instant, the end's.
kept-cov : ∀ {X} {d : Den (AIE X)} {cs} (b : Bound d cs) p (ng : Nl.¬ Gap b p) {w ys} → Src b w end
         → Src b ys (out (instEmit (mark begin) (nameOf w))) → ys ≺ w → KeptTo (Src b) ys w end → Covered b
kept-cov {X} b p ng {w} {ys} sw sy ysw ks {r₁} {w′} mS = at (∈-∃++ yin)
  where
    open Back b p ng using (src-end; IS)

    I : Pos
    I = nameOf w

    ww : w ≡ w′
    ww = src-end sw (proj₁ (run-row mS (∈-++⁺ʳ r₁ (here refl))))

    by : Src b ys (out (instEmit (mark begin) I)) → ∀ {e} → Src b ys e → e ≡ out (instEmit (mark begin) I)
    by s s′ = InvAt.func IS s′ s

    yin : (ys , out (instEmit (mark begin) I)) ∈ r₁
    yin with run-has-ex mS sy tt tt (λ wy → ≺-irrefl {ys} (≺-trans {ys} {w} {ys} ysw (subst (_≺ ys) (sym ww) wy))) (∈-++⁺ʳ r₁ (here refl))
    ... | e″ , i with ∈-++⁻ r₁ i
    ...   | inj₁ i₁ = subst (λ v → (ys , v) ∈ r₁) (by sy (proj₁ (run-row mS (∈-++⁺ˡ i₁)))) i₁
    ...   | inj₂ (here refl) = ⊥-elim (≺-irrefl {ys} (subst (ys ≺_) ww ysw))

    iw : instant w ≡ instant ys
    iw = name-eq {w} {ys} (Held.named (Bound.held b) sy)

    at : (Σ _ λ A₀ → Σ _ λ B₀ → r₁ ≡ A₀ ++ [ (ys , out (instEmit (mark begin) I)) ] ++ B₀) → Σ ℕ λ k → cnt r₁ ≡ (nameOf w′ , suc k)
    at (A₀ , B₀ , refl) = fin (proj₂ (cnt r₁)) refl
      where
        R : List (Pos × Ev (IE X))
        R = A₀ ++ (ys , out (instEmit (mark begin) I)) ∷ B₀

        c₀ : Routes
        c₀ = count {X} (cnt A₀) (instEmit (mark begin) I)

        split : cnt R ≡ L.foldl count c₀ (values B₀)
        split = trans (cnt-++ A₀ ((ys , out (instEmit (mark begin) I)) ∷ B₀)) refl

        m′ : Met (Src b) (A₀ ++ (ys , out (instEmit (mark begin) I)) ∷ (B₀ ++ [ (w′ , end) ]))
        m′ = subst (Met (Src b)) (++-assoc A₀ ((ys , out (instEmit (mark begin) I)) ∷ B₀) [ (w′ , end) ]) mS

        named-in : ∀ {n} → instEmit (mark begin) n ∈ values B₀ → n ≡ I
        named-in {n} i with values-∈ B₀ i
        ... | y′ , iy = trans (Held.named (Bound.held b) sy′) (cong nm (trans (root-inst {y′} {ys} iy′) (sym (root-inst {w} {ys} iw))))
          where
            sy′ : Src b y′ (out (instEmit (mark begin) n))
            sy′ = proj₁ (run-row m′ (∈-++⁺ʳ A₀ (there (∈-++⁺ˡ iy))))

            yy : ys ≺ y′
            yy = after-in A₀ m′ (∈-++⁺ˡ iy)

            yw : y′ ≺ w′
            yw = run-order R mS (∈-++⁺ʳ A₀ (there iy)) (here refl)

            iy′ : instant y′ ≡ instant ys
            iy′ = sandwich {ys} {y′} {w′} yy yw (subst (λ v → instant v ≡ instant ys) ww iw)

        proj₁-beg : ∀ c → proj₁ (count {X} c (instEmit (mark begin) I)) ≡ I
        proj₁-beg c = cong proj₁ (proj₂ (beg-open {X} c I))

        name : proj₁ (cnt R) ≡ I
        name with name-by c₀ (values B₀)
        ... | inj₁ e = trans (cong proj₁ split) (trans e (proj₁-beg (cnt A₀)))
        ... | inj₂ i = trans (cong proj₁ split) (named-in i)

        fin : ∀ k → proj₂ (cnt R) ≡ k → Σ ℕ λ k′ → cnt R ≡ (nameOf w′ , suc k′)
        fin zero    z = ⊥-elim (ks R [] (subst (λ v → Met (Src b) ((R ++ []) ++ [ (v , end) ])) (sym ww) (subst (λ S → Met (Src b) (S ++ [ (w′ , end) ])) (sym (++-identityʳ R)) mS)) z
                                 (subst (λ n → (ys , out (instEmit (mark begin) n)) ∈ R) (sym name) (∈-++⁺ʳ A₀ (here refl))))
        fin (suc k) e = k , cong₂ _,_ (trans name (cong nameOf ww)) e

module JoinAt {X} {d : Den (AIE X)} {cs} (b : Bound d cs) (p : Pos) (ng : Nl.¬ Gap b p)
              {c} (ce : Ann b c end) (pc : p ≺ c) (rc : rootOf c ≡ rootOf p) (cov : Covered b)
              (none : ∀ {w r} → Ann b w (out (r , just (instEmit (mark begin) (nameOf c)))) → p ≺ w → w ≺ c → rootOf w ≡ rootOf c → ⊥)
              (k : Nl.¬ (Σ Pos λ yb → Back.O.E b p ng yb (out (instEmit (mark begin) (nameOf c))) × yb ≺ c × rootOf yb ≡ rootOf c)) where
  open Back b p ng using (A; D; z; Sc; IA; LA; fuD; module O; lr; src-end)

  I : Pos
  I = nameOf c

  -- The joins of a step lead its block.
  lr-first : ∀ st l {x₀ js₀} → proj₁ (proj₂ st) ≡ x₀ ∷ js₀ → ((((l ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) , out x₀) ∈ lr st l
  lr-first (_ , (_ , _)) l refl = here refl

  -- Where the reader's first join of a row stands.
  Jp : Pos → Pos
  Jp y = ((((y ⊕ [ sub p ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

  jp-⊑ : ∀ y → y ⊑ Jp y
  jp-⊑ y = ⊑-trans (⊑-trans (⊑-trans (⊑-trans (⊑-snoc⁺ y) (⊑-snoc⁺ _)) (⊑-snoc⁺ _)) (⊑-snoc⁺ _)) (⊑-snoc⁺ _)

  -- Below an annotated row before the end: before the end, the
  -- annotation being flat.
  jp-before : ∀ {y e} → A y e → y ≺ c → Jp y ≺ c
  jp-before {y} ay yc = at (jp-⊑ y)
    where
      noext : ∀ ys → c ≡ y ⊕ ys → ⊥
      noext []       eq = ≺-irrefl {y} (subst (y ≺_) (trans eq (⊕-identityʳ y)) yc)
      noext (l ∷ ls) eq = InvAt.flat IA ay (subst (λ z′ → A z′ end) eq ce)

      at : y ⊑ Jp y → Jp y ≺ c
      at (zs , eq) = subst (_≺ c) (sym eq) (Equivalence.from T-≡ (<ᵖ-apart y c zs (Equivalence.to T-≡ yc) noext))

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
