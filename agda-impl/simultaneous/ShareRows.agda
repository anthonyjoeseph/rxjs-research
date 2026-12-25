{-# OPTIONS --guardedness #-}

-- THE CLOSER'S AND THE SHARE'S ROWS, READ BACK (`ShareRows`): the
-- elaborated flatMap is three connects around the combined run, each
-- showing its body's rows as they are and its source's as marks one
-- label down.  A row where the lanes' flatMap shows one, or the source
-- does, is told apart by the worlds: each connect's body and source
-- descend from sibling children.
--
-- So a put landing on a row of an outer layer lands on the same row
-- inside (`cz-row`, `sr-row`), a source row's mark is the source's own
-- (`src-pin`), and every row the closer or the share adds lies in an
-- instant the lanes' flatMap shows (`near-shared`).
module simultaneous.ShareRows where

open import Data.Bool using (T; true; false; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Properties using (∷-injectiveˡ)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; empty; connect; flatMap)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; Work; out; skip; end; pin; at-end; Unpinned; EmissionSet; _≺_; _≼_; module Connecting)
open import denotation.Laws.Cut using (capprox-is)
open import denotation.Laws.Modulus using (≺→≼; ≼-split; ≼-≺-≺)
open import denotation.Laws.Reads using (row-is)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼; ⊕-injˡ; ⊕-cancelˡ; ⊕-assoc; Anc; self; up; plain; plain-ix; plain-last; named; apart; anc-trans; world-anc; world-anc⁼; world-after; inside-⊑;
  InvAt)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact.Base using (complete)
open import simultaneous.CutParts using (conn-tr→; conn-tr←)
open import simultaneous.Horizon using (T-not; not-T; sub-between)
open import simultaneous.HorizonTree using (Cut; bodyρ; bodyU)
open import simultaneous.TreeBounded using (admits-body; listHot)
open import simultaneous.HotRows using (hot-ex)
open import simultaneous.InsideInst using (inside-inst)
open import simultaneous.LaneEndSched using (tr-in; tr-out; module Share)
open import simultaneous.LayerHots using (module LayerHots)
open import simultaneous.LayerGrow using (MarkEv)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.PlaceNear using (Near; ended?)
open import simultaneous.Readings using (instantOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableDen using (Admits; admits-step; den-cons; den; den-ex; tab-at; tab-func)
open import simultaneous.TableEnv using (EnvR; lw; lw*)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.TableKit using (TR; Rows)
open import simultaneous.TablePos using (Ren; Tab*; wk; _⊕ˡ_; ⊕-ˡ; inst-ˡ; pin-ok)
open import simultaneous.TableRows using (part-≺)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; srcLane; closer; combined; watch)

-- A mark's position, down its row's.
mark-anc : ∀ {r k} → Anc r k → Anc r (k ⊕ [ ix 0 ])
mark-anc a = up a (plain plain-ix refl)

pin-inj : ∀ {X : Set} {a b : Pos} → _≡_ {A = Ev X} (pin a) (pin b) → a ≡ b
pin-inj refl = refl

module ShareRows {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) (op : FlatOp) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open LayerHots n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (CoreQ; core-off; sh-near; sh-is; module ShF; module ClR)

  -- Each part's rows: the flatMap's, its body's, the closer's body's, the
  -- lanes' flatMap's; the shared run's, the closer's, the source's.
  Q Bod Inn Cor Clo : ℕ → EmissionSet (IE B)
  Shr Src* : ℕ → EmissionSet (IE A)
  Q N   = TR (Tab* n ρι (flatMap op f s) ρ* p* N)
  Bod N = TR (listC (3 + N) n (body op) (ρ*h N) c₃)
  Inn N = TR (listC (3 + N) n (inner op) (ρ*c N) c₂)
  Cor N = TR (CoreQ op N)
  Shr N = TR (listC (3 + N) n shared (ρ*s N) (p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]))
  Clo N = TR (listC (3 + N) n (closer {B = B}) (ρ*h N) (c₃ ⊕ [ ix 1 ]))
  Src* N = TR (Tab* n (wk ρι) s ρ*s sp* N)

  private
    shp : Pos
    shp = p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]

  ----------------------------------------------------------------------
  -- The connects

  private
    Trg : ℕ → EmissionSet ⊤
    Trg N = TR (listC (3 + N) n (empty {A = ⊤}) (ρ* N) (p* ⊕ [ ix 1 ]))

    Mid : ℕ → EmissionSet (IE B)
    Mid N = TR (listC (3 + N) n (connect shared (body op)) (ρ*s N) (p* ⊕ [ ix 0 ]))

    cmb : Obs Timeline (IE B ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ) (IE B)
    cmb = combined op (watch Γ (wk (wk (wk (wk ρι)))))

    trg-end : ∀ {N k e} → Trg N k e → k ≡ (p* ⊕ [ ix 1 ]) ⊕ [ last ] × e ≡ end
    trg-end {N} x with row-is (capprox-is (3 + N) n empty (den (lw* env) N)) (tr-in (3 + N) n (empty {A = ⊤}) {ρ* N} (den-ex (lw* env) N) (uρ* N) (p* ⊕ [ ix 1 ]) x)
    ... | (at-end , _) = refl , refl

  opaque
    unfolding tt-tab
    q→ : ∀ {N y e} → Q N y e → Connecting.ConnT p* (Trg N) (Mid N) y e
    q→ {N} = conn-tr→ n (empty {A = ⊤}) (connect shared (body op)) uρ* p* {N}

    mid-q : ∀ {N y e} → Mid N y e → Q N y e
    mid-q {N} x = conn-tr← n (empty {A = ⊤}) (connect shared (body op)) uρ* p* {N} (Connecting.body x)

  opaque
    unfolding sh-tab
    m→ : ∀ {N y e} → Mid N y e → Connecting.ConnT (p* ⊕ [ ix 0 ]) (Shr N) (Bod N) y e
    m→ {N} = conn-tr→ n shared (body op) {ρ*s} uρ*s (p* ⊕ [ ix 0 ]) {N}

    m← : ∀ {N y e} → Connecting.ConnT (p* ⊕ [ ix 0 ]) (Shr N) (Bod N) y e → Mid N y e
    m← {N} = conn-tr← n shared (body op) {ρ*s} uρ*s (p* ⊕ [ ix 0 ]) {N}

  opaque
    unfolding cl-tab
    b→ : ∀ {N y e} → Bod N y e → Connecting.ConnT c₃ (Clo N) (Inn N) y e
    b→ {N} = conn-tr→ n closer (inner op) {ρ*h} uρ*h c₃ {N}

    inn-bod : ∀ {N y e} → Inn N y e → Bod N y e
    inn-bod {N} x = conn-tr← n closer (inner op) {ρ*h} uρ*h c₃ {N} (Connecting.body x)

  bod-q : ∀ {N y e} → Bod N y e → Q N y e
  bod-q x = mid-q (m← (Connecting.body x))

  private
    -- The lanes' flatMap's connect.
    Cmb : ℕ → EmissionSet (IE B)
    Cmb N = Cut n cmb (bodyρ n (core op) {ρ*c} uρ*c c₂) (c₂ ⊕ [ ix 0 ]) N

    i← : ∀ {N y e} → Connecting.ConnT c₂ (Cor N) (Cmb N) y e → Inn N y e
    i← {N} = conn-tr← n (core op) cmb {ρ*c} uρ*c c₂ {N}

  ----------------------------------------------------------------------
  -- The worlds

  private
    cmb-anc : ∀ {N l e} → Cmb N l e → Anc (c₂ ⊕ [ ix 0 ]) l
    cmb-anc {N} z = world-anc (InvAt.world (tab-at n cmb (bodyU n (core op) {ρ*c} uρ*c c₂) (den-cons (listHot false n (core op) uρ*c Dc c₂ ad₂))
                                              (admits-body false n (core op) uρ*c Dc c₂ ad₂) N) z)

  cor-anc : ∀ {N l e} → Cor N l e → Anc c₁ l
  cor-anc {N} y = world-anc (InvAt.world (tab-at n (core op) uρ*c Dc ad₁ N) y)

  bod-anc : ∀ {N l e} → Bod N l e → Anc c₃ l
  bod-anc {N} y = world-anc (InvAt.world (tab-at n (body op) uρ*h Dh ad₃ N) y)

  shr-inv : ∀ N → InvAt _ shp (Shr N)
  shr-inv N = tab-at n shared uρ*s Ds (admits-step Ds ad₄) N

  shr-anc : ∀ {N l e} → Shr N l e → Anc shp l
  shr-anc {N} y = world-anc (InvAt.world (shr-inv N) y)

  clo-anc : ∀ {N l e} → Clo N l e → Anc (c₃ ⊕ [ ix 1 ]) l
  clo-anc {N} y = world-anc (InvAt.world (tab-at n closer uρ*h Dh (admits-step Dh ad₃) N) y)

  -- The source hangs from the shared run: its trigger's lane is read there.
  sp-anc : Anc shp sp*
  sp-anc = up (up (up (up self (plain plain-ix refl)) (plain plain-ix refl)) (named _ refl)) (plain plain-ix refl)

  src-inv : ∀ N → InvAt _ sp* (Src* N)
  src-inv N = tab-at n (Elaborate.elab {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone (wk ρι) s) uρ*s Ds adS N

  src-anc : ∀ {N l e} → Src* N l e → Anc shp l
  src-anc {N} y = anc-trans sp-anc (world-anc (InvAt.world (src-inv N) y))

  src-after : ∀ {N l e} → Src* N l e → sp* ≺ l
  src-after {N} y = world-after (InvAt.world (src-inv N) y) (InvAt.real (src-inv N) y)

  -- c₃ holds the lanes' flatMap; the body and the shared run are apart.
  c₃-c₁ : Anc (c₃ ⊕ [ ix 0 ]) c₁
  c₃-c₁ = up self (plain plain-ix refl)

  real₀ = proj₁ (proj₁ ad*)
  real₁ = proj₁ (proj₁ ad₄)
  real₃ = proj₁ (proj₁ ad₃)

  bod-shr : ∀ {w} → Anc c₃ w → Anc shp w → ⊥
  bod-shr = apart real₁

  -- A mark of the trigger's, off everything under the share's connect.
  trg-off : ∀ {N k e l} → Trg N k e → Anc (p* ⊕ [ ix 0 ]) l → k ≡ l → ⊥
  trg-off {N} {k} x a refl = apart real₀ a (subst (Anc (p* ⊕ [ ix 1 ])) (sym (proj₁ (trg-end {N} {k} x))) (up self (plain plain-last refl)))

  ----------------------------------------------------------------------
  -- A PUT ON AN OUTER ROW IS ON THE INNER ONE, one label down a row of
  -- the lanes' flatMap's.
  cz-row : ∀ {N l e″ e′} → Cor N l e″ → Bod N (l ⊕ [ ix 0 ]) e′ → Inn N (l ⊕ [ ix 0 ]) e′
  cz-row {N} {l} {e″} y z = go (b→ z) refl
    where
      off : ∀ {k e} → Clo N k e → k ⊕ [ ix 0 ] ≡ l ⊕ [ ix 0 ] → ⊥
      off {k} x eq = apart real₃ (anc-trans c₃-c₁ (cor-anc y)) (subst (Anc (c₃ ⊕ [ ix 1 ])) (⊕-injˡ k l eq) (clo-anc x))

      go : ∀ {m e} → Connecting.ConnT c₃ (Clo N) (Inn N) m e → m ≡ l ⊕ [ ix 0 ] → Inn N m e
      go (Connecting.body x)       _  = x
      go (Connecting.burst x _)    eq = ⊥-elim (off x eq)
      go (Connecting.echo x _ _ _) eq = ⊥-elim (off x eq)
      go (Connecting.kept x _ _ _) eq = ⊥-elim (off x eq)

  -- The flatMap's row there, the share's own connect's.
  q-mid : ∀ {N l e′} → Anc (p* ⊕ [ ix 0 ]) l → Q N (l ⊕ [ ix 0 ]) e′ → Mid N (l ⊕ [ ix 0 ]) e′
  q-mid {N} {l} a z = go (q→ z) refl
    where
      go : ∀ {m e} → Connecting.ConnT p* (Trg N) (Mid N) m e → m ≡ l ⊕ [ ix 0 ] → Mid N m e
      go (Connecting.body x)             _  = x
      go (Connecting.burst {k = k} x _)    eq = ⊥-elim (trg-off x a (⊕-injˡ k l eq))
      go (Connecting.echo {k = k} x _ _ _) eq = ⊥-elim (trg-off x a (⊕-injˡ k l eq))
      go (Connecting.kept {k = k} x _ _ _) eq = ⊥-elim (trg-off x a (⊕-injˡ k l eq))

  sr-row : ∀ {N l e″ e′} → Cor N l e″ → Q N (l ⊕ [ ix 0 ]) e′ → Bod N (l ⊕ [ ix 0 ]) e′
  sr-row {N} {l} {e″} y z = go (m→ (q-mid (anc-trans (up self (plain plain-ix refl)) c₃l) z)) refl
    where
      c₃l : Anc c₃ l
      c₃l = anc-trans (up self (plain plain-ix refl)) (anc-trans c₃-c₁ (cor-anc y))

      off : ∀ {k e} → Shr N k e → k ⊕ [ ix 0 ] ≡ l ⊕ [ ix 0 ] → ⊥
      off {k} x eq = bod-shr c₃l (subst (Anc shp) (⊕-injˡ k l eq) (shr-anc x))

      go : ∀ {m e} → Connecting.ConnT (p* ⊕ [ ix 0 ]) (Shr N) (Bod N) m e → m ≡ l ⊕ [ ix 0 ] → Bod N m e
      go (Connecting.body x)       _  = x
      go (Connecting.burst x _)    eq = ⊥-elim (off x eq)
      go (Connecting.echo x _ _ _) eq = ⊥-elim (off x eq)
      go (Connecting.kept x _ _ _) eq = ⊥-elim (off x eq)

  ----------------------------------------------------------------------
  -- THE SOURCE'S ROWS ARE THE SHARED RUN'S

  opaque
    unfolding tt-tab uρ*s ttD
    private
      module SS (N : ℕ) = Share n (λ c → srcLane ρι s c) refl uρ* (lw* env) p* ad* N

      row-shared : ∀ {N l e} → Work e → Src* N l e → Shr N l e
      row-shared {N} w y = tr-out (3 + N) n shared (den-ex Ds N) (uρ*s N) shp
        (SS.share-row N (tr-in (3 + N) n _ (den-ex Ds N) (uρ*s N) sp* y) (src-after {N} y) w)

      end-shared : ∀ {N l} → Src* N l end → Shr N l end
      end-shared {N} y = tr-out (3 + N) n shared (den-ex Ds N) (uρ*s N) shp
        (SS.ShareEnd.share-end N (tr-in (3 + N) n _ (den-ex Ds N) (uρ*s N) sp* y) (src-after {N} y))

    src-shared : ∀ {N l e} → Src* N l e → Shr N l e
    src-shared {N} {e = out _} y = row-shared {N} tt y
    src-shared {N} {e = skip}  y = row-shared {N} tt y
    src-shared {N} {e = pin _} y = row-shared {N} tt y
    src-shared {N} {e = end}   y = end-shared {N} y

  -- Past the source's subscription nothing lies in the shared run's burst.
  shp-off : ∀ {l} → sp* ≺ l → ¬ T (inside shp l)
  shp-off {l} lt i = ⊑-no (sub-between {shp} {l} {sp*} (inside-⊑ shp l i) (≺→≼ {shp} {sp*} shp-sp) (≺→≼ {sp*} {l} lt))
    where
      shp-sp : shp ≺ sp*
      shp-sp = part-≺ p* (ix 1 ∷ []) (last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []) refl

      ⊑-no : ¬ shp ⊑ sp*
      ⊑-no (zs , eq) = ix-ne (∷-injectiveˡ (⊕-cancelˡ p* (ix 1 ∷ rest) (ix 0 ∷ ix 1 ∷ zs)
          (trans (⊕-ˡ p* (ix 1 ∷ rest)) (trans eq (trans (⊕-assoc (p* ⊕ [ ix 0 ]) [ ix 1 ] zs) (⊕-assoc p* [ ix 0 ] (ix 1 ∷ zs)))))))
        where
          rest = last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []
          ix-ne : ix 1 ≡ ix 0 → ⊥
          ix-ne ()

  -- A PIN ONE LABEL UNDER A SOURCE ROW IS THE SOURCE'S.
  src-pin : ∀ {N l e″ p′} → Src* N l e″ → Q N (l ⊕ [ ix 0 ]) (pin p′) → Src* N l (pin p′)
  src-pin {N} {l} {e″} {p′} y z = go (m→ (q-mid (anc-trans (up self (plain plain-ix refl)) (src-anc y)) z)) refl refl
    where
      go : ∀ {m e} → Connecting.ConnT (p* ⊕ [ ix 0 ]) (Shr N) (Bod N) m e → m ≡ l ⊕ [ ix 0 ] → e ≡ pin p′ → Src* N l (pin p′)
      go (Connecting.body x)             refl _ = ⊥-elim (bod-shr (bod-anc x) (mark-anc (src-anc y)))
      go (Connecting.burst {k = k} x i)  eq   _ = ⊥-elim (shp-off (src-after y) (subst (λ z → T (inside shp z)) (⊕-injˡ k l eq) i))
      go (Connecting.kept {k = k} x _ _ _) eq refl =
        subst (Src* N l) (tab-func n shared uρ*s Ds (admits-step Ds ad₄) {N} (src-shared y) (subst (λ z → Shr N z (pin p′)) (⊕-injˡ k l eq) x)) y
      go (Connecting.echo _ _ _ _) _ ()

  -- A SOURCE PIN RETURNS where the body ends past its connect.
  pin-back : ∀ {N l q} → Src* N l (pin q) → (∀ {c} → Bod N c end → q ≺ c) → Q N (l ⊕ [ ix 0 ]) (pin q)
  pin-back {N} {l} {q} y al = mid-q (m← (Connecting.kept (src-shared y) al (not-T (shp-off (src-after y))) (proj₂ (InvAt.pinned (src-inv N) y))))

  -- No end of the body is a source pin's connect.
  end-pin : ∀ {N l q} → Src* N l (pin q) → ¬ Bod N q end
  end-pin {N} y z = bod-shr (bod-anc z) (world-anc⁼ (proj₁ (InvAt.pinned (shr-inv N) (src-shared y))))

  ----------------------------------------------------------------------
  -- EVERY ADDED ROW LIES IN AN INSTANT OF THE LANES' FLATMAP

  -- A row of the lanes' flatMap is the combined run's one label down, or
  -- that run has ended by it.
  cor-near : ∀ {N l e} → Cor N l e → Near (listC (3 + N) n (inner op) (ρ*c N) c₂) l
  cor-near {N} {l} {e} y with ended? (listC (3 + N) n (inner op) (ρ*c N) c₂) l
  ... | inj₁ en = inj₁ en
  ... | inj₂ lv = inj₂ (l ⊕ [ ix 0 ] , proj₁ (row e y) , proj₂ (row e y) , inst-ˡ l (ix 0 ∷ []))
    where
      nin : ∀ {e} → Cor N l e → T (not (inside c₁ l))
      nin y = not-T (λ i → core-off op N y (inside-⊑ c₁ l i))

      ne : ∀ {c} → Cmb N c end → l ≺ c
      ne {c} z = strict (≼-split {l} {c} (lv (i← (Connecting.body z))))
        where
          strict : l ≺ c ⊎ l ≡ c → l ≺ c
          strict (inj₁ lt)   = lt
          strict (inj₂ refl) = ⊥-elim (apart (proj₁ (proj₁ ad₂)) (cmb-anc z) (cor-anc y))

      row : ∀ e → Cor N l e → Σ (Ev (IE B)) λ e′ → Inn N (l ⊕ [ ix 0 ]) e′
      row (out _) y = skip , i← (Connecting.echo y ne tt (nin y))
      row skip    y = skip , i← (Connecting.echo y ne tt (nin y))
      row end     y = skip , i← (Connecting.echo y ne tt (nin y))
      row (pin r) y = pin r , i← (Connecting.kept y (λ {c} z → ≼-≺-≺ {r} {l} {c} (⊑-≼ (inside-⊑ r l ir)) (ne z)) (nin y) ir)
        where ir = pin-ok (3 + N) n (core op) {ρ*c N} c₁ y

  -- The closer's body's, likewise.
  bod-near : ∀ {N l} → Near (listC (3 + N) n (inner op) (ρ*c N) c₂) l → Near (listC (3 + N) n (body op) (ρ*h N) c₃) l
  bod-near (inj₁ (c , y , le))      = inj₁ (c , inn-bod y , le)
  bod-near (inj₂ (l′ , e′ , y , i)) = inj₂ (l′ , e′ , inn-bod y , i)

  -- A shared row's instant is a row's of the shared hot, the run's end's
  -- where the hot has dropped it.
  shr-hot : ∀ {N k e} → Shr N k e → Σ Pos λ h → Σ (Ev (IE A)) λ e₀ → Rows (sh-tab N) h e₀ × instantOf h ≡ instantOf k
  shr-hot {N} {k} {e} x with ended? (listC (3 + N) n shared (ρ*s N) shp) k
  ... | inj₂ lv = k , e , subst (λ u → Rows u k e) (sym (sh-is N)) (complete (hot-ex n shared {ρ*s} uρ*s (p* ⊕ [ ix 0 ]) N) (x , λ {c} → lv {c})) , refl
  ... | inj₁ (c , xc , ck) = c , end , ShF.hears N xc tt , same (≼-split {c} {k} ck)
    where
      same : c ≺ k ⊎ c ≡ k → instantOf c ≡ instantOf k
      same (inj₂ refl) = refl
      same (inj₁ lt)   = let (w , _ , ic , ik) = InvAt.burst (shr-inv N) xc x lt in trans (inside-inst w c ic) (sym (inside-inst w k ik))

  -- What the lanes' flatMap shows near a shared row, and near a closer's.
  Seen : ℕ → Pos → Set
  Seen N k = Σ Pos λ l → instantOf l ≡ instantOf k × Near (listC (3 + N) n (inner op) (ρ*c N) c₂) l

  hot-seen : ∀ {N k} → (Σ Pos λ h → Σ (Ev (IE A)) λ e₀ → Rows (sh-tab N) h e₀ × instantOf h ≡ instantOf k) → Seen N k
  hot-seen {N} {k} (h , _ , y , i) = let (l , _ , z , j) = sh-near op N y in l , trans j i , cor-near z

  shr-seen : ∀ {N k e} → Shr N k e → Seen N k
  shr-seen {N} {k} x = hot-seen {N} {k} (shr-hot {N} {k} x)

  -- THE FLATMAP'S ROWS: the body's, or marks, each in the subscription's
  -- instant or in one the lanes' flatMap shows near.
  q-view : ∀ {N m e} → Q N m e → Bod N m e ⊎ (MarkEv e × (instantOf m ≡ instantOf p* ⊎ Seen N m))
  q-view {N} z = outer (q→ z)
    where
      trg : ∀ {k e} → Trg N k e → instantOf (k ⊕ [ ix 0 ]) ≡ instantOf p*
      trg {k} x = trans (inst-ˡ k (ix 0 ∷ [])) (trans (cong instantOf (proj₁ (trg-end {N} {k} x))) (inst-ˡ p* (ix 1 ∷ last ∷ [])))

      shr : ∀ {k e} → Shr N k e → Seen N (k ⊕ [ ix 0 ])
      shr {k} x = let (l , i , nr) = shr-seen {N} {k} x in l , trans i (sym (inst-ˡ k (ix 0 ∷ []))) , nr

      mid : ∀ {m e} → Connecting.ConnT (p* ⊕ [ ix 0 ]) (Shr N) (Bod N) m e → Bod N m e ⊎ (MarkEv e × (instantOf m ≡ instantOf p* ⊎ Seen N m))
      mid (Connecting.body x)       = inj₁ x
      mid (Connecting.burst x _)    = inj₂ (inj₂ (_ , refl) , inj₂ (shr x))
      mid (Connecting.echo x _ _ _) = inj₂ (inj₁ refl , inj₂ (shr x))
      mid (Connecting.kept x _ _ _) = inj₂ (inj₂ (_ , refl) , inj₂ (shr x))

      outer : ∀ {m e} → Connecting.ConnT p* (Trg N) (Mid N) m e → Bod N m e ⊎ (MarkEv e × (instantOf m ≡ instantOf p* ⊎ Seen N m))
      outer (Connecting.body x)       = mid (m→ x)
      outer (Connecting.burst x _)    = inj₂ (inj₂ (_ , refl) , inj₁ (trg x))
      outer (Connecting.echo x _ _ _) = inj₂ (inj₁ refl , inj₁ (trg x))
      outer (Connecting.kept x _ _ _) = inj₂ (inj₂ (_ , refl) , inj₁ (trg x))

  clo-seen : ∀ {N k e} → Clo N k e → instantOf k ≡ instantOf c₃ ⊎ Seen N k
  clo-seen {N} {k} x with ClR.cl-inst N x
  ... | inj₁ eq = inj₁ (trans eq (inst-ˡ c₃ (ix 1 ∷ [])))
  ... | inj₂ h  = inj₂ (hot-seen {N} {k} h)
