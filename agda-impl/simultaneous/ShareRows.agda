{-# OPTIONS --safe --guardedness #-}

-- THE SHARE'S ROWS, READ BACK (`ShareRows`): the elaborated flatMap is
-- two connects around the body, each showing its body's rows as they are
-- and its source's as marks one label down.  A row where the source shows
-- one is told apart by the worlds: each connect's body and source descend
-- from sibling children.
--
-- So a put landing on a body's row lands on the same row in the body
-- (`sr-row`), a source row's mark is the source's own (`src-pin`), and
-- every row the share adds lies in an instant the lanes' flatMap shows
-- (`q-view`).
module simultaneous.ShareRows where

open import Data.Bool using (T; not)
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
open import denotation.Position using (Pos; ix; sub; last; inside; _⊕_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Ev; Work; out; skip; end; pin; at-end; EmissionSet; _≺_; module Connecting)
open import denotation.Laws.Cut using (capprox-is)
open import denotation.Laws.Modulus using (≺→≼; ≼-split)
open import denotation.Laws.Reads using (row-is)
open import denotation.Laws.Worlds using (_⊑_; ⊕-injˡ; ⊕-cancelˡ; ⊕-assoc; Anc; self; up; plain; plain-ix; plain-last; named; apart; anc-trans; world-anc; world-anc⁼; world-after; inside-⊑;
  InvAt)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact.Base using (complete)
open import simultaneous.BodyRows using (module BodyRows)
open import simultaneous.CutParts using (conn-tr→; conn-tr←)
open import simultaneous.Horizon using (not-T; sub-between)
open import simultaneous.HotRows using (hot-ex)
open import simultaneous.InsideInst using (inside-inst)
open import simultaneous.ShareSched using (tr-in; tr-out; module Share)
open import simultaneous.LayerGrow using (MarkEv)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.PlaceNear using (Near; ended?)
open import simultaneous.Readings using (instantOf)
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.TableDen using (Admits; admits-step; den; den-ex; tab-at; tab-func)
open import simultaneous.TableEnv using (EnvR; lw; lw*)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.TableKit using (TR; Rows)
open import simultaneous.TablePos using (Ren; Tab*; wk; _⊕ˡ_; ⊕-ˡ; inst-ˡ)
open import simultaneous.TableRows using (part-≺)

open Elaborate {C = Timeline} ending using (IE; elab; srcLane)

-- A mark's position, down its row's.
mark-anc : ∀ {r k} → Anc r k → Anc r (k ⊕ [ ix 0 ])
mark-anc a = up a (plain plain-ix refl)

module ShareRows {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) (op : FlatOp) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open BodyRows n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op using (CoreQ; Beside; core-near; core-body; sh-is; module ShF)

  -- Each part's rows: the flatMap's, its body's; the shared run's, the
  -- source's.
  Q Bod : ℕ → EmissionSet (IE B)
  Shr Src* : ℕ → EmissionSet (IE A)
  Q N   = TR (Tab* n ρι (flatMap op f s) ρ* p* N)
  Bod N = TR (listC (3 + N) n (body op) (ρ*h N) c₃)
  Shr N = TR (listC (3 + N) n shared (ρ*s N) (p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]))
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

  bod-q : ∀ {N y e} → Bod N y e → Q N y e
  bod-q x = mid-q (m← (Connecting.body x))

  ----------------------------------------------------------------------
  -- The worlds

  bod-anc : ∀ {N l e} → Bod N l e → Anc c₃ l
  bod-anc {N} y = world-anc (InvAt.world (tab-at n (body op) {ρ*h} uρ*h Dh ad₃ N) y)

  shr-inv : ∀ N → InvAt _ shp (Shr N)
  shr-inv N = tab-at n shared {ρ*s} uρ*s Ds (admits-step Ds ad₄) N

  shr-anc : ∀ {N l e} → Shr N l e → Anc shp l
  shr-anc {N} y = world-anc (InvAt.world (shr-inv N) y)

  -- The source hangs from the shared run: its trigger's lane is read there.
  sp-anc : Anc shp sp*
  sp-anc = up (up (up (up self (plain plain-ix refl)) (plain plain-ix refl)) (named _ refl)) (plain plain-ix refl)

  src-inv : ∀ N → InvAt _ sp* (Src* N)
  src-inv N = tab-at n (elab (wk ρι) s) {ρ*s} uρ*s Ds adS N

  src-anc : ∀ {N l e} → Src* N l e → Anc shp l
  src-anc {N} y = anc-trans sp-anc (world-anc (InvAt.world (src-inv N) y))

  src-after : ∀ {N l e} → Src* N l e → sp* ≺ l
  src-after {N} y = world-after (InvAt.world (src-inv N) y) (InvAt.real (src-inv N) y)

  -- The body and the shared run are apart.
  real₀ = proj₁ (proj₁ ad*)
  real₁ = proj₁ (proj₁ ad₄)

  bod-shr : ∀ {w} → Anc c₃ w → Anc shp w → ⊥
  bod-shr = apart real₁

  -- A mark of the trigger's, off everything under the share's connect.
  trg-off : ∀ {N k e l} → Trg N k e → Anc (p* ⊕ [ ix 0 ]) l → k ≡ l → ⊥
  trg-off {N} {k} x a refl = apart real₀ a (subst (Anc (p* ⊕ [ ix 1 ])) (sym (proj₁ (trg-end {N} {k} x))) (up self (plain plain-last refl)))

  ----------------------------------------------------------------------
  -- A PUT ON A BODY'S ROW IS ON IT

  -- At a row of the body's, the flatMap shows that row.
  sr-row : ∀ {N l e″ e′} → Bod N l e″ → Q N l e′ → Bod N l e′
  sr-row {N} {l} y z = subst (Bod N l) (tab-func n (elab ρι (flatMap op f s)) {ρ*} uρ* (lw* env) ad* {N} (bod-q y) z) y

  -- The flatMap's row at a mark, the share's own connect's.
  q-mid : ∀ {N l e′} → Anc (p* ⊕ [ ix 0 ]) l → Q N (l ⊕ [ ix 0 ]) e′ → Mid N (l ⊕ [ ix 0 ]) e′
  q-mid {N} {l} a z = go (q→ z) refl
    where
      go : ∀ {m e} → Connecting.ConnT p* (Trg N) (Mid N) m e → m ≡ l ⊕ [ ix 0 ] → Mid N m e
      go (Connecting.body x)             _  = x
      go (Connecting.burst {k = k} x _)    eq = ⊥-elim (trg-off x a (⊕-injˡ k l eq))
      go (Connecting.echo {k = k} x _ _ _) eq = ⊥-elim (trg-off x a (⊕-injˡ k l eq))
      go (Connecting.kept {k = k} x _ _ _) eq = ⊥-elim (trg-off x a (⊕-injˡ k l eq))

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
        subst (Src* N l) (tab-func n shared {ρ*s} uρ*s Ds (admits-step Ds ad₄) {N} (src-shared y) (subst (λ z → Shr N z (pin p′)) (⊕-injˡ k l eq) x)) y
      go (Connecting.echo _ _ _ _) _ ()

  -- A SOURCE PIN RETURNS where the body ends past its connect.
  pin-back : ∀ {N l q} → Src* N l (pin q) → (∀ {c} → Bod N c end → q ≺ c) → Q N (l ⊕ [ ix 0 ]) (pin q)
  pin-back {N} {l} {q} y al = mid-q (m← (Connecting.kept (src-shared y) al (not-T (shp-off (src-after y))) (proj₂ (InvAt.pinned (src-inv N) y))))

  -- No end of the body is a source pin's connect.
  end-pin : ∀ {N l q} → Src* N l (pin q) → ¬ Bod N q end
  end-pin {N} y z = bod-shr (bod-anc z) (world-anc⁼ (proj₁ (InvAt.pinned (shr-inv N) (src-shared y))))

  ----------------------------------------------------------------------
  -- EVERY ADDED ROW LIES IN AN INSTANT OF THE LANES' FLATMAP

  -- A shared row's instant is a row's of the shared hot, the run's end's
  -- where the hot has dropped it.
  shr-hot : ∀ {N k e} → Shr N k e → Beside N k
  shr-hot {N} {k} {e} x with ended? (listC (3 + N) n shared (ρ*s N) shp) k
  ... | inj₂ lv = k , e , subst (λ u → Rows u k e) (sym (sh-is N)) (complete (hot-ex n shared {ρ*s} uρ*s (p* ⊕ [ ix 0 ]) N) (x , λ {c} → lv {c})) , refl
  ... | inj₁ (c , xc , ck) = c , end , ShF.hears N xc tt , same (≼-split {c} {k} ck)
    where
      same : c ≺ k ⊎ c ≡ k → instantOf c ≡ instantOf k
      same (inj₂ refl) = refl
      same (inj₁ lt)   = let (w , _ , ic , ik) = InvAt.burst (shr-inv N) xc x lt in trans (inside-inst w c ic) (sym (inside-inst w k ik))

  -- What the lanes' flatMap shows near a shared row, so what the body does.
  Seen : ℕ → Pos → Set
  Seen N k = Σ Pos λ l → instantOf l ≡ instantOf k × Near (CoreQ N) l

  shr-seen : ∀ {N k e} → Shr N k e → Seen N k
  shr-seen {N} {k} x = core-near N {k} (shr-hot {N} {k} x)

  bod-near : ∀ {N l} → Near (CoreQ N) l → Near (listC (3 + N) n (body op) (ρ*h N) c₃) l
  bod-near (inj₁ (c , y , le))      = inj₁ (c , core-body y , le)
  bod-near (inj₂ (l′ , e′ , y , i)) = inj₂ (l′ , e′ , core-body y , i)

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
