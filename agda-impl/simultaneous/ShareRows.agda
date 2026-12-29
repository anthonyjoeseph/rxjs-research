{-# OPTIONS --safe --guardedness #-}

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
-- instant the lanes' flatMap shows (`shr-seen`, `clo-seen`).
module simultaneous.ShareRows where

open import Data.Bool using (T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Properties using (∷-injectiveˡ)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (_+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; empty; connect; flatMap)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; Work; out; skip; end; pin; at-end; EmissionSet; _≺_; module Connecting)
open import denotation.Laws.Cut using (capprox-is)
open import denotation.Laws.Modulus using (≺→≼; ≼-split; ≼-≺-≺)
open import denotation.Laws.Reads using (row-is)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼; ⊕-injˡ; ⊕-cancelˡ; ⊕-assoc; Anc; self; up; plain; plain-ix; plain-last; named; apart; anc-trans; world-anc; world-anc⁼; world-after; inside-⊑;
  InvAt)
open import quickcheck.Tabled using (Table)
open import quickcheck.Tabled.Exact.Base using (complete)
open import simultaneous.CutParts using (conn-tr→; conn-tr←)
open import simultaneous.PosUnder using (not-T; sub-between)
open import simultaneous.Cut using (Cut; bodyρ)
open import simultaneous.ListHot using (admits-body; listHot)
open import simultaneous.Cut using (hot-ex)
open import simultaneous.InsideInst using (inside-inst)
open import simultaneous.LaneEndSched using (module Share)
open import simultaneous.ListTR using (tr-in; tr-out)
open import simultaneous.LayerHots using (module LayerHots)
open import simultaneous.LayerGrow using (MarkEv)
open import simultaneous.PlaceNear using (Near; ended?)
open import simultaneous.Readings using (instantOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableDen using (Admits; admits-step; den-cons; den; den-ex; tab-at; tab-func)
open import simultaneous.TableEnv using (EnvR; lw; lw*)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren; Tab*; wk; _⊕ˡ_; ⊕-ˡ; inst-ˡ; pin-ok)
open import simultaneous.TableRows using (part-≺)
open import simultaneous.Budget using (Tab; defers; leaves)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; srcLane; closer; combined; watch)

-- A mark's position, down its row's.
mark-anc : ∀ {r k} → Anc r k → Anc r (k ⊕ [ ix 0 ])
mark-anc a = up a (plain plain-ix refl)

module ShareRows {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) (op : FlatOp) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*
  open LayerHots n f s ρ ρι ρ* env p p* ad ad* using (CoreQ; core-off; sh-near; sh-is; module ShF; module ClR)

  -- Each part's rows: the flatMap's, its body's, the closer's body's, the
  -- lanes' flatMap's; the shared run's, the closer's, the source's.
  Q Bod Inn Cor Clo : EmissionSet (IE B)
  Shr Src* : EmissionSet (IE A)
  Q   = TR (Tab* n ρι (flatMap op f s) ρ* p*)
  Bod = TR (Tab n (body op) ρ*h c₃)
  Inn = TR (Tab n (inner op) ρ*c c₂)
  Cor = TR (CoreQ op)
  Shr = TR (Tab n shared ρ*s (p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]))
  Clo = TR (Tab n (closer {B = B}) ρ*h (c₃ ⊕ [ ix 1 ]))
  Src* = TR (Tab* n (wk ρι) s ρ*s sp*)

  private
    shp : Pos
    shp = p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]

  ----------------------------------------------------------------------
  -- The connects

  private
    Trg : EmissionSet ⊤
    Trg = TR (Tab n (empty {A = ⊤}) ρ* (p* ⊕ [ ix 1 ]))

    Mid : EmissionSet (IE B)
    Mid = TR (Tab n (connect shared (body op)) ρ*s (p* ⊕ [ ix 0 ]))

    cmb : Obs Timeline (IE B ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ) (IE B)
    cmb = combined op (watch Γ (wk (wk (wk (wk ρι)))))

    trg-end : ∀ {k e} → Trg k e → k ≡ (p* ⊕ [ ix 1 ]) ⊕ [ last ] × e ≡ end
    trg-end x with row-is (capprox-is (3 + leaves n) (defers n) empty (den (lw* env))) (tr-in (3 + leaves n) (defers n) (empty {A = ⊤}) {ρ*} (den-ex (lw* env)) (p* ⊕ [ ix 1 ]) x)
    ... | (at-end , _) = refl , refl

  opaque
    unfolding tt-tab
    q→ : ∀ {y e} → Q y e → Connecting.ConnT p* Trg Mid y e
    q→ = conn-tr→ n (empty {A = ⊤}) (connect shared (body op)) {ρ*} p*

    mid-q : ∀ {y e} → Mid y e → Q y e
    mid-q x = conn-tr← n (empty {A = ⊤}) (connect shared (body op)) {ρ*} p* (Connecting.body x)

  opaque
    unfolding sh-tab
    m→ : ∀ {y e} → Mid y e → Connecting.ConnT (p* ⊕ [ ix 0 ]) Shr Bod y e
    m→ = conn-tr→ n shared (body op) {ρ*s} (p* ⊕ [ ix 0 ])

    m← : ∀ {y e} → Connecting.ConnT (p* ⊕ [ ix 0 ]) Shr Bod y e → Mid y e
    m← = conn-tr← n shared (body op) {ρ*s} (p* ⊕ [ ix 0 ])

  opaque
    unfolding cl-tab
    b→ : ∀ {y e} → Bod y e → Connecting.ConnT c₃ Clo Inn y e
    b→ = conn-tr→ n closer (inner op) {ρ*h} c₃

    inn-bod : ∀ {y e} → Inn y e → Bod y e
    inn-bod x = conn-tr← n closer (inner op) {ρ*h} c₃ (Connecting.body x)

  bod-q : ∀ {y e} → Bod y e → Q y e
  bod-q x = mid-q (m← (Connecting.body x))

  private
    -- The lanes' flatMap's connect.
    Cmb : EmissionSet (IE B)
    Cmb = Cut n cmb (bodyρ n (core op) ρ*c c₂) (c₂ ⊕ [ ix 0 ])

    i← : ∀ {y e} → Connecting.ConnT c₂ Cor Cmb y e → Inn y e
    i← = conn-tr← n (core op) cmb {ρ*c} c₂

  ----------------------------------------------------------------------
  -- The worlds

  private
    cmb-anc : ∀ {l e} → Cmb l e → Anc (c₂ ⊕ [ ix 0 ]) l
    cmb-anc z = world-anc (InvAt.world (tab-at n cmb (den-cons (listHot n (core op) Dc c₂ ad₂))
                                              (admits-body n (core op) Dc c₂ ad₂)) z)

  cor-anc : ∀ {l e} → Cor l e → Anc c₁ l
  cor-anc y = world-anc (InvAt.world (tab-at n (core op) Dc ad₁) y)

  bod-anc : ∀ {l e} → Bod l e → Anc c₃ l
  bod-anc y = world-anc (InvAt.world (tab-at n (body op) Dh ad₃) y)

  shr-inv : InvAt _ shp Shr
  shr-inv = tab-at n shared Ds (admits-step Ds ad₄)

  shr-anc : ∀ {l e} → Shr l e → Anc shp l
  shr-anc y = world-anc (InvAt.world shr-inv y)

  clo-anc : ∀ {l e} → Clo l e → Anc (c₃ ⊕ [ ix 1 ]) l
  clo-anc y = world-anc (InvAt.world (tab-at n closer Dh (admits-step Dh ad₃)) y)

  -- The source hangs from the shared run: its trigger's lane is read there.
  sp-anc : Anc shp sp*
  sp-anc = up (up (up (up self (plain plain-ix refl)) (plain plain-ix refl)) (named _ refl)) (plain plain-ix refl)

  src-inv : InvAt _ sp* Src*
  src-inv = tab-at n (Elaborate.elab {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone (wk ρι) s) Ds adS

  src-anc : ∀ {l e} → Src* l e → Anc shp l
  src-anc y = anc-trans sp-anc (world-anc (InvAt.world src-inv y))

  src-after : ∀ {l e} → Src* l e → sp* ≺ l
  src-after y = world-after (InvAt.world src-inv y) (InvAt.real src-inv y)

  -- c₃ holds the lanes' flatMap; the body and the shared run are apart.
  c₃-c₁ : Anc (c₃ ⊕ [ ix 0 ]) c₁
  c₃-c₁ = up self (plain plain-ix refl)

  real₀ = proj₁ (proj₁ ad*)
  real₁ = proj₁ (proj₁ ad₄)
  real₃ = proj₁ (proj₁ ad₃)

  bod-shr : ∀ {w} → Anc c₃ w → Anc shp w → ⊥
  bod-shr = apart real₁

  -- A mark of the trigger's, off everything under the share's connect.
  trg-off : ∀ {k e l} → Trg k e → Anc (p* ⊕ [ ix 0 ]) l → k ≡ l → ⊥
  trg-off {k} x a refl = apart real₀ a (subst (Anc (p* ⊕ [ ix 1 ])) (sym (proj₁ (trg-end {k} x))) (up self (plain plain-last refl)))

  ----------------------------------------------------------------------
  -- A PUT ON AN OUTER ROW IS ON THE INNER ONE, one label down a row of
  -- the lanes' flatMap's.
  cz-row : ∀ {l e″ e′} → Cor l e″ → Bod (l ⊕ [ ix 0 ]) e′ → Inn (l ⊕ [ ix 0 ]) e′
  cz-row {l} {e″} y z = go (b→ z) refl
    where
      off : ∀ {k e} → Clo k e → k ⊕ [ ix 0 ] ≡ l ⊕ [ ix 0 ] → ⊥
      off {k} x eq = apart real₃ (anc-trans c₃-c₁ (cor-anc y)) (subst (Anc (c₃ ⊕ [ ix 1 ])) (⊕-injˡ k l eq) (clo-anc x))

      go : ∀ {m e} → Connecting.ConnT c₃ Clo Inn m e → m ≡ l ⊕ [ ix 0 ] → Inn m e
      go (Connecting.body x)       _  = x
      go (Connecting.burst x _)    eq = ⊥-elim (off x eq)
      go (Connecting.echo x _ _ _) eq = ⊥-elim (off x eq)
      go (Connecting.kept x _ _ _) eq = ⊥-elim (off x eq)

  -- The flatMap's row there, the share's own connect's.
  q-mid : ∀ {l e′} → Anc (p* ⊕ [ ix 0 ]) l → Q (l ⊕ [ ix 0 ]) e′ → Mid (l ⊕ [ ix 0 ]) e′
  q-mid {l} a z = go (q→ z) refl
    where
      go : ∀ {m e} → Connecting.ConnT p* Trg Mid m e → m ≡ l ⊕ [ ix 0 ] → Mid m e
      go (Connecting.body x)             _  = x
      go (Connecting.burst {k = k} x _)    eq = ⊥-elim (trg-off x a (⊕-injˡ k l eq))
      go (Connecting.echo {k = k} x _ _ _) eq = ⊥-elim (trg-off x a (⊕-injˡ k l eq))
      go (Connecting.kept {k = k} x _ _ _) eq = ⊥-elim (trg-off x a (⊕-injˡ k l eq))

  sr-row : ∀ {l e″ e′} → Cor l e″ → Q (l ⊕ [ ix 0 ]) e′ → Bod (l ⊕ [ ix 0 ]) e′
  sr-row {l} {e″} y z = go (m→ (q-mid (anc-trans (up self (plain plain-ix refl)) c₃l) z)) refl
    where
      c₃l : Anc c₃ l
      c₃l = anc-trans (up self (plain plain-ix refl)) (anc-trans c₃-c₁ (cor-anc y))

      off : ∀ {k e} → Shr k e → k ⊕ [ ix 0 ] ≡ l ⊕ [ ix 0 ] → ⊥
      off {k} x eq = bod-shr c₃l (subst (Anc shp) (⊕-injˡ k l eq) (shr-anc x))

      go : ∀ {m e} → Connecting.ConnT (p* ⊕ [ ix 0 ]) Shr Bod m e → m ≡ l ⊕ [ ix 0 ] → Bod m e
      go (Connecting.body x)       _  = x
      go (Connecting.burst x _)    eq = ⊥-elim (off x eq)
      go (Connecting.echo x _ _ _) eq = ⊥-elim (off x eq)
      go (Connecting.kept x _ _ _) eq = ⊥-elim (off x eq)

  ----------------------------------------------------------------------
  -- THE SOURCE'S ROWS ARE THE SHARED RUN'S

  opaque
    unfolding tt-tab ttD
    private
      module SS = Share n (λ c → srcLane ρι s c) refl (lw* env) p* ad*

      row-shared : ∀ {l e} → Work e → Src* l e → Shr l e
      row-shared w y = tr-out (3 + leaves n) (defers n) shared (den-ex Ds) shp
        (SS.share-row (tr-in (3 + leaves n) (defers n) _ (den-ex Ds) sp* y) (src-after y) w)

      end-shared : ∀ {l} → Src* l end → Shr l end
      end-shared y = tr-out (3 + leaves n) (defers n) shared (den-ex Ds) shp
        (SS.ShareEnd.share-end (tr-in (3 + leaves n) (defers n) _ (den-ex Ds) sp* y) (src-after y))

    src-shared : ∀ {l e} → Src* l e → Shr l e
    src-shared {e = out _} y = row-shared tt y
    src-shared {e = skip}  y = row-shared tt y
    src-shared {e = pin _} y = row-shared tt y
    src-shared {e = end}   y = end-shared y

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
  src-pin : ∀ {l e″ p′} → Src* l e″ → Q (l ⊕ [ ix 0 ]) (pin p′) → Src* l (pin p′)
  src-pin {l} {e″} {p′} y z = go (m→ (q-mid (anc-trans (up self (plain plain-ix refl)) (src-anc y)) z)) refl refl
    where
      go : ∀ {m e} → Connecting.ConnT (p* ⊕ [ ix 0 ]) Shr Bod m e → m ≡ l ⊕ [ ix 0 ] → e ≡ pin p′ → Src* l (pin p′)
      go (Connecting.body x)             refl _ = ⊥-elim (bod-shr (bod-anc x) (mark-anc (src-anc y)))
      go (Connecting.burst {k = k} x i)  eq   _ = ⊥-elim (shp-off (src-after y) (subst (λ z → T (inside shp z)) (⊕-injˡ k l eq) i))
      go (Connecting.kept {k = k} x _ _ _) eq refl =
        subst (Src* l) (tab-func n shared Ds (admits-step Ds ad₄) (src-shared y) (subst (λ z → Shr z (pin p′)) (⊕-injˡ k l eq) x)) y
      go (Connecting.echo _ _ _ _) _ ()

  -- A SOURCE PIN RETURNS where the body ends past its connect.
  pin-back : ∀ {l q} → Src* l (pin q) → (∀ {c} → Bod c end → q ≺ c) → Q (l ⊕ [ ix 0 ]) (pin q)
  pin-back {l} {q} y al = mid-q (m← (Connecting.kept (src-shared y) al (not-T (shp-off (src-after y))) (proj₂ (InvAt.pinned src-inv y))))

  -- No end of the body is a source pin's connect.
  end-pin : ∀ {l q} → Src* l (pin q) → ¬ Bod q end
  end-pin y z = bod-shr (bod-anc z) (world-anc⁼ (proj₁ (InvAt.pinned shr-inv (src-shared y))))

  ----------------------------------------------------------------------
  -- EVERY ADDED ROW LIES IN AN INSTANT OF THE LANES' FLATMAP

  -- A row of the lanes' flatMap is the combined run's one label down, or
  -- that run has ended by it.
  cor-near : ∀ {l e} → Cor l e → Near (Tab n (inner op) ρ*c c₂) l
  cor-near {l} {e} y with ended? (Tab n (inner op) ρ*c c₂) l
  ... | inj₁ en = inj₁ en
  ... | inj₂ lv = inj₂ (l ⊕ [ ix 0 ] , proj₁ (row e y) , proj₂ (row e y) , inst-ˡ l (ix 0 ∷ []))
    where
      nin : ∀ {e} → Cor l e → T (not (inside c₁ l))
      nin y = not-T (λ i → core-off op y (inside-⊑ c₁ l i))

      ne : ∀ {c} → Cmb c end → l ≺ c
      ne {c} z = strict (≼-split {l} {c} (lv (i← (Connecting.body z))))
        where
          strict : l ≺ c ⊎ l ≡ c → l ≺ c
          strict (inj₁ lt)   = lt
          strict (inj₂ refl) = ⊥-elim (apart (proj₁ (proj₁ ad₂)) (cmb-anc z) (cor-anc y))

      row : ∀ e → Cor l e → Σ (Ev (IE B)) λ e′ → Inn (l ⊕ [ ix 0 ]) e′
      row (out _) y = skip , i← (Connecting.echo y ne tt (nin y))
      row skip    y = skip , i← (Connecting.echo y ne tt (nin y))
      row end     y = skip , i← (Connecting.echo y ne tt (nin y))
      row (pin r) y = pin r , i← (Connecting.kept y (λ {c} z → ≼-≺-≺ {r} {l} {c} (⊑-≼ (inside-⊑ r l ir)) (ne z)) (nin y) ir)
        where ir = pin-ok (3 + leaves n) (defers n) (core op) c₁ y

  -- The closer's body's, likewise.
  bod-near : ∀ {l} → Near (Tab n (inner op) ρ*c c₂) l → Near (Tab n (body op) ρ*h c₃) l
  bod-near (inj₁ (c , y , le))      = inj₁ (c , inn-bod y , le)
  bod-near (inj₂ (l′ , e′ , y , i)) = inj₂ (l′ , e′ , inn-bod y , i)

  -- A shared row's instant is a row's of the shared hot, the run's end's
  -- where the hot has dropped it.
  shr-hot : ∀ {k e} → Shr k e → Σ Pos λ h → Σ (Ev (IE A)) λ e₀ → TR sh-tab h e₀ × instantOf h ≡ instantOf k
  shr-hot {k} {e} x with ended? (Tab n shared ρ*s shp) k
  ... | inj₂ lv = k , e , subst (λ u → TR u k e) (sym sh-is) (complete (hot-ex n shared ρ*s (p* ⊕ [ ix 0 ])) (x , λ {c} → lv {c})) , refl
  ... | inj₁ (c , xc , ck) = c , end , ShF.hears xc tt , same (≼-split {c} {k} ck)
    where
      same : c ≺ k ⊎ c ≡ k → instantOf c ≡ instantOf k
      same (inj₂ refl) = refl
      same (inj₁ lt)   = let (w , _ , ic , ik) = InvAt.burst shr-inv xc x lt in trans (inside-inst w c ic) (sym (inside-inst w k ik))

  -- What the lanes' flatMap shows near a shared row, and near a closer's.
  Seen : Pos → Set
  Seen k = Σ Pos λ l → instantOf l ≡ instantOf k × Near (Tab n (inner op) ρ*c c₂) l

  hot-seen : ∀ {k} → (Σ Pos λ h → Σ (Ev (IE A)) λ e₀ → TR sh-tab h e₀ × instantOf h ≡ instantOf k) → Seen k
  hot-seen {k} (h , _ , y , i) = let (l , _ , z , j) = sh-near op y in l , trans j i , cor-near z

  shr-seen : ∀ {k e} → Shr k e → Seen k
  shr-seen {k} x = hot-seen {k} (shr-hot {k} x)

  -- THE FLATMAP'S ROWS: the body's, or marks, each in the subscription's
  -- instant or in one the lanes' flatMap shows near.
  q-view : ∀ {m e} → Q m e → Bod m e ⊎ (MarkEv e × (instantOf m ≡ instantOf p* ⊎ Seen m))
  q-view z = outer (q→ z)
    where
      trg : ∀ {k e} → Trg k e → instantOf (k ⊕ [ ix 0 ]) ≡ instantOf p*
      trg {k} x = trans (inst-ˡ k (ix 0 ∷ [])) (trans (cong instantOf (proj₁ (trg-end {k} x))) (inst-ˡ p* (ix 1 ∷ last ∷ [])))

      shr : ∀ {k e} → Shr k e → Seen (k ⊕ [ ix 0 ])
      shr {k} x = let (l , i , nr) = shr-seen {k} x in l , trans i (sym (inst-ˡ k (ix 0 ∷ []))) , nr

      mid : ∀ {m e} → Connecting.ConnT (p* ⊕ [ ix 0 ]) Shr Bod m e → Bod m e ⊎ (MarkEv e × (instantOf m ≡ instantOf p* ⊎ Seen m))
      mid (Connecting.body x)       = inj₁ x
      mid (Connecting.burst x _)    = inj₂ (inj₂ (_ , refl) , inj₂ (shr x))
      mid (Connecting.echo x _ _ _) = inj₂ (inj₁ refl , inj₂ (shr x))
      mid (Connecting.kept x _ _ _) = inj₂ (inj₂ (_ , refl) , inj₂ (shr x))

      outer : ∀ {m e} → Connecting.ConnT p* Trg Mid m e → Bod m e ⊎ (MarkEv e × (instantOf m ≡ instantOf p* ⊎ Seen m))
      outer (Connecting.body x)       = mid (m→ x)
      outer (Connecting.burst x _)    = inj₂ (inj₂ (_ , refl) , inj₁ (trg x))
      outer (Connecting.echo x _ _ _) = inj₂ (inj₁ refl , inj₁ (trg x))
      outer (Connecting.kept x _ _ _) = inj₂ (inj₂ (_ , refl) , inj₁ (trg x))

  clo-seen : ∀ {k e} → Clo k e → instantOf k ≡ instantOf c₃ ⊎ Seen k
  clo-seen {k} x with ClR.cl-inst x
  ... | inj₁ eq = inj₁ (trans eq (inst-ˡ c₃ (ix 1 ∷ [])))
  ... | inj₂ h  = inj₂ (hot-seen {k} h)
