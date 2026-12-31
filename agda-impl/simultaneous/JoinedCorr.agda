{-# OPTIONS --safe --guardedness #-}

-- A SHARED RUN'S READER AGAINST ITS ELABORATION, ROW BY ROW (`corr′`,
-- `stable′`): the plain reader's correspondence with the raw reader the
-- merge subscribes (`EnvR.hot`), carried out through the merge, which adds
-- only hidden rows (`JoinedRows.joined-view`).
--
-- WHERE THE RUN IS OVER as the reader comes, both sides show one end
-- alone.  The merge's is its outer's, not the raw reader's, so the map
-- moves there (`At.moved`).  Elsewhere it is the raw reader's (`At.kept`).
module simultaneous.JoinedCorr where

open import Data.Bool using (T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (All; lookup)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _≤_; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos; Label; ix; sub; last; cascade; _⊕_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Ev; Unpinned; Rejoin; shown; heard; ended; late; out; skip; end; pin; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺-irrefl; ≼-refl; ≼-trans; upto)
open import denotation.Laws.Worlds using (_⊑_; ⊑-snoc; ⊕-injʳ)
open import denotation.Up using (up; up-⊕)
import quickcheck.Tabled as Tb
open import simultaneous.Attribution using (Live; One; Shown)
open import simultaneous.Horizon using (Tag; module Cuts)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut; PA; PB)
open import simultaneous.HorizonTree using (bd)
open import simultaneous.HotHangs using (module Reads; mark-far)
import simultaneous.HotOff as HO
open import simultaneous.HotOff using (Lone; OffHot; ReadAt; gone; laned)
open import simultaneous.HotRows using (cd-tr)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.JoinedRows using (module JoinedRows)
open import simultaneous.LayerGrow using (PlacedRow; corr-grow)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.MadeOrd using (module Made)
open import simultaneous.PosDown using (Aside; before-lane; lvl-sub*)
open import simultaneous.Readings using (instantOf)
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.TableCorr using (Corr; Muted; OkAt; Rel; Stable; Same; same; nl-ev; φ≡; nl→; lt→; put→)
open import simultaneous.TableDen using (Admits; Aligned; AlignedAt; aligned-r*; dbd)
open import simultaneous.TableEnv using (EnvR; Heard; Out; Rest; RestAt; World; cut-from; cut-to; hang-mark; hangs←; hangs→; hot; hot-off; lw; lw*; maps; out; shown-un)
open import simultaneous.TableFair using (BdFair; EnvCut; Fair; Good; LinkedOn; Parts; PartsOf; Seated; back; beyond; fair-dn; fair-ext; good; linked-on; lv-of; seat-of; there′; watch; wcut)
open import simultaneous.TableFlat using (≼-ˡ)
open import simultaneous.TableKit using (Rows; TR; M)
open import simultaneous.TablePos using (Linked; Lvl; Order; Ren; Tab; alike; asRoot; asRow; cut; cut-put; hang; inst-ˡ; lt-up; shownᵇ; twin-sym; _⊕ˡ_; ⊑-⊕ˡ; ψ; ≺-ˡ)
open import simultaneous.TableSide using (tab-side)

open Elaborate {C = Timeline} ending using (IE; joined)

-- One position or another, as decided.
pick : ∀ {Z : Set} → Dec Z → Pos → Pos → Pos
pick (yes _) m y = m
pick (no _)  m y = y

module JoinedCorr {Γ Δ X} n (i : X ∈ Γ) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ)
  (uρ* : ∀ N → UncutEnv (ρ* N)) (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp} (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where

  j : IE X ∈ Δ
  j = ρι (∈-map⁺ IE i)

  open JoinedRows n j ρ* uρ* (lw* env) p* a*

  zs = ix 1 ∷ ix 1 ∷ []

  alq : Aligned (maps env) ρ Sp p q
  alq = aligned-r* {Ψ = maps env} {ρ = ρ} al zs

  lkq : LinkedOn (maps env) ρ Sp p q
  lkq = linked-on {Ψ = maps env} {ρ = ρ} [] zs lk

  O = hot env i uρ uρ* n p q a adq alq lkq
  R = Out.rel O
  Rs = Out.rest O

  P : ℕ → Maybe (Tb.Listed X)
  P = Tab n (connected i) ρ p

  Bd : ℕ → Pos → Tag → Set
  Bd = bd n (connected i) ρ uρ (dbd (lw env)) p

  skip≢end : ∀ {Y : Set} → ¬ _≡_ {A = Ev Y} skip end
  skip≢end ()

  last≢sub : ∀ {s} → ¬ _≡_ {A = Label} last (sub s)
  last≢sub ()

  q-inst : instantOf q ≡ instantOf p*
  q-inst = inst-ˡ p* zs

  ----------------------------------------------------------------------
  -- Where the run is over, the plain reader shows its end alone

  module _ (N : ℕ) ⦃ ok : OkAt Sp N ⦄ where
    module C = Corr (Rel.corr R N)

    no-skip : Over N → ∀ {l} → ¬ TR (RawQ N) l skip
    no-skip o y = skip≢end (proj₂ (over-row o y))

    -- No pin on either side.
    no-pinned : ∀ {k r} → ¬ TR (P N) k (pin r)
    no-pinned x = let ((_ , _ , y , _) , _) = C.pin→ x in no-pin {N} y

    -- What the raw reader puts a row on is silent.
    silent : ∀ {k l} → TR (P N) k skip → Rel.Put R N k l → TR (RawQ N) l skip
    silent {l = l} x pu = let (_ , y , m) = C.put-mute x pu in go y m
      where
        go : ∀ {e} → TR (RawQ N) l e → Muted e → TR (RawQ N) l skip
        go y (inj₁ refl)       = y
        go y (inj₂ (_ , refl)) = ⊥-elim (no-pin {N} y)

    -- An own row's image is the end, which carries it.
    img-at : Over N → ∀ {k e} → TR (P N) k e → Unpinned e → (Rel.φ R N k ≡ q ⊕ [ last ] × M e end) × ¬ Rel.Late R N k
    img-at o {k} {e} x un = go x (C.row→ x un)
      where
        at : ∀ {e′} → TR (RawQ N) (Rel.φ R N k) e′ → M e e′ → Rel.φ R N k ≡ q ⊕ [ last ] × M e end
        at y m = let (eq , ee) = over-row o y in eq , subst (M e) ee m

        go : ∀ {e₁} → TR (P N) k e₁ → (C.Imaged k e × ¬ Rel.Late R N k) ⊎ (e₁ ≡ skip × Rel.Late R N k × C.PutAt k)
           → (Rel.φ R N k ≡ q ⊕ [ last ] × M e end) × ¬ Rel.Late R N k
        go x₁ (inj₂ (refl , _ , (_ , _ , _ , pu) , _)) = ⊥-elim (no-skip o (silent x₁ pu))
        go _  (inj₁ ((_ , y , m) , nl))                = at y m , nl

    -- A reader's row lies past the reader.
    past-hot : ∀ {h e} → TR (P N) (h ⊕ [ sub p ]) e → p ≺ h
    past-hot {h} x = go refl (Equivalence.to (cd-tr (3 + N) n i (uρ N) p) x)
      where
        same-h : ∀ {h′} → h′ ⊕ [ sub p ] ≡ h ⊕ [ sub p ] → h′ ≡ h
        same-h {h′} e = trans (sym (up-⊕ h′ (sub p))) (trans (cong up e) (up-⊕ h (sub p)))

        go : ∀ {k e} → k ≡ h ⊕ [ sub p ] → Rejoin p (Rows (lookup (ρ N) i)) k e → p ≺ h
        go eq (shown {h′} _ _ lt) = subst (p ≺_) (same-h {h′} eq) lt
        go eq (heard {h′} _ lt)   = subst (p ≺_) (same-h {h′} eq) lt
        go eq (ended {h′} _ lt)   = subst (p ≺_) (same-h {h′} eq) lt
        go eq (late _ _)          = ⊥-elim (last≢sub (⊕-injʳ p h eq))

    over-lone : Over N → ∀ {k e} → TR (P N) k e → Unpinned e → k ≡ p ⊕ [ last ]
    over-lone o {k} x un = let ((im , _) , nl) = img-at o x un in go im (OffHot.rows (hot-off env i uρ uρ* n p q a adq alq lkq N) x un nl)
      where
        go : ∀ {m} → m ≡ q ⊕ [ last ] → ReadAt (maps env) ρ N (HO.Shown (maps env) ρ N i) (Lone (TR (P N)) p) p q k m → k ≡ p ⊕ [ last ]
        go _  (gone _ sole _ _) = sole x
        go im (laned {h} {h*} ws ((_ , r₀ , u₀ , n₀) , sh) kk eq _) = ⊥-elim (under (⊑-snoc q {last} (subst (h* ⊑_) at (⊑-⊕ˡ h* (sub q ∷ ws)))))
          where
            at : h* ⊕ˡ (sub q ∷ ws) ≡ q ⊕ [ last ]
            at = trans (sym eq) im

            under : h* ⊑ q ⊎ h* ≡ q ⊕ [ last ] → ⊥
            under (inj₂ e)  = ≺-irrefl {h*} (subst (h* ≺_) (trans at (sym e)) (≺-ˡ h* (sub q) ws))
            under (inj₁ le) = lt-up {p} {h} (past-hot (subst (λ z → TR (P N) z _) kk x))
              (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (cut (alq i N) r₀ u₀ n₀))))) (subst (_⊑ q) sh le))

  ----------------------------------------------------------------------
  -- THE MAP

  φ′ : ℕ → Pos → Pos
  φ′ N k = pick (over? N) (p* ⊕ [ last ]) (Rel.φ R N k)

  -- A put on a row the raw reader shows, silent.
  Put′ : ℕ → Pos → Pos → Set
  Put′ N k l = Rel.Put R N k l × TR (RawQ N) l skip

  -- An own row's image: the raw reader's, or the merge's own end.
  data At N k : Pos → Set where
    kept  : ¬ Over N → At N k (Rel.φ R N k)
    moved : Over N → k ≡ p ⊕ [ last ] → At N k (p* ⊕ [ last ])

  image : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → Unpinned e → At N k (φ′ N k)
  image N {k} x un = go (over? N)
    where
      go : (d : Dec (Over N)) → At N k (pick d (p* ⊕ [ last ]) (Rel.φ R N k))
      go (yes o)  = moved o (over-lone N o x un)
      go (no no′) = kept no′

  ----------------------------------------------------------------------
  -- THE RECORD

  private
    module Kept N ⦃ _ : OkAt Sp N ⦄ where
      open Corr (Rel.corr R N) public

      -- The raw reader's correspondence, each put on its silent row.
      base : Corr p q (Rel.φ R N) (Put′ N) (Rel.Late R N) (Rel.Hd R N) (TR (P N)) (TR (RawQ N))
      base = record
        { row→ = row
        ; late-put = put
        ; pin→ = λ x → ⊥-elim (no-pinned N x)
        ; put-before = λ x (pu , _) → put-before x pu
        ; put-mute = λ _ (_ , y) → skip , y , inj₁ refl
        ; pin-before = λ x → ⊥-elim (no-pinned N x)
        ; shown← = shown← ; place = place ; mono = mono ; inst = inst ; home = home }
        where
          put : ∀ {k e} → Rel.Late R N k → TR (P N) k e → e ≡ skip × (Σ Pos λ l → Σ (Ev (IE X)) λ e′ → TR (RawQ N) l e′ × Put′ N k l) × Homed k
          put lt x = go x (late-put lt x)
            where
              go : ∀ {k e} → TR (P N) k e → e ≡ skip × PutAt k → e ≡ skip × (Σ Pos λ l → Σ (Ev (IE X)) λ e′ → TR (RawQ N) l e′ × Put′ N k l) × Homed k
              go x (refl , (l , _ , _ , pu) , h) = let y = silent N x pu in refl , (l , skip , y , pu , y) , h

          row : ∀ {k e} → TR (P N) k e → Unpinned e
              → (Imaged k e × ¬ Rel.Late R N k) ⊎ (e ≡ skip × Rel.Late R N k × (Σ Pos λ l → Σ (Ev (IE X)) λ e′ → TR (RawQ N) l e′ × Put′ N k l) × Homed k)
          row x un = [ inj₁ , (λ { (_ , lt , _) → let (eq , pa) = put lt x in inj₂ (eq , lt , pa) }) ]′ (row→ x un)

      joinedC : ¬ Over N → Corr p p* (Rel.φ R N) (Put′ N) (Rel.Late R N) (Rel.Hd R N) (TR (P N)) (TR (JQ N))
      joinedC no′ = corr-grow (sym q-inst) (raw-joined no′) grow base
        where
          grow : ∀ {m e′} → TR (JQ N) m e′ → TR (RawQ N) m e′ ⊎ (Hid e′ × (Live (TR (RawQ N)) m → PlacedRow p* (Rel.φ R N) (Rel.Late R N) (TR (P N)) (TR (RawQ N)) m ⊎ Rel.Hd R N m))
          grow y = [ (λ (_ , y′) → inj₁ y′) , [ (λ (o , _) → ⊥-elim (no′ o)) , (λ (hd , eq) → inj₂ (hd , λ _ → inj₁ (inj₁ eq))) ]′ ]′ (joined-view y)

      -- One end against one end.
      movedC : Over N → Corr p p* (λ _ → p* ⊕ [ last ]) (Put′ N) (Rel.Late R N) (Rel.Hd R N) (TR (P N)) (TR (JQ N))
      movedC o = record
        { row→ = λ x un → let ((_ , m) , nl) = img-at N o x un in inj₁ ((end , over-joined o , m) , nl)
        ; late-put = λ lt x → ⊥-elim (late-none o lt x (late-put lt x))
        ; pin→ = λ x → ⊥-elim (no-pinned N x)
        ; put-before = λ _ (_ , y) → ⊥-elim (no-skip N o y)
        ; put-mute = λ _ (_ , y) → ⊥-elim (no-skip N o y)
        ; pin-before = λ x → ⊥-elim (no-pinned N x)
        ; shown← = λ y sh → shown-at (joined-view y) sh
        ; place = λ y _ → inj₁ (inj₁ (at (joined-view y)))
        ; mono = λ {k} x x′ un un′ _ _ lt → ⊥-elim (≺-irrefl {p ⊕ [ last ]} (subst (λ z → z ≺ (p ⊕ [ last ])) (over-lone N o x un) (subst (k ≺_) (over-lone N o x′ un′) lt)))
        ; inst = λ x x′ un un′ _ _ → mk⇔ (λ _ → cong instantOf (trans (over-lone N o x un) (sym (over-lone N o x′ un′)))) (λ _ → refl)
        ; home = λ x un _ → mk⇔ (λ _ → trans (cong instantOf (over-lone N o x un)) (inst-ˡ p (last ∷ []))) (λ _ → inst-ˡ p* (last ∷ [])) }
        where
          late-none : ∀ {k e} → Over N → Rel.Late R N k → TR (P N) k e → e ≡ skip × PutAt k → ⊥
          late-none o lt x (refl , (_ , _ , _ , pu) , _) = no-skip N o (silent N x pu)

          at : ∀ {m e′} → View N m e′ → instantOf m ≡ instantOf p*
          at (inj₁ (no′ , _))               = ⊥-elim (no′ o)
          at (inj₂ (inj₁ (_ , refl , _)))   = inst-ˡ p* (last ∷ [])
          at (inj₂ (inj₂ (_ , eq)))         = eq

          shown-at : ∀ {m e′} → View N m e′ → Shown (One valuesOf) e′ → Σ Pos λ k → Σ (Ev X) λ e → m ≡ p* ⊕ [ last ] × TR (P N) k e × Unpinned e × ¬ Rel.Late R N k × M e e′
          shown-at (inj₁ (no′ , _)) _ = ⊥-elim (no′ o)
          shown-at (inj₂ (inj₂ (hd , _))) sh = ⊥-elim (hd sh)
          shown-at (inj₂ (inj₁ (_ , refl , refl))) sh =
            let (k , e , _ , x , un , nl , m) = shown← (subst (TR (RawQ N) (q ⊕ [ last ])) (proj₂ (over-row o (proj₂ o))) (proj₂ o)) sh
            in k , e , refl , x , un , nl , m

  corr′ : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p p* (φ′ N) (Put′ N) (Rel.Late R N) (Rel.Hd R N) (TR (P N)) (TR (JQ N))
  corr′ N = go (over? N)
    where
      go : (d : Dec (Over N)) → Corr p p* (λ k → pick d (p* ⊕ [ last ]) (Rel.φ R N k)) (Put′ N) (Rel.Late R N) (Rel.Hd R N) (TR (P N)) (TR (JQ N))
      go (yes o)  = Kept.movedC N o
      go (no no′) = Kept.joinedC N no′

  private
    -- What the merge's hangs clear, the raw reader's do.
    clear-raw : ∀ {N} N′ y → Cuts.Clear (λ M → TR (JQ M)) jbd N (pick (over? N′) (p* ⊕ [ last ]) y) → (Over N′ → y ≡ q ⊕ [ last ]) → Cuts.Clear (λ M → TR (RawQ M)) (Rel.Bd* R) N y
    clear-raw N′ y cl eq {b} b* = go (over? N′) (cl (joined-keeps b*))
      where
        go : (d : Dec (Over N′)) → pick d (p* ⊕ [ last ]) y ≺ b → y ≺ b
        go (no _)  lt = lt
        go (yes o) lt = subst (_≺ b) (sym (eq o)) (aloof← (bd-aloof b*) lt)

  stable′ : Stable Sp (λ N → TR (P N)) (λ N → TR (JQ N)) φ′ Put′ (Rel.Late R) Bd jbd
  stable′ = record
    { pull = pull
    ; put-pull = λ {N} {N′} {k} {e} {l} le x (pu , y) cl →
        let cl₀ : Cuts.Clear (λ M → TR (RawQ M)) (Rel.Bd* R) N l
            cl₀ = λ b* → cl (joined-keeps b*)
            (x₀ , pu₀ , lt) = Stable.put-pull (Rel.stable R) {l = l} le x pu cl₀
        in x₀ , (pu₀ , proj₂ (upto (Cuts.Bounded.fwd (Rel.bounded* R) {N} {l} cl₀ le) (≼-refl {l})) y) , lt
    ; pin-pull = λ {N} {N′} _ x → ⊥-elim (no-pinned N′ x) }
    where
      pull : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P N′) k e → Unpinned e → ¬ Rel.Late R N′ k
           → Cuts.Clear (λ M → TR (JQ M)) jbd N (φ′ N′ k) → TR (P N) k e × ¬ Rel.Late R N k × φ′ N k ≡ φ′ N′ k
      pull {N} {N′} {k} le x un nl cl =
        let (x₀ , nl₀ , eq) = Stable.pull (Rel.stable R) le x un nl (clear-raw N′ (Rel.φ R N′ k) cl (λ o → proj₁ (proj₁ (img-at N′ o x un))))
        in x₀ , nl₀ , alike-at x₀ nl₀ eq
        where
          -- one image, so one row there at both
          over-at : ∀ {M M′} ⦃ _ : OkAt Sp M ⦄ ⦃ _ : OkAt Sp M′ ⦄ → Over M → TR (P M) k _ → TR (P M′) k _ → ¬ Rel.Late R M′ k → Rel.φ R M k ≡ Rel.φ R M′ k → Over M′
          over-at {M} {M′} o x₁ x₂ nl₂ eq =
            [ (λ ((e* , y , _) , _) → e* , subst (λ z → TR (RawQ M′) z e*) (trans (sym eq) (proj₁ (proj₁ (img-at M o x₁ un)))) y)
            , (λ (_ , lt , _) → ⊥-elim (nl₂ lt)) ]′ (Corr.row→ (Rel.corr R M′) x₂ un)

          alike-at : TR (P N) k _ → ¬ Rel.Late R N k → Rel.φ R N k ≡ Rel.φ R N′ k → φ′ N k ≡ φ′ N′ k
          alike-at x₀ nl₀ eq = go (over? N) (over? N′)
            where
              go : (d : Dec (Over N)) (d′ : Dec (Over N′)) → pick d (p* ⊕ [ last ]) (Rel.φ R N k) ≡ pick d′ (p* ⊕ [ last ]) (Rel.φ R N′ k)
              go (yes _)  (yes _)  = refl
              go (no _)   (no _)   = eq
              go (yes o)  (no no′) = ⊥-elim (no′ (over-at {N} {N′} o x₀ x nl eq))
              go (no no′) (yes o)  = ⊥-elim (no′ (over-at {N′} {N} o x x₀ nl₀ (sym eq)))
