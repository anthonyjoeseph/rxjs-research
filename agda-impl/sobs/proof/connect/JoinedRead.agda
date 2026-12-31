{-# OPTIONS --safe --guardedness #-}

-- A SHARED RUN'S READER AND ITS ELABORATION, RELATED (`joined-out`): the
-- order facts of the map `JoinedCorr` gives.  Where the run is over as the
-- reader comes, the one row is a leaf's, a step of the subscription's own
-- burst (`sobs.proof.leaves.MadeOrd`); elsewhere each fact is the raw reader's,
-- its elaborated subscription two labels up.
module sobs.proof.connect.JoinedRead where

open import Data.Bool using (T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Sum using (_⊎_; [_,_]′)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (connected)
open import denotation.Position using (Pos; last; _⊕_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Unpinned; out; skip; _≺_; _≼_)
open import denotation.Laws.Modulus using (≼-trans)
open import denotation.Laws.Worlds using (_⊑_)
import quickcheck.Tabled as Tb
open import library.HorizonCorr using (module Inter; Own; OwnPut)
open import sobs.proof.connect.HotHangs using (module Reads; mark-far)
open import sobs.proof.connect.JoinedRows using (module JoinedRows)
open import sobs.proof.connect.JoinedCorr using (module JoinedCorr; pick)
open import library.Listing using (UncutEnv)
open import sobs.proof.leaves.MadeOrd using (module Made)
open import library.PosDown using (Aside; before-lane; lvl-sub*)
open import sobs.implementation.Operators using (module Operators)
open import sobs.implementation.InstEmit using (IE)
open import library.OkAt using (OkAt)
open import sobs.proof.common.RelRecord using (Rel; Same; same; φ≡; nl→; lt→; put→)
open import library.TableDen using (Admits; Aligned; AlignedAt)
open import sobs.proof.common.TableEnv using (EnvEq; EnvR; Out; Rest; RestAt; cut-from; cut-to; hang-mark; hangs←; hangs→; lw; lw*; maps;
  out; shown-un)
open import library.TableFair using (BdFair; EnvCut; Fair; Good; LinkedOn; Seated; back; beyond; fair-dn; fair-ext; good; lv-of; seat-of; there′; watch; wcut; PartsOf)
open import sobs.proof.common.RelParts using (Parts)
open import sobs.proof.flatMap.TableFlat using (≼-ˡ)
open import library.TableKit using (TR)
open import library.TablePos using (Linked; Lvl; Order; alike; asRoot; asRow; cut; cut-put; shownᵇ; twin-sym; _⊕ˡ_)
open import sobs.proof.common.ElabTab using (Ren)
open import sobs.proof.common.TableSide using (tab-side)

open Operators {C = Timeline} ending using (joined)

module JoinedRead {Γ Δ X} n (i : X ∈ Γ) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ)
  (uρ* : ∀ N → UncutEnv (ρ* N)) (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp} (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where

  open JoinedRows n (ρι (∈-map⁺ IE i)) ρ* uρ* (lw* env) p* a*
  open JoinedCorr n i ρ uρ ρι ρ* uρ* env p p* a a* al lk

  ----------------------------------------------------------------------
  -- ITS ORDER FACTS, row by row

  private
    Ψ = maps env

    fair-src : ∀ {N b u u*} → Fair Ψ ρ N p p* b u u* → Fair Ψ ρ N p q b u u*
    fair-src {N} = fair-dn {Ψ = Ψ} {ρ = ρ} {N = N} {p = p} {p* = p*} [] zs

    good-src : ∀ {N w w*} → Good Ψ ρ N p p* w w* → Good Ψ ρ N p q w w*
    good-src G = good (fair-src (there′ G)) (fair-ext [] zs (back G)) (beyond G)

    module Rows′ N ⦃ okN : OkAt Sp N ⦄ where
      open Made p p* []
      module S = Seen Ψ ρ N (proj₁ (lk N)) (seat-of lk N)

      leaf : Rw (p ⊕ [ last ]) (p* ⊕ [ last ])
      leaf = mk-rw base

      twin : ∀ {b u u*} → Fair Ψ ρ N p p* b u u* → ∀ {k e} → TR (P N) k e → Unpinned e → ¬ Rel.Late R N k → Order b u u* k (φ′ N k)
      twin {b} {u} {u*} F {k} x un nl = go (image N x un)
        where
          go : ∀ {m} → At N k m → Order b u u* k m
          go (kept _)       = RestAt.twin Rs N (fair-src F) x un nl
          go (moved _ refl) = S.rw-twin F leaf

      own-seat : ∀ {y e} → TR (P N) y e → Unpinned e → ¬ Rel.Late R N y → ∀ l ls l* ls* → Seated Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*))
      own-seat {y} x un nl l ls l* ls* = go (image N x un)
        where
          go : ∀ {m} → At N y m → Seated Ψ ρ N (y ⊕ˡ (l ∷ ls)) (m ⊕ˡ (l* ∷ ls*))
          go (kept _)       = RestAt.own-seat Rs N x un nl l ls l* ls*
          go (moved _ refl) = S.rw-seat leaf (l ∷ ls) (l* ∷ ls*)

      linked : ∀ {k e} → TR (P N) k e → Unpinned e → ¬ Rel.Late R N k → Linked k (φ′ N k)
      linked {k} x un nl = go (image N x un)
        where
          go : ∀ {m} → At N k m → Linked k m
          go (kept _)       = RestAt.linked Rs N x un nl
          go (moved _ refl) = rw-link (proj₁ (lk N)) leaf

      cuts : ∀ {k e} → TR (P N) k e → T (shownᵇ e) → AlignedAt Ψ ρ N k (φ′ N k)
      cuts {k} x sh = go (image N x (shown-un sh))
        where
          go : ∀ {m} → At N k m → AlignedAt Ψ ρ N k m
          go (kept _)       = RestAt.cuts Rs N x sh
          go (moved _ refl) = S.rw-cut (λ i′ → al i′ N) leaf

      level : ∀ {u u*} → AlignedAt Ψ ρ N u u* → Lvl u u* p p* → u ≺ p → ∀ {k e} → TR (P N) k e → Unpinned e → ¬ Rel.Late R N k → Lvl u u* k (φ′ N k)
      level {u} {u*} al′ lv up′ {k} x un nl = go (image N x un)
        where
          go : ∀ {m} → At N k m → Lvl u u* k m
          go (kept _)       = cut (RestAt.seen Rs N al′ (lvl-sub* lv (proj₁ lv up′) zs) up′) x un nl
          go (moved _ refl) = S.rw-lvl lv up′ leaf

      -- Two rows of one reader are neither the moved one.
      both : ∀ {k k′ e e′ m m′} → TR (P N) k e → TR (P N) k′ e′ → Unpinned e → Unpinned e′ → ¬ k ≡ k′ → At N k m → At N k′ m′
           → m ≡ Rel.φ R N k × m′ ≡ Rel.φ R N k′
      both x x′ un un′ ne (kept _)    (kept _)     = refl , refl
      both x x′ un un′ ne (moved o q₁) _           = ⊥-elim (ne (trans q₁ (sym (over-lone N o x′ un′))))
      both x x′ un un′ ne (kept no′)  (moved o _)  = ⊥-elim (no′ o)

      -- Nor is a row beside a put.
      beside : ∀ {k l m} → TR (RawQ N) l skip → At N k m → m ≡ Rel.φ R N k
      beside y (kept _)    = refl
      beside y (moved o _) = ⊥-elim (no-skip N o y)

      apart : ∀ {k k′ e e′} → TR (P N) k e → TR (P N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Rel.Late R N k → ¬ Rel.Late R N k′ → ¬ k ≡ k′ → ¬ φ′ N k ⊑ φ′ N k′
      apart x x′ un un′ nl nl′ ne =
        let (a₁ , a₂) = both x x′ un un′ ne (image N x un) (image N x′ un′)
        in subst (λ z → ¬ z ⊑ _) (sym a₁) (subst (λ z → ¬ _ ⊑ z) (sym a₂) (RestAt.apart Rs N x x′ un un′ nl nl′ ne))

      -- The raw reader's rows, seen from any pair: its puts are its own.
      parts : ∀ {w w*} {Keep : Pos → Set} → Parts Ψ ρ R N w w* Keep
            → (∀ {k e} → Over N → TR (P N) k e → Unpinned e → k ≡ p ⊕ [ last ] → Keep k → ∀ ks ks* → Fair Ψ ρ N w w* asRow (k ⊕ˡ ks) ((p* ⊕ [ last ]) ⊕ˡ ks*))
            → PartsOf Ψ ρ N (TR (P N)) (φ′ N) (Put′ N) (Rel.Late R N) w w* Keep
      parts {w} {w*} (rs , ps) mv = rows , λ ks ks* x (pu , _) → ps ks ks* x pu
        where
          rows : ∀ {k e} ks ks* → TR (P N) k e → Unpinned e → ¬ Rel.Late R N k → _ → Fair Ψ ρ N w w* asRow (k ⊕ˡ ks) (φ′ N k ⊕ˡ ks*)
          rows {k} ks ks* x un nl kk = go (image N x un)
            where
              go : ∀ {m} → At N k m → Fair Ψ ρ N w w* asRow (k ⊕ˡ ks) (m ⊕ˡ ks*)
              go (kept _)    = rs ks ks* x un nl kk
              go (moved o e) = mv o x un e kk ks ks*

      below : ∀ {y e} → TR (P N) y e → Unpinned e → ¬ Rel.Late R N y → ∀ l ls l* ls*
            → PartsOf Ψ ρ N (TR (P N)) (φ′ N) (Put′ N) (Rel.Late R N) (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
      below {y} xy uy ny l ls l* ls* = go (image N xy uy)
        where
          go : ∀ {m} → At N y m → PartsOf Ψ ρ N (TR (P N)) (φ′ N) (Put′ N) (Rel.Late R N) (y ⊕ˡ (l ∷ ls)) (m ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
          go (kept no′)  = parts (RestAt.fair-below Rs N xy uy ny l ls l* ls*) (λ o → ⊥-elim (no′ o))
          go (moved o e) = (λ _ _ x un _ ne → ⊥-elim (ne (trans (over-lone N o x un) (sym e)))) , λ _ _ _ (_ , y₁) → ⊥-elim (no-skip N o y₁)

      abroad : ∀ {w w*} → Good Ψ ρ N p p* w w* → PartsOf Ψ ρ N (TR (P N)) (φ′ N) (Put′ N) (Rel.Late R N) w w* (λ _ → ⊤)
      abroad G = parts (RestAt.fair-apart Rs N (good-src G)) λ { _ _ _ refl _ ks ks* →
        S.rw-fair (S.view-of (back G)) leaf (λ mk _ → S.mk-twin (there′ G) mk) (twin-sym (S.rw-twin (there′ G) leaf)) ks ks* }

      bcorrX : Inter.BCorrX (Own (TR (P N)) (Rel.Late R N)) (φ′ N) (OwnPut (TR (P N)) (Put′ N)) (Bd N) (jbd N)
                            (λ z z* → EnvCut Ψ ρ N z z* × BdFair Ψ ρ N p p* (TR (P N)) (φ′ N) (Rel.Late R N) z z*)
      bcorrX = Reads.reader-bcorr Ψ ρ N i seat (TR (P N)) (φ′ N) (Rel.Late R N) (Put′ N)
        (λ F (_ , x , un , nl) → twin F x un nl)
        (λ h ((_ , x) , pu , _) lt → proj₁ (RestAt.put-to Rs N (cut-to Ψ ρ N (wcut seat i h)) (fair-src (watch seat i h)) x pu lt))
        (λ h ((_ , x) , pu , _) lt → [ proj₁ , ⊥-elim ]′ (RestAt.put-from Rs N {X = ⊥} (mark-far (lw env) a i (hang-mark env i N h))
                                                            (cut-from Ψ ρ N (wcut seat i h)) (fair-src (watch seat i h)) x pu lt))
        (λ (_ , x , un , nl) → own-seat x un nl) (Bd N) (jbd N)
        (λ b → let (b* , g* , bd* , h) = hangs→ env i N (lv-of lk N) b in b* , g* , joined-keeps bd* , h)
        (λ b* → hangs← env i N (lv-of lk N) (joined-only b*))
        where seat = seat-of lk N

  ----------------------------------------------------------------------
  -- The record

  rel′ : Rel Sp P JQ Bd jbd p p*
  rel′ = record
    { φ = φ′ ; Put = Put′ ; Late = Rel.Late R ; Hd = Rel.Hd R ; side = Rel.side R ; side* = tab-side n (joined j) ρ* uρ* (lw* env) p* a*
    ; corr = corr′ ; bcorr = λ N → Inter.forget _ _ _ _ _ (Rows′.bcorrX N) ; stable = stable′ ; after-φ = λ {N} x un nl → after N x un nl }
    where
      after : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → Unpinned e → ¬ Rel.Late R N k → p* ≼ φ′ N k
      after N {k} x un nl = go (image N x un)
        where
          go : ∀ {m} → At N k m → p* ≼ m
          go (kept _)    = ≼-trans {p*} {q} {Rel.φ R N k} (≼-ˡ p* zs) (Rel.after-φ R x un nl)
          go (moved _ _) = ≼-ˡ p* (last ∷ [])

  rest′ : Rest Ψ ρ rel′
  rest′ = record
    { linked = λ N → Rows′.linked N
    ; cuts = λ N → Rows′.cuts N
    ; seen = λ N {u} {u*} al′ lv up′ → alike (Rows′.level N al′ lv up′)
        (λ x ((pu , y) , _) → cut-put (RestAt.seen Rs N al′ (lvl-sub* lv (proj₁ lv up′) zs) up′) x (pu , skip , y))
        (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {u} {p} {k} {v} {ys} up′ (Rel.after R x) eq))
    ; bcorr-env = λ N → Rows′.bcorrX N
    ; apart = λ N → Rows′.apart N
    ; put-apart = λ N x (pu , y) x′ un′ nl′ lt → subst (λ z → ¬ _ ⊑ z ⊎ _ ≡ z) (sym (Rows′.beside N y (image N x′ un′))) (RestAt.put-apart Rs N x pu x′ un′ nl′ lt)
    ; put-past = λ N x sh nl x′ ((pu , y) , _) lt → subst (_≺ _) (sym (Rows′.beside N y (image N x (shown-un sh)))) (RestAt.put-past Rs N x sh nl x′ (pu , skip , y) lt)
    ; twin = λ N → Rows′.twin N
    ; put-ahead = λ N F x (pu , _) → RestAt.put-ahead Rs N (fair-src F) x pu
    ; put-twin = λ N x nw (pu , y) x′ un′ nl′ → subst (λ z → Aside _ _ _ z) (sym (Rows′.beside N y (image N x′ un′))) (RestAt.put-twin Rs N x nw pu x′ un′ nl′)
    ; put-to = λ N ec F x (pu , _) → RestAt.put-to Rs N ec (fair-src F) x pu
    ; put-from = λ N wd ec F x (pu , _) → RestAt.put-from Rs N wd ec (fair-src F) x pu
    ; pin-fair = λ N _ x → ⊥-elim (no-pinned N x)
    ; pin-own = λ N _ _ _ x → ⊥-elim (no-pinned N x)
    ; fair-below = λ N → Rows′.below N
    ; fair-apart = λ N → Rows′.abroad N
    ; own-seat = λ N → Rows′.own-seat N
    ; put-roots = λ N {y} {m = m} x un nl x′ (pu , y₁) l ls l* ls* {r = r} {r*} e e* →
        subst (λ z → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (z ⊕ˡ (l* ∷ ls*)) asRoot r r*) (sym (Rows′.beside N y₁ (image N x un)))
          (RestAt.put-roots Rs N x un nl x′ pu l ls l* ls* e e*) }

  joined-out : Out n (connected i) (joined j) ρ uρ ρι ρ* uρ* Ψ Sp (lw env) (lw* env) p p*
  joined-out = out rel′ rest′ (Out.hears O)

-- THE MAP IS THE SUBSCRIPTIONS', where the raw reader's is: which runs are
-- over is read off the listing alone.
module _ {Γ Δ X} n (i : X ∈ Γ) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ)
  (uρ* : ∀ N → UncutEnv (ρ* N)) (E E′ : EnvR ρ ρι ρ*) (ee : EnvEq E E′) (p p* : Pos)
  (a : Admits (lw E) p) (a′ : Admits (lw E′) p) (a* : Admits (lw* E) p*) (a*′ : Admits (lw* E′) p*) {Sp Sp′}
  (al : Aligned (maps E) ρ Sp p p*) (al′ : Aligned (maps E′) ρ Sp′ p p*) (lk : LinkedOn (maps E) ρ Sp p p*) (lk′ : LinkedOn (maps E′) ρ Sp′ p p*) where

  private
    module A = JoinedCorr n i ρ uρ ρι ρ* uρ* E p p* a a* al lk
    module B = JoinedCorr n i ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′
    module J = JoinedRows n (ρι (∈-map⁺ IE i)) ρ* uρ* (lw* E) p* a*
    module J′ = JoinedRows n (ρι (∈-map⁺ IE i)) ρ* uρ* (lw* E′) p* a*′

  joined-coh : ∀ N y → Same (JoinedRead.rel′ n i ρ uρ ρι ρ* uρ* E p p* a a* al lk) (JoinedRead.rel′ n i ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) N y
  joined-coh N y = same (cong (pick (J.over? N) (p* ⊕ [ last ])) (φ≡ s)) (nl→ s) (lt→ s) (λ (pu , z) → put→ s pu , z)
    where s = ee i uρ uρ* n p J.q a a′ J.adq J′.adq A.alq B.alq A.lkq B.lkq N y
