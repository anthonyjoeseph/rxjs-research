{-# OPTIONS --safe --guardedness #-}

-- A SEATING'S ORDER, FROM ITS CHAINS (`ord`): every value's lane is
-- subscribed under the value's own row, or where another lane's end hands
-- off, that lane likewise (`Chain`).  What holds of a lane under its
-- value's row is the source's record's (`own-*`), and it carries along a
-- chain from under the handed-off end (`SeatUnder`).  Of two
-- lanes one is queued under the other's end, or each is another part's to
-- the other (`tri`).
module simultaneous.SeatChain where

open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥-elim)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (_≼_; _≺_; out; end)
open import denotation.Laws.Worlds using (⊕-injˡ; ⊑-≼; module InvAt)
open import denotation.Laws.Modulus using (≺-trans; ≺-≼-≺; ≼-≺-≺; ≺-ext; ≼-split; ≼-or-≻)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Instants using (btw)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.OwnSib using (own-sib)
open import simultaneous.Readings using (instantOf)
open import simultaneous.SibFair using (sib-twin)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; nl-ev)
open import simultaneous.TableDen using (Admits; Aligned; tab-at)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps; Out; RestAt)
open import simultaneous.TableFair using (LinkedOn; lv-of; Parts; Fair; Good; good; there′; back; fair-ext; Seated; abroad) renaming (seat-of to seated-at)
open import simultaneous.TablePos using (asRow; Ren; _⊕ˡ_; inst-ˡ; twin-ext; ⊑-⊕ˡ)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.LaneEndSched using (laneX; laneXt; readerR)
open import simultaneous.MergeCorr using (dec; module MergeCorr)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.SeatUnder using (module SeatUnder)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)

module SeatChain {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ uρ ρι ρ* uρ* env p p* ad ad* hiding (∧-l; ∧-r; outᵇ-t; outAt-t; outAt-E)

  -- Over the seating's plain half alone.
  module _ {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)

    module Over (Ps : PlainSeating) where
      open PlainSeating Ps
      open SeatUnder.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Ps
      open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lzs-sub)
      private
        module SR = RestAt (Out.rest Os)
        module RL′ {N} (L : LaneRec N) = RestAt (Out.rest (LaneRec.lane L))
        Ψ = maps env

      -- A subscription under a value's row, elaborated.
      own* : ℕ → Pos → List Label → Pos
      own* N q ls* = val* N q ⊕ˡ (ix 1 ∷ ls*)

      -- How a value's lane is subscribed.
      data Chain (N : ℕ) : ∀ {q a} → oM N q (out a) → Set where
        own    : ∀ {q a} {xo : oM N q (out a)} ls* → RS N xo ≡ q ⊕ [ ix 1 ] → laneX (RS* N xo) ≡ own* N q ls* → Chain N xo
        queued : ∀ {q a q₁ a₁} {xo : oM N q (out a)} {xo₁ : oM N q₁ (out a₁)} → Behind N xo xo₁ → Chain N xo₁ → Chain N xo

      nlv : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → ¬ RO.Late N q
      nlv N xo = nl-ev (RO.corr N) xo (λ ())

      ----------------------------------------------------------------------
      -- UNDER A VALUE'S ROW: the source's record at the value.

      -- The source's other rows, and its puts.
      own-below : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → ∀ ls* → Parts Ψ ρ (Out.rel Os) N (q ⊕ [ ix 1 ]) (own* N q ls*) (λ k → ¬ k ≡ q)
      own-below N xo ls* = SR.fair-below N xo tt (nlv N xo) (ix 1) [] (sub c₁) (ix 1 ∷ ix 0 ∷ ix 1 ∷ ls*)

      -- The value's own marker, a child beside.
      own-mark : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → ∀ ls* → Fair Ψ ρ N (q ⊕ [ ix 1 ]) (own* N q ls*) asRow (q ⊕ [ ix 0 ]) (val* N q ⊕ [ ix 0 ])
      own-mark N {q} xo ls* =
        own-sib (Out.rest Os) N xo tt (nlv N xo) 0 (sub c₁) (ix 1 ∷ ix 0 ∷ ix 0 ∷ []) (ix 1) [] (sub c₁) (ix 1 ∷ ix 0 ∷ ix 1 ∷ ls*)
          (twin-ext [] [] [] ls* (sib-twin q (val* N q) {0} {1} (λ ())))

      own-src-clear : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → ∀ ls* → SrcClear N (q ⊕ [ ix 1 ]) (own* N q ls*)
      own-src-clear N {q} xo ls* = mkSrcClear
        (λ zs zs* x u ne nl → proj₁ (own-below N xo ls*) zs zs* x u nl (λ { refl → ne (RO.func x xo) }))
        (λ zs zs* x ne pu → proj₂ (own-below N xo ls*) zs zs* x pu (λ { refl → ne (RO.func x xo) }))
        marks
        where
          marks : ∀ {b a′} zs zs* → oM N b (out a′) → Fair Ψ ρ N (q ⊕ [ ix 1 ]) (own* N q ls*) asRow ((b ⊕ [ ix 0 ]) ⊕ˡ zs) ((val* N b ⊕ [ ix 0 ]) ⊕ˡ zs*)
          marks {b} zs zs* x = dec (b ≟ᵖ q)
            (λ { refl → fair-ext {u = q ⊕ [ ix 0 ]} zs zs* (own-mark N xo ls*) })
            (λ ne → proj₁ (own-below N xo ls*) (ix 0 ∷ zs) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ zs*) x tt (nlv N x) ne)

      -- The value's subscription is seated.
      own-seated : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → ∀ ls* → Seated Ψ ρ N (q ⊕ [ ix 1 ]) (own* N q ls*)
      own-seated N xo ls* = SR.own-seat N xo tt (nlv N xo) (ix 1) [] (sub c₁) (ix 1 ∷ ix 0 ∷ ix 1 ∷ ls*)

      -- Two values' subscriptions, each another part's from the other.
      own-good : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → ∀ ls* ls*′ → ¬ q ≡ q′
               → Good Ψ ρ N (q ⊕ [ ix 1 ]) (own* N q ls*) (q′ ⊕ [ ix 1 ]) (own* N q′ ls*′)
      own-good N xo xo′ ls* ls*′ ne = good (seen xo xo′ ls* ls*′ (λ e → ne (sym e))) (seen xo′ xo ls*′ ls* ne) (abroad (own-seated N xo′ ls*′))
        where
          seen : ∀ {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → ∀ ws ws′ → ¬ q′ ≡ q
               → Fair Ψ ρ N (q ⊕ [ ix 1 ]) (own* N q ws) asRow (q′ ⊕ [ ix 1 ]) (own* N q′ ws′)
          seen x x′ ws ws′ n₀ = proj₁ (own-below N x ws) (ix 1 ∷ []) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ws′) x′ tt (nlv N x′) n₀

      own-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → ∀ ls* → p ≺ (q ⊕ [ ix 1 ]) × c₁ ≺ own* N q ls*
      own-after N {q} xo ls* = ≼-≺-≺ {p} {q} {q ⊕ [ ix 1 ]} (RO.after xo) (≺-ext q [])
                             , src-after N xo tt (nlv N xo) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ls*)

      own-inst : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → ∀ ls*
               → (instantOf (q ⊕ [ ix 1 ]) ≡ instantOf p ⇔ instantOf (own* N q ls*) ≡ instantOf c₁)
      own-inst N {q} xo ls* = mk⇔ to from
        where
          HS = Corr.home (RO.corr N) xo tt (nlv N xo)
          i* : instantOf (own* N q ls*) ≡ instantOf (RO.φ N q)
          i* = inst-ˡ (RO.φ N q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ls*)
          to : instantOf (q ⊕ [ ix 1 ]) ≡ instantOf p → instantOf (own* N q ls*) ≡ instantOf c₁
          to e = trans i* (trans (Equivalence.from HS (trans (sym (inst-⊕ q [ ix 1 ])) e)) (sym ic₁))
          from : instantOf (own* N q ls*) ≡ instantOf c₁ → instantOf (q ⊕ [ ix 1 ]) ≡ instantOf p
          from e = trans (inst-⊕ q [ ix 1 ]) (Equivalence.to HS (trans (sym i*) (trans e ic₁)))

      ----------------------------------------------------------------------
      -- BEHIND ANOTHER LANE.

      -- A row of a value's lane, read at another proof of the value.
      same-row : ∀ N {q a a′ k e} (xo : oM N q (out a)) (xo′ : oM N q (out a′)) → RT N xo k e → RS N xo ≺ k → RT N xo′ k e × RS N xo′ ≺ k
      same-row N xo xo′ y ly with o-func xo xo′
      ... | refl = lane→ N xo′ (→lane N xo y ly)

      -- Queued behind a value, whichever proof of it.
      behind-same : ∀ N {q a q₁ a₁ q₂ a₂} {xo : oM N q (out a)} {xo₁ : oM N q₁ (out a₁)} (xo₂ : oM N q₂ (out a₂)) → q₁ ≡ q₂ → Behind N xo xo₁ → Behind N xo xo₂
      behind-same N {xo₁ = xo₁} xo₂ refl (mkBehind c y ly h e ls* e*) =
        let (y₂ , ly₂) = same-row N xo₁ xo₂ y ly in
        mkBehind c y₂ ly₂ h e ls* (trans e* (cong (λ R → lφ R c ⊕ˡ (ix 1 ∷ ls*))
          (just-injective (trans (sym (lns-holder N xo₁ y ly)) (lns-holder N xo₂ y₂ ly₂)))))

      -- A lane ends once: past an end, only pins.
      end-one : ∀ N {q a c c′} (xo : oM N q (out a)) → RT N xo c end → RT N xo c′ end → c ≡ c′
      end-one N {c = c} {c′} xo y y′ = go (≼-or-≻ c c′)
        where
          I = tab-at n (f (LaneRec.a (RC N xo))) uρ (lw env) (LaneRec.adm (RC N xo)) N
          no : ∀ {a b} → RT N xo a end → RT N xo b end → ¬ a ≺ b
          no ya yb lt with InvAt.quiet I (rt-tab N xo ya) (rt-tab N xo yb) lt
          ... | _ , () , _
          go : c ≼ c′ ⊎ c′ ≺ c → c ≡ c′
          go (inj₂ lt) = ⊥-elim (no y′ y lt)
          go (inj₁ le) = [ (λ lt → ⊥-elim (no y y′ lt)) , (λ e → e) ]′ (≼-split {c} {c′} le)

      -- A lane sees whatever a lane it is queued behind does.
      src-map : ∀ {N w w* v v*} → (∀ {b u u*} → Fair Ψ ρ N w w* b u u* → Fair Ψ ρ N v v* b u u*) → SrcClear N w w* → SrcClear N v v*
      src-map to C = mkSrcClear (λ zs zs* x u ne nl → to (SrcClear.rows C zs zs* x u ne nl)) (λ zs zs* x ne pu → to (SrcClear.puts C zs zs* x ne pu))
                                (λ zs zs* x → to (SrcClear.marks C zs zs* x))

      chain-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} {xo : oM N q (out a)} → Chain N xo → SrcClear N (RS N xo) (laneX (RS* N xo))
      chain-src N {xo = xo} (own ls* e e*) = subst₂ (SrcClear N) (sym e) (sym e*) (own-src-clear N xo ls*)
      chain-src N (queued B C) = src-map (λ F → behind-see N B F) (chain-src N C)

      -- A lane is seated where it subscribes.
      lane-seat : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → Seated Ψ ρ N (RS N xo) (laneX (RS* N xo))
      lane-seat N xo = seated-at (LaneRec.lkX (RC N xo)) N ⦃ rc-ok N xo ⦄

      -- Where a lane queued behind another is subscribed, past that other.
      behind-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q₁ a₁} {xo : oM N q (out a)} {xo₁ : oM N q₁ (out a₁)} → Behind N xo xo₁
                  → RS N xo₁ ≺ RS N xo × laneX (RS* N xo₁) ≺ laneX (RS* N xo)
      behind-past N {xo₁ = xo₁} (mkBehind c y ly _ e ls* e*) =
          subst (RS N xo₁ ≺_) (sym e) (≺-trans {RS N xo₁} {c} {c ⊕ [ ix 1 ]} ly (≺-ext c []))
        , subst (laneX (RS* N xo₁) ≺_) (sym (trans e* (lφ-ext (RC N xo₁) c (ix 1 ∷ ls*))))
            (≼-≺-≺ {laneX (RS* N xo₁)} {φc} {φc ⊕ˡ (rd ∷ tl)} (Rel.after-φ (Out.rel (LaneRec.lane (RC N xo₁))) ⦃ rc-ok N xo₁ ⦄ (rt-tab N xo₁ y) tt (end-nl N xo₁ y ly))
              (past-ˡ φc {rd} {tl}))
        where
          φc = Rel.φ (Out.rel (LaneRec.lane (RC N xo₁))) N c
          rd = sub (readerR (LaneRec.stE (RC N xo₁)))
          tl = proj₁ (lzs-sub (RC N xo₁) c) ++ ix 1 ∷ ls*
          past-ˡ : ∀ x {l ls} → x ≺ (x ⊕ˡ (l ∷ ls))
          past-ˡ x {l} {ls} = ≺-≼-≺ {x} {x ⊕ [ l ]} {(x ⊕ [ l ]) ⊕ˡ ls} (≺-ext x []) (⊑-≼ (⊑-⊕ˡ (x ⊕ [ l ]) ls))

      chain-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} {xo : oM N q (out a)} → Chain N xo → p ≺ RS N xo × c₁ ≺ laneX (RS* N xo)
      chain-after N {xo = xo} (own ls* e e*) =
        subst (p ≺_) (sym e) (proj₁ (own-after N xo ls*)) , subst (c₁ ≺_) (sym e*) (proj₂ (own-after N xo ls*))
      chain-after N {xo = xo} (queued {xo₁ = xo₁} B C) =
        let (l , l*) = behind-past N B ; (m , m*) = chain-after N C in
        ≺-trans {p} {RS N xo₁} {RS N xo} m l , ≺-trans {c₁} {laneX (RS* N xo₁)} {laneX (RS* N xo)} m* l*

      -- A position past a burst's start, in the instant of a row past both
      -- starts, is in the burst exactly when the row is, on both sides: a
      -- burst spans every position between its ends (`btw`).
      inst-step : ∀ {a a* s s* c c* w w*} → a ≺ s → s ≺ c → a* ≺ s* → s* ≼ c*
                → instantOf w ≡ instantOf c → instantOf w* ≡ instantOf c*
                → (instantOf c* ≡ instantOf s* ⇔ instantOf c ≡ instantOf s)
                → (instantOf s ≡ instantOf a ⇔ instantOf s* ≡ instantOf a*)
                → (instantOf w ≡ instantOf a ⇔ instantOf w* ≡ instantOf a*)
      inst-step {a} {a*} {s} {s*} {c} {c*} {w} {w*} as sc as* sc* iw iw* H I = mk⇔ to from
        where
          to : instantOf w ≡ instantOf a → instantOf w* ≡ instantOf a*
          to e = trans iw* (trans (Equivalence.from H (trans ica (sym iS))) (Equivalence.to I iS))
            where
              ica : instantOf c ≡ instantOf a
              ica = trans (sym iw) e
              iS : instantOf s ≡ instantOf a
              iS = btw a s c as sc (sym ica)
          from : instantOf w* ≡ instantOf a* → instantOf w ≡ instantOf a
          from e = trans iw (trans (Equivalence.to H (trans ica* (sym iS*))) (Equivalence.from I iS*))
            where
              ica* : instantOf c* ≡ instantOf a*
              ica* = trans (sym iw*) e
              iS* : instantOf s* ≡ instantOf a*
              iS* = [ (λ lt → btw a* s* c* as* lt (sym ica*)) , (λ eq → subst (λ z → instantOf z ≡ instantOf a*) (sym eq) ica*) ]′ (≼-split {s*} {c*} sc*)

      chain-inst : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} {xo : oM N q (out a)} → Chain N xo
                 → (instantOf (RS N xo) ≡ instantOf p ⇔ instantOf (laneX (RS* N xo)) ≡ instantOf c₁)
      chain-inst N {xo = xo} (own ls* e e*) =
        subst₂ (λ w w* → instantOf w ≡ instantOf p ⇔ instantOf w* ≡ instantOf c₁) (sym e) (sym e*) (own-inst N xo ls*)
      chain-inst N {xo = xo} (queued {xo₁ = xo₁} (mkBehind c y ly _ e ls* e*) C) =
        inst-step {p} {c₁} {RS N xo₁} {laneX (RS* N xo₁)} {c} {φc} {RS N xo} {laneX (RS* N xo)}
          (proj₁ A′) ly (proj₂ A′) (Rel.after-φ R₁ ⦃ rc-ok N xo₁ ⦄ (rt-tab N xo₁ y) tt nl)
          (trans (cong instantOf e) (inst-⊕ c [ ix 1 ]))
          (trans (cong instantOf (trans e* (lφ-ext (RC N xo₁) c (ix 1 ∷ ls*)))) (inst-ˡ φc (sub (readerR (LaneRec.stE (RC N xo₁))) ∷ (proj₁ (lzs-sub (RC N xo₁) c) ++ (ix 1 ∷ ls*)))))
          (Corr.home (Rel.corr R₁ N ⦃ rc-ok N xo₁ ⦄) (rt-tab N xo₁ y) tt nl)
          (chain-inst N C)
        where
          R₁ = Out.rel (LaneRec.lane (RC N xo₁))
          φc = Rel.φ R₁ N c
          nl = end-nl N xo₁ y ly
          A′ = chain-after N C

      ----------------------------------------------------------------------
      -- TWO LANES.  An end hands off to one value's lane (`hand-one`); so a
      -- lane queued behind the last of a chain is another chain's lane, or
      -- the chain is queued under it.
      module Chained (chain : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → Chain N xo)
                     (hand-one : ∀ N {q a q′ a′ q₁ a₁ c} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} {xo₁ : oM N q₁ (out a₁)}
                               → RT N xo₁ c end → Hand N c → RS N xo ≡ c ⊕ [ ix 1 ] → RS N xo′ ≡ c ⊕ [ ix 1 ] → q ≡ q′) where

        LGood : ∀ N {q a} → oM N q (out a) → Pos → Pos → Set₁
        LGood N xo = Good Ψ ρ N (RS N xo) (laneX (RS* N xo))

        Tri : ∀ N {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → Set₁
        Tri N xo xo′ = Under N xo xo′ ⊎ Under N xo′ xo ⊎ LGood N xo (RS N xo′) (laneX (RS* N xo′))

        behind-one : ∀ N {q a q′ a′ q₁ a₁} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} {xo₁ : oM N q₁ (out a₁)} → Behind N xo xo₁ → Behind N xo′ xo₁ → q ≡ q′
        behind-one N {xo = xo} {xo′} {xo₁} (mkBehind c y _ h e _ _) (mkBehind c′ y′ _ _ e′ _ _) =
          hand-one N {xo = xo} {xo′} {xo₁} y h e (trans e′ (cong (_⊕ [ ix 1 ]) (end-one N xo₁ y′ y)))

        under-last : ∀ N {q a q′ a′ q₁ a₁} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} {xo₁ : oM N q₁ (out a₁)}
                   → Under N xo′ xo₁ → Behind N xo xo₁ → q′ ≡ q ⊎ Under N xo′ xo
        under-last N {xo = xo} (under₁ B′) B = inj₁ (behind-one N B′ B)
        under-last N {xo = xo} (under⁺ B″ U) B =
          inj₂ ([ (λ e → under₁ (behind-same N xo e B″)) , (λ U′ → under⁺ B″ U′) ]′ (under-last N U B))

        swap : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} → Tri N xo xo′ → Tri N xo′ xo
        swap N (inj₁ U)        = inj₂ (inj₁ U)
        swap N (inj₂ (inj₁ U)) = inj₁ U
        swap N {xo = xo} (inj₂ (inj₂ G)) = inj₂ (inj₂ (good (back G) (there′ G) (abroad (lane-seat N xo))))

        -- From the lane one is queued behind, to it.
        tri-step : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ q₁ a₁} {xo : oM N q (out a)} {xo₁ : oM N q₁ (out a₁)} (xo′ : oM N q′ (out a′)) → Behind N xo xo₁
                 → (¬ q₁ ≡ q′ → Tri N xo₁ xo′) → ¬ q ≡ q′ → Tri N xo xo′
        tri-step N {q′ = q′} {q₁ = q₁} {xo = xo} xo′ B T₁ ne = dec (q₁ ≟ᵖ q′) (λ e → inj₁ (under₁ (behind-same N xo′ e B))) (λ n₁ → go (T₁ n₁))
          where
            go : Tri N _ xo′ → Tri N xo xo′
            go (inj₁ U)        = inj₁ (under⁺ B U)
            go (inj₂ (inj₁ U)) = [ (λ e → ⊥-elim (ne (sym e))) , (λ U′ → inj₂ (inj₁ U′)) ]′ (under-last N U B)
            go (inj₂ (inj₂ G)) = inj₂ (inj₂ (step-good N B G))

        tri : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} → Chain N xo → Chain N xo′ → ¬ q ≡ q′ → Tri N xo xo′
        tri N {xo = xo} {xo′} (own ls* e e*) (own ls*′ e′ e*′) ne =
          inj₂ (inj₂ (subst₂ (LGood N xo) (sym e′) (sym e*′)
            (subst₂ (λ w w* → Good Ψ ρ N w w* _ _) (sym e) (sym e*) (own-good N xo xo′ ls* ls*′ ne))))
        tri N {xo′ = xo′} (queued B C) C′ ne = tri-step N xo′ B (tri N C C′) ne
        tri N {xo = xo} C@(own _ _ _) (queued B C′) ne =
          swap N (tri-step N xo B (λ n₁ → swap N (tri N C C′ (λ e → n₁ (sym e)))) (λ e → ne (sym e)))

        -- A lane another part's to a subscription is seen from it.
        apart-clear : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a w w*} (xo : oM N q (out a)) → LGood N xo w w* → Clear N xo w w*
        apart-clear N {w = w} {w*} xo G =
          mkClear ((λ zs zs* x un nl _ → proj₁ FA zs zs* x un nl tt) , (λ zs zs* x pu _ → proj₂ FA zs zs* x pu tt))
            (λ {c} zs zs* y ly _ → subst (Fair Ψ ρ N w w* asRow ((c ⊕ [ ix 0 ]) ⊕ˡ zs)) (sym (lφ-ext R c (ix 0 ∷ zs*)))
               (proj₁ FA (ix 0 ∷ zs) (sub (readerR (LaneRec.stE R)) ∷ (proj₁ (lzs-sub R c) ++ (ix 0 ∷ zs*))) (rt-tab N xo y) tt (end-nl N xo y ly) tt))
          where
            R = RC N xo
            FA = RL′.fair-apart R N ⦃ rc-ok N xo ⦄ G

        hangs-of : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → Tri N xo xo′ → Clear N xo′ (RS N xo) (laneX (RS* N xo)) ⊎ Under N xo′ xo
        hangs-of N xo xo′ (inj₁ U)        = inj₁ (under-fair N U)
        hangs-of N xo xo′ (inj₂ (inj₁ U)) = inj₂ U
        hangs-of N xo xo′ (inj₂ (inj₂ G)) = inj₁ (apart-clear N xo′ (good (back G) (there′ G) (abroad (lane-seat N xo))))

        back-of : ∀ N {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → Tri N xo xo′
                → Fair Ψ ρ N (RS N xo′) (laneX (RS* N xo′)) asRow (RS N xo) (laneX (RS* N xo)) ⊎ Under N xo xo′ ⊎ Under N xo′ xo
        back-of N xo xo′ (inj₁ U)        = inj₂ (inj₁ U)
        back-of N xo xo′ (inj₂ (inj₁ U)) = inj₂ (inj₂ U)
        back-of N xo xo′ (inj₂ (inj₂ G)) = inj₁ (back G)

        -- A lane's subscription a row's to another lane, or one of them
        -- queued under the other.
        lanes-back : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
                   → Fair Ψ ρ N (RS N xo′) (laneX (RS* N xo′)) asRow (RS N xo) (laneX (RS* N xo)) ⊎ Under N xo xo′ ⊎ Under N xo′ xo
        lanes-back N xo xo′ ne = back-of N xo xo′ (tri N (chain N xo) (chain N xo′) (λ e → ne (sym e)))

  -- THE SEAT ORDER, for a joiner over the seating.
  module Ord {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
             (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J
    open SeatUnder.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk plain using (mkBehind)
    open Over Os Ls Lc al lk plain

    -- A lane's seat's row is imaged in its elaborated subscription's
    -- instant.
    chain-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} {xo : oM N q (out a)} → Chain N xo → instantOf (φ′ N (LaneRec.seat (RC N xo) ⊕ [ ix 0 ])) ≡ instantOf (RS* N xo)
    chain-img N {xo = xo} C = trans (go C) (inst-ˡ (RS* N xo) (ix 0 ∷ ix 1 ∷ laneXt (RS* N xo)))
      where
        at : ∀ {c v ls} → LaneRec.seat (RC N xo) ≡ c → φ′ N (c ⊕ [ ix 0 ]) ≡ v ⊕ [ ix 0 ] → laneX (RS* N xo) ≡ v ⊕ˡ ls
           → instantOf (φ′ N (LaneRec.seat (RC N xo) ⊕ [ ix 0 ])) ≡ instantOf (laneX (RS* N xo))
        at {v = v} {ls} refl i e* = trans (cong instantOf i) (trans (inst-⊕ v [ ix 0 ]) (sym (trans (cong instantOf e*) (inst-ˡ v ls))))
        go : Chain N xo → instantOf (φ′ N (LaneRec.seat (RC N xo) ⊕ [ ix 0 ])) ≡ instantOf (laneX (RS* N xo))
        go (own ls* e e*) = at {ls = ix 1 ∷ ls*} (⊕-injˡ (LaneRec.seat (RC N xo)) _ e) (mg-φ-mark N xo) e*
        go (queued {xo₁ = xo₁} (mkBehind c y ly h e ls* e*) _) = at {v = lφ (RC N xo₁) c} {ls = ix 1 ∷ ls*} (⊕-injˡ (LaneRec.seat (RC N xo)) c e) (hand-φ N xo₁ y h) e*

    ord : (chain : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → Chain N xo)
          (hand-one : ∀ N {q a q′ a′ q₁ a₁ c} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} {xo₁ : oM N q₁ (out a₁)}
                    → RT N xo₁ c end → Hand N c → RS N xo ≡ c ⊕ [ ix 1 ] → RS N xo′ ≡ c ⊕ [ ix 1 ] → q ≡ q′) → SeatOrd
    SeatOrd.src-clear  (ord chain hand-one) N xo = chain-src N (chain N xo)
    SeatOrd.lanes-hang (ord chain hand-one) N xo xo′ ne = Chained.hangs-of chain (λ N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁} → hand-one N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁}) N xo xo′ (Chained.tri chain (λ N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁} → hand-one N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁}) N (chain N xo) (chain N xo′) (λ e → ne (sym e)))
    SeatOrd.sub-after  (ord chain hand-one) N xo = chain-after N (chain N xo)
    SeatOrd.sub-inst   (ord chain hand-one) N xo = chain-inst N (chain N xo)
    SeatOrd.seat-img   (ord chain hand-one) N xo = chain-img N (chain N xo)
