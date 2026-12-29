{-# OPTIONS --safe --guardedness #-}

-- A SEATING'S ORDER, FROM ITS CHAINS (`ord`): every value's lane is
-- subscribed under the value's own row, or where another lane's end hands
-- off, that lane likewise (`Chain`).  What holds of a lane under its
-- value's row is the source's record's, and it carries along a
-- chain from under the handed-off end (`SeatUnder`).  Of two
-- lanes one is queued under the other's end, or each is another part's to
-- the other (`tri`).
module simultaneous.SeatChain where

open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe.Properties using (just-injective)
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
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Instants using (btw)
open import simultaneous.OwnSib using (own-sib)
open import simultaneous.Readings using (instantOf)
open import simultaneous.SibFair using (sib-twin)
open import simultaneous.TableCorr using (Rel; Corr; nl-ev)
open import simultaneous.TableDen using (Admits; Aligned; tab-at)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps; Out; RestAt)
open import simultaneous.TableFair using (LinkedOn; Parts; Fair; Good; good; there′; back; fair-ext; Seated; abroad) renaming (seat-of to seated-at)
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
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ ρι ρ* env p p* ad ad* hiding (∧-l; ∧-r; outᵇ-t; outAt-t; outAt-E)

  -- Over the seating's plain half alone.
  module _ (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC)

    module Over (Ps : PlainSeating) where
      open PlainSeating Ps
      open SeatUnder.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Ps
      open LaneCorr.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls using (lzs-sub)
      private
        module SR = RestAt (Out.rest Os)
        module RL′ (L : LaneRec) = RestAt (Out.rest (LaneRec.lane L))
        Ψ = maps env

      -- A subscription under a value's row, elaborated.
      own* : Pos → List Label → Pos
      own* q ls* = val* q ⊕ˡ (ix 1 ∷ ls*)

      -- How a value's lane is subscribed.
      data Chain : ∀ {q a} → oM q (out a) → Set where
        own    : ∀ {q a} {xo : oM q (out a)} ls* → RS xo ≡ q ⊕ [ ix 1 ] → laneX (RS* xo) ≡ own* q ls* → Chain xo
        queued : ∀ {q a q₁ a₁} {xo : oM q (out a)} {xo₁ : oM q₁ (out a₁)} → Behind xo xo₁ → Chain xo₁ → Chain xo

      nlv : ∀ {q a} → oM q (out a) → ¬ RO.Late q
      nlv xo = nl-ev RO.corr xo (λ ())

      ----------------------------------------------------------------------
      -- UNDER A VALUE'S ROW: the source's record at the value.

      -- The source's other rows, and its puts.
      own-below : ∀ {q a} → oM q (out a) → ∀ ls* → Parts Ψ ρ (Out.rel Os) (q ⊕ [ ix 1 ]) (own* q ls*) (λ k → ¬ k ≡ q)
      own-below xo ls* = SR.fair-below xo tt (nlv xo) (ix 1) [] (sub c₁) (ix 1 ∷ ix 0 ∷ ix 1 ∷ ls*)

      -- The value's own marker, a child beside.
      own-mark : ∀ {q a} → oM q (out a) → ∀ ls* → Fair Ψ ρ (q ⊕ [ ix 1 ]) (own* q ls*) asRow (q ⊕ [ ix 0 ]) (val* q ⊕ [ ix 0 ])
      own-mark {q} xo ls* =
        own-sib (Out.rest Os) xo tt (nlv xo) 0 (sub c₁) (ix 1 ∷ ix 0 ∷ ix 0 ∷ []) (ix 1) [] (sub c₁) (ix 1 ∷ ix 0 ∷ ix 1 ∷ ls*)
          (twin-ext [] [] [] ls* (sib-twin q (val* q) {0} {1} (λ ())))

      own-src-clear : ∀ {q a} → oM q (out a) → ∀ ls* → SrcClear (q ⊕ [ ix 1 ]) (own* q ls*)
      own-src-clear {q} xo ls* = mkSrcClear
        (λ zs zs* x u ne nl → proj₁ (own-below xo ls*) zs zs* x u nl (λ { refl → ne (RO.func x xo) }))
        (λ zs zs* x ne pu → proj₂ (own-below xo ls*) zs zs* x pu (λ { refl → ne (RO.func x xo) }))
        marks
        where
          marks : ∀ {b a′} zs zs* → oM b (out a′) → Fair Ψ ρ (q ⊕ [ ix 1 ]) (own* q ls*) asRow ((b ⊕ [ ix 0 ]) ⊕ˡ zs) ((val* b ⊕ [ ix 0 ]) ⊕ˡ zs*)
          marks {b} zs zs* x = dec (b ≟ᵖ q)
            (λ { refl → fair-ext {u = q ⊕ [ ix 0 ]} zs zs* (own-mark xo ls*) })
            (λ ne → proj₁ (own-below xo ls*) (ix 0 ∷ zs) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ zs*) x tt (nlv x) ne)

      -- The value's subscription is seated.
      own-seated : ∀ {q a} → oM q (out a) → ∀ ls* → Seated Ψ ρ (q ⊕ [ ix 1 ]) (own* q ls*)
      own-seated xo ls* = SR.own-seat xo tt (nlv xo) (ix 1) [] (sub c₁) (ix 1 ∷ ix 0 ∷ ix 1 ∷ ls*)

      -- Two values' subscriptions, each another part's from the other.
      own-good : ∀ {q a q′ a′} → oM q (out a) → oM q′ (out a′) → ∀ ls* ls*′ → ¬ q ≡ q′
               → Good Ψ ρ (q ⊕ [ ix 1 ]) (own* q ls*) (q′ ⊕ [ ix 1 ]) (own* q′ ls*′)
      own-good xo xo′ ls* ls*′ ne = good (seen xo xo′ ls* ls*′ (λ e → ne (sym e))) (seen xo′ xo ls*′ ls* ne) (abroad (own-seated xo′ ls*′))
        where
          seen : ∀ {q a q′ a′} → oM q (out a) → oM q′ (out a′) → ∀ ws ws′ → ¬ q′ ≡ q
               → Fair Ψ ρ (q ⊕ [ ix 1 ]) (own* q ws) asRow (q′ ⊕ [ ix 1 ]) (own* q′ ws′)
          seen x x′ ws ws′ n₀ = proj₁ (own-below x ws) (ix 1 ∷ []) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ws′) x′ tt (nlv x′) n₀

      own-after : ∀ {q a} → oM q (out a) → ∀ ls* → p ≺ (q ⊕ [ ix 1 ]) × c₁ ≺ own* q ls*
      own-after {q} xo ls* = ≼-≺-≺ {p} {q} {q ⊕ [ ix 1 ]} (RO.after xo) (≺-ext q [])
                             , src-after xo tt (nlv xo) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ls*)

      own-inst : ∀ {q a} → oM q (out a) → ∀ ls*
               → (instantOf (q ⊕ [ ix 1 ]) ≡ instantOf p ⇔ instantOf (own* q ls*) ≡ instantOf c₁)
      own-inst {q} xo ls* = mk⇔ to from
        where
          HS = Corr.home RO.corr xo tt (nlv xo)
          i* : instantOf (own* q ls*) ≡ instantOf (RO.φ q)
          i* = inst-ˡ (RO.φ q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ls*)
          to : instantOf (q ⊕ [ ix 1 ]) ≡ instantOf p → instantOf (own* q ls*) ≡ instantOf c₁
          to e = trans i* (trans (Equivalence.from HS (trans (sym (inst-⊕ q [ ix 1 ])) e)) (sym ic₁))
          from : instantOf (own* q ls*) ≡ instantOf c₁ → instantOf (q ⊕ [ ix 1 ]) ≡ instantOf p
          from e = trans (inst-⊕ q [ ix 1 ]) (Equivalence.to HS (trans (sym i*) (trans e ic₁)))

      ----------------------------------------------------------------------
      -- BEHIND ANOTHER LANE.

      -- A row of a value's lane, read at another proof of the value.
      same-row : ∀ {q a a′ k e} (xo : oM q (out a)) (xo′ : oM q (out a′)) → RT xo k e → RS xo ≺ k → RT xo′ k e × RS xo′ ≺ k
      same-row xo xo′ y ly with o-func xo xo′
      ... | refl = lane→ xo′ (→lane xo y ly)

      -- Queued behind a value, whichever proof of it.
      behind-same : ∀ {q a q₁ a₁ q₂ a₂} {xo : oM q (out a)} {xo₁ : oM q₁ (out a₁)} (xo₂ : oM q₂ (out a₂)) → q₁ ≡ q₂ → Behind xo xo₁ → Behind xo xo₂
      behind-same {xo₁ = xo₁} xo₂ refl (mkBehind c y ly h e ls* e*) =
        let (y₂ , ly₂) = same-row xo₁ xo₂ y ly in
        mkBehind c y₂ ly₂ h e ls* (trans e* (cong (λ R → lφ R c ⊕ˡ (ix 1 ∷ ls*))
          (just-injective (trans (sym (lns-holder xo₁ y ly)) (lns-holder xo₂ y₂ ly₂)))))

      -- A lane ends once: past an end, only pins.
      end-one : ∀ {q a c c′} (xo : oM q (out a)) → RT xo c end → RT xo c′ end → c ≡ c′
      end-one {c = c} {c′} xo y y′ = go (≼-or-≻ c c′)
        where
          I = tab-at n (f (LaneRec.a (RC xo))) (lw env) (LaneRec.adm (RC xo))
          no : ∀ {a b} → RT xo a end → RT xo b end → ¬ a ≺ b
          no ya yb lt with InvAt.quiet I (rt-tab xo ya) (rt-tab xo yb) lt
          ... | _ , () , _
          go : c ≼ c′ ⊎ c′ ≺ c → c ≡ c′
          go (inj₂ lt) = ⊥-elim (no y′ y lt)
          go (inj₁ le) = [ (λ lt → ⊥-elim (no y y′ lt)) , (λ e → e) ]′ (≼-split {c} {c′} le)

      -- A lane sees whatever a lane it is queued behind does.
      src-map : ∀ {w w* v v*} → (∀ {b u u*} → Fair Ψ ρ w w* b u u* → Fair Ψ ρ v v* b u u*) → SrcClear w w* → SrcClear v v*
      src-map to C = mkSrcClear (λ zs zs* x u ne nl → to (SrcClear.rows C zs zs* x u ne nl)) (λ zs zs* x ne pu → to (SrcClear.puts C zs zs* x ne pu))
                                (λ zs zs* x → to (SrcClear.marks C zs zs* x))

      chain-src : ∀ {q a} {xo : oM q (out a)} → Chain xo → SrcClear (RS xo) (laneX (RS* xo))
      chain-src {xo = xo} (own ls* e e*) = subst₂ SrcClear (sym e) (sym e*) (own-src-clear xo ls*)
      chain-src (queued B C) = src-map (λ F → behind-see B F) (chain-src C)

      -- A lane is seated where it subscribes.
      lane-seat : ∀ {q a} (xo : oM q (out a)) → Seated Ψ ρ (RS xo) (laneX (RS* xo))
      lane-seat xo = seated-at (LaneRec.lkX (RC xo))

      -- Where a lane queued behind another is subscribed, past that other.
      behind-past : ∀ {q a q₁ a₁} {xo : oM q (out a)} {xo₁ : oM q₁ (out a₁)} → Behind xo xo₁
                  → RS xo₁ ≺ RS xo × laneX (RS* xo₁) ≺ laneX (RS* xo)
      behind-past {xo₁ = xo₁} (mkBehind c y ly _ e ls* e*) =
          subst (RS xo₁ ≺_) (sym e) (≺-trans {RS xo₁} {c} {c ⊕ [ ix 1 ]} ly (≺-ext c []))
        , subst (laneX (RS* xo₁) ≺_) (sym (trans e* (lφ-ext (RC xo₁) c (ix 1 ∷ ls*))))
            (≼-≺-≺ {laneX (RS* xo₁)} {φc} {φc ⊕ˡ (rd ∷ tl)} (Rel.after-φ (Out.rel (LaneRec.lane (RC xo₁))) (rt-tab xo₁ y) tt (end-nl xo₁ y ly))
              (past-ˡ φc {rd} {tl}))
        where
          φc = Rel.φ (Out.rel (LaneRec.lane (RC xo₁))) c
          rd = sub (readerR (LaneRec.stE (RC xo₁)))
          tl = proj₁ (lzs-sub (RC xo₁) c) ++ ix 1 ∷ ls*
          past-ˡ : ∀ x {l ls} → x ≺ (x ⊕ˡ (l ∷ ls))
          past-ˡ x {l} {ls} = ≺-≼-≺ {x} {x ⊕ [ l ]} {(x ⊕ [ l ]) ⊕ˡ ls} (≺-ext x []) (⊑-≼ (⊑-⊕ˡ (x ⊕ [ l ]) ls))

      chain-after : ∀ {q a} {xo : oM q (out a)} → Chain xo → p ≺ RS xo × c₁ ≺ laneX (RS* xo)
      chain-after {xo = xo} (own ls* e e*) =
        subst (p ≺_) (sym e) (proj₁ (own-after xo ls*)) , subst (c₁ ≺_) (sym e*) (proj₂ (own-after xo ls*))
      chain-after {xo = xo} (queued {xo₁ = xo₁} B C) =
        let (l , l*) = behind-past B ; (m , m*) = chain-after C in
        ≺-trans {p} {RS xo₁} {RS xo} m l , ≺-trans {c₁} {laneX (RS* xo₁)} {laneX (RS* xo)} m* l*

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

      chain-inst : ∀ {q a} {xo : oM q (out a)} → Chain xo
                 → (instantOf (RS xo) ≡ instantOf p ⇔ instantOf (laneX (RS* xo)) ≡ instantOf c₁)
      chain-inst {xo = xo} (own ls* e e*) =
        subst₂ (λ w w* → instantOf w ≡ instantOf p ⇔ instantOf w* ≡ instantOf c₁) (sym e) (sym e*) (own-inst xo ls*)
      chain-inst {xo = xo} (queued {xo₁ = xo₁} (mkBehind c y ly _ e ls* e*) C) =
        inst-step {p} {c₁} {RS xo₁} {laneX (RS* xo₁)} {c} {φc} {RS xo} {laneX (RS* xo)}
          (proj₁ A′) ly (proj₂ A′) (Rel.after-φ R₁ (rt-tab xo₁ y) tt nl)
          (trans (cong instantOf e) (inst-⊕ c [ ix 1 ]))
          (trans (cong instantOf (trans e* (lφ-ext (RC xo₁) c (ix 1 ∷ ls*)))) (inst-ˡ φc (sub (readerR (LaneRec.stE (RC xo₁))) ∷ (proj₁ (lzs-sub (RC xo₁) c) ++ (ix 1 ∷ ls*)))))
          (Corr.home (Rel.corr R₁) (rt-tab xo₁ y) tt nl)
          (chain-inst C)
        where
          R₁ = Out.rel (LaneRec.lane (RC xo₁))
          φc = Rel.φ R₁ c
          nl = end-nl xo₁ y ly
          A′ = chain-after C

      ----------------------------------------------------------------------
      -- TWO LANES.  An end hands off to one value's lane (`hand-one`); so a
      -- lane queued behind the last of a chain is another chain's lane, or
      -- the chain is queued under it.
      module Chained (chain : ∀ {q a} (xo : oM q (out a)) → Chain xo)
                     (hand-one : ∀ {q a q′ a′ q₁ a₁ c} {xo : oM q (out a)} {xo′ : oM q′ (out a′)} {xo₁ : oM q₁ (out a₁)}
                               → RT xo₁ c end → Hand c → RS xo ≡ c ⊕ [ ix 1 ] → RS xo′ ≡ c ⊕ [ ix 1 ] → q ≡ q′) where

        LGood : ∀ {q a} → oM q (out a) → Pos → Pos → Set₁
        LGood xo = Good Ψ ρ (RS xo) (laneX (RS* xo))

        Tri : ∀ {q a q′ a′} → oM q (out a) → oM q′ (out a′) → Set₁
        Tri xo xo′ = Under xo xo′ ⊎ Under xo′ xo ⊎ LGood xo (RS xo′) (laneX (RS* xo′))

        behind-one : ∀ {q a q′ a′ q₁ a₁} {xo : oM q (out a)} {xo′ : oM q′ (out a′)} {xo₁ : oM q₁ (out a₁)} → Behind xo xo₁ → Behind xo′ xo₁ → q ≡ q′
        behind-one {xo = xo} {xo′} {xo₁} (mkBehind c y _ h e _ _) (mkBehind c′ y′ _ _ e′ _ _) =
          hand-one {xo = xo} {xo′} {xo₁} y h e (trans e′ (cong (_⊕ [ ix 1 ]) (end-one xo₁ y′ y)))

        under-last : ∀ {q a q′ a′ q₁ a₁} {xo : oM q (out a)} {xo′ : oM q′ (out a′)} {xo₁ : oM q₁ (out a₁)}
                   → Under xo′ xo₁ → Behind xo xo₁ → q′ ≡ q ⊎ Under xo′ xo
        under-last {xo = xo} (under₁ B′) B = inj₁ (behind-one B′ B)
        under-last {xo = xo} (under⁺ B″ U) B =
          inj₂ ([ (λ e → under₁ (behind-same xo e B″)) , (λ U′ → under⁺ B″ U′) ]′ (under-last U B))

        swap : ∀ {q a q′ a′} {xo : oM q (out a)} {xo′ : oM q′ (out a′)} → Tri xo xo′ → Tri xo′ xo
        swap (inj₁ U)        = inj₂ (inj₁ U)
        swap (inj₂ (inj₁ U)) = inj₁ U
        swap {xo = xo} (inj₂ (inj₂ G)) = inj₂ (inj₂ (good (back G) (there′ G) (abroad (lane-seat xo))))

        -- From the lane one is queued behind, to it.
        tri-step : ∀ {q a q′ a′ q₁ a₁} {xo : oM q (out a)} {xo₁ : oM q₁ (out a₁)} (xo′ : oM q′ (out a′)) → Behind xo xo₁
                 → (¬ q₁ ≡ q′ → Tri xo₁ xo′) → ¬ q ≡ q′ → Tri xo xo′
        tri-step {q′ = q′} {q₁ = q₁} {xo = xo} xo′ B T₁ ne = dec (q₁ ≟ᵖ q′) (λ e → inj₁ (under₁ (behind-same xo′ e B))) (λ n₁ → go (T₁ n₁))
          where
            go : Tri _ xo′ → Tri xo xo′
            go (inj₁ U)        = inj₁ (under⁺ B U)
            go (inj₂ (inj₁ U)) = [ (λ e → ⊥-elim (ne (sym e))) , (λ U′ → inj₂ (inj₁ U′)) ]′ (under-last U B)
            go (inj₂ (inj₂ G)) = inj₂ (inj₂ (step-good B G))

        tri : ∀ {q a q′ a′} {xo : oM q (out a)} {xo′ : oM q′ (out a′)} → Chain xo → Chain xo′ → ¬ q ≡ q′ → Tri xo xo′
        tri {xo = xo} {xo′} (own ls* e e*) (own ls*′ e′ e*′) ne =
          inj₂ (inj₂ (subst₂ (LGood xo) (sym e′) (sym e*′)
            (subst₂ (λ w w* → Good Ψ ρ w w* _ _) (sym e) (sym e*) (own-good xo xo′ ls* ls*′ ne))))
        tri {xo′ = xo′} (queued B C) C′ ne = tri-step xo′ B (tri C C′) ne
        tri {xo = xo} C@(own _ _ _) (queued B C′) ne =
          swap (tri-step xo B (λ n₁ → swap (tri C C′ (λ e → n₁ (sym e)))) (λ e → ne (sym e)))

        -- A lane another part's to a subscription is seen from it.
        apart-clear : ∀ {q a w w*} (xo : oM q (out a)) → LGood xo w w* → Clear xo w w*
        apart-clear {w = w} {w*} xo G =
          mkClear ((λ zs zs* x un nl _ → proj₁ FA zs zs* x un nl tt) , (λ zs zs* x pu _ → proj₂ FA zs zs* x pu tt))
            (λ {c} zs zs* y ly _ → subst (Fair Ψ ρ w w* asRow ((c ⊕ [ ix 0 ]) ⊕ˡ zs)) (sym (lφ-ext R c (ix 0 ∷ zs*)))
               (proj₁ FA (ix 0 ∷ zs) (sub (readerR (LaneRec.stE R)) ∷ (proj₁ (lzs-sub R c) ++ (ix 0 ∷ zs*))) (rt-tab xo y) tt (end-nl xo y ly) tt))
          where
            R = RC xo
            FA = RL′.fair-apart R G

        hangs-of : ∀ {q a q′ a′} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → Tri xo xo′ → Clear xo′ (RS xo) (laneX (RS* xo)) ⊎ Under xo′ xo
        hangs-of xo xo′ (inj₁ U)        = inj₁ (under-fair U)
        hangs-of xo xo′ (inj₂ (inj₁ U)) = inj₂ U
        hangs-of xo xo′ (inj₂ (inj₂ G)) = inj₁ (apart-clear xo′ (good (back G) (there′ G) (abroad (lane-seat xo))))

        back-of : ∀ {q a q′ a′} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → Tri xo xo′
                → Fair Ψ ρ (RS xo′) (laneX (RS* xo′)) asRow (RS xo) (laneX (RS* xo)) ⊎ Under xo xo′ ⊎ Under xo′ xo
        back-of xo xo′ (inj₁ U)        = inj₂ (inj₁ U)
        back-of xo xo′ (inj₂ (inj₁ U)) = inj₂ (inj₂ U)
        back-of xo xo′ (inj₂ (inj₂ G)) = inj₁ (back G)

        -- A lane's subscription a row's to another lane, or one of them
        -- queued under the other.
        lanes-back : ∀ {q a q′ a′} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → ¬ q′ ≡ q
                   → Fair Ψ ρ (RS xo′) (laneX (RS* xo′)) asRow (RS xo) (laneX (RS* xo)) ⊎ Under xo xo′ ⊎ Under xo′ xo
        lanes-back xo xo′ ne = back-of xo xo′ (tri (chain xo) (chain xo′) (λ e → ne (sym e)))

  -- THE SEAT ORDER, for a joiner over the seating.
  module Ord (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
             (Sg : MergeCorr.Joiners.Seating n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC)
    open MergeParts.SeatOrdOf n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J
    open SeatUnder.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk plain using (mkBehind)
    open Over Os Ls al lk plain

    -- A lane's seat's row is imaged in its elaborated subscription's
    -- instant.
    chain-img : ∀ {q a} {xo : oM q (out a)} → Chain xo → instantOf (φ′ (LaneRec.seat (RC xo) ⊕ [ ix 0 ])) ≡ instantOf (RS* xo)
    chain-img {xo = xo} C = trans (go C) (inst-ˡ (RS* xo) (ix 0 ∷ ix 1 ∷ laneXt (RS* xo)))
      where
        at : ∀ {c v ls} → LaneRec.seat (RC xo) ≡ c → φ′ (c ⊕ [ ix 0 ]) ≡ v ⊕ [ ix 0 ] → laneX (RS* xo) ≡ v ⊕ˡ ls
           → instantOf (φ′ (LaneRec.seat (RC xo) ⊕ [ ix 0 ])) ≡ instantOf (laneX (RS* xo))
        at {v = v} {ls} refl i e* = trans (cong instantOf i) (trans (inst-⊕ v [ ix 0 ]) (sym (trans (cong instantOf e*) (inst-ˡ v ls))))
        go : Chain xo → instantOf (φ′ (LaneRec.seat (RC xo) ⊕ [ ix 0 ])) ≡ instantOf (laneX (RS* xo))
        go (own ls* e e*) = at {ls = ix 1 ∷ ls*} (⊕-injˡ (LaneRec.seat (RC xo)) _ e) (mg-φ-mark xo) e*
        go (queued {xo₁ = xo₁} (mkBehind c y ly h e ls* e*) _) = at {v = lφ (RC xo₁) c} {ls = ix 1 ∷ ls*} (⊕-injˡ (LaneRec.seat (RC xo)) c e) (hand-φ xo₁ y h) e*

    ord : (chain : ∀ {q a} (xo : oM q (out a)) → Chain xo)
          (hand-one : ∀ {q a q′ a′ q₁ a₁ c} {xo : oM q (out a)} {xo′ : oM q′ (out a′)} {xo₁ : oM q₁ (out a₁)}
                    → RT xo₁ c end → Hand c → RS xo ≡ c ⊕ [ ix 1 ] → RS xo′ ≡ c ⊕ [ ix 1 ] → q ≡ q′) → SeatOrd
    SeatOrd.src-clear  (ord chain hand-one) xo = chain-src (chain xo)
    SeatOrd.lanes-hang (ord chain hand-one) xo xo′ ne = Chained.hangs-of chain (λ {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁} → hand-one {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁}) xo xo′ (Chained.tri chain (λ {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁} → hand-one {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁}) (chain xo) (chain xo′) (λ e → ne (sym e)))
    SeatOrd.sub-after  (ord chain hand-one) xo = chain-after (chain xo)
    SeatOrd.sub-inst   (ord chain hand-one) xo = chain-inst (chain xo)
    SeatOrd.seat-img   (ord chain hand-one) xo = chain-img (chain xo)
