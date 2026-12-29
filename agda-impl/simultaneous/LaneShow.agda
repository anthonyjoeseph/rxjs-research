{-# OPTIONS --safe --guardedness #-}

-- A LANE'S ROW, AS `laneˢ` SHOWS IT.  A row of the elaborated lane that
-- lies before every end of it is a row of the share, read by the frame's
-- second piece one label under the row: a value or a skip as it is, a pin
-- heard as a skip.  The frame's scan folds it (`fold-dec`, the frame's
-- values decided by its listing) and tells it as it is, both connects and
-- the parts' merge keep it, and the take passes it, no `laneDone` read
-- before it: every one lies past the lane's end, which lies past the row.
module simultaneous.LaneShow where

open import Data.Bool using (T; true; false; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.Nat using (_+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_; Dec)

open import Tree using (Obs; connect; of)
open import denotation.Position using (Pos; ix; sub; last; root; _≟ᵖ_; _⊕_; inside)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; enter; Proper; Rejoin; shown; heard; _≺_; _≼_; Work; Bare; Unpinned;
  map-out; map-skip; at-out; on-out; at-end; Ended; module Op; module Merge; module Joining; module TakeWhile; module Connecting; module Scan)
import denotation.EmissionSet as ES
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-ext; ≼-trans; ≼-split; ≼-≺-≺; ≺-≼-≺; ≼-or-≻)
open import denotation.Laws.Worlds using (notT; InvAt; world-after; ⊕-identityʳ; _⊑_; ⊑-≼; ⊑-trans; ⊑-inside; inside-⊑)
open import denotation.Laws.Cut using (capprox; capprox-is)
open import denotation.Laws.Reads using (row-is)
open import denotation.Laws.Fold using (fold-dec)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Nth using (module Nths)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; Part; lanePart; burstPart; module Elaborate)
open import simultaneous.Attribution using (Shown; One)
open import simultaneous.InstEmit using (instEmit; value; mark; valuesOf)
open import simultaneous.DenRows using (hot-out)
open import simultaneous.Listing using (listC)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (_⊕ˡ_; ⊑-⊕ˡ; ord-ext)
open import simultaneous.TableDen using (DenOf; den; den-ex; Admits)
open import denotation.Laws.Instants using (first-before)
open import simultaneous.ElabUndone using (Undone; tell-undone; tell-back)
open import simultaneous.LaneEndSched using (laneX; readerR; raw-in; hot-in; dec-row; module Ending)
open import simultaneous.ListTR using (tr-in; tr-out)
open import simultaneous.TableRows using (part-≺)
open import simultaneous.LaneEnd using (Row; toRow; backR; mergeEndR; takeR⁻; passR; stepR; leftR; rowTR; module Lane)
open import simultaneous.Budget using (Tab; defers; leaves)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; laneˢ; shareˢ; elab; counted; framed; piece; laneStep; undone)

-- Not an end, so work.
work-of : ∀ {X : Set} (e : Ev X) → ¬ e ≡ end → Work e
work-of (out _) _  = tt
work-of skip    _  = tt
work-of end     ne = ne refl
work-of (pin _) _  = tt

-- Not an end nor a pin, so bare.
bare-of : ∀ {X : Set} (e : Ev X) → Unpinned e → ¬ e ≡ end → Bare e
bare-of (out _) _ _  = tt
bare-of skip    _ _  = tt
bare-of end     _ ne = ne refl

-- Unpinned, so not a pin.
unpinned-not : ∀ {X : Set} {e : Ev X} {r} → Unpinned e → e ≡ pin r → ⊥
unpinned-not un refl = un

-- Bare, so work.
bare-work : ∀ {X : Set} (e : Ev X) → Bare e → Work e
bare-work (out _) _ = tt
bare-work skip    _ = tt

module Show {Θ : List Set} {B : Set} n {Γ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ′ → X ∈ ⊤ ∷ Θ) (o : Obs Timeline Γ′ B)
            {ρ : All Table Θ} (D : DenOf ρ) (st : Pos) (ad : Admits D st)
            (ux : ∀ h → Undone (capprox (3 + leaves n) (defers n) (elab ρ′ o) (h ∷ den D))) where
  open Ending n ρ′ o {ρ} D st ad ux
  open Lane n ρ′ o {ρ} D st ad ux using (Fr; Fr-is; oq; few-fr; Ix; Sc; scV; scS; Past; done-back; frame-past; ccf-end; P₀; ccf; env₁; env₂; Bp; Mark; frame-mark; done-fwd;
    module Fwd; module Thru) renaming (module At to EndAt)
  open Nths Ob using (nth-inj)

  -- The elaborated lane's rows.
  X : ES.EmissionSet (IE B)
  X = enter (capprox K (defers n) (x lanePart false) ρ₁) (laneX st)

  -- The frame's values, decided by its listing.
  fr-dec : ∀ k → Dec (Σ (IE B) λ a → Fr k (out a))
  fr-dec = dec-row K (defers n) (framed lanePart) {ℓ₂} (den-ex D₂) Bc

  -- A row of the elaborated lane, listed.
  x-tr : ∀ {c e} → X c e → TR (listC K (defers n) (elab ρ′ o) (trig ∷ ρ) (laneX st)) c e
  x-tr = tr-out K (defers n) (elab ρ′ o) {ℓ₁} (den-ex D₁) (laneX st)

  -- An unpinned row lies at or before every end.
  quiet-zl : ∀ {z e′} → X z e′ → Unpinned e′ → ∀ {c} → X c end → z ≼ c
  quiet-zl xz un xc cz = unpinned-not un (proj₁ (proj₂ (InvAt.quiet Ix xc xz cz)))

  -- The lane's values end no lane.
  undone-of : ∀ {z e′} → X z e′ → ∀ {a} → e′ ≡ out a → T (undone a)
  undone-of xz refl = ux _ (laneX st) xz

  ----------------------------------------------------------------------
  -- A frame row, before which no `laneDone` reaches the take, is shown.

  -- A value folded at `V`, told as it is.
  up-at : ∀ {V a} → L ≺ V → ¬ TakeWhile.Failed true undone (Row K (defers n) M ρ₀ st) V → T (undone a)
        → ∀ b → Scan.Acc laneStep z₀ Fr V (laneStep b a) → Row K (defers n) (laneˢ x) ρ₀ st V (out a)
  up-at {V} {a} lv nf ud b ac = passR K (defers n) undone M {ρ} {ρ₀} (den-ex D) st V a
    (subst (λ c → Row K (defers n) M ρ₀ st V (out c)) told (Fwd.m-val V (map-out (scV ac)) tt lv)) ud nf
    where
      told : proj₂ (laneStep b a) ≡ a
      told = sym (tell-back (proj₁ b) a refl (subst T (sym (tell-undone (proj₁ b) a)) ud))

  up : ∀ {V} → L ≺ V → ¬ TakeWhile.Failed true undone (Row K (defers n) M ρ₀ st) V → ∀ e → Fr V e → Bare e
     → (∀ {a} → e ≡ out a → T (undone a)) → Row K (defers n) (laneˢ x) ρ₀ st V e
  up {V} lv nf (out a) fr _ ud = up-at lv nf (ud refl) (proj₁ fb) (proj₂ fb)
    where fb = fold-dec laneStep z₀ Fr fr-dec few-fr fr
  up {V} lv nf skip fr _ _ = stepR K (defers n) undone M {ρ} {ρ₀} (den-ex D) st V (Fwd.m-val V (map-skip (scS fr)) tt lv) nf

  -- A row of the take, listed.
  tr-of : ∀ {V e} → Row K (defers n) (laneˢ x) ρ₀ st V e → TR (listC K (defers n) (laneˢ x) ρ st) V e
  tr-of {V} {e} r = rowTR K (defers n) (laneˢ x) (den-ex D) st V e r

  -- No `laneDone` the take reads lies before a position before every end
  -- of the lane.
  no-fail : ∀ {r} → (∀ {c} → X c end → r ≺ c) → ¬ TakeWhile.Failed true undone (Row K (defers n) M ρ₀ st) r
  no-fail {r} h (q , a , mq , nu , qr) = past (done-back mq nu)
    where
      past : Past q → ⊥
      past (c , xc , cq) = ≺-irrefl {c} (≺-trans {c} {q} {c} cq (≺-trans {q} {r} {c} qr (h xc)))

  ----------------------------------------------------------------------
  -- A row of the lane at `z`, not its end, at or before every end of it

  module At {z} {e′ : Ev (IE B)} (xz : X z e′) (ne : ¬ e′ ≡ end) (zl : ∀ {c} → X c end → z ≼ c) where
    lx : laneX st ≺ z
    lx = world-after (InvAt.world Ix xz) (InvAt.real Ix xz)

    σz : σ₂ z e′
    σz = share-row xz lx (work-of e′ ne)

    -- The share's row is proper: the share ends where the lane does.
    pr : ∀ {c} → σ₂ c end → z ≼ c
    pr {c} σc = pr-at (share-end⁻ σc)
      where
        pr-at : Σ Pos (λ c₀ → X c₀ end × Xp ≺ c₀ × c₀ ≼ c) → z ≼ c
        pr-at (c₀ , xc₀ , _ , c₀c) = ≼-trans {z} {c₀} {c} (zl xc₀) c₀c

    V : Pos
    V = z ⊕ [ sub R ]

    R≺z : R ≺ z
    R≺z = ≺-trans {R} {T′} {z} R-T (≺-trans {T′} {laneX st} {z} T-X lx)

    R≺V : R ≺ V
    R≺V = ≺-trans {R} {z} {V} R≺z (≺-ext z [])

    L≺V : L ≺ V
    L≺V = ≺-trans {L} {T′} {V} L-T (≺-trans {T′} {laneX st} {V} T-X (≺-trans {laneX st} {z} {V} lx (≺-ext z [])))

    -- The reader's row lies before every end of the lane.
    V≺ : ∀ {c} → X c end → V ≺ c
    V≺ {c} xc with ≼-split {z} {c} (zl xc)
    ... | inj₂ refl = ⊥-elim (ne (InvAt.func Ix xz xc))
    ... | inj₁ zc   = ord-ext {z} {c} (sub R ∷ []) [] nsub zc
      where
        nsub : ¬ z ⊑ c
        nsub ([] , eq)        = ≺-irrefl {z} (subst (z ≺_) (trans eq (⊕-identityʳ z)) zc)
        nsub ((_ ∷ _) , refl) = InvAt.flat Ix xz xc

    -- No `laneDone` reaches the take before the reader's row.
    nf : ¬ TakeWhile.Failed true undone (Row K (defers n) M ρ₀ st) V
    nf = no-fail V≺

    -- The reader's row, as heard, is the take's.
    opaque
      shows : ∀ {e} → Rejoin R (Proper σ₂) V e → Bare e → (∀ {a} → e ≡ out a → T (undone a))
            → TR (listC K (defers n) (laneˢ x) ρ st) V e
      shows {e} rj b ud = tr-of (up L≺V nf e fr b ud)
        where
          fr : Fr V e
          fr = raw-in K (defers n) (framed lanePart) tt {ℓ₂} Fr-is (den-ex D₂) Bc (Joining.lane ob₁ (1 , 1 , nth₁) (1 , R , sb₁ , (row-is (sym (capprox-is K (defers n) (piece lanePart 1) ρ₂)) (hot-in n (Sh lanePart) {ℓ₁} D₁ B₀ R rj) , R≺V)) (λ ()) (bare-work e b))

  ----------------------------------------------------------------------
  -- The lane's rows under the reader

  -- A row neither the lane's end nor a pin, as it is.
  show-row : ∀ {z e′} → X z e′ → Unpinned e′ → ¬ e′ ≡ end → TR (listC K (defers n) (laneˢ x) ρ st) (z ⊕ [ sub R ]) e′
  show-row {z} {e′} xz un ne =
    At.shows xz ne zl (shown (At.σz xz ne zl , At.pr xz ne zl) (bare-of e′ un ne) (At.R≺z xz ne zl)) (bare-of e′ un ne) (undone-of xz)
    where
      zl : ∀ {c} → X c end → z ≼ c
      zl = quiet-zl xz un

  -- A pin at or before every end, heard as a skip.
  show-pin : ∀ {z r} → X z (pin r) → (∀ {c} → X c end → z ≼ c) → TR (listC K (defers n) (laneˢ x) ρ st) (z ⊕ [ sub R ]) skip
  show-pin xz zl = At.shows xz (λ ()) zl (heard (At.σz xz (λ ()) zl , At.pr xz (λ ()) zl) (At.R≺z xz (λ ()) zl)) tt (λ ())

  -- At the caller's own spelling of the trigger, the lane and the row.
  lane-row : ∀ {t o′ q z e′} → t ≡ trig → o′ ≡ laneˢ x → q ≡ z ⊕ [ sub (readerR st) ]
           → TR (listC K (defers n) (elab ρ′ o) (t ∷ ρ) (laneX st)) z e′ → Unpinned e′ → ¬ e′ ≡ end → TR (Tab n o′ ρ st) q e′
  lane-row refl refl refl xt un ne = show-row (tr-in K (defers n) (elab ρ′ o) {ℓ₁} (den-ex D₁) (laneX st) xt) un ne

  lane-heard : ∀ {t o′ q z r} → t ≡ trig → o′ ≡ laneˢ x → q ≡ z ⊕ [ sub (readerR st) ]
             → TR (listC K (defers n) (elab ρ′ o) (t ∷ ρ) (laneX st)) z (pin r)
             → (∀ {c} → TR (listC K (defers n) (elab ρ′ o) (t ∷ ρ) (laneX st)) c end → z ≼ c) → TR (Tab n o′ ρ st) q skip
  lane-heard refl refl refl xt lv = show-pin (tr-in K (defers n) (elab ρ′ o) {ℓ₁} (den-ex D₁) (laneX st) xt) (λ xc → lv (x-tr xc))

  ----------------------------------------------------------------------
  -- No row past the elaborated lane's start lies under the share: the
  -- share lies under the connect's body, the lane past it.

  not-under : ∀ {z} → laneX st ≺ z → T (inside S z) → ⊥
  not-under {z} lx i = ≺-irrefl {z} (≺-trans {z} {laneX st} {z}
    (first-before L {0} (⊑-trans (⊑-⊕ˡ (L ⊕ [ ix 0 ]) [ ix 1 ]) (inside-⊑ S z i)) (⊑-⊕ˡ (L ⊕ [ ix 1 ]) (last ∷ sub bq ∷ ix 1 ∷ [])))
    lx)

  not-in : ∀ {z} → laneX st ≺ z → ∀ b → inside S z ≡ b → T (not b)
  not-in lx true  eq = ⊥-elim (not-under lx (subst T (sym eq) tt))
  not-in lx false _  = tt

  ----------------------------------------------------------------------
  -- A pin of the lane, kept by the share's connect one label down

  module Pin {z p′} (xz : X z (pin p′)) where
    lx : laneX st ≺ z
    lx = world-after (InvAt.world Ix xz) (InvAt.real Ix xz)

    σz : σ₂ z (pin p′)
    σz = share-row xz lx tt

    in-z : T (inside p′ z)
    in-z = proj₂ (InvAt.pinned Ix xz)

    -- The pin's connect lies before every end of the lane.
    p′≺-at : ∀ {c} → X c end → (z ≼ c ⊎ c ≺ z) → p′ ≺ c
    p′≺-at xc (inj₂ cz) = pinby-at (InvAt.quiet Ix xc xz cz)
      where
        pinby-at : ∀ {c} → Σ Pos (λ r → pin p′ ≡ pin r × r ≺ c) → p′ ≺ c
        pinby-at (_ , refl , lt) = lt
    p′≺-at {c} xc (inj₁ zc) = split (≼-split {z} {c} zc)
      where
        split : z ≺ c ⊎ z ≡ c → p′ ≺ c
        split (inj₁ lt)   = ≼-≺-≺ {p′} {z} {c} (⊑-≼ (inside-⊑ p′ z in-z)) lt
        split (inj₂ refl) = ⊥-elim (pin-end (InvAt.func Ix xz xc))
          where
            pin-end : pin p′ ≡ end → ⊥
            pin-end ()

    p′≺ : ∀ {c} → X c end → p′ ≺ c
    p′≺ {c} xc = p′≺-at xc (≼-or-≻ z c)

    -- The frame ends past the lane's end, so past the pin's connect.
    alive : ∀ {c} → enter (capprox K (defers n) ccf env₂) Bp c end → p′ ≺ c
    alive βc = after (frame-past (ccf-end βc))
      where
        after : ∀ {c} → Past c → p′ ≺ c
        after {c} (e , xe , ec) = ≺-trans {p′} {e} {c} (p′≺ xe) ec

    L≺ : L ≺ (z ⊕ [ ix 0 ])
    L≺ = ≺-trans {L} {T′} {z ⊕ [ ix 0 ]} L-T (≺-trans {T′} {laneX st} {z ⊕ [ ix 0 ]} T-X (≺-trans {laneX st} {z} {z ⊕ [ ix 0 ]} lx (≺-ext z [])))

    -- The inner connect's pin at `z ⊕ [ ix 0 ]`, through to the take.
    via : ∀ {r} → enter (capprox K (defers n) (connect (Sh lanePart) ccf) env₁) (P₀ ⊕ [ ix 0 ]) (z ⊕ [ ix 0 ]) (pin r)
        → (∀ {c} → X c end → r ≺ c) → T (inside r (z ⊕ [ ix 0 ])) → TR (listC K (defers n) (laneˢ x) ρ st) (z ⊕ [ ix 0 ]) (pin r)
    via {r} c₁ h i = tr-of (leftR K (defers n) undone M {ρ} {ρ₀} (den-ex D) st (z ⊕ [ ix 0 ]) r (Thru.m-val (z ⊕ [ ix 0 ]) c₁ tt L≺) (no-fail h) i)

    -- Not under the share: the pin, kept.
    opaque
      kept-row : T (not (inside S z)) → TR (listC K (defers n) (laneˢ x) ρ st) (z ⊕ [ ix 0 ]) (pin p′)
      kept-row ni = via (raw-in K (defers n) (connect (Sh lanePart) ccf) tt {ℓ₁} {env₁} (capprox-is K (defers n) (connect (Sh lanePart) ccf) env₁) (den-ex D₁) (P₀ ⊕ [ ix 0 ]) (Connecting.kept σz alive ni in-z))
        p′≺ (⊑-inside (⊑-trans (inside-⊑ p′ z in-z) ([ ix 0 ] , refl)))

    pin-row : TR (listC K (defers n) (laneˢ x) ρ st) (z ⊕ [ ix 0 ]) (pin p′)
    pin-row = kept-row (not-in lx (inside S z) refl)

  -- At the caller's own spelling of the trigger, the lane and the row.
  lane-pin : ∀ {t o′ z p′} → t ≡ trig → o′ ≡ laneˢ x
           → TR (listC K (defers n) (elab ρ′ o) (t ∷ ρ) (laneX st)) z (pin p′) → TR (Tab n o′ ρ st) (z ⊕ [ ix 0 ]) (pin p′)
  lane-pin refl refl xt = Pin.pin-row (tr-in K (defers n) (elab ρ′ o) {ℓ₁} (den-ex D₁) (laneX st) xt)

  ----------------------------------------------------------------------
  -- WHAT THE TAKE SHOWS: a value is the elaborated lane's, read one label
  -- under its row; an end, the take's stop past the lane's `laneDone`.

  -- The reader's subscription.
  opaque
    sub-R : ∀ {i s} → Bd.Sub i (Bc ⊕ [ ix 1 ]) s 1 → s ≡ R
    sub-R {s = s} sb = proj₂ (proj₂ (BI.sub-fun (subst (λ j → Bd.Sub j (Bc ⊕ [ ix 1 ]) s 1) (nth-inj (proj₁ sb) nth₁) sb) sb₁))

  Under : Pos → IE B → Set
  Under v a = Σ Pos λ y → v ≡ y ⊕ [ sub R ] × σ₂ y (out a)

  hot-at : ∀ {v a} → Σ Pos (λ q → Proper σ₂ q (out a) × R ≺ q × v ≡ q ⊕ [ sub R ]) → Under v a
  hot-at (q , (σq , _) , _ , eq) = q , eq , σq

  under-at : ∀ {s v a} → s ≡ R → enter (ES.hot (Proper σ₂)) s v (out a) → Under v a
  under-at refl r = hot-at (hot-out r)

  -- A shown value ends no lane, so the scan tells it as it read it.
  one-undone : ∀ (a : IE B) → One valuesOf a → T (undone a)
  one-undone (instEmit (value _) _) _ = tt
  one-undone (instEmit (mark _) _) (_ , ())

  one-nm : ∀ {a : IE B} → One valuesOf a → ¬ valuesOf a ≡ []
  one-nm {a} (b , eq) e = one-none (trans (sym eq) e)
    where
      one-none : _∷_ {A = B} b [] ≡ [] → ⊥
      one-none ()

  opaque
    unfolding Sh′
    share-fr : ∀ {c₀} → enter (capprox K (defers n) (Sh′ lanePart) ρ₀) L c₀ end → Fr c₀ end
    share-fr r with row-is (capprox-is K (defers n) (Sh′ lanePart) ρ₀) r
    ... | (ES.Connecting.body b , _) with row-is (capprox-is K (defers n) (connect (Sh lanePart) ccf) env₁) b
    ...   | (ES.Connecting.body b′ , _) = ccf-end b′

    peel-v′ : ∀ k P {q a} → enter (capprox K (defers n) (Sh′ k) ρ₀) P q (out a) → Peel.Told k P q a
    peel-v′ k P l = Peel.peel-v k P l

  told : ∀ k P {v a} → One valuesOf a → Peel.Told k P v a → Peel.FrP k P v (out a)
  told k P {v} {a} oa (s₀ , a₀ , fa , eq) = subst (λ c → Peel.FrP k P v (out c)) (tell-back (proj₁ s₀) a₀ (sym eq) (one-undone a oa)) fa

  opaque
    part-v : ∀ {q₁ k v a} → enter (Op.of (lanePart ∷ burstPart ∷ [])) st q₁ (out k) → Peel.Read k (q₁ ⊕ [ ix 1 ]) v a → Under v a
    part-v (at-out , _)             (_ , _ , sb , h) = under-at (sub-R sb) (row-is (capprox-is K (defers n) (piece lanePart 1) ρ₂) h)
    part-v {q₁} (on-out at-out , _) (_ , _ , _ , h)  = ⊥-elim (Peel.burst-h burstPart (q₁ ⊕ [ ix 1 ]) refl h)
    part-v (on-out (on-out ()) , _) _

  merge-v : ∀ {v a} → One valuesOf a
          → (Σ Pos λ q₁ → Σ Part λ k → enter (Op.of (lanePart ∷ burstPart ∷ [])) st q₁ (out k)
               × enter (capprox K (defers n) (Sh′ k) ρ₀) (q₁ ⊕ [ ix 1 ]) v (out a) × (q₁ ⊕ [ ix 1 ]) ≺ v)
          → Under v a
  merge-v oa (q₁ , k , oq , l , _) =
    part-v oq (Peel.fr-v k (q₁ ⊕ [ ix 1 ]) (told k (q₁ ⊕ [ ix 1 ]) oa (peel-v′ k (q₁ ⊕ [ ix 1 ]) l)) (one-nm oa))

  -- A value the take passes is the reader's.
  val-back : ∀ {v a} → Row K (defers n) M ρ₀ st v (out a) → One valuesOf a → Under v a
  val-back {v} {a} r oa = merge-v oa (backR K (defers n) M Sh′ (lanePart ∷ burstPart ∷ []) ρ₀ M-eq st v a r)

  -- The merge ends past the lane part's frame, so past its `laneDone`,
  -- which the take reads first.
  mark-fail : ∀ {c c₀} → Mark c₀ → c₀ ≼ c → ¬ TakeWhile.Failed true undone (Row K (defers n) M ρ₀ st) c → ⊥
  mark-fail {c} {c₀} (V , fv , lv , Vc₀) c₀c nf = done-fwd fv lv λ (a′ , r , nu) → nf (V , a′ , r , nu , ≺-≼-≺ {V} {c₀} {c} Vc₀ c₀c)

  ended-gen : ∀ (f : Part → ES.Den (IE B)) → (∀ {c₀} → enter (f lanePart) L c₀ end → Fr c₀ end)
            → ∀ {c} → Ended (ES.LaneOf f (st ⊕ [ ix 0 ]) lanePart) c → ¬ TakeWhile.Failed true undone (Row K (defers n) M ρ₀ st) c → ⊥
  ended-gen f fr (c₀ , (sc , _) , c₀c) = mark-fail (frame-mark (fr sc)) c₀c

  ended-fail : ∀ {c} → Ended (ES.LaneOf (λ k → capprox K (defers n) (Sh′ k) ρ₀) (st ⊕ [ ix 0 ]) lanePart) c → ¬ TakeWhile.Failed true undone (Row K (defers n) M ρ₀ st) c → ⊥
  ended-fail = ended-gen (λ k → capprox K (defers n) (Sh′ k) ρ₀) share-fr

  st-end : ∀ {c} → Ended (enter (capprox K (defers n) (of (lanePart ∷ burstPart ∷ [])) ρ₀) st) c → (st ⊕ [ ix 0 ]) ≺ c
  st-end (_ , o , le) with row-is (capprox-is K (defers n) (of (lanePart ∷ burstPart ∷ [])) ρ₀) o
  ... | (on-out (on-out at-end) , _) = ≺-≼-≺ {st ⊕ [ ix 0 ]} {st ⊕ [ last ]} {_} (part-≺ st {ix 0} {last} [] [] refl) le

  opaque
    done-none : ∀ {c} → Merge.Done (λ k → capprox K (defers n) (Sh′ k) ρ₀) (enter (capprox K (defers n) (of (lanePart ∷ burstPart ∷ [])) ρ₀) st) c
              → ¬ TakeWhile.Failed true undone (Row K (defers n) M ρ₀ st) c → ⊥
    done-none (ov , ln) = ended-fail (ln oq tt (st-end ov) (λ ()))

  -- The merge never ends before the take fails.
  opaque
    end-none : ∀ {c} → Row K (defers n) M ρ₀ st c end → ¬ TakeWhile.Failed true undone (Row K (defers n) M ρ₀ st) c → ⊥
    end-none {c} r = done-none (mergeEndR K (defers n) Sh′ (of (lanePart ∷ burstPart ∷ [])) ρ₀ st c (subst (λ m → Row K (defers n) m ρ₀ st c end) M-eq r))

  Back : Pos → Ev (IE B) → Set
  Back l e′ = (Σ Pos λ z → l ≡ z ⊕ [ sub R ] × TR (listC K (defers n) (elab ρ′ o) (trig ∷ ρ) (laneX st)) z e′ × ¬ e′ ≡ end)
            ⊎ (Σ Pos λ z → l ≡ (z ⊕ˡ (sub R ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ last ] × TR (listC K (defers n) (elab ρ′ o) (trig ∷ ρ) (laneX st)) z end × e′ ≡ end)

  val-at : ∀ {v a} → Under v a → Back v (out a)
  val-at (y , eq , σy) = inj₁ (y , eq , x-tr (share-val⁻ σy) , λ ())

  stop-at : ∀ {q a} → Row K (defers n) M ρ₀ st q (out a) → T (not (undone a)) → Past q → Back (q ⊕ [ last ]) end
  stop-at r nu (e , xe , _) = inj₂ (e , cong (_⊕ [ last ]) (EndAt.back (x-tr xe) r nu) , x-tr xe , refl)

  take-back : ∀ {l e′} → Row K (defers n) (laneˢ x) ρ₀ st l e′ → Shown (One valuesOf) e′ → Back l e′
  take-back r = takeR⁻ K (defers n) undone M ρ₀ st (λ l e′ → Shown (One valuesOf) e′ → Back l e′)
    (λ r _ oa → val-at (val-back r oa))
    (λ {_} {a} _ nk oa → ⊥-elim (notT (undone a) nk (one-undone a oa)))
    (λ r nk _ → stop-at r nk (done-back r nk))
    (λ _ ())
    (λ r nf _ → ⊥-elim (end-none r nf))
    (λ _ ())
    r

  -- At the caller's own spelling of the trigger and the lane.
  lane-back : ∀ {t o′ l e′} → t ≡ trig → o′ ≡ laneˢ x → TR (Tab n o′ ρ st) l e′ → Shown (One valuesOf) e′
            → (Σ Pos λ z → l ≡ z ⊕ [ sub (readerR st) ] × TR (listC K (defers n) (elab ρ′ o) (t ∷ ρ) (laneX st)) z e′ × ¬ e′ ≡ end)
            ⊎ (Σ Pos λ z → l ≡ (z ⊕ˡ (sub (readerR st) ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ last ] × TR (listC K (defers n) (elab ρ′ o) (t ∷ ρ) (laneX st)) z end × e′ ≡ end)
  lane-back {o′ = o′} {l} {e′} refl eo y sh =
    take-back (subst (λ o″ → Row K (defers n) o″ ρ₀ st l e′) eo (toRow K (defers n) o′ ρ₀ st l e′ (tr-in K (defers n) o′ (den-ex D) st y))) sh

  ----------------------------------------------------------------------
  -- THE LANE'S END, ONE LABEL DOWN: the share's connect echoes it as a
  -- skip, or, under the share, shows its own burst pin there; no
  -- `laneDone` reaches the take before it, the lane's own lying past.

  module EndRow {z} (xt : TR (listC K (defers n) (elab ρ′ o) (trig ∷ ρ) (laneX st)) z end) where
    open EndAt xt using (xe; lx; σ₂-end; Q; back)

    -- The frame ends past the lane's end.
    alive : ∀ {c} → enter (capprox K (defers n) ccf env₂) Bp c end → z ≺ c
    alive βc = after (frame-past (ccf-end βc))
      where
        after : ∀ {c} → Past c → z ≺ c
        after {c} (e , xe′ , ec) = subst (_≺ c) (end-uniq Ix xe′ xe) ec

    L≺ : L ≺ (z ⊕ [ ix 0 ])
    L≺ = ≺-trans {L} {T′} {z ⊕ [ ix 0 ]} L-T (≺-trans {T′} {laneX st} {z ⊕ [ ix 0 ]} T-X (≺-trans {laneX st} {z} {z ⊕ [ ix 0 ]} lx (≺-ext z [])))

    -- The lane's `laneDone` lies past the echo.
    zQ : (z ⊕ [ ix 0 ]) ≺ Q
    zQ = part-≺ z {ix 0} {sub R} [] (ix 1 ∷ ix 0 ∷ []) refl

    nf₀ : ¬ TakeWhile.Failed true undone (Row K (defers n) M ρ₀ st) (z ⊕ [ ix 0 ])
    nf₀ (q , a , mq , nu , lt) = ≺-irrefl {Q} (subst (_≺ Q) (back mq nu) (≺-trans {q} {z ⊕ [ ix 0 ]} {Q} lt zQ))

    -- Not under the share: the end, echoed.
    opaque
      echo-row : T (not (inside S z)) → TR (listC K (defers n) (laneˢ x) ρ st) (z ⊕ [ ix 0 ]) skip
      echo-row ni = tr-of (stepR K (defers n) undone M {ρ} {ρ₀} (den-ex D) st (z ⊕ [ ix 0 ]) (Thru.m-val (z ⊕ [ ix 0 ]) c₁ tt L≺) nf₀)
        where
          c₁ : enter (capprox K (defers n) (connect (Sh lanePart) ccf) env₁) (P₀ ⊕ [ ix 0 ]) (z ⊕ [ ix 0 ]) skip
          c₁ = raw-in K (defers n) (connect (Sh lanePart) ccf) tt {ℓ₁} {env₁} (capprox-is K (defers n) (connect (Sh lanePart) ccf) env₁) (den-ex D₁) (P₀ ⊕ [ ix 0 ]) (Connecting.echo σ₂-end alive tt ni)

    end-row : Σ (Ev (IE B)) λ e″ → TR (listC K (defers n) (laneˢ x) ρ st) (z ⊕ [ ix 0 ]) e″
    end-row = skip , echo-row (not-in lx (inside S z) refl)

  -- At the caller's own spelling of the trigger and the lane.
  lane-end-row : ∀ {t o′ z} → t ≡ trig → o′ ≡ laneˢ x → TR (listC K (defers n) (elab ρ′ o) (t ∷ ρ) (laneX st)) z end
               → Σ (Ev (IE B)) λ e″ → TR (Tab n o′ ρ st) (z ⊕ [ ix 0 ]) e″
  lane-end-row refl refl xt = EndRow.end-row xt
