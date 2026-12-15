{-# OPTIONS --guardedness #-}

-- A FLATMAP OWNS WHAT A HELD BINDER'S ROW GAVE IT AS ITS SCAN DOES: the
-- held row is a foot of its readers' joins (`OwnComb.Foot`) as the older
-- end is, the trigger owning what it leaves under them, so the scan's
-- source rows owe what they owe at the end.  What differs is a lane's row:
-- a lane subscribed past the held row's begins may begin nothing before
-- the end, and the flatMap, subscribed before them, begins the instant
-- for it.
module simultaneous.FlatOwnHeld where

open import Data.List using (List; _∷_; [_]; [])
open import simultaneous.LaneFirst using (module LaneFirst)
open import simultaneous.TrackHeld using (module CombTrack)
open import simultaneous.HeldReal using (module CombReal)
open import simultaneous.AnnHolds using (between; unflat; flat-past)
open import simultaneous.Layers using (run-row)
open import simultaneous.IdleAt using (module SrcLaws)
open import simultaneous.HeldRead using (nameOf-rl)
open import Data.List.Relation.Unary.Any using (here)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import simultaneous.FlatKept using (module KeptComb)
open import Data.List.Relation.Unary.All using (_∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_; find)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
import Relation.Nullary as Nl

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; DenEnv; Ev; out; end; skip; pin; _≺_; _≼_)
open import denotation.Laws.Worlds using (InvAt; Hots; GoodEnv; Ok; Lawful; W⁼; Real; _⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-inside; ⊑-cmp; ⊑-snoc;
  ⊑-refl; ⊑-≼; world-after⁼; real-last; ⊕-identityʳ; inside-⊑)
open import denotation.Laws.Modulus using (≺-≼-≺; ≺-irrefl; ≺-trans; ≺-ext; ≺→≼; ≼-split)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.SObs using (lone; module Elaborate; laneB)
open import simultaneous.Routed using (Held; Early; Placed; ExI; Ex; exI-root; nameOf; nm)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.CombFirst using (module CombFirst)
open import simultaneous.Readings using (rootOf)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.FlatKeep using (module OwnKeep)
open import simultaneous.FlatDrop using (Drop; last-drop′) renaming (Dropped to Unheld)
open import simultaneous.HeldShut using (module CombShut)
open import simultaneous.HeldComb using (past)
open import Data.Bool.Properties using (T?)
open import Relation.Nullary.Decidable using (decidable-stable)
open import denotation.Position using (_<ᵖ_)
open import simultaneous.SObs using (Branch)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.FlatOwn using (module OwnComb)
open import simultaneous.FlatHold using (module CombHold)
open import simultaneous.FlatOwnEnd using (module OwnEnd)
open import simultaneous.TrackShows using (pos)
open import simultaneous.InstEmit using (instEmit; mark; begin; value)
open import simultaneous.FlatBegun using (module CombBegun)
open import simultaneous.HeldBase using (EnvHeld; End; KeptTo; Fresh; FirstBegun; IH; Ann; Own; OwnH; HeldRow; BEx; binder;
  module Binds; Prior; Before; ShownBy; Leaves; lv-out; lv-end; EarlyFor; Bound; Rows; Binders;
  Fits; f-skip; f-pin; f-begin; f-mark; FitsS; s-skip; s-pin; s-begin; s-mark; Outer;
  outer-ind; echo-of; echo-sort; Off)
open import simultaneous.BeginRead using (module BeginRead)
open import simultaneous.FlatSends using (module CombSends)
open import simultaneous.HeldRead using (ann-row; ann-end; ann-just; ann-none)
open import simultaneous.HeldBase using (Src)
open import simultaneous.HeldBack using (ann-proper)
open import simultaneous.LaneFirst using (outside-of; outside-at; pos-inj; SameIx; same)
open import simultaneous.Sends using (shape; ashape; NoWrap; Sort; own-clear; w-in; w-done; en-lane; OwnRow)
open import simultaneous.Counts using (s-value; s-done)
open import simultaneous.WorldInst using (w-map)
open import denotation.Read using (Visible)
open import denotation.EmissionSet using (Den)
import denotation.Laws.Worlds as Wl
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Data.Unit using (tt)
open import Data.Maybe using (nothing)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; holds; anyHolds; Input) renaming (past to routes-past)

module OwnCombH (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
                (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs)
                (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
                (hs : ∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
                (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p)
                (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                           ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs)) (T₁ : FirstBegun eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                (TO : Own eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) p)
                (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p))
                (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p))
                (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p))
                (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p))
                (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p))
                          (FlatHots.p₀₀ m ρ op f s env p))
                (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p))
                (ep₃ : Early (FlatHots.P m ρ op f s env p))
                (TOH : OwnH eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) p) where

  open FlatHots m ρ op f s env p using (scanned; σ₁; σ₃; M; P; p₀₀; trig; env₀) renaming (c to cₕ)
  open OwnComb m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Foot; lane-owned; lane-root; queue-owned; module QueueAt; lane-end; queue-end; sub-before)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; sub-at; ro-row; ro-at; J≺ro; shown-at)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (LRow; l-shuts; l-end; findJ; Quiet; q-mark; q-skip; q-pin; last-of)
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-own-shuts-h; lane-own-done-h; lane-own-shuts; lane-own-done; LaneOwn; sub-past)
  open OwnEnd m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (own-under; m-begun; own-src-end)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (module LS; module OS; end-free; named; pP; met-before; I-M; I₁; outer-shown; toM; mq′)
  open CombShut m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (nc-of)
  open KeptComb m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (St)
  open OwnKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (Began; KeptAt; module Queue; p⊑; outer-kept; seat-⊑; off-σ₁ʰ; p≺σ₁) renaming (T₀ to Tᵒ)
  open CombHold m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Holding; kept-holds)
  open Binds eh using (BR; BH)
  open LaneFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (begin-shown; snoc-≼)
  open BeginRead m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (kq; quiet-own; lt-outer; sub-late)
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (T₀; Tt; Td; module ReportPast; track-held; Report; track-row; IAn; Tr)
  open CombReal m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (row-clear)
  open CombBegun m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (off-σ₁)

  -- NO LISTED SUBSCRIPTION LIES OVER A HELD ROW outside the older
  -- binder's exemptions: one at or below the older end is exempt there,
  -- and every other is a subscription before the flatMap's, which is
  -- before the end, lying past the end.
  held-clear : ∀ {Y} {Js : Y ∈ Γ} {h} → End eh Js h → (hr : HeldRow eh p h)
             → ∀ {c} → c ∈ cs → c ⊑ HeldRow.g hr → ExI (BEx (EnvHeld.bound eh Js)) (HeldRow.g hr)
  held-clear {h = h} E hr {c} ci cg =
    [ (λ ch → exI-root (sym gh) (End.clear E ci ch))
    , (λ hc → ⊥-elim (≺-irrefl {c} (≺-≼-≺ {c} {h} {c} (≺-trans {c} {p} {h} (proj₁ (proj₂ fr) ci) ph) (⊑-≼ {h} {c} hc))))
    ]′ (⊑-cmp c h {g} cg hg)
    where
      g : Pos
      g = HeldRow.g hr

      hg : h ⊑ g
      hg = ⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr)

      ph : p ≺ h
      ph = subst (_≺ h) (⊕-identityʳ p) (HeldRow.before hr [])

      gh : rootOf g ≡ rootOf h
      gh = let (ks , eq) = hg in trans (cong rootOf eq) (rootOf-ext h ks)

  -- A HELD ROW THAT IS ITS BINDER'S END IS AN END UNDER THE OLDER ONE'S
  -- EXEMPTIONS: no listed subscription lies over it outside them
  -- (`held-clear`), and its source keeps a begin up to each leaving row at
  -- or above it (`HeldRow.owns`).
  held-end : ∀ {Y} {Js : Y ∈ Γ} {h} → End eh Js h → (hr : HeldRow eh p h)
           → Ann (EnvHeld.bound eh (HeldRow.k hr)) (HeldRow.g hr) end → End eh Js (HeldRow.g hr)
  held-end E hr ae = record
    { K = HeldRow.k hr ; ends = ae ; clear = held-clear E hr
    ; via = inj₂ λ wg sw κ → HeldRow.owns hr wg sw lv-end λ (yb , sy , ybw , _ , _ , kt) → κ (yb , sy , ybw , kt) }

  -- NO LISTED SUBSCRIPTION LIES OVER A ROW UNDER A JOIN OF A HELD ROW
  -- outside the older binder's exemptions: one at or below the held row
  -- is exempt there (`held-clear`), and every other is a subscription
  -- before the flatMap's lying past the join.
  free-h : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
         → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
         → Real (HeldRow.g hr ⊕ [ sub e₁ ]) → ∀ {y} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y
         → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y → Nl.¬ Ex cs y
  free-h Js {h} E hr {e₁} w lt rz {y} (zs , refl) nx ex =
    let (c , ci , iy , _) = find ex
    in [ (λ cz → [ (λ cg → nx (exI-root (sym ryg) (held-clear E hr ci cg)))
                 , (λ cZ → past-join ci (subst (Z ⊑_) (sym cZ) (⊑-refl Z))) ]′ (⊑-snoc g cz))
       , past-join ci ]′ (⊑-cmp c Z (inside-⊑ _ _ iy) (zs , refl))
    where
      g : Pos
      g = HeldRow.g hr

      Z : Pos
      Z = g ⊕ [ sub e₁ ]

      ryg : rootOf (Z ⊕ zs) ≡ rootOf g
      ryg = trans (rootOf-ext Z zs) (rootOf-ext g [ sub e₁ ])

      past-join : ∀ {c} → c ∈ cs → Z ⊑ c → ⊥
      past-join {c} ci zc =
        ≺-irrefl {c} (≺-≼-≺ {c} {Z} {c} (≺-trans {c} {g} {Z} (≺-trans {c} {e₁} {g} (≺-≼-≺ {c} {p} {e₁} (proj₁ (proj₂ fr) ci) (world-after⁼ w (real-last g rz))) lt)
                                                (≺-ext g [])) (⊑-≼ {Z} {c} zc))

  -- A BINDER'S ROW IS QUIET, OR SHOWS A LEAVING ROW OF ITS SOURCE at or
  -- above it: a value, the source's end, or the end itself.
  quiet-or : ∀ {X} {d : Den (AIE X)} {cs′} (b : Bound d cs′) {g} (ag : Ev (AIE X)) → Ann b g ag
           → Quiet ag ⊎ Σ Pos λ g₀ → Σ (Ev (IE X)) λ e → g₀ ⊑ g × Src b g₀ e × Leaves e
  quiet-or b skip                                    _ = inj₁ q-skip
  quiet-or b (pin _)                                 _ = inj₁ q-pin
  quiet-or b (out (_ , just (instEmit (mark _) _)))  _ = inj₁ q-mark
  quiet-or b (out (_ , just (instEmit (value _) _))) a with ann-row b a
  ... | pre , w , _ , mt , _ , rl , ann-just = inj₂ (w , _ , rl , proj₁ (run-row mt (∈-++⁺ʳ pre (here refl))) , lv-out s-value)
  quiet-or b (out (_ , nothing))                     a with ann-row b a
  ... | pre , w , _ , mt , _ , rl , ann-none = inj₂ (w , end , rl , proj₁ (run-row mt (∈-++⁺ʳ pre (here refl))) , lv-end)
  quiet-or b end                                     a = let (w , rl , se) = ann-end b a in inj₂ (w , end , rl , se , lv-end)

  -- A binder's row of a kind has a shape of it.
  fitsS-ann : ∀ {X k} {e : Ev (AIE X)} → Fits k e → FitsS k (ashape e)
  fitsS-ann f-skip         = s-skip
  fitsS-ann f-pin          = s-pin
  fitsS-ann f-begin        = s-begin
  fitsS-ann (f-mark nw ne) = s-mark nw ne

  -- A lane's leaving row is of no kind.
  lrow-not : ∀ {k x} → LRow x → FitsS k (shape (out x)) → ⊥
  lrow-not (l-shuts s-value) ()
  lrow-not (l-shuts s-done)  (s-mark nw _) = nw w-done
  lrow-not l-end             (s-mark _ ne) = ne en-lane

  -- UNDER A HELD ROW'S QUIET ROW EVERY BINDER ROW FITS ITS KIND: no binder
  -- subscribed under it, the row lying past the subscription; a binder
  -- bound inside echoes it (`echo-of`); one bound outside has its rows
  -- outside the row's world; and the row's own binder keeps its silence
  -- (`quiet-own`).
  held-quiet : ∀ {h} (hr : HeldRow eh p h) (qe : Quiet (HeldRow.ag hr))
             → ∀ {Z} (k : Z ∈ Γ) {y′ e₀} → Ann (EnvHeld.bound eh k) y′ e₀ → HeldRow.g hr ⊑ y′ → Fits (kq qe) e₀
  held-quiet {h} hr qe = outer-ind (λ k → ∀ {y′ e₀} → Ann (EnvHeld.bound eh k) y′ e₀ → HeldRow.g hr ⊑ y′ → Fits (kq qe) e₀) step-k
    where
      Js = HeldRow.k hr
      g  = HeldRow.g hr
      pr = HeldRow.row hr
      bJs = EnvHeld.bound eh Js

      ph : p ≺ h
      ph = subst (_≺ h) (⊕-identityʳ p) (HeldRow.before hr [])

      hg : h ⊑ g
      hg = ⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr)

      not-at : ∀ {Z} (k : Z ∈ Γ) → Nl.¬ (g ⊑ Bound.at (EnvHeld.bound eh k))
      not-at k ga = ≺-irrefl {a} (≺-trans {a} {p} {a} (proj₁ (proj₂ fr) (Bound.under (EnvHeld.bound eh k) (here refl)))
                                   (≺-≼-≺ {p} {h} {a} ph (⊑-≼ {h} {a} (⊑-trans {h} hg ga))))
        where
          a : Pos
          a = Bound.at (EnvHeld.bound eh k)

      outer-off : ∀ {Z} (k : Z ∈ Γ) → pos Js ℕ.< pos k → ∀ {y′ e₀} → Ann (EnvHeld.bound eh k) y′ e₀ → Visible e₀ → g ⊑ y′ → ⊥
      outer-off k lt a₀ v yy =
        let hb = outside-of Γ (λ j → Rows (EnvHeld.bound eh j)) Js k lt (_ , ann-proper (EnvHeld.bound eh k) a₀ v)
            wy = w-in (Wl.inW (Wl.step Wl.here Wl.plain-ix)) (w-map (EnvHeld.outside eh Js) (EnvHeld.worlds eh Js (proj₁ pr)))
        in proj₂ (Bound.ok bJs) (EnvHeld.outside eh Js hb) wy (⊑-inside yy)

      echo : ∀ {Z} (k : Z ∈ Γ) → pos k ℕ.< pos Js
           → (∀ {Z′} (k′ : Z′ ∈ Γ) → Outer k k′ → ∀ {y′ e₀} → Ann (EnvHeld.bound eh k′) y′ e₀ → g ⊑ y′ → Fits (kq qe) e₀)
           → ∀ {y′ e₀} → Ann (EnvHeld.bound eh k) y′ e₀ → g ⊑ y′ → Fits (kq qe) e₀
      echo k lt ih = echo-of eh k (kq qe) (outside-of Γ (λ j → Rows (EnvHeld.bound eh j)) k Js lt (_ , pr)) (not-at k)
                       (λ o → let (_ , k′ , lt′ , (_ , a₁ , h₁ , nf₁)) = outside-at Γ (Off (λ j → Ann (EnvHeld.bound eh j)) (kq qe) g) k o
                              in nf₁ (ih k′ (lt-outer k k′ lt′) a₁ h₁))

      own : ∀ {Z} {k : Z ∈ Γ} → SameIx k Js → ∀ {y′ e₀} → Ann (EnvHeld.bound eh k) y′ e₀ → g ⊑ y′ → Fits (kq qe) e₀
      own same = quiet-own Js pr qe

      cmp : ∀ {Z} (k : Z ∈ Γ) → (∀ {Z′} (k′ : Z′ ∈ Γ) → Outer k k′ → ∀ {y′ e₀} → Ann (EnvHeld.bound eh k′) y′ e₀ → g ⊑ y′ → Fits (kq qe) e₀)
          → ∀ {y′ e₀} → Ann (EnvHeld.bound eh k) y′ e₀ → Visible e₀ → g ⊑ y′ → Fits (kq qe) e₀
      cmp k ih a₀ v yy with ℕP.<-cmp (pos k) (pos Js)
      ... | tri< lt _ _ = echo k lt ih a₀ yy
      ... | tri≈ _ eq _ = own (pos-inj k Js eq) a₀ yy
      ... | tri> _ _ gt = ⊥-elim (outer-off k gt a₀ v yy)

      step-k : ∀ {Z} (k : Z ∈ Γ) → (∀ {Z′} (k′ : Z′ ∈ Γ) → Outer k k′ → ∀ {y′ e₀} → Ann (EnvHeld.bound eh k′) y′ e₀ → g ⊑ y′ → Fits (kq qe) e₀)
             → ∀ {y′ e₀} → Ann (EnvHeld.bound eh k) y′ e₀ → g ⊑ y′ → Fits (kq qe) e₀
      step-k k ih {e₀ = skip}  _  _  = f-skip
      step-k k ih {e₀ = pin _} _  _  = f-pin
      step-k k ih {e₀ = out _} a₀ yy = cmp k ih a₀ tt yy
      step-k k ih {e₀ = end}   a₀ yy = cmp k ih a₀ tt yy

  -- NO LANE'S LEAVING ROW LIES UNDER A JOIN OF A QUIET HELD ROW: under
  -- it every row fits the row's kind (`held-quiet`, `CombSends.branch-fit`),
  -- which no leaving row does.
  held-quiet-lane : ∀ {h} (hr : HeldRow eh p h)
                  → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                  → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out (just (inj₁ (laneB , x)))) → LRow x
                  → Quiet (HeldRow.ag hr) → ⊥
  held-quiet-lane {h} hr _ _ {q} hz _ mq lx qe =
    lrow-not lx (CombSends.branch-fit m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ hs
                  (echo-sort (kq qe) g) (λ {X} j {y} {e} a gy → fitsS-ann (held-quiet hr qe j {y} {e} a gy))
                  (λ {y} sh nw w′ → own {kq qe} {y} sh nw w′) (λ {w} {y} c → cl {kq qe} {w} {y} c) mq gq)
    where
      g : Pos
      g = HeldRow.g hr

      gq : g ⊑ q
      gq = ⊑-trans {g} (⊑-snoc⁺ g) hz

      ng : Nl.¬ (g ⊑ p)
      ng gp = ≺-irrefl {p} (≺-≼-≺ {p} {h} {p} (subst (_≺ h) (⊕-identityʳ p) (HeldRow.before hr []))
                              (⊑-≼ {h} {p} (⊑-trans {h} (⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr)) gp)))

      own : ∀ {k y} sh → NoWrap sh → OwnRow (Binders Γ (λ j → Rows (EnvHeld.bound eh j))) p y → g ⊑ y → FitsS k sh
      own _ _ (inj₁ w′) gy = ⊥-elim (own-clear (proj₂ ok) (HeldRow.g-hot hr) ng w′ gy)
      own _ _ (inj₂ o)  gy = ⊥-elim (o (binder Γ (λ j → Rows (EnvHeld.bound eh j)) (HeldRow.k hr) (_ , HeldRow.row hr)) gy)

      cl : ∀ {k w y} → (∀ {h′} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h′ → w ⊑ h′ → h′ ⊑ y → h′ ⊑ w) → Sort.Clear (echo-sort k g) w y
      cl c = c (binder Γ (λ j → Rows (EnvHeld.bound eh j)) (HeldRow.k hr) (_ , HeldRow.row hr))

  -- A LANE'S LEAVING ROW UNDER A JOIN OF A HELD ROW IS OF A LEAVING ROW
  -- OF THE BINDER'S SOURCE at or above the held row, the held row not
  -- being quiet (`held-quiet-lane`).
  held-leaf : ∀ {h} (hr : HeldRow eh p h)
            → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
            → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out (just (inj₁ (laneB , x)))) → LRow x
            → Nl.¬ Nl.¬ Σ Pos λ g₀ → Σ (Ev (IE (HeldRow.X hr))) λ e → g₀ ⊑ HeldRow.g hr × HeldRow.Sk hr g₀ e × Leaves e
  held-leaf hr w lt hz rq mq lx κ =
    [ held-quiet-lane hr w lt hz rq mq lx , κ ]′ (quiet-or (EnvHeld.bound eh (HeldRow.k hr)) (HeldRow.ag hr) (proj₁ (HeldRow.row hr)))

  -- A KEPT BEGIN OF A HELD ROW'S SOURCE A SUBSCRIPTION COMES PAST.
  Late : ∀ {h} → HeldRow eh p h → Pos → Set
  Late hr S = Σ Pos λ g₀ → Σ (Ev (IE (HeldRow.X hr))) λ e → Σ Pos λ yb → g₀ ⊑ HeldRow.g hr × HeldRow.Sk hr g₀ e × Leaves e
            × HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) × yb ≺ g₀ × KeptTo (HeldRow.Sk hr) yb g₀ e × Nl.¬ Prior S yb

  -- A SUBSCRIPTION EARLY FOR A HELD ROW'S KEPT BEGINS BUT NOT FOR ITS END:
  -- a leaving row's kept begin lies below a row of a binder the flatMap
  -- joined late, not before the end.
  Lapsed : ∀ {h} → HeldRow eh p h → Pos → Set
  Lapsed {h} hr S = (Σ Pos λ g₀ → Σ (Ev (IE (HeldRow.X hr))) λ e → Σ Pos λ yb → g₀ ⊑ HeldRow.g hr × HeldRow.Sk hr g₀ e × Leaves e
            × HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) × yb ≺ g₀ × KeptTo (HeldRow.Sk hr) yb g₀ e × ShownBy eh p yb)
    × (∀ {g₀ e yb} → g₀ ⊑ HeldRow.g hr → HeldRow.Sk hr g₀ e → Leaves e
       → HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → KeptTo (HeldRow.Sk hr) yb g₀ e → Prior S yb)
    × Nl.¬ Prior S h

  -- A SUBSCRIPTION NOT EARLY FOR A HELD ROW A LANE LEAVES UNDER COMES
  -- PAST A KEPT BEGIN, or is lapsed: before them all, it is before the
  -- leaving row's (`held-leaf`, `HeldRow.owns`), and so before the end
  -- unless that begin is shown below a row joined late.
  late-begin : ∀ {h} (hr : HeldRow eh p h)
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out (just (inj₁ (laneB , x)))) → LRow x
             → ∀ {S} → Nl.¬ EarlyFor hr S → Nl.¬ Nl.¬ (Late hr S ⊎ Lapsed hr S)
  late-begin {h} hr w lt hz rq mq lx {S} ne κ = ne (ph , py)
    where
      py : ∀ {g₀ e yb} → g₀ ⊑ HeldRow.g hr → HeldRow.Sk hr g₀ e → Leaves e
         → HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → KeptTo (HeldRow.Sk hr) yb g₀ e → Prior S yb
      py {g₀} {e} {yb} gg sg lv sy ybg kt zs =
        decidable-stable (T? ((S ⊕ zs) <ᵖ yb)) λ nz → κ (inj₁ (g₀ , e , yb , gg , sg , lv , sy , ybg , kt , λ pr → nz (pr zs)))

      ph : Prior S h
      ph zs = decidable-stable (T? ((S ⊕ zs) <ᵖ h)) λ nz →
        held-leaf hr w lt hz rq mq lx λ (g₀ , e , gg , sg , lv) →
        HeldRow.owns hr gg sg lv λ (yb , sy , ybg , ybh , _ , kt) →
        [ (λ yh → nz (≺-trans {S ⊕ zs} {yb} {h} (py gg sg lv sy ybg kt zs) yh))
        , (λ sb → κ (inj₂ ((g₀ , e , yb , gg , sg , lv , sy , ybg , kt , sb) , py , λ pr → nz (pr zs))))
        ]′ ybh

  -- A BEGIN OF A ROW'S INSTANT, BEFORE THE END, THE FLATMAP KEEPS TO A
  -- ROW AHEAD OF THE ROW AND PAST A POINT.
  KeptPast : Pos → Pos → Pos → Set
  KeptPast h yb q = Σ Pos λ qb → Σ Branch λ br → Σ Pos λ u → Σ (Maybe (Input B)) λ xu
    → M qb (out (just (inj₁ (br , instEmit (mark begin) (nameOf q))))) × qb ≺ u × Before eh p h qb × KeptAt qb u
    × M u (out xu) × u ≺ q × nameOf u ≡ nameOf q × Prior yb u

  -- UP TO A ROW UNDER A JOIN OF A HELD ROW NOT ITS END: the binder's rows
  -- before the row lie at or before the held row, not under it (`unflat`),
  -- and its end past the held row, not under it, past the row.
  begin-holds : ∀ {h} (hr : HeldRow eh p h) → Nl.¬ (HeldRow.ag hr ≡ end)
              → ∀ {e₁ q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → M q (out x)
              → ∀ {g₀ e yb} → g₀ ⊑ HeldRow.g hr → HeldRow.Sk hr g₀ e → Leaves e
              → HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → Prior p yb → KeptTo (HeldRow.Sk hr) yb g₀ e
              → Nl.¬ Nl.¬ (Σ Pos λ t → Σ (Maybe (Input B)) λ xt → M t (out xt) × yb ⊑ t × Holding t q)
  begin-holds hr nd {e₁} {q} hz mq {g₀} {e} {yb} gg sg lv sy ybg py kt =
    kept-holds (HeldRow.k hr) at-g end-q mq gg (nameOf-rl g₀q) sg lv sy ybg py
      (λ zs → ≺-≼-≺ {yb ⊕ zs} {g₀} {q} (SrcLaws.past (EnvHeld.bound eh (HeldRow.k hr)) zs sy sg ybg) (⊑-≼ g₀q)) kt
    where
      g  = HeldRow.g hr
      I  = IAn (HeldRow.k hr)
      ag = proj₁ (HeldRow.row hr)

      gq : g ⊑ q
      gq = ⊑-trans {g} (⊑-snoc⁺ g) hz

      g₀q : g₀ ⊑ q
      g₀q = ⊑-trans {g₀} gg gq

      at-g : ∀ {ya a} → Ann (EnvHeld.bound eh (HeldRow.k hr)) ya (out a) → ya ≺ q → ya ≼ g
      at-g {ya} an yq gy = unflat I ag an gy (between (proj₁ gq) gy (subst (ya ≺_) (proj₂ gq) yq))

      end-q : ∀ {yE} → Ann (EnvHeld.bound eh (HeldRow.k hr)) yE end → q ≺ yE
      end-q {yE} aE = subst (_≺ yE) (sym (proj₂ gq)) (flat-past I ag aE gE (proj₁ gq))
        where
          gE : g ≺ yE
          gE with ≼-split {g} {yE} (proj₂ (HeldRow.row hr) aE)
          ... | inj₁ lt = lt
          ... | inj₂ ge = ⊥-elim (nd (InvAt.func I ag (subst (λ v → Ann (EnvHeld.bound eh (HeldRow.k hr)) v end) (sym ge) aE)))

  -- UP TO A ROW BEFORE ITS HELD ROW: every annotated row before the row
  -- lies before the held row, and its end past it.
  begin-before : ∀ {h} (hr : HeldRow eh p h)
               → ∀ {q x} → q ≺ HeldRow.g hr → rootOf q ≡ rootOf (HeldRow.g hr) → M q (out x)
               → ∀ {g₀ e yb} → g₀ ⊑ HeldRow.g hr → HeldRow.Sk hr g₀ e → Leaves e
               → HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → Prior p yb → Prior yb q
               → KeptTo (HeldRow.Sk hr) yb g₀ e
               → Nl.¬ Nl.¬ (Σ Pos λ t → Σ (Maybe (Input B)) λ xt → M t (out xt) × yb ⊑ t × Holding t q)
  begin-before hr {q} qg rq mq {g₀} gg =
    kept-holds (HeldRow.k hr) (λ {ya} _ yq → ≺→≼ {ya} {HeldRow.g hr} (≺-trans {ya} {q} {HeldRow.g hr} yq qg))
      (λ {yE} aE → ≺-≼-≺ {q} {HeldRow.g hr} {yE} qg (proj₂ (HeldRow.row hr) aE)) mq gg
      (cong nm (trans rq (trans (cong rootOf (proj₂ gg)) (rootOf-ext g₀ (proj₁ gg)))))

  -- A held row is its binder's end, or not.
  end-or : ∀ {h} (hr : HeldRow eh p h) → Ann (EnvHeld.bound eh (HeldRow.k hr)) (HeldRow.g hr) end ⊎ Nl.¬ (HeldRow.ag hr ≡ end)
  end-or hr = go (HeldRow.ag hr) (proj₁ (HeldRow.row hr))
    where
      go : ∀ ag → Ann (EnvHeld.bound eh (HeldRow.k hr)) (HeldRow.g hr) ag
         → Ann (EnvHeld.bound eh (HeldRow.k hr)) (HeldRow.g hr) end ⊎ Nl.¬ (ag ≡ end)
      go end     a = inj₁ a
      go skip    _ = inj₂ λ ()
      go (pin _) _ = inj₂ λ ()
      go (out _) _ = inj₂ λ ()
