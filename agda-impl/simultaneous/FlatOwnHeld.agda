{-# OPTIONS --guardedness #-}

-- A FLATMAP OWNS WHAT A HELD BINDER'S ROW GAVE IT AS ITS SCAN DOES: the
-- held row is a foot of its readers' joins (`OwnComb.Foot`) as the older
-- end is, the trigger owning what it leaves under them, so the scan's
-- source rows owe what they owe at the end.  What differs is a lane's row:
-- a lane subscribed past the held row's begins may begin nothing before
-- the end, and the flatMap, subscribed before them, begins the instant
-- for it.
module simultaneous.FlatOwnHeld where

open import Data.List using (List; _∷_; [_]; []; _++_)
open import Data.Bool using (true; false)
open import simultaneous.LaneFirst using (module LaneFirst)
open import simultaneous.TrackHeld using (module CombTrack; jt-⊑)
open import simultaneous.HeldReal using (module CombReal)
open import simultaneous.AnnHolds using (module Holds; between; unflat; flat-past)
open import simultaneous.HeldBase using (Vis; v-value; v-end)
open import simultaneous.Layers using (run-row; to≺; from≺)
open import simultaneous.IdleAt using (module SrcLaws)
open import simultaneous.HeldRead using (module AnnConn; nameOf-rl)
open import simultaneous.HeldBack using (src-ann)
open import Data.List.Relation.Unary.Any using (here; there)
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
open import denotation.Events using (Timeline; fresh; <ᵖ-apart)
open import denotation.EmissionSet using (hot; enter; DenEnv; Ev; out; end; skip; pin; _≺_; _≼_; Proper)
open import denotation.Laws.Worlds using (InvAt; Hots; GoodEnv; Ok; Lawful; W⁼; Real; _⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-inside; ⊑-cmp; ⊑-snoc; ⊑-refl; ⊑-≼;
  world-after⁼; real-last; ⊕-identityʳ; inside-⊑; ⊕-assoc)
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-≺-≺; ≺-irrefl; ≺-trans; ≺-ext; ≺→≼; ≼-or-≻; ≼-split; ≼-refl; ≼-trans)
open import simultaneous.TimerFirst using (name-eq)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.SObs using (lone; module Elaborate; laneB; outerB)
open import simultaneous.OwnKit using (root-mid)
open import simultaneous.Horizon using (past-sub)
open import simultaneous.Routed using (Held; Early; Placed; ExI; Ex; exI-ext; exI-root; nameOf; nm; Sync; c-value)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.CombFirst using (module CombFirst)
open import Relation.Nullary.Decidable.Core using (¬¬-excluded-middle)
open import simultaneous.Readings using (rootOf)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.FlatKeep using (module OwnKeep)
open import simultaneous.FlatDrop using (Drop; last-drop′) renaming (Dropped to Unheld)
open import simultaneous.QuietRun using (nb-begin)
open import simultaneous.HeldIdle using (past-++)
open import simultaneous.ScanPast using (run-catch)
open import simultaneous.HeldShut using (module CombShut)
open import simultaneous.Relations using (Met)
open import simultaneous.FlatSim using (NoCB)
open import simultaneous.HeldComb using (init; past; from)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional.Properties using (∈-∃++; ∈-++⁻; ∈-++⁺ˡ)
open import Data.Bool.Properties using (T?)
open import Relation.Nullary.Decidable using (decidable-stable)
open import denotation.Position using (_<ᵖ_; inside)
open import simultaneous.SObs using (Flat; Branch)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.FlatOwn using (module OwnComb)
open import simultaneous.Reach using (module Reached)
open import simultaneous.LastBegin using (kept-last)
open import simultaneous.ColdRuns using (run-order)
open import simultaneous.FlatOwnEnd using (module OwnEnd)
open import simultaneous.TrackShows using (pos; Jt)
open import simultaneous.ScanLive using (last-holds; LastIn)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.InstEmit using (instEmit; mark; begin; value)
open import simultaneous.FlatBegun using (module CombBegun)
open import simultaneous.HeldBase using (EnvHeld; End; KeptTo; Fresh; FirstBegun; IH; Ann; Own; OwnH; HeldRow; BEx; binder; module Binds;
  Prior; Before; ShownBy; Leaves; lv-out; lv-end; EarlyFor; Bound; Rows; Binders; Fits; f-skip;
  f-pin; f-begin; f-mark; FitsS; s-skip; s-pin; s-begin; s-mark; Outer; outer-ind; echo-of;
  echo-sort; Off; root-inst; Begins; before-past; end-hot; ann-hot)
open import simultaneous.BeginRead using (module BeginRead)
open import simultaneous.FlatSends using (module CombSends)
open import simultaneous.HeldRead using (Src; ann-row; ann-end; ann-just; ann-none; Rl; Rl-trans)
open import simultaneous.HeldBack using (ann-proper; ann-last; src-ann-end)
open import simultaneous.LaneFirst using (outside-of; outside-at; pos-inj; SameIx; same)
open import simultaneous.Sends using (shape; ashape; NoWrap; Sort; own-clear; w-in; w-done; en-lane; OwnRow)
open import simultaneous.Counts using (s-value; s-done)
open import simultaneous.WorldInst using (w-map)
open import denotation.Read using (Visible)
open import denotation.EmissionSet using (Den; EmissionSet)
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

  -- WHAT ROUTES HOLD UP TO A ROW: past any cut holding `t`, ahead of
  -- `q`, at `q`'s instant, a connect in scope holds a route of it.
  Holding : Pos → Pos → Set
  Holding t q = ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → (Σ _ λ e → (t , e) ∈ rx₀) → ∀ {e₀} → (q , e₀) ∈ rest
              → Flat.at (St rx₀) ≡ nameOf q → Unheld (St rx₀) → ⊥

  -- A row ahead of a row a cut holds is held too.
  caught-in : ∀ c₀ {rest t xt u e} → Met M (c₀ ++ rest) → M t (out xt) → t ≺ u → (u , e) ∈ c₀ → Σ _ λ e′ → (t , e′) ∈ c₀
  caught-in c₀ {rest} mx mt tu ui with ∈-∃++ ui
  ... | a , b , refl with run-catch a (subst (Met M) (++-assoc a _ rest) mx) mt tt tt tu
  ...   | a₁ , a₂ , e′ , refl = e′ , ∈-++⁺ˡ (∈-++⁺ʳ a₁ (here refl))

  -- A row ahead of a row past a cut is in the cut, or past it.
  ahead-of : ∀ rx₀ {rest u xu q e₀} → Met M (rx₀ ++ rest) → M u (out xu) → u ≺ q → (q , e₀) ∈ rest
           → (Σ _ λ e → (u , e) ∈ rx₀) ⊎ (Σ _ λ e → (u , e) ∈ rest)
  ahead-of rx₀ {rest} mx mu uq qi with ∈-∃++ qi
  ... | r₁ , r₂ , refl with run-catch (rx₀ ++ r₁) (subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx) mu tt tt uq
  ...   | a , b , e , eq with ∈-++⁻ rx₀ (subst ((_ , e) ∈_) (sym eq) (∈-++⁺ʳ a (here refl)))
  ...     | inj₁ i = inj₁ (e , i)
  ...     | inj₂ i = inj₂ (e , ∈-++⁺ˡ i)

  -- A BEGIN KEPT TO A ROW, ROUTES HELD FROM AHEAD OF THAT ROW UP TO A
  -- LATER ROW OF ITS INSTANT, IS KEPT TO THE LATER ROW.  A cut ahead of
  -- the first row meets the keep.  One past it, empty and live, drained at
  -- a last drop (`last-drop′`): past the begin, the drained scan would
  -- have sent the begin (`nb-begin`); ahead of the first row, the keep
  -- forbids the drop; past it, the holding does.
  held-keep : ∀ {qb br u xu t xt q}
            → M qb (out (just (inj₁ (br , instEmit (mark begin) (nameOf q))))) → KeptAt qb u → M u (out xu) → nameOf u ≡ nameOf q
            → M t (out xt) → t ≺ u → u ≺ q → Holding t q → KeptAt qb q
  held-keep {qb} {br} {u} {xu} {t} {xt} {q} mb ku mu nu mt tu uq hd rx₀ {rest} mx (eb , bi) {e₀} qi at sp t0 =
    [ (λ (e , ui) → past-u e ui) , (λ (e , ui) → ku rx₀ mx (eb , bi) ui (trans at (sym nu)) sp t0) ]′ (ahead-of rx₀ mx mu uq qi)
    where
      Eb : Ev (Maybe (Input B))
      Eb = out (just (inj₁ (br , instEmit (mark begin) (nameOf q))))

      pre : Σ _ λ r₁ → Σ _ λ r₂ → Met M ((rx₀ ++ r₁) ++ (q , e₀) ∷ r₂)
      pre = proj₁ sq , proj₁ (proj₂ sq) , subst (Met M) (trans (cong (rx₀ ++_) (proj₂ (proj₂ sq))) (sym (++-assoc rx₀ (proj₁ sq) _))) mx
        where sq = ∈-∃++ qi

      free : ∀ {c} → (c , end) ∈ rx₀ → ⊥
      free i = end-free (rx₀ ++ proj₁ pre) (proj₂ (proj₂ pre)) (∈-++⁺ˡ i)

      nc : ∀ {q′ x} → (q′ , out x) ∈ rx₀ → NoCB x
      nc i = nc-of (rx₀ ++ proj₁ pre) (proj₂ (proj₂ pre)) (∈-++⁺ˡ i)

      bi′ : (qb , Eb) ∈ rx₀
      bi′ = subst (λ ev → (qb , ev) ∈ rx₀) (InvAt.func I-M (proj₁ (run-row mx (∈-++⁺ˡ bi))) mb) bi

      past-u : ∀ e → (u , e) ∈ rx₀ → ⊥
      past-u e ui = drained (last-drop′ op init rx₀ (nameOf q) nc at sp t0)
        where
          drained : Drop op init rx₀ (nameOf q) → ⊥
          drained (inj₂ (at₀ , _ , _ , nb₀)) = nb-begin op init rx₀ at₀ nb₀ sp free bi′
          drained (inj₁ (c₀ , c₀′ , eq , (at₁ , sp₁ , t₁ , dr) , nb₁)) =
            [ early , late ]′ (∈-++⁻ c₀ (subst (λ r → (qb , Eb) ∈ r) eq bi′))
            where
              mc : Met M (c₀ ++ (c₀′ ++ rest))
              mc = subst (Met M) (trans (cong (_++ rest) eq) (++-assoc c₀ c₀′ rest)) mx

              free₀ : ∀ {c} → (c , end) ∈ c₀ → ⊥
              free₀ i = free (subst (λ r → (_ , end) ∈ r) (sym eq) (∈-++⁺ˡ i))

              free′ : ∀ {c} → (c , end) ∈ c₀′ → ⊥
              free′ i = free (subst (λ r → (_ , end) ∈ r) (sym eq) (∈-++⁺ʳ c₀ i))

              sp′ : Flat.spent (proj₁ (past op (past op init c₀) c₀′)) ≡ false
              sp′ = trans (cong (λ o → Flat.spent (proj₁ o)) (sym (trans (cong (past op init) eq) (past-++ op init c₀ c₀′ free₀)))) sp

              late : (qb , Eb) ∈ c₀′ → ⊥
              late i = nb-begin op (past op init c₀) c₀′ at₁ nb₁ sp′ free′ i

              early : (qb , Eb) ∈ c₀ → ⊥
              early bc with ∈-++⁻ c₀ (subst (λ r → (u , e) ∈ r) eq ui)
              ... | inj₂ uc′ = ku c₀ mc (Eb , bc) (∈-++⁺ˡ uc′) (trans at₁ (sym nu)) sp₁ t₁
              ... | inj₁ uc  = hd c₀ mc (caught-in c₀ mc mt tu uc) (∈-++⁺ʳ c₀′ qi) at₁ dr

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

  -- A leaving row leaves the count as it was.
  steady : ∀ {X g₀} {e : Ev (IE X)} → Leaves e → ∀ c → from c [ (g₀ , e) ] ≡ c
  steady (lv-out s-value) (m′ , k′) = refl
  steady (lv-out s-done)  (m′ , k′) = refl
  steady lv-end           c         = refl

  -- A LEAVING ROW OF A SOURCE ENDS A RUN OF IT: the run its annotation
  -- shows (`src-ann`, `src-ann-end`).
  leaf-run : ∀ {X} {d : Den (AIE X)} {cs′} (b : Bound d cs′) {g₀ e} → Src b g₀ e → Leaves e
           → Nl.¬ Nl.¬ (Σ (List (Pos × Ev (IE X))) λ pr → Met (Src b) (pr ++ [ (g₀ , e) ]))
  leaf-run b {g₀} sg (lv-out _) κ = src-ann b sg λ (_ , an) → shown an
    where
      shown : ∀ {r x} → Ann b (g₀ ⊕ [ sub (AnnConn.sb b) ]) (out (r , just x)) → ⊥
      shown an with ann-row b an
      ... | pre , _ , _ , mt , _ , rl , ann-just
        with Holds.src-one b sg (proj₁ (run-row mt (∈-++⁺ʳ pre (here refl)))) ([ sub (AnnConn.sb b) ] , refl) rl
      ...   | refl with InvAt.func (SrcLaws.IS b) (proj₁ (run-row mt (∈-++⁺ʳ pre (here refl)))) sg
      ...     | refl = κ (pre , mt)
  leaf-run b {g₀} sg lv-end κ = src-ann-end b sg λ (_ , an , _) → shown an
    where
      rg : ((g₀ ⊕ [ sub (AnnConn.sb b) ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ] ≡ g₀ ⊕ (sub (AnnConn.sb b) ∷ ix 1 ∷ ix 0 ∷ [])
      rg = trans (⊕-assoc (g₀ ⊕ [ sub (AnnConn.sb b) ]) [ ix 1 ] [ ix 0 ]) (⊕-assoc g₀ [ sub (AnnConn.sb b) ] (ix 1 ∷ ix 0 ∷ []))

      shown : ∀ {r} → Ann b (((g₀ ⊕ [ sub (AnnConn.sb b) ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) (out (r , nothing)) → ⊥
      shown an with ann-row b an
      ... | pre , _ , _ , mt , _ , rl , ann-none
        with Holds.src-one b sg (proj₁ (run-row mt (∈-++⁺ʳ pre (here refl)))) (_ , rg) rl
      ...   | refl = κ (pre , mt)

  -- A BINDER'S TRACKER HOLDS ITS KEPT BEGIN'S INSTANT FROM THAT BEGIN'S
  -- REPORT UP TO A ROW past its rows at or before a row its binder ends
  -- past: the last report in a cut is the begin's or a later one, of an
  -- annotated row at or before the row (`snoc-≼`), so of a source row at or
  -- before the kept one (`unflat`), whose count the keep holds
  -- (`Holds.ann-held`, `Holds.ann-held-at`); a drop lies under the end, past
  -- the row.
  held-from : ∀ {Y} (k : Y ∈ Γ) {g q}
            → (∀ {ya a} → Ann (EnvHeld.bound eh k) ya (out a) → ya ≺ q → ya ≼ g)
            → (∀ {yE} → Ann (EnvHeld.bound eh k) yE end → q ≺ yE)
            → ∀ {g₀ e yb} → g₀ ⊑ g → nameOf q ≡ nameOf g₀ → Src (EnvHeld.bound eh k) g₀ e → Leaves e
            → Src (EnvHeld.bound eh k) yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → KeptTo (Src (EnvHeld.bound eh k)) yb g₀ e
            → ∀ {pr} → Met (Src (EnvHeld.bound eh k)) (pr ++ [ (g₀ , e) ])
            → ∀ {rf} → Ann (EnvHeld.bound eh k) (yb ⊕ [ sub (AnnConn.sb (EnvHeld.bound eh k)) ]) (out (rf , just (instEmit (mark begin) (nameOf g₀))))
            → Jt k Tt ≺ (yb ⊕ [ sub (AnnConn.sb (EnvHeld.bound eh k)) ])
            → M ((yb ⊕ [ sub (AnnConn.sb (EnvHeld.bound eh k)) ]) ⊕ [ sub (Jt k Tt) ])
                (Tr (pos k) (routes-past (rf , just (instEmit (mark begin) (nameOf g₀)))))
            → Holding ((yb ⊕ [ sub (AnnConn.sb (EnvHeld.bound eh k)) ]) ⊕ [ sub (Jt k Tt) ]) q
  held-from {Y} k {g} {q} at-g end-q {g₀} {e} {yb} gg nq sg lv sy ybg kt mtr {rf} af jy mt rx₀ {rest} mx (_ , ti) {e₀} qi at dr =
    no-true (trans (sym (last-holds op rx₀ free hn (proj₂ L))) dr)
    where
      bk = EnvHeld.bound eh k
      yf = yb ⊕ [ sub (AnnConn.sb bk) ]
      t  = yf ⊕ [ sub (Jt k Tt) ]

      af′ : AIE Y
      af′ = rf , just (instEmit (mark begin) (nameOf g₀))

      no-true : true ≡ false → ⊥
      no-true ()

      ti′ : (t , Tr (pos k) (routes-past af′)) ∈ rx₀
      ti′ = subst (λ v → (t , v) ∈ rx₀) (InvAt.func I-M (proj₁ (run-row mx (∈-++⁺ˡ ti))) mt) ti

      sq = ∈-∃++ qi

      mq″ : Met M ((rx₀ ++ proj₁ sq) ++ (q , e₀) ∷ proj₁ (proj₂ sq))
      mq″ = subst (Met M) (trans (cong (rx₀ ++_) (proj₂ (proj₂ sq))) (sym (++-assoc rx₀ (proj₁ sq) _))) mx

      free : ∀ {c} → (c , end) ∈ rx₀ → ⊥
      free i = end-free (rx₀ ++ proj₁ sq) mq″ (∈-++⁺ˡ i)

      R₀ : Report t (pos k) (routes-past af′)
      R₀ = record { j = k ; idx = refl ; ya = yf ; a = af′ ; ann = af ; held = refl ; J = Jt k Tt ; sits = refl ; spot = refl ; jy = jy }

      -- A drop lies under its binder's end, past the row.
      dropped : ∀ {Z} (j : Z ∈ Γ) → SameIx j k → ∀ {y′}
              → ((∀ zs {c} → Proper (Ann (EnvHeld.bound eh j)) c end → (Jt j Td ⊕ zs) ≺ c)
                 → Σ Pos λ w′ → Σ Pos λ yE → Proper (Ann (EnvHeld.bound eh j)) yE end × y′ ≡ yE ⊕ (sub w′ ∷ ix 1 ∷ ix 0 ∷ []))
              → y′ ≺ q → ⊥
      dropped _ same {y′} dn yq =
        let (_ , yE , pE , ey) = dn (ReportPast.past R₀)
        in ≺-irrefl {q} (≺-trans {q} {yE} {q} (end-q (proj₁ pE))
             (≺-trans {yE} {y′} {q} (subst (yE ≺_) (sym ey) (≺-ext yE (ix 1 ∷ ix 0 ∷ []))) yq))

      -- A later report is of a source row at or before the kept one.
      reported : ∀ {Z} (j : Z ∈ Γ) → SameIx j k → ∀ {ya a r} → Ann (EnvHeld.bound eh j) ya (out a) → r ≡ routes-past a
               → t ≼ (ya ⊕ [ sub (Jt j Tt) ]) → (ya ⊕ [ sub (Jt j Tt) ]) ≺ q → holds (nameOf g₀) r ≡ true
      reported _ same {ya} {ra , ma} ann′ held ty yq with ann-row bk ann′
      ... | pa , w , ea , mta , _ , la , _ = subst (λ r → holds (nameOf g₀) r ≡ true) (sym held) (by (≼-split {w} {g₀} wg))
        where
          fy : yf ≼ ya
          fy = snoc-≼ k af ann′ ty

          sw : Src bk w ea
          sw = proj₁ (run-row mta (∈-++⁺ʳ pa (here refl)))

          yg : ya ≼ g
          yg = at-g ann′ (≺-trans {ya} {ya ⊕ [ sub (Jt k Tt) ]} {q} (≺-ext ya []) yq)

          wl : w ≺ (g ⊕ [ ix 0 ])
          wl = ≼-≺-≺ {w} {g} {g ⊕ [ ix 0 ]} (≼-trans {w} {ya} {g} (⊑-≼ {w} {ya} (proj₁ la , proj₂ la)) yg) (≺-ext g [])

          gl : g₀ ⊑ (g ⊕ [ ix 0 ])
          gl = ⊑-trans {g₀} gg (⊑-snoc⁺ g)

          wg : w ≼ g₀
          wg g₀w = unflat (SrcLaws.IS bk) sg sw g₀w (between (proj₁ gl) g₀w (subst (w ≺_) (proj₂ gl) wl))

          by : w ≺ g₀ ⊎ w ≡ g₀ → holds (nameOf g₀) (routes-past (ra , ma)) ≡ true
          by (inj₁ lt) = Holds.ann-held bk af ([ sub (AnnConn.sb bk) ] , refl) sy ann′ fy la sw lt mtr kt
          by (inj₂ wq) = Holds.ann-held-at bk af ([ sub (AnnConn.sb bk) ] , refl) sy ann′ fy (subst (Rl ya) wq la) sg ybg (steady lv) kt

      rep-holds : ∀ {y′ r} → M y′ (Tr (pos k) r) → t ≼ y′ → y′ ≺ q → holds (nameOf g₀) r ≡ true
      rep-holds my ty yq with track-row my
      ... | inj₂ (_ , _ , j′ , ix′ , _ , dn , _) = ⊥-elim (dropped j′ (pos-inj j′ k ix′) dn yq)
      ... | inj₁ record { j = j″ ; idx = idx ; ann = ann′ ; held = held ; sits = refl ; spot = refl } =
              reported j″ (pos-inj j″ k idx) ann′ held ty yq

      last-held : ∀ {r} → LastIn (pos k) r rx₀ → holds (nameOf g₀) r ≡ true
      last-held {r} (xs , ys , y′ , eq , nj) = rep-holds my ty yq
        where
          y∈ : (y′ , Tr (pos k) r) ∈ rx₀
          y∈ = subst ((y′ , Tr (pos k) r) ∈_) (sym eq) (∈-++⁺ʳ xs (here refl))

          my : M y′ (Tr (pos k) r)
          my = proj₁ (run-row mx (∈-++⁺ˡ y∈))

          yq : y′ ≺ q
          yq = met-before (rx₀ ++ proj₁ sq) mq″ (∈-++⁺ˡ y∈)

          m₀ : Met M (xs ++ (y′ , Tr (pos k) r) ∷ (ys ++ rest))
          m₀ = subst (Met M) (trans (cong (_++ rest) eq) (++-assoc xs _ rest)) mx

          ty : t ≼ y′
          ty yt with ∈-++⁻ xs (subst ((t , Tr (pos k) (routes-past af′)) ∈_) eq ti′)
          ... | inj₁ xi         = ≺-irrefl {t} (≺-trans {t} {y′} {t} (run-before xs m₀ xi) yt)
          ... | inj₂ (here e′)  = ≺-irrefl {t} (subst (_≺ t) (sym (cong proj₁ e′)) yt)
          ... | inj₂ (there iy) = nj iy

      L = last-of (pos k) rx₀ ti′

      hn : holds (Flat.at (St rx₀)) (proj₁ L) ≡ true
      hn = subst (λ n → holds n (proj₁ L) ≡ true) (sym (trans at nq)) (last-held (proj₂ L))

  -- THE HELD BINDER HOLDS ITS KEPT BEGIN'S INSTANT IN THE SCAN UP TO A ROW
  -- PAST THE BEGIN, at or before a row it ends past: the flatMap subscribed
  -- before the begin, the binder's tracker reports the begin's annotated
  -- row before the row (`begin-shown`), and holds the instant from there
  -- (`held-from`).
  kept-holds : ∀ {h} (hr : HeldRow eh p h) → ∀ {q x}
             → (∀ {ya a} → Ann (EnvHeld.bound eh (HeldRow.k hr)) ya (out a) → ya ≺ q → ya ≼ HeldRow.g hr)
             → (∀ {yE} → Ann (EnvHeld.bound eh (HeldRow.k hr)) yE end → q ≺ yE) → M q (out x)
             → ∀ {g₀ e yb} → g₀ ⊑ HeldRow.g hr → nameOf q ≡ nameOf g₀ → HeldRow.Sk hr g₀ e → Leaves e
             → HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → Prior p yb → Prior yb q → KeptTo (HeldRow.Sk hr) yb g₀ e
             → Nl.¬ Nl.¬ (Σ Pos λ t → Σ (Maybe (Input B)) λ xt → M t (out xt) × yb ⊑ t × Holding t q)
  kept-holds hr {q} at-g end-q mq {g₀} {e} {yb} gg nq sg lv sy ybg py pq kt κ =
    src-ann bk sy λ (_ , af) →
    leaf-run bk sg lv λ (_ , mtr) →
    begin-shown k af jy mq tq λ mt →
    κ (t , _ , mt , ybt , held-from k at-g end-q gg nq sg lv sy ybg kt mtr af jy mt)
    where
      k  = HeldRow.k hr
      bk = EnvHeld.bound eh k
      sb = AnnConn.sb bk
      yf = yb ⊕ [ sub sb ]
      t  = yf ⊕ [ sub (Jt k Tt) ]

      pT : p ⊑ Tt
      pT = ⊑-trans {p} (⊑-snoc⁺ p) (⊑-trans {p ⊕ [ ix 0 ]} (⊑-snoc⁺ (p ⊕ [ ix 0 ]))
             (⊑-trans {(p ⊕ [ ix 0 ]) ⊕ [ ix 0 ]} (⊑-snoc⁺ ((p ⊕ [ ix 0 ]) ⊕ [ ix 0 ])) (⊑-trans {p₀₀} (⊑-snoc⁺ p₀₀)
             (⊑-trans {P} (⊑-snoc⁺ P) (⊑-trans {P ⊕ [ ix 0 ]} (⊑-snoc⁺ (P ⊕ [ ix 0 ]))
             (⊑-trans {T₀} (⊑-snoc⁺ T₀) (⊑-snoc⁺ (T₀ ⊕ [ ix 0 ]))))))))

      pJ : p ⊑ Jt k Tt
      pJ = ⊑-trans {p} pT (jt-⊑ k Tt)

      jy : Jt k Tt ≺ yf
      jy = ≺-trans {Jt k Tt} {yb} {yf} (subst (_≺ yb) (sym (proj₂ pJ)) (py (proj₁ pJ))) (≺-ext yb [])

      tq : t ≺ q
      tq = subst (_≺ q) (sym (⊕-assoc yb [ sub sb ] [ sub (Jt k Tt) ])) (pq (sub sb ∷ sub (Jt k Tt) ∷ []))

      ybt : yb ⊑ t
      ybt = sub sb ∷ sub (Jt k Tt) ∷ [] , ⊕-assoc yb [ sub sb ] [ sub (Jt k Tt) ]

  -- UP TO A ROW UNDER A JOIN OF A HELD ROW NOT ITS END: the binder's rows
  -- before the row lie at or before the held row, not under it (`unflat`),
  -- and its end past the held row, not under it, past the row.
  begin-holds : ∀ {h} (hr : HeldRow eh p h) → Nl.¬ (HeldRow.ag hr ≡ end)
              → ∀ {e₁ q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → M q (out x)
              → ∀ {g₀ e yb} → g₀ ⊑ HeldRow.g hr → HeldRow.Sk hr g₀ e → Leaves e
              → HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → Prior p yb → KeptTo (HeldRow.Sk hr) yb g₀ e
              → Nl.¬ Nl.¬ (Σ Pos λ t → Σ (Maybe (Input B)) λ xt → M t (out xt) × yb ⊑ t × Holding t q)
  begin-holds hr nd {e₁} {q} hz mq {g₀} {e} {yb} gg sg lv sy ybg py kt =
    kept-holds hr at-g end-q mq gg (nameOf-rl g₀q) sg lv sy ybg py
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
    kept-holds hr (λ {ya} _ yq → ≺→≼ {ya} {HeldRow.g hr} (≺-trans {ya} {q} {HeldRow.g hr} yq qg))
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

  -- TWO KEEPS CHAIN: a begin kept to a row, and a begin at or ahead of
  -- that row kept to a later one of its instant, keep the first begin to
  -- the later row.  A cut past the first row holds the second begin.
  keep-chain : ∀ {qb u xu qb′ xb q} → KeptAt qb u → KeptAt qb′ q → M qb′ (out xb) → qb′ ≼ u
             → M u (out xu) → u ≺ q → nameOf u ≡ nameOf q → KeptAt qb q
  keep-chain {u = u} {qb′ = qb′} ku kq mb bu mu uq nu rx₀ mx bi qi at sp t0 with ahead-of rx₀ mx mu uq qi
  ... | inj₂ (_ , ui) = ku rx₀ mx bi ui (trans at (sym nu)) sp t0
  ... | inj₁ (e , ui) with ≼-split {qb′} {u} bu
  ...   | inj₁ lt   = kq rx₀ mx (caught-in rx₀ mx mb lt ui) qi at sp t0
  ...   | inj₂ refl = kq rx₀ mx (e , ui) qi at sp t0

  -- AN OUTER VALUE IN A LISTED BURST THE END LIES PAST: the outer's count
  -- need not hold its route.
  Exempt : Pos → Pos → Set
  Exempt h r = Σ Pos λ c′ → c′ ∈ cs × Sync c′ r × Nl.¬ c′ ⊑ h × r ≺ h

  -- AN OUTER VALUE UNDER THE END, AHEAD OF A JOIN OF A HELD ROW, IS OWNED:
  -- the value's world climbs to a join under the end, which the trigger
  -- owns (`TO`) or a held row under the end answers (`TOH`).
  postulate
    outer-joined : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h) → EarlyFor hr p
                 → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                 → ∀ {r a n} → σ₁ r (out (instEmit (value a) n)) → rootOf r ≡ rootOf p → Nl.¬ p ⊑ r
                 → h ⊑ r → h ≺ r → r ≺ (HeldRow.g hr ⊕ [ sub e₁ ]) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) r
                 → Nl.¬ Nl.¬ Begins eh p Tᵒ r (out (instEmit (value a) n)) h

  -- THE OUTER OWNS A VALUE A LANE ROW UNDER A JOIN OF A HELD ROW ANSWERS,
  -- the value in the flatMap's own instant, off its subscription and
  -- ahead of the join: a begin of the value's instant the outer keeps to
  -- it, before the end, unless the value lies in a listed burst the end
  -- lies past.  Ahead of the end and off the bursts, the outer's count
  -- holds the value's route (`Held.covered`), from the last begin of its
  -- name (`kept-last`); the value is not the end, a hot row.
  outer-owns : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h) → EarlyFor hr p
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {r a n} → σ₁ r (out (instEmit (value a) n)) → rootOf r ≡ rootOf p → Nl.¬ p ⊑ r
             → r ≺ (HeldRow.g hr ⊕ [ sub e₁ ]) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) r
             → Nl.¬ Nl.¬ (Begins eh p Tᵒ r (out (instEmit (value a) n)) h ⊎ Exempt h r)
  outer-owns Js {h} E hr ep′ {e₁} w lt {r} {a} {n} σr rr npr rg nx κ with ≼-or-≻ h r
  ... | inj₂ rh = Reached.reach (ev m trig env₀) (cₕ ⊕ [ ix 1 ]) I₁ (proj₁ σr) tt λ (rs , run) →
      ¬¬-excluded-middle {A = Ex ((cₕ ⊕ [ ix 1 ]) ∷ p ∷ cs) r} λ where
        (Nl.yes (here (ins , _)))         → npr (⊑-trans {p} (⊑-trans {p} (⊑-snoc⁺ p) (⊑-snoc⁺ cₕ)) (inside-⊑ _ r ins))
        (Nl.yes (there (here (ins , _)))) → npr (inside-⊑ p r ins)
        (Nl.yes (there (there ex)))       → exempt (find ex)
        (Nl.no nex) →
          let (_ , eq) = Held.covered H₁ run rs [] refl c-value nex
              (yb , mem , kt) = kept-last (λ x _ y _ → InvAt.func I₁ x y) run eq
              yr = run-order rs run mem (here refl)
          in κ (inj₁ (yb , proj₁ (run-row run (∈-++⁺ˡ mem)) , yr , inj₁ (≺-trans {yb} {r} {h} yr rh) , kt))
    where
      exempt : Σ Pos (λ c′ → c′ ∈ cs × Sync c′ r) → ⊥
      exempt (c′ , ci , sy) with T? (inside c′ h)
      ... | Nl.yes ih = nx (exI-root (root-h (inside-⊑ c′ h ih)) (End.clear E ci (inside-⊑ c′ h ih)))
        where
          root-h : c′ ⊑ h → rootOf h ≡ rootOf r
          root-h (zs , eq) = trans (sym (cong rootOf eq)) (trans (rootOf-ext c′ zs) (sym (proj₂ sy)))
      ... | Nl.no nh = κ (inj₂ (c′ , ci , sy , (λ ch → nh (⊑-inside ch)) , rh))
  ... | inj₁ hr≼ with ≼-split {h} {r} hr≼
  ...   | inj₂ refl = off-σ₁ʰ σr (end-hot eh E) (⊑-refl r)
  ...   | inj₁ hr′ = outer-joined Js E hr ep′ w lt σr rr npr (ws , sym eq′) hr′ rg nx λ b → κ (inj₁ b)
    where
      g = HeldRow.g hr
      hg : h ⊑ (g ⊕ [ sub e₁ ])
      hg = ⊑-trans {h} (⊑-snoc⁺ h) (⊑-trans {h ⊕ [ sub (HeldRow.e₀ hr) ]} (HeldRow.under hr) (⊑-snoc⁺ g))
      zs = proj₁ hg
      ws = proj₁ (between zs hr′ (subst (r ≺_) (sym (proj₂ hg)) rg))
      eq′ = proj₂ (between zs hr′ (subst (r ≺_) (sym (proj₂ hg)) rg))

  -- NO OUTER VALUE LIES UNDER A BEGIN OF A HELD ROW'S SOURCE: under the
  -- begin lies only what its kind fits (`echo-sort`).
  postulate
    begin-over : ∀ {h} (hr : HeldRow eh p h) → ∀ {yb nb r a n} → HeldRow.Sk hr yb (out (instEmit (mark begin) nb))
               → σ₁ r (out (instEmit (value a) n)) → yb ⊑ r → ⊥

  -- NO OUTER VALUE LIES AT OR UNDER A BEGIN OF A HELD ROW'S SOURCE, nor
  -- the begin under the value: the begin's annotation is a binder row
  -- (`src-ann`), and no binder row lies under a row of the outer.
  begin-apart : ∀ {h} (hr : HeldRow eh p h) → ∀ {yb nb r a n} → HeldRow.Sk hr yb (out (instEmit (mark begin) nb))
              → σ₁ r (out (instEmit (value a) n)) → yb ⊑ r ⊎ r ⊑ yb → ⊥
  begin-apart hr sy σr (inj₁ yr) = begin-over hr sy σr yr
  begin-apart hr {yb} {r = r} sy σr (inj₂ ry) =
    src-ann (HeldRow.Bk hr) sy λ (_ , an) → off-σ₁ʰ σr (ann-hot eh (HeldRow.k hr) an) (⊑-trans {r} ry (⊑-snoc⁺ yb))

  -- A VALUE AT OR OVER A SUBSCRIPTION PAST A HELD SOURCE'S BEGIN OPENS
  -- PAST ALL OF THE BEGIN: the begin lies at or before the subscription,
  -- and neither over nor under the value (`begin-apart`).
  late-prior : ∀ {h} (hr : HeldRow eh p h) → ∀ {yb nb r a n} → HeldRow.Sk hr yb (out (instEmit (mark begin) nb))
             → σ₁ r (out (instEmit (value a) n)) → ∀ {s} → r ⊑ s → Nl.¬ Prior s yb → Nl.¬ Nl.¬ Prior yb (r ⊕ [ sub OS.J ])
  late-prior hr {yb} {r = r} sy σr {s} rs np κ =
    np λ zs → decidable-stable (T? ((s ⊕ zs) <ᵖ yb)) λ nz → κ (λ ws → past-sub (ws , refl) (yu rz (ys zs nz)) ny)
    where
      u = r ⊕ [ sub OS.J ]

      apart : yb ⊑ r ⊎ r ⊑ yb → ⊥
      apart = begin-apart hr sy σr

      ys : ∀ zs → Nl.¬ ((s ⊕ zs) ≺ yb) → yb ≼ (s ⊕ zs)
      ys zs nz = [ (λ le → le) , (λ lt′ → ⊥-elim (nz lt′)) ]′ (≼-or-≻ yb (s ⊕ zs))

      rz : ∀ {zs} → r ⊑ (s ⊕ zs)
      rz {zs} = ⊑-trans {r} rs (zs , refl)

      yu : ∀ {z} → r ⊑ z → yb ≼ z → yb ≼ u
      yu {z} rzz ybz = [ (λ le → le) , (λ uy → ⊥-elim (apart (inj₂ (over uy)))) ]′ (≼-or-≻ yb u)
        where
          over : u ≺ yb → r ⊑ yb
          over uy with ≼-split {yb} {z} ybz
          ... | inj₂ refl = rzz
          ... | inj₁ lt′  =
            let (ws , eq) = between (proj₁ rzz) (≺-trans {r} {u} {yb} (≺-ext r []) uy) (subst (yb ≺_) (sym (proj₂ rzz)) lt′)
            in ws , sym eq

      ny : Nl.¬ yb ⊑ u
      ny yu′ = [ (λ yr → apart (inj₁ yr)) , (λ eq → apart (inj₂ ([ sub OS.J ] , sym eq))) ]′ (⊑-snoc r yu′)

  -- NO BEGIN OF A HELD ROW'S SOURCE LIES IN A LISTED BURST OVER THE
  -- FLATMAP'S SUBSCRIPTION, past it: a listed burst is a subscription's,
  -- whose rows begin no instant.
  postulate
    begin-unlisted : ∀ {h} (hr : HeldRow eh p h) → ∀ {yb nb} → HeldRow.Sk hr yb (out (instEmit (mark begin) nb)) → p ≺ yb
                   → ∀ {c′} → c′ ∈ cs → c′ ⊑ p → c′ ⊑ yb → ⊥

  -- A LATE LANE SEATED AT AN OUTER VALUE IN A LISTED BURST THE END LIES
  -- PAST IS NONE: the burst lies over the flatMap's subscription, before
  -- the held source's begin, and over the lane's subscription, at or past
  -- it, so over the begin (`begin-unlisted`).
  seated-exempt : ∀ {h} (hr : HeldRow eh p h)
                → ∀ {yb nb} → HeldRow.Sk hr yb (out (instEmit (mark begin) nb)) → Prior p yb
                → ∀ {S} → Nl.¬ Prior S yb
                → ∀ {r a′ n} → σ₁ r (out (instEmit (value a′) n)) → r ⊑ S → Exempt h r → ⊥
  seated-exempt hr {yb} sy py {S} np {r} σr rS (c′ , ci , sy′ , _ , _) =
    np λ zs → decidable-stable (T? ((S ⊕ zs) <ᵖ yb)) λ nz →
      begin-unlisted hr sy pyb ci cp (cy zs nz)
    where
      pyb : p ≺ yb
      pyb = subst (_≺ yb) (⊕-identityʳ p) (py [])

      cr : c′ ⊑ r
      cr = inside-⊑ c′ r (proj₁ sy′)

      cp : c′ ⊑ p
      cp = let (ws , eq) = between (proj₁ cr) (proj₁ (proj₂ fr) ci) (subst (p ≺_) (sym (proj₂ cr)) (p≺σ₁ σr)) in ws , sym eq

      cy : ∀ zs → Nl.¬ ((S ⊕ zs) ≺ yb) → c′ ⊑ yb
      cy zs nz with ≼-split {yb} {S ⊕ zs} ([ (λ le → le) , (λ lt′ → ⊥-elim (nz lt′)) ]′ (≼-or-≻ yb (S ⊕ zs)))
      ... | inj₂ refl = ⊑-trans {c′} cr (⊑-trans {r} rS (zs , refl))
      ... | inj₁ lt′  =
        let cS = ⊑-trans {c′} cr (⊑-trans {r} rS (zs , refl))
            (ws , eq) = between (proj₁ cS) (≼-≺-≺ {c′} {p} {yb} (⊑-≼ cp) pyb) (subst (yb ≺_) (sym (proj₂ cS)) lt′)
        in ws , sym eq

  -- A LATE LANE SEATED AT AN OUTER VALUE, ITS ROW UNDER A JOIN OF A HELD
  -- ROW, COMES PAST A BEGIN OF ITS INSTANT THE FLATMAP KEEPS TO THE
  -- VALUE'S OPEN ROW, PAST THE HELD SOURCE'S LATE BEGIN: the outer owns
  -- the value (`outer-owns`), whose open row opens past the begin
  -- (`late-prior`) and ahead of the lane's row; no seat lies in a listed
  -- burst the end lies past (`seated-exempt`).
  past-seated : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h) → EarlyFor hr p
              → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
              → ∀ {Q a y₀ x} (xo : RO Q (out a)) (l : RV.Lane op Q a y₀ (out x)) → sub-at xo l ≡ Q ⊕ [ ix 1 ]
              → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
              → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
              → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ])
              → ∀ {yb nb} → HeldRow.Sk hr yb (out (instEmit (mark begin) nb)) → Prior p yb → Nl.¬ Prior (sub-at xo l) yb
              → Nl.¬ Nl.¬ KeptPast h yb (y₀ ⊕ [ sub LS.J ])
  past-seated Js {h} E hr ep′ {e₁} w lt {y₀ = y₀} {x} xo l se hz₀ ry₀ w′ σy₀ mq nx {yb} sy py np κ with ro-row xo
  ... | r , n , σr , refl =
    outer-owns Js E hr ep′ w lt σr rr npr rZ (λ ex → nx (exI-root rq ex)) λ where
     (inj₂ xe) → seated-exempt hr sy py np σr rs xe
     (inj₁ (yo , to , yor , yoh , kp)) →
        late-prior hr sy σr rs np λ pu →
       let σyo : σ₁ yo (out (instEmit (mark begin) (nameOf r)))
           σyo = to , λ {c′} ce → ≼-trans {yo} {r} {c′} (≺→≼ {yo} {r} yor) (proj₂ σr ce)
           bz : (yo ⊕ [ sub OS.J ]) ≺ u
           bz = ≺-trans {yo ⊕ [ sub OS.J ]} {r} {u} (past-sub (⊑-snoc⁺ yo) (≺→≼ {yo} {r} yor) (unflat I₁ (proj₁ σyo) (proj₁ σr) yor)) (≺-ext r [])
       in outer-shown σyo (mq′ mq) (≺→≼ {yo ⊕ [ sub OS.J ]} {q} (≺-trans {yo ⊕ [ sub OS.J ]} {u} {q} bz uq)) λ (_ , _ , mo , _ , _ , pn) →
       outer-shown σr (mq′ mq) (≺→≼ {u} {q} uq) λ (_ , _ , mo′ , _ , _ , pn′) →
       κ ( yo ⊕ [ sub OS.J ] , outerB , u , _
         , subst (λ z → M (yo ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) z))))) (cong nm rq) (shown-at (toM mo) (pn refl))
         , bz , before-past eh {p} {h} {yo} [ sub OS.J ] (λ lt′ → past-sub (⊑-snoc⁺ yo) (≺→≼ {yo} {h} lt′) (off-σ₁ σyo (End.K E) (End.ends E))) yoh
         , outer-kept σr kp (shown-at (toM mo) (pn refl)) (shown-at (toM mo′) (pn′ refl)) , shown-at (toM mo′) (pn′ refl)
         , uq , cong nm (trans (rootOf-ext r [ sub OS.J ]) rq) , pu )
    where
      q = y₀ ⊕ [ sub LS.J ]
      u = r ⊕ [ sub OS.J ]
      g = HeldRow.g hr
      Z = g ⊕ [ sub e₁ ]

      rs : r ⊑ sub-at xo l
      rs = subst (r ⊑_) (sym se) (seat-⊑ r)

      ry′ : r ≺ y₀
      ry′ = ≼-≺-≺ {r} {sub-at xo l} {y₀} (⊑-≼ rs) (sub-past xo l)

      rr : rootOf r ≡ rootOf p
      rr = root-mid {p} {r} {y₀} (p≺σ₁ σr) ry′ ry₀

      rq : rootOf r ≡ rootOf q
      rq = trans rr (sym (trans (rootOf-ext y₀ [ sub LS.J ]) ry₀))

      sg : sub-at xo l ≺ g
      sg = sub-before w′ lt hz₀ (Lawful.real L₃ σy₀)

      rZ : r ≺ Z
      rZ = [ (λ Zr → ⊥-elim (≺-irrefl {g} (≼-≺-≺ {g} {sub-at xo l} {g}
                (≼-trans {g} {Z} {sub-at xo l} (⊑-≼ (⊑-snoc⁺ g)) (≼-trans {Z} {r} {sub-at xo l} Zr (⊑-≼ rs))) sg)))
           , (λ lt′ → lt′) ]′ (≼-or-≻ Z r)

      npr : Nl.¬ p ⊑ r
      npr pr = np λ zs → let (ws , eq) = ⊑-trans {p} pr (⊑-trans {r} rs (zs , refl)) in subst (_≺ yb) eq (py ws)

      nr : Nl.¬ r ⊑ y₀
      nr ry = [ (λ rZ′ → [ off-σ₁ʰ σr (HeldRow.g-hot hr) , (λ eq → ≺-irrefl {r} (subst (r ≺_) (sym eq) rZ)) ]′ (⊑-snoc g rZ′))
              , (λ Zr → ≺-irrefl {r} (≺-≼-≺ {r} {Z} {r} rZ (⊑-≼ Zr))) ]′ (⊑-cmp r Z ry hz₀)

      uq : u ≺ q
      uq = ≺-≼-≺ {u} {y₀} {q} (past-sub (⊑-snoc⁺ r) (≺→≼ {r} {y₀} ry′) nr) (⊑-≼ (⊑-snoc⁺ y₀))

  -- A late lane queued at another lane's end, its row under a join of a
  -- held row, subscribed off the join: as `past-seated`, the chain's base
  -- answering a value past the begin.
  postulate
    late-chained : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
                 → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                 → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
                 → Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ]
                 → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
                 → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                 → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ])
                 → ∀ {g₀ e yb} → g₀ ⊑ HeldRow.g hr → HeldRow.Sk hr g₀ e → Leaves e
                 → HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → KeptTo (HeldRow.Sk hr) yb g₀ e
                 → Nl.¬ Prior (sub-at xo l) yb
                 → Nl.¬ Nl.¬ KeptPast h yb (y₀ ⊕ [ sub LS.J ])

  -- A LATE LANE'S ROW UNDER A JOIN OF A HELD ROW COMES PAST A BEGIN OF ITS
  -- INSTANT THE FLATMAP KEEPS TO A ROW PAST THE HELD SOURCE'S LATE BEGIN,
  -- as its lane is seated (`past-seated`) or queued (`late-chained`).
  late-seated : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h) → EarlyFor hr p
              → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
              → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
              → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
              → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
              → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ])
              → ∀ {g₀ e yb} → g₀ ⊑ HeldRow.g hr → HeldRow.Sk hr g₀ e → Leaves e
              → HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → KeptTo (HeldRow.Sk hr) yb g₀ e
              → Nl.¬ Prior (sub-at xo l) yb
              → Nl.¬ Nl.¬ KeptPast h yb (y₀ ⊕ [ sub LS.J ])
  late-seated Js E hr ep′ w lt {Q} xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx gg sg lv sy ybg kt np with sub-at xo l ≟ᵖ (Q ⊕ [ ix 1 ])
  ... | Nl.yes se = past-seated Js E hr ep′ w lt xo l se hz₀ ry₀ w′ σy₀ mq nx sy (proj₂ ep′ gg sg lv sy ybg kt) np
  ... | Nl.no ns  = late-chained Js E hr w lt xo rn l nc ns hz₀ ry₀ w′ σy₀ mq sx nx gg sg lv sy ybg kt np

  -- A LANE LAPSED FOR A HELD ROW FOLLOWS A BRANCH'S BEGIN BEFORE THE END:
  -- subscribed past the end but before the held source's kept begins, one
  -- of them below a row of a binder the flatMap joined late, the flatMap's
  -- begin of the lane row's instant lies below that row too.
  postulate
    lane-lapsed : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
                → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
                → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
                → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ])
                → Lapsed hr (sub-at xo l) → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])

  -- A lane queued at another lane's end, the chain's base lapsed: as
  -- `lane-lapsed`.
  postulate
    queue-lapsed : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
                 → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                 → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
                 → σ₃ y (out x) → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
                 → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                 → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
                 → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁
                 → Lapsed hr (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) → Nl.¬ Nl.¬ Began h (y ⊕ [ sub LS.J ])

  -- A late lane queued at another lane's end: as `late-seated`, the
  -- chain's base spawned past the begin.
  postulate
    late-queued : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
                → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
                → σ₃ y (out x) → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
                → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
                → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁
                → ∀ {g₀ e yb} → g₀ ⊑ HeldRow.g hr → HeldRow.Sk hr g₀ e → Leaves e
                → HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → KeptTo (HeldRow.Sk hr) yb g₀ e
                → Nl.¬ Prior (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) yb
                → Nl.¬ Nl.¬ KeptPast h yb (y ⊕ [ sub LS.J ])

  -- A LATE LANE'S ROW UNDER A JOIN OF A HELD ROW FOLLOWS A BRANCH'S BEGIN
  -- BEFORE THE END: the flatMap keeps a begin of its instant to a row past
  -- the held source's late begin (`late-seated`, `late-queued`).  A held
  -- row not its binder's end holds the instant from that begin to the
  -- lane's row (`begin-holds`); one that is its end, which releases the
  -- instant before the lane's row, is an end for the lane (`held-end`),
  -- whose begin before it the flatMap keeps to the row, and the binder
  -- holds the instant up to that begin (`begin-before`): the keeps chain.
  late-began : ∀ {h} (hr : HeldRow eh p h) → EarlyFor hr p
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out (just (inj₁ (laneB , x)))) → LRow x
             → ∀ {S} → Nl.¬ EarlyFor hr S
             → (∀ {g₀ e yb} → g₀ ⊑ HeldRow.g hr → HeldRow.Sk hr g₀ e → Leaves e
                → HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → KeptTo (HeldRow.Sk hr) yb g₀ e
                → Nl.¬ Prior S yb → Nl.¬ Nl.¬ KeptPast h yb q)
             → (Lapsed hr S → Nl.¬ Nl.¬ Began h q)
             → (Ann (EnvHeld.bound eh (HeldRow.k hr)) (HeldRow.g hr) end → Nl.¬ Nl.¬ Began (HeldRow.g hr) q)
             → Nl.¬ Nl.¬ Began h q
  late-began {h} hr ep′ {e₁} w lt {q} hz rq mq lx {S} ne kp ks bg κ =
    late-begin hr w lt hz rq mq lx {S} ne [ late , (λ la → ks la κ) ]′
    where
      late : Late hr S → ⊥
      late (g₀ , e , yb , gg , sg , lv , sy , ybg , kt , np) =
        kp gg sg lv sy ybg kt np λ (qb , br , u , xu , mb , qbu , qbh , ku , mu , uq , nu , pu) →
        let py : Prior p yb
            py = proj₂ ep′ gg sg lv sy ybg kt
            fin : KeptAt qb q → ⊥
            fin kq = κ (qb , br , mb , ≺-trans {qb} {u} {q} qbu uq , qbh , kq)
            tu : ∀ {t} → yb ⊑ t → t ≺ u
            tu ybt = subst (_≺ u) (sym (proj₂ ybt)) (pu (proj₁ ybt))
        in [ (λ ae → bg ae λ { (qb′ , br′ , mb′ , qb′q , inj₂ sb , kq′) → κ (qb′ , br′ , mb′ , qb′q , inj₂ sb , kq′)
                             ; (qb′ , br′ , mb′ , qb′q , inj₁ qb′g , kq′) →
               let nb = named mb′
                   rbg = trans (root-inst {qb′} {q} (name-eq {qb′} {q} (sym nb)))
                           (trans (cong rootOf (proj₂ hz)) (trans (rootOf-ext (HeldRow.g hr ⊕ [ sub e₁ ]) (proj₁ hz)) (rootOf-ext (HeldRow.g hr) [ sub e₁ ])))
               in [ (λ bu → fin (keep-chain ku kq′ mb′ bu mu uq nu))
                  , (λ ub → begin-before hr qb′g rbg mb′ gg sg lv sy ybg py (λ zs → ≺-trans {yb ⊕ zs} {u} {qb′} (pu zs) ub) kt λ (t , xt , mt , ybt , hd) →
                      fin (keep-chain (held-keep (subst (λ n → M qb (out (just (inj₁ (br , instEmit (mark begin) n))))) nb mb) ku mu (trans nu nb) mt (tu ybt) ub hd)
                                      kq′ mb′ (≼-refl {qb′}) mb′ qb′q (sym nb)))
                  ]′ (≼-or-≻ qb′ u) })
           , (λ nd → begin-holds hr nd hz mq gg sg lv sy ybg py kt λ (t , xt , mt , ybt , hd) →
               fin (held-keep mb ku mu nu mt (tu ybt) uq hd))
           ]′ (end-or hr)

  -- A lane's subscription lies past the flatMap's.
  p-sub : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → p ≼ sub-at xo l
  p-sub xo l = ≺→≼ {p} {sub-at xo l} (≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {sub-at xo l} (⊑-≼ p⊑) (sub-late xo l))

  -- A LANE ROW UNDER A JOIN OF A HELD ROW, ITS LANE SUBSCRIBED OFF THE
  -- JOIN in its world: a lane subscribed before the row's begins owns its
  -- begin before the end as its program does (`lane-own-shuts-h`); one
  -- subscribed past them follows the flatMap's (`late-began`).
  lane-held : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h) → EarlyFor hr p
            → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
            → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
            → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
            → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
            → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])
  lane-held Js {h} E hr ep′ {e₁} w lt {y₀ = y₀} {x} xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx κ =
    ¬¬-excluded-middle {A = EarlyFor hr (sub-at xo l)} λ
      { (Nl.yes ea) → lane-owned Js E xo rn l nc (subst (_≺ h) (⊕-identityʳ (sub-at xo l)) (proj₁ ea [])) ry₀ σy₀ mq (own ea sx) κ
      ; (Nl.no ne)  → late-began hr ep′ w lt (⊑-trans {HeldRow.g hr ⊕ [ sub e₁ ]} hz₀ (⊑-snoc⁺ y₀))
                        (trans (rootOf-ext y₀ [ sub LS.J ]) ry₀) mq sx {sub-at xo l} ne
                        (λ gg sg lv sy ybg kt np → late-seated Js E hr ep′ w lt xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx gg sg lv sy ybg kt np)
                        (lane-lapsed Js E hr w lt xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx)
                        (λ ae → lane-owned Js (held-end E hr ae) xo rn l nc (sub-before w′ lt hz₀ (Lawful.real L₃ σy₀)) ry₀ σy₀ mq (own-end ae sx)) κ }
    where
      nx₀ : Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y₀
      nx₀ e = nx (exI-ext [ sub LS.J ] e)
      ry-sub : rootOf y₀ ≡ rootOf (sub-at xo l)
      ry-sub = lane-root xo l σy₀ ry₀
      own : EarlyFor hr (sub-at xo l) → LRow x → Nl.¬ Nl.¬ LaneOwn xo h y₀ (out x)
      own ea (l-shuts sx′) = lane-own-shuts-h xo l Js E hr (p-sub xo l) ea w′ lt hz₀ ry-sub sx′ l nx₀
      own ea l-end         = lane-own-done-h xo l Js E hr (p-sub xo l) ea w′ lt hz₀ ry-sub l nx₀
      own-end : (ae : Ann (EnvHeld.bound eh (HeldRow.k hr)) (HeldRow.g hr) end) → LRow x → Nl.¬ Nl.¬ LaneOwn xo (HeldRow.g hr) y₀ (out x)
      own-end ae (l-shuts sx′) = lane-own-shuts xo l Js (held-end E hr ae) w′ lt hz₀ ry-sub sx′ l nx₀
      own-end ae l-end         = lane-own-done xo l Js (held-end E hr ae) w′ lt hz₀ ry-sub l nx₀

  -- A LANE QUEUED AT ANOTHER LANE'S END UNDER A JOIN OF A HELD ROW: a
  -- chain's base subscribed before the row's begins owns its begin before
  -- the end at its `laneDone` (`lane-own-done-h`); otherwise the row
  -- follows the flatMap's (`late-began`).
  queue-held : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h) → EarlyFor hr p
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
             → σ₃ y (out x) → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
             → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
             → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁ → Nl.¬ Nl.¬ Began h (y ⊕ [ sub LS.J ])
  queue-held Js E hr ep′ w lt {y = y} xo l ns σy hq hz ry mq sx nx w′ κ =
    ¬¬-excluded-middle {A = EarlyFor hr (sub-at B.x₀ B.ld₀)} λ
      { (Nl.yes ea) → queue-owned Js E bu (HeldRow.g-hot hr) w lt (free-h Js E hr w lt) xo l ns σy hq hz ry mq nx
                        (subst (_≺ _) (⊕-identityʳ (sub-at B.x₀ B.ld₀)) (proj₁ ea []))
                        (lane-own-done-h B.x₀ B.ld₀ Js E hr (p-sub B.x₀ B.ld₀) ea w′ lt hz₀ rs B.ld₀
                          (λ e → nx (exI-root (trans rw (sym (trans (rootOf-ext y [ sub LS.J ]) ry))) e))) κ
      ; (Nl.no ne)  → late-began hr ep′ w lt hz (trans (rootOf-ext y [ sub LS.J ]) ry) mq sx {sub-at B.x₀ B.ld₀} ne
                        (λ gg sg lv sy ybg kt np → late-queued Js E hr w lt xo l ns σy hq hz ry mq sx nx w′ gg sg lv sy ybg kt np)
                        (queue-lapsed Js E hr w lt xo l ns σy hq hz ry mq sx nx w′)
                        (λ ae → queue-owned Js (held-end E hr ae) bu (HeldRow.g-hot hr) w lt (free-h Js E hr w lt) xo l ns σy hq hz ry mq nx
                                  (sub-before w′ lt hz (InvAt.real I-M mq))
                                  (lane-own-done B.x₀ B.ld₀ Js (held-end E hr ae) w′ lt hz₀ rs B.ld₀
                                    (λ e → nx (exI-root (trans rw (sym (trans (rootOf-ext y [ sub LS.J ]) ry))) e)))) κ }
    where
      bu : BH (HeldRow.g hr)
      bu = binder Γ BR (HeldRow.k hr) (_ , HeldRow.row hr)
      open QueueAt bu xo l ns hq ry

  -- A held row is a foot of the joins its readers make: the trigger owns
  -- what it leaves under them (`TOH`).
  foot-h : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h) → EarlyFor hr p
         → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr → Foot Js h
  foot-h Js {h} E hr ep′ {e₁} w lt = record
    { u = HeldRow.g hr ; e₁ = e₁ ; u-hot = HeldRow.g-hot hr ; hu = ⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr) ; w = w ; lt = lt
    ; to = TOH Js E hr ep′ w lt ; free = free-h Js E hr w lt
    ; bh = binder Γ BR (HeldRow.k hr) (_ , HeldRow.row hr)
    ; lane-out = lane-held Js E hr ep′ w lt ; queue-out = queue-held Js E hr ep′ w lt }

  own-comb-h : OwnH eh scanned p
  own-comb-h Js E hr ep′ w lt hy ry lv x nx =
    let F = foot-h Js E hr ep′ w lt in
    own-under Js E (Foot.hu F) (m-begun Js E F) (own-src-end Js E F) hy ry lv x nx
