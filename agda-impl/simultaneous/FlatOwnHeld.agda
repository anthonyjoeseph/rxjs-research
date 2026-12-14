{-# OPTIONS --guardedness #-}

-- A FLATMAP OWNS WHAT A HELD BINDER'S ROW GAVE IT AS ITS SCAN DOES: the
-- held row is a foot of its readers' joins (`OwnComb.Foot`) as the older
-- end is, the trigger owning what it leaves under them, so the scan's
-- source rows owe what they owe at the end.  What differs is a lane's row:
-- a lane subscribed past the end began nothing before it, so the begin is
-- its outer's or an older lane's.
module simultaneous.FlatOwnHeld where

open import Data.List using (List; _∷_; [_]; []; _++_)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-∃++; ∈-++⁻)
open import Data.Bool using (true; false)
open import simultaneous.Relations using (Met)
open import simultaneous.LaneFirst using (module LaneFirst)
open import simultaneous.TrackHeld using (module CombTrack; jt-⊑)
open import simultaneous.HeldSrc using (between-inst)
open import simultaneous.HeldReal using (module CombReal)
open import simultaneous.HeldReader using (run-head)
open import simultaneous.Project using (run-prefix)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.AnnHolds using (holds-suc; Vis; v-value; v-end; unflat; module Holds)
open import simultaneous.Layers using (run-row; run-tail; to≺; from≺)
open import simultaneous.IdleAt using (module SrcLaws)
open import simultaneous.HeldRead using (module AnnConn; nameOf-rl)
open import simultaneous.HeldBack using (src-ann)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import simultaneous.ScanLive using (LastIn; last-holds; holds-at)
open import simultaneous.FlatKept using (module KeptComb)
open import Data.List.Relation.Unary.All using (_∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_; find)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
import Relation.Nullary as Nl

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_; _∙_)
open import denotation.Events using (Timeline; fresh; <ᵖ-apart)
open import denotation.EmissionSet using (hot; enter; DenEnv; Ev; out; end; skip; pin; _≺_; _≼_; Proper)
open import denotation.Laws.Worlds using (InvAt; Hots; GoodEnv; Ok; Lawful; W⁼; Real; _⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-inside; ⊑-cmp; ⊑-snoc; ⊑-refl; ⊑-≼;
  world-after⁼; real-last; ⊕-identityʳ; inside-⊑; ⊕-assoc)
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-≺-≺; ≺-irrefl; ≺-trans; ≺-ext; ≺→≼; ≼-refl; ≺-absurd; ≼-or-≻; ≼-trans; ≼-split)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.Horizon using (past-sub)
open import simultaneous.SObs using (lone; module Elaborate; Branch; Flat; laneB; outerB)
open import simultaneous.FlatSim using (tot)
open import simultaneous.Routed using (Held; Early; Placed; ExI; Ex; exI-ext; exI-root; nameOf; nm; cnt)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.CombFirst using (EarlyFor; module CombFirst)
open import Relation.Nullary.Decidable.Core using (¬¬-excluded-middle)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.FlatKeep using (module OwnKeep)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.FlatOwn using (module OwnComb)
open import simultaneous.FlatOwnEnd using (module OwnEnd)
open import simultaneous.ParkKept using (module ParkKeep)
open import simultaneous.TrackShows using (pos; Jt)
open import simultaneous.InstEmit using (instEmit; mark; begin; value)
open import simultaneous.ScanPast using (run-catch)
open import simultaneous.FlatBegun using (module CombBegun)
open import Function using (_|>′_)
open import simultaneous.HeldBase using (EnvHeld; Fresh; FirstBegun; IH; Ann; Own; OwnH; HeldRow; BEx; binder; module Binds; Prior; Leaves;
  lv-out; lv-end; Bound; Rows; Binders; Fits; f-skip; f-pin; f-begin; f-mark; FitsS; s-skip; s-pin; s-begin; s-mark; Outer; outer-ind; echo-of; echo-sort; Off)
open import simultaneous.BeginRead using (module BeginRead)
open import simultaneous.FlatSends using (module CombSends)
open import simultaneous.HeldRead using (Src; ann-row; ann-end; ann-just; ann-none; Rl; Rl-trans)
open import simultaneous.HeldBack using (ann-proper; ann-last; src-ann-end)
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

  open FlatHots m ρ op f s env p using (scanned; σ₁; σ₃; M; P)
  open OwnComb m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Foot; lane-owned; lane-root; queue-owned; module QueueAt; lane-end; queue-end)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; sub-at; ro-sub; ro-row; ro-at; J≺ro; shown-at)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (LRow; l-shuts; l-end; findJ; Quiet; q-mark; q-skip; q-pin)
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-own-shuts-h; lane-own-done-h; LaneOwn; sub-past)
  open OwnEnd m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (own-under; m-begun; own-src-end; ahead-in)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (module LS; module OS; end-free; pP; met-before; I-M; outer-shown; toM; mq′)
  open KeptComb m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (St)
  open OwnKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Begun; KeptAt; module Queue; KeepIn; outer-kept; p≺σ₁) renaming (T₀ to Tr₀)
  open Binds eh using (BR; BH)
  open LaneFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (begin-shown)
  open BeginRead m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (kq; quiet-own; lt-outer)
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (T₀; Tt; Td; module ReportPast; track-held; Report; Dropped; track-row; IAn)
  open CombReal m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (row-clear)
  open CombBegun m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (off-σ₁)

  -- A BINDER'S LAST REPORT BEFORE THE SCAN'S NEXT ROW holds no route, or
  -- routes of that row's instant (`track-held`).
  track-next : ∀ rx₁ {q′ a rx₂} → Met M (rx₁ ++ (q′ , out a) ∷ rx₂) → ∀ {i r} → LastIn i r rx₁ → proj₂ r ≡ 0 ⊎ proj₁ r ≡ nameOf q′
  track-next rx₁ {q′} {a} mt li =
    track-held rx₁ (run-prefix rx₁ mt) (met-before rx₁ mt) (proj₁ (row-clear mq)) (proj₁ nx) (proj₂ (proj₂ nx)) li
    where
      mq : M q′ (out a)
      mq = proj₁ (run-row mt (∈-++⁺ʳ rx₁ (here refl)))

      nx = run-head (run-tail rx₁ mt)

  -- The last report of a binder, where it reported at all.
  lastJ : ∀ i (rx : List (Pos × Ev (Maybe (Input B)))) {z r} → (z , out (just (inj₂ (i , r)))) ∈ rx → Σ Routes λ r′ → LastIn i r′ rx
  lastJ i (x ∷ rx) m′ with findJ i rx
  ... | inj₁ (_ , _ , m″) = let (r″ , xs , ys , y , eq , nj) = lastJ i rx m″ in r″ , x ∷ xs , ys , y , cong (x ∷_) eq , nj
  ... | inj₂ nj with m′
  ...   | here refl = _ , [] , rx , _ , refl , nj
  ...   | there m″  = ⊥-elim (nj m″)

  unheld : ∀ {b} → b ≡ false → b ≡ true → ⊥
  unheld refl ()

  -- A count of its own name, open, holds that name.
  holds-of : ∀ {n r} → proj₁ r ≡ n → (proj₂ r ≡ 0 → ⊥) → holds n r ≡ true
  holds-of {r = m₀ , zero}  _    nz = ⊥-elim (nz refl)
  holds-of {r = m₀ , suc k} refl _  = holds-suc m₀ k

  open ParkKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Keeping; park-kept; kept-after)

  -- NO LISTED SUBSCRIPTION LIES OVER A ROW UNDER A JOIN OF A HELD ROW
  -- outside the older binder's exemptions: one at or below the older end
  -- is exempt there, and every other is a subscription before the
  -- flatMap's, which is before the end, lying at or past the end.
  free-h : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
         → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
         → Real (HeldRow.g hr ⊕ [ sub e₁ ]) → ∀ {y} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y
         → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y → Nl.¬ Ex cs y
  free-h Js {h} aH hr {e₁} w lt rz {y} (zs , refl) nx ex =
    let (c , ci , iy , rc) = find ex
    in [ (λ cz → [ (λ cg → [ (λ ch → nx (exI-root (sym ryh) (EnvHeld.clear eh ci Js aH (⊑-inside ch , trans (sym ryh) rc))))
                           , (λ hc → ≺-irrefl {c} (≺-≼-≺ {c} {h} {c} (≺-trans {c} {p} {h} (proj₁ (proj₂ fr) ci) ph) (⊑-≼ {h} {c} hc)))
                           ]′ (⊑-cmp c h {g} cg hg))
                 , (λ cZ → past-join ci (subst (Z ⊑_) (sym cZ) (⊑-refl Z))) ]′ (⊑-snoc g cz))
       , past-join ci ]′ (⊑-cmp c Z (inside-⊑ _ _ iy) (zs , refl))
    where
      g : Pos
      g = HeldRow.g hr

      Z : Pos
      Z = g ⊕ [ sub e₁ ]

      hg : h ⊑ g
      hg = ⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr)

      ph : p ≺ h
      ph = subst (_≺ h) (⊕-identityʳ p) (HeldRow.before hr [])

      gh : rootOf g ≡ rootOf h
      gh = let (ks , eq) = hg in trans (cong rootOf eq) (rootOf-ext h ks)

      ryh : rootOf (Z ⊕ zs) ≡ rootOf h
      ryh = trans (rootOf-ext Z zs) (trans (rootOf-ext g [ sub e₁ ]) gh)

      past-join : ∀ {c} → c ∈ cs → Z ⊑ c → ⊥
      past-join {c} ci zc =
        ≺-irrefl {c} (≺-≼-≺ {c} {Z} {c} (≺-trans {c} {g} {Z} (≺-trans {c} {e₁} {g} (≺-≼-≺ {c} {p} {e₁} (proj₁ (proj₂ fr) ci) (world-after⁼ w (real-last g rz))) lt)
                                                (≺-ext g [])) (⊑-≼ {Z} {c} zc))

  -- THE HELD BINDER'S ANNOTATED BEGIN of an instant, past the flatMap's
  -- subscription and wholly before the older end, showing a begin of its
  -- source from which the source's count stays open up to a leaving row
  -- at or above the held row (`HeldRow.owns`).
  record BeginAnn {h} (hr : HeldRow eh p h) (q : Pos) : Set where
    field
      ya   : Pos
      r₀   : Routes
      ann  : Ann (HeldRow.Bk hr) ya (out (r₀ , just (instEmit (mark begin) (nameOf q))))
      yh   : Prior ya h
      pya  : Prior p ya
      yb   : Pos
      rb   : Rl ya yb
      sb   : HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf q)))
      g₀   : Pos
      e    : Ev (IE (HeldRow.X hr))
      g₀g  : g₀ ⊑ HeldRow.g hr
      sg   : HeldRow.Sk hr g₀ e
      kept : ∀ rs₁ rs₂ → Met (HeldRow.Sk hr) ((rs₁ ++ rs₂) ++ [ (g₀ , e) ]) → proj₂ (cnt rs₁) ≡ 0
             → (yb , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥

  -- THE SCAN'S REPORT OF A HELD BINDER'S BEGIN of an instant: the
  -- tracker's row under the binder's begin row, before a row of the
  -- instant and in it.
  record BeginReport {h} (hr : HeldRow eh p h) (q : Pos) : Set where
    field
      ba      : BeginAnn hr q
    ya : Pos
    ya = BeginAnn.ya ba
    J : Pos
    J = Jt (HeldRow.k hr) Tt
    field
      r       : Routes
      row     : M (ya ⊕ [ sub J ]) (out (just (inj₂ (pos (HeldRow.k hr) , r))))
      before  : (ya ⊕ [ sub J ]) ≺ q
      same-in : instantOf (ya ⊕ [ sub J ]) ≡ instantOf q
      early   : ∀ zs {k} → Proper (Ann (EnvHeld.bound eh (HeldRow.k hr))) k end → (Jt (HeldRow.k hr) Td ⊕ zs) ≺ k
    rep : Pos
    rep = ya ⊕ [ sub J ]

  -- A held row that shows a value or the source's end.
  Emit : ∀ {h} → HeldRow eh p h → Set
  Emit hr = Σ (AIE (HeldRow.X hr)) λ a → HeldRow.ag hr ≡ out a × Vis a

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

  -- A held row is an emit, the end, or quiet.
  held-kind : ∀ {h} (hr : HeldRow eh p h) → Emit hr ⊎ HeldRow.ag hr ≡ end ⊎ Quiet (HeldRow.ag hr)
  held-kind hr with HeldRow.ag hr
  ... | out (_ , just (instEmit (value _) _)) = inj₁ (_ , refl , v-value)
  ... | out (_ , just (instEmit (mark _) _))  = inj₂ (inj₂ q-mark)
  ... | out (_ , nothing)                     = inj₁ (_ , refl , v-end)
  ... | end   = inj₂ (inj₁ refl)
  ... | skip  = inj₂ (inj₂ q-skip)
  ... | pin _ = inj₂ (inj₂ q-pin)

  -- THE HELD BINDER'S ANNOTATION BEGINS A LANE ROW'S INSTANT UNDER A JOIN
  -- OF THE HELD ROW past the flatMap's subscription, wholly before the
  -- older end: the source's leaving row the lane row is of (`held-leaf`)
  -- follows a begin of its name before the end (`HeldRow.owns`), which
  -- the annotation shows; the source is flat, so nothing below that begin
  -- reaches the end.
  held-ann : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
           → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
           → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out (just (inj₁ (laneB , x)))) → LRow x
           → Nl.¬ Nl.¬ BeginAnn hr q
  held-ann Js {h} aH hr {e₁} w lt {q} hz rq mq lx κ =
    held-leaf hr w lt hz rq mq lx λ (g₀ , e , gg , sg , lv) →
    HeldRow.owns hr gg sg lv λ (ys , sy , ysg , ysh , pys , cl) →
    src-ann bk sy λ (r , aa) →
    κ (record
      { ya = ys ⊕ [ sub (AnnConn.sb bk) ] ; r₀ = r
      ; ann = subst (λ n → Ann bk (ys ⊕ [ sub (AnnConn.sb bk) ]) (out (r , just (instEmit (mark begin) n)))) (sym (nameOf-rl (g₀q gg))) aa
      ; yh = yh gg sg sy ysg ysh ; pya = λ zs → ≺-≼-≺ {p ⊕ zs} {ys} {ys ⊕ [ sub (AnnConn.sb bk) ]} (pys zs) (⊑-≼ (⊑-snoc⁺ ys))
      ; yb = ys ; rb = [ sub (AnnConn.sb bk) ] , refl
      ; sb = subst (λ n → HeldRow.Sk hr ys (out (instEmit (mark begin) n))) (sym (nameOf-rl (g₀q gg))) sy
      ; g₀ = g₀ ; e = e ; g₀g = gg ; sg = sg ; kept = cl })
    where
      bk = EnvHeld.bound eh (HeldRow.k hr)

      hg : h ⊑ HeldRow.g hr
      hg = ⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr)

      g₀q : ∀ {g₀} → g₀ ⊑ HeldRow.g hr → g₀ ⊑ q
      g₀q {g₀} gg = ⊑-trans {g₀} gg (⊑-trans {HeldRow.g hr} (⊑-snoc⁺ (HeldRow.g hr)) hz)

      -- Past the begin's whole cascade, the end: the begin lies before the
      -- source's leaving row, and the source is flat.
      yh : ∀ {g₀ e ys e′} → g₀ ⊑ HeldRow.g hr → HeldRow.Sk hr g₀ e → HeldRow.Sk hr ys e′ → ys ≺ g₀ → ys ≺ h
         → Prior (ys ⊕ [ sub (AnnConn.sb bk) ]) h
      yh {g₀} {e} {ys} gg sg sy ysg ysh zs =
        subst (_≺ h) (sym (⊕-assoc ys [ sub (AnnConn.sb bk) ] zs))
          (to≺ (ys ⊕ ([ sub (AnnConn.sb bk) ] ++ zs)) h (<ᵖ-apart ys h ([ sub (AnnConn.sb bk) ] ++ zs) (from≺ ys h ysh) noext))
        where
          ext : ys ⊑ g₀ → ⊥
          ext ([] , e″)    = ≺-irrefl {ys} (subst (ys ≺_) (trans e″ (⊕-identityʳ ys)) ysg)
          ext (_ ∷ _ , e″) = InvAt.flat (SrcLaws.IS bk) sy (subst (λ z → HeldRow.Sk hr z e) e″ sg)

          noext : ∀ ks → h ≡ ys ⊕ ks → ⊥
          noext []       eq = ≺-irrefl {ys} (subst (ys ≺_) (trans eq (⊕-identityʳ ys)) ysh)
          noext (l ∷ ls) eq = [ ext , (λ gy → ≺-irrefl {ys} (≺-≼-≺ {ys} {g₀} {ys} ysg (⊑-≼ gy))) ]′
                                (⊑-cmp ys g₀ {HeldRow.g hr} (⊑-trans {ys} (l ∷ ls , eq) hg) gg)

  -- THE HELD BINDER REPORTS ITS BEGIN BEFORE THE END, AND BEFORE A ROW
  -- UNDER A JOIN OF THE HELD ROW: its tracker, read before the begin,
  -- shows it (`begin-shown`).
  held-track : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out (just (inj₁ (laneB , x)))) → LRow x
             → Nl.¬ Nl.¬ BeginReport hr q
  held-track Js {h} aH hr {e₁} w lt {q} hz rq mq lx κ =
    held-ann Js aH hr w lt hz rq mq lx λ A → report A κ
    where
      bk = EnvHeld.bound eh (HeldRow.k hr)

      Jk : Pos
      Jk = Jt (HeldRow.k hr) Tt

      hq : h ⊑ q
      hq = ⊑-trans {h} (⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr)) (⊑-trans {HeldRow.g hr} (⊑-snoc⁺ (HeldRow.g hr)) hz)

      PT : P ⊑ Tt
      PT = ⊑-trans {P} (⊑-trans {P} (⊑-snoc⁺ P) (⊑-snoc⁺ (P ⊕ [ ix 0 ])))
             (⊑-trans {T₀} (⊑-snoc⁺ T₀) (⊑-snoc⁺ (T₀ ⊕ [ ix 0 ])))

      pJ : p ⊑ Jk
      pJ = ⊑-trans {p} pP (⊑-trans {P} PT (jt-⊑ (HeldRow.k hr) Tt))

      qp : instantOf q ≡ instantOf p
      qp = cong instantOf rq

      hp : instantOf h ≡ instantOf p
      hp = let (ks , eq) = hq in trans (sym (inst-⊕ h ks)) (trans (cong instantOf (sym eq)) qp)

      report : BeginAnn hr q → Nl.¬ Nl.¬ BeginReport hr q
      report A κ′ =
        begin-shown (HeldRow.k hr) ab jya mq bq λ row →
        κ′ (record { ba = A ; r = routes-past a₀ ; row = row ; before = bq ; same-in = si
                   ; early = ReportPast.past (record { j = HeldRow.k hr ; idx = refl ; ya = ya ; a = a₀ ; ann = ab ; held = refl
                                                     ; J = Jk ; sits = refl ; spot = refl ; jy = jya }) })
        where
          ya = BeginAnn.ya A
          ab = BeginAnn.ann A
          yh = BeginAnn.yh A
          pya = BeginAnn.pya A

          a₀ : AIE (HeldRow.X hr)
          a₀ = BeginAnn.r₀ A , just (instEmit (mark begin) (nameOf q))

          jya : Jk ≺ ya
          jya = let (zs , eq) = pJ in subst (_≺ ya) (sym eq) (pya zs)

          bq : (ya ⊕ [ sub Jk ]) ≺ q
          bq = ≺-≼-≺ {ya ⊕ [ sub Jk ]} {h} {q} (yh [ sub Jk ]) (⊑-≼ hq)

          py : p ≺ ya
          py = subst (_≺ ya) (⊕-identityʳ p) (pya [])

          si : instantOf (ya ⊕ [ sub Jk ]) ≡ instantOf q
          si = trans (inst-⊕ ya [ sub Jk ]) (trans (sym (between-inst {p} {ya} {h} py (≺→≼ {ya} {h} (subst (_≺ h) (⊕-identityʳ ya) (yh []))) hp)) (sym qp))

  -- THE BINDER'S COUNT STAYS OPEN FROM ITS BEGIN TO A ROW UNDER A JOIN
  -- OF THE HELD ROW: a report of the held binder at or past its report
  -- of its begin, before the row, holds the row's instant: the report's
  -- annotated row lies between the begin's and the held row's, and the
  -- source's count, kept from that begin to its row at or above the held
  -- row (`BeginAnn.kept`), stays open in each (`Holds.ann-held`).
  held-count : ∀ {h} (hr : HeldRow eh p h) → ∀ {e₁ q} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q
             → (B : BeginReport hr q) → Emit hr
             → ∀ {z r} → Report z (pos (HeldRow.k hr)) r → (BeginReport.ya B ⊕ [ sub (BeginReport.J B) ]) ≼ z → z ≺ q
             → proj₂ r ≡ 0 → ⊥
  held-count hr {e₁} {q} hz B (a , ea , va) {z} {r}
             record { j = j′ ; idx = pj ; ya = ya′ ; a = a′ ; ann = an′ ; held = hd ; sits = st ; spot = sp } tz zq r0
    with pos-inj j′ (HeldRow.k hr) pj
  ... | same = proj₂ (holds-at {nameOf q} {r} (subst (λ c → holds (nameOf q) c ≡ true) (sym hd) H)) r0
    where
      bk = EnvHeld.bound eh (HeldRow.k hr)
      BA = BeginReport.ba B
      ya = BeginAnn.ya BA
      Jk = Jt (HeldRow.k hr) Tt
      g = HeldRow.g hr

      ag : Ann bk g (out a)
      ag = subst (Ann bk g) ea (proj₁ (HeldRow.row hr))

      zs : z ≡ ya′ ⊕ [ sub Jk ]
      zs = trans st (cong (λ J′ → ya′ ⊕ [ sub J′ ]) sp)

      gq : g ⊑ q
      gq = ⊑-trans {g} (⊑-snoc⁺ g) hz

      o₁ : ya ≼ ya′
      o₁ with ≼-or-≻ ya ya′
      ... | inj₁ le = le
      ... | inj₂ lt =
        ⊥-elim (≺-irrefl {z} (≺-≼-≺ {z} {ya ⊕ [ sub Jk ]} {z}
          (≺-trans {z} {ya} {ya ⊕ [ sub Jk ]}
            (subst (_≺ ya) (sym zs) (past-sub {ya′} {ya′ ⊕ [ sub Jk ]} {ya} ([ sub Jk ] , refl) (≺→≼ {ya′} {ya} lt)
              (unflat (IAn (HeldRow.k hr)) an′ (BeginAnn.ann BA) lt)))
            (≺-ext ya []))
          tz))

      o₂ : ya′ ≼ g
      o₂ with ≼-or-≻ ya′ g
      ... | inj₁ le = le
      ... | inj₂ lt =
        ⊥-elim (≺-absurd {z} {q} zq (≺-≼-≺ {q} {ya′} {z}
          (past-sub {g} {q} {ya′} gq (≺→≼ {g} {ya′} lt) (unflat (IAn (HeldRow.k hr)) ag an′ lt))
          (subst (ya′ ≼_) (sym zs) (⊑-≼ {ya′} ([ sub Jk ] , refl)))))

      H : holds (nameOf q) (routes-past a′) ≡ true
      H = Holds.ann-held bk (BeginAnn.ann BA) (BeginAnn.rb BA) (BeginAnn.sb BA) an′ o₁ o₂ ag va
            (BeginAnn.g₀g BA) (BeginAnn.sg BA) (BeginAnn.kept BA)

  -- THE BINDER'S COUNT STAYS OPEN UP TO ITS REPORT OF ITS SOURCE'S END:
  -- a report of the held binder at or past its report of its begin,
  -- before a row under a join of its end, holds a route.  Its annotated
  -- row lies at or before the `nothing` row (`ann-last`), which the
  -- source's count, kept from the begin to its end, holds as an emit
  -- (`Holds.ann-held`); the end's source row is the begin's kept one,
  -- the source being flat.
  end-count : ∀ {h} (hr : HeldRow eh p h) → ∀ {e₁ q} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q
            → (B : BeginReport hr q) → HeldRow.ag hr ≡ end
            → ∀ {z r} → Report z (pos (HeldRow.k hr)) r → (BeginReport.ya B ⊕ [ sub (BeginReport.J B) ]) ≼ z → z ≺ q
            → proj₂ r ≡ 0 → ⊥
  end-count hr {e₁} {q} hz B ee {z} {r}
            record { j = j′ ; idx = pj ; ya = ya′ ; a = a′ ; ann = an′ ; held = hd ; sits = st ; spot = sp } tz zq r0
    with pos-inj j′ (HeldRow.k hr) pj
  ... | same = src-ann-end bk se λ (rn , an , _) →
      proj₂ (holds-at {nameOf q} {r} (subst (λ c → holds (nameOf q) c ≡ true) (sym hd) (H rn an))) r0
    where
      bk = EnvHeld.bound eh (HeldRow.k hr)
      BA = BeginReport.ba B
      ya = BeginAnn.ya BA
      Jk = Jt (HeldRow.k hr) Tt
      g = HeldRow.g hr

      ae : Σ Pos λ w → Rl g w × Src bk w end
      ae = ann-end bk (subst (Ann bk g) ee (proj₁ (HeldRow.row hr)))

      w : Pos
      w = proj₁ ae

      se : Src bk w end
      se = proj₂ (proj₂ ae)

      yn : Pos
      yn = ((w ⊕ [ sub (AnnConn.sb bk) ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

      g₀w : BeginAnn.g₀ BA ≡ w
      g₀w with ⊑-cmp (BeginAnn.g₀ BA) w {g} (BeginAnn.g₀g BA) (proj₁ (proj₂ ae))
      ... | inj₁ ([] , e″)    = sym (trans e″ (⊕-identityʳ (BeginAnn.g₀ BA)))
      ... | inj₁ (_ ∷ _ , e″) = ⊥-elim (InvAt.flat (SrcLaws.IS bk) (BeginAnn.sg BA) (subst (λ v → Src bk v end) e″ se))
      ... | inj₂ ([] , e″)    = trans e″ (⊕-identityʳ w)
      ... | inj₂ (_ ∷ _ , e″) = ⊥-elim (InvAt.flat (SrcLaws.IS bk) se (subst (λ v → Src bk v (BeginAnn.e BA)) e″ (BeginAnn.sg BA)))

      rn-w : Rl yn w
      rn-w = Rl-trans {yn} ([ ix 0 ] , refl) (Rl-trans ([ ix 1 ] , refl) ([ sub (AnnConn.sb bk) ] , refl))

      zs : z ≡ ya′ ⊕ [ sub Jk ]
      zs = trans st (cong (λ J′ → ya′ ⊕ [ sub J′ ]) sp)

      o₁ : ya ≼ ya′
      o₁ with ≼-or-≻ ya ya′
      ... | inj₁ le = le
      ... | inj₂ lt =
        ⊥-elim (≺-irrefl {z} (≺-≼-≺ {z} {ya ⊕ [ sub Jk ]} {z}
          (≺-trans {z} {ya} {ya ⊕ [ sub Jk ]}
            (subst (_≺ ya) (sym zs) (past-sub {ya′} {ya′ ⊕ [ sub Jk ]} {ya} ([ sub Jk ] , refl) (≺→≼ {ya′} {ya} lt)
              (unflat (IAn (HeldRow.k hr)) an′ (BeginAnn.ann BA) lt)))
            (≺-ext ya []))
          tz))

      o₂ : ∀ {rn} → Ann bk yn (out (rn , nothing)) → ya′ ≼ yn
      o₂ an with ≼-or-≻ ya′ yn
      ... | inj₁ le = le
      ... | inj₂ lt = ⊥-elim (ann-last bk an an′ lt)

      H : ∀ rn → Ann bk yn (out (rn , nothing)) → holds (nameOf q) (routes-past a′) ≡ true
      H rn an = Holds.ann-held bk (BeginAnn.ann BA) (BeginAnn.rb BA) (BeginAnn.sb BA) an′ o₁ (o₂ an) an v-end
                  (subst (Rl yn) (sym g₀w) rn-w) (BeginAnn.sg BA) (BeginAnn.kept BA)

  -- THE HELD BINDER IS NOT DROPPED BEFORE A ROW UNDER A JOIN OF AN EMIT
  -- OF IT: the drops read the binder before its end, past its begin's
  -- report (`BeginReport.early`), so every emit of it, and its cascade,
  -- comes first.
  held-undropped : ∀ {h} (hr : HeldRow eh p h)
                 → ∀ {e₁ q} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → BeginReport hr q → Emit hr
                 → ∀ {z} → Dropped z (pos (HeldRow.k hr)) → z ≺ q → ⊥
  held-undropped hr {e₁} {q} hz B (a , ea , _) {z} (_ , j′ , pj , under , _) zq with pos-inj j′ (HeldRow.k hr) pj
  ... | same =
    let (zs , eq) = ⊑-trans {HeldRow.g hr} (⊑-snoc⁺ (HeldRow.g hr)) hz
    in ≺-absurd {z} {q} zq
         (subst (_≺ z) (sym eq) (under (BeginReport.early B) (subst (Proper (Ann (EnvHeld.bound eh (HeldRow.k hr))) (HeldRow.g hr)) ea (HeldRow.row hr)) zs))

  -- THE BINDER'S LAST REPORT IN A CUT PAST ITS REPORT OF ITS BEGIN,
  -- AHEAD OF A ROW: at or past the begin's report, before the row, the
  -- tracker's report or a drop (`track-row`).
  last-report : ∀ {h} (hr : HeldRow eh p h) {q} (B : BeginReport hr q)
              → ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → (Σ _ λ e → (BeginReport.ya B ⊕ [ sub (BeginReport.J B) ] , e) ∈ rx₀)
              → ∀ {e₀} → (q , e₀) ∈ rest → ∀ {r} → LastIn (pos (HeldRow.k hr)) r rx₀
              → Σ Pos λ z → (z , out (just (inj₂ (pos (HeldRow.k hr) , r)))) ∈ rx₀
                × (BeginReport.ya B ⊕ [ sub (BeginReport.J B) ]) ≼ z × z ≺ q
                × (Report z (pos (HeldRow.k hr)) r ⊎ (proj₂ r ≡ 0 × Dropped z (pos (HeldRow.k hr))))
  last-report hr {q} B rx₀ {rest} mx (e , ti) {e₀} qi {r} (xs , ys , z , eq , nj) = z , zi , tz , zq , track-row mz
    where
      t : Pos
      t = BeginReport.ya B ⊕ [ sub (BeginReport.J B) ]

      zi : (z , out (just (inj₂ (pos (HeldRow.k hr) , r)))) ∈ rx₀
      zi = subst ((z , out (just (inj₂ (pos (HeldRow.k hr) , r)))) ∈_) (sym eq) (∈-++⁺ʳ xs (here refl))

      split = ∈-∃++ qi

      mx′ : Met M ((rx₀ ++ proj₁ split) ++ (q , e₀) ∷ proj₁ (proj₂ split))
      mx′ = subst (Met M) (trans (cong (rx₀ ++_) (proj₂ (proj₂ split))) (sym (++-assoc rx₀ (proj₁ split) _))) mx

      zq : z ≺ q
      zq = met-before (rx₀ ++ proj₁ split) mx′ (∈-++⁺ˡ zi)

      mz : M z (out (just (inj₂ (pos (HeldRow.k hr) , r))))
      mz = proj₁ (run-row mx (∈-++⁺ˡ zi))

      et : e ≡ out (just (inj₂ (pos (HeldRow.k hr) , BeginReport.r B)))
      et = InvAt.func I-M (proj₁ (run-row mx (∈-++⁺ˡ ti))) (BeginReport.row B)

      mxs : Met M (xs ++ (z , out (just (inj₂ (pos (HeldRow.k hr) , r)))) ∷ ys ++ rest)
      mxs = subst (Met M) (trans (cong (_++ rest) eq) (++-assoc xs _ rest)) mx

      tz : t ≼ z
      tz with ∈-++⁻ xs (subst ((t , e) ∈_) eq ti)
      ... | inj₁ i         = ≺→≼ {t} {z} (met-before xs mxs i)
      ... | inj₂ (here eq′) = subst (t ≼_) (cong proj₁ eq′) (≼-refl {t})
      ... | inj₂ (there i) = ⊥-elim (nj (subst (λ v → (t , v) ∈ ys) et i))

  -- UNDER AN EMIT, THAT REPORT HOLDS SOME ROUTE: a report (`held-count`)
  -- or a drop (`held-undropped`).
  report-open : ∀ {h} (hr : HeldRow eh p h) → ∀ {e₁ q} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → (B : BeginReport hr q) → Emit hr
              → ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → (Σ _ λ e → (BeginReport.ya B ⊕ [ sub (BeginReport.J B) ] , e) ∈ rx₀)
              → ∀ {e₀} → (q , e₀) ∈ rest → ∀ {r} → LastIn (pos (HeldRow.k hr)) r rx₀ → proj₂ r ≡ 0 → ⊥
  report-open hr hz B ao rx₀ mx ti qi li r0 with last-report hr B rx₀ mx ti qi li
  ... | _ , _ , tz , zq , inj₁ R       = held-count hr hz B ao R tz zq r0
  ... | _ , _ , _ , zq , inj₂ (_ , D) = held-undropped hr hz B ao D zq

  -- THE BINDER'S LAST REPORT BEFORE A ROW, PAST ITS REPORT OF ITS BEGIN,
  -- HOLDING SOME ROUTE, HOLDS THE ROW'S INSTANT: it names the scan's next
  -- row past it (`track-next`), which lies between the begin's report and
  -- the row, in their instant (`last-holds`).
  open-holds : ∀ {h} (hr : HeldRow eh p h) {q x} → M q (out x) → (B : BeginReport hr q)
             → ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → (Σ _ λ e → (BeginReport.ya B ⊕ [ sub (BeginReport.J B) ] , e) ∈ rx₀)
             → ∀ {e₀} → (q , e₀) ∈ rest → (∀ {r} → LastIn (pos (HeldRow.k hr)) r rx₀ → proj₂ r ≡ 0 → ⊥)
             → anyHolds (nameOf q) (Flat.live (St rx₀)) ≡ true
  open-holds hr {q} mq B rx₀ {rest} mx (e , ti) {e₀} qi ro = last-holds op rx₀ no-end (holds-of (next rest mx qi) nz) li
    where
      t : Pos
      t = BeginReport.ya B ⊕ [ sub (BeginReport.J B) ]

      et : e ≡ out (just (inj₂ (pos (HeldRow.k hr) , BeginReport.r B)))
      et = InvAt.func I-M (proj₁ (run-row mx (∈-++⁺ˡ ti))) (BeginReport.row B)

      found : Σ Routes λ r′ → LastIn (pos (HeldRow.k hr)) r′ rx₀
      found = lastJ (pos (HeldRow.k hr)) rx₀ (subst (λ e′ → (t , e′) ∈ rx₀) et ti)

      r′ : Routes
      r′ = proj₁ found

      li : LastIn (pos (HeldRow.k hr)) r′ rx₀
      li = proj₂ found

      nz : proj₂ r′ ≡ 0 → ⊥
      nz = ro li

      oe : ∀ {X : Set} {a : X} → out a ≡ end → ⊥
      oe ()

      no-end : ∀ {c} → (c , end) ∈ rx₀ → ⊥
      no-end ci = let (u , v , eq) = ∈-∃++ qi in
        end-free (rx₀ ++ u) (subst (Met M) (trans (cong (rx₀ ++_) eq) (sym (++-assoc rx₀ u _))) mx) (∈-++⁺ˡ ci)

      later : ∀ {q′ x′} rest′ → Met M (rx₀ ++ (q′ , x′) ∷ rest′) → ∀ {e₂} → (q , e₂) ∈ rest′ → q′ ≺ q
      later {q′} {x′} rest′ mx′ qi′ = let (u , v , eq) = ∈-∃++ qi′ in
        met-before (rx₀ ++ (q′ , x′) ∷ u)
          (subst (Met M) (trans (cong (λ z → rx₀ ++ (q′ , x′) ∷ z) eq) (sym (++-assoc rx₀ ((q′ , x′) ∷ u) _))) mx′)
          (∈-++⁺ʳ rx₀ (here refl))

      fin : ∀ {q′ a′} rest′ → Met M (rx₀ ++ (q′ , out a′) ∷ rest′) → q′ ≼ q → proj₁ r′ ≡ nameOf q
      fin {q′} rest′ mx′ qq =
        [ (λ z → ⊥-elim (nz z)) , (λ eq → trans eq (cong (λ I → nm (I ∙ [])) (trans (sym bi) (BeginReport.same-in B)))) ]′
          (track-next rx₀ mx′ li)
        where
          bi : instantOf t ≡ instantOf q′
          bi = between-inst {t} {q′} {q} (met-before rx₀ mx′ ti) qq (sym (BeginReport.same-in B))

      next : ∀ rest′ → Met M (rx₀ ++ rest′) → ∀ {e₂} → (q , e₂) ∈ rest′ → proj₁ r′ ≡ nameOf q
      next ((q′ , out a′) ∷ rest′) mx′ (here refl)  = fin rest′ mx′ (⊑-≼ (⊑-refl q))
      next ((q′ , out a′) ∷ rest′) mx′ (there qi′)  = fin rest′ mx′ (≺→≼ {q′} {q} (later rest′ mx′ qi′))
      next ((q′ , end) ∷ rest′) mx′ (here refl)     = ⊥-elim (oe (InvAt.func I-M mq (proj₁ (run-row mx′ (∈-++⁺ʳ rx₀ (here refl))))))
      next ((q′ , end) ∷ (q″ , e″) ∷ v) mx′ (there _) =
        ⊥-elim (end-free (rx₀ ++ [ (q′ , end) ]) (subst (Met M) (sym (++-assoc rx₀ [ (q′ , end) ] ((q″ , e″) ∷ v))) mx′) (∈-++⁺ʳ rx₀ (here refl)))
      next ((q′ , end) ∷ []) mx′ (there ())
      next ((q′ , skip) ∷ rest′) mx′ _  = ⊥-elim (proj₂ (run-row mx′ (∈-++⁺ʳ rx₀ (here refl))))
      next ((q′ , pin _) ∷ rest′) mx′ _ = ⊥-elim (proj₂ (run-row mx′ (∈-++⁺ʳ rx₀ (here refl))))

  -- THE BINDER'S REPORT OF ITS BEGIN, UNDER AN EMIT, HOLDS THE INSTANT UP
  -- TO A ROW UNDER A JOIN OF THE HELD ROW (`open-holds`, `report-open`).
  held-holds : ∀ {h} (hr : HeldRow eh p h) → ∀ {e₁ q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → M q (out x)
             → (B : BeginReport hr q) → Emit hr → Keeping (BeginReport.ya B ⊕ [ sub (BeginReport.J B) ]) q
  held-holds hr hz mq B ao rx₀ mx ti qi at _ af _ =
    unheld af (subst (λ n → anyHolds n (Flat.live (St rx₀)) ≡ true) (sym at)
      (open-holds hr mq B rx₀ mx ti qi (report-open hr hz B ao rx₀ mx ti qi)))

  -- THE HELD END'S DROP LIES PAST IT: the drops read the binder before
  -- its end, past its begin's report (`BeginReport.early`), so under it.
  drop-past : ∀ {h} (hr : HeldRow eh p h) {q} → BeginReport hr q → HeldRow.ag hr ≡ end
            → ∀ {z} → Dropped z (pos (HeldRow.k hr)) → HeldRow.g hr ≺ z
  drop-past hr B ee (_ , j′ , pj , _ , under , _) with pos-inj j′ (HeldRow.k hr) pj
  ... | same with under (BeginReport.early B)
  ...   | w , yE , (aE , _) , refl =
    ≼-≺-≺ {HeldRow.g hr} {yE} (proj₂ (HeldRow.row hr) aE) (≺-ext yE (ix 1 ∷ ix 0 ∷ []))

  -- A CUT PAST THE BINDER'S REPORT OF ITS BEGIN, AHEAD OF A ROW UNDER A
  -- JOIN OF ITS END, FINDING NO CONNECT HOLDING THE INSTANT, FOLLOWS ITS
  -- DROP: its last report there holds a route (`end-count`), or is the
  -- drop, past the end (`drop-past`).
  end-reported : ∀ {h} (hr : HeldRow eh p h) → ∀ {e₁ q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → M q (out x)
               → (B : BeginReport hr q) → HeldRow.ag hr ≡ end
               → ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → (Σ _ λ e → (BeginReport.ya B ⊕ [ sub (BeginReport.J B) ] , e) ∈ rx₀)
               → ∀ {e₀} → (q , e₀) ∈ rest → Flat.at (St rx₀) ≡ nameOf q
               → anyHolds (Flat.at (St rx₀)) (Flat.live (St rx₀)) ≡ false
               → Nl.¬ Nl.¬ Σ Pos λ z → Σ _ (λ e → (z , e) ∈ rx₀) × HeldRow.g hr ≺ z
  end-reported hr {q = q} hz mq B ee rx₀ mx ti qi at af κ =
    unheld af (subst (λ n → anyHolds n (Flat.live (St rx₀)) ≡ true) (sym at)
      (open-holds hr mq B rx₀ mx ti qi λ li r0 → open-end (last-report hr B rx₀ mx ti qi li) r0))
    where
      open-end : ∀ {r} → Σ Pos (λ z → (z , out (just (inj₂ (pos (HeldRow.k hr) , r)))) ∈ rx₀
                   × (BeginReport.ya B ⊕ [ sub (BeginReport.J B) ]) ≼ z × z ≺ q
                   × (Report z (pos (HeldRow.k hr)) r ⊎ (proj₂ r ≡ 0 × Dropped z (pos (HeldRow.k hr)))))
               → proj₂ r ≡ 0 → ⊥
      open-end (_ , _ , tz , zq , inj₁ R)        r0 = end-count hr hz B ee R tz zq r0
      open-end (z , zi , _ , _ , inj₂ (_ , D)) _  = κ (z , (_ , zi) , drop-past hr B ee D)

  -- WHERE A ROW'S BEGIN LIES AGAINST THE BINDER'S REPORT OF ITS BEGIN: a
  -- branch's begin of the row's instant before the row and the older end,
  -- counted up to a row of the instant before the row, which lies at or
  -- past the report or is held up to it.
  Origin : ∀ {h} (hr : HeldRow eh p h) (q : Pos) → BeginReport hr q → Set
  Origin {h} hr q B = Σ Pos λ qb → Σ Branch λ br → M qb (out (just (inj₁ (br , instEmit (mark begin) (nameOf q)))))
    × qb ≺ q × qb ≺ h
    × Σ Pos λ t → Σ _ λ xt → M t (out xt) × t ≺ q × nameOf t ≡ nameOf q × KeptAt qb t
      × (BeginReport.rep B ≼ t ⊎ Keeping t (BeginReport.rep B))

  -- A row of the scan at or before a row a cut holds, the cut holds too.
  catch-in : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {u t x} → M u (out x) → u ≼ t → (Σ _ λ e → (t , e) ∈ rx₀) → Σ _ λ e → (u , e) ∈ rx₀
  catch-in rx₀ {rest} mx {u} {t} mu ut (e , ti) =
    ≼-split {u} {t} ut |>′ [ (λ lt → go lt (∈-∃++ ti)) , (λ ut≡ → e , subst (λ z → (z , e) ∈ rx₀) (sym ut≡) ti) ]′
    where
      go : u ≺ t → Σ _ (λ a → Σ _ λ b → rx₀ ≡ a ++ [ (t , e) ] ++ b) → Σ _ λ e′ → (u , e′) ∈ rx₀
      go lt (a , b , eq) =
        run-catch a (subst (Met M) (++-assoc a ((t , e) ∷ b) rest) (subst (λ z → Met M (z ++ rest)) eq mx)) mu tt tt lt |>′ λ (w₁ , w₂ , e″ , eq′) →
        e″ , subst ((u , e″) ∈_) (sym eq) (∈-++⁺ˡ (subst ((u , e″) ∈_) (sym eq′) (∈-++⁺ʳ w₁ (here refl))))

  -- KEPT FROM THE BINDER'S REPORT TO A ROW, A CUT IS KEPT TO IT FROM A ROW
  -- at or past the report, holding the report too (`catch-in`), or from
  -- one held up to the report: ahead of the report, by that hold; past
  -- it, by the report's.
  keep-to : ∀ {h} {hr : HeldRow eh p h} {q} (B : BeginReport hr q) {t} → (BeginReport.rep B ≼ t ⊎ Keeping t (BeginReport.rep B))
          → Keeping (BeginReport.rep B) q → Keeping t q
  keep-to B (inj₁ rt) kR rx₀ mx ti qi at sp af t0 = kR rx₀ mx (catch-in rx₀ mx (BeginReport.row B) rt ti) qi at sp af t0
  keep-to {q = q} B (inj₂ kt) kR rx₀ {rest} mx ti {e₀} qi at sp af t0 = go (∈-∃++ qi)
    where
      side : ∀ {r₁ r₂ e″} → rest ≡ r₁ ++ [ (q , e₀) ] ++ r₂ → ((BeginReport.rep B , e″) ∈ rx₀) ⊎ ((BeginReport.rep B , e″) ∈ r₁) → ⊥
      side eq (inj₁ i) = kR rx₀ mx (_ , i) qi at sp af t0
      side {e″ = e″} eq (inj₂ i) =
        kt rx₀ mx ti (subst ((BeginReport.rep B , e″) ∈_) (sym eq) (∈-++⁺ˡ i)) (trans at (sym (cong (λ I → nm (I ∙ [])) (BeginReport.same-in B)))) sp af t0
      go : Σ _ (λ r₁ → Σ _ λ r₂ → rest ≡ r₁ ++ [ (q , e₀) ] ++ r₂) → ⊥
      go (r₁ , r₂ , eq) =
        run-catch (rx₀ ++ r₁) (subst (Met M) (sym (++-assoc rx₀ r₁ ((q , e₀) ∷ r₂))) (subst (λ z → Met M (rx₀ ++ z)) eq mx)) (BeginReport.row B) tt tt (BeginReport.before B)
          |>′ λ (w₁ , w₂ , e″ , eq′) → side eq (∈-++⁻ rx₀ (subst ((BeginReport.rep B , e″) ∈_) (sym eq′) (∈-++⁺ʳ w₁ (here refl))))

  -- PAST THE HELD END'S DROP: a cut holding a row past the held end,
  -- ahead of a row, the scan at the row's instant and unspent, counts a
  -- route.
  AfterDrop : ∀ {h} → HeldRow eh p h → Pos → Set
  AfterDrop hr q = ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {z e} → (z , e) ∈ rx₀ → HeldRow.g hr ≺ z → ∀ {e₀} → (q , e₀) ∈ rest
                 → Flat.at (St rx₀) ≡ nameOf q → Flat.spent (St rx₀) ≡ false → tot (St rx₀) ≡ 0 → ⊥

  -- A begin before the held end, kept up to a row, lies in every cut
  -- holding a row past the end (`ahead-in`).
  after-begun : ∀ {h} (hr : HeldRow eh p h) {q} → Begun (HeldRow.g hr) q → AfterDrop hr q
  after-begun hr (qb , _ , mb , _ , qbg , kq) rx₀ mx {z} zi gz qi at sp t0 =
    kq rx₀ mx (ahead-in rx₀ mx mb zi (≺-trans {qb} {HeldRow.g hr} {z} qbg gz)) qi at sp t0

  -- The held row, an end, is its binder's end.
  ag-end : ∀ {h} (hr : HeldRow eh p h) → HeldRow.ag hr ≡ end → Ann (EnvHeld.bound eh (HeldRow.k hr)) (HeldRow.g hr) end
  ag-end hr ee = subst (Ann (EnvHeld.bound eh (HeldRow.k hr)) (HeldRow.g hr)) ee (proj₁ (HeldRow.row hr))

  postulate
    -- A ROW UNDER A JOIN OF THE HELD END, IN THE INSTANT ITS BINDER IS
    -- EXEMPT FOR, IS COUNTED PAST THE END'S DROP.
    end-exempt : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
               → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
               → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out (just (inj₁ (laneB , x)))) → LRow x
               → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → ExI (BEx (EnvHeld.bound eh (HeldRow.k hr))) q → HeldRow.ag hr ≡ end
               → AfterDrop hr q

  -- A LANE ROW UNDER A JOIN OF A HELD BINDER'S END FOLLOWS A BEGIN OF ITS
  -- INSTANT, kept up to it, before the older end: the binder holds the
  -- instant from its report of the begin to its drop (`end-reported`),
  -- and past the drop the row's lane counts the begin it keeps before
  -- the held end (`after-begun`), as a lane row under a binder's end
  -- does (`OwnComb.lane-end`).
  held-end-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
                 → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                 → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out (just (inj₁ (laneB , x)))) → LRow x
                 → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → HeldRow.ag hr ≡ end
                 → ((B : BeginReport hr q) → Nl.¬ Nl.¬ Origin hr q B)
                 → (Nl.¬ ExI (BEx (EnvHeld.bound eh (HeldRow.k hr))) q → Nl.¬ Nl.¬ Begun (HeldRow.g hr) q)
                 → Nl.¬ Nl.¬ Begun h q
  held-end-begun Js aH hr w lt {q} hz rq mq lx nx ee og el κ =
    held-track Js aH hr w lt hz rq mq lx λ B →
    og B λ (qb , br , mb , qbq , qbh , t , _ , mt , tq , nt , kt , rt) →
    ¬¬-excluded-middle {A = ExI (BEx (EnvHeld.bound eh (HeldRow.k hr))) q} λ d →
    after d λ ad →
    κ ( qb , br , mb , qbq , qbh
      , park-kept mb mt tq nt kt
          (keep-to B rt λ rx₀ mx ti qi at sp af t0 →
             end-reported hr hz mq B ee rx₀ mx ti qi at af λ (_ , (_ , zi) , gz) →
             ad rx₀ mx zi gz qi at sp t0) )
    where
      after : Nl.Dec (ExI (BEx (EnvHeld.bound eh (HeldRow.k hr))) q) → Nl.¬ Nl.¬ AfterDrop hr q
      after (Nl.yes ex) k = k (end-exempt Js aH hr w lt hz rq mq lx nx ex ee)
      after (Nl.no ne)  k = el ne λ bg → k (after-begun hr bg)

  -- A ROW UNDER A JOIN OF A HELD ROW, in the flatMap's own instant, WITH
  -- A BEGIN PLACED AGAINST THE BINDER'S REPORT, FOLLOWS IT: under an emit,
  -- one past the report keeps it vacuously, one kept up to it is kept
  -- past it, the binder holding the instant; under the end, as the end
  -- does (`held-end-begun`); under a quiet row there is none.
  held-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out (just (inj₁ (laneB , x)))) → LRow x
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → ((B : BeginReport hr q) → Nl.¬ Nl.¬ Origin hr q B)
             → (HeldRow.ag hr ≡ end → Nl.¬ ExI (BEx (EnvHeld.bound eh (HeldRow.k hr))) q → Nl.¬ Nl.¬ Begun (HeldRow.g hr) q)
             → Nl.¬ Nl.¬ Begun h q
  held-begun Js aH hr w lt hz rq mq lx nx og el κ =
    [ (λ ao →
        held-track Js aH hr w lt hz rq mq lx λ B →
        og B λ (qb , br , mb , qbq , qbh , t , _ , mt , tq , nt , kt , rt) →
        κ ( qb , br , mb , qbq , qbh , park-kept mb mt tq nt kt (keep-to B rt (held-holds hr hz mq B ao)) ))
    , [ (λ ee → held-end-begun Js aH hr w lt hz rq mq lx nx ee og (el ee) κ)
      , held-quiet-lane hr w lt hz rq mq lx ]′ ]′ (held-kind hr)

  -- The trigger's begin of a row's instant before the older end, counted
  -- up to the row.
  OuterEarly : Pos → Pos → Ev (IE A) → Set
  OuterEarly h r e = Σ Pos λ yb → Tr₀ yb (out (instEmit (mark begin) (nameOf r))) × yb ≺ r × yb ≺ h × KeepIn Tr₀ yb r e

  postulate
    -- A LANE SUBSCRIBED OFF A JOIN OF A HELD ROW, NOT BEFORE THE ROW'S
    -- BEGINS, HANGS FROM A VALUE WHOSE INSTANT THE TRIGGER BEGAN BEFORE THE
    -- OLDER END, counted up to the value.
    --
    -- SUSPECTED FALSE. The flatMap's outer reads a binder `B` in scope.
    -- `B` begins the instant before the flatMap's subscription, and shows
    -- no other row of the instant until a value past the end (a concat
    -- after a reader of the end's binder). The outer joins at that value,
    -- past the end, and the lane the value subscribes reads the held
    -- binder's end. So the trigger begins the instant past the end, and the
    -- flatMap sends no begin of it before the end. The enclosing flatMap
    -- keeps the batch by parking on `B` (`anyHolds`), so the instant is
    -- held without a begin. No `OwnH` begin before the end either.
    --
    -- A binder in scope holding the instant does not lift through a
    -- connect when the binder is the connect's own source: `Own` of the
    -- connect is stated over the older binders alone, and the scan of a
    -- flatMap enclosing the connect watches no route of that source. So
    -- the alternative must hold past the drop of the end's binder for a
    -- binder the enclosing scan watches, or the enclosing scan drops the
    -- instant before the row (`LaneGone.end-joined`, whose `Dry` carries
    -- `Dropped`).
    lane-outer-early : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
                     → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                     → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
                     → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
                     → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                     → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ EarlyFor hr (sub-at xo l)
                     → ∀ {r n} → σ₁ r (out (instEmit (value a) n)) → Q ≡ ro-at r
                     → Nl.¬ Nl.¬ OuterEarly h r (out (instEmit (value a) n))

    -- A LANE QUEUED AT ANOTHER LANE'S END UNDER A JOIN OF A HELD ROW, ITS
    -- CHAIN'S BASE NOT SUBSCRIBED BEFORE THE ROW'S BEGINS, HANGS FROM A
    -- VALUE WHOSE INSTANT THE TRIGGER BEGAN BEFORE THE OLDER END, as a lane
    -- does (`lane-outer-early`).
    queue-outer-early : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
                      → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                      → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
                      → σ₃ y (out x) → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
                      → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
                      → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
                      → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁
                      → Nl.¬ EarlyFor hr (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns))
                      → ∀ {r n} → σ₁ r (out (instEmit (value a′) n)) → Q ≡ ro-at r
                      → Nl.¬ Nl.¬ OuterEarly h r (out (instEmit (value a′) n))

    -- A LANE'S VALUE AHEAD OF THE HELD BINDER'S REPORT OF ITS BEGIN, the
    -- lane subscribed off a join of the held row not before the row's
    -- begins, IS HELD UP TO THE REPORT: a begin of the binder's source
    -- precedes the lane's subscription.
    lane-value-held : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
                    → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                    → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
                    → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
                    → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                    → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ EarlyFor hr (sub-at xo l)
                    → (B : BeginReport hr (y₀ ⊕ [ sub LS.J ])) → ∀ {r n} → σ₁ r (out (instEmit (value a) n)) → Q ≡ ro-at r
                    → (r ⊕ [ sub OS.J ]) ≺ BeginReport.rep B → Keeping (r ⊕ [ sub OS.J ]) (BeginReport.rep B)

    -- A QUEUED LANE'S VALUE AHEAD OF THE HELD BINDER'S REPORT OF ITS BEGIN
    -- IS HELD UP TO THE REPORT, as a lane's is (`lane-value-held`).
    queue-value-held : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
                     → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                     → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
                     → σ₃ y (out x) → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
                     → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
                     → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
                     → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁
                     → Nl.¬ EarlyFor hr (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns))
                     → (B : BeginReport hr (y ⊕ [ sub LS.J ])) → ∀ {r n} → σ₁ r (out (instEmit (value a′) n)) → Q ≡ ro-at r
                     → (r ⊕ [ sub OS.J ]) ≺ BeginReport.rep B → Keeping (r ⊕ [ sub OS.J ]) (BeginReport.rep B)

  -- A LANE ROW'S VALUE, ITS INSTANT BEGUN BY THE TRIGGER BEFORE THE OLDER
  -- END, SEATS THE OUTER'S BEGIN BEFORE THE END, kept to the value's row,
  -- which lies before the lane row in its instant: the source shows both
  -- (`outer-shown`), the value preceding the lane's subscription
  -- (`ro-sub`) and its rows (`sub-past`).
  outer-seat : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end
             → ∀ {Q a y x} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out x)) → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
             → rootOf y ≡ rootOf p → ∀ {r n} → σ₁ r (out (instEmit (value a) n)) → Q ≡ ro-at r
             → ∀ {yb} → Tr₀ yb (out (instEmit (mark begin) (nameOf r))) → yb ≺ r → yb ≺ h → KeepIn Tr₀ yb r (out (instEmit (value a) n))
             → Nl.¬ Nl.¬ (M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf (y ⊕ [ sub LS.J ]))))))
                 × (yb ⊕ [ sub OS.J ]) ≺ h × (yb ⊕ [ sub OS.J ]) ≺ (y ⊕ [ sub LS.J ])
                 × Σ _ λ xv → M (r ⊕ [ sub OS.J ]) (out xv) × (r ⊕ [ sub OS.J ]) ≺ (y ⊕ [ sub LS.J ])
                 × nameOf (r ⊕ [ sub OS.J ]) ≡ nameOf (y ⊕ [ sub LS.J ]) × KeptAt (yb ⊕ [ sub OS.J ]) (r ⊕ [ sub OS.J ]))
  outer-seat Js {h} aH {Q} {y = y} xo l mq ry {r} σr qr {yb} tb ybr ybh kp κ =
    outer-shown σr (mq′ mq) (≺→≼ {v} {q} vq) λ (_ , _ , mo′ , _ , _ , pn′) →
    outer-shown σyb (mq′ mq) (≺→≼ {qb} {q} qbq) λ (_ , _ , mo , _ , _ , pn) →
    let mv = shown-at (toM mo′) (pn′ refl)
        mb = shown-at (toM mo) (pn refl)
    in κ ( subst (λ z → M qb (out (just (inj₁ (outerB , instEmit (mark begin) z))))) (trans (sym (nameOf-rl (⊑-snoc⁺ r))) nv) mb
         , past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {h} ybh) (off-σ₁ σyb Js aH) , qbq
         , _ , mv , vq , nv , outer-kept σr kp mb mv )
    where
      q v qb : Pos
      q = y ⊕ [ sub LS.J ]
      v = r ⊕ [ sub OS.J ]
      qb = yb ⊕ [ sub OS.J ]

      σyb : σ₁ yb (out (instEmit (mark begin) (nameOf r)))
      σyb = tb , λ {c′} ce → ≼-trans {yb} {r} {c′} (≺→≼ {yb} {r} ybr) (proj₂ σr ce)

      vq : v ≺ q
      vq = ≺-trans {v} {Q} {q} (subst (v ≺_) (sym qr) (J≺ro r))
             (≺-trans {Q} {sub-at xo l} {q} (ro-sub xo l) (≺-trans {sub-at xo l} {y} {q} (sub-past xo l) (≺-ext y [])))

      qbq : qb ≺ q
      qbq = ≺-trans {qb} {v} {q} (OS.mono σyb σr ybr) vq

      iq : instantOf q ≡ instantOf p
      iq = cong instantOf (trans (rootOf-ext y [ sub LS.J ]) ry)

      nv : nameOf v ≡ nameOf q
      nv = cong (λ I → nm (I ∙ [])) (trans (sym (between-inst {p} {v} {q} (≺-trans {p} {r} {v} (p≺σ₁ σr) (≺-ext r [])) (≺→≼ {v} {q} vq) iq)) (sym iq))

  -- A LANE ROW HANGING FROM A VALUE WHOSE INSTANT THE TRIGGER BEGAN BEFORE
  -- THE OLDER END HAS ITS BEGIN PLACED AGAINST THE BINDER'S REPORT: the
  -- outer's begin, kept to the value's row (`outer-seat`), which lies at
  -- or past the report, or ahead of it and held up to it.
  origin-of : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
            → ∀ {Q a y x} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out x)) → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
            → rootOf y ≡ rootOf p → (B : BeginReport hr (y ⊕ [ sub LS.J ]))
            → ∀ {r n} → σ₁ r (out (instEmit (value a) n)) → Q ≡ ro-at r
            → Nl.¬ Nl.¬ OuterEarly h r (out (instEmit (value a) n))
            → ((r ⊕ [ sub OS.J ]) ≺ BeginReport.rep B → Keeping (r ⊕ [ sub OS.J ]) (BeginReport.rep B))
            → Nl.¬ Nl.¬ Origin hr (y ⊕ [ sub LS.J ]) B
  origin-of Js aH hr xo l mq ry B {r} σr qr early held κ =
    early λ (yb , tb , ybr , ybh , kp) →
    outer-seat Js aH xo l mq ry σr qr tb ybr ybh kp λ (mb , qbh , qbq , xv , mv , vq , nv , kv) →
    κ ( yb ⊕ [ sub OS.J ] , outerB , mb , qbq , qbh , r ⊕ [ sub OS.J ] , xv , mv , vq , nv , kv
      , [ inj₁ , (λ vR → inj₂ (held vR)) ]′ (≼-or-≻ (BeginReport.rep B) (r ⊕ [ sub OS.J ])) )

  -- A LANE SUBSCRIBED OFF A JOIN OF A HELD ROW, NOT BEFORE THE ROW'S
  -- BEGINS, HAS A BEGIN OF ITS ROW'S INSTANT PLACED AGAINST THE BINDER'S
  -- REPORT: its value's (`origin-of`).
  held-lane-origin : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
                   → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                   → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
                   → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
                   → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                   → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ EarlyFor hr (sub-at xo l)
                   → (B : BeginReport hr (y₀ ⊕ [ sub LS.J ])) → Nl.¬ Nl.¬ Origin hr (y₀ ⊕ [ sub LS.J ]) B
  held-lane-origin Js aH hr w lt xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx ne B =
    ro-row xo |>′ λ (r , n , σr , qr) →
    origin-of Js aH hr xo l mq ry₀ B σr qr
      (lane-outer-early Js aH hr w lt xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx ne σr qr)
      (lane-value-held Js aH hr w lt xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx ne B σr qr)

  -- A LANE QUEUED AT ANOTHER LANE'S END UNDER A JOIN OF A HELD ROW, ITS
  -- CHAIN'S BASE NOT SUBSCRIBED BEFORE THE ROW'S BEGINS, HAS A BEGIN OF
  -- ITS ROW'S INSTANT PLACED AGAINST THE BINDER'S REPORT: its value's
  -- (`origin-of`).
  held-queue-origin : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
                    → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                    → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
                    → σ₃ y (out x) → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
                    → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
                    → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
                    → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁
                    → Nl.¬ EarlyFor hr (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns))
                    → (B : BeginReport hr (y ⊕ [ sub LS.J ])) → Nl.¬ Nl.¬ Origin hr (y ⊕ [ sub LS.J ]) B
  held-queue-origin Js aH hr w lt xo l ns σy hq hz ry mq nx w′ ne B =
    ro-row xo |>′ λ (r , n , σr , qr) →
    origin-of Js aH hr xo l mq ry B σr qr
      (queue-outer-early Js aH hr w lt xo l ns σy hq hz ry mq nx w′ ne σr qr)
      (queue-value-held Js aH hr w lt xo l ns σy hq hz ry mq nx w′ ne B σr qr)

  -- A LANE ROW UNDER A JOIN OF A HELD ROW, ITS LANE SUBSCRIBED OFF THE
  -- JOIN in its world: a lane subscribed before the row's begins owns its
  -- begin before the end as its program does (`lane-own-shuts-h`).
  lane-held : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
            → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
            → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
            → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
            → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
            → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Begun h (y₀ ⊕ [ sub LS.J ])
  lane-held Js {h} aH hr {e₁} w lt {y₀ = y₀} {x} xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx κ =
    ¬¬-excluded-middle {A = EarlyFor hr (sub-at xo l)} λ
      { (Nl.yes ea) → lane-owned Js aH xo rn l nc σy₀ mq (own ea sx) κ
      ; (Nl.no ne)  → held-begun Js aH hr w lt (⊑-trans {HeldRow.g hr ⊕ [ sub e₁ ]} hz₀ (⊑-snoc⁺ y₀))
                        (trans (rootOf-ext y₀ [ sub LS.J ]) ry₀) mq sx nx
                        (held-lane-origin Js aH hr w lt xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx ne)
                        (λ ee nk → lane-end (HeldRow.k hr) (ag-end hr ee) lt xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nk) κ }
    where
      nx₀ : Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y₀
      nx₀ e = nx (exI-ext [ sub LS.J ] e)
      ry-sub : rootOf y₀ ≡ rootOf (sub-at xo l)
      ry-sub = lane-root xo l σy₀ ry₀
      own : EarlyFor hr (sub-at xo l) → LRow x → Nl.¬ Nl.¬ LaneOwn xo Js h y₀ (out x)
      own ea (l-shuts sx′) = lane-own-shuts-h xo l Js aH hr ea w′ lt hz₀ ry-sub sx′ l nx₀
      own ea l-end         = lane-own-done-h xo l Js aH hr ea w′ lt hz₀ ry-sub l nx₀

  -- A LANE QUEUED AT ANOTHER LANE'S END UNDER A JOIN OF A HELD ROW: a
  -- chain's base subscribed before the row's begins owns its begin before
  -- the end at its `laneDone` (`lane-own-done-h`).
  queue-held : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
             → σ₃ y (out x) → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
             → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
             → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁ → Nl.¬ Nl.¬ Begun h (y ⊕ [ sub LS.J ])
  queue-held Js aH hr w lt {y = y} xo l ns σy hq hz ry mq sx nx w′ κ =
    ¬¬-excluded-middle {A = EarlyFor hr (sub-at B.x₀ B.ld₀)} λ
      { (Nl.yes ea) → queue-owned Js aH bu (HeldRow.g-hot hr) w lt (free-h Js aH hr w lt) xo l ns σy hq hz ry mq nx
                        (lane-own-done-h B.x₀ B.ld₀ Js aH hr ea w′ lt hz₀ rs B.ld₀
                          (λ e → nx (exI-root (trans rw (sym (trans (rootOf-ext y [ sub LS.J ]) ry))) e))) κ
      ; (Nl.no ne)  → held-begun Js aH hr w lt hz (trans (rootOf-ext y [ sub LS.J ]) ry) mq sx nx
                        (held-queue-origin Js aH hr w lt xo l ns σy hq hz ry mq nx w′ ne)
                        (λ ee nk → queue-end (HeldRow.k hr) (ag-end hr ee) w lt xo l ns σy hq hz ry mq sx nk w′) κ }
    where
      bu : BH (HeldRow.g hr)
      bu = binder Γ BR (HeldRow.k hr) (_ , HeldRow.row hr)
      open QueueAt bu xo l ns hq ry

  -- A held row is a foot of the joins its readers make: the trigger owns
  -- what it leaves under them (`TOH`).
  foot-h : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
         → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr → Foot Js h
  foot-h Js {h} aH hr {e₁} w lt = record
    { u = HeldRow.g hr ; e₁ = e₁ ; u-hot = HeldRow.g-hot hr ; hu = ⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr) ; w = w ; lt = lt
    ; to = TOH Js aH hr w lt ; free = free-h Js aH hr w lt
    ; bh = binder Γ BR (HeldRow.k hr) (_ , HeldRow.row hr)
    ; lane-out = lane-held Js aH hr w lt ; queue-out = queue-held Js aH hr w lt }

  own-comb-h : OwnH eh scanned p
  own-comb-h Js aH hr w lt hy ry lv x nx =
    let F = foot-h Js aH hr w lt in
    own-under Js aH (Foot.hu F) (m-begun Js aH F) (own-src-end Js aH F) hy ry lv x nx
