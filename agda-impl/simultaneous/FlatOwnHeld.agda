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
open import simultaneous.TrackHeld using (module CombTrack)
open import simultaneous.HeldReal using (module CombReal)
open import simultaneous.AnnHolds using (Vis; v-value; v-end; module Holds)
open import simultaneous.Layers using (run-row; to≺; from≺)
open import simultaneous.IdleAt using (module SrcLaws)
open import simultaneous.HeldRead using (module AnnConn; nameOf-rl)
open import simultaneous.HeldBack using (src-ann)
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
open import denotation.Events using (Timeline; fresh; <ᵖ-apart)
open import denotation.EmissionSet using (hot; enter; DenEnv; Ev; out; end; skip; pin; _≺_; _≼_)
open import denotation.Laws.Worlds using (InvAt; Hots; GoodEnv; Ok; Lawful; W⁼; Real; _⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-inside; ⊑-cmp; ⊑-snoc; ⊑-refl; ⊑-≼;
  world-after⁼; real-last; ⊕-identityʳ; inside-⊑; ⊕-assoc)
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-≺-≺; ≺-irrefl; ≺-trans; ≺-ext; ≺→≼; ≼-or-≻)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.SObs using (lone; module Elaborate; laneB)
open import simultaneous.Routed using (Held; Early; Placed; ExI; Ex; exI-ext; exI-root; nameOf)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.CombFirst using (module CombFirst)
open import Relation.Nullary.Decidable.Core using (¬¬-excluded-middle)
open import simultaneous.Readings using (rootOf)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.FlatKeep using (module OwnKeep)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.FlatOwn using (module OwnComb)
open import simultaneous.FlatOwnEnd using (module OwnEnd)
open import simultaneous.TrackShows using (pos)
open import simultaneous.InstEmit using (instEmit; mark; begin; value)
open import simultaneous.FlatBegun using (module CombBegun)
open import simultaneous.HeldBase using (EnvHeld; KeptTo; Fresh; FirstBegun; IH; Ann; Own; OwnH; HeldRow; BEx; binder; module Binds;
  Prior; Leaves; lv-out; lv-end; EarlyFor; Bound; Rows; Binders; Fits; f-skip;
  f-pin; f-begin; f-mark; FitsS; s-skip; s-pin; s-begin; s-mark; Outer; outer-ind; echo-of;
  echo-sort; Off)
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

  open FlatHots m ρ op f s env p using (scanned; σ₁; σ₃; M; P; p₀₀)
  open OwnComb m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Foot; lane-owned; lane-root; queue-owned; module QueueAt; lane-end; queue-end)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; sub-at; ro-row; ro-at; J≺ro; shown-at)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (LRow; l-shuts; l-end; findJ; Quiet; q-mark; q-skip; q-pin)
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-own-shuts-h; lane-own-done-h; LaneOwn; sub-past)
  open OwnEnd m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (own-under; m-begun; own-src-end)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (module LS; module OS; end-free; pP; met-before; I-M; outer-shown; toM; mq′)
  open KeptComb m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (St)
  open OwnKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Began; module Queue; p⊑)
  open Binds eh using (BR; BH)
  open LaneFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (begin-shown)
  open BeginRead m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (kq; quiet-own; lt-outer; sub-late)
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (T₀; Tt; Td; module ReportPast; track-held; Report; Dropped; track-row; IAn)
  open CombReal m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (row-clear)
  open CombBegun m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (off-σ₁)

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

  -- A LANE ROW UNDER A JOIN OF A HELD ROW, THE FLATMAP SUBSCRIBED BEFORE
  -- THE HELD SOURCE'S BEGINS, FOLLOWS A BRANCH'S BEGIN BEFORE THE END:
  -- the row is of a leaving row of the held source (`held-leaf`), which
  -- follows a begin of its name past the flatMap's subscription, kept up
  -- to it (`HeldRow.owns`).
  lane-began : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h) → EarlyFor hr p
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out (just (inj₁ (laneB , x)))) → LRow x
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Began h q
  lane-began Js aH hr ea w lt hz rq mq lx nx κ =
    held-leaf hr w lt hz rq mq lx λ (g₀ , e , gg , sg , lv) →
    HeldRow.owns hr gg sg lv λ (yb , sy , ybg , ybh , py , kt) →
    lane-spawned Js aH hr ea w lt hz rq mq lx nx gg sg lv sy ybg ybh py kt κ

  -- A LANE ROW UNDER A JOIN OF A HELD ROW, OF A LEAVING ROW OF THE HELD
  -- SOURCE WHOSE BEGIN COMES PAST THE FLATMAP'S SUBSCRIPTION, FOLLOWS A
  -- BRANCH'S BEGIN BEFORE THE END.  A lane subscribed before the begin
  -- owns one as its program does; one subscribed past it was spawned in
  -- the instant by the outer, or queued behind a lane that was, and the
  -- outer, subscribed before the begin, passes its own begin of the
  -- instant on.  From that begin to the lane's row the scan never drains:
  -- the outer or a lane stays open, and a cut parks the routes while the
  -- held binder holds the instant, which it does from its source's begin
  -- through the held row.
  postulate
    lane-spawned : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h) → EarlyFor hr p
                 → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                 → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out (just (inj₁ (laneB , x)))) → LRow x
                 → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q
                 → ∀ {g₀ e yb} → g₀ ⊑ HeldRow.g hr → HeldRow.Sk hr g₀ e → Leaves e
                 → HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → yb ≺ h → Prior p yb
                 → KeptTo (HeldRow.Sk hr) yb g₀ e
                 → Nl.¬ Nl.¬ Began h q

  -- A lane's subscription lies past the flatMap's.
  p-sub : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → p ≼ sub-at xo l
  p-sub xo l = ≺→≼ {p} {sub-at xo l} (≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {sub-at xo l} (⊑-≼ p⊑) (sub-late xo l))

  -- A LANE ROW UNDER A JOIN OF A HELD ROW, ITS LANE SUBSCRIBED OFF THE
  -- JOIN in its world: a lane subscribed before the row's begins owns its
  -- begin before the end as its program does (`lane-own-shuts-h`); one
  -- subscribed past them follows the flatMap's (`lane-began`).
  lane-held : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h) → EarlyFor hr p
            → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
            → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
            → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
            → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
            → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])
  lane-held Js {h} aH hr ep′ {e₁} w lt {y₀ = y₀} {x} xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx κ =
    ¬¬-excluded-middle {A = EarlyFor hr (sub-at xo l)} λ
      { (Nl.yes ea) → lane-owned Js aH xo rn l nc σy₀ mq (own ea sx) κ
      ; (Nl.no _)   → lane-began Js aH hr ep′ w lt (⊑-trans {HeldRow.g hr ⊕ [ sub e₁ ]} hz₀ (⊑-snoc⁺ y₀))
                        (trans (rootOf-ext y₀ [ sub LS.J ]) ry₀) mq sx nx κ }
    where
      nx₀ : Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y₀
      nx₀ e = nx (exI-ext [ sub LS.J ] e)
      ry-sub : rootOf y₀ ≡ rootOf (sub-at xo l)
      ry-sub = lane-root xo l σy₀ ry₀
      own : EarlyFor hr (sub-at xo l) → LRow x → Nl.¬ Nl.¬ LaneOwn xo h y₀ (out x)
      own ea (l-shuts sx′) = lane-own-shuts-h xo l Js aH hr (p-sub xo l) ea w′ lt hz₀ ry-sub sx′ l nx₀
      own ea l-end         = lane-own-done-h xo l Js aH hr (p-sub xo l) ea w′ lt hz₀ ry-sub l nx₀

  -- A LANE QUEUED AT ANOTHER LANE'S END UNDER A JOIN OF A HELD ROW: a
  -- chain's base subscribed before the row's begins owns its begin before
  -- the end at its `laneDone` (`lane-own-done-h`); otherwise the row
  -- follows the flatMap's (`lane-began`).
  queue-held : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h) → EarlyFor hr p
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
             → σ₃ y (out x) → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
             → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
             → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁ → Nl.¬ Nl.¬ Began h (y ⊕ [ sub LS.J ])
  queue-held Js aH hr ep′ w lt {y = y} xo l ns σy hq hz ry mq sx nx w′ κ =
    ¬¬-excluded-middle {A = EarlyFor hr (sub-at B.x₀ B.ld₀)} λ
      { (Nl.yes ea) → queue-owned Js aH bu (HeldRow.g-hot hr) w lt (free-h Js aH hr w lt) xo l ns σy hq hz ry mq nx
                        (lane-own-done-h B.x₀ B.ld₀ Js aH hr (p-sub B.x₀ B.ld₀) ea w′ lt hz₀ rs B.ld₀
                          (λ e → nx (exI-root (trans rw (sym (trans (rootOf-ext y [ sub LS.J ]) ry))) e))) κ
      ; (Nl.no _)   → lane-began Js aH hr ep′ w lt hz (trans (rootOf-ext y [ sub LS.J ]) ry) mq sx nx κ }
    where
      bu : BH (HeldRow.g hr)
      bu = binder Γ BR (HeldRow.k hr) (_ , HeldRow.row hr)
      open QueueAt bu xo l ns hq ry

  -- A held row is a foot of the joins its readers make: the trigger owns
  -- what it leaves under them (`TOH`).
  foot-h : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h) → EarlyFor hr p
         → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr → Foot Js h
  foot-h Js {h} aH hr ep′ {e₁} w lt = record
    { u = HeldRow.g hr ; e₁ = e₁ ; u-hot = HeldRow.g-hot hr ; hu = ⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr) ; w = w ; lt = lt
    ; to = TOH Js aH hr ep′ w lt ; free = free-h Js aH hr w lt
    ; bh = binder Γ BR (HeldRow.k hr) (_ , HeldRow.row hr)
    ; lane-out = lane-held Js aH hr ep′ w lt ; queue-out = queue-held Js aH hr ep′ w lt }

  own-comb-h : OwnH eh scanned p
  own-comb-h Js aH hr ep′ w lt hy ry lv x nx =
    let F = foot-h Js aH hr ep′ w lt in
    own-under Js aH (Foot.hu F) (m-begun Js aH F) (own-src-end Js aH F) hy ry lv x nx
