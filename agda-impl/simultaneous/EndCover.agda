------------------------------------------------------------------------
-- A BINDER COVERS ITS OWN END'S INSTANT: outside its exempt instants it
-- began the instant of its end before the end and holds it at each of
-- its rows from that begin up to the end.  So a row in the instant of a
-- binder's end, outside the binder's exempt instants, always has a late
-- cover (`LateCover`), by that binder.
------------------------------------------------------------------------

module simultaneous.EndCover where

open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
import Relation.Nullary as Nl

open import denotation.Position using (Pos; Path; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh; <ᵖ-apart)
open import denotation.EmissionSet using (Den; DenEnv; Ev; out; end; skip; pin; _≺_; _≼_)
open import denotation.Laws.Worlds using (InvAt; ⊑-cmp; ⊑-≼; ⊕-identityʳ)
open import denotation.Laws.Modulus using (≺-irrefl; ≼-≺-≺; ≺-≼-≺; ≼-or-≻; ≼-split)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.Readings using (rootOf)
open import simultaneous.Routed using (Held; ExI; Ex; atI; pastI; exI-root; ex-exI; nm; nameOf; c-end)
open import simultaneous.Shut using (r₀)
open import simultaneous.HeldJoin using (cnt-begin)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.Layers using (run-row; to≺; from≺)
open import simultaneous.HeldBase using (EnvHeld; Bound; Ann; BEx; LateCover; Some; RowHolds)
open import simultaneous.HeldRead using (Src; s₀; ann-row; ann-end; ann-none; Rl; Rl-trans)
open import simultaneous.HeldRead using (module AnnConn)
open import simultaneous.HeldBack using (ann-proper; ann-last; src-ann; src-ann-end; module AnnRun)
open import simultaneous.IdleAt using (module SrcLaws)
open import simultaneous.AnnHolds using (v-end; holds-suc; unflat; module Holds)
open import simultaneous.ColdRuns using (beg-open)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; Routes; holds)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using () renaming (past to routes-past)

-- Some binder in scope, the one at hand.
some-at : ∀ {Γ′ : List Set} {G : ∀ {X} → X ∈ Γ′ → Set} {X} (i : X ∈ Γ′) → G i → Some Γ′ G
some-at (here refl) g = inj₁ g
some-at {_ ∷ Γ′} {G} (there i) g = inj₂ (some-at {Γ′} {λ {X} j → G {X} (there j)} i g)

module EndHeld {X} {d : Den (AIE X)} {cs} (b : Bound d cs) where

  open SrcLaws b using (HS; IS)
  open Holds b using (cs₀; src-one; ann-holds; met-le)

  -- The source's exempt instants are the binder's.
  cs-bex : ∀ {y} → ExI cs₀ y → ExI (BEx b) y
  cs-bex (atI r)   = atI (trans r (trans (rootOf-ext (Bound.at b ⊕ [ ix 1 ]) [ ix 1 ]) (rootOf-ext (Bound.at b) [ ix 1 ])))
  cs-bex (pastI e) = pastI e

  -- THE BINDER'S END FOLLOWS A BEGIN OF ITS INSTANT, HELD UP TO THE END:
  -- the source's end is carried, so its count is open and named by the
  -- end (`Held.covered`), from no initial route (`r₀`), so from a begin
  -- of the source; annotated below it (`src-ann`), each annotated row
  -- past it up to the source's `nothing` holds the instant
  -- (`Holds.ann-holds`), and nothing annotated lies past that but the end.
  -- The source's `nothing` row before its end, at its standard place.
  yn : Pos → Pos
  yn w = ((w ⊕ [ sub (AnnConn.sb b) ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

  -- THE SOURCE'S END FOLLOWS A BEGIN OF ITS INSTANT: the end is carried,
  -- so the count before it is open and named by it (`Held.covered`); the
  -- source starts with no route open (`r₀`), so a begin of that name
  -- opened it (`cnt-begin`).
  begun : ∀ {w} → Src b w end → ∀ {m rn} → Ann b m (out (rn , nothing)) → Rl m w → Nl.¬ ExI cs₀ w
        → Σ Pos λ q → Src b q (out (instEmit (mark begin) (nameOf w))) × q ≺ w
  begun {w} se am rm nxw with ann-row b am
  ... | pre , w′ , _ , mt , _ , lr , ann-none with src-one se (proj₁ (run-row mt (∈-++⁺ʳ pre (here refl)))) rm lr
  ...   | refl with Held.covered HS mt pre [] refl c-end (λ ex → nxw (ex-exI ex))
  ...     | k , ce with cnt-begin r₀ pre (cong proj₂ ce)
  ...       | inj₂ (_ , _ , ())
  ...       | inj₁ (q , qi) = q , sq , qw (≼-split {q} {w} (met-le pre mt (∈-++⁺ˡ qi)))
    where
      sq : Src b q (out (instEmit (mark begin) (nameOf w)))
      sq = subst (λ n → Src b q (out (instEmit (mark begin) n))) (cong proj₁ ce) (proj₁ (run-row mt (∈-++⁺ˡ (∈-++⁺ˡ qi))))
      qw : q ≺ w ⊎ q ≡ w → q ≺ w
      qw (inj₁ lt) = lt
      qw (inj₂ refl) with InvAt.func IS sq se
      ... | ()

  -- THE BINDER'S END FOLLOWS A BEGIN OF ITS INSTANT, HELD UP TO THE END:
  -- the source's begin (`begun`), annotated below it (`src-ann`), lies
  -- before the end, the source being flat; each annotated row past it up
  -- to the source's `nothing` holds the instant (`Holds.ann-holds`), and
  -- none lies past that but the end.
  end-held : ∀ {h} → Ann b h end → Nl.¬ ExI (BEx b) h
           → Nl.¬ Nl.¬ (Σ Pos λ yc → Σ Routes λ r → Ann b yc (out (r , just (instEmit (mark begin) (nameOf h)))) × yc ≺ h
                         × (∀ {z e} → Ann b z e → yc ≼ z → z ≺ h → RowHolds (nameOf h) e))
  end-held {h} aH nx κ with ann-end b aH
  ... | w , hw , se =
    src-ann-end b se λ (rn , ay , _) →
    let (q , sq , qw) = begun se ay rw nxw in
    src-ann b sq λ (r , aq) →
    κ ( q ⊕ [ sub (AnnConn.sb b) ] , r , subst (λ n → Ann b (q ⊕ [ sub (AnnConn.sb b) ]) (out (r , just (instEmit (mark begin) n)))) (sym nh) aq
      , yh q qw sq , hd q r aq ay )
    where
      rhw : rootOf h ≡ rootOf w
      rhw = trans (cong rootOf (proj₂ hw)) (rootOf-ext w (proj₁ hw))

      nh : nameOf h ≡ nameOf w
      nh = cong nm rhw

      nxw : Nl.¬ ExI cs₀ w
      nxw e = nx (cs-bex (exI-root (sym rhw) e))

      rw : Rl (yn w) w
      rw = Rl-trans {yn w} ([ ix 0 ] , refl) (Rl-trans ([ ix 1 ] , refl) ([ sub (AnnConn.sb b) ] , refl))

      ryw : rootOf w ≡ rootOf (yn w)
      ryw = sym (trans (cong rootOf (proj₂ rw)) (rootOf-ext w (proj₁ rw)))

      -- The begin annotated below a source row before the end lies before
      -- the end: the source is flat.
      yh : ∀ q → q ≺ w → Src b q (out (instEmit (mark begin) (nameOf w))) → (q ⊕ [ sub (AnnConn.sb b) ]) ≺ h
      yh q qw sq = to≺ (q ⊕ [ sub (AnnConn.sb b) ]) h (<ᵖ-apart q h [ sub (AnnConn.sb b) ] (from≺ q h qh) noext)
        where
          qh : q ≺ h
          qh = ≺-≼-≺ {q} {w} {h} qw (⊑-≼ hw)
          noext : ∀ ks → h ≡ q ⊕ ks → ⊥
          noext ks eq with ⊑-cmp q w {h} (ks , eq) hw
          ... | inj₁ ([] , e)     = ≺-irrefl {q} (subst (q ≺_) (trans e (⊕-identityʳ q)) qw)
          ... | inj₁ (_ ∷ _ , e)  = InvAt.flat IS sq (subst (λ v → Src b v end) e se)
          ... | inj₂ (ks′ , e)    = ≺-irrefl {q} (≺-≼-≺ {q} {w} {q} qw (⊑-≼ (ks′ , e)))

      hq : ∀ r → holds (nameOf w) (routes-past (r , just (instEmit (mark begin) (nameOf w)))) ≡ true
      hq r = let (k , ce) = beg-open {X} r (nameOf w) in subst (λ c → holds (nameOf w) c ≡ true) (sym ce) (holds-suc (nameOf w) k)

      -- Past the begin up to the end, each annotated row holds the instant.
      hd : ∀ q r → Ann b (q ⊕ [ sub (AnnConn.sb b) ]) (out (r , just (instEmit (mark begin) (nameOf w))))
         → Ann b (yn w) (out (rn , nothing))
         → ∀ {z e} → Ann b z e → (q ⊕ [ sub (AnnConn.sb b) ]) ≼ z → z ≺ h → RowHolds (nameOf h) e
      hd q r aq ay {z} {out a′} az cz zh = subst (λ n → RowHolds n (out a′)) (sym nh) (at (≼-split {q ⊕ [ sub (AnnConn.sb b) ]} {z} cz))
        where
          zy : z ≼ yn w
          zy = [ (λ le → le) , (λ lt → ⊥-elim (ann-last b ay az lt)) ]′ (≼-or-≻ z (yn w))
          at : (q ⊕ [ sub (AnnConn.sb b) ]) ≺ z ⊎ (q ⊕ [ sub (AnnConn.sb b) ]) ≡ z → holds (nameOf w) (routes-past a′) ≡ true
          at (inj₁ lt)   = ann-holds aq (hq r) az lt zy ay v-end ryw refl nxw
          at (inj₂ refl) with InvAt.func (AnnRun.IA b) aq az
          ... | refl = hq r
      hd q r aq ay {z} {skip}  _ _ _ = tt
      hd q r aq ay {z} {pin _} _ _ _ = tt
      hd q r aq ay {z} {end}   az _ zh = ≺-irrefl {z} (≺-≼-≺ {z} {h} {z} zh (proj₂ (ann-proper b aH tt) az))

-- A ROW IN THE INSTANT OF A BINDER'S END, outside the binder's exempt
-- instants, HAS A LATE COVER: the binder's own (`EndHeld.end-held`).
end-cover : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs)
          → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end
          → ∀ {y} → rootOf y ≡ rootOf h → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y → Nl.¬ Nl.¬ LateCover eh h (nameOf y)
end-cover eh Js {h} aH {y} ry nx κ =
  EndHeld.end-held (EnvHeld.bound eh Js) aH (λ e → nx (exI-root (sym ry) e)) λ c →
    κ (subst (LateCover eh h) (cong nm (sym ry)) (some-at Js c))
