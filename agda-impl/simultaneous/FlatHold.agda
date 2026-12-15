{-# OPTIONS --guardedness #-}

-- WHAT A BINDER'S TRACKER HOLDS IN THE FLATMAP'S SCAN: from the report of
-- a kept begin of a binder's source, up to a row its binder ends past, the
-- tracker holds the begin's instant, and a begin kept to a row ahead of
-- the holding is kept to the row.
module simultaneous.FlatHold where

open import Data.List using (List; _∷_; [_]; []; _++_)
open import Data.Bool using (true; false)
open import simultaneous.LaneFirst using (module LaneFirst)
open import simultaneous.TrackHeld using (module CombTrack; jt-⊑)
open import simultaneous.AnnHolds using (module Holds; between; unflat)
open import simultaneous.Layers using (run-row)
open import simultaneous.IdleAt using (module SrcLaws)
open import simultaneous.HeldRead using (module AnnConn)
open import simultaneous.HeldBack using (src-ann)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import simultaneous.FlatKept using (module KeptComb)
open import Data.List.Relation.Unary.All using (_∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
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
open import denotation.EmissionSet using (hot; enter; DenEnv; Ev; out; end; _≺_; _≼_; Proper)
open import denotation.Laws.Worlds using (InvAt; Hots; GoodEnv; Ok; Lawful; _⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-≼; ⊕-assoc)
open import denotation.Laws.Modulus using (≼-≺-≺; ≺-irrefl; ≺-trans; ≺-ext; ≼-split; ≼-trans)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Routed using (Held; Early; Placed; nameOf)
open import simultaneous.LaneDead using (module LaneDead)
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
open import simultaneous.SObs using (Flat)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.TrackShows using (pos; Jt)
open import simultaneous.ScanLive using (last-holds; LastIn)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.HeldBase using (EnvHeld; KeptTo; Fresh; FirstBegun; IH; Ann; Own; Prior; Leaves; lv-out; lv-end; Bound)
open import simultaneous.HeldRead using (ann-row; ann-just; ann-none; Rl)
open import simultaneous.HeldBase using (Src)
open import simultaneous.HeldBack using (src-ann-end)
open import simultaneous.LaneFirst using (pos-inj; SameIx; same)
open import simultaneous.Counts using (s-value; s-done)
open import denotation.EmissionSet using (Den)
import denotation.Laws.Worlds as Wl
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Data.Unit using (tt)
open import Data.Maybe using (nothing)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; holds; anyHolds; Input) renaming (past to routes-past)

module CombHold (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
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
                (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p using (M; P; p₀₀)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (end-free; met-before; I-M)
  open CombShut m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (nc-of)
  open KeptComb m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (St)
  open OwnKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (KeptAt)
  open LaneFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (begin-shown; snoc-≼)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (last-of)
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (T₀; Tt; Td; module ReportPast; Report; track-row; Tr)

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

  -- A BINDER'S TRACKER HOLDS A BEGIN'S INSTANT FROM THAT BEGIN'S REPORT UP
  -- TO A ROW past its rows at or before a row `g` its binder ends past,
  -- the binder holding the instant from the begin through `g`: the last
  -- report in a cut is the begin's or a later one, of an annotated row at
  -- or before `g` (`snoc-≼`); a drop lies under the end, past the row.
  late-hold : ∀ {Y} (k : Y ∈ Γ) {g q yf rf n}
            → Ann (EnvHeld.bound eh k) yf (out (rf , just (instEmit (mark begin) n))) → Jt k Tt ≺ yf
            → M (yf ⊕ [ sub (Jt k Tt) ]) (Tr (pos k) (routes-past {Y} (rf , just (instEmit (mark begin) n))))
            → (∀ {ya a} → Ann (EnvHeld.bound eh k) ya (out a) → yf ≼ ya → ya ≼ g → holds n (routes-past a) ≡ true)
            → (∀ {ya a} → Ann (EnvHeld.bound eh k) ya (out a) → ya ≺ q → ya ≼ g)
            → (∀ {yE} → Ann (EnvHeld.bound eh k) yE end → q ≺ yE)
            → nameOf q ≡ n
            → Holding (yf ⊕ [ sub (Jt k Tt) ]) q
  late-hold {Y} k {g} {q} {yf} {rf} {n} af jy mt th at-g end-q nq rx₀ {rest} mx (_ , ti) {e₀} qi at dr =
    no-true (trans (sym (last-holds op rx₀ free hn (proj₂ L))) dr)
    where
      bk = EnvHeld.bound eh k
      t  = yf ⊕ [ sub (Jt k Tt) ]

      af′ : AIE Y
      af′ = rf , just (instEmit (mark begin) n)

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

      -- A later report is of an annotated row at or before `g`.
      reported : ∀ {Z} (j : Z ∈ Γ) → SameIx j k → ∀ {ya a r} → Ann (EnvHeld.bound eh j) ya (out a) → r ≡ routes-past a
               → t ≼ (ya ⊕ [ sub (Jt j Tt) ]) → (ya ⊕ [ sub (Jt j Tt) ]) ≺ q → holds n r ≡ true
      reported _ same {ya} ann′ held ty yq =
        subst (λ r → holds n r ≡ true) (sym held)
          (th ann′ (snoc-≼ k af ann′ ty) (at-g ann′ (≺-trans {ya} {ya ⊕ [ sub (Jt k Tt) ]} {q} (≺-ext ya []) yq)))

      rep-holds : ∀ {y′ r} → M y′ (Tr (pos k) r) → t ≼ y′ → y′ ≺ q → holds n r ≡ true
      rep-holds my ty yq with track-row my
      ... | inj₂ (_ , _ , j′ , ix′ , _ , dn , _) = ⊥-elim (dropped j′ (pos-inj j′ k ix′) dn yq)
      ... | inj₁ record { j = j″ ; idx = idx ; ann = ann′ ; held = held ; sits = refl ; spot = refl } =
              reported j″ (pos-inj j″ k idx) ann′ held ty yq

      last-held : ∀ {r} → LastIn (pos k) r rx₀ → holds n r ≡ true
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
      hn = subst (λ n′ → holds n′ (proj₁ L) ≡ true) (sym (trans at nq)) (last-held (proj₂ L))

  -- A KEPT BEGIN'S INSTANT IS HELD THROUGH a row `g` past a source row at
  -- or before the kept one (`unflat`), whose count the keep holds
  -- (`Holds.ann-held`, `Holds.ann-held-at`); the tracker holds it
  -- (`late-hold`).
  held-from : ∀ {Y} (k : Y ∈ Γ) {g q}
            → (∀ {ya a} → Ann (EnvHeld.bound eh k) ya (out a) → ya ≺ q → ya ≼ g)
            → (∀ {yE} → Ann (EnvHeld.bound eh k) yE end → q ≺ yE)
            → ∀ {g₀ e yb} → g₀ ⊑ g → nameOf q ≡ nameOf g₀ → Src (EnvHeld.bound eh k) g₀ e → Leaves e
            → Src (EnvHeld.bound eh k) yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → KeptTo (Src (EnvHeld.bound eh k)) yb g₀ e
            → ∀ {pr} → Met (Src (EnvHeld.bound eh k)) (pr ++ [ (g₀ , e) ])
            → ∀ {rf} → Ann (EnvHeld.bound eh k) (yb ⊕ [ sub (AnnConn.sb (EnvHeld.bound eh k)) ]) (out (rf , just (instEmit (mark begin) (nameOf g₀))))
            → Jt k Tt ≺ (yb ⊕ [ sub (AnnConn.sb (EnvHeld.bound eh k)) ])
            → M ((yb ⊕ [ sub (AnnConn.sb (EnvHeld.bound eh k)) ]) ⊕ [ sub (Jt k Tt) ])
                (Tr (pos k) (routes-past {Y} (rf , just (instEmit (mark begin) (nameOf g₀)))))
            → Holding ((yb ⊕ [ sub (AnnConn.sb (EnvHeld.bound eh k)) ]) ⊕ [ sub (Jt k Tt) ]) q
  held-from {Y} k {g} {q} at-g end-q {g₀} {e} {yb} gg nq sg lv sy ybg kt mtr {rf} af jy mt =
    late-hold k {g} {q} af jy mt th at-g end-q nq
    where
      bk = EnvHeld.bound eh k

      th : ∀ {ya a} → Ann bk ya (out a) → (yb ⊕ [ sub (AnnConn.sb bk) ]) ≼ ya → ya ≼ g → holds (nameOf g₀) (routes-past a) ≡ true
      th {ya} {ra , ma} ann′ fy yg with ann-row bk ann′
      ... | pa , w , ea , mta , _ , la , _ = by (≼-split {w} {g₀} wg)
        where
          sw : Src bk w ea
          sw = proj₁ (run-row mta (∈-++⁺ʳ pa (here refl)))

          wl : w ≺ (g ⊕ [ ix 0 ])
          wl = ≼-≺-≺ {w} {g} {g ⊕ [ ix 0 ]} (≼-trans {w} {ya} {g} (⊑-≼ {w} {ya} (proj₁ la , proj₂ la)) yg) (≺-ext g [])

          gl : g₀ ⊑ (g ⊕ [ ix 0 ])
          gl = ⊑-trans {g₀} gg (⊑-snoc⁺ g)

          wg : w ≼ g₀
          wg g₀w = unflat (SrcLaws.IS bk) sg sw g₀w (between (proj₁ gl) g₀w (subst (w ≺_) (proj₂ gl) wl))

          by : w ≺ g₀ ⊎ w ≡ g₀ → holds (nameOf g₀) (routes-past (ra , ma)) ≡ true
          by (inj₁ lt) = Holds.ann-held bk af ([ sub (AnnConn.sb bk) ] , refl) sy ann′ fy la sw lt mtr kt
          by (inj₂ wq) = Holds.ann-held-at bk af ([ sub (AnnConn.sb bk) ] , refl) sy ann′ fy (subst (Rl ya) wq la) sg ybg (steady lv) kt

  -- A binder's tracker is subscribed under the flatMap's subscription,
  -- before anything past all of it.
  jt-before : ∀ {Y} (k : Y ∈ Γ) {y} → Prior p y → Jt k Tt ≺ y
  jt-before k {y} py = subst (_≺ y) (sym (proj₂ pJ)) (py (proj₁ pJ))
    where
      pT : p ⊑ Tt
      pT = ⊑-trans {p} (⊑-snoc⁺ p) (⊑-trans {p ⊕ [ ix 0 ]} (⊑-snoc⁺ (p ⊕ [ ix 0 ]))
             (⊑-trans {(p ⊕ [ ix 0 ]) ⊕ [ ix 0 ]} (⊑-snoc⁺ ((p ⊕ [ ix 0 ]) ⊕ [ ix 0 ])) (⊑-trans {p₀₀} (⊑-snoc⁺ p₀₀)
             (⊑-trans {P} (⊑-snoc⁺ P) (⊑-trans {P ⊕ [ ix 0 ]} (⊑-snoc⁺ (P ⊕ [ ix 0 ]))
             (⊑-trans {T₀} (⊑-snoc⁺ T₀) (⊑-snoc⁺ (T₀ ⊕ [ ix 0 ]))))))))

      pJ : p ⊑ Jt k Tt
      pJ = ⊑-trans {p} pT (jt-⊑ k Tt)

  -- A BINDER HOLDS ITS KEPT BEGIN'S INSTANT IN THE SCAN UP TO A ROW PAST
  -- THE BEGIN, at or before a row it ends past: the flatMap subscribed
  -- before the begin, the binder's tracker reports the begin's annotated
  -- row before the row (`begin-shown`), and holds the instant from there
  -- (`held-from`).
  kept-holds : ∀ {Y} (k : Y ∈ Γ) {g q x}
             → (∀ {ya a} → Ann (EnvHeld.bound eh k) ya (out a) → ya ≺ q → ya ≼ g)
             → (∀ {yE} → Ann (EnvHeld.bound eh k) yE end → q ≺ yE) → M q (out x)
             → ∀ {g₀ e yb} → g₀ ⊑ g → nameOf q ≡ nameOf g₀ → Src (EnvHeld.bound eh k) g₀ e → Leaves e
             → Src (EnvHeld.bound eh k) yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → Prior p yb → Prior yb q
             → KeptTo (Src (EnvHeld.bound eh k)) yb g₀ e
             → Nl.¬ Nl.¬ (Σ Pos λ t → Σ (Maybe (Input B)) λ xt → M t (out xt) × yb ⊑ t × Holding t q)
  kept-holds k {q = q} at-g end-q mq {g₀} {e} {yb} gg nq sg lv sy ybg py pq kt κ =
    src-ann bk sy λ (_ , af) →
    leaf-run bk sg lv λ (_ , mtr) →
    begin-shown k af jy mq tq λ mt →
    κ (t , _ , mt , ybt , held-from k at-g end-q gg nq sg lv sy ybg kt mtr af jy mt)
    where
      bk = EnvHeld.bound eh k
      sb = AnnConn.sb bk
      yf = yb ⊕ [ sub sb ]
      t  = yf ⊕ [ sub (Jt k Tt) ]

      jy : Jt k Tt ≺ yf
      jy = ≺-trans {Jt k Tt} {yb} {yf} (jt-before k py) (≺-ext yb [])

      tq : t ≺ q
      tq = subst (_≺ q) (sym (⊕-assoc yb [ sub sb ] [ sub (Jt k Tt) ])) (pq (sub sb ∷ sub (Jt k Tt) ∷ []))

      ybt : yb ⊑ t
      ybt = sub sb ∷ sub (Jt k Tt) ∷ [] , ⊕-assoc yb [ sub sb ] [ sub (Jt k Tt) ]
