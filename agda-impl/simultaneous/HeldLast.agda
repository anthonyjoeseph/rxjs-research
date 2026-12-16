{-# OPTIONS --guardedness #-}

-- THE LANES' LAST `laneDone` PAST THE CLOSER'S MARK, and where it lies:
-- under what ended last, past every exempt burst (`end-span`).
module simultaneous.HeldLast where

import Data.List as L
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁺ˡ; ∈-++⁻)
open import Data.List.Properties using (++-assoc)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
import Data.List.Relation.Unary.Any as Any
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function using (_|>′_)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool using (T; true; false)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)

open import Tree using (Obs; FlatOp; mergeᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh; inside-++; inside-self)
open import denotation.EmissionSet using (hot; enter; DenEnv; Ev; out; end; Few; _≼_; _≺_; module Op; module TakeWhile)
open import denotation.EmissionSet using (map-end) renaming (ended to r-ended; late to r-late; shown to r-shown)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; Real; real-init; nest⁼; world-after⁼; _⊑_; ⊑-trans; ⊑-refl; ⊑-≼; ⊑-snoc⁺; ⊕-identityʳ; ⊕-assoc)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-≼-≺; ≼-≺-≺; ≺-ext; ≺-trans; ≺→≼; ≼-or-≻)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Count using (child)
open import simultaneous.SObs using (lone; module Elaborate; laneB; closeB)
open import simultaneous.InstEmit using (instEmit; mark; laneDone; laneStart; outerDone)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (Held; Early; Ex; Placed)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldComb using (ev)
open import simultaneous.CombSent using (closer-good; close-sub; src-stop) renaming (under to w-under; past to w-past)
open import simultaneous.DenRows using (hot-out)
open import simultaneous.LaneSplit using (Ln)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.ScanPast using (run-catch)
open import simultaneous.RealView using (join-end)
open import simultaneous.HeldBase using (EnvHeld; Fresh)
open import simultaneous.HeldFirst using (IH)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.LaneQueued using (module Queued)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; Input; going; fed)

module LastEnd (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
               (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs)
               (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
               (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p)
               (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                          ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs))
               (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p))
               (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p))
               (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p))
               (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p))
               (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p))
                         (FlatHots.p₀₀ m ρ op f s env p))
               (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p))
               (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (RO; module RV; fL; ro-end; ro-row; I-RO)
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (σ-join; lane-end-done; σ₃-before)
  open Queued m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (module TakePoint; module CH)

  Row : Set
  Row = Pos × Ev (Maybe (Input B))

  -- The closer's `outerDone`.
  odx : Pos → Maybe (Input B)
  odx n = just (inj₁ (closeB , instEmit (mark outerDone) n))

  -- A lane's `laneDone`, as the scan reads it.
  done-x : ℕ → Pos → Maybe (Input B)
  done-x kd n = just (inj₁ (laneB , instEmit (mark (laneDone kd)) n))

  -- A row no lane's end and no burst's end.
  Quiet : Maybe (Input B) → Set
  Quiet (just (inj₁ (_ , instEmit (mark (laneDone _)) _))) = ⊥
  Quiet (just (inj₁ (_ , instEmit (mark laneStart) _)))    = ⊥
  Quiet _                                                   = ⊤

  -- THE LANES' LAST `laneDone` PAST THE CLOSER'S MARK: past it, no
  -- lane starts or ends.
  record Last (r₂ : List Row) : Set where
    field
      pre post : List Row
      dl : Pos
      kd : ℕ
      nl : Pos
      split-l : r₂ ≡ pre ++ (dl , out (done-x kd nl)) ∷ post
      quiet : ∀ {k x} → (k , out x) ∈ post → Quiet x

  -- A row under an exempt burst's position lies in it.
  ex-in : ∀ {d} → d ∈ cs′ → ∀ vs → Ex cs′ (d ⊕ vs)
  ex-in {d} i vs = Any.map (λ { refl → subst T (sym (inside-++ d d vs (inside-self d))) tt , rootOf-ext d vs }) i

  ex-p₀ : ∀ vs → Ex cs′ (p₀ ⊕ vs)
  ex-p₀ = ex-in (there (there (here refl)))

  -- THE CLOSER ENDS under its subscription or past the outer's end.
  CloseAt : Pos → Set
  CloseAt k = (Σ Pos λ y → σ₁ y end × y ⊑ k) ⊎ p₀ ⊑ k

  close-at : ∀ {k} → σ₂ k end → CloseAt k
  close-at (r , _) = closer-good m σ₁ env₀ L₁ CloseAt ext (λ ry → inj₁ (_ , ry , ⊑-refl _)) (p₀ ⊕ [ ix 1 ]) (inj₂ ([ ix 1 ] , refl)) r
    where
      ext : ∀ {k} → CloseAt k → ∀ zs → CloseAt (k ⊕ zs)
      ext (inj₁ (y , ry , u)) zs = inj₁ (y , ry , ⊑-trans u (zs , refl))
      ext (inj₂ u)            zs = inj₂ (⊑-trans u (zs , refl))

  -- A LANE'S ROW BEFORE THE LANES' END IS SHOWN BEFORE THE SOURCE'S END,
  -- unexempt: the `nothing` that stops the source lies past the lanes'
  -- reader's end.
  Unstopped : Pos → Set
  Unstopped Q = ∀ zs → Q ≡ (P ⊕ zs) ⊕ [ last ] → ⊥

  off-ex : ∀ {Q} → ¬ Ex cs′ Q → Unstopped Q
  off-ex nx zs refl = nx (subst (Ex cs′) (sym (⊕-assoc P zs [ last ])) (ex-in (here refl) (zs ++ [ last ])))

  shown-at : ∀ q → ¬ TakeWhile.Failed false going (enter (Op.flatMap (mergeᶠ nothing) (λ a → ev m (fed tk a) env′) (Op.of (true ∷ false ∷ []))) P) q
           → Few LS.M′ q → ∀ {y e} → σ₃ y e → (y ⊕ [ sub LS.J ]) ≺ q
           → ¬ ¬ Σ Pos λ z → Σ _ λ e″ → M z e″ × z ≺ (q ⊕ [ last ]) × (∀ {x} → e ≡ out x → z ≡ y ⊕ [ sub LS.J ] × e″ ≡ out (Ln x))
  shown-at q nf few ry Yq κ =
    LS.Rows.Shown₀.shown-before LS.dpast shM4 shB3 shM2 shTW
      (λ r → proj₂ (InvAt.pinned I-fed r)) nf few (LS.dshow sh-σ₃) ry Yq
      λ (z , e″ , m′ , _ , z≼q , pr) → κ (z , e″ , toM m′ , ≼-≺-≺ {z} {q} {q ⊕ [ last ]} z≼q (≺-ext q []) , pr)

  lane-before-end : ∀ {Q} → M Q end → (∀ zs → Q ≡ (P ⊕ zs) ⊕ [ last ] → ⊥) → ∀ {y e} → σ₃ y e → (∀ {k} → σ₃ k end → (y ⊕ [ sub LS.J ]) ≺ k)
                  → ¬ ¬ Σ Pos λ z → Σ _ λ e″ → M z e″ × z ≺ Q × (∀ {x} → e ≡ out x → z ≡ y ⊕ [ sub LS.J ] × e″ ≡ out (Ln x))
  lane-before-end {Q} x nu {y} {e} ry yk = src-stop tk env′ m P x |>′ λ where
      (_ , eq , _ , w-under zs) → ⊥-elim (nu zs eq)
      (_ , eq , nf , w-past {c = c} zs _ _ a) → a laneB |>′ λ where
        (_ , (vs , refl) , _ , (r-late y₂ es , _) , _) → ⊥-elim (es (lanes-past vs y₂))
        (_ , _ , _ , (r-shown _ () _ , _) , _)
        (_ , _ , _ , (r-ended y₂e _ , _) , c₀c) → to-Q eq (shown-at (c ⊕ zs) nf (few-at eq) ry (Yq-at zs y₂e c₀c))
    where
      to-Q : ∀ {q} → Q ≡ q ⊕ [ last ]
           → ¬ ¬ Σ Pos (λ z → Σ _ λ e″ → M z e″ × z ≺ (q ⊕ [ last ]) × (∀ {x} → e ≡ out x → z ≡ y ⊕ [ sub LS.J ] × e″ ≡ out (Ln x)))
           → ¬ ¬ Σ Pos (λ z → Σ _ λ e″ → M z e″ × z ≺ Q × (∀ {x} → e ≡ out x → z ≡ y ⊕ [ sub LS.J ] × e″ ≡ out (Ln x)))
      to-Q eq h = subst (λ Q′ → ¬ ¬ Σ Pos (λ z → Σ _ λ e″ → M z e″ × z ≺ Q′ × (∀ {x} → e ≡ out x → z ≡ y ⊕ [ sub LS.J ] × e″ ≡ out (Ln x)))) (sym eq) h

      few-at : ∀ {q} → Q ≡ q ⊕ [ last ] → Few LS.M′ q
      few-at {q} eq = proj₁ (proj₂ (mq′ x′)) , λ {k} r lt → proj₂ (proj₂ (mq′ x′)) (proj₁ r) (≺-trans {k} {q} {q ⊕ [ last ]} lt (≺-ext q [])) tt
        where
          x′ : M (q ⊕ [ last ]) end
          x′ = subst (λ Q′ → M Q′ end) eq x

      Yq-at : ∀ {c} zs {w₂ y₂} → σ₃ y₂ end → (y₂ ⊕ [ sub w₂ ]) ≼ c → (y ⊕ [ sub LS.J ]) ≺ (c ⊕ zs)
      Yq-at {c} zs {w₂} {y₂} y₂e c₀c =
        ≺-≼-≺ {y ⊕ [ sub LS.J ]} {c} {c ⊕ zs}
          (≺-≼-≺ {y ⊕ [ sub LS.J ]} {y₂ ⊕ [ sub w₂ ]} {c} (≺-trans {y ⊕ [ sub LS.J ]} {y₂} {y₂ ⊕ [ sub w₂ ]} (yk y₂e) (≺-ext y₂ [])) c₀c)
          (⊑-≼ {c} {c ⊕ zs} (zs , refl))

  -- THE LANES END where the source's end is not the `nothing` stopping
  -- it: it lies past their reader's end.
  lanes-end : ∀ {Q} → M Q end → Unstopped Q → Σ Pos λ y → σ₃ y end
  lanes-end x nu = src-stop tk env′ m P x |>′ λ where
      (_ , eq , _ , w-under zs) → ⊥-elim (nu zs eq)
      (_ , _ , _ , w-past _ _ _ a) → a laneB |>′ λ where
        (_ , (vs , refl) , _ , (r-late y₂ es , _) , _) → ⊥-elim (es (lanes-past vs y₂))
        (_ , _ , _ , (r-shown _ () _ , _) , _)
        (_ , _ , _ , (r-ended {y₂} y₂e _ , _) , _) → y₂ , y₂e

  -- The outer's end lies under the closer's mark.
  y-mark : ∀ {z n} → M z (out (odx n)) → Σ Pos λ y → σ₁ y end × y ⊑ z
  y-mark mz = let (q′ , σk , _ , e) = hot-out (close-sub tk env′ m P mz)
                  (y , ry , yk) = CD.done-under (proj₁ σk) (_ , refl)
              in y , ry , subst (y ⊑_) (sym e) (⊑-trans yk (⊑-snoc⁺ q′))

  -- The real flatMap's outer ends under the outer's end.
  ro-under : ∀ {y k} → σ₁ y end → RO k end → y ⊑ k
  ro-under ry oe = [ sub (p₀₀ ⊕ [ ix 1 ]) ] , end-uniq I-RO oe (proj₁ (proj₂ (ro-end ry)))

  -- THE LAST `laneDone` LIES UNDER WHAT ENDED LAST: the outer's end, past
  -- the closer's mark, or the take point of the lane that ended last,
  -- whose `laneDone` is met no later than the last; past every exempt
  -- burst.
  end-span : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → ¬ Ex cs′ Q → (L : Last r₂)
           → ¬ ¬ Σ Pos λ w → w ⊑ Q × w ≼ Last.dl L × P ≺ w
  end-span r₁ {z} {n} {r₂} {Q} {rx₂} mt nx L = span (m-ends mQ)
    where
      open Last L

      Span : Set
      Span = Σ Pos λ w → w ⊑ Q × w ≼ dl × P ≺ w

      rx₁ ra : List Row
      rx₁ = r₁ ++ (z , out (odx n)) ∷ r₂
      ra  = r₁ ++ (z , out (odx n)) ∷ pre

      xd : Maybe (Input B)
      xd = done-x kd nl

      rx≡ : rx₁ ≡ ra ++ (dl , out xd) ∷ post
      rx≡ = trans (cong (λ w → r₁ ++ (z , out (odx n)) ∷ w) split-l) (sym (++-assoc r₁ ((z , out (odx n)) ∷ pre) ((dl , out xd) ∷ post)))

      mt₂ : Met M (ra ++ (dl , out xd) ∷ (post ++ (Q , end) ∷ rx₂))
      mt₂ = subst (Met M) (trans (cong (_++ (Q , end) ∷ rx₂) rx≡) (++-assoc ra ((dl , out xd) ∷ post) ((Q , end) ∷ rx₂))) mt

      mQ : M Q end
      mQ = proj₁ (run-row∈ mt (∈-++⁺ʳ rx₁ (here refl)))

      mz : M z (out (odx n))
      mz = proj₁ (run-row∈ mt (∈-++⁺ˡ (∈-++⁺ʳ r₁ (here refl))))

      zd : z ≺ dl
      zd = met-before ra mt₂ (∈-++⁺ʳ r₁ (here refl))

      Py : ∀ {y e} → σ₁ y e → P ≺ y
      Py {y} ry = subst (_≺ y) (⊕-identityʳ P) (outer-past [] ry)

      -- PAST THE OUTER'S END: the mark lies past it, the last `laneDone`
      -- past the mark.
      outer-w : ∀ {y} → σ₁ y end → y ⊑ Q → Span
      outer-w {y} ry yQ with y-mark mz
      ... | y′ , ry′ , yz with end-uniq I₁ (proj₁ ry) (proj₁ ry′)
      ...   | refl = y , yQ , ≺→≼ {y} {dl} (≼-≺-≺ {y} {z} {dl} (⊑-≼ yz) zd) , Py ry

      -- THE LANE THAT ENDED LAST: its take point lies under the end, past
      -- its subscription, and its `laneDone`, met, is no later than the
      -- last.
      take-w : ∀ {k} → σ₃ k end → k ⊑ Q → ∀ {q a} (xo : RO q (out a)) → RV.Runs op q → (l : RV.Lane op q a k end) → ¬ RV.CutAt op q k
             → ∀ {y₀ kd₀ n₀} (ld₀ : RV.Lane op q a y₀ (out (instEmit (mark (laneDone kd₀)) n₀))) (y₀k : y₀ ≺ k)
             → ¬ ¬ Span
      take-w {k} rk kQ {q} {a} xo rn l nc {y₀} {kd₀} {n₀} ld₀ y₀k κ = [ (λ le → κ (w₀ , w₀Q , le , Pw)) , past-dl ]′ (≼-or-≻ w₀ dl)
        where
          open TakePoint xo l ld₀ y₀k using (sib; w₀; ww; beside)

          ey : y₀ ≡ w₀ ⊕ [ ix 0 ]
          ey = proj₁ (proj₂ sib)

          ek : k ≡ w₀ ⊕ [ last ]
          ek = proj₂ (proj₂ sib)

          w₀Q : w₀ ⊑ Q
          w₀Q = ⊑-trans ([ last ] , ek) kQ

          real₀ : Real w₀
          real₀ = real-init w₀ [ ix 0 ] (subst Real ey (InvAt.real (CH.sub-inv op xo l) (CH.sub-row op xo l ld₀)))

          Pw : P ≺ w₀
          Pw = let (r , _ , xr , wr) = CH.seated op xo l
                   (r′ , _ , σr′ , r≡) = ro-row xr
               in ≺-≼-≺ {P} {r ⊕ [ ix 1 ]} {w₀}
                    (≺-trans {P} {r} {r ⊕ [ ix 1 ]} (subst (P ≺_) (sym r≡) (≺-trans {P} {r′} {r′ ⊕ (sub (p₀₀ ⊕ [ ix 1 ]) ∷ ix 1 ∷ ix 0 ∷ [])} (Py σr′) (≺-ext r′ (ix 1 ∷ ix 0 ∷ []))))
                      (≺-ext r []))
                    (world-after⁼ (nest⁼ wr ww) real₀)

          σy₀ : σ₃ y₀ (out (instEmit (mark (laneDone kd₀)) n₀))
          σy₀ = σ₃-before xo rn ld₀ nc y₀k rk (λ ())

          yk : ∀ {k′} → σ₃ k′ end → (y₀ ⊕ [ sub LS.J ]) ≺ k′
          yk rk′ with end-uniq I₃ (proj₁ rk) (proj₁ rk′)
          ... | refl with child {y₀} {k} (sub LS.J) y₀k
          ...   | inj₁ y⊑k = ⊥-elim (beside y⊑k)
          ...   | inj₂ lt  = lt

          LD₀ = out (Ln (instEmit (mark (laneDone kd₀)) n₀))

          loud : ∀ {e‴} → ((y₀ ⊕ [ sub LS.J ]) , e‴) ∈ post → e‴ ≡ LD₀ → ⊥
          loud i refl = quiet i

          pick : ∀ {e‴} → ((y₀ ⊕ [ sub LS.J ]) , e‴) ∈ ra ⊎ ((y₀ ⊕ [ sub LS.J ]) , e‴) ∈ (dl , out xd) ∷ post
               → M (y₀ ⊕ [ sub LS.J ]) LD₀ → dl ≺ (y₀ ⊕ [ sub LS.J ]) → ⊥
          pick (inj₁ i) _ dz = ≺-irrefl {y₀ ⊕ [ sub LS.J ]} (≺-trans {y₀ ⊕ [ sub LS.J ]} {dl} {y₀ ⊕ [ sub LS.J ]} (met-before ra mt₂ i) dz)
          pick (inj₂ (here e₀)) _ dz = ≺-irrefl {dl} (subst (dl ≺_) (cong proj₁ e₀) dz)
          pick (inj₂ (there i)) mz′ _ = loud i (InvAt.func I-M (proj₁ (run-row∈ mt (∈-++⁺ˡ (subst (_ ∈_) (sym rx≡) (∈-++⁺ʳ ra (there i)))))) mz′)

          -- Met past the last `laneDone`, it would be read past it.
          caught : ∀ {z′ e″} → z′ ≡ y₀ ⊕ [ sub LS.J ] × e″ ≡ out (Ln (instEmit (mark (laneDone kd₀)) n₀)) → M z′ e″ → z′ ≺ Q → dl ≺ z′ → ⊥
          caught {z′} (refl , refl) mz′ zQ dz = caught-at (run-catch rx₁ mt mz′ tt tt zQ) mz′ dz
            where
              caught-at : (Σ (List Row) λ rs₁ → Σ (List Row) λ rs₂ → Σ _ λ e‴ → rx₁ ≡ rs₁ ++ ((y₀ ⊕ [ sub LS.J ]) , e‴) ∷ rs₂)
                        → M (y₀ ⊕ [ sub LS.J ]) LD₀ → dl ≺ (y₀ ⊕ [ sub LS.J ]) → ⊥
              caught-at (rs₁ , _ , e‴ , eq) = pick {e‴} (∈-++⁻ ra (subst (((y₀ ⊕ [ sub LS.J ]) , e‴) ∈_) rx≡ (subst (((y₀ ⊕ [ sub LS.J ]) , e‴) ∈_) (sym eq) (∈-++⁺ʳ rs₁ (here refl)))))

          past-dl : dl ≺ w₀ → ⊥
          past-dl dw = lane-before-end mQ (off-ex nx) σy₀ yk λ (z′ , e″ , mz′ , zQ , pr) →
            caught (pr refl) mz′ zQ (subst (dl ≺_) (sym (proj₁ (pr refl)))
              (≺-trans {dl} {w₀} {y₀ ⊕ [ sub LS.J ]} dw (subst (λ t → w₀ ≺ (t ⊕ [ sub LS.J ])) (sym ey)
                (≺-trans {w₀} {w₀ ⊕ [ ix 0 ]} {(w₀ ⊕ [ ix 0 ]) ⊕ [ sub LS.J ]} (≺-ext w₀ []) (≺-ext (w₀ ⊕ [ ix 0 ]) [])))))

      span : MEnd Q → ¬ ¬ Span
      span (inj₁ (zs , e)) = ⊥-elim (nx (subst (Ex cs′) (sym e) (ex-in (here refl) zs)))
      span (inj₂ (_ , zs , b-close {k} rk , e)) with close-at rk
      ... | inj₁ (y , ry , yk) = λ κ → κ (outer-w ry (⊑-trans (⊑-trans yk (⊑-snoc⁺ k)) (zs , e)))
      ... | inj₂ u = ⊥-elim (nx (let (vs , e′) = ⊑-trans (⊑-trans u (⊑-snoc⁺ k)) (zs , e) in subst (Ex cs′) (sym e′) (ex-p₀ vs)))
      span (inj₂ (_ , zs , b-lane {k} rk , e)) with join-end op fL RO (σ-join rk)
      ... | inj₁ oe = λ κ → let (y , ry , _) = y-mark mz in κ (outer-w ry (⊑-trans (⊑-trans (ro-under ry oe) (⊑-snoc⁺ k)) (zs , e)))
      ... | inj₂ (q , a , xo , rn , l , nc) =
            let (y₀ , kd₀ , n₀ , ld₀ , y₀k) = lane-end-done xo l
            in take-w rk (⊑-trans (⊑-snoc⁺ k) (zs , e)) xo rn l nc ld₀ y₀k
