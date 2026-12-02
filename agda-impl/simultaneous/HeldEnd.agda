{-# OPTIONS --guardedness #-}

-- THE SCAN'S SOURCE AT ITS END: past the last branch's end the scan
-- still counts a route of the end's instant (`end-tot`), and the
-- combined source's laws (`comb`).
module simultaneous.HeldEnd where

open import Data.Bool using (Bool; true; false; _∧_; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Properties using (++-assoc)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁺ˡ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (×-≡,≡→≡)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_; _∙_)
open import denotation.Events using (Timeline; fresh; inside-++; inside-self)
open import denotation.EmissionSet using (hot; enter; DenEnv; Ev; out; end; skip; pin; Few; _≼_; _≺_)
open import denotation.Read using (After; cursor; Run; Visible) renaming (_∷_ to _∷ᴿ_; [] to []ᴿ)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; _⊑_; ⊑-trans; ⊑-refl; ⊑-≼; ⊑-snoc; ⊕-assoc)
open import denotation.Laws.Modulus using (≺-irrefl; ≼-split; ≺-≼-≺; ≼-≺-≺; ≺-ext; ≺-trans; ≺-absurd)
open import denotation.Laws.BoundedInv using (end-uniq)
open import simultaneous.SObs using (lone; module Elaborate; Flat; outerB; laneB; closeB; isZero)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; stop; over; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed)
open import simultaneous.Relations using (Met)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (Held; Early; Ex; Valued; opos; nameOf; nm; c-end; Placed)
open import simultaneous.Readings using (instantOf; rootOf)
open import simultaneous.Instants using (btw)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.HeldIn using (Upto)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldComb using (ev; CombIn; RunHeld; outRows; init; from; past; lay; Local; Locals; locals-runs; local-end;
  walk; inv-past; step-local; exact-past; inv-at; run-row)
open import simultaneous.FlatSim using (tot)
open import simultaneous.FlatLanes using (end-last; bproj-end)
open import simultaneous.Layers using (run-tail; run-after; run-++; cursor-in) renaming (run-row to run-row∈)
open import simultaneous.Project using (run-prefix)
open import simultaneous.ScanPast using (run-catch; past-split)
open import simultaneous.ScanCalm using (Up; Calm; c-none; c-track; c-value; c-begin; c-stop; c-mark; done-up; past-up)
open import simultaneous.CombSent using (closer-good; close-sub)
open import simultaneous.DenRows using (hot-out)
open import simultaneous.HeldBase using (EnvHeld; module FlatHots; IH; Fresh)
open import simultaneous.HeldSrc using (module CombSrc; o-value; o-done)
open import simultaneous.HeldReal using (module CombReal)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; Input; react)

module CombEnd (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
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
  open CombReal m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (early; ends; start-current; value-open; over-open; nocb)

  Row : Set
  Row = Pos × Ev (Maybe (Input B))

  -- The closer's `outerDone`.
  odx : Pos → Maybe (Input B)
  odx n = just (inj₁ (closeB , instEmit (mark outerDone) n))

  -- What the source's end finds the scan counting: a route of its instant.
  EndTot : List Row → Pos → Set
  EndTot rx₁ q = Flat.at (proj₁ (past op init rx₁)) ≡ nameOf q × Σ ℕ λ k → tot (proj₁ (past op init rx₁)) ≡ suc k

  -- No lane running or queued.
  Idle : List Row → Bool
  Idle r₁ = isZero (Flat.active (proj₁ (past op init r₁))) ∧ isZero (Flat.queue (proj₁ (past op init r₁)))

  postulate
    -- THE SOURCE MEETS THE CLOSER'S `outerDone` BEFORE ITS END, unless
    -- exempt: the closer's reader shows every closer row, and the mark
    -- lies before the end of whichever branch ends last.
    end-met : ∀ rx₁ {Q rx₂} → Met M (rx₁ ++ (Q , end) ∷ rx₂) → ¬ Ex cs′ Q
            → Σ Pos λ z → Σ Pos λ n → M z (out (odx n)) × z ≺ Q

    -- WITH A LANE RUNNING OR QUEUED AT THE CLOSER'S `outerDone`, the end
    -- still finds a route the scan counts: the mark cuts the outer's, and
    -- the lanes' last `laneDone`, past the mark, holds theirs.
    end-busy : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → ¬ Ex cs′ Q
             → Idle r₁ ≡ false → EndTot (r₁ ++ (z , out (odx n)) ∷ r₂) Q

    -- WITH NO LANE RUNNING OR QUEUED AT THE MARK, the lanes' end lies
    -- under the outer's: none ends past the mark.
    lanes-under : ∀ r₁ {z n r₂ c w zs rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (c ⊕ [ sub w ] ⊕ zs , end) ∷ rx₂)
               → σ₃ c end → Idle r₁ ≡ true → Σ Pos λ y → σ₁ y end × y ⊑ (c ⊕ [ sub w ] ⊕ zs)

  -- THE CLOSER SENDS ONE `outerDone`: its branch is subscribed at one
  -- place, and the mark lies one fixed step under the outer's one end.
  od-one : ∀ {k z n n′} → M k (out (odx n)) → M z (out (odx n′)) → k ≡ z
  od-one mk mz with hot-out (close-sub tk env′ m P mk) | hot-out (close-sub tk env′ m P mz)
  ... | _ , σk , _ , refl | _ , σz , _ , refl with CD.done-at (proj₁ σk) | CD.done-at (proj₁ σz)
  ...   | _ , ry , refl | _ , ry′ , refl with end-uniq I₁ (proj₁ ry) (proj₁ ry′)
  ...     | refl = refl

  -- A row under the closer's subscription lies in an exempt burst.
  ex-p₀ : ∀ vs → Ex cs′ (p₀ ⊕ vs)
  ex-p₀ vs = there (there (here (subst T (sym (inside-++ p₀ p₀ vs (inside-self p₀))) tt , rootOf-ext p₀ vs)))

  -- THE CLOSER ENDS under its subscription or past the outer's end.
  CloseAt : Pos → Set
  CloseAt k = (Σ Pos λ y → σ₁ y end × y ⊑ k) ⊎ p₀ ⊑ k

  close-at : ∀ {k} → σ₂ k end → CloseAt k
  close-at (r , _) = closer-good m σ₁ env₀ L₁ CloseAt ext (λ ry → inj₁ (_ , ry , ⊑-refl _)) (p₀ ⊕ [ ix 1 ]) (inj₂ ([ ix 1 ] , refl)) r
    where
      ext : ∀ {k} → CloseAt k → ∀ zs → CloseAt (k ⊕ zs)
      ext (inj₁ (y , ry , u)) zs = inj₁ (y , ry , ⊑-trans u (zs , refl))
      ext (inj₂ u)            zs = inj₂ (⊑-trans u (zs , refl))

  -- Rows under one position share its instant and its name.
  ⊑-inst : ∀ {y x} → y ⊑ x → instantOf x ≡ instantOf y
  ⊑-inst {y} (vs , refl) = inst-⊕ y vs

  ⊑-name : ∀ {y x} → y ⊑ x → nameOf x ≡ nameOf y
  ⊑-name u = cong (λ I → nm (I ∙ [])) (⊑-inst u)

  -- THE OUTER'S OWN ROUTE: with no lane running or queued at the
  -- closer's `outerDone`, the outer's route of the instant, which the
  -- outer's end left counted, stays counted to the source's end.
  end-idle : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → M z (out (odx n)) → z ≺ Q
           → ¬ Ex cs′ Q → Idle r₁ ≡ true → (Σ Pos λ y → σ₁ y end × y ⊑ Q) → EndTot (r₁ ++ (z , out (odx n)) ∷ r₂) Q
  end-idle r₁ {z} {n} {r₂} {Q} {rx₂} mt mz zq nx h und =
    let S = proj₁ (past op init (r₁ ++ (z , out xz) ∷ r₂))
        (a , k , o) = up
    in a , k + Flat.lanes S + Flat.held S + Flat.parked S , cong (λ x → x + Flat.lanes S + Flat.held S + Flat.parked S) o
    where
      S₁ : Flat Pos
      S₁ = proj₁ (past op init r₁)

      xz : Maybe (Input B)
      xz = odx n

      N : Pos
      N = nameOf Q

      mt₁ : Met M (r₁ ++ (z , out xz) ∷ (r₂ ++ (Q , end) ∷ rx₂))
      mt₁ = subst (Met M) (++-assoc r₁ ((z , out xz) ∷ r₂) ((Q , end) ∷ rx₂)) mt

      mx : Met M (r₁ ++ (z , out xz) ∷ r₂)
      mx = run-prefix (r₁ ++ (z , out xz) ∷ r₂) mt

      eQ : Early Q
      eQ = ends (proj₁ (run-row∈ mt (∈-++⁺ʳ (r₁ ++ (z , out xz) ∷ r₂) (here refl))))

      -- The outer's end, under the mark.
      zc = close-sent mz
      z₀ = proj₁ zc
      w′ = proj₁ (proj₂ zc)
      σz = proj₁ (proj₂ (proj₂ zc))
      zeq : z ≡ z₀ ⊕ [ sub w′ ]
      zeq = proj₂ (proj₂ (proj₂ zc))

      du = CD.done-under (proj₁ σz)
      y = proj₁ du
      ry : σ₁ y end
      ry = proj₁ (proj₂ du)
      yz₀ : y ⊑ z₀
      yz₀ = proj₂ (proj₂ du)

      yz : y ⊑ z
      yz = ⊑-trans yz₀ ([ sub w′ ] , zeq)

      y≺z : y ≺ z
      y≺z = subst (y ≺_) (sym zeq) (≼-≺-≺ {y} {z₀} {z₀ ⊕ [ sub w′ ]} (⊑-≼ yz₀) (≺-ext z₀ []))

      -- The source's end, under the outer's.
      yQ : y ⊑ Q
      yQ = let (y′ , ry′ , u) = und in subst (_⊑ Q) (end-uniq I₁ (proj₁ ry′) (proj₁ ry)) u

      ex-y : Ex ((c ⊕ [ ix 1 ]) ∷ p ∷ cs) y → ⊥
      ex-y e = nx (subst (Ex cs′) (sym (proj₂ yQ)) (ex-below (proj₁ yQ) e))

      izQ : instantOf z ≡ instantOf Q
      izQ = trans (⊑-inst yz) (sym (⊑-inst yQ))

      nzQ : nameOf z ≡ nameOf Q
      nzQ = cong (λ I → nm (I ∙ [])) izQ

      -- No over of the instant precedes the source's end.
      no-over : ∀ {k b n′} → M k (out (just (inj₁ (b , instEmit (mark over) n′)))) → k ≺ Q → instantOf k ≡ instantOf Q → ⊥
      no-over {k} mk kQ ik =
        let (v , ok′) = late mk
            rq = cong (_∙ []) ik
            (qo , _) = eQ (subst Valued rq v)
        in ≺-absurd {k} {Q} kQ (≺-≼-≺ {Q} {opos (rootOf Q)} {k} qo (subst (λ r → opos r ≼ k) rq (⊑-≼ ok′)))

      -- THE OUTER'S ROUTE AT THE MARK: the outer met all it shows before
      -- the mark, then ended holding a route of the mark's instant.
      next = outer-next r₁ mt₁
      rs₀ = proj₁ next
      pr₀ = proj₁ (proj₂ next)
      rσ₀ = proj₁ (proj₂ (proj₂ next))
      w₀ = proj₁ (proj₂ (proj₂ (proj₂ next)))
      wz = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ next))))
      nxt = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ next)))))))

      yw : y ≼ w₀
      yw with wz
      ... | inj₁ e = subst (y ≼_) (sym e) (⊑-≼ yz)
      ... | inj₂ e with ⊑-snoc w₀ (subst (y ⊑_) e yz)
      ...   | inj₁ u  = ⊑-≼ u
      ...   | inj₂ ye = ⊥-elim (≺-irrefl {y} (subst (y ≺_) (trans e (sym ye)) y≺z))

      row-before : ∀ {k e} → σ₁ k e → ¬ e ≡ end → k ≺ y
      row-before {k} σk ne with ≼-split {k} {y} (proj₂ σk (proj₁ ry))
      ... | inj₁ lt   = lt
      ... | inj₂ refl = ⊥-elim (ne (InvAt.func I₁ (proj₁ σk) (proj₁ ry)))

      after-y : ∀ c′ → cursor nothing rs₀ ≡ c′ → After c′ y
      after-y nothing  _  = tt
      after-y (just k) eq with cursor-in nothing rs₀ eq
      ... | inj₁ ()
      ... | inj₂ (e , i) = row-before (proj₁ (run-row∈ rσ₀ i)) (λ ee → bproj-end pr₀ (subst (λ x → (k , x) ∈ rs₀) ee i))

      least : ∀ {k e} → σ₁ k e → Visible e → After (cursor nothing rs₀) k → y ≼ k
      least {e = end}   σk _ _  = proj₂ ry (proj₁ σk)
      least {k} {e = out _} σk _ ak = ⊥-elim (≺-irrefl {k} (≺-≼-≺ {k} {w₀} {k} (≺-≼-≺ {k} {y} {w₀} (row-before σk (λ ())) yw) (nxt σk ak)))
      least {e = skip}  _ () _
      least {e = pin _} _ () _

      ran : Met σ₁ (rs₀ ++ (y , end) ∷ [])
      ran = run-++ rσ₀ ((((ry , λ rc → proj₂ ry (proj₁ rc)) , few-σ₁ ry) , tt , after-y _ refl , least) ∷ᴿ []ᴿ)

      cv : ∀ {rs′} → _ → Met σ₁ rs′ → Σ _ λ rs → _ × Σ ℕ λ k → _
      cv _ _ =
        let (k , cov) = Held.covered H₁ (σ₁-run ran) rs₀ [] refl c-end ex-y
        in rs₀ , pr₀ , k , trans cov (cong (_, suc k) (sym (⊑-name yz)))

      at-z : Flat.at S₁ ≡ nameOf z × Σ ℕ λ k → Flat.outer S₁ ≡ suc k
      at-z = outer-held r₁ ⊥ mt₁
        (λ {k} i ik → no-over (proj₁ (run-row∈ mt (∈-++⁺ˡ (∈-++⁺ˡ i)))) (≺-trans {k} {z} {Q} (met-before r₁ mt₁ i) zq) (trans ik izQ))
        [ (λ f → f) , ⊥-elim ]′
        (λ mk kz _ → ≺-irrefl {z} (subst (_≺ z) (od-one mk mz) kz))
        cv

      -- PAST THE MARK, EVERY ROW IS CALM: no outer row follows it, nor an
      -- over or a second mark, and its begins name the instant.
      zk : ∀ {k e} → (k , e) ∈ r₂ → z ≺ k
      zk i with run-tail r₁ mt₁
      ... | _ ∷ᴿ rn = run-after rn (∈-++⁺ˡ i)

      calm-b : ∀ {k} b → ¬ b ≡ outerB → ∀ x → M k (out (just (inj₁ (b , x)))) → z ≺ k → k ≺ Q → instantOf k ≡ instantOf Q
             → Calm N (just (inj₁ (b , x)))
      calm-b b nb (instEmit (value _) _) _ _ _ _ = c-value
      calm-b {k} b nb (instEmit (mark begin) n′) mk _ _ ik =
        subst (λ n″ → Calm N (just (inj₁ (b , instEmit (mark begin) n″)))) (sym (trans (named mk) (cong (λ I → nm (I ∙ [])) ik))) (c-begin nb)
      calm-b b nb (instEmit (mark stop) _) _ _ _ _ = c-stop nb
      calm-b b nb (instEmit (mark over) _) mk _ kQ ik = ⊥-elim (no-over mk kQ ik)
      calm-b b nb (instEmit (mark outerDone) _) mk zk′ _ _ with done-closeB mk
      ... | refl = ⊥-elim (≺-irrefl {z} (subst (z ≺_) (od-one mk mz) zk′))
      calm-b b nb (instEmit (mark outerOpen) _)    _ _ _ _ = c-mark (λ ()) (λ ()) (λ ()) (λ ())
      calm-b b nb (instEmit (mark outerClose) _)   _ _ _ _ = c-mark (λ ()) (λ ()) (λ ()) (λ ())
      calm-b b nb (instEmit (mark laneStart) _)    _ _ _ _ = c-mark (λ ()) (λ ()) (λ ()) (λ ())
      calm-b b nb (instEmit (mark (laneDone _)) _) _ _ _ _ = c-mark (λ ()) (λ ()) (λ ()) (λ ())
      calm-b b nb (instEmit (mark burstEnd) _)     _ _ _ _ = c-mark (λ ()) (λ ()) (λ ()) (λ ())
      calm-b b nb (instEmit (mark subscribed) _)   _ _ _ _ = c-mark (λ ()) (λ ()) (λ ()) (λ ())
      calm-b b nb (instEmit (mark completed) _)    _ _ _ _ = c-mark (λ ()) (λ ()) (λ ()) (λ ())

      calm-x : ∀ {k} x → M k (out x) → z ≺ k → k ≺ Q → instantOf k ≡ instantOf Q → Calm N x
      calm-x nothing                       _  _  _  _  = c-none
      calm-x (just (inj₂ _))               _  _  _  _  = c-track
      calm-x {k} (just (inj₁ (outerB , _))) mk zk′ _ _ = ⊥-elim (≺-absurd {z} {k} zk′ (outer-before-done mk mz))
      calm-x (just (inj₁ (laneB , x)))     mk zk′ kQ ik = calm-b laneB (λ ()) x mk zk′ kQ ik
      calm-x (just (inj₁ (closeB , x)))    mk zk′ kQ ik = calm-b closeB (λ ()) x mk zk′ kQ ik

      calm : ∀ {k x} → (k , out x) ∈ r₂ → Calm N x
      calm {k} {x} i =
        let kQ = met-before (r₁ ++ (z , out xz) ∷ r₂) mt (∈-++⁺ʳ r₁ (there i))
        in calm-x x (proj₁ (run-row∈ mt (∈-++⁺ˡ (∈-++⁺ʳ r₁ (there i))))) (zk i) kQ (trans (btw z k Q (zk i) kQ izQ) izQ)

      split≡ : past op init (r₁ ++ (z , out xz) ∷ r₂) ≡ past op (react op (past op init r₁) xz) r₂
      split≡ = past-split op init r₁ (λ a₁ a₂ eq → end-last I-M a₁ (subst (Met M) eq mx))

      up : Up N (proj₁ (past op init (r₁ ++ (z , out xz) ∷ r₂)))
      up = let (a , k , o) = at-z
             in subst (λ o′ → Up N (proj₁ o′)) (sym split≡)
                  (past-up op (react op (past op init r₁) xz) r₂ calm (done-up op (past op init r₁) {closeB} n h (trans a nzQ , k , o)))


  -- AN END SPLIT AT THE CLOSER'S MARK: busy, or idle with the end under
  -- the outer's.
  end-mark : ∀ rx₁ {Q rx₂} → Met M (rx₁ ++ (Q , end) ∷ rx₂) → ¬ Ex cs′ Q
           → (∀ r₁ {z n r₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → Idle r₁ ≡ true
              → Σ Pos λ y → σ₁ y end × y ⊑ Q)
           → EndTot rx₁ Q
  end-mark rx₁ mt nx und with end-met rx₁ mt nx
  ... | z , n , mz , zq with run-catch rx₁ mt mz tt tt zq
  ...   | r₁ , r₂ , e″ , refl with InvAt.func I-M (proj₁ (run-row∈ mt (∈-++⁺ˡ (∈-++⁺ʳ r₁ (here refl))))) mz
  ...     | refl with Idle r₁ in h
  ...       | false = end-busy r₁ mt nx h
  ...       | true  = end-idle r₁ mt mz zq nx h (und r₁ mt h)

  -- THE END FINDS A ROUTE THE SCAN COUNTS, of its instant, unless exempt:
  -- the scan's own end lies in its subscription's burst; past a branch's
  -- end, that branch's route.
  end-tot : ∀ rx₁ {q rx₂} → Met M (rx₁ ++ (q , end) ∷ rx₂) → ¬ Ex cs′ q → EndTot rx₁ q
  end-tot rx₁ mt nx with m-rows (proj₁ (run-row∈ mt (∈-++⁺ʳ rx₁ (here refl)))) tt
  ... | under {zs} = ⊥-elim (nx (here (subst T (sym (inside-++ P P zs (inside-self P))) tt , rootOf-ext P zs)))
  ... | done (b-lane y)  = end-mark rx₁ mt nx (λ r₁ mt′ h → lanes-under r₁ mt′ y h)
  ... | done {zs = zs} (b-close {c = c₂} {w = w} y) = end-mark rx₁ mt nx (λ _ _ _ → under-close)
    where
      under-close : Σ Pos λ y′ → σ₁ y′ end × y′ ⊑ (c₂ ⊕ [ sub w ] ⊕ zs)
      under-close with close-at y
      ... | inj₁ (y′ , ry′ , u) = y′ , ry′ , ⊑-trans u ([ sub w ] L.++ zs , ⊕-assoc c₂ [ sub w ] zs)
      ... | inj₂ u = ⊥-elim (nx (let (vs , e) = ⊑-trans u ([ sub w ] L.++ zs , ⊕-assoc c₂ [ sub w ] zs) in subst (Ex cs′) (sym e) (ex-p₀ vs)))

  end-open : ∀ rx₁ {q rx₂} → Met M (rx₁ ++ (q , end) ∷ rx₂) → ¬ Ex cs′ q
           → Σ ℕ λ k → from r₀ (outRows op init rx₁) ≡ (nameOf q , suc k)
  end-open rx₁ mt ne =
    let (a≡ , k , e) = end-tot rx₁ mt ne
    in k , ×-≡,≡→≡ (trans (inv-at (inv-past op rx₁)) a≡ , trans (exact-past op rx₁ (nocb rx₁ mt)) e)

  comb-runs : ∀ {rx} → Met M rx → Upto (Few R) rx → RunHeld cs′ (outRows op init rx)
  comb-runs {rx} mt up = locals-runs (walk op cs′ init r₀ rx step fin) (comb-shut mt)
    where
      step : ∀ rx₁ {q x} rx₂ → rx ≡ rx₁ ++ (q , out x) ∷ rx₂
           → Locals cs′ (from r₀ (outRows op init rx₁)) (lay q 0 (proj₂ (react op (past op init rx₁) x)))
      step rx₁ {q} {x} rx₂ refl =
        step-local op cs′ (past op init rx₁) (from r₀ (outRows op init rx₁)) q x (inv-past op rx₁) (start-current rx₁ mt (up (∈-++⁺ʳ rx₁ (here refl))))
          (λ { refl → named (proj₁ (run-row rx₁ mt)) })
          (λ { refl ne → value-open rx₁ mt o-value ne })
          (λ { refl sp ne → over-open rx₁ mt sp ne })
          (λ { refl ne → value-open rx₁ mt o-done ne })
          (λ j → rootOf-ext q (ix 1 ∷ ix j ∷ []))

      fin : ∀ rx₁ {q} rx₂ → rx ≡ rx₁ ++ (q , end) ∷ rx₂ → Local cs′ (from r₀ (outRows op init rx₁)) q end
      fin rx₁ rx₂ refl = local-end (end-open rx₁ mt)

  comb : CombIn (Few R) op M cs′
  comb = record { named = named ; early = early ; ends = ends ; late = late ; done = mdone ; runs = comb-runs }
