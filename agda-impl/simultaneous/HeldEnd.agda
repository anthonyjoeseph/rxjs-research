{-# OPTIONS --guardedness #-}

-- THE SCAN'S SOURCE AT ITS END: past the last branch's end the scan
-- still counts a route of the end's instant (`end-tot`).
module simultaneous.HeldEnd where

open import Data.Bool using (Bool; true; false; _∧_; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Properties using (++-assoc; ++-identityʳ)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_; find)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁺ˡ; ∈-∃++)
open import Data.List.Relation.Unary.Any using (Any; here; there)
import Data.List.Relation.Unary.Any as Any
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊓_) renaming (_≟_ to _≟ℕ_)
open import Data.Nat.Properties using (0≢1+n; m+n≡0⇒m≡0; m+n≡0⇒n≡0)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable using (decidable-stable)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (×-≡,≡→≡)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_; _∙_)
open import denotation.Events using (Timeline; fresh; inside-++; inside-self)
open import denotation.EmissionSet using (hot; enter; DenEnv; Ev; out; end; skip; pin; _≼_; _≺_)
open import denotation.Read using (After; cursor; Run; Visible) renaming (_∷_ to _∷ᴿ_; [] to []ᴿ)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; _⊑_; ⊑-trans; ⊑-≼; ⊑-snoc; ⊑-cmp; ⊑-inside; inside-⊑;
  ⊕-assoc)
open import denotation.Laws.Modulus using (≺-irrefl; ≼-split; ≺-≼-≺; ≼-≺-≺; ≺-ext; ≺-trans; ≺-absurd; ≺→≼)
open import denotation.Laws.BoundedInv using (end-uniq)
open import simultaneous.SObs using (lone; module Elaborate; Flat; outerB; laneB; closeB; isZero)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; stop; over; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed)
open import simultaneous.Relations using (Met)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (Held; Early; Ex; Sync; Valued; opos; nameOf; nm; c-end; Placed; cnt)
open import simultaneous.Readings using (instantOf; rootOf)
open import simultaneous.Instants using (btw)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.Horizon using (sub-between)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldComb using (ev; outRows; init; from; past; inv-past; exact-past; inv-at)
open import simultaneous.FlatSim using (tot)
open import simultaneous.FlatLanes using (end-last; bproj-end; BProj)
open import simultaneous.Layers using (run-tail; run-after; run-++; cursor-in) renaming (run-row to run-row∈)
open import simultaneous.Project using (run-prefix)
open import simultaneous.ScanPast using (run-catch; past-split; both-zero)
open import simultaneous.HeldKeep using (Keeps; Along; OverIn; Names; names-of; at-on; held-on)
open import simultaneous.ScanCalm using (Up; Calm; c-none; c-track; c-value; c-begin; c-stop; c-mark; done-up; past-up)
open import simultaneous.CombSent using (close-sub)
open import simultaneous.DenRows using (hot-out)
open import simultaneous.HeldBase using (EnvHeld; Fresh)
open import simultaneous.HeldFirst using (IH)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldReal using (module CombReal)
open import simultaneous.HeldLast using (module LastEnd)
open import simultaneous.LaneTot using (module LaneTot)
open import simultaneous.HeldLive using (module LiveEnd)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.FlatHeld using (past-app; react-done; past-fin; past-dies)
open import simultaneous.ScanCount using (past-active)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; opening; Input; Out; react; ended)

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
  open LastEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (Row; odx; done-x; Quiet; Last; module Last; ex-p₀; CloseAt; close-at; end-span; Unstopped; off-ex; y-mark)
  open LaneTot m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (done-state)
  open LiveEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (act-live; live-done; met-at; busy-done; last-of; done-turn; lanes-under)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (no-end; DoneMark)

  -- What the source's end finds the scan counting: a route of its instant.
  EndTot : List Row → Pos → Set
  EndTot rx₁ q = Flat.at (proj₁ (past op init rx₁)) ≡ nameOf q × Σ ℕ λ k → tot (proj₁ (past op init rx₁)) ≡ suc k

  -- No lane running or queued.
  Idle : List Row → Bool
  Idle r₁ = isZero (Flat.active (proj₁ (past op init r₁))) ∧ isZero (Flat.queue (proj₁ (past op init r₁)))

  -- Whether the end finds a route the scan counts.
  end-tot? : ∀ rx₁ q → Dec (EndTot rx₁ q)
  end-tot? rx₁ q with Flat.at (proj₁ (past op init rx₁)) ≟ᵖ nameOf q
  ... | no na = no λ e → na (proj₁ e)
  ... | yes a = pos (tot (proj₁ (past op init rx₁))) refl
    where
      pos : ∀ t → tot (proj₁ (past op init rx₁)) ≡ t → Dec (EndTot rx₁ q)
      pos zero    eq = no λ (_ , _ , e) → 0≢1+n (trans (sym eq) e)
      pos (suc k) eq = yes (a , k , eq)

  -- THE SOURCE MEETS THE CLOSER'S `outerDone` BEFORE ITS END, unless
  -- exempt.
  end-met : ∀ {Q} → M Q end → ¬ Ex cs′ Q → ¬ ¬ Σ Pos λ z → Σ Pos λ n → M z (out (odx n)) × z ≺ Q
  end-met x nx with done-before-end x
  ... | inj₁ (zs , refl) = ⊥-elim (nx (here (subst T (sym (inside-++ P P zs (inside-self P))) tt , rootOf-ext P zs)))
  ... | inj₂ g = g

  -- Rows under one position share its instant and its name.
  ⊑-inst : ∀ {y x} → y ⊑ x → instantOf x ≡ instantOf y
  ⊑-inst {y} (vs , refl) = inst-⊕ y vs

  ⊑-name : ∀ {y x} → y ⊑ x → nameOf x ≡ nameOf y
  ⊑-name u = cong (λ I → nm (I ∙ [])) (⊑-inst u)

  -- AN EXEMPT ROW UNDER WHAT LIES PAST EVERY EXEMPT BURST lies in the
  -- burst of everything under it.
  ex-span : ∀ {w y Q} → w ⊑ y → w ⊑ Q → P ≺ w → Ex cs′ y → Ex cs′ Q
  ex-span {w} {y} {Q} wy wQ Pw = go cs′ under-P
    where
      one : ∀ {d} → d ≼ P → Sync d y → Sync d Q
      one {d} dP (ins , _) with ⊑-cmp d w (inside-⊑ d y ins) wy
      ... | inj₁ dw = let (zs , e) = ⊑-trans dw wQ in ⊑-inside (zs , e) , trans (cong rootOf e) (rootOf-ext d zs)
      ... | inj₂ wd = ⊥-elim (≺-irrefl {P} (≺-≼-≺ {P} {d} {P} (≺-≼-≺ {P} {w} {d} Pw (⊑-≼ wd)) dP))

      go : ∀ ds → (∀ {d} → d ∈ ds → d ≼ P) → Any (λ d → Sync d y) ds → Any (λ d → Sync d Q) ds
      go (d ∷ ds) b (here sy) = here (one (b (here refl)) sy)
      go (d ∷ ds) b (there a) = there (go ds (λ i → b (there i)) a)

  -- THE LAST `laneDone` IS IN THE END'S INSTANT, AND UNEXEMPT.
  last-span : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → ¬ Ex cs′ Q → (L : Last r₂)
            → ¬ ¬ (instantOf (Last.dl L) ≡ instantOf Q × ¬ Ex cs′ (Last.dl L))
  last-span r₁ {z} {n} {r₂} {Q} {rx₂} mt nx L κ = end-span r₁ mt nx L λ (w , wQ , wd , Pw) →
    let wdl = sub-between wQ wd (≺→≼ {dl} {Q} (met-before (r₁ ++ (z , out (odx n)) ∷ r₂) mt in-dl))
    in κ (trans (⊑-inst wdl) (sym (⊑-inst wQ)) , λ e → nx (ex-span wdl wQ Pw e))
    where
      open Last L

      in-dl : (dl , out (done-x kd nl)) ∈ (r₁ ++ (z , out (odx n)) ∷ r₂)
      in-dl = ∈-++⁺ʳ r₁ (there (subst (_ ∈_) (sym split-l) (∈-++⁺ʳ pre (here refl))))

  -- NO OVER OF AN END'S INSTANT PRECEDES IT.
  over-before : ∀ {Q k b n′} → Early Q → M k (out (just (inj₁ (b , instEmit (mark over) n′)))) → k ≺ Q → instantOf k ≡ instantOf Q → ⊥
  over-before {Q} {k} eQ mk kQ ik =
    let (v , ok′) = late mk
        rq = cong (_∙ []) ik
        (qo , _) = eQ (subst Valued rq v)
    in ≺-absurd {k} {Q} kQ (≺-≼-≺ {Q} {opos (rootOf Q)} {k} qo (subst (λ r → opos r ≼ k) rq (⊑-≼ ok′)))

  -- THE LAST `laneDone`, UNEXEMPT AND IN THE END'S INSTANT, finds the
  -- scan at its instant, and leaves routes held: past the closer's mark
  -- and before the end, no over of its instant precedes it.
  last-state : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → (L : Last r₂)
             → ¬ Ex cs (Last.dl L) → instantOf (Last.dl L) ≡ instantOf Q
             → Flat.at (proj₁ (past op init (r₁ ++ (z , out (odx n)) ∷ Last.pre L))) ≡ nameOf (Last.dl L)
             × ¬ Flat.held (proj₁ (past op init (r₁ ++ (z , out (odx n)) ∷ Last.pre L)))
                 + Last.kd L ⊓ Flat.lanes (proj₁ (past op init (r₁ ++ (z , out (odx n)) ∷ Last.pre L))) ≡ 0
  last-state r₁ {z} {n} {r₂} {Q} {rx₂} mt L nd il = done-state ra post mt₂ nd ovf (z , n , mz , zd)
    where
      open Last L

      rx₁ ra : List Row
      rx₁ = r₁ ++ (z , out (odx n)) ∷ r₂
      ra  = r₁ ++ (z , out (odx n)) ∷ pre

      rx≡ : rx₁ ≡ ra ++ (dl , out (done-x kd nl)) ∷ post
      rx≡ = trans (cong (λ w → r₁ ++ (z , out (odx n)) ∷ w) split-l) (sym (++-assoc r₁ ((z , out (odx n)) ∷ pre) ((dl , out (done-x kd nl)) ∷ post)))

      mt₂ : Met M (ra ++ (dl , out (done-x kd nl)) ∷ (post ++ (Q , end) ∷ rx₂))
      mt₂ = subst (Met M) (trans (cong (_++ (Q , end) ∷ rx₂) rx≡) (++-assoc ra ((dl , out (done-x kd nl)) ∷ post) ((Q , end) ∷ rx₂))) mt

      mz : M z (out (odx n))
      mz = proj₁ (run-row∈ mt (∈-++⁺ˡ (∈-++⁺ʳ r₁ (here refl))))

      zd : z ≺ dl
      zd = met-before ra mt₂ (∈-++⁺ʳ r₁ (here refl))

      in-ra : ∀ {x} → x ∈ ra → x ∈ rx₁
      in-ra i = subst (_ ∈_) (sym rx≡) (∈-++⁺ˡ i)

      ovf : ∀ {k b n′} → (k , out (just (inj₁ (b , instEmit (mark over) n′)))) ∈ ra → instantOf k ≡ instantOf dl → ⊥
      ovf i ik = over-before (ends (proj₁ (run-row∈ mt (∈-++⁺ʳ rx₁ (here refl))))) (proj₁ (run-row∈ mt (∈-++⁺ˡ (in-ra i))))
                   (met-before rx₁ mt (in-ra i)) (trans ik il)

  -- THE LAST `laneDone` FINDS THE FLATMAP ENDING WITH IT, or a lane
  -- queued: the closer's mark has finished the scan, and a lane still
  -- running past it would end in a later `laneDone` before the end.
  last-keeps : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → Unstopped Q → (L : Last r₂)
             → Keeps (nameOf Q) (proj₁ (past op init (r₁ ++ (z , out (odx n)) ∷ Last.pre L))) (done-x (Last.kd L) (Last.nl L))
  last-keeps r₁ {z} {n} {r₂} {Q} {rx₂} mt nu L = keep (Flat.queue (proj₁ (past op init ra)) ≟ℕ 0)
    where
      open Last L

      ra rb : List Row
      ra = r₁ ++ (z , out (odx n)) ∷ pre
      rb = ra ++ [ (dl , out (done-x kd nl)) ]

      rx≡ : r₁ ++ (z , out (odx n)) ∷ r₂ ≡ rb ++ post
      rx≡ = trans (cong (λ w → r₁ ++ (z , out (odx n)) ∷ w) split-l)
              (trans (sym (++-assoc r₁ ((z , out (odx n)) ∷ pre) ((dl , out (done-x kd nl)) ∷ post)))
                     (sym (++-assoc ra [ (dl , out (done-x kd nl)) ] post)))

      mtb : Met M ((rb ++ post) ++ (Q , end) ∷ rx₂)
      mtb = subst (λ w → Met M (w ++ (Q , end) ∷ rx₂)) rx≡ mt

      mc : Σ Pos λ h → Σ _ λ e → Σ (List Row) λ t → Met M (rb ++ (h , e) ∷ t)
      mc = met-at rb post mtb

      mtc : Met M (rb ++ (proj₁ mc , proj₁ (proj₂ mc)) ∷ proj₁ (proj₂ (proj₂ mc)))
      mtc = proj₂ (proj₂ (proj₂ mc))

      ne : ∀ {c} → (c , end) ∈ ra → ⊥
      ne = no-end rb mtc ra refl

      ne₁ : ∀ {c} → (c , end) ∈ r₁ → ⊥
      ne₁ = no-end rb mtc r₁ (++-assoc r₁ ((z , out (odx n)) ∷ pre) [ (dl , out (done-x kd nl)) ])

      fin : Flat.finished (proj₁ (past op init ra)) ≡ true
      fin = subst (λ o → Flat.finished (proj₁ o) ≡ true) (sym (past-app op init r₁ ne₁))
              (past-fin op (react op (past op init r₁) (odx n)) pre (react-done op (past op init r₁) closeB n))

      no-dm : ∀ {q} → Any (DoneMark q) post → ⊥
      no-dm a with find a
      ... | _ , i , (_ , _ , _ , _ , _ , refl , _) = quiet i

      act0 : Flat.active (proj₁ (past op init rb)) ≡ 0
      act0 = decidable-stable (Flat.active (proj₁ (past op init rb)) ≟ℕ 0) λ nz →
        act-live rb mtc nz λ (q , lv) → live-done rb post mtb nu (∈-++⁺ˡ (∈-++⁺ʳ r₁ (here refl))) lv no-dm

      keep : Dec (Flat.queue (proj₁ (past op init ra)) ≡ 0) → Keeps (nameOf Q) (proj₁ (past op init ra)) (done-x kd nl)
      keep (no q)  = inj₁ q
      keep (yes _) = inj₂ (fin , trans (sym (past-active op init ra (dl , out (done-x kd nl)) ne)) act0)

  -- THE LAST `laneDone` FINDS THE SCAN AT THE END'S INSTANT.
  last-at : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → ¬ Ex cs′ Q → (L : Last r₂)
          → instantOf (Last.dl L) ≡ instantOf Q × ¬ Ex cs′ (Last.dl L)
          → Flat.at (proj₁ (past op init (r₁ ++ (z , out (odx n)) ∷ Last.pre L))) ≡ nameOf Q
  last-at r₁ mt nx L (il , nd) =
    trans (proj₁ (last-state r₁ mt L (λ e → nd (there (there (there (there (there e)))))) il)) (cong (λ I → nm (I ∙ [])) il)

  -- THE LAST `laneDone` LEAVES ROUTES HELD.
  last-holds : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → ¬ Ex cs′ Q → (L : Last r₂)
             → instantOf (Last.dl L) ≡ instantOf Q × ¬ Ex cs′ (Last.dl L)
             → ¬ Flat.held (proj₁ (past op init (r₁ ++ (z , out (odx n)) ∷ Last.pre L)))
                 + Last.kd L ⊓ Flat.lanes (proj₁ (past op init (r₁ ++ (z , out (odx n)) ∷ Last.pre L))) ≡ 0
  last-holds r₁ mt nx L (il , nd) =
    proj₂ (last-state r₁ mt L (λ e → nd (there (there (there (there (there e)))))) il)

  -- THE CLOSER SENDS ONE `outerDone`: its branch is subscribed at one
  -- place, and the mark lies one fixed step under the outer's one end.
  od-one : ∀ {k z n n′} → M k (out (odx n)) → M z (out (odx n′)) → k ≡ z
  od-one mk mz with hot-out (close-sub tk env′ m P mk) | hot-out (close-sub tk env′ m P mz)
  ... | _ , σk , _ , refl | _ , σz , _ , refl with CD.done-at (proj₁ σk) (_ , refl) | CD.done-at (proj₁ σz) (_ , refl)
  ...   | _ , ry , refl | _ , ry′ , refl with end-uniq I₁ (proj₁ ry) (proj₁ ry′)
  ...     | refl = refl

  -- A LANE'S END THAT FINDS A LANE QUEUED, OR THE FLATMAP ENDING WITH
  -- IT, keeps the instant and holds the routes it hands.
  ended-keeps : ∀ k n′ (s : Flat Pos) → ¬ Flat.queue s ≡ 0 ⊎ (Flat.finished s ≡ true × Flat.active s ≡ 0)
              → Flat.held (proj₁ (ended {B} k n′ s)) ≡ Flat.held s + k × Flat.at (proj₁ (ended {B} k n′ s)) ≡ Flat.at s
                × Flat.dead (proj₁ (ended {B} k n′ s)) ≡ Flat.dead s
  ended-keeps k n′ s kp with isZero (Flat.queue s) in e
  ... | false = refl , refl , refl
  ... | true with Flat.finished s ∧ isZero (Flat.active s) in e₂
  ...   | true  = refl , refl , refl
  ...   | false = ⊥-elim (keeps-no (Flat.queue s) (Flat.finished s) (Flat.active s) e e₂ kp)
    where
      keeps-no : ∀ q f a → isZero q ≡ true → f ∧ isZero a ≡ false → ¬ q ≡ 0 ⊎ (f ≡ true × a ≡ 0) → ⊥
      keeps-no zero    _     _       _  _  (inj₁ qn)          = qn refl
      keeps-no zero    true  zero    _  () (inj₂ _)
      keeps-no zero    false _       _  _  (inj₂ (() , _))
      keeps-no zero    true  (suc _) _  _  (inj₂ (_ , ()))
      keeps-no (suc _) _     _       () _  _

  -- WITH A LANE RUNNING OR QUEUED AT THE CLOSER'S `outerDone`, a lane
  -- ends past it, so a last one does.
  last-done : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → Unstopped Q
            → Idle r₁ ≡ false → ¬ ¬ Last r₂
  last-done r₁ mt nu h κ =
    busy-done r₁ mt nu (busy (Flat.active (proj₁ (past op init r₁))) (Flat.queue (proj₁ (past op init r₁))) h) λ a →
      last-of r₁ mt nu (Any.map done-turn a) κ
    where
      busy : ∀ a q → isZero a ∧ isZero q ≡ false → ¬ a ≡ 0 ⊎ ¬ q ≡ 0
      busy zero    zero    ()
      busy (suc _) _       _ = inj₁ λ ()
      busy zero    (suc _) _ = inj₂ λ ()

  -- A count not none is one at least.
  suc-of : ∀ {j} → ¬ j ≡ 0 → Σ ℕ λ i → j ≡ suc i
  suc-of {zero}  nz = ⊥-elim (nz refl)
  suc-of {suc i} _  = i , refl

  -- No routes at all, none held.
  held-none : ∀ s → tot s ≡ 0 → Flat.held s ≡ 0
  held-none s t0 = m+n≡0⇒n≡0 (Flat.outer s + Flat.lanes s) (m+n≡0⇒m≡0 (Flat.outer s + Flat.lanes s + Flat.held s) t0)

  -- THE ROUTES THE LAST `laneDone` FINDS AT ITS INSTANT STAY HELD TO THE
  -- END: it finds the flatMap ending with it or a lane queued, so holds
  -- them; past it nothing turns, and nothing read asks them back.
  last-held : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → Unstopped Q → (L : Last r₂)
            → instantOf (Last.dl L) ≡ instantOf Q
            → Flat.at (proj₁ (past op init (r₁ ++ (z , out (odx n)) ∷ Last.pre L))) ≡ nameOf Q
            → ¬ Flat.held (proj₁ (past op init (r₁ ++ (z , out (odx n)) ∷ Last.pre L)))
                + Last.kd L ⊓ Flat.lanes (proj₁ (past op init (r₁ ++ (z , out (odx n)) ∷ Last.pre L))) ≡ 0
            → ∀ w {w′} → Last.post L ≡ w ++ w′
            → EndTot ((r₁ ++ (z , out (odx n)) ∷ Last.pre L) ++ (Last.dl L , out (done-x (Last.kd L) (Last.nl L))) ∷ w) Q
  last-held r₁ {z} {n} {r₂} {Q} {rx₂} mt nu L il at-a held-a w {w′} eqw =
    subst (λ S′ → Flat.at (proj₁ S′) ≡ N) (sym past≡) (at-on op N o w named-w at-o)
    , suc-of (λ t0 → held-on op N o w along-w at-o held-o lv-w (subst (λ S′ → Flat.held (proj₁ S′) ≡ 0) past≡ (held-none (proj₁ (past op init rw)) t0)))
    where
      open Last L

      rx₁ : List Row
      rx₁ = r₁ ++ (z , out (odx n)) ∷ r₂

      mx : Met M rx₁
      mx = run-prefix rx₁ mt

      eQ : Early Q
      eQ = ends (proj₁ (run-row∈ mt (∈-++⁺ʳ rx₁ (here refl))))

      N : Pos
      N = nameOf Q

      xd : Maybe (Input B)
      xd = done-x kd nl

      ra : List Row
      ra = r₁ ++ (z , out (odx n)) ∷ pre

      S : Flat Pos
      S = proj₁ (past op init ra)

      o : Out B
      o = react op (past op init ra) xd

      rx≡ : rx₁ ≡ ra ++ (dl , out xd) ∷ post
      rx≡ = trans (cong (λ w → r₁ ++ (z , out (odx n)) ∷ w) split-l) (sym (++-assoc r₁ ((z , out (odx n)) ∷ pre) ((dl , out xd) ∷ post)))

      rw : List Row
      rw = ra ++ (dl , out xd) ∷ w

      wq : rx₁ ≡ rw ++ w′
      wq = trans rx≡ (trans (cong (λ v → ra ++ (dl , out xd) ∷ v) eqw) (sym (++-assoc ra ((dl , out xd) ∷ w) w′)))

      mw : Met M rw
      mw = run-prefix rw (subst (Met M) wq mx)

      past≡ : past op init rw ≡ past op o w
      past≡ = past-split op init ra (λ a₁ a₂ eq → end-last I-M a₁ (subst (Met M) eq mw))

      ek = ended-keeps (kd ⊓ Flat.lanes S) nl (record S { active = Flat.active S ∸ 1 ; lanes = Flat.lanes S ∸ kd ; dead = true })
             (last-keeps r₁ mt nu L)

      at-o : Flat.at (proj₁ o) ≡ N
      at-o = trans (proj₁ (proj₂ ek)) at-a

      held-o : ¬ Flat.held (proj₁ o) ≡ 0
      held-o e = held-a (trans (sym (proj₁ ek)) e)

      mt₂ : Met M (ra ++ (dl , out xd) ∷ (post ++ (Q , end) ∷ rx₂))
      mt₂ = subst (Met M) (trans (cong (_++ (Q , end) ∷ rx₂) rx≡) (++-assoc ra ((dl , out xd) ∷ post) ((Q , end) ∷ rx₂))) mt

      ne-rx : ∀ {c} → (c , end) ∈ rx₁ → ⊥
      ne-rx j with ∈-∃++ j
      ... | a₁ , a₂ , e = nonnil a₂ (end-last I-M a₁ (subst (Met M) (trans (cong (_++ (Q , end) ∷ rx₂) e) (++-assoc a₁ _ _)) mt))
        where
          nonnil : ∀ (a : List Row) {x ys} → a ++ x ∷ ys ≡ [] → ⊥
          nonnil []      ()
          nonnil (_ ∷ _) ()

      in-rx : ∀ {k e} → (k , e) ∈ post → (k , e) ∈ rx₁
      in-rx i = subst (_ ∈_) (sym rx≡) (∈-++⁺ʳ ra (there i))

      dk : ∀ {k e} → (k , e) ∈ post → dl ≺ k
      dk i with run-tail ra mt₂
      ... | _ ∷ᴿ rn = run-after rn (∈-++⁺ˡ i)

      inst-b : ∀ {k e} → (k , e) ∈ post → instantOf k ≡ instantOf Q
      inst-b {k} i = trans (btw dl k Q (dk i) (met-before rx₁ mt (in-rx i)) il) il

      name-b : ∀ {k x} → (k , out x) ∈ post → Names N x
      name-b {x = x} i = names-of x λ { refl → trans (named (proj₁ (run-row∈ mx (in-rx i)))) (cong (λ w → nm (w ∙ [])) (inst-b i)) }

      named-b : ∀ r {q x} r′ → post ≡ r ++ (q , out x) ∷ r′ → Names N x
      named-b r r′ eq = name-b (subst (_ ∈_) (sym eq) (∈-++⁺ʳ r (here refl)))

      along : Along op N o post
      along r {q} {x} r′ eq = keeps x (quiet i) (name-b i)
        where
          i : (q , out x) ∈ post
          i = subst (_ ∈_) (sym eq) (∈-++⁺ʳ r (here refl))

          ner : ∀ {c} → (c , end) ∈ r → ⊥
          ner j = ne-rx (in-rx (subst (_ ∈_) (sym eq) (∈-++⁺ˡ j)))

          nsr : ∀ {q′ b n′} → (q′ , out (just (inj₁ (b , instEmit (mark laneStart) n′)))) ∈ r → ⊥
          nsr j = quiet (subst (_ ∈_) (sym eq) (∈-++⁺ˡ j))

          keeps : ∀ x′ → Quiet x′ → Names N x′ → Keeps N (proj₁ (past op o r)) x′
          keeps nothing                                            _  _  = tt
          keeps (just (inj₂ _))                                    _  _  = tt
          keeps (just (inj₁ (_ , instEmit (value _) _)))           _  _  = tt
          keeps (just (inj₁ (_ , instEmit (mark begin) _)))        _  nb = nb
          keeps (just (inj₁ (_ , instEmit (mark (laneDone _)) _))) () _
          keeps (just (inj₁ (_ , instEmit (mark burstEnd) _)))     _  _  = past-dies op o r ner nsr (proj₂ (proj₂ ek))
          keeps (just (inj₁ (_ , instEmit (mark stop) _)))         _  _  = tt
          keeps (just (inj₁ (_ , instEmit (mark over) _)))         _  _  = tt
          keeps (just (inj₁ (_ , instEmit (mark outerOpen) _)))    _  _  = tt
          keeps (just (inj₁ (_ , instEmit (mark outerClose) _)))   _  _  = tt
          keeps (just (inj₁ (_ , instEmit (mark laneStart) _)))    () _
          keeps (just (inj₁ (_ , instEmit (mark outerDone) _)))    _  _  = tt
          keeps (just (inj₁ (_ , instEmit (mark subscribed) _)))   _  _  = tt
          keeps (just (inj₁ (_ , instEmit (mark completed) _)))    _  _  = tt

      lv : ∀ {Y : Set} → OverIn post → Y
      lv (r , k , b , n′ , r′ , eq) =
        let i = subst (_ ∈_) (sym eq) (∈-++⁺ʳ r (here refl))
        in ⊥-elim (over-before eQ (proj₁ (run-row∈ mx (in-rx i))) (met-before rx₁ mt (in-rx i)) (inst-b i))

      in-w : ∀ r {q x} r′ → w ≡ r ++ (q , out x) ∷ r′ → post ≡ r ++ (q , out x) ∷ (r′ ++ w′)
      in-w r r′ eq = trans eqw (trans (cong (_++ w′) eq) (++-assoc r _ w′))

      named-w : ∀ r {q x} r′ → w ≡ r ++ (q , out x) ∷ r′ → Names N x
      named-w r r′ eq = named-b r (r′ ++ w′) (in-w r r′ eq)

      along-w : Along op N o w
      along-w r r′ eq = along r (r′ ++ w′) (in-w r r′ eq)

      lv-w : OverIn w → Flat.spent (proj₁ (past op o w)) ≡ false
      lv-w (r , k , b , n′ , r′ , eq) = lv (r , k , b , n′ , r′ ++ w′ , in-w r r′ eq)

  -- THE LAST `laneDone`'S ROUTES STAY HELD TO THE END: past it, at every
  -- point before the source's end, the scan counts a route of the end's
  -- instant, nothing read past it asking them back.
  last-on : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → ¬ Ex cs′ Q → (L : Last r₂)
          → instantOf (Last.dl L) ≡ instantOf Q × ¬ Ex cs′ (Last.dl L)
          → ∀ w {w′} → Last.post L ≡ w ++ w′
          → EndTot ((r₁ ++ (z , out (odx n)) ∷ Last.pre L) ++ (Last.dl L , out (done-x (Last.kd L) (Last.nl L))) ∷ w) Q
  last-on r₁ mt nx L sp = last-held r₁ mt (off-ex nx) L (proj₁ sp) (last-at r₁ mt nx L sp) (last-holds r₁ mt nx L sp)

  -- WITH A LANE RUNNING OR QUEUED AT THE CLOSER'S `outerDone`, the end
  -- still finds a route the scan counts: the lanes' last `laneDone`, past
  -- the mark, leaves routes held, and nothing read past it asks them back.
  end-busy : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → ¬ Ex cs′ Q
           → Idle r₁ ≡ false → EndTot (r₁ ++ (z , out (odx n)) ∷ r₂) Q
  end-busy r₁ {z} {n} {r₂} {Q} {rx₂} mt nx h =
    decidable-stable (end-tot? rx₁ Q) λ ¬e → last-done r₁ mt (off-ex nx) h λ L → last-span r₁ mt nx L λ sp → ¬e (from-last L sp)
    where
      rx₁ : List Row
      rx₁ = r₁ ++ (z , out (odx n)) ∷ r₂

      from-last : (L : Last r₂) → instantOf (Last.dl L) ≡ instantOf Q × ¬ Ex cs′ (Last.dl L) → EndTot rx₁ Q
      from-last L sp = subst (λ r → EndTot r Q) (sym rx≡) (last-on r₁ mt nx L sp post (sym (++-identityʳ post)))
        where
          open Last L

          rx≡ : rx₁ ≡ (r₁ ++ (z , out (odx n)) ∷ pre) ++ (dl , out (done-x kd nl)) ∷ post
          rx≡ = trans (cong (λ w → r₁ ++ (z , out (odx n)) ∷ w) split-l) (sym (++-assoc r₁ ((z , out (odx n)) ∷ pre) ((dl , out (done-x kd nl)) ∷ post)))

  -- THE OUTER'S RUN TO ITS END: all it shows, met before the closer's
  -- `outerDone`, then its end under the mark.
  record OuterRan (r₁ : List Row) (z : Pos) : Set where
    field
      y   : Pos
      ry  : σ₁ y end
      yz  : y ⊑ z
      rs  : List (Pos × Ev (IE A))
      pr  : BProj outerB (opening {A} {B}) OS.J r₁ rs
      ran : Met σ₁ (rs ++ (y , end) ∷ [])

  outer-ran : ∀ r₁ {z n rx₂} → Met M (r₁ ++ (z , out (odx n)) ∷ rx₂) → M z (out (odx n)) → OuterRan r₁ z
  outer-ran r₁ {z} mt mz = record { y = y ; ry = ry ; yz = yz ; rs = rs₀ ; pr = pr₀ ; ran = ran }
    where
      -- The outer's end, under the mark.
      zc = close-sent mz
      z₀ = proj₁ zc
      w′ = proj₁ (proj₂ zc)
      σz = proj₁ (proj₂ (proj₂ zc))
      zeq : z ≡ z₀ ⊕ [ sub w′ ]
      zeq = proj₂ (proj₂ (proj₂ zc))

      du = CD.done-under (proj₁ σz) (_ , refl)
      y = proj₁ du
      ry : σ₁ y end
      ry = proj₁ (proj₂ du)
      yz₀ : y ⊑ z₀
      yz₀ = proj₂ (proj₂ du)

      yz : y ⊑ z
      yz = ⊑-trans yz₀ ([ sub w′ ] , zeq)

      y≺z : y ≺ z
      y≺z = subst (y ≺_) (sym zeq) (≼-≺-≺ {y} {z₀} {z₀ ⊕ [ sub w′ ]} (⊑-≼ yz₀) (≺-ext z₀ []))

      -- The outer met all it shows before the mark, then ended.
      next = outer-next r₁ mt
      rs₀ = proj₁ next
      pr₀ = proj₁ (proj₂ next)
      rσ₀ = proj₁ (proj₂ (proj₂ next))
      w₀ = proj₁ (proj₂ (proj₂ (proj₂ next)))
      wz = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ next))))
      nxt = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ next)))))))

      yw : y ≼ w₀
      yw = [ (λ e → subst (y ≼_) (sym e) (⊑-≼ yz))
           , (λ e → [ ⊑-≼ , (λ ye → ⊥-elim (≺-irrefl {y} (subst (y ≺_) (trans e (sym ye)) y≺z))) ]′ (⊑-snoc w₀ (subst (y ⊑_) e yz))) ]′ wz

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
      ran = run-++ rσ₀ ((((ry , λ rc → proj₂ ry (proj₁ rc)) , few-σ₁ ry tt) , tt , after-y _ refl , least) ∷ᴿ []ᴿ)

  -- THE OUTER'S OWN ROUTE: with no lane running or queued at the
  -- closer's `outerDone`, the outer's route of the instant, which the
  -- outer's end left counted, stays counted at every point to the
  -- source's end.
  end-idle-by : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → M z (out (odx n)) → z ≺ Q
              → (∀ (R : OuterRan r₁ z) → Σ ℕ λ k → cnt (OuterRan.rs R) ≡ (nameOf (OuterRan.y R) , suc k))
              → Idle r₁ ≡ true → instantOf z ≡ instantOf Q
              → ∀ w {w′} → r₂ ≡ w ++ w′ → EndTot (r₁ ++ (z , out (odx n)) ∷ w) Q
  end-idle-by r₁ {z} {n} {r₂} {Q} {rx₂} mt mz zq cvr h izQ w {w′} eqw =
    let S = proj₁ (past op init (r₁ ++ (z , out xz) ∷ w))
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

      OR : OuterRan r₁ z
      OR = outer-ran r₁ mt₁ mz
      open OuterRan OR using (y; ry; yz; ran) renaming (rs to rs₀; pr to pr₀)

      nzQ : nameOf z ≡ nameOf Q
      nzQ = cong (λ I → nm (I ∙ [])) izQ

      no-over : ∀ {k b n′} → M k (out (just (inj₁ (b , instEmit (mark over) n′)))) → k ≺ Q → instantOf k ≡ instantOf Q → ⊥
      no-over = over-before eQ

      cv : ∀ {rs′} → _ → Met σ₁ rs′ → Σ _ λ rs → _ × Σ ℕ λ k → _
      cv _ _ =
        let (k , cov) = cvr OR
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

      rw : List Row
      rw = r₁ ++ (z , out xz) ∷ w

      wq : r₁ ++ (z , out xz) ∷ r₂ ≡ rw ++ w′
      wq = trans (cong (λ v → r₁ ++ (z , out xz) ∷ v) eqw) (sym (++-assoc r₁ ((z , out xz) ∷ w) w′))

      mw : Met M rw
      mw = run-prefix rw (subst (Met M) wq mx)

      calm-w : ∀ {k x} → (k , out x) ∈ w → Calm N x
      calm-w i = calm (subst (_ ∈_) (sym eqw) (∈-++⁺ˡ i))

      split≡ : past op init rw ≡ past op (react op (past op init r₁) xz) w
      split≡ = past-split op init r₁ (λ a₁ a₂ eq → end-last I-M a₁ (subst (Met M) eq mw))

      up : Up N (proj₁ (past op init rw))
      up = let (a , k , o) = at-z
             in subst (λ o′ → Up N (proj₁ o′)) (sym split≡)
                  (past-up op (react op (past op init r₁) xz) w calm-w (done-up op (past op init r₁) {closeB} n h (trans a nzQ , k , o)))


  -- Outside the exempt instants, the outer's run to its end covers its
  -- instant.
  end-idle : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → M z (out (odx n)) → z ≺ Q
           → ¬ Ex cs′ Q → Idle r₁ ≡ true → (Σ Pos λ y → σ₁ y end × y ⊑ Q)
           → ∀ w {w′} → r₂ ≡ w ++ w′ → EndTot (r₁ ++ (z , out (odx n)) ∷ w) Q
  end-idle r₁ {z} {Q = Q} mt mz zq nx h und = end-idle-by r₁ mt mz zq cvr h izQ
    where
      izQ : instantOf z ≡ instantOf Q
      izQ = let (y , ry , yz) = y-mark mz
                (y′ , ry′ , u) = und
            in trans (⊑-inst yz) (sym (⊑-inst (subst (_⊑ Q) (end-uniq I₁ (proj₁ ry′) (proj₁ ry)) u)))

      cvr : ∀ (R : OuterRan r₁ z) → Σ ℕ λ k → cnt (OuterRan.rs R) ≡ (nameOf (OuterRan.y R) , suc k)
      cvr R = Held.covered H₁ (σ₁-run (OuterRan.ran R)) (OuterRan.rs R) [] refl c-end λ e →
        let (y′ , ry′ , u) = und
            yQ = subst (_⊑ Q) (end-uniq I₁ (proj₁ ry′) (proj₁ (OuterRan.ry R))) u
        in nx (subst (Ex cs′) (sym (proj₂ yQ)) (ex-below (proj₁ yQ) e))

  -- AN END SPLIT AT THE CLOSER'S MARK: busy, or idle with the end under
  -- the outer's.
  end-mark : ∀ rx₁ {Q rx₂} → Met M (rx₁ ++ (Q , end) ∷ rx₂) → ¬ Ex cs′ Q
           → (∀ r₁ {z n r₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → Idle r₁ ≡ true
              → Σ Pos λ y → σ₁ y end × y ⊑ Q)
           → EndTot rx₁ Q
  end-mark rx₁ {Q} mt nx und =
    decidable-stable (end-tot? rx₁ Q) λ ¬e → end-met (proj₁ (run-row∈ mt (∈-++⁺ʳ rx₁ (here refl)))) nx λ (_ , _ , mz , zq) → ¬e (at-mark mz zq)
    where
      at-mark : ∀ {z n} → M z (out (odx n)) → z ≺ Q → EndTot rx₁ Q
      at-mark mz zq with run-catch rx₁ mt mz tt tt zq
      ... | r₁ , r₂ , e″ , refl with InvAt.func I-M (proj₁ (run-row∈ mt (∈-++⁺ˡ (∈-++⁺ʳ r₁ (here refl))))) mz
      ...   | refl with Idle r₁ in h
      ...     | false = end-busy r₁ mt nx h
      ...     | true  = end-idle r₁ mt mz zq nx h (und r₁ mt h) _ (sym (++-identityʳ _))

  -- THE SOURCE'S END LIES UNDER THE OUTER'S, unless exempt, when no lane
  -- runs or is queued at the closer's mark: the scan's own end lies in its
  -- subscription's burst; a lane's under the outer's, its lanes done; the
  -- closer's under the outer's.
  end-under : ∀ rx₁ {q rx₂} → Met M (rx₁ ++ (q , end) ∷ rx₂) → ¬ Ex cs′ q
            → ∀ r₁ {z n r₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (q , end) ∷ rx₂) → Idle r₁ ≡ true
            → Σ Pos λ y → σ₁ y end × y ⊑ q
  end-under rx₁ mt nx with m-rows (proj₁ (run-row∈ mt (∈-++⁺ʳ rx₁ (here refl)))) tt
  ... | under {zs} = ⊥-elim (nx (here (subst T (sym (inside-++ P P zs (inside-self P))) tt , rootOf-ext P zs)))
  ... | done (b-lane y)  = λ r₁ mt′ h → lanes-under r₁ mt′ y (proj₁ (both-zero _ _ h)) (proj₂ (both-zero _ _ h))
  ... | done {zs = zs} (b-close {c = c₂} {w = w} y) = λ _ _ _ → under-close
    where
      under-close : Σ Pos λ y′ → σ₁ y′ end × y′ ⊑ (c₂ ⊕ [ sub w ] ⊕ zs)
      under-close with close-at y
      ... | inj₁ (y′ , ry′ , u) = y′ , ry′ , ⊑-trans u ([ sub w ] L.++ zs , ⊕-assoc c₂ [ sub w ] zs)
      ... | inj₂ u = ⊥-elim (nx (let (vs , e) = ⊑-trans u ([ sub w ] L.++ zs , ⊕-assoc c₂ [ sub w ] zs) in subst (Ex cs′) (sym e) (ex-p₀ vs)))

  -- THE END FINDS A ROUTE THE SCAN COUNTS, of its instant, unless exempt:
  -- past a branch's end, that branch's route.
  end-tot : ∀ rx₁ {q rx₂} → Met M (rx₁ ++ (q , end) ∷ rx₂) → ¬ Ex cs′ q → EndTot rx₁ q
  end-tot rx₁ mt nx = end-mark rx₁ mt nx (end-under rx₁ mt nx)

  end-open : ∀ rx₁ {q rx₂} → Met M (rx₁ ++ (q , end) ∷ rx₂) → ¬ Ex cs′ q
           → Σ ℕ λ k → from r₀ (outRows op init rx₁) ≡ (nameOf q , suc k)
  end-open rx₁ mt ne =
    let (a≡ , k , e) = end-tot rx₁ mt ne
    in k , ×-≡,≡→≡ (trans (inv-at (inv-past op rx₁)) a≡ , trans (exact-past op rx₁ (nocb rx₁ mt)) e)
