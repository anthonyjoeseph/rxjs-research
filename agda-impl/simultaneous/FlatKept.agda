{-# OPTIONS --guardedness #-}

-- THE SCAN KEEPS A BEGIN IT SENT UP TO A ROW IT LEAVES ON (`KeptComb`),
-- given that past any cut of the source's run between the begin's row and
-- the row's own, the scan's counters hold something of the instant
-- (`Kept`).  A count of nothing past the begin is the counters' empty at
-- the step laying out the next row (`zero-tot`), or at a re-begin of the
-- instant before the row; either cut lies between the two rows.  Neither
-- reads a branch's held stream, so neither exempts an instant.
--
-- A scan is spent only past an over, and an over lies past its instant's
-- over point (`own-spent`), so the cut before a row ahead of that point
-- finds the scan unspent.
module simultaneous.FlatKept where

open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _∸_)
import Data.Nat as ℕ
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Bool using (true; false; _∧_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂; subst)
import Relation.Nullary as Nl

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; DenEnv; Ev; out; end; skip; pin; _≺_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; world-after; _⊑_; ⊑-refl; ⊑-≼; ⊕-injˡ; ⊕-assoc)
open import denotation.Laws.Modulus using (≼-≺-≺; ≺-irrefl; ≺-trans)
open import simultaneous.SObs using (lone; module Elaborate; Flat; Branch; isZero)
open import simultaneous.InstEmit using (instEmit; mark; begin; laneDone; value; over; stop; outerDone; outerOpen; outerClose; laneStart; burstEnd;
  subscribed; completed)
open import simultaneous.Relations using (Met)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (Held; Early; Placed; Valued; opos; nameOf; nm; cnt)
open import simultaneous.Readings using (rootOf)
open import simultaneous.HeldComb using (ev; outRows; init; from; past; lay; lay-in; from-++; laid-in; Laid; laid; ended)
open import simultaneous.FlatSim using (react-sent; tot)
open import simultaneous.FlatLanes using (bump-sp)
open import simultaneous.ScanAbove using (begun-cases; stopped-cases; quiet-keeps; Keeps; cut-keeps; unpark-keeps)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldIdle using (CutLay; cut-lay)
open import simultaneous.Counts using (Shuts)
open import simultaneous.HeldBase using (EnvHeld; IH; Fresh; Leaves; lv-out; root-inst; sandwich)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldSrc using (module CombSrc; Opens)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.HeldShut using (module CombShut; name-stays; first-rise; Rise)
open import simultaneous.EndDrop using (sent-opens; alone-rows)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Input; Out; react; onMark; anew; share; setAt)

-- A SCAN IS SPENT ONLY PAST AN OVER: no other mark sets it, a begin of
-- another instant clears it.
spent-mark : ∀ {B} op b m n (s : Flat Pos) → Flat.spent (proj₁ (onMark {B} op b s m n)) ≡ true → Flat.spent s ≡ true ⊎ m ≡ over
spent-mark op b begin n s e with begun-cases b n s
... | inj₁ (_ , _ , eq)        = inj₁ (subst (λ z → Flat.spent z ≡ true) eq e)
... | inj₂ (inj₁ (_ , _ , eq)) = inj₁ (trans (sym (bump-sp b suc s)) (subst (λ z → Flat.spent z ≡ true) eq e))
... | inj₂ (inj₂ (_ , eq))     = ⊥-elim (f≢t (trans (sym (bump-sp b suc (anew n s))) (subst (λ z → Flat.spent z ≡ true) eq e)))
  where f≢t : false ≡ true → ⊥
        f≢t ()
spent-mark {B} op b stop n s e with stopped-cases {B} b n s (if Flat.spent s then 0 else share b s)
... | inj₁ k = inj₁ (trans (sym (Keeps.sp≡ k)) e)
... | inj₂ k = inj₁ (trans (sym (bump-sp b (_∸ 1) s)) (trans (sym (Keeps.sp≡ k)) e))
spent-mark op b over n s e = inj₂ refl
spent-mark op b outerDone n s e with isZero (Flat.active s) ∧ isZero (Flat.queue s)
... | true  = inj₁ e
... | false = inj₁ (trans (sym (Keeps.sp≡ (cut-keeps (Flat.outer s) n (record s { finished = true ; outer = 0 })))) e)
spent-mark op b outerOpen n s e     = inj₁ (trans (sym (Keeps.sp≡ (quiet-keeps op b outerOpen n s (λ ()) (λ ()) (λ ()) (λ ())))) e)
spent-mark op b outerClose n s e    = inj₁ e
spent-mark op b laneStart n s e     = inj₁ e
spent-mark op b (laneDone k) n s e  = inj₁ (trans (sym (Keeps.sp≡ (quiet-keeps op b (laneDone k) n s (λ ()) (λ ()) (λ ()) (λ ())))) e)
spent-mark op b burstEnd n s e      = inj₁ (trans (sym (Keeps.sp≡ (quiet-keeps op b burstEnd n s (λ ()) (λ ()) (λ ()) (λ ())))) e)
spent-mark op b subscribed n s e    = inj₁ e
spent-mark op b completed n s e     = inj₁ e

OverIn : ∀ {B} → Maybe (Input B) → Set
OverIn {B} x = Σ Branch λ b → Σ Pos λ n → x ≡ just (inj₁ (b , instEmit {A = B} (mark over) n))

spent-react : ∀ {B} op (o : Out B) x → Flat.spent (proj₁ (react op o x)) ≡ true → Flat.spent (proj₁ o) ≡ true ⊎ OverIn x
spent-react op (s , _) (just (inj₁ (b , instEmit (value v) n))) e = inj₁ e
spent-react op (s , _) (just (inj₁ (b , instEmit (mark m) n)))  e =
  [ inj₁ , (λ { refl → inj₂ (b , n , refl) }) ]′ (spent-mark op b m n s e)
spent-react {B} op (s , _) (just (inj₂ (i , r))) e = inj₁ (trans (sym (Keeps.sp≡ (unpark-keeps {B} root (record s { live = setAt i r (Flat.live s) })))) e)
spent-react op (s , _) nothing e = inj₁ e

spent-past : ∀ {B} op (o : Out B) rx → Flat.spent (proj₁ (past op o rx)) ≡ true
           → Flat.spent (proj₁ o) ≡ true ⊎ Σ Pos λ q → Σ (Maybe (Input B)) λ x → OverIn x × (q , out x) ∈ rx
spent-past op o [] e = inj₁ e
spent-past op o ((q , out x) ∷ rx) e with spent-past op (react op o x) rx e
... | inj₂ (q′ , x′ , ov , i) = inj₂ (q′ , x′ , ov , there i)
... | inj₁ e′ with spent-react op o x e′
...   | inj₁ e″ = inj₁ e″
...   | inj₂ ov = inj₂ (q , x , ov , here refl)
spent-past op o ((q , end) ∷ rx) e = inj₁ e
spent-past op o ((q , skip) ∷ rx) e with spent-past op o rx e
... | inj₁ e′ = inj₁ e′
... | inj₂ (q′ , x′ , ov , i) = inj₂ (q′ , x′ , ov , there i)
spent-past op o ((q , pin _) ∷ rx) e with spent-past op o rx e
... | inj₁ e′ = inj₁ e′
... | inj₂ (q′ , x′ , ov , i) = inj₂ (q′ , x′ , ov , there i)

-- A row laid out two steps below a row reads that row.
⊕²-inj : ∀ q q′ {a b c d} → q ⊕ (a ∷ b ∷ []) ≡ q′ ⊕ (c ∷ d ∷ []) → q ≡ q′
⊕²-inj q q′ {a} {b} {c} {d} e =
  ⊕-injˡ q q′ (⊕-injˡ (q ⊕ [ a ]) (q′ ⊕ [ c ]) (trans (⊕-assoc q [ a ] [ b ]) (trans e (sym (⊕-assoc q′ [ c ] [ d ])))))

laid-src : ∀ {B} {op : FlatOp} {o : Out B} {rx y x} → Laid op o rx y (out x) → ∀ {qb j} → y ≡ qb ⊕ (ix 1 ∷ ix j ∷ [])
         → Σ _ λ e → (qb , e) ∈ rx
laid-src (laid rx₁ {q} rx₂ refl _) {qb} eq = _ , subst (λ z → (z , _) ∈ _) (⊕²-inj q qb eq) (∈-++⁺ʳ rx₁ (here refl))

laid-under : ∀ {B} {op : FlatOp} {o : Out B} {rx y e} → Laid op o rx y e → Σ Pos λ q → Σ _ λ e′ → (q , e′) ∈ rx × q ⊑ y
laid-under (laid rx₁ {q} rx₂ {j} refl _) = q , _ , ∈-++⁺ʳ rx₁ (here refl) , (ix 1 ∷ ix j ∷ [] , refl)
laid-under (ended rx₁ {q} rx₂ refl)      = q , end , ∈-++⁺ʳ rx₁ (here refl) , ⊑-refl q

shuts-lv : ∀ {B} {v : IE B} → Leaves (out v) → Shuts v
shuts-lv (lv-out s) = s

module KeptComb (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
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
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (met-before; late; I-M; rP)
  open CombShut m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (out-named; between-N; zero-tot; rebegun)

  St : List (Pos × Ev (Maybe (Input B))) → Flat Pos
  St rx = proj₁ (past op init rx)

  -- A ROW OF THE FLATMAP'S OWN INSTANT AHEAD OF ITS OVER POINT NEVER FINDS
  -- THE SCAN SPENT: an over spent it, and an over lies past that point.
  own-spent : ∀ r₁ {z e rest} → Met M (r₁ ++ (z , e) ∷ rest) → Flat.spent (St r₁) ≡ true → rootOf z ≡ rootOf p
            → (Valued (rootOf p) → z ≺ opos (rootOf p)) → ⊥
  own-spent r₁ {z} mx sp rz zo = [ (λ ()) , over-at ]′ (spent-past op init r₁ sp)
    where
      over-at : (Σ Pos λ q → Σ _ λ x → OverIn x × (q , out x) ∈ r₁) → ⊥
      over-at (yo , _ , (b , n , refl) , i) = ≺-irrefl {O} (≺-trans {O} {z} {O} (≼-≺-≺ {O} {yo} {z} (⊑-≼ (proj₂ lt)) yz) zO)
        where
          mo = proj₁ (run-row∈ mx (∈-++⁺ˡ i))
          yz : yo ≺ z
          yz = met-before r₁ mx i
          Py : P ≺ yo
          Py = world-after (InvAt.world I-M mo) (InvAt.real I-M mo)
          ro : rootOf yo ≡ rootOf p
          ro = trans (root-inst {yo} {P} (sandwich {P} {yo} {z} Py yz (cong (λ { (i′ ∙ _) → i′ }) (trans rz (sym rP))))) rP
          O = opos (rootOf yo)
          lt = late mo
          zO : z ≺ O
          zO = subst (λ r → z ≺ opos r) (sym ro) (zo (subst Valued ro (proj₁ lt)))

  unspent : ∀ r₁ {z e rest} → Met M (r₁ ++ (z , e) ∷ rest) → rootOf z ≡ rootOf p
          → (Valued (rootOf p) → z ≺ opos (rootOf p)) → Flat.spent (St r₁) ≡ false
  unspent r₁ mx rz zo with Flat.spent (St r₁) in e
  ... | false = refl
  ... | true  = ⊥-elim (own-spent r₁ mx e rz zo)

  -- WHAT A BEGIN ROW OWES A ROW UNDER IT: past any cut of the source's
  -- run holding the begin's row and ahead of a row under the row, the
  -- scan, at the instant and unspent, counts something.
  Kept : Pos → Pos → Set
  Kept qb y = ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → (Σ _ λ e → (qb , e) ∈ rx₀)
            → ∀ {q′ e′} → (q′ , e′) ∈ rest → q′ ⊑ y
            → Flat.at (St rx₀) ≡ nameOf y → Flat.spent (St rx₀) ≡ false → tot (St rx₀) ≡ 0 → ⊥

  yO : ∀ {y} → Early y → rootOf y ≡ rootOf p → Valued (rootOf p) → y ≺ opos (rootOf p)
  yO {y} ey ry vp = subst (λ r → y ≺ opos r) ry (proj₁ (ey (subst Valued (sym ry) vp)))

  spread : ∀ {X : Set} (rs₁ rs₂ : List X) {r} ext {o} → ((rs₁ ++ rs₂) ++ [ r ]) ++ ext ≡ o → o ≡ rs₁ ++ rs₂ ++ r ∷ ext
  spread rs₁ rs₂ {r} ext eq = trans (sym eq) (trans (++-assoc (rs₁ ++ rs₂) [ r ] ext) (++-assoc rs₁ rs₂ (r ∷ ext)))

  root-v : ∀ {y qb} → rootOf y ≡ rootOf qb → rootOf y ≡ rootOf (qb ⊕ (ix 1 ∷ ix 0 ∷ []))
  root-v {qb = qb} iq = trans iq (sym (rootOf-ext qb (ix 1 ∷ ix 0 ∷ [])))

  named-v : ∀ {rx} → Met M rx → ∀ rs₁ rs₂ ext {qb y e N} → ((rs₁ ++ rs₂) ++ [ (y , e) ]) ++ ext ≡ outRows op init rx → rootOf y ≡ rootOf qb
          → (qb ⊕ (ix 1 ∷ ix 0 ∷ []) , out (instEmit (mark begin) N)) ∈ rs₁ → N ≡ nameOf y
  named-v mx rs₁ rs₂ ext {qb} {y} eq iq bi = trans (out-named mx (subst (_ ∈_) eq (∈-++⁺ˡ (∈-++⁺ˡ (∈-++⁺ˡ bi))))) (cong nm (sym (root-v {y} {qb} iq)))

  -- A COUNT OF NOTHING AHEAD OF A ROW THE SCAN LEAVES ON is the counters'
  -- empty at the step laying it out, which lies between the two rows.
  -- A row of a step laying out one row, kept at empty counters, finds its
  -- begin spent.
  keep-zero : ∀ {qb} rx₀ {q b x′ rx₂ j′} → Kept qb (q ⊕ (ix 1 ∷ ix j′ ∷ []))
            → Early (q ⊕ (ix 1 ∷ ix j′ ∷ [])) → rootOf (q ⊕ (ix 1 ∷ ix j′ ∷ [])) ≡ rootOf p
            → Met M (rx₀ ++ (q , out (just (inj₁ (b , x′)))) ∷ rx₂) → Opens x′
            → ∀ rs₀ L₀ {e ext′ N} → rs₀ ≡ outRows op init rx₀ ++ L₀
            → L₀ ++ (q ⊕ (ix 1 ∷ ix j′ ∷ []) , e) ∷ ext′ ≡ lay q 0 (proj₂ (react op (past op init rx₀) (just (inj₁ (b , x′)))))
            → cnt rs₀ ≡ (N , 0) → N ≡ nameOf (q ⊕ (ix 1 ∷ ix j′ ∷ []))
            → (qb ⊕ (ix 1 ∷ ix 0 ∷ []) , out (instEmit (mark begin) N)) ∈ rs₀ → ⊥
  keep-zero rx₀ {q} {j′ = j′} kp ey ry mx o rs₀ L₀ {N = N} e₁ e₄ c0 Ny bi =
    let rs≡ = alone-rows op rx₀ o e₁ e₄
        (atN , t0) = zero-tot rx₀ mx (subst (λ r → cnt r ≡ (N , 0)) rs≡ c0)
        rq = trans (sym (rootOf-ext q (ix 1 ∷ ix j′ ∷ []))) ry
        qO = λ vp → ≼-≺-≺ {q} {q ⊕ (ix 1 ∷ ix j′ ∷ [])} {opos (rootOf p)} (⊑-≼ {q} {q ⊕ (ix 1 ∷ ix j′ ∷ [])} (ix 1 ∷ ix j′ ∷ [] , refl)) (yO ey ry vp)
    in kp rx₀ mx (laid-src (laid-in op init rx₀ (subst (_ ∈_) rs≡ bi)) refl) (here refl) (ix 1 ∷ ix j′ ∷ [] , refl)
         (trans (sym atN) Ny) (unspent rx₀ mx rq qO) t0

  zk-opens : ∀ {qb} rx₀ {q x rx₂ j′} → Kept qb (q ⊕ (ix 1 ∷ ix j′ ∷ []))
           → Early (q ⊕ (ix 1 ∷ ix j′ ∷ [])) → rootOf (q ⊕ (ix 1 ∷ ix j′ ∷ [])) ≡ rootOf p
           → Met M (rx₀ ++ (q , out x) ∷ rx₂)
           → ∀ rs₀ L₀ {e ext′ N} → rs₀ ≡ outRows op init rx₀ ++ L₀
           → L₀ ++ (q ⊕ (ix 1 ∷ ix j′ ∷ []) , e) ∷ ext′ ≡ lay q 0 (proj₂ (react op (past op init rx₀) x))
           → cnt rs₀ ≡ (N , 0) → N ≡ nameOf (q ⊕ (ix 1 ∷ ix j′ ∷ []))
           → (qb ⊕ (ix 1 ∷ ix 0 ∷ []) , out (instEmit (mark begin) N)) ∈ rs₀
           → (Σ _ λ b → Σ (IE B) λ x′ → x ≡ just (inj₁ (b , x′)) × Opens x′) → ⊥
  zk-opens rx₀ kp ey ry mx rs₀ L₀ e₁ e₄ c0 Ny bi (_ , _ , refl , o) = keep-zero rx₀ kp ey ry mx o rs₀ L₀ e₁ e₄ c0 Ny bi

  zk-laid : ∀ {qb} rx₀ {q x rx₂ y e} → Kept qb y → Leaves e → Early y → rootOf y ≡ rootOf p
          → Met M (rx₀ ++ (q , out x) ∷ rx₂)
          → ∀ rs₀ L₀ {ext′ N} → rs₀ ≡ outRows op init rx₀ ++ L₀
          → L₀ ++ (y , e) ∷ ext′ ≡ lay q 0 (proj₂ (react op (past op init rx₀) x))
          → cnt rs₀ ≡ (N , 0) → N ≡ nameOf y → (qb ⊕ (ix 1 ∷ ix 0 ∷ []) , out (instEmit (mark begin) N)) ∈ rs₀
          → (Σ ℕ λ j′ → Σ (IE B) λ v → y ≡ q ⊕ (ix 1 ∷ ix j′ ∷ []) × e ≡ out v × v ∈ proj₂ (react op (past op init rx₀) x)) → ⊥
  zk-laid rx₀ {x = x} kp lv ey ry mx rs₀ L₀ e₁ e₄ c0 Ny bi (_ , _ , refl , refl , vi) =
    zk-opens rx₀ kp ey ry mx rs₀ L₀ e₁ e₄ c0 Ny bi (sent-opens (react-sent op (past op init rx₀) x vi) (shuts-lv lv))

  zk-cut : ∀ {qb y e} → Kept qb y → Leaves e → Early y → rootOf y ≡ rootOf p
         → ∀ {rx} → Met M rx → ∀ rs₀ ext
         → ∀ {N} → cnt rs₀ ≡ (N , 0) → N ≡ nameOf y → (qb ⊕ (ix 1 ∷ ix 0 ∷ []) , out (instEmit (mark begin) N)) ∈ rs₀
         → CutLay op init rx rs₀ y e ext → ⊥
  zk-cut {y = y} kp lv ey ry mx rs₀ ext c0 Ny bi (inj₁ (rx₀ , rx₂ , refl , refl , refl)) =
    kp rx₀ mx (laid-src (laid-in op init rx₀ bi) refl) (here refl) (⊑-refl y) (trans (sym (proj₁ (zero-tot rx₀ mx c0))) Ny)
      (unspent rx₀ mx ry (yO ey ry)) (proj₂ (zero-tot rx₀ mx c0))
  zk-cut {y = y} kp lv ey ry mx rs₀ ext c0 Ny bi (inj₂ (rx₀ , q , x , rx₂ , L₀ , ext′ , refl , e₁ , e₄)) =
    zk-laid rx₀ kp lv ey ry mx rs₀ L₀ e₁ e₄ c0 Ny bi (lay-in q 0 _ (subst ((y , _) ∈_) e₄ (∈-++⁺ʳ L₀ (here refl))))

  zero-keep : ∀ {qb y e} → Kept qb y → Leaves e → Early y → rootOf y ≡ rootOf p
            → ∀ {rx} → Met M rx → ∀ rs₀ ext → rs₀ ++ (y , e) ∷ ext ≡ outRows op init rx
            → ∀ {N} → cnt rs₀ ≡ (N , 0) → N ≡ nameOf y → (qb ⊕ (ix 1 ∷ ix 0 ∷ []) , out (instEmit (mark begin) N)) ∈ rs₀ → ⊥
  zero-keep kp lv ey ry {rx} mx rs₀ ext eq c0 Ny bi = zk-cut kp lv ey ry mx rs₀ ext c0 Ny bi (cut-lay op init rx rs₀ ext eq)

  -- A RE-BEGIN AHEAD OF A ROW THE SCAN LEAVES ON is sent at empty
  -- counters, at a step between the two rows.
  rise-keep : ∀ {qb y e} → Kept qb y → ∀ {rx} → Met M rx → ∀ rs₀ {p′ N} ext → rs₀ ++ (p′ , out (instEmit (mark begin) N)) ∷ ext ≡ outRows op init rx
            → cnt rs₀ ≡ (N , 0) → N ≡ nameOf y → (qb ⊕ (ix 1 ∷ ix 0 ∷ []) , out (instEmit (mark begin) N)) ∈ rs₀ → (y , e) ∈ ext → ⊥
  rise-keep {qb} {y} {e} kp mx rs₀ ext eq c0 Ny bi vy =
    let (rx₀ , _ , _ , rx₂ , mx′ , rs≡ , ext≡ , atN , sp , t0) = rebegun mx rs₀ ext eq c0
        (_ , _ , qi , qy) = laid-under (laid-in op _ rx₂ (subst ((y , e) ∈_) ext≡ vy))
    in kp rx₀ mx′ (laid-src (laid-in op init rx₀ (subst (_ ∈_) rs≡ bi)) refl) (there qi) qy (trans (sym atN) Ny) sp t0

  -- A kept row past a rise: the rise is a re-begin.
  kept-rise : ∀ {qb y e} → Kept qb y → Leaves e → Early y → rootOf y ≡ rootOf p → rootOf y ≡ rootOf qb
          → ∀ {rx} → Met M rx → ∀ rs₁ rs₂ ext → ((rs₁ ++ rs₂) ++ [ (y , e) ]) ++ ext ≡ outRows op init rx
          → proj₂ (cnt rs₁) ≡ 0 → (qb ⊕ (ix 1 ∷ ix 0 ∷ []) , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁
            → Rise (proj₁ (cnt rs₁)) rs₂ → ⊥
  kept-rise {qb} {y} {e} kp lv ey ry iq mx rs₁ _ ext eq z bi (u , p″ , w , refl , fu) =
    rise-keep kp mx (rs₁ ++ u) (w ++ (y , e) ∷ ext)
      (trans (++-assoc rs₁ u _) (trans (cong (rs₁ ++_) (sym (++-assoc u ((p″ , _) ∷ w) ((y , e) ∷ ext)))) (sym (spread rs₁ _ ext eq))))
      (trans (from-++ r₀ rs₁ u) (trans (cong (λ c → from c u) (cong (proj₁ (cnt rs₁) ,_) z)) fu))
      (named-v mx rs₁ _ ext eq iq bi) (∈-++⁺ˡ bi) (∈-++⁺ʳ w (here refl))

  -- A kept row: the count up to it stayed none, or rose.
  kept-at : ∀ {qb y e} → Kept qb y → Leaves e → Early y → rootOf y ≡ rootOf p → rootOf y ≡ rootOf qb
          → ∀ {rx} → Met M rx → ∀ rs₁ rs₂ ext → ((rs₁ ++ rs₂) ++ [ (y , e) ]) ++ ext ≡ outRows op init rx
          → proj₂ (cnt rs₁) ≡ 0 → (qb ⊕ (ix 1 ∷ ix 0 ∷ []) , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁
          → Nl.Dec (proj₂ (from (proj₁ (cnt rs₁) , 0) rs₂) ≡ 0) → ⊥
  kept-at {qb} {y} {e} kp lv ey ry iq mx rs₁ rs₂ ext eq z bi (Nl.yes zz) =
    zero-keep kp lv ey ry mx (rs₁ ++ rs₂) ext (trans (sym (++-assoc (rs₁ ++ rs₂) [ (y , e) ] ext)) eq)
      (trans (from-++ r₀ rs₁ rs₂) (trans (cong (λ c → from c rs₂) (cong (proj₁ (cnt rs₁) ,_) z))
        (cong₂ _,_ (name-stays (proj₁ (cnt rs₁)) (proj₁ (cnt rs₁) , 0) rs₂ refl (between-N mx rs₁ rs₂ (spread rs₁ rs₂ ext eq) bi (root-v {y} {qb} iq))) zz)))
      (named-v mx rs₁ rs₂ ext eq iq bi) (∈-++⁺ˡ bi)
  kept-at {qb} {y} kp lv ey ry iq mx rs₁ rs₂ ext eq z bi (Nl.no nz) =
    kept-rise kp lv ey ry iq mx rs₁ rs₂ ext eq z bi
      (first-rise (proj₁ (cnt rs₁)) rs₂ (between-N mx rs₁ rs₂ (spread rs₁ rs₂ ext eq) bi (root-v {y} {qb} iq)) nz)

  -- THE SCAN KEEPS ITS BEGIN UP TO A ROW IT LEAVES ON: past a count of
  -- nothing, the count stays nothing up to the row, or rises again at a
  -- re-begin.
  kept-run : ∀ {qb y e} → Kept qb y → Leaves e → Early y → rootOf y ≡ rootOf p → rootOf y ≡ rootOf qb
           → ∀ {rx} → Met M rx → ∀ rs₁ rs₂ ext → ((rs₁ ++ rs₂) ++ [ (y , e) ]) ++ ext ≡ outRows op init rx
           → proj₂ (cnt rs₁) ≡ 0 → (qb ⊕ (ix 1 ∷ ix 0 ∷ []) , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥
  kept-run {qb} {y} {e} kp lv ey ry iq {rx} mx rs₁ rs₂ ext eq z bi =
    kept-at {qb} {y} {e} kp lv ey ry iq {rx} mx rs₁ rs₂ ext eq z bi (proj₂ (from (proj₁ (cnt rs₁) , 0) rs₂) ℕ.≟ 0)
