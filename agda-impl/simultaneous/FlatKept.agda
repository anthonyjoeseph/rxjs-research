{-# OPTIONS --guardedness #-}

-- THE SCAN KEEPS A BEGIN IT SENT, AMONG ITS ROWS BEFORE AN END, UP TO A
-- ROW IT LEAVES ON (`KeptComb`), given that past any cut of the source's
-- run before the end holding the begin's row, ahead of the row's own, the
-- scan's counters hold something of the instant (`Kept`).  A count of
-- nothing at a cut before the end stays nothing to the end of the step
-- laying the cut's last row, which sends no begin past it; that step's
-- cut lies before the end, and its counters are empty (`zero-tot`).
-- Neither reads a branch's held stream, so neither exempts an instant.
--
-- A scan is spent only past an over, and an over lies past its instant's
-- over point (`own-spent`), so the cut before a row ahead of that point
-- finds the scan unspent.
module simultaneous.FlatKept where

open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-∃++)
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
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; world-after; _⊑_; ⊑-≼; ⊑-refl; ⊕-injˡ; ⊕-assoc)
open import denotation.Laws.Modulus using (≼-≺-≺; ≺-irrefl; ≺-trans)
open import simultaneous.SObs using (lone; module Elaborate; Flat; Branch; isZero)
open import simultaneous.InstEmit using (instEmit; mark; begin; laneDone; value; over; stop; outerDone; outerOpen; outerClose; laneStart; burstEnd;
  subscribed; completed)
open import simultaneous.Relations using (Met)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (Held; Early; Placed; Valued; opos; nameOf; nm; cnt)
open import simultaneous.Readings using (rootOf)
open import simultaneous.HeldComb using (ev; outRows; init; from; past; from-++; laid-in; Laid; laid; ended; lay; lay-in)
open import simultaneous.HeldIn using (++-split)
open import simultaneous.FlatSim using (tot; react-sent; passed; routed; minted)
open import simultaneous.FlatLanes using (bump-sp)
open import simultaneous.ScanAbove using (begun-cases; stopped-cases; quiet-keeps; Keeps; cut-keeps; unpark-keeps)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.Counts using (Shuts; s-done)
open import simultaneous.HeldBase using (EnvHeld; Fresh; Leaves; lv-out; lv-end)
open import simultaneous.HeldFirst using (IH; root-inst; sandwich)
open import Function using (_|>′_)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.HeldShut using (module CombShut; name-stays; first-rise)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Input; Out; react; onMark; anew; share; setAt; begun)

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

shuts-lv : ∀ {B} {v : IE B} → Leaves (out v) → Shuts v
shuts-lv (lv-out s) = s

-- A count of nothing stays nothing over rows laying no begin.
stay-zero : ∀ {B} N (t : List (Pos × Ev (IE B))) → (∀ {p′ n} → (p′ , out (instEmit (mark begin) n)) ∈ t → ⊥)
          → from (N , 0) t ≡ (N , 0)
stay-zero N t nb with proj₂ (from (N , 0) t) ℕ.≟ 0
... | Nl.yes z = cong₂ _,_ (name-stays N (N , 0) t refl (λ i → ⊥-elim (nb i))) z
... | Nl.no nz with first-rise N t (λ i → ⊥-elim (nb i)) nz
...   | u , _ , _ , refl , _ = ⊥-elim (nb (∈-++⁺ʳ u (here refl)))

-- A ROW A STEP SENDS ALONE: a closing row or a begin.
data Lone {B : Set} : IE B → Set where
  ln-shuts : ∀ {v} → Shuts v → Lone v
  ln-begin : ∀ {n} → Lone (instEmit (mark begin) n)

begun-one : ∀ {B} b n s {v} → v ∈ proj₂ (begun {B} b n s) → Σ (IE B) λ w → proj₂ (begun {B} b n s) ≡ w ∷ []
begun-one b n s i with Nl.does (n ≟ᵖ Flat.at s) ∧ Flat.spent s
begun-one b n s () | true
begun-one b n s _  | false = _ , refl

-- A step sending a row alone sends nothing else.
lone-out : ∀ {B} op (o : Out B) x {v} → v ∈ proj₂ (react op o x) → Lone v → Σ (IE B) λ w → proj₂ (react op o x) ≡ w ∷ []
lone-out op o x i ln with react-sent op o x i | ln
... | passed refl   | _                = _ , refl
... | routed _ refl | ln-shuts s-done  = _ , refl
... | routed {b} {n = n} _ refl | ln-begin = begun-one b n (proj₁ o) i
... | minted        | ln-shuts ()

two-in-one : ∀ {X : Set} (rs m : List X) {a b u} → a ∈ rs → b ∈ m → rs ++ m ≡ u ∷ [] → ⊥
two-in-one []          _       ()  _  _
two-in-one (_ ∷ [])    []      _   () _
two-in-one (_ ∷ [])    (_ ∷ _) _   _  ()
two-in-one (_ ∷ _ ∷ _) _       _   _  ()

-- No step lays a row it sends alone beside another.
lay-one : ∀ {B} op (o : Out B) x q (rs m : List (Pos × Ev (IE B))) {a p′ v} → rs ++ m ≡ lay q 0 (proj₂ (react op o x))
        → a ∈ rs → (p′ , out v) ∈ m → Lone v → ⊥
lay-one op o x q rs m eq ai bi ln with lay-in q 0 (proj₂ (react op o x)) (subst (_ ∈_) eq (∈-++⁺ʳ rs bi))
... | _ , _ , _ , refl , vi with lone-out op o x vi ln
...   | _ , ow = two-in-one rs m ai bi (trans eq (cong (lay q 0) ow))

lay-leaves : ∀ {B} op (o : Out B) x q (rs m : List (Pos × Ev (IE B))) {a y e} → rs ++ m ≡ lay q 0 (proj₂ (react op o x))
           → a ∈ rs → (y , e) ∈ m → Leaves e → ⊥
lay-leaves op o x q rs m eq ai bi (lv-out sv) = lay-one op o x q rs m eq ai bi (ln-shuts sv)
lay-leaves op o x q rs m eq ai bi lv-end with lay-in q 0 (proj₂ (react op o x)) (subst (_ ∈_) eq (∈-++⁺ʳ rs bi))
... | _ , _ , _ , () , _

-- A row a run lays out lies under a source row of the run.
under-laid : ∀ {B} op (o : Out B) rx {y e} → (y , e) ∈ outRows op o rx → Σ Pos λ q′ → Σ _ λ e′ → (q′ , e′) ∈ rx × q′ ⊑ y
under-laid op o rx i with laid-in op o rx i
... | laid rx₁ {q} rx₂ {j} refl _ = q , _ , ∈-++⁺ʳ rx₁ (here refl) , (ix 1 ∷ ix j ∷ [] , refl)
... | ended rx₁ {q} rx₂ refl      = q , _ , ∈-++⁺ʳ rx₁ (here refl) , ⊑-refl q

-- THE STEP LAYING A CUT'S LAST ROW: the cut ends inside the step; past
-- the cut the step lays no begin, nor the leaving row past the cut (each
-- is laid alone), which so lies under a later source row.
last-step : ∀ {B} op (o : Out B) rx rs₁ {rest r₁ y e} → rs₁ ++ rest ≡ outRows op o rx → r₁ ∈ rs₁ → (y , e) ∈ rest → Leaves e
          → Σ _ λ rx₀ → Σ Pos λ q → Σ _ λ x → Σ _ λ rx₂ → Σ _ λ t
            → rx ≡ rx₀ ++ (q , out x) ∷ rx₂ × outRows op o (rx₀ ++ (q , out x) ∷ []) ≡ rs₁ ++ t
            × (∀ {p′ n} → (p′ , out (instEmit (mark begin) n)) ∈ t → ⊥)
            × Σ Pos λ q′ → Σ _ λ e′ → (q′ , e′) ∈ rx₂ × q′ ⊑ y
last-step op o []                 []          _    ()  _  _
last-step op o []                 (_ ∷ _)     ()   _   _  _
last-step op o ((q , end) ∷ rx)   []          _    ()  _  _
last-step op o ((q , end) ∷ rx)   (_ ∷ [])    refl _   () _
last-step op o ((q , end) ∷ rx)   (_ ∷ _ ∷ _) ()   _   _  _
last-step op o ((q , skip) ∷ rx)  rs₁ eq i yi lv with last-step op o rx rs₁ eq i yi lv
... | rx₀ , q′ , x , rx₂ , t , refl , ot , nb , w = (q , skip) ∷ rx₀ , q′ , x , rx₂ , t , refl , ot , nb , w
last-step op o ((q , pin r) ∷ rx) rs₁ eq i yi lv with last-step op o rx rs₁ eq i yi lv
... | rx₀ , q′ , x , rx₂ , t , refl , ot , nb , w = (q , pin r) ∷ rx₀ , q′ , x , rx₂ , t , refl , ot , nb , w
last-step op o ((q , out x) ∷ rx) rs₁ {rest} eq i yi lv
  with ++-split rs₁ rest (lay q 0 (proj₂ (react op o x))) (outRows op (react op o x) rx) eq
... | inj₁ (m , e₁ , e₂) =
  [] , q , x , rx , m , refl , trans (++-identityʳ _) e₁ , (λ bi → lay-one op o x q rs₁ m (sym e₁) i bi ln-begin) ,
  [ (λ ym → ⊥-elim (lay-leaves op o x q rs₁ m (sym e₁) i ym lv)) , under-laid op (react op o x) rx ]′ (∈-++⁻ m (subst (_ ∈_) e₂ yi))
... | inj₂ ([] , e₁ , e₂) =
  [] , q , x , rx , [] , refl , trans (sym e₁) (sym (++-identityʳ rs₁)) , (λ ()) , under-laid op (react op o x) rx (subst (_ ∈_) (sym e₂) yi)
... | inj₂ (r ∷ m , e₁ , e₂) with last-step op (react op o x) rx (r ∷ m) (sym e₂) (here refl) yi lv
...   | rx₀ , q′ , x′ , rx₂ , t , refl , ot , nb , w =
  (q , out x) ∷ rx₀ , q′ , x′ , rx₂ , t , refl ,
  trans (cong (lay q 0 (proj₂ (react op o x)) ++_) ot) (trans (sym (++-assoc (lay q 0 (proj₂ (react op o x))) (r ∷ m) t)) (cong (_++ t) (sym e₁))) ,
  nb , w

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

  -- A row of the run past a cut lies past every row of the cut.
  met-past : ∀ r₁ {r₂} → Met M (r₁ ++ r₂) → ∀ {k e′ q e} → (k , e′) ∈ r₁ → (q , e) ∈ r₂ → k ≺ q
  met-past r₁ mt i j with ∈-∃++ j
  ... | a , b , refl = met-before (r₁ ++ a) (subst (Met M) (sym (++-assoc r₁ a _)) mt) (∈-++⁺ˡ i)

  own-spent-past : ∀ r₁ {rest} → Met M (r₁ ++ rest) → ∀ {z e} → (z , e) ∈ rest → Flat.spent (St r₁) ≡ true → rootOf z ≡ rootOf p
                 → (Valued (rootOf p) → z ≺ opos (rootOf p)) → ⊥

  -- A ROW OF THE FLATMAP'S OWN INSTANT AHEAD OF ITS OVER POINT NEVER FINDS
  -- THE SCAN SPENT: an over spent it, and an over lies past that point.
  own-spent : ∀ r₁ {z e rest} → Met M (r₁ ++ (z , e) ∷ rest) → Flat.spent (St r₁) ≡ true → rootOf z ≡ rootOf p
            → (Valued (rootOf p) → z ≺ opos (rootOf p)) → ⊥
  own-spent r₁ mx = own-spent-past r₁ mx (here refl)
  own-spent-past r₁ mx {z} zi sp rz zo = [ (λ ()) , over-at ]′ (spent-past op init r₁ sp)
    where
      over-at : (Σ Pos λ q → Σ _ λ x → OverIn x × (q , out x) ∈ r₁) → ⊥
      over-at (yo , _ , (b , n , refl) , i) = ≺-irrefl {O} (≺-trans {O} {z} {O} (≼-≺-≺ {O} {yo} {z} (⊑-≼ (proj₂ lt)) yz) zO)
        where
          mo = proj₁ (run-row∈ mx (∈-++⁺ˡ i))
          yz : yo ≺ z
          yz = met-past r₁ mx i zi
          Py : P ≺ yo
          Py = world-after (InvAt.world I-M mo) (InvAt.real I-M mo)
          ro : rootOf yo ≡ rootOf p
          ro = trans (root-inst {yo} {P} (sandwich {P} {yo} {z} Py yz (cong (λ { (i′ ∙ _) → i′ }) (trans rz (sym rP))))) rP
          O = opos (rootOf yo)
          lt = late mo
          zO : z ≺ O
          zO = subst (λ r → z ≺ opos r) (sym ro) (zo (subst Valued ro (proj₁ lt)))

  unspent-past : ∀ r₁ {rest} → Met M (r₁ ++ rest) → ∀ {z e} → (z , e) ∈ rest → rootOf z ≡ rootOf p
               → (Valued (rootOf p) → z ≺ opos (rootOf p)) → Flat.spent (St r₁) ≡ false
  unspent-past r₁ mx zi rz zo with Flat.spent (St r₁) in e
  ... | false = refl
  ... | true  = ⊥-elim (own-spent-past r₁ mx zi e rz zo)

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

  -- A KEPT BEGIN AT A STEP'S CUT: the counters, empty past the step,
  -- are the scan's at the cut (`zero-tot`), which a later source row
  -- under the row finds unspent.
  kept-step : ∀ {qb y} → Kept qb y → Early y → rootOf y ≡ rootOf p
            → ∀ rx₀ {q x rx₂} → Met M (rx₀ ++ (q , out x) ∷ rx₂)
            → ∀ {q′ e′} → (q′ , e′) ∈ rx₂ → q′ ⊑ y
            → ∀ {N} → cnt (outRows op init (rx₀ ++ (q , out x) ∷ [])) ≡ (N , 0) → N ≡ nameOf y
            → (qb ⊕ (ix 1 ∷ ix 0 ∷ []) , out (instEmit (mark begin) N)) ∈ outRows op init (rx₀ ++ (q , out x) ∷ []) → ⊥
  kept-step {qb} {y} kp ey ry rx₀ {q} {x} {k ∷ rx₂} mx {q′} qi qy c0 Ny bi =
    kp Rc mx′ (laid-src (laid-in op init Rc bi) refl) qi qy (trans (sym atN) Ny)
      (unspent-past Rc mx′ qi rq′ qO′) t0
    where
      Rc = rx₀ ++ (q , out x) ∷ []
      mx′ : Met M (Rc ++ k ∷ rx₂)
      mx′ = subst (Met M) (sym (++-assoc rx₀ [ (q , out x) ] (k ∷ rx₂))) mx
      zt = zero-tot Rc mx′ c0
      atN = proj₁ zt
      t0  = proj₂ zt
      rq′ : rootOf q′ ≡ rootOf p
      rq′ = trans (sym (trans (cong rootOf (proj₂ qy)) (rootOf-ext q′ (proj₁ qy)))) ry
      qO′ : Valued (rootOf p) → q′ ≺ opos (rootOf p)
      qO′ vp = ≼-≺-≺ {q′} {y} {opos (rootOf p)} (⊑-≼ qy) (yO ey ry vp)

  -- THE SCAN KEEPS ITS BEGIN UP TO A ROW IT LEAVES ON: a count of
  -- nothing at a cut stays nothing past the step laying the cut's last
  -- row (`last-step`), at whose cut the begin is kept (`kept-step`).
  kept-run : ∀ {qb y e} → Kept qb y → Leaves e → Early y → rootOf y ≡ rootOf p → rootOf y ≡ rootOf qb
           → ∀ {rx} → Met M rx → ∀ rs₁ rs₂ ext → ((rs₁ ++ rs₂) ++ [ (y , e) ]) ++ ext ≡ outRows op init rx
           → proj₂ (cnt rs₁) ≡ 0 → (qb ⊕ (ix 1 ∷ ix 0 ∷ []) , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥
  kept-run {qb} {y} {e} kp lv ey ry iq {rx} mx rs₁ rs₂ ext eq z bi =
    last-step op init rx rs₁ (sym (spread rs₁ rs₂ ext eq)) bi (∈-++⁺ʳ rs₂ (here refl)) lv |>′
      λ (rx₀ , q , x , rx₂ , t , rx≡ , ot , nb , (q′ , e′ , qi , qy)) →
    kept-step kp ey ry rx₀ (subst (Met M) rx≡ mx) qi qy
      (trans (cong cnt ot) (trans (from-++ r₀ rs₁ t) (trans (cong (λ c → from c t) (cong (proj₁ (cnt rs₁) ,_) z)) (stay-zero (proj₁ (cnt rs₁)) t nb))))
      (named-v mx rs₁ rs₂ ext eq iq bi) (subst (_ ∈_) (sym ot) (∈-++⁺ˡ bi))
