{-# OPTIONS --safe --guardedness #-}

-- THE PLAIN MERGE'S CORRESPONDENCE, ITS PARTS.  A merge row is its join
-- constructor's (`part`): a value's marker, a source row, or a row of
-- the lane its value runs.  A source row is the source's (`Rel.corr`),
-- read through the shared hot and `each` (`srcAt`); a marker its
-- elaborated value's; a lane row its lane's (`simultaneous.LaneCorr`),
-- read through `laneˢ` (`lφ`).  Here each part's rows and their images;
-- the order among parts and the assembly are `simultaneous.MergeOrd`'s.
module simultaneous.MergeCorr where

open import Data.Bool using (true; false; T; if_then_else_)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Function using (_⇔_; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong; cong₂)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (T?; _×-dec_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)

open import Tree using (Obs; FlatOp; mergeᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_; _<ᵖ_; ix; sub; _⊕_; inside)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; Work; pin; _≼_; _≺_; Ev; out; skip; end; EmissionSet; Ended; At; Superseded; module Joining)
open import simultaneous.Readings using (instantOf)
open import denotation.Laws.Worlds using (_⊑_; InvAt; world-after; ⊕-identityʳ)
open import denotation.Laws.Worlds.Leaves using (out-inj)
open import simultaneous.LaneEnd using (corr-end)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ticks; ≺→≼)
open import simultaneous.Horizon using (past-child)
open import simultaneous.HorizonJoin using (module JoinS)
open import simultaneous.CutParts using (merge-tr→; merge-tr←)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableCorr using (same-trans; OkAt; Rel; Corr; nl-ev; Same)
open import simultaneous.TableKit using (TR; m-ss; m-ee; ends) renaming (M to Matches)
open import simultaneous.Attribution using (Live)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TablePos using (Ren; Tab; asRow; pin-ok)
open import simultaneous.TableDen using (Admits; Aligned; tab-at; tab-func)
open import simultaneous.TableFair using (LinkedOn; lv-of; Fair)
open import simultaneous.TableEnv using (EnvR; Heard; lw; lw*; maps; Out)
open import simultaneous.HorizonTree using (Cut)
open import simultaneous.TableFlat using (unpin-pin; unpin-pin←; lastWith)
open import simultaneous.MergeHeld using (if-t)
open import denotation.Up using (up; up-⊕)
open import simultaneous.MergeEach using (module MergeEach)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.CorrPlace using (endedP?)
open import simultaneous.LaneEndSched using (laneX)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)

-- An equivalence of equations, its sides rewritten.
⇔-subst : ∀ {X : Set} {a a′ b b′ c c′ d d′ : X} → a ≡ a′ → b ≡ b′ → c ≡ c′ → d ≡ d′ → (a ≡ b ⇔ c ≡ d) → (a′ ≡ b′ ⇔ c′ ≡ d′)
⇔-subst refl refl refl refl h = h

skip-out : ∀ {X : Set} {a : X} → _≡_ {A = Ev X} skip (out a) → ⊥
skip-out ()

-- A skip shows nothing, so is carried by no end.
skip-not-end : ∀ {X} {e′ : Ev (IE X)} → Matches {X} skip e′ → ¬ e′ ≡ end
skip-not-end mt refl = proj₂ mt (λ ()) tt

-- A carrier works as its row does.
work* : ∀ {X} {e : Ev X} {e′ : Ev (IE X)} → Work e → Matches e e′ → Work e′
work* {e′ = out _} _ _ = tt
work* {e′ = skip}  _ _ = tt
work* {e′ = pin _} _ _ = tt
work* {e = out _} {end} _ mt with proj₁ mt tt
... | _ , () , _
work* {e = skip}  {end} _ mt = ⊥-elim (proj₂ mt (λ ()) tt)
work* {e = pin _} {end} _ mt = ⊥-elim (proj₂ mt (λ ()) tt)
work* {e = end}   {end} () _

work← : ∀ {X} {e : Ev X} {e′ : Ev (IE X)} → Work e′ → Matches e e′ → Work e
work← {e = end}   w mt = subst Work (proj₁ mt tt) w
work← {e = out _} _ _  = tt
work← {e = skip}  _ _  = tt
work← {e = pin _} _ _  = tt

pin-skip : ∀ {X : Set} {r} → _≡_ {A = Ev X} (pin r) skip → ⊥
pin-skip ()

-- A decision's two arms, the decision first: its arms checked against a
-- variable, never abstracted out of a context.
dec : ∀ {a b} {P : Set a} {Z : Set b} → Dec P → (P → Z) → (¬ P → Z) → Z
dec (yes p) y _ = y p
dec (no ¬p) _ n = n ¬p

-- A LISTED JOIN'S END IS DECIDED: its outer's rows and each lane's are
-- finite.
module _ where
  ended? : ∀ {X : Set} (m : Maybe (Tb.Listed X)) c → Dec (Ended (TR m) c)
  ended? m c with endedP? m (λ _ → ⊤) (λ _ → yes tt) c
  ... | yes (c₀ , (x , _) , le) = yes (c₀ , x , le)
  ... | no ne = no (λ { (c₀ , x , le) → ne (c₀ , (x , tt) , le) })

  -- Every value row of a list holding `Q`.
  vals? : ∀ {X : Set} (Q : Pos → X → Set) → (∀ q a → Dec (Q q a)) → (rs : List (Tb.Row X)) → Dec (∀ {q a} → (q , out a) ∈ rs → Q q a)
  vals? Q Q? [] = yes (λ ())
  vals? {X} Q Q? ((k , e) ∷ rs) with vals? Q Q? rs
  ... | no nh = no (λ h → nh (λ m → h (there m)))
  ... | yes h = hd e
    where
      hd : ∀ (e′ : Ev X) → Dec (∀ {q a} → (q , out a) ∈ ((k , e′) ∷ rs) → Q q a)
      hd (out a) with Q? k a
      ... | yes y = yes (λ { (here refl) → y ; (there m) → h m })
      ... | no ny = no (λ h′ → ny (h′ (here refl)))
      hd skip    = yes (λ { (here ()) ; (there m) → h m })
      hd end     = yes (λ { (here ()) ; (there m) → h m })
      hd (pin _) = yes (λ { (here ()) ; (there m) → h m })

  -- What a listed join's end waits on: each lane begun before it, and
  -- run, ended at or before it.
  LaneDone : ∀ {X Y : Set} → (Pos → Set) → (Pos → Set) → (X → Pos → Maybe (Tb.Listed Y)) → Pos → Pos → X → Set
  LaneDone R O L c q a = R q → q ≺ c → ¬ O q → Ended (At (λ a′ s′ → TR (L a′ s′)) q a) c

  LanesDone : ∀ {X Y : Set} → (Pos → Set) → (Pos → Set) → Maybe (Tb.Listed X) → (X → Pos → Maybe (Tb.Listed Y)) → Pos → Set
  LanesDone R O m L c = ∀ {q a} → TR m q (out a) → LaneDone R O L c q a

  lane-done? : ∀ {X Y : Set} (R O : Pos → Set) → (∀ q → Dec (R q)) → (∀ q → Dec (O q)) → (L : X → Pos → Maybe (Tb.Listed Y)) → ∀ c q a
             → Dec (LaneDone R O L c q a)
  lane-done? R O R? O? L c q a with T? (q <ᵖ c) | endedP? (L a (q ⊕ [ ix 1 ])) ((q ⊕ [ ix 1 ]) ≺_) (λ k → T? ((q ⊕ [ ix 1 ]) <ᵖ k)) c | R? q | O? q
  ... | no nqc | _      | _     | _     = yes (λ _ qc _ → ⊥-elim (nqc qc))
  ... | yes qc | yes en | _     | _     = yes (λ _ _ _ → en)
  ... | yes qc | no ne  | no nr | _     = yes (λ r → ⊥-elim (nr r))
  ... | yes qc | no ne  | yes r | yes o = yes (λ _ _ no′ → ⊥-elim (no′ o))
  ... | yes qc | no ne  | yes r | no no′ = no (λ h → ne (h r qc no′))

  lanes-done? : ∀ {X Y : Set} (R O : Pos → Set) → (∀ q → Dec (R q)) → (∀ q → Dec (O q)) → (m : Maybe (Tb.Listed X)) (L : X → Pos → Maybe (Tb.Listed Y)) → ∀ c
              → Dec (LanesDone R O m L c)
  lanes-done? R O R? O? nothing  L c = yes (λ { (_ , () , _) })
  lanes-done? R O R? O? (just M) L c with vals? (LaneDone R O L c) (lane-done? R O R? O? L c) (Tb.rows M)
  ... | yes h = yes (λ { (_ , refl , m) → h m })
  ... | no nh = no (λ h → nh (λ m → h (M , refl , m)))

  -- A listed join's end, its lanes run as `R` says and cut off as `O`.
  done-dec : ∀ {X Y : Set} (R O : Pos → Set) → (∀ q → Dec (R q)) → (∀ q → Dec (O q)) → (m : Maybe (Tb.Listed X)) (L : X → Pos → Maybe (Tb.Listed Y)) → ∀ c
           → Dec (Ended (TR m) c × LanesDone R O m L c)
  done-dec R O R? O? m L c = ended? m c ×-dec lanes-done? R O R? O? m L c

  -- Some value row of a list holding `Q`.
  some? : ∀ {X : Set} (Q : Pos → X → Set) → (∀ q a → Dec (Q q a)) → (rs : List (Tb.Row X)) → Dec (Σ Pos λ q → Σ X λ a → (q , out a) ∈ rs × Q q a)
  some? Q Q? [] = no (λ { (_ , _ , () , _) })
  some? {X} Q Q? ((k , e) ∷ rs) with some? Q Q? rs
  ... | yes (q , a , m , h) = yes (q , a , there m , h)
  ... | no nh = hd e
    where
      hd : ∀ (e′ : Ev X) → Dec (Σ Pos λ q → Σ X λ a → (q , out a) ∈ ((k , e′) ∷ rs) × Q q a)
      hd (out a) with Q? k a
      ... | yes y = yes (k , a , here refl , y)
      ... | no ny = no (λ { (_ , _ , here refl , y) → ny y ; (_ , _ , there m , y) → nh (_ , _ , m , y) })
      hd skip    = no (λ { (_ , _ , here () , _) ; (_ , _ , there m , y) → nh (_ , _ , m , y) })
      hd end     = no (λ { (_ , _ , here () , _) ; (_ , _ , there m , y) → nh (_ , _ , m , y) })
      hd (pin _) = no (λ { (_ , _ , here () , _) ; (_ , _ , there m , y) → nh (_ , _ , m , y) })

  -- A listed value superseded before a row is decided.
  sup? : ∀ {X : Set} (m : Maybe (Tb.Listed X)) q c → Dec (Superseded (TR m) q c)
  sup? nothing  q c = no (λ { (_ , _ , (_ , () , _) , _) })
  sup? (just M) q c with some? (λ q′ _ → q ≺ q′ × q′ ≺ c) (λ q′ _ → T? (q <ᵖ q′) ×-dec T? (q′ <ᵖ c)) (Tb.rows M)
  ... | yes (q′ , a′ , m , h) = yes (q′ , a′ , (M , refl , m) , h)
  ... | no ns = no (λ { (q′ , a′ , (_ , refl , m) , h) → ns (q′ , a′ , m , h) })

module MergeCorr {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeEach n f s ρ uρ ρι ρ* uρ* env p p* ad ad* public

  module Joiners {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    open Each Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) public
    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
      Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lane-corr)

    RL : ∀ {N} → LaneRec N → Pos → Set
    RL {N} R = Rel.Late (Out.rel (LaneRec.lane R)) N

    LM : A → Pos → ℕ → EmissionSet B
    LM a q = Cut n (f a) ρ q

    LM* : A → Pos → ℕ → EmissionSet (IE B)
    LM* a q = Cut n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c q

    -- A value's rows, plain and elaborated, are functions of their positions.
    o-func : ∀ {N q a a′} → oM N q (out a) → oM N q (out a′) → a ≡ a′
    o-func x x′ = out-inj (tab-func n s uρ (lw env) ad x x′)

    each-func : ∀ {N q a a′} → oM* N q (out a) → oM* N q (out a′) → a ≡ a′
    each-func x x′ = out-inj (tab-func n eachS {ρ*c} uρ*c Dc ad₁ x x′)

    -- A SEATING: the lanes a joiner lists, each value's among them
    -- (`RC′`), the rows its lane holds, plain and elaborated (`RT`,
    -- `RT*`), and the lanes and hand-offs of its join and of its
    -- elaborated join, each lane row its value's record's.  The merge's
    -- seats each lane under its value's row, and hands off nowhere.
    -- Declared over an abstract lane record, then applied: a record's
    -- field types unfold every transparent name in them, and a value's
    -- lane record (`valRec`) unfolds into its whole lane.  One record of
    -- the pieces, not one parameter each: see `docs/agda-traps.md`, "A
    -- module applied to many arguments".
    --
    -- Its plain half apart (`PlainSeating`): what orders its lanes reads
    -- that alone, so a seating whose elaborated half needs the order takes
    -- it from there.
    record PlainSeating : Set₂ where
      no-eta-equality
      field
        Seats : ∀ N → List (LaneRec N)
        RC′ : ∀ N {q a} → TR (S N) q (out a) → LaneRec N
        RT : ∀ N {q a} → oM N q (out a) → EmissionSet B
        Lane : ℕ → Pos → A → EmissionSet B
        Hand : ℕ → Pos → Set
        rt-tab : ∀ N {q a k e} (xo : oM N q (out a)) → RT N xo k e → TR (LaneRec.tab (RC′ N xo)) k e
        rt-of : ∀ N {q a k e k₀ e₀} (xo : oM N q (out a)) → RT N xo k e → TR (LaneRec.tab (RC′ N xo)) k₀ e₀ → RT N xo k₀ e₀
        lns-unheld : ∀ N {k e} → TR (S N) k e → holder (Seats N) k ≡ nothing
        lns-mark-unheld : ∀ N {q a} → TR (S N) q (out a) → holder (Seats N) (q ⊕ [ ix 0 ]) ≡ nothing
        lns-end-above : ∀ N {k e} → TR (S N) k e → lastWith (λ R → endAt (LaneRec.tab R) (up k)) (Seats N) ≡ nothing
        lns-mark-above : ∀ N {q a} → TR (S N) q (out a) → lastWith (λ R → endAt (LaneRec.tab R) (up (q ⊕ [ ix 0 ]))) (Seats N) ≡ nothing
        lns-holder : ∀ N {q a k e} (xo : TR (S N) q (out a)) → RT N xo k e → LaneRec.st (RC′ N xo) ≺ k → holder (Seats N) k ≡ just (RC′ N xo)
        lane→ : ∀ N {q a k e} (xo : oM N q (out a)) → Lane N q a k e → RT N xo k e × LaneRec.st (RC′ N xo) ≺ k
        →lane : ∀ N {q a k e} (xo : oM N q (out a)) → RT N xo k e → LaneRec.st (RC′ N xo) ≺ k → Lane N q a k e
        lane-same : ∀ {N N′ q a} (xo : oM N q (out a)) (xo′ : oM N′ q (out a)) → LaneRec.seat (RC′ N xo) ≡ LaneRec.seat (RC′ N′ xo′) → LaneRec.stE (RC′ N xo) ≡ LaneRec.stE (RC′ N′ xo′)
          → ∀ M y → Same (Out.rel (LaneRec.lane (RC′ N′ xo′))) (Out.rel (LaneRec.lane (RC′ N xo))) M y
        rt-irr : ∀ N {q a k e} (xo xo′ : oM N q (out a)) → RT N xo k e → RT N xo′ k e
        hand? : ∀ N c → Dec (Hand N c)
        hand-not-src : ∀ N {q a c e} (xo : oM N q (out a)) → RT N xo c end → Hand N c → ¬ TR (S N) (c ⊕ [ ix 0 ]) e
        seat-of : ∀ N {q a} (xo : oM N q (out a))
          → LaneRec.seat (RC′ N xo) ≡ q
          ⊎ Σ Pos λ q′ → Σ A λ a′ → Σ (oM N q′ (out a′)) λ xo′ → RT N xo′ (LaneRec.seat (RC′ N xo)) end × Hand N (LaneRec.seat (RC′ N xo))
        hand-unheld : ∀ N {q a c} (xo : oM N q (out a)) → RT N xo c end → Hand N c → holder (Seats N) (c ⊕ [ ix 0 ]) ≡ nothing
        hand-above : ∀ N {q a c} (xo : oM N q (out a)) → RT N xo c end → Hand N c
          → lastWith (λ R → endAt (LaneRec.tab R) (up (c ⊕ [ ix 0 ]))) (Seats N) ≡ just (RC′ N xo)

    record Seating : Set₂ where
      no-eta-equality
      field plain : PlainSeating
      open PlainSeating plain public
      field
        RT* : ∀ N {q a} → oM N q (out a) → EmissionSet (IE B)
        Lane* : ℕ → Pos → A → EmissionSet (IE B)
        Hand* : ℕ → Pos → Set
        rt*-tab : ∀ N {q a l e′} (xo : oM N q (out a)) → RT* N xo l e′ → TR (ETab (RC′ N xo) N) l e′
        rt*-of : ∀ N {q a k e l e′} (xo : oM N q (out a)) → RT N xo k e → TR (ETab (RC′ N xo) N) l e′ → RT* N xo l e′
        rt-of* : ∀ N {q a l e′ k e} (xo : oM N q (out a)) → RT* N xo l e′ → TR (LaneRec.tab (RC′ N xo)) k e → RT N xo k e
        lane-at* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a l e′} (xo : oM N q (out a)) → RT* N xo l e′ → Lane* N (val* N q) a l e′
        lane-of* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a* l e*} → oM* N q* (out a*) → Lane* N q* a* l e*
          → Σ Pos λ q → Σ A λ a → Σ (oM N q (out a)) λ xo → RT* N xo l e* × q* ≡ val* N q
        hand→* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → Hand N c → Hand* N (lφ (RC′ N xo) c)
        hand*← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → Hand* N (lφ (RC′ N xo) c) → Hand N c
        put-unhanded : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e l e′} (xo : oM N q (out a)) → RT N xo k e → RT* N xo l e′ → lPut (RC′ N xo) k l → ¬ Hand* N l

    module Seated (Sg : Seating) where
      open Seating Sg

      -- A value's lane's subscription, plain and elaborated.
      RS : ∀ N {q a} → oM N q (out a) → Pos
      RS N xo = LaneRec.st (RC′ N xo)

      RS* : ∀ N {q a} → oM N q (out a) → Pos
      RS* N xo = LaneRec.stE (RC′ N xo)

      -- A hand-off's row: past the end of a value's lane.
      HandAt : ℕ → Pos → Set
      HandAt N k = Σ Pos λ q → Σ A λ a → Σ (oM N q (out a)) λ xo → Σ Pos λ c → RT N xo c end × RS N xo ≺ c × Hand N c × k ≡ c ⊕ [ ix 0 ]

      -- A JOINER, as its correspondence needs it: its operator, which
      -- lanes run and where each is cut off, plain and elaborated; its
      -- rows as its join's on both sides; its end decided; and a lane run
      -- and not cut off at a row exactly where its elaboration is at the
      -- row's image.
      record Joiner : Set₁ where
        no-eta-equality
        field
          op : FlatOp
          Runs : ℕ → Pos → Set
          Off : ℕ → Pos → Pos → Set
          Runs* : ℕ → Pos → Set
          Off* : ℕ → Pos → Pos → Set
          tr→ : ∀ {N k e} → TR (P op N) k e → JoinS.Jc oM Lane Runs Off Hand N k e
          tr← : ∀ {N k e} → JoinS.Jc oM Lane Runs Off Hand N k e → TR (P op N) k e
          tr*→ : ∀ {N l e} → TR (listC (3 + N) n (core op) (ρ*c N) c₁) l e → JoinS.Jc oM* Lane* Runs* Off* Hand* N l e
          tr*← : ∀ {N l e} → JoinS.Jc oM* Lane* Runs* Off* Hand* N l e → TR (listC (3 + N) n (core op) (ρ*c N) c₁) l e
          done? : ∀ N c → Dec (JoinS.J.Done oM Lane Runs Off Hand N c)
          done*? : ∀ N c → Dec (JoinS.J.Done oM* Lane* Runs* Off* Hand* N c)
          runs→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → Runs N q → Runs* N (val* N q)
          runs← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → Runs* N (val* N q) → Runs N q
          off-up : ∀ N {q k k′} → Off N q k → k ≼ k′ → Off N q k′
          left-on : ∀ N {q a k r} (xo : oM N q (out a)) → RT N xo k (pin r) → T (inside r k) → ¬ Off N q r
                  → ¬ Off N q k ⊎ (Σ Pos λ q′ → Σ A λ a′ → oM N q′ (out a′) × q′ ≺ k × instantOf q′ ≡ instantOf k)
          left-on* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a* m r} → oM* N q* (out a*) → Lane* N q* a* m (pin r) → T (inside r m) → ¬ Off* N q* r
                   → ¬ Off* N q* m ⊎ (Σ Pos λ q′ → Σ A λ a′ → oM N q′ (out a′) × instantOf (val* N q′) ≡ instantOf m)
          left-pin* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k r p′} (xo : oM N q (out a)) → Runs N q → RT N xo k (pin r) → RS N xo ≺ k → T (inside r k)
                    → ¬ Off N q r → (∀ {u u*} → Fair (maps env) ρ N (LaneRec.st (RC′ N xo)) (laneX (LaneRec.stE (RC′ N xo))) asRow u u* → u* ≺ p′ → u ≺ r) → ¬ Off* N (val* N q) p′
          img-on : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) → Runs N q → RT N xo k e → RS N xo ≺ k → Unpinned e → ¬ RL (RC′ N xo) k
                 → ¬ Off N q k → ¬ Off* N (val* N q) (lφ (RC′ N xo) k)
          put-on : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e l} (xo : oM N q (out a)) → Runs N q → RT N xo k e → RS N xo ≺ k
                 → ¬ Off N q k → lPut (RC′ N xo) k l → ¬ Off* N (val* N q) l
          on← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e m} (xo : oM N q (out a)) → Runs N q → RT N xo k e → RS N xo ≺ k → Unpinned e → ¬ RL (RC′ N xo) k
              → lφ (RC′ N xo) k ≼ m → ¬ Off* N (val* N q) m → ¬ Off N q k
          seat-runs : ∀ N {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → Runs N q
                    → RT N xo′ (LaneRec.seat (RC′ N xo)) end → Hand N (LaneRec.seat (RC′ N xo)) → Runs N q′ × ¬ Off N q′ (LaneRec.seat (RC′ N xo))
          lead-on : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e m} (xo : oM N q (out a)) → Runs N q → RT N xo k e → RS N xo ≺ k → Unpinned e → ¬ RL (RC′ N xo) k
                  → Corr.Leads (lane-corr (RC′ N xo) ⦃ LaneRec.ok (RC′ N xo) ⦄) k → instantOf (lφ (RC′ N xo) k) ≡ instantOf m → ¬ Off* N (val* N q) m
                  → ¬ Off N q k ⊎ (Σ Pos λ q′ → Σ A λ a′ → oM N q′ (out a′) × instantOf (val* N q′) ≡ instantOf m)

      -- A JOINER'S CORRESPONDENCE, ITS PARTS.
      module Joins (J : Joiner) where
        open Joiner J public
        open By op Seats RC′ RT lns-unheld lns-mark-unheld lns-end-above lns-mark-above lns-holder public

        Q′ : ℕ → Maybe (Tb.Listed (IE B))
        Q′ N = listC (3 + N) n (core op) (ρ*c N) c₁

        module MJ  = JoinS oM Lane Runs Off Hand
        module MJ* = JoinS oM* Lane* Runs* Off* Hand*

        -- The joiner's rows are its join's, the image's its elaborated join's.
        j→ : ∀ {N k e} → TR (Pd op N) k e → MJ.Jc N k e
        j→ {N} x = tr→ (pd-sub {op} {N} x)

        j← : ∀ {N k e} → MJ.Jc N k e → Unpinned e → TR (Pd op N) k e
        j← {N} j un = pd-keep {op} {N} (tr← j) un

        j*→ : ∀ {N l e} → TR (Q′ N) l e → MJ*.Jc N l e
        j*→ = tr*→

        j*← : ∀ {N l e} → MJ*.Jc N l e → TR (Q′ N) l e
        j*← = tr*←

        -- WHAT THE MERGE'S CORRESPONDENCE OWES, field by field.
        MImaged : ℕ → Pos → Ev B → Set
        MImaged N k e = Σ (Ev (IE B)) λ e′ → TR (Q′ N) (φ′ N k) e′ × Matches e e′

        MHomed : ℕ → Pos → Set
        MHomed N k = instantOf k ≡ instantOf p
                   ⊎ Σ Pos λ k₀ → Σ (Ev B) λ e₀ → TR (Pd op N) k₀ e₀ × Unpinned e₀ × ¬ Late′ N k₀ × MImaged N k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

        MPutAt : ℕ → Pos → Set
        MPutAt N k = (Σ Pos λ l → Σ (Ev (IE B)) λ e′ → TR (Q′ N) l e′ × Put′ N k l) × MHomed N k

        MLeads : ℕ → Pos → Set
        MLeads N k = ∀ {k′ e′} → TR (Pd op N) k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′

        MPinAt : ℕ → Pos → Pos → Set
        MPinAt N k r = (Σ Pos λ l → Σ Pos λ p′ → TR (Q′ N) l (pin p′) × Put′ N k l
                         × (∀ {k₀ a} → TR (Pd op N) k₀ (out a) → φ′ N k₀ ≺ p′ → k₀ ≺ r)) × MHomed N k

        MPlace : ℕ → Pos → Set
        MPlace N m = (instantOf m ≡ instantOf c₁
                   ⊎ Σ Pos λ k → Σ (Ev B) λ e → TR (Pd op N) k e × Unpinned e × ¬ Late′ N k × MImaged N k e × (φ′ N k ≼ m ⊎ MLeads N k) × instantOf (φ′ N k) ≡ instantOf m) ⊎ Heard ρι ρ* N m

        nj : ∀ {N} {R : LaneRec N} → nothing ≡ just R → ⊥
        nj ()

        lane-φ : ∀ {N q a k e} (xo : oM N q (out a)) → RT N xo k e → RS N xo ≺ k → φ′ N k ≡ lφ (RC′ N xo) k
        lane-φ {N} {k = k} xo y lt = cong (λ h → rowφ N k h (ends-above k (Seats N))) (mg-holder N xo y lt)

        lane-late→ : ∀ {N q a k e} (xo : oM N q (out a)) → RT N xo k e → RS N xo ≺ k → Late′ N k → RL (RC′ N xo) k
        lane-late→ {N} {k = k} xo y lt l = subst (lateAt N k) (mg-holder N xo y lt) l

        lane-nl : ∀ {N q a k e} (xo : oM N q (out a)) → RT N xo k e → RS N xo ≺ k → ¬ Late′ N k → ¬ RL (RC′ N xo) k
        lane-nl {N} {k = k} xo y lt nl l = nl (subst (lateAt N k) (sym (mg-holder N xo y lt)) l)

        lane-put← : ∀ {N q a k e l} (xo : oM N q (out a)) → RT N xo k e → RS N xo ≺ k → lPut (RC′ N xo) k l → Put′ N k l
        lane-put← {N} {k = k} {l = l} xo y lt pu = subst (putAt N k l) (sym (mg-holder N xo y lt)) pu

        lane-put→ : ∀ {N q a k e l} (xo : oM N q (out a)) → RT N xo k e → RS N xo ≺ k → Put′ N k l → lPut (RC′ N xo) k l
        lane-put→ {N} {k = k} {l = l} xo y lt pu = subst (putAt N k l) (mg-holder N xo y lt) pu

        -- A row its lane puts is no end of the lane's.
        lane-at : ∀ {N q a k e₀ e l} (xo : oM N q (out a)) → RT N xo k e₀ → (¬ e₀ ≡ end → e₀ ≡ e) → lPut (RC′ N xo) k l
                → RT N xo k e
        lane-at {N} {k = k} {end}   xo y ee (_ , ef , _) = ⊥-elim (subst T (trans (sym (endAt-I (LaneRec.tab (RC′ N xo)) (rt-tab N xo y))) ef) tt)
        lane-at {N} {k = k} {out _} xo y ee _        = subst (RT N xo k) (ee (λ ())) y
        lane-at {N} {k = k} {skip}  xo y ee _        = subst (RT N xo k) (ee (λ ())) y
        lane-at {N} {k = k} {pin _} xo y ee _        = subst (RT N xo k) (ee (λ ())) y

        lane-late← : ∀ {N q a k e} (xo : oM N q (out a)) → RT N xo k e → RS N xo ≺ k → RL (RC′ N xo) k → Late′ N k
        lane-late← {N} {k = k} xo y lt l = subst (lateAt N k) (sym (mg-holder N xo y lt)) l

        src-late→ : ∀ {N k e} → oM N k e → Late′ N k → RO.Late N k
        src-late→ {N} {k} x l = proj₂ (subst (lateAt N k) (mg-unheld N x) l)

        src-late← : ∀ {N k e} → oM N k e → RO.Late N k → Late′ N k
        src-late← {N} {k} x l = subst (lateAt N k) (sym (mg-unheld N x)) ((_ , x) , l)

        src-put← : ∀ {N k l′ e′} → oM N k skip → RO.Put N k l′ → S* N l′ e′ → Put′ N k (srcAt N l′)
        src-put← {N} {k} {l′} x pu y = subst (putAt N k (srcAt N l′)) (sym (mg-unheld N x)) (inj₁ (l′ , x , pu , refl , (_ , y)))

        mark-late : ∀ {N q a} → oM N q (out a) → ¬ Late′ N (q ⊕ [ ix 0 ])
        mark-late {N} {q} xo l = RO.flat xo (proj₂ (proj₁ (subst (lateAt N (q ⊕ [ ix 0 ])) (mg-mark-unheld N xo) l)))

        end-late : ∀ {N c} ⦃ _ : OkAt Sp N ⦄ → oM N c end → ¬ Late′ N c
        end-late {N} x l = nl-ev (RO.corr N) x (λ ()) (src-late→ x l)

        lane-end-late : ∀ {N q a c} ⦃ _ : OkAt Sp N ⦄ (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → ¬ Late′ N c
        lane-end-late {N} xo y lt l = nl-ev (lane-corr (RC′ N xo) ⦃ LaneRec.ok (RC′ N xo) ⦄) (rt-tab N xo y) (λ ()) (lane-late→ xo y lt l)

        -- A source's pin is no merge row.
        no-opin : ∀ {N k r} → TR (Pd op N) k (pin r) → oM N k (pin r) → ⊥
        no-opin {N} x x₀ = unpin-pin (srcPins N) (P op N) x (src-pk← x₀)

        -- Two source rows, the first before: the first is no prefix of the
        -- second.
        src-apart : ∀ {N k₀ k e₀ e} → oM N k₀ e₀ → oM N k e → k₀ ≺ k → ¬ k₀ ⊑ k
        src-apart {N} {k₀} x₀ x lt ([] , eq)     = ≺-irrefl {k₀} (subst (k₀ ≺_) (trans eq (⊕-identityʳ k₀)) lt)
        src-apart {N} {k₀} x₀ x lt (l ∷ ys , eq) = RO.flat x₀ (subst (λ z → oM N z _) eq x)

        -- A source row's image, read through the shared hot, lies in the
        -- source image's instant.
        src-inst : ∀ N l → instantOf (srcAt N l) ≡ instantOf l
        src-inst N l = go (outAt (Tab n s* ρ*s sp* N) l)
          where
            go : ∀ b → instantOf (if b then (l ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else l ⊕ [ sub c₁ ]) ≡ instantOf l
            go true  = trans (inst-⊕ (l ⊕ [ sub c₁ ]) [ ix 0 ]) (inst-⊕ l [ sub c₁ ])
            go false = inst-⊕ l [ sub c₁ ]

        lane-past : ∀ N {q a k e} (xo : oM N q (out a)) → RT N xo k e → RS N xo ≺ k
        lane-past N xo y = world-after (InvAt.world I y′) (InvAt.real I y′)
          where
            I = tab-at n (f (LaneRec.a (RC′ N xo))) uρ (lw env) (LaneRec.adm (RC′ N xo)) N
            y′ = rt-tab N xo y

        lane-past* : ∀ N {q a l e′} (xo : oM N q (out a)) → RT* N xo l e′ → RS* N xo ≺ l
        lane-past* N xo y = world-after (InvAt.world I y′) (InvAt.real I y′)
          where
            I = tab-at n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f (LaneRec.a (RC′ N xo))) k′ c′)) {ρ*c} uρ*c Dc (LaneRec.adm* (RC′ N xo)) N
            y′ = rt*-tab N xo y

        s*-end : ∀ {N c} ⦃ _ : OkAt Sp N ⦄ → oM N c end → S* N (RO.φ N c) end
        s*-end {N} {c} x = go (CO.row→ N x tt)
          where
            go : ∀ {Z W : Set} → (CO.Imaged N c end × Z) ⊎ (_≡_ {A = Ev A} end skip × W) → S* N (RO.φ N c) end
            go (inj₁ ((e′ , y , mt) , _)) = subst (S* N (RO.φ N c)) (proj₁ mt tt) y
            go (inj₂ (() , _))

        lane-end* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → RT* N xo (lφ (RC′ N xo) c) end
        lane-end* N xo y = rt*-of N xo y (corr-end (lane-corr (RC′ N xo) ⦃ LaneRec.ok (RC′ N xo) ⦄) (rt-tab N xo y))

        -- A running elaborated lane's row where it is not cut off, not its
        -- end, is the elaborated join's.
        lane-row* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a l e′} (xo : oM N q (out a)) → Runs* N (val* N q) → RT* N xo l e′ → ¬ Off* N (val* N q) l → Work e′ → TR (Q′ N) l e′
        lane-row* N xo r y nc w = j*← (Joining.lane (each-row xo) r (lane-at* N xo y) nc w)

        -- A lane's pin kept: its lane uncut there, or the pin inside its
        -- connect, uncut at the connect (`Joining.left`).
        Kept : ℕ → Pos → Pos → Pos → Set
        Kept N q k r = ¬ Off N q k ⊎ (T (inside r k) × ¬ Off N q r)

        -- A kept pin's put shows the elaborated join's pin: by its lane
        -- uncut, or inside its elaborated connect, which the lane's pin
        -- bounds (`left-pin*`).
        pin-row* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k r l p′} (xo : oM N q (out a)) → Runs N q → RT N xo k (pin r) → RS N xo ≺ k
                 → Kept N q k r → lPut (RC′ N xo) k l → RT* N xo l (pin p′) → (∀ {u u*} → Fair (maps env) ρ N (LaneRec.st (RC′ N xo)) (laneX (LaneRec.stE (RC′ N xo))) asRow u u* → u* ≺ p′ → u ≺ r) → TR (Q′ N) l (pin p′)
        pin-row* N xo rn y lt (inj₁ nc) pu y* _ = lane-row* N xo (runs→ N xo rn) y* (put-on N xo rn y lt nc pu) tt
        pin-row* N xo rn y lt (inj₂ (ins , nr)) pu y* fc =
          j*← (Joining.left (each-row xo) (runs→ N xo rn) (lane-at* N xo y*) (left-pin* N xo rn y lt ins nr fc)
                 (pin-ok (3 + N) n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f (LaneRec.a (RC′ N xo))) k′ c′)) (uρ*c N) (LaneRec.stE (RC′ N xo)) (rt*-tab N xo y*)))

        ----------------------------------------------------------------------
        -- IMAGES, part by part.
        img-mark : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → MImaged N (q ⊕ [ ix 0 ]) skip
        img-mark N xo = skip , subst (λ z → TR (Q′ N) z skip) (sym (mg-φ-mark N xo)) (j*← (Joining.val (each-row xo))) , m-ss {B}

        img-step : ∀ N ⦃ _ : OkAt Sp N ⦄ {k} → oM N k skip → ¬ RO.Late N k → CO.Imaged N k skip → MImaged N k skip
        img-step N x nl (e′ , y , mt) =
          skip , subst (λ z → TR (Q′ N) z skip) (sym (mg-φ-src N x (λ ()) tt))
                   (j*← (Joining.step (each-skip N y (skip-not-end mt) (live-img N x tt nl (skip-live N x))))) , m-ss {B}

        -- A hand-off's row is imaged past its lane's end's image.
        hand-φ : ∀ N {q a c} (xo : oM N q (out a)) → RT N xo c end → Hand N c → φ′ N (c ⊕ [ ix 0 ]) ≡ lφ (RC′ N xo) c ⊕ [ ix 0 ]
        hand-φ N {c = c} xo y h =
          trans (cong₂ (rowφ N (c ⊕ [ ix 0 ])) (hand-unheld N xo y h) (hand-above N xo y h))
            (trans (cong (λ z → LaneRec.endImage (RC′ N xo) z ⊕ [ ix 0 ]) (up-⊕ c (ix 0)))
                   (cong (_⊕ [ ix 0 ]) (sym (if-t (endAt-I (LaneRec.tab (RC′ N xo)) (rt-tab N xo y))))))

        -- Any such row shows a row of the elaborated join, at an end not
        -- handing off.
        lane-any* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a l e′} (xo : oM N q (out a)) → Runs* N (val* N q) → RT* N xo l e′ → ¬ Off* N (val* N q) l → ¬ Hand* N l
                  → Σ (Ev (IE B)) (TR (Q′ N) l)
        lane-any* N {l = l} {end} xo r y nc nh = dec (done*? N l)
                                                (λ d → end , j*← (Joining.lend (each-row xo) r (lane-at* N xo y) nc nh d))
                                                (λ nd → skip , j*← (Joining.lpass (each-row xo) r (lane-at* N xo y) nc nh nd))
        lane-any* N {e′ = out v} xo r y nc _ = out v , lane-row* N xo r y nc tt
        lane-any* N {e′ = skip}  xo r y nc _ = skip  , lane-row* N xo r y nc tt
        lane-any* N {e′ = pin p′} xo r y nc _ = pin p′ , lane-row* N xo r y nc tt

        -- Any row of the source's image shows a row of the elaborated merge,
        -- through `each`.
        src-row* : ∀ N {l e′} → S* N l e′ → (¬ e′ ≡ end → Live (S* N) l) → Σ (Ev (IE B)) (TR (Q′ N) (srcAt N l))
        src-row* N {l} {end} y _ = dec (done*? N (srcAt N l))
                                   (λ d → end , j*← (Joining.oend (each-end N y) d))
                                   (λ nd → skip , j*← (Joining.opass (each-end N y) nd))
        src-row* N {e′ = out _} y lv = skip , j*← (Joining.step (each-skip N y (λ ()) (lv (λ ()))))
        src-row* N {e′ = skip}  y lv = skip , j*← (Joining.step (each-skip N y (λ ()) (lv (λ ()))))
        src-row* N {e′ = pin _} y lv = skip , j*← (Joining.step (each-skip N y (λ ()) (lv (λ ()))))

        -- Two rows of a lane, the first before: the first is no prefix of
        -- the second.
        lane-apart : ∀ {N q a k₀ k e₀ e} (xo : oM N q (out a)) → RT N xo k₀ e₀ → RT N xo k e → k₀ ≺ k → ¬ k₀ ⊑ k
        lane-apart {N} {k₀ = k₀} xo y₀ y lt ([] , eq)     = ≺-irrefl {k₀} (subst (k₀ ≺_) (trans eq (⊕-identityʳ k₀)) lt)
        lane-apart {N} {k₀ = k₀} xo y₀ y lt (l ∷ ys , eq) =
          InvAt.flat (tab-at n (f (LaneRec.a (RC′ N xo))) uρ (lw env) (LaneRec.adm (RC′ N xo)) N) (rt-tab N xo y₀)
            (subst (λ z → TR (LaneRec.tab (RC′ N xo)) z _) eq (rt-tab N xo y))

        -- A hand-off's row is no source row, so late as the source is not.
        hand-late : ∀ {N q a c} (xo : oM N q (out a)) → RT N xo c end → Hand N c → ¬ Late′ N (c ⊕ [ ix 0 ])
        hand-late {N} {c = c} xo y h l = hand-not-src N xo y h (proj₂ (proj₁ (subst (lateAt N (c ⊕ [ ix 0 ])) (hand-unheld N xo y h) l)))

        -- The images that ask a join's end decided as its image's
        -- (`MergeOrd.done-at`).
        module Imaged (done-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {c} → oM N c end → MJ.J.Done N c ⇔ MJ*.J.Done N (srcφ N c))
                      (done-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c
                                 → MJ.J.Done N c ⇔ MJ*.J.Done N (lφ (RC′ N xo) c)) where
          img-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {c} → oM N c end → MJ.J.Done N c → MImaged N c end
          img-end N x d =
            end , subst (λ z → TR (Q′ N) z end) (sym (mg-φ-src N x (λ ()) tt))
                    (j*← (Joining.oend (each-end N (s*-end x)) (Equivalence.to (done-src N x) d))) , m-ee {B}

          img-pass : ∀ N ⦃ _ : OkAt Sp N ⦄ {c} → oM N c end → ¬ MJ.J.Done N c → MImaged N c skip
          img-pass N x nd =
            skip , subst (λ z → TR (Q′ N) z skip) (sym (mg-φ-src N x (λ ()) tt))
                     (j*← (Joining.opass (each-end N (s*-end x)) (λ d* → nd (Equivalence.from (done-src N x) d*)))) , m-ss {B}

          img-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) → Runs N q → (y : RT N xo k e) (lt : RS N xo ≺ k) → Unpinned e → ¬ RL (RC′ N xo) k
                   → ¬ Off N q k → Work e
                   → Corr.Imaged (lane-corr (RC′ N xo) ⦃ LaneRec.ok (RC′ N xo) ⦄) k e → MImaged N k e
          img-lane N xo r y lt un nl nc w (e′ , y* , mt) =
            e′ , subst (λ z → TR (Q′ N) z e′) (sym (lane-φ xo y lt)) (lane-row* N xo (runs→ N xo r) (rt*-of N xo y y*) (img-on N xo r y lt un nl nc) (work* w mt)) , mt

          img-lend : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → Runs N q → (y : RT N xo c end) (lt : RS N xo ≺ c) → ¬ Off N q c
                   → ¬ Hand N c → MJ.J.Done N c → MImaged N c end
          img-lend N xo r y lt nc nh d =
            end , subst (λ z → TR (Q′ N) z end) (sym (lane-φ xo y lt))
                    (j*← (Joining.lend (each-row xo) (runs→ N xo r) (lane-at* N xo (lane-end* N xo y)) (img-on N xo r y lt tt (lane-nl xo y lt (lane-end-late xo y lt)) nc) (λ h* → nh (hand*← N xo y h*))
                           (Equivalence.to (done-lane N xo y lt) d))) , m-ee {B}

          img-lpass : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → Runs N q → (y : RT N xo c end) (lt : RS N xo ≺ c) → ¬ Off N q c
                    → ¬ Hand N c → ¬ MJ.J.Done N c → MImaged N c skip
          img-lpass N xo r y lt nc nh nd =
            skip , subst (λ z → TR (Q′ N) z skip) (sym (lane-φ xo y lt))
                     (j*← (Joining.lpass (each-row xo) (runs→ N xo r) (lane-at* N xo (lane-end* N xo y)) (img-on N xo r y lt tt (lane-nl xo y lt (lane-end-late xo y lt)) nc) (λ h* → nh (hand*← N xo y h*))
                            (λ d* → nd (Equivalence.from (done-lane N xo y lt) d*)))) , m-ss {B}

          img-hand : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → Runs N q → (y : RT N xo c end) (lt : RS N xo ≺ c) → ¬ Off N q c
                   → Hand N c → MImaged N (c ⊕ [ ix 0 ]) skip
          img-hand N xo r y lt nc h =
            skip , subst (λ z → TR (Q′ N) z skip) (sym (hand-φ N xo y h))
                     (j*← (Joining.hand (each-row xo) (runs→ N xo r) (lane-at* N xo (lane-end* N xo y)) (img-on N xo r y lt tt (lane-nl xo y lt (lane-end-late xo y lt)) nc) (hand→* N xo y h))) , m-ss {B}

          -- A merge row with its image.
          MRow : ℕ → Pos → Set
          MRow N k = Σ (Ev B) λ e → TR (Pd op N) k e × Unpinned e × ¬ Late′ N k × MImaged N k e

          -- A source row's: a skip itself, an end the merge's end or pass.
          src-merge : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → oM N k e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → ¬ RO.Late N k → CO.Imaged N k e → MRow N k
          src-merge N {e = out a} _ ne _ _ _ = ⊥-elim (ne refl)
          src-merge N {e = pin _} _ _ () _ _
          src-merge N {e = skip} x _ _ nl im = skip , j← (Joining.step x) tt , tt , (λ l → nl (src-late→ x l)) , img-step N x nl im
          src-merge N {k} {end} x _ _ _ _ =
            dec (done? N k) (λ d → end  , j← (Joining.oend x d) tt , tt , end-late x , img-end N x d)
                            (λ nd → skip , j← (Joining.opass x nd) tt , tt , end-late x , img-pass N x nd)

          -- A hand-off's row.
          hand-row : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → Runs N q → RT N xo c end → RS N xo ≺ c → ¬ Off N q c → Hand N c
                   → MRow N (c ⊕ [ ix 0 ])
          hand-row N xo r y lt nc h = skip , j← (Joining.hand xo r (→lane N xo y lt) nc h) tt , tt , hand-late xo y h , img-hand N xo r y lt nc h

          -- A lane row's: its own, or at the lane's end the merge's end or
          -- pass, there being no hand-off.
          lane-merge : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) → Runs N q → RT N xo k e → ¬ Off N q k → Unpinned e
                     → ¬ RL (RC′ N xo) k → Corr.Imaged (lane-corr (RC′ N xo) ⦃ LaneRec.ok (RC′ N xo) ⦄) k e → (e ≡ end → ¬ Hand N k) → MRow N k
          lane-merge N {e = pin _} _ _ _ _ () _ _ _
          lane-merge N {k = k} {end} xo r y nc _ _ _ nh =
            dec (done? N k)
              (λ d → end  , j← (Joining.lend xo r (→lane N xo y (lane-past N xo y)) nc (nh refl) d) tt , tt , lane-end-late xo y (lane-past N xo y)
                          , img-lend N xo r y (lane-past N xo y) nc (nh refl) d)
              (λ nd → skip , j← (Joining.lpass xo r (→lane N xo y (lane-past N xo y)) nc (nh refl) nd) tt , tt , lane-end-late xo y (lane-past N xo y)
                           , img-lpass N xo r y (lane-past N xo y) nc (nh refl) nd)
          lane-merge N {e = out v} xo r y nc _ nl im _ =
            out v , j← (Joining.lane xo r (→lane N xo y (lane-past N xo y)) nc tt) tt , tt , (λ l → nl (lane-late→ xo y (lane-past N xo y) l))
                  , img-lane N xo r y (lane-past N xo y) tt nl nc tt im
          lane-merge N {e = skip} xo r y nc _ nl im _ =
            skip , j← (Joining.lane xo r (→lane N xo y (lane-past N xo y)) nc tt) tt , tt , (λ l → nl (lane-late→ xo y (lane-past N xo y) l))
                 , img-lane N xo r y (lane-past N xo y) tt nl nc tt im

          -- A merge row imaged before `k`, in `k`'s instant.
          homed-at : ∀ N {k₀ k} → MRow N k₀ → k₀ ≺ k → instantOf k₀ ≡ instantOf k → MHomed N k
          homed-at N {k₀} (e₁ , x₁ , un₁ , nl₁ , im₁) lt ie = inj₂ (k₀ , e₁ , x₁ , un₁ , nl₁ , im₁ , lt , ie)

          -- A value's marker.
          mark-row : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → MRow N (q ⊕ [ ix 0 ])
          mark-row N xo = skip , j← (Joining.val xo) tt , tt , mark-late xo , img-mark N xo

          homed-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → oM N k e → CO.Homed N k → MHomed N k
          homed-src N x (inj₁ ie) = inj₁ ie
          homed-src N {k} x (inj₂ (k₀ , out a , x₀ , _ , _ , _ , lt , ie)) =
            homed-at N (mark-row N x₀) (past-child (ix 0) lt (src-apart x₀ x lt)) (trans (inst-⊕ k₀ [ ix 0 ]) ie)
          homed-src N x (inj₂ (k₀ , skip , x₀ , un₀ , nl₀ , im₀ , lt , ie)) = homed-at N (src-merge N x₀ (λ ()) un₀ nl₀ im₀) lt ie
          homed-src N x (inj₂ (k₀ , end , x₀ , un₀ , nl₀ , im₀ , lt , ie))  = homed-at N (src-merge N x₀ (λ ()) un₀ nl₀ im₀) lt ie
          homed-src N x (inj₂ (k₀ , pin _ , x₀ , () , _))

          -- The row a lane's seat shows first: its value's marker, or the
          -- hand-off past the end it waited on.
          seat-row : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → Runs N q → MRow N (LaneRec.seat (RC′ N xo) ⊕ [ ix 0 ])
          seat-row N {q} xo r with seat-of N xo
          ... | inj₁ eq = subst (λ z → MRow N (z ⊕ [ ix 0 ])) (sym eq) (mark-row N xo)
          ... | inj₂ (q′ , a′ , xo′ , y′ , h) =
            hand-row N xo′ (proj₁ sr) y′ (lane-past N xo′ y′) (proj₂ sr) h
            where sr = seat-runs N xo xo′ r y′ h

          -- A lane row homed by its lane: at its subscription's instant, by
          -- its seat's row; or by an earlier row of the lane, past its end
          -- the hand-off.
          homed-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) → Runs N q → RT N xo k e → RS N xo ≺ k → ¬ Off N q k
                     → Corr.Homed (lane-corr (RC′ N xo) ⦃ LaneRec.ok (RC′ N xo) ⦄) k → MHomed N k
          homed-lane N {q} {k = k} xo r y lt nc (inj₁ ie) =
            homed-at N (seat-row N xo r) (≺-trans {st₀ ⊕ [ ix 0 ]} {st₀ ⊕ [ ix 1 ]} {k} (ticks st₀ 0) lt)
              (trans (inst-⊕ st₀ [ ix 0 ]) (trans (sym (inst-⊕ st₀ [ ix 1 ])) (sym ie)))
            where st₀ = LaneRec.seat (RC′ N xo)
          homed-lane N {k = k} xo r y lt nc (inj₂ (k₀ , end , y₀ , un₀ , nl₀ , im₀ , lt₀ , ie)) =
            dec (hand? N k₀)
              (λ h → homed-at N (hand-row N xo r y₀′ (lane-past N xo y₀′) nc₀ h)
                       (past-child (ix 0) lt₀ (lane-apart xo y₀′ y lt₀)) (trans (inst-⊕ k₀ [ ix 0 ]) ie))
              (λ nh → homed-at N (lane-merge N xo r y₀′ nc₀ un₀ nl₀ im₀ (λ _ → nh)) lt₀ ie)
            where
              y₀′ = rt-of N xo y y₀
              nc₀ = λ o → nc (off-up N o (≺→≼ {k₀} {k} lt₀))
          homed-lane N {k = k} xo r y lt nc (inj₂ (k₀ , out _ , y₀ , un₀ , nl₀ , im₀ , lt₀ , ie)) =
            homed-at N (lane-merge N xo r (rt-of N xo y y₀) (λ o → nc (off-up N o (≺→≼ {k₀} {k} lt₀))) un₀ nl₀ im₀ (λ ())) lt₀ ie
          homed-lane N {k = k} xo r y lt nc (inj₂ (k₀ , skip , y₀ , un₀ , nl₀ , im₀ , lt₀ , ie)) =
            homed-at N (lane-merge N xo r (rt-of N xo y y₀) (λ o → nc (off-up N o (≺→≼ {k₀} {k} lt₀))) un₀ nl₀ im₀ (λ ())) lt₀ ie
          homed-lane N xo r y lt nc (inj₂ (k₀ , pin _ , y₀ , () , _))

          putAt-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) → Runs N q → RT N xo k e → RS N xo ≺ k → ¬ Off N q k
                     → Corr.PutAt (lane-corr (RC′ N xo) ⦃ LaneRec.ok (RC′ N xo) ⦄) k → MPutAt N k
          putAt-lane N xo r y lt nc ((l , e′ , y* , pu) , h) =
            (l , proj₁ any , proj₂ any , lane-put← xo y lt pu) , homed-lane N xo r y lt nc h
            where any = lane-any* N xo (runs→ N xo r) (rt*-of N xo y y*) (put-on N xo r y lt nc pu) (put-unhanded N xo y (rt*-of N xo y y*) pu)

          putAt-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {k} → oM N k skip → CO.PutAt N k → MPutAt N k
          putAt-src N x ((l , e′ , y , pu) , h) =
            (srcAt N l , proj₁ (src-row* N y (λ _ → put-live N x pu)) , proj₂ (src-row* N y (λ _ → put-live N x pu)) , src-put← x pu y) , homed-src N x h

        ----------------------------------------------------------------------
        -- A ROW'S PART: a value's marker, a source row (the source's row and
        -- the merge's agreeing, unpinned alike), a lane row (the lane's and
        -- the merge's agreeing but at the lane's end), or a hand-off's row.
        data Part (N : ℕ) : Pos → Ev B → Set where
          pmark : ∀ {q a} → oM N q (out a) → Part N (q ⊕ [ ix 0 ]) skip
          psrc  : ∀ {k e₀ e} → oM N k e₀ → (∀ {a} → ¬ e₀ ≡ out a) → (Unpinned e → Unpinned e₀) → Part N k e
          plane : ∀ {q a k e₀ e} (xo : oM N q (out a)) → RT N xo k e₀ → RS N xo ≺ k
                → (¬ e₀ ≡ end → e₀ ≡ e) → (e₀ ≡ end → ¬ Hand N k) → Part N k e
          phand : ∀ {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → Runs N q → ¬ Off N q c → Hand N c → Part N (c ⊕ [ ix 0 ]) skip

        part : ∀ {N k e} → MJ.Jc N k e → Part N k e
        part (Joining.val xo)               = pmark xo
        part (Joining.step x)               = psrc x (λ ()) (λ u → u)
        part (Joining.opin x)               = psrc x (λ ()) (λ u → u)
        part (Joining.oend x _)             = psrc x (λ ()) (λ _ → tt)
        part (Joining.opass x _)            = psrc x (λ ()) (λ _ → tt)
        part {N} (Joining.lane xo _ y _ w)      = plane xo (proj₁ (lane→ N xo y)) (proj₂ (lane→ N xo y)) (λ _ → refl) (λ { refl _ → w })
        part {N} (Joining.lend xo _ y _ nh _)   = plane xo (proj₁ (lane→ N xo y)) (proj₂ (lane→ N xo y)) (λ _ → refl) (λ _ → nh)
        part {N} (Joining.lpass xo _ y _ nh _)  = plane xo (proj₁ (lane→ N xo y)) (proj₂ (lane→ N xo y)) (λ ne → ⊥-elim (ne refl)) (λ _ → nh)
        part {N} (Joining.hand xo r y nc h)     = phand xo (proj₁ (lane→ N xo y)) (proj₂ (lane→ N xo y)) r nc h
        part {N} (Joining.left xo _ y _ _)      = plane xo (proj₁ (lane→ N xo y)) (proj₂ (lane→ N xo y)) (λ _ → refl) (λ ())
        part (Joining.run () _)
        part (Joining.rend () _ _)
        part (Joining.rpass () _ _)
        part (Joining.rhand () _)

        unp₀ : ∀ {e₀ e : Ev B} → (¬ e₀ ≡ end → e₀ ≡ e) → Unpinned e → Unpinned e₀
        unp₀ {end}   _  _  = tt
        unp₀ {out _} ee un = subst Unpinned (sym (ee (λ ()))) un
        unp₀ {skip}  ee un = subst Unpinned (sym (ee (λ ()))) un
        unp₀ {pin _} ee un = subst Unpinned (sym (ee (λ ()))) un

        -- The outer's rows, and a lane's.
        OuterAt : ℕ → Pos → Set
        OuterAt N k = (Σ (Ev A) λ e₀ → oM N k e₀ × (∀ {a} → ¬ e₀ ≡ out a)) ⊎ (Σ Pos λ q → Σ A λ a → oM N q (out a) × k ≡ q ⊕ [ ix 0 ])

        LaneAt : ℕ → Pos → Pos → Ev B → Set
        LaneAt N q k e = Σ A λ a → Σ (oM N q (out a)) λ xo → Σ (Ev B) λ e₀ → RT N xo k e₀ × RS N xo ≺ k × (¬ e₀ ≡ end → e₀ ≡ e) × (e₀ ≡ end → ¬ Hand N k)

        -- Two rows of different parts.
        Apart : ℕ → Pos → Pos → Ev B → Ev B → Set
        Apart N k k′ e e′ = (OuterAt N k × Σ Pos λ q′ → LaneAt N q′ k′ e′) ⊎ ((Σ Pos λ q → LaneAt N q k e) × OuterAt N k′)
                          ⊎ (Σ Pos λ q → Σ Pos λ q′ → LaneAt N q k e × LaneAt N q′ k′ e′ × ¬ q ≡ q′)

        -- Two rows: of one lane, both the outer's, apart, or one a
        -- hand-off's.
        data Pair (N : ℕ) (k k′ : Pos) (e e′ : Ev B) : Set where
          same  : ∀ {q a e₀ e₀′} (xo : oM N q (out a))
                → RT N xo k e₀ → RS N xo ≺ k → (¬ e₀ ≡ end → e₀ ≡ e)
                → RT N xo k′ e₀′ → RS N xo ≺ k′ → (¬ e₀′ ≡ end → e₀′ ≡ e′) → Pair N k k′ e e′
          outer : OuterAt N k → OuterAt N k′ → Pair N k k′ e e′
          apart : Apart N k k′ e e′ → Pair N k k′ e e′
          handed : HandAt N k ⊎ HandAt N k′ → Pair N k k′ e e′

        pair-same : ∀ {N k k′ e e′ q q′ a a′ e₀ e₀′} (eq : q ≡ q′) (ea : a ≡ a′) (xo : oM N q (out a)) (xo′ : oM N q′ (out a′))
                  → RT N xo k e₀ → RS N xo ≺ k → (¬ e₀ ≡ end → e₀ ≡ e)
                  → RT N xo′ k′ e₀′ → RS N xo′ ≺ k′ → (¬ e₀′ ≡ end → e₀′ ≡ e′) → Pair N k k′ e e′
        pair-same {N} refl refl xo xo′ y ly ee y′ ly′ ee′ = same xo y ly ee (rt-irr N xo′ xo y′) (lane-past N xo (rt-irr N xo′ xo y′)) ee′

        pair : ∀ {N k k′ e e′} → Part N k e → Part N k′ e′ → Pair N k k′ e e′
        pair (phand xo y ly _ _ h) _ = handed (inj₁ (_ , _ , xo , _ , y , ly , h , refl))
        pair (pmark _) (phand xo′ y′ ly′ _ _ h′) = handed (inj₂ (_ , _ , xo′ , _ , y′ , ly′ , h′ , refl))
        pair (psrc _ _ _) (phand xo′ y′ ly′ _ _ h′) = handed (inj₂ (_ , _ , xo′ , _ , y′ , ly′ , h′ , refl))
        pair (plane _ _ _ _ _) (phand xo′ y′ ly′ _ _ h′) = handed (inj₂ (_ , _ , xo′ , _ , y′ , ly′ , h′ , refl))
        pair {N} (plane {q = q} {a = a} xo y ly ee nh) (plane {q = q′} {a = a′} xo′ y′ ly′ ee′ nh′) =
          dec (q ≟ᵖ q′) (λ eq → pair-same eq (o-func xo (subst (λ z → oM N z (out a′)) (sym eq) xo′)) xo xo′ y ly ee y′ ly′ ee′)
                        (λ ne → apart (inj₂ (inj₂ (q , q′ , (a , xo , _ , y , ly , ee , nh) , (a′ , xo′ , _ , y′ , ly′ , ee′ , nh′) , ne))))
        pair (plane {q = q} {a = a} xo y ly ee nh) (pmark xo′)       = apart (inj₂ (inj₁ ((q , a , xo , _ , y , ly , ee , nh) , inj₂ (_ , _ , xo′ , refl))))
        pair (plane {q = q} {a = a} xo y ly ee nh) (psrc x′ ne′ _)   = apart (inj₂ (inj₁ ((q , a , xo , _ , y , ly , ee , nh) , inj₁ (_ , x′ , ne′))))
        pair (pmark xo) (plane {q = q′} {a = a′} xo′ y′ ly′ ee′ nh′)   = apart (inj₁ (inj₂ (_ , _ , xo , refl) , q′ , a′ , xo′ , _ , y′ , ly′ , ee′ , nh′))
        pair (psrc x ne _) (plane {q = q′} {a = a′} xo′ y′ ly′ ee′ nh′) = apart (inj₁ (inj₁ (_ , x , ne) , q′ , a′ , xo′ , _ , y′ , ly′ , ee′ , nh′))
        pair (pmark xo)    (pmark xo′)      = outer (inj₂ (_ , _ , xo , refl)) (inj₂ (_ , _ , xo′ , refl))
        pair (pmark xo)    (psrc x′ ne′ _)  = outer (inj₂ (_ , _ , xo , refl)) (inj₁ (_ , x′ , ne′))
        pair (psrc x ne _) (pmark xo′)      = outer (inj₁ (_ , x , ne)) (inj₂ (_ , _ , xo′ , refl))
        pair (psrc x ne _) (psrc x′ ne′ _)  = outer (inj₁ (_ , x , ne)) (inj₁ (_ , x′ , ne′))

        -- A lane's row is no outer row: the lane holds it.
        held-apart : ∀ {N q a k e₀} (xo : oM N q (out a)) → RT N xo k e₀ → RS N xo ≺ k → OuterAt N k → ⊥
        held-apart {N} xo y ly (inj₁ (_ , x , _))           = nj (trans (sym (mg-unheld N x)) (mg-holder N xo y ly))
        held-apart {N} xo y ly (inj₂ (_ , _ , xo′ , refl)) = nj (trans (sym (mg-mark-unheld N xo′)) (mg-holder N xo y ly))

        -- A lane's working row is the merge's: a pin no outer pin, as the
        -- lane holds it.
        lane-row : ∀ {N q a k e} (xo : oM N q (out a)) → Runs N q → RT N xo k e → RS N xo ≺ k → ¬ Off N q k → Work e
                 → TR (Pd op N) k e
        lane-row {N} {e = out _} xo r y ly nc w = j← (Joining.lane xo r (→lane N xo y ly) nc w) tt
        lane-row {N} {e = skip}  xo r y ly nc w = j← (Joining.lane xo r (→lane N xo y ly) nc w) tt
        lane-row {N} {e = pin _} xo r y ly nc w =
          unpin-pin← (srcPins N) (P op N) (tr← (Joining.lane xo r (→lane N xo y ly) nc w))
            (λ m → held-apart xo y ly (inj₁ (_ , proj₂ (src-pk→ m) , (λ ()))))
        lane-row {N} {e = end} xo r y ly nc ()

        -- The merge's pins are its lanes'.
        pin-not-j : ∀ {N k r} → TR (Pd op N) k (pin r) → OuterAt N k → MJ.Jc N k (pin r) → ⊥
        pin-not-j x o (Joining.opin x₀)                = no-opin x x₀
        pin-not-j {N} x o (Joining.lane xo _ y _ _) = held-apart xo (proj₁ (lane→ N xo y)) (proj₂ (lane→ N xo y)) o
        pin-not-j {N} x o (Joining.left xo _ y _ _) = held-apart xo (proj₁ (lane→ N xo y)) (proj₂ (lane→ N xo y)) o
        pin-not-j x o (Joining.run () _)

    -- Two cuts' lanes of one value, subscribed alike, are one lane's
    -- records (`LanesCoh`).
    lane-same-at : ∀ {q a st st′ S₀ S₀′} → st ≡ st′ → (d : Admits Dc st) (d′ : Admits Dc st′) (ad₀ ad₀′ : Admits (lw env) (q ⊕ [ ix 1 ]))
                 → (al₀ : Aligned (maps env) ρ S₀ (q ⊕ [ ix 1 ]) (laneX st)) (al₀′ : Aligned (maps env) ρ S₀′ (q ⊕ [ ix 1 ]) (laneX st′))
                 → (lk₀ : LinkedOn (maps env) ρ S₀ (q ⊕ [ ix 1 ]) (laneX st)) (lk₀′ : LinkedOn (maps env) ρ S₀′ (q ⊕ [ ix 1 ]) (laneX st′))
                 → ∀ M y → Same (Out.rel (to-lane d′ (Ls a (trig st′) cl-tab sh-tab tt-tab (utrig st′) ttD shD clD (trigD st′ d′) (q ⊕ [ ix 1 ]) (laneX st′) ad₀′ (laneAdm st′ d′) al₀′ lk₀′)))
                                 (Out.rel (to-lane d (Ls a (trig st) cl-tab sh-tab tt-tab (utrig st) ttD shD clD (trigD st d) (q ⊕ [ ix 1 ]) (laneX st) ad₀ (laneAdm st d) al₀ lk₀))) M y
    lane-same-at {q} {a} {st} refl d d′ ad₀ ad₀′ al₀ al₀′ lk₀ lk₀′ M y =
      same-trans (from-lane d′ _) (same-trans
        (Lc a (trig st) cl-tab sh-tab tt-tab (utrig st) ttD shD clD (trigD st d′) (trigD st d) (q ⊕ [ ix 1 ]) (laneX st) ad₀′ ad₀ (laneAdm st d′) (laneAdm st d) al₀′ al₀ lk₀′ lk₀ M y)
        (onto-lane d _))

    mg-lane-same : ∀ {N N′ q a} (xo : oM N q (out a)) (xo′ : oM N′ q (out a)) → st* N q ≡ st* N′ q
                 → ∀ M y → Same (Out.rel (LaneRec.lane (RC N′ xo′))) (Out.rel (LaneRec.lane (RC N xo))) M y
    mg-lane-same {N} {N′} {q} {a} xo xo′ e =
      lane-same-at e (stAd* N q) (stAd* N′ q) (valAd N x) (valAd N′ x′) (valAlX N q) (valAlX N′ q) (valLkX N q) (valLkX N′ q)
      where
        x : TR (S N) q (out a)
        x = proj₁ (mg-valAt N xo)
        x′ : TR (S N′) q (out a)
        x′ = proj₁ (mg-valAt N′ xo′)

    -- Each value's lane under its row, plain and elaborated.
    LnM : ℕ → Pos → A → EmissionSet B
    LnM N = At (λ a s → LM a s N)

    LnM* : ℕ → Pos → A → EmissionSet (IE B)
    LnM* N = At (λ a s → LM* a s N)

    -- A value's elaborated lane, under its elaborated value's row.
    mg-lane-at* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a l e′} → oM N q (out a) → LM* a (st* N q) N l e′
                → LM* a (val* N q ⊕ [ ix 1 ]) N l e′ × (val* N q ⊕ [ ix 1 ]) ≺ l
    mg-lane-at* N {q} {a} {l} {e′} xo y =
      subst (λ z → LM* a z N l e′ × z ≺ l) (st*-val (proj₁ (mg-valAt N xo))) (y , world-after (InvAt.world I y) (InvAt.real I y))
      where I = tab-at n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) {ρ*c} uρ*c Dc (stAd* N q) N

    -- An elaborated value's lane is its value's.
    mg-lane-of* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a* l e*} → oM* N q* (out a*) → LM* a* (q* ⊕ [ ix 1 ]) N l e*
                → Σ Pos λ q → Σ A λ a → Σ (oM N q (out a)) λ _ → LM* a (st* N q) N l e* × q* ≡ val* N q
    mg-lane-of* N {a* = a*} {l} {e*} xo* y* = go xo* y* (mg-val← N xo*)
      where
        go : ∀ {q*} → oM* N q* (out a*) → LM* a* (q* ⊕ [ ix 1 ]) N l e* → (Σ Pos λ q → Σ A λ a → oM N q (out a) × q* ≡ val* N q)
           → Σ Pos λ q → Σ A λ a → Σ (oM N q (out a)) λ _ → LM* a (st* N q) N l e* × q* ≡ val* N q
        go x* y (q₀ , a₀ , xo , refl) =
          q₀ , a₀ , xo , subst (λ a′ → LM* a′ (st* N q₀) N l e*) (each-func x* (each-row xo))
                           (subst (λ z → LM* a* z N l e*) (sym (st*-val (proj₁ (mg-valAt N xo)))) y) , refl

    -- THE MERGE'S SEATING: each value's lane under its row, no hand-offs.
    -- By copatterns, so that two module copies of it compare by name: a
    -- `record` expression unfolds, and its proofs are compared.
    mergePlain : PlainSeating
    PlainSeating.Seats mergePlain = Lns
    PlainSeating.RC′ mergePlain = RC
    PlainSeating.RT mergePlain = λ N {q} {a} _ → LM a (q ⊕ [ ix 1 ]) N
    PlainSeating.Lane mergePlain = LnM
    PlainSeating.Hand mergePlain = λ _ _ → ⊥
    PlainSeating.rt-tab mergePlain = λ N xo y → y
    PlainSeating.rt-of mergePlain = λ N xo _ y → y
    PlainSeating.lns-unheld mergePlain = merge-unheld
    PlainSeating.lns-mark-unheld mergePlain = merge-mark-unheld
    PlainSeating.lns-end-above mergePlain = merge-end-above
    PlainSeating.lns-mark-above mergePlain = merge-mark-above
    PlainSeating.lns-holder mergePlain = λ N xo y lt → merge-holder N xo y lt
    PlainSeating.lane→ mergePlain = λ N xo y → y
    PlainSeating.→lane mergePlain = λ N xo y lt → y , lt
    PlainSeating.lane-same mergePlain = λ xo xo′ _ e → mg-lane-same xo xo′ e
    PlainSeating.rt-irr mergePlain = λ N xo xo′ y → y
    PlainSeating.hand? mergePlain = λ N c → no (λ ())
    PlainSeating.hand-not-src mergePlain = λ N xo y ()
    PlainSeating.seat-of mergePlain = λ N xo → inj₁ refl
    PlainSeating.hand-unheld mergePlain = λ N xo y ()
    PlainSeating.hand-above mergePlain = λ N xo y ()

    mergeSeat : Seating
    Seating.plain mergeSeat = mergePlain
    Seating.RT* mergeSeat = λ N {q} {a} _ → LM* a (st* N q) N
    Seating.Lane* mergeSeat = LnM*
    Seating.Hand* mergeSeat = λ _ _ → ⊥
    Seating.rt*-tab mergeSeat = λ N xo y → y
    Seating.rt*-of mergeSeat = λ N xo _ y → y
    Seating.rt-of* mergeSeat = λ N xo _ y → y
    Seating.lane-at* mergeSeat = λ N xo y → mg-lane-at* N xo y
    Seating.lane-of* mergeSeat = λ N xo* y* → mg-lane-of* N xo* (proj₁ y*)
    Seating.hand→* mergeSeat = λ N xo y ()
    Seating.hand*← mergeSeat = λ N xo y ()
    Seating.put-unhanded mergeSeat = λ N xo y y* pu ()

    open Seated mergeSeat public

    -- THE MERGE: every value runs, no lane is cut off.
    mergeJ : Joiner
    Joiner.op        mergeJ = mergeᶠ nothing
    Joiner.Runs      mergeJ = λ _ _ → ⊤
    Joiner.Off       mergeJ = λ _ _ _ → ⊥
    Joiner.Runs*     mergeJ = λ _ _ → ⊤
    Joiner.Off*      mergeJ = λ _ _ _ → ⊥
    Joiner.tr→       mergeJ {N} x = merge-tr→ n f s uρ p {N} x
    Joiner.tr←       mergeJ {N} j = merge-tr← n f s uρ p {N} j
    Joiner.tr*→      mergeJ {N} y = merge-tr→ n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} y
    Joiner.tr*←      mergeJ {N} j = merge-tr← n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} j
    Joiner.done?     mergeJ = λ N c → done-dec (λ _ → ⊤) (λ _ → ⊥) (λ _ → yes tt) (λ _ → no (λ ())) (listC (3 + N) n s (ρ N) p) (λ a q → listC (3 + N) n (f a) (ρ N) q) c
    Joiner.done*?    mergeJ = λ N c → done-dec (λ _ → ⊤) (λ _ → ⊥) (λ _ → yes tt) (λ _ → no (λ ())) (listC (3 + N) n eachS (ρ*c N) c₁) (λ a q → listC (3 + N) n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) (ρ*c N) q) c
    Joiner.runs→     mergeJ = λ _ _ _ → tt
    Joiner.runs←     mergeJ = λ _ _ _ → tt
    Joiner.off-up    mergeJ = λ { _ () }
    Joiner.left-on   mergeJ = λ _ _ _ _ _ → inj₁ (λ ())
    Joiner.left-on*  mergeJ = λ _ _ _ _ _ → inj₁ (λ ())
    Joiner.left-pin* mergeJ = λ { _ _ _ _ _ _ _ _ () }
    Joiner.img-on    mergeJ = λ { _ _ _ _ _ _ _ _ () }
    Joiner.put-on    mergeJ = λ { _ _ _ _ _ _ _ () }
    Joiner.on←       mergeJ = λ { _ _ _ _ _ _ _ _ _ () }
    Joiner.seat-runs mergeJ = λ { _ _ _ _ _ () }
    Joiner.lead-on   mergeJ = λ _ _ _ _ _ _ _ _ _ _ → inj₁ (λ ())

  -- THE MERGE'S CORRESPONDENCE, ITS PARTS.
  module Over {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    open Joiners Os Ls Lc al lk public
    open Joins mergeJ public
