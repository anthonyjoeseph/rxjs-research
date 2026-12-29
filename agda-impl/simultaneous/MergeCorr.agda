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
open import Data.Maybe using (just; nothing)
open import Data.Nat using (_+_)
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
open import simultaneous.PosUnder using (past-child)
open import simultaneous.JoinLanes using (module JoinS)
open import simultaneous.CutParts using (merge-tr→; merge-tr←)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; Corr; nl-ev)
open import simultaneous.TableKit using (TR; m-ss; m-ee; ends) renaming (M to Matches)
open import simultaneous.Attribution using (Live)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TablePos using (Ren; asRow; pin-ok)
open import simultaneous.TableDen using (Admits; Aligned; tab-at; tab-func)
open import simultaneous.TableFair using (LinkedOn; Fair)
open import simultaneous.TableEnv using (EnvR; Heard; lw; lw*; maps; Out)
open import simultaneous.Cut using (Cut)
open import simultaneous.TableFlat using (unpin-pin; unpin-pin←; lastWith)
open import simultaneous.MergeHeld using (if-t)
open import denotation.Up using (up; up-⊕)
open import simultaneous.MergeEach using (module MergeEach)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.CorrPlace using (endedP?)
open import simultaneous.LaneEndSched using (laneX)
open import simultaneous.Budget using (Tab; defers; leaves)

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
ended? : ∀ {X : Set} (m : Table X) c → Dec (Ended (TR m) c)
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
LaneDone : ∀ {X Y : Set} → (Pos → Set) → (Pos → Set) → (X → Pos → Table Y) → Pos → Pos → X → Set
LaneDone R O L c q a = R q → q ≺ c → ¬ O q → Ended (At (λ a′ s′ → TR (L a′ s′)) q a) c

LanesDone : ∀ {X Y : Set} → (Pos → Set) → (Pos → Set) → Table X → (X → Pos → Table Y) → Pos → Set
LanesDone R O m L c = ∀ {q a} → TR m q (out a) → LaneDone R O L c q a

lane-done? : ∀ {X Y : Set} (R O : Pos → Set) → (∀ q → Dec (R q)) → (∀ q → Dec (O q)) → (L : X → Pos → Table Y) → ∀ c q a
           → Dec (LaneDone R O L c q a)
lane-done? R O R? O? L c q a with T? (q <ᵖ c) | endedP? (L a (q ⊕ [ ix 1 ])) ((q ⊕ [ ix 1 ]) ≺_) (λ k → T? ((q ⊕ [ ix 1 ]) <ᵖ k)) c | R? q | O? q
... | no nqc | _      | _     | _     = yes (λ _ qc _ → ⊥-elim (nqc qc))
... | yes qc | yes en | _     | _     = yes (λ _ _ _ → en)
... | yes qc | no ne  | no nr | _     = yes (λ r → ⊥-elim (nr r))
... | yes qc | no ne  | yes r | yes o = yes (λ _ _ no′ → ⊥-elim (no′ o))
... | yes qc | no ne  | yes r | no no′ = no (λ h → ne (h r qc no′))

lanes-done? : ∀ {X Y : Set} (R O : Pos → Set) → (∀ q → Dec (R q)) → (∀ q → Dec (O q)) → (m : Table X) (L : X → Pos → Table Y) → ∀ c
            → Dec (LanesDone R O m L c)
lanes-done? R O R? O? M L c = vals? (LaneDone R O L c) (lane-done? R O R? O? L c) M

-- A listed join's end, its lanes run as `R` says and cut off as `O`.
done-dec : ∀ {X Y : Set} (R O : Pos → Set) → (∀ q → Dec (R q)) → (∀ q → Dec (O q)) → (m : Table X) (L : X → Pos → Table Y) → ∀ c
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
sup? : ∀ {X : Set} (m : Table X) q c → Dec (Superseded (TR m) q c)
sup? M q c = some? (λ q′ _ → q ≺ q′ × q′ ≺ c) (λ q′ _ → T? (q <ᵖ q′) ×-dec T? (q′ <ᵖ c)) M

module MergeCorr {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeEach n f s ρ ρι ρ* env p p* ad ad* public

  module Joiners (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    open Each Os Ls public
    open LaneCorr.Over n f s ρ ρι ρ* env p p* ad ad*
      Os Ls using (lane-corr)

    RL : LaneRec → Pos → Set
    RL R = Rel.Late (Out.rel (LaneRec.lane R))

    LM : A → Pos → EmissionSet B
    LM a q = Cut n (f a) ρ q

    LM* : A → Pos → EmissionSet (IE B)
    LM* a q = Cut n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c q

    -- A value's rows, plain and elaborated, are functions of their positions.
    o-func : ∀ {q a a′} → oM q (out a) → oM q (out a′) → a ≡ a′
    o-func x x′ = out-inj (tab-func n s (lw env) ad x x′)

    each-func : ∀ {q a a′} → oM* q (out a) → oM* q (out a′) → a ≡ a′
    each-func x x′ = out-inj (tab-func n eachS {ρ*c} Dc ad₁ x x′)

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
        Seats : List LaneRec
        RC′ : ∀ {q a} → TR S q (out a) → LaneRec
        RT : ∀ {q a} → oM q (out a) → EmissionSet B
        Lane : Pos → A → EmissionSet B
        Hand : Pos → Set
        rt-tab : ∀ {q a k e} (xo : oM q (out a)) → RT xo k e → TR (LaneRec.tab (RC′ xo)) k e
        rt-of : ∀ {q a k e k₀ e₀} (xo : oM q (out a)) → RT xo k e → TR (LaneRec.tab (RC′ xo)) k₀ e₀ → RT xo k₀ e₀
        lns-unheld : ∀ {k e} → TR S k e → holder Seats k ≡ nothing
        lns-mark-unheld : ∀ {q a} → TR S q (out a) → holder Seats (q ⊕ [ ix 0 ]) ≡ nothing
        lns-end-above : ∀ {k e} → TR S k e → lastWith (λ R → endAt (LaneRec.tab R) (up k)) Seats ≡ nothing
        lns-mark-above : ∀ {q a} → TR S q (out a) → lastWith (λ R → endAt (LaneRec.tab R) (up (q ⊕ [ ix 0 ]))) Seats ≡ nothing
        lns-holder : ∀ {q a k e} (xo : TR S q (out a)) → RT xo k e → LaneRec.st (RC′ xo) ≺ k → holder Seats k ≡ just (RC′ xo)
        lane→ : ∀ {q a k e} (xo : oM q (out a)) → Lane q a k e → RT xo k e × LaneRec.st (RC′ xo) ≺ k
        →lane : ∀ {q a k e} (xo : oM q (out a)) → RT xo k e → LaneRec.st (RC′ xo) ≺ k → Lane q a k e
        rt-irr : ∀ {q a k e} (xo xo′ : oM q (out a)) → RT xo k e → RT xo′ k e
        hand? : ∀ c → Dec (Hand c)
        hand-not-src : ∀ {q a c e} (xo : oM q (out a)) → RT xo c end → Hand c → ¬ TR S (c ⊕ [ ix 0 ]) e
        seat-of : ∀ {q a} (xo : oM q (out a))
          → LaneRec.seat (RC′ xo) ≡ q
          ⊎ Σ Pos λ q′ → Σ A λ a′ → Σ (oM q′ (out a′)) λ xo′ → RT xo′ (LaneRec.seat (RC′ xo)) end × Hand (LaneRec.seat (RC′ xo))
        hand-unheld : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → Hand c → holder Seats (c ⊕ [ ix 0 ]) ≡ nothing
        hand-above : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → Hand c
          → lastWith (λ R → endAt (LaneRec.tab R) (up (c ⊕ [ ix 0 ]))) Seats ≡ just (RC′ xo)

    record Seating : Set₂ where
      no-eta-equality
      field plain : PlainSeating
      open PlainSeating plain public
      field
        RT* : ∀ {q a} → oM q (out a) → EmissionSet (IE B)
        Lane* : Pos → A → EmissionSet (IE B)
        Hand* : Pos → Set
        rt*-tab : ∀ {q a l e′} (xo : oM q (out a)) → RT* xo l e′ → TR (ETab (RC′ xo)) l e′
        rt*-of : ∀ {q a k e l e′} (xo : oM q (out a)) → RT xo k e → TR (ETab (RC′ xo)) l e′ → RT* xo l e′
        rt-of* : ∀ {q a l e′ k e} (xo : oM q (out a)) → RT* xo l e′ → TR (LaneRec.tab (RC′ xo)) k e → RT xo k e
        lane-at* : ∀ {q a l e′} (xo : oM q (out a)) → RT* xo l e′ → Lane* (val* q) a l e′
        lane-of* : ∀ {q* a* l e*} → oM* q* (out a*) → Lane* q* a* l e*
          → Σ Pos λ q → Σ A λ a → Σ (oM q (out a)) λ xo → RT* xo l e* × q* ≡ val* q
        hand→* : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → Hand c → Hand* (lφ (RC′ xo) c)
        hand*← : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → Hand* (lφ (RC′ xo) c) → Hand c
        put-unhanded : ∀ {q a k e l e′} (xo : oM q (out a)) → RT xo k e → RT* xo l e′ → lPut (RC′ xo) k l → ¬ Hand* l

    module Seated (Sg : Seating) where
      open Seating Sg

      -- A value's lane's subscription, plain and elaborated.
      RS : ∀ {q a} → oM q (out a) → Pos
      RS xo = LaneRec.st (RC′ xo)

      RS* : ∀ {q a} → oM q (out a) → Pos
      RS* xo = LaneRec.stE (RC′ xo)

      -- A hand-off's row: past the end of a value's lane.
      HandAt : Pos → Set
      HandAt k = Σ Pos λ q → Σ A λ a → Σ (oM q (out a)) λ xo → Σ Pos λ c → RT xo c end × RS xo ≺ c × Hand c × k ≡ c ⊕ [ ix 0 ]

      -- A JOINER, as its correspondence needs it: its operator, which
      -- lanes run and where each is cut off, plain and elaborated; its
      -- rows as its join's on both sides; its end decided; and a lane run
      -- and not cut off at a row exactly where its elaboration is at the
      -- row's image.
      record Joiner : Set₁ where
        no-eta-equality
        field
          op : FlatOp
          Runs : Pos → Set
          Off : Pos → Pos → Set
          Runs* : Pos → Set
          Off* : Pos → Pos → Set
          tr→ : ∀ {k e} → TR (P op) k e → JoinS.Jc oM Lane Runs Off Hand k e
          tr← : ∀ {k e} → JoinS.Jc oM Lane Runs Off Hand k e → TR (P op) k e
          tr*→ : ∀ {l e} → TR (Tab n (core op) ρ*c c₁) l e → JoinS.Jc oM* Lane* Runs* Off* Hand* l e
          tr*← : ∀ {l e} → JoinS.Jc oM* Lane* Runs* Off* Hand* l e → TR (Tab n (core op) ρ*c c₁) l e
          done? : ∀ c → Dec (JoinS.J.Done oM Lane Runs Off Hand c)
          done*? : ∀ c → Dec (JoinS.J.Done oM* Lane* Runs* Off* Hand* c)
          runs→ : ∀ {q a} → oM q (out a) → Runs q → Runs* (val* q)
          runs← : ∀ {q a} → oM q (out a) → Runs* (val* q) → Runs q
          off-up : ∀ {q k k′} → Off q k → k ≼ k′ → Off q k′
          left-on : ∀ {q a k r} (xo : oM q (out a)) → RT xo k (pin r) → T (inside r k) → ¬ Off q r
                  → ¬ Off q k ⊎ (Σ Pos λ q′ → Σ A λ a′ → oM q′ (out a′) × q′ ≺ k × instantOf q′ ≡ instantOf k)
          left-on* : ∀ {q* a* m r} → oM* q* (out a*) → Lane* q* a* m (pin r) → T (inside r m) → ¬ Off* q* r
                   → ¬ Off* q* m ⊎ (Σ Pos λ q′ → Σ A λ a′ → oM q′ (out a′) × instantOf (val* q′) ≡ instantOf m)
          left-pin* : ∀ {q a k r p′} (xo : oM q (out a)) → Runs q → RT xo k (pin r) → RS xo ≺ k → T (inside r k)
                    → ¬ Off q r → (∀ {u u*} → Fair (maps env) ρ (LaneRec.st (RC′ xo)) (laneX (LaneRec.stE (RC′ xo))) asRow u u* → u* ≺ p′ → u ≺ r) → ¬ Off* (val* q) p′
          img-on : ∀ {q a k e} (xo : oM q (out a)) → Runs q → RT xo k e → RS xo ≺ k → Unpinned e → ¬ RL (RC′ xo) k
                 → ¬ Off q k → ¬ Off* (val* q) (lφ (RC′ xo) k)
          put-on : ∀ {q a k e l} (xo : oM q (out a)) → Runs q → RT xo k e → RS xo ≺ k
                 → ¬ Off q k → lPut (RC′ xo) k l → ¬ Off* (val* q) l
          on← : ∀ {q a k e m} (xo : oM q (out a)) → Runs q → RT xo k e → RS xo ≺ k → Unpinned e → ¬ RL (RC′ xo) k
              → lφ (RC′ xo) k ≼ m → ¬ Off* (val* q) m → ¬ Off q k
          seat-runs : ∀ {q a q′ a′} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → Runs q
                    → RT xo′ (LaneRec.seat (RC′ xo)) end → Hand (LaneRec.seat (RC′ xo)) → Runs q′ × ¬ Off q′ (LaneRec.seat (RC′ xo))
          lead-on : ∀ {q a k e m} (xo : oM q (out a)) → Runs q → RT xo k e → RS xo ≺ k → Unpinned e → ¬ RL (RC′ xo) k
                  → Corr.Leads (lane-corr (RC′ xo)) k → instantOf (lφ (RC′ xo) k) ≡ instantOf m → ¬ Off* (val* q) m
                  → ¬ Off q k ⊎ (Σ Pos λ q′ → Σ A λ a′ → oM q′ (out a′) × instantOf (val* q′) ≡ instantOf m)

      -- A JOINER'S CORRESPONDENCE, ITS PARTS.
      module Joins (J : Joiner) where
        open Joiner J public
        open By op Seats RC′ RT lns-unheld lns-mark-unheld lns-end-above lns-mark-above lns-holder public

        Q′ : Table (IE B)
        Q′ = Tab n (core op) ρ*c c₁

        module MJ  = JoinS oM Lane Runs Off Hand
        module MJ* = JoinS oM* Lane* Runs* Off* Hand*

        -- The joiner's rows are its join's, the image's its elaborated join's.
        j→ : ∀ {k e} → TR (Pd op) k e → MJ.Jc k e
        j→ x = tr→ (pd-sub {op} x)

        j← : ∀ {k e} → MJ.Jc k e → Unpinned e → TR (Pd op) k e
        j← j un = pd-keep {op} (tr← j) un

        j*→ : ∀ {l e} → TR Q′ l e → MJ*.Jc l e
        j*→ = tr*→

        j*← : ∀ {l e} → MJ*.Jc l e → TR Q′ l e
        j*← = tr*←

        -- WHAT THE MERGE'S CORRESPONDENCE OWES, field by field.
        MImaged : Pos → Ev B → Set
        MImaged k e = Σ (Ev (IE B)) λ e′ → TR Q′ (φ′ k) e′ × Matches e e′

        MHomed : Pos → Set
        MHomed k = instantOf k ≡ instantOf p
                   ⊎ Σ Pos λ k₀ → Σ (Ev B) λ e₀ → TR (Pd op) k₀ e₀ × Unpinned e₀ × ¬ Late′ k₀ × MImaged k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

        MPutAt : Pos → Set
        MPutAt k = (Σ Pos λ l → Σ (Ev (IE B)) λ e′ → TR Q′ l e′ × Put′ k l) × MHomed k

        MLeads : Pos → Set
        MLeads k = ∀ {k′ e′} → TR (Pd op) k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′

        MPinAt : Pos → Pos → Set
        MPinAt k r = (Σ Pos λ l → Σ Pos λ p′ → TR Q′ l (pin p′) × Put′ k l
                         × (∀ {k₀ a} → TR (Pd op) k₀ (out a) → φ′ k₀ ≺ p′ → k₀ ≺ r)) × MHomed k

        MPlace : Pos → Set
        MPlace m = (instantOf m ≡ instantOf c₁
                   ⊎ Σ Pos λ k → Σ (Ev B) λ e → TR (Pd op) k e × Unpinned e × ¬ Late′ k × MImaged k e × (φ′ k ≼ m ⊎ MLeads k) × instantOf (φ′ k) ≡ instantOf m) ⊎ Heard ρι ρ* m

        nj : ∀ {R : LaneRec} → nothing ≡ just R → ⊥
        nj ()

        lane-φ : ∀ {q a k e} (xo : oM q (out a)) → RT xo k e → RS xo ≺ k → φ′ k ≡ lφ (RC′ xo) k
        lane-φ {k = k} xo y lt = cong (λ h → rowφ k h (ends-above k Seats)) (mg-holder xo y lt)

        lane-late→ : ∀ {q a k e} (xo : oM q (out a)) → RT xo k e → RS xo ≺ k → Late′ k → RL (RC′ xo) k
        lane-late→ {k = k} xo y lt l = subst (lateAt k) (mg-holder xo y lt) l

        lane-nl : ∀ {q a k e} (xo : oM q (out a)) → RT xo k e → RS xo ≺ k → ¬ Late′ k → ¬ RL (RC′ xo) k
        lane-nl {k = k} xo y lt nl l = nl (subst (lateAt k) (sym (mg-holder xo y lt)) l)

        lane-put← : ∀ {q a k e l} (xo : oM q (out a)) → RT xo k e → RS xo ≺ k → lPut (RC′ xo) k l → Put′ k l
        lane-put← {k = k} {l = l} xo y lt pu = subst (putAt k l) (sym (mg-holder xo y lt)) pu

        lane-put→ : ∀ {q a k e l} (xo : oM q (out a)) → RT xo k e → RS xo ≺ k → Put′ k l → lPut (RC′ xo) k l
        lane-put→ {k = k} {l = l} xo y lt pu = subst (putAt k l) (mg-holder xo y lt) pu

        -- A row its lane puts is no end of the lane's.
        lane-at : ∀ {q a k e₀ e l} (xo : oM q (out a)) → RT xo k e₀ → (¬ e₀ ≡ end → e₀ ≡ e) → lPut (RC′ xo) k l
                → RT xo k e
        lane-at {k = k} {end}   xo y ee (_ , ef , _) = ⊥-elim (subst T (trans (sym (endAt-I (LaneRec.tab (RC′ xo)) (rt-tab xo y))) ef) tt)
        lane-at {k = k} {out _} xo y ee _        = subst (RT xo k) (ee (λ ())) y
        lane-at {k = k} {skip}  xo y ee _        = subst (RT xo k) (ee (λ ())) y
        lane-at {k = k} {pin _} xo y ee _        = subst (RT xo k) (ee (λ ())) y

        lane-late← : ∀ {q a k e} (xo : oM q (out a)) → RT xo k e → RS xo ≺ k → RL (RC′ xo) k → Late′ k
        lane-late← {k = k} xo y lt l = subst (lateAt k) (sym (mg-holder xo y lt)) l

        src-late→ : ∀ {k e} → oM k e → Late′ k → RO.Late k
        src-late→ {k} x l = proj₂ (subst (lateAt k) (mg-unheld x) l)

        src-late← : ∀ {k e} → oM k e → RO.Late k → Late′ k
        src-late← {k} x l = subst (lateAt k) (sym (mg-unheld x)) ((_ , x) , l)

        src-put← : ∀ {k l′ e′} → oM k skip → RO.Put k l′ → S* l′ e′ → Put′ k (srcAt l′)
        src-put← {k} {l′} x pu y = subst (putAt k (srcAt l′)) (sym (mg-unheld x)) (inj₁ (l′ , x , pu , refl , (_ , y)))

        mark-late : ∀ {q a} → oM q (out a) → ¬ Late′ (q ⊕ [ ix 0 ])
        mark-late {q} xo l = RO.flat xo (proj₂ (proj₁ (subst (lateAt (q ⊕ [ ix 0 ])) (mg-mark-unheld xo) l)))

        end-late : ∀ {c} → oM c end → ¬ Late′ c
        end-late x l = nl-ev RO.corr x (λ ()) (src-late→ x l)

        lane-end-late : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → ¬ Late′ c
        lane-end-late xo y lt l = nl-ev (lane-corr (RC′ xo)) (rt-tab xo y) (λ ()) (lane-late→ xo y lt l)

        -- A source's pin is no merge row.
        no-opin : ∀ {k r} → TR (Pd op) k (pin r) → oM k (pin r) → ⊥
        no-opin x x₀ = unpin-pin srcPins (P op) x (src-pk← x₀)

        -- Two source rows, the first before: the first is no prefix of the
        -- second.
        src-apart : ∀ {k₀ k e₀ e} → oM k₀ e₀ → oM k e → k₀ ≺ k → ¬ k₀ ⊑ k
        src-apart {k₀} x₀ x lt ([] , eq)     = ≺-irrefl {k₀} (subst (k₀ ≺_) (trans eq (⊕-identityʳ k₀)) lt)
        src-apart {k₀} x₀ x lt (l ∷ ys , eq) = RO.flat x₀ (subst (λ z → oM z _) eq x)

        -- A source row's image, read through the shared hot, lies in the
        -- source image's instant.
        src-inst : ∀ l → instantOf (srcAt l) ≡ instantOf l
        src-inst l = go (outAt (Tab n s* ρ*s sp*) l)
          where
            go : ∀ b → instantOf (if b then (l ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else l ⊕ [ sub c₁ ]) ≡ instantOf l
            go true  = trans (inst-⊕ (l ⊕ [ sub c₁ ]) [ ix 0 ]) (inst-⊕ l [ sub c₁ ])
            go false = inst-⊕ l [ sub c₁ ]

        lane-past : ∀ {q a k e} (xo : oM q (out a)) → RT xo k e → RS xo ≺ k
        lane-past xo y = world-after (InvAt.world I y′) (InvAt.real I y′)
          where
            I = tab-at n (f (LaneRec.a (RC′ xo))) (lw env) (LaneRec.adm (RC′ xo))
            y′ = rt-tab xo y

        lane-past* : ∀ {q a l e′} (xo : oM q (out a)) → RT* xo l e′ → RS* xo ≺ l
        lane-past* xo y = world-after (InvAt.world I y′) (InvAt.real I y′)
          where
            I = tab-at n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f (LaneRec.a (RC′ xo))) k′ c′)) {ρ*c} Dc (LaneRec.adm* (RC′ xo))
            y′ = rt*-tab xo y

        s*-end : ∀ {c} → oM c end → S* (RO.φ c) end
        s*-end {c} x = go (CO.row→ x tt)
          where
            go : ∀ {Z W : Set} → (CO.Imaged c end × Z) ⊎ (_≡_ {A = Ev A} end skip × W) → S* (RO.φ c) end
            go (inj₁ ((e′ , y , mt) , _)) = subst (S* (RO.φ c)) (proj₁ mt tt) y
            go (inj₂ (() , _))

        lane-end* : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → RT* xo (lφ (RC′ xo) c) end
        lane-end* xo y = rt*-of xo y (corr-end (lane-corr (RC′ xo)) (rt-tab xo y))

        -- A running elaborated lane's row where it is not cut off, not its
        -- end, is the elaborated join's.
        lane-row* : ∀ {q a l e′} (xo : oM q (out a)) → Runs* (val* q) → RT* xo l e′ → ¬ Off* (val* q) l → Work e′ → TR Q′ l e′
        lane-row* xo r y nc w = j*← (Joining.lane (each-row xo) r (lane-at* xo y) nc w)

        -- A lane's pin kept: its lane uncut there, or the pin inside its
        -- connect, uncut at the connect (`Joining.left`).
        Kept : Pos → Pos → Pos → Set
        Kept q k r = ¬ Off q k ⊎ (T (inside r k) × ¬ Off q r)

        -- A kept pin's put shows the elaborated join's pin: by its lane
        -- uncut, or inside its elaborated connect, which the lane's pin
        -- bounds (`left-pin*`).
        pin-row* : ∀ {q a k r l p′} (xo : oM q (out a)) → Runs q → RT xo k (pin r) → RS xo ≺ k
                 → Kept q k r → lPut (RC′ xo) k l → RT* xo l (pin p′) → (∀ {u u*} → Fair (maps env) ρ (LaneRec.st (RC′ xo)) (laneX (LaneRec.stE (RC′ xo))) asRow u u* → u* ≺ p′ → u ≺ r) → TR Q′ l (pin p′)
        pin-row* xo rn y lt (inj₁ nc) pu y* _ = lane-row* xo (runs→ xo rn) y* (put-on xo rn y lt nc pu) tt
        pin-row* xo rn y lt (inj₂ (ins , nr)) pu y* fc =
          j*← (Joining.left (each-row xo) (runs→ xo rn) (lane-at* xo y*) (left-pin* xo rn y lt ins nr fc)
                 (pin-ok (3 + leaves n) (defers n) (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f (LaneRec.a (RC′ xo))) k′ c′)) (LaneRec.stE (RC′ xo)) (rt*-tab xo y*)))

        ----------------------------------------------------------------------
        -- IMAGES, part by part.
        img-mark : ∀ {q a} → oM q (out a) → MImaged (q ⊕ [ ix 0 ]) skip
        img-mark xo = skip , subst (λ z → TR Q′ z skip) (sym (mg-φ-mark xo)) (j*← (Joining.val (each-row xo))) , m-ss {B}

        img-step : ∀ {k} → oM k skip → ¬ RO.Late k → CO.Imaged k skip → MImaged k skip
        img-step x nl (e′ , y , mt) =
          skip , subst (λ z → TR Q′ z skip) (sym (mg-φ-src x (λ ()) tt))
                   (j*← (Joining.step (each-skip y (skip-not-end mt) (live-img x tt nl (skip-live x))))) , m-ss {B}

        -- A hand-off's row is imaged past its lane's end's image.
        hand-φ : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → Hand c → φ′ (c ⊕ [ ix 0 ]) ≡ lφ (RC′ xo) c ⊕ [ ix 0 ]
        hand-φ {c = c} xo y h =
          trans (cong₂ (rowφ (c ⊕ [ ix 0 ])) (hand-unheld xo y h) (hand-above xo y h))
            (trans (cong (λ z → LaneRec.endImage (RC′ xo) z ⊕ [ ix 0 ]) (up-⊕ c (ix 0)))
                   (cong (_⊕ [ ix 0 ]) (sym (if-t (endAt-I (LaneRec.tab (RC′ xo)) (rt-tab xo y))))))

        -- Any such row shows a row of the elaborated join, at an end not
        -- handing off.
        lane-any* : ∀ {q a l e′} (xo : oM q (out a)) → Runs* (val* q) → RT* xo l e′ → ¬ Off* (val* q) l → ¬ Hand* l
                  → Σ (Ev (IE B)) (TR Q′ l)
        lane-any* {l = l} {end} xo r y nc nh = dec (done*? l)
                                                (λ d → end , j*← (Joining.lend (each-row xo) r (lane-at* xo y) nc nh d))
                                                (λ nd → skip , j*← (Joining.lpass (each-row xo) r (lane-at* xo y) nc nh nd))
        lane-any* {e′ = out v} xo r y nc _ = out v , lane-row* xo r y nc tt
        lane-any* {e′ = skip}  xo r y nc _ = skip  , lane-row* xo r y nc tt
        lane-any* {e′ = pin p′} xo r y nc _ = pin p′ , lane-row* xo r y nc tt

        -- Any row of the source's image shows a row of the elaborated merge,
        -- through `each`.
        src-row* : ∀ {l e′} → S* l e′ → (¬ e′ ≡ end → Live S* l) → Σ (Ev (IE B)) (TR Q′ (srcAt l))
        src-row* {l} {end} y _ = dec (done*? (srcAt l))
                                   (λ d → end , j*← (Joining.oend (each-end y) d))
                                   (λ nd → skip , j*← (Joining.opass (each-end y) nd))
        src-row* {e′ = out _} y lv = skip , j*← (Joining.step (each-skip y (λ ()) (lv (λ ()))))
        src-row* {e′ = skip}  y lv = skip , j*← (Joining.step (each-skip y (λ ()) (lv (λ ()))))
        src-row* {e′ = pin _} y lv = skip , j*← (Joining.step (each-skip y (λ ()) (lv (λ ()))))

        -- Two rows of a lane, the first before: the first is no prefix of
        -- the second.
        lane-apart : ∀ {q a k₀ k e₀ e} (xo : oM q (out a)) → RT xo k₀ e₀ → RT xo k e → k₀ ≺ k → ¬ k₀ ⊑ k
        lane-apart {k₀ = k₀} xo y₀ y lt ([] , eq)     = ≺-irrefl {k₀} (subst (k₀ ≺_) (trans eq (⊕-identityʳ k₀)) lt)
        lane-apart {k₀ = k₀} xo y₀ y lt (l ∷ ys , eq) =
          InvAt.flat (tab-at n (f (LaneRec.a (RC′ xo))) (lw env) (LaneRec.adm (RC′ xo))) (rt-tab xo y₀)
            (subst (λ z → TR (LaneRec.tab (RC′ xo)) z _) eq (rt-tab xo y))

        -- A hand-off's row is no source row, so late as the source is not.
        hand-late : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → Hand c → ¬ Late′ (c ⊕ [ ix 0 ])
        hand-late {c = c} xo y h l = hand-not-src xo y h (proj₂ (proj₁ (subst (lateAt (c ⊕ [ ix 0 ])) (hand-unheld xo y h) l)))

        -- The images that ask a join's end decided as its image's
        -- (`MergeOrd.done-at`).
        module Imaged (done-src : ∀ {c} → oM c end → MJ.J.Done c ⇔ MJ*.J.Done (srcφ c))
                      (done-lane : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c
                                 → MJ.J.Done c ⇔ MJ*.J.Done (lφ (RC′ xo) c)) where
          img-end : ∀ {c} → oM c end → MJ.J.Done c → MImaged c end
          img-end x d =
            end , subst (λ z → TR Q′ z end) (sym (mg-φ-src x (λ ()) tt))
                    (j*← (Joining.oend (each-end (s*-end x)) (Equivalence.to (done-src x) d))) , m-ee {B}

          img-pass : ∀ {c} → oM c end → ¬ MJ.J.Done c → MImaged c skip
          img-pass x nd =
            skip , subst (λ z → TR Q′ z skip) (sym (mg-φ-src x (λ ()) tt))
                     (j*← (Joining.opass (each-end (s*-end x)) (λ d* → nd (Equivalence.from (done-src x) d*)))) , m-ss {B}

          img-lane : ∀ {q a k e} (xo : oM q (out a)) → Runs q → (y : RT xo k e) (lt : RS xo ≺ k) → Unpinned e → ¬ RL (RC′ xo) k
                   → ¬ Off q k → Work e
                   → Corr.Imaged (lane-corr (RC′ xo)) k e → MImaged k e
          img-lane xo r y lt un nl nc w (e′ , y* , mt) =
            e′ , subst (λ z → TR Q′ z e′) (sym (lane-φ xo y lt)) (lane-row* xo (runs→ xo r) (rt*-of xo y y*) (img-on xo r y lt un nl nc) (work* w mt)) , mt

          img-lend : ∀ {q a c} (xo : oM q (out a)) → Runs q → (y : RT xo c end) (lt : RS xo ≺ c) → ¬ Off q c
                   → ¬ Hand c → MJ.J.Done c → MImaged c end
          img-lend xo r y lt nc nh d =
            end , subst (λ z → TR Q′ z end) (sym (lane-φ xo y lt))
                    (j*← (Joining.lend (each-row xo) (runs→ xo r) (lane-at* xo (lane-end* xo y)) (img-on xo r y lt tt (lane-nl xo y lt (lane-end-late xo y lt)) nc) (λ h* → nh (hand*← xo y h*))
                           (Equivalence.to (done-lane xo y lt) d))) , m-ee {B}

          img-lpass : ∀ {q a c} (xo : oM q (out a)) → Runs q → (y : RT xo c end) (lt : RS xo ≺ c) → ¬ Off q c
                    → ¬ Hand c → ¬ MJ.J.Done c → MImaged c skip
          img-lpass xo r y lt nc nh nd =
            skip , subst (λ z → TR Q′ z skip) (sym (lane-φ xo y lt))
                     (j*← (Joining.lpass (each-row xo) (runs→ xo r) (lane-at* xo (lane-end* xo y)) (img-on xo r y lt tt (lane-nl xo y lt (lane-end-late xo y lt)) nc) (λ h* → nh (hand*← xo y h*))
                            (λ d* → nd (Equivalence.from (done-lane xo y lt) d*)))) , m-ss {B}

          img-hand : ∀ {q a c} (xo : oM q (out a)) → Runs q → (y : RT xo c end) (lt : RS xo ≺ c) → ¬ Off q c
                   → Hand c → MImaged (c ⊕ [ ix 0 ]) skip
          img-hand xo r y lt nc h =
            skip , subst (λ z → TR Q′ z skip) (sym (hand-φ xo y h))
                     (j*← (Joining.hand (each-row xo) (runs→ xo r) (lane-at* xo (lane-end* xo y)) (img-on xo r y lt tt (lane-nl xo y lt (lane-end-late xo y lt)) nc) (hand→* xo y h))) , m-ss {B}

          -- A merge row with its image.
          MRow : Pos → Set
          MRow k = Σ (Ev B) λ e → TR (Pd op) k e × Unpinned e × ¬ Late′ k × MImaged k e

          -- A source row's: a skip itself, an end the merge's end or pass.
          src-merge : ∀ {k e} → oM k e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → ¬ RO.Late k → CO.Imaged k e → MRow k
          src-merge {e = out a} _ ne _ _ _ = ⊥-elim (ne refl)
          src-merge {e = pin _} _ _ () _ _
          src-merge {e = skip} x _ _ nl im = skip , j← (Joining.step x) tt , tt , (λ l → nl (src-late→ x l)) , img-step x nl im
          src-merge {k} {end} x _ _ _ _ =
            dec (done? k) (λ d → end  , j← (Joining.oend x d) tt , tt , end-late x , img-end x d)
                            (λ nd → skip , j← (Joining.opass x nd) tt , tt , end-late x , img-pass x nd)

          -- A hand-off's row.
          hand-row : ∀ {q a c} (xo : oM q (out a)) → Runs q → RT xo c end → RS xo ≺ c → ¬ Off q c → Hand c
                   → MRow (c ⊕ [ ix 0 ])
          hand-row xo r y lt nc h = skip , j← (Joining.hand xo r (→lane xo y lt) nc h) tt , tt , hand-late xo y h , img-hand xo r y lt nc h

          -- A lane row's: its own, or at the lane's end the merge's end or
          -- pass, there being no hand-off.
          lane-merge : ∀ {q a k e} (xo : oM q (out a)) → Runs q → RT xo k e → ¬ Off q k → Unpinned e
                     → ¬ RL (RC′ xo) k → Corr.Imaged (lane-corr (RC′ xo)) k e → (e ≡ end → ¬ Hand k) → MRow k
          lane-merge {e = pin _} _ _ _ _ () _ _ _
          lane-merge {k = k} {end} xo r y nc _ _ _ nh =
            dec (done? k)
              (λ d → end  , j← (Joining.lend xo r (→lane xo y (lane-past xo y)) nc (nh refl) d) tt , tt , lane-end-late xo y (lane-past xo y)
                          , img-lend xo r y (lane-past xo y) nc (nh refl) d)
              (λ nd → skip , j← (Joining.lpass xo r (→lane xo y (lane-past xo y)) nc (nh refl) nd) tt , tt , lane-end-late xo y (lane-past xo y)
                           , img-lpass xo r y (lane-past xo y) nc (nh refl) nd)
          lane-merge {e = out v} xo r y nc _ nl im _ =
            out v , j← (Joining.lane xo r (→lane xo y (lane-past xo y)) nc tt) tt , tt , (λ l → nl (lane-late→ xo y (lane-past xo y) l))
                  , img-lane xo r y (lane-past xo y) tt nl nc tt im
          lane-merge {e = skip} xo r y nc _ nl im _ =
            skip , j← (Joining.lane xo r (→lane xo y (lane-past xo y)) nc tt) tt , tt , (λ l → nl (lane-late→ xo y (lane-past xo y) l))
                 , img-lane xo r y (lane-past xo y) tt nl nc tt im

          -- A merge row imaged before `k`, in `k`'s instant.
          homed-at : ∀ {k₀ k} → MRow k₀ → k₀ ≺ k → instantOf k₀ ≡ instantOf k → MHomed k
          homed-at {k₀} (e₁ , x₁ , un₁ , nl₁ , im₁) lt ie = inj₂ (k₀ , e₁ , x₁ , un₁ , nl₁ , im₁ , lt , ie)

          -- A value's marker.
          mark-row : ∀ {q a} → oM q (out a) → MRow (q ⊕ [ ix 0 ])
          mark-row xo = skip , j← (Joining.val xo) tt , tt , mark-late xo , img-mark xo

          homed-src : ∀ {k e} → oM k e → CO.Homed k → MHomed k
          homed-src x (inj₁ ie) = inj₁ ie
          homed-src {k} x (inj₂ (k₀ , out a , x₀ , _ , _ , _ , lt , ie)) =
            homed-at (mark-row x₀) (past-child (ix 0) lt (src-apart x₀ x lt)) (trans (inst-⊕ k₀ [ ix 0 ]) ie)
          homed-src x (inj₂ (k₀ , skip , x₀ , un₀ , nl₀ , im₀ , lt , ie)) = homed-at (src-merge x₀ (λ ()) un₀ nl₀ im₀) lt ie
          homed-src x (inj₂ (k₀ , end , x₀ , un₀ , nl₀ , im₀ , lt , ie))  = homed-at (src-merge x₀ (λ ()) un₀ nl₀ im₀) lt ie
          homed-src x (inj₂ (k₀ , pin _ , x₀ , () , _))

          -- The row a lane's seat shows first: its value's marker, or the
          -- hand-off past the end it waited on.
          seat-row : ∀ {q a} (xo : oM q (out a)) → Runs q → MRow (LaneRec.seat (RC′ xo) ⊕ [ ix 0 ])
          seat-row {q} xo r with seat-of xo
          ... | inj₁ eq = subst (λ z → MRow (z ⊕ [ ix 0 ])) (sym eq) (mark-row xo)
          ... | inj₂ (q′ , a′ , xo′ , y′ , h) =
            hand-row xo′ (proj₁ sr) y′ (lane-past xo′ y′) (proj₂ sr) h
            where sr = seat-runs xo xo′ r y′ h

          -- A lane row homed by its lane: at its subscription's instant, by
          -- its seat's row; or by an earlier row of the lane, past its end
          -- the hand-off.
          homed-lane : ∀ {q a k e} (xo : oM q (out a)) → Runs q → RT xo k e → RS xo ≺ k → ¬ Off q k
                     → Corr.Homed (lane-corr (RC′ xo)) k → MHomed k
          homed-lane {q} {k = k} xo r y lt nc (inj₁ ie) =
            homed-at (seat-row xo r) (≺-trans {st₀ ⊕ [ ix 0 ]} {st₀ ⊕ [ ix 1 ]} {k} (ticks st₀ 0) lt)
              (trans (inst-⊕ st₀ [ ix 0 ]) (trans (sym (inst-⊕ st₀ [ ix 1 ])) (sym ie)))
            where st₀ = LaneRec.seat (RC′ xo)
          homed-lane {k = k} xo r y lt nc (inj₂ (k₀ , end , y₀ , un₀ , nl₀ , im₀ , lt₀ , ie)) =
            dec (hand? k₀)
              (λ h → homed-at (hand-row xo r y₀′ (lane-past xo y₀′) nc₀ h)
                       (past-child (ix 0) lt₀ (lane-apart xo y₀′ y lt₀)) (trans (inst-⊕ k₀ [ ix 0 ]) ie))
              (λ nh → homed-at (lane-merge xo r y₀′ nc₀ un₀ nl₀ im₀ (λ _ → nh)) lt₀ ie)
            where
              y₀′ = rt-of xo y y₀
              nc₀ = λ o → nc (off-up o (≺→≼ {k₀} {k} lt₀))
          homed-lane {k = k} xo r y lt nc (inj₂ (k₀ , out _ , y₀ , un₀ , nl₀ , im₀ , lt₀ , ie)) =
            homed-at (lane-merge xo r (rt-of xo y y₀) (λ o → nc (off-up o (≺→≼ {k₀} {k} lt₀))) un₀ nl₀ im₀ (λ ())) lt₀ ie
          homed-lane {k = k} xo r y lt nc (inj₂ (k₀ , skip , y₀ , un₀ , nl₀ , im₀ , lt₀ , ie)) =
            homed-at (lane-merge xo r (rt-of xo y y₀) (λ o → nc (off-up o (≺→≼ {k₀} {k} lt₀))) un₀ nl₀ im₀ (λ ())) lt₀ ie
          homed-lane xo r y lt nc (inj₂ (k₀ , pin _ , y₀ , () , _))

          putAt-lane : ∀ {q a k e} (xo : oM q (out a)) → Runs q → RT xo k e → RS xo ≺ k → ¬ Off q k
                     → Corr.PutAt (lane-corr (RC′ xo)) k → MPutAt k
          putAt-lane xo r y lt nc ((l , e′ , y* , pu) , h) =
            (l , proj₁ any , proj₂ any , lane-put← xo y lt pu) , homed-lane xo r y lt nc h
            where any = lane-any* xo (runs→ xo r) (rt*-of xo y y*) (put-on xo r y lt nc pu) (put-unhanded xo y (rt*-of xo y y*) pu)

          putAt-src : ∀ {k} → oM k skip → CO.PutAt k → MPutAt k
          putAt-src x ((l , e′ , y , pu) , h) =
            (srcAt l , proj₁ (src-row* y (λ _ → put-live x pu)) , proj₂ (src-row* y (λ _ → put-live x pu)) , src-put← x pu y) , homed-src x h

        ----------------------------------------------------------------------
        -- A ROW'S PART: a value's marker, a source row (the source's row and
        -- the merge's agreeing, unpinned alike), a lane row (the lane's and
        -- the merge's agreeing but at the lane's end), or a hand-off's row.
        data Part : Pos → Ev B → Set where
          pmark : ∀ {q a} → oM q (out a) → Part (q ⊕ [ ix 0 ]) skip
          psrc  : ∀ {k e₀ e} → oM k e₀ → (∀ {a} → ¬ e₀ ≡ out a) → (Unpinned e → Unpinned e₀) → Part k e
          plane : ∀ {q a k e₀ e} (xo : oM q (out a)) → RT xo k e₀ → RS xo ≺ k
                → (¬ e₀ ≡ end → e₀ ≡ e) → (e₀ ≡ end → ¬ Hand k) → Part k e
          phand : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → Runs q → ¬ Off q c → Hand c → Part (c ⊕ [ ix 0 ]) skip

        part : ∀ {k e} → MJ.Jc k e → Part k e
        part (Joining.val xo)               = pmark xo
        part (Joining.step x)               = psrc x (λ ()) (λ u → u)
        part (Joining.opin x)               = psrc x (λ ()) (λ u → u)
        part (Joining.oend x _)             = psrc x (λ ()) (λ _ → tt)
        part (Joining.opass x _)            = psrc x (λ ()) (λ _ → tt)
        part (Joining.lane xo _ y _ w)      = plane xo (proj₁ (lane→ xo y)) (proj₂ (lane→ xo y)) (λ _ → refl) (λ { refl _ → w })
        part (Joining.lend xo _ y _ nh _)   = plane xo (proj₁ (lane→ xo y)) (proj₂ (lane→ xo y)) (λ _ → refl) (λ _ → nh)
        part (Joining.lpass xo _ y _ nh _)  = plane xo (proj₁ (lane→ xo y)) (proj₂ (lane→ xo y)) (λ ne → ⊥-elim (ne refl)) (λ _ → nh)
        part (Joining.hand xo r y nc h)     = phand xo (proj₁ (lane→ xo y)) (proj₂ (lane→ xo y)) r nc h
        part (Joining.left xo _ y _ _)      = plane xo (proj₁ (lane→ xo y)) (proj₂ (lane→ xo y)) (λ _ → refl) (λ ())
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
        OuterAt : Pos → Set
        OuterAt k = (Σ (Ev A) λ e₀ → oM k e₀ × (∀ {a} → ¬ e₀ ≡ out a)) ⊎ (Σ Pos λ q → Σ A λ a → oM q (out a) × k ≡ q ⊕ [ ix 0 ])

        LaneAt : Pos → Pos → Ev B → Set
        LaneAt q k e = Σ A λ a → Σ (oM q (out a)) λ xo → Σ (Ev B) λ e₀ → RT xo k e₀ × RS xo ≺ k × (¬ e₀ ≡ end → e₀ ≡ e) × (e₀ ≡ end → ¬ Hand k)

        -- Two rows of different parts.
        Apart : Pos → Pos → Ev B → Ev B → Set
        Apart k k′ e e′ = (OuterAt k × Σ Pos λ q′ → LaneAt q′ k′ e′) ⊎ ((Σ Pos λ q → LaneAt q k e) × OuterAt k′)
                          ⊎ (Σ Pos λ q → Σ Pos λ q′ → LaneAt q k e × LaneAt q′ k′ e′ × ¬ q ≡ q′)

        -- Two rows: of one lane, both the outer's, apart, or one a
        -- hand-off's.
        data Pair (k k′ : Pos) (e e′ : Ev B) : Set where
          same  : ∀ {q a e₀ e₀′} (xo : oM q (out a))
                → RT xo k e₀ → RS xo ≺ k → (¬ e₀ ≡ end → e₀ ≡ e)
                → RT xo k′ e₀′ → RS xo ≺ k′ → (¬ e₀′ ≡ end → e₀′ ≡ e′) → Pair k k′ e e′
          outer : OuterAt k → OuterAt k′ → Pair k k′ e e′
          apart : Apart k k′ e e′ → Pair k k′ e e′
          handed : HandAt k ⊎ HandAt k′ → Pair k k′ e e′

        pair-same : ∀ {k k′ e e′ q q′ a a′ e₀ e₀′} (eq : q ≡ q′) (ea : a ≡ a′) (xo : oM q (out a)) (xo′ : oM q′ (out a′))
                  → RT xo k e₀ → RS xo ≺ k → (¬ e₀ ≡ end → e₀ ≡ e)
                  → RT xo′ k′ e₀′ → RS xo′ ≺ k′ → (¬ e₀′ ≡ end → e₀′ ≡ e′) → Pair k k′ e e′
        pair-same refl refl xo xo′ y ly ee y′ ly′ ee′ = same xo y ly ee (rt-irr xo′ xo y′) (lane-past xo (rt-irr xo′ xo y′)) ee′

        pair : ∀ {k k′ e e′} → Part k e → Part k′ e′ → Pair k k′ e e′
        pair (phand xo y ly _ _ h) _ = handed (inj₁ (_ , _ , xo , _ , y , ly , h , refl))
        pair (pmark _) (phand xo′ y′ ly′ _ _ h′) = handed (inj₂ (_ , _ , xo′ , _ , y′ , ly′ , h′ , refl))
        pair (psrc _ _ _) (phand xo′ y′ ly′ _ _ h′) = handed (inj₂ (_ , _ , xo′ , _ , y′ , ly′ , h′ , refl))
        pair (plane _ _ _ _ _) (phand xo′ y′ ly′ _ _ h′) = handed (inj₂ (_ , _ , xo′ , _ , y′ , ly′ , h′ , refl))
        pair (plane {q = q} {a = a} xo y ly ee nh) (plane {q = q′} {a = a′} xo′ y′ ly′ ee′ nh′) =
          dec (q ≟ᵖ q′) (λ eq → pair-same eq (o-func xo (subst (λ z → oM z (out a′)) (sym eq) xo′)) xo xo′ y ly ee y′ ly′ ee′)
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
        held-apart : ∀ {q a k e₀} (xo : oM q (out a)) → RT xo k e₀ → RS xo ≺ k → OuterAt k → ⊥
        held-apart xo y ly (inj₁ (_ , x , _))           = nj (trans (sym (mg-unheld x)) (mg-holder xo y ly))
        held-apart xo y ly (inj₂ (_ , _ , xo′ , refl)) = nj (trans (sym (mg-mark-unheld xo′)) (mg-holder xo y ly))

        -- A lane's working row is the merge's: a pin no outer pin, as the
        -- lane holds it.
        lane-row : ∀ {q a k e} (xo : oM q (out a)) → Runs q → RT xo k e → RS xo ≺ k → ¬ Off q k → Work e
                 → TR (Pd op) k e
        lane-row {e = out _} xo r y ly nc w = j← (Joining.lane xo r (→lane xo y ly) nc w) tt
        lane-row {e = skip}  xo r y ly nc w = j← (Joining.lane xo r (→lane xo y ly) nc w) tt
        lane-row {e = pin _} xo r y ly nc w =
          unpin-pin← srcPins (P op) (tr← (Joining.lane xo r (→lane xo y ly) nc w))
            (λ m → held-apart xo y ly (inj₁ (_ , proj₂ (src-pk→ m) , (λ ()))))
        lane-row {e = end} xo r y ly nc ()

        -- The merge's pins are its lanes'.
        pin-not-j : ∀ {k r} → TR (Pd op) k (pin r) → OuterAt k → MJ.Jc k (pin r) → ⊥
        pin-not-j x o (Joining.opin x₀)                = no-opin x x₀
        pin-not-j x o (Joining.lane xo _ y _ _) = held-apart xo (proj₁ (lane→ xo y)) (proj₂ (lane→ xo y)) o
        pin-not-j x o (Joining.left xo _ y _ _) = held-apart xo (proj₁ (lane→ xo y)) (proj₂ (lane→ xo y)) o
        pin-not-j x o (Joining.run () _)

    -- Each value's lane under its row, plain and elaborated.
    LnM : Pos → A → EmissionSet B
    LnM = At (λ a s → LM a s)

    LnM* : Pos → A → EmissionSet (IE B)
    LnM* = At (λ a s → LM* a s)

    -- A value's elaborated lane, under its elaborated value's row.
    mg-lane-at* : ∀ {q a l e′} → oM q (out a) → LM* a (st* q) l e′
                → LM* a (val* q ⊕ [ ix 1 ]) l e′ × (val* q ⊕ [ ix 1 ]) ≺ l
    mg-lane-at* {q} {a} {l} {e′} xo y =
      subst (λ z → LM* a z l e′ × z ≺ l) (st*-val (proj₁ (mg-valAt xo))) (y , world-after (InvAt.world I y) (InvAt.real I y))
      where I = tab-at n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) {ρ*c} Dc (stAd* q)

    -- An elaborated value's lane is its value's.
    mg-lane-of* : ∀ {q* a* l e*} → oM* q* (out a*) → LM* a* (q* ⊕ [ ix 1 ]) l e*
                → Σ Pos λ q → Σ A λ a → Σ (oM q (out a)) λ _ → LM* a (st* q) l e* × q* ≡ val* q
    mg-lane-of* {a* = a*} {l} {e*} xo* y* = go xo* y* (mg-val← xo*)
      where
        go : ∀ {q*} → oM* q* (out a*) → LM* a* (q* ⊕ [ ix 1 ]) l e* → (Σ Pos λ q → Σ A λ a → oM q (out a) × q* ≡ val* q)
           → Σ Pos λ q → Σ A λ a → Σ (oM q (out a)) λ _ → LM* a (st* q) l e* × q* ≡ val* q
        go x* y (q₀ , a₀ , xo , refl) =
          q₀ , a₀ , xo , subst (λ a′ → LM* a′ (st* q₀) l e*) (each-func x* (each-row xo))
                           (subst (λ z → LM* a* z l e*) (sym (st*-val (proj₁ (mg-valAt xo)))) y) , refl

    -- THE MERGE'S SEATING: each value's lane under its row, no hand-offs.
    -- By copatterns, so that two module copies of it compare by name: a
    -- `record` expression unfolds, and its proofs are compared.
    mergePlain : PlainSeating
    PlainSeating.Seats mergePlain = Lns
    PlainSeating.RC′ mergePlain = RC
    PlainSeating.RT mergePlain {q} {a} _ = LM a (q ⊕ [ ix 1 ])
    PlainSeating.Lane mergePlain = LnM
    PlainSeating.Hand mergePlain = λ _ → ⊥
    PlainSeating.rt-tab mergePlain = λ xo y → y
    PlainSeating.rt-of mergePlain = λ xo _ y → y
    PlainSeating.lns-unheld mergePlain = merge-unheld
    PlainSeating.lns-mark-unheld mergePlain = merge-mark-unheld
    PlainSeating.lns-end-above mergePlain = merge-end-above
    PlainSeating.lns-mark-above mergePlain = merge-mark-above
    PlainSeating.lns-holder mergePlain = λ xo y lt → merge-holder xo y lt
    PlainSeating.lane→ mergePlain = λ xo y → y
    PlainSeating.→lane mergePlain = λ xo y lt → y , lt
    PlainSeating.rt-irr mergePlain = λ xo xo′ y → y
    PlainSeating.hand? mergePlain = λ c → no (λ ())
    PlainSeating.hand-not-src mergePlain = λ xo y ()
    PlainSeating.seat-of mergePlain = λ xo → inj₁ refl
    PlainSeating.hand-unheld mergePlain = λ xo y ()
    PlainSeating.hand-above mergePlain = λ xo y ()

    mergeSeat : Seating
    Seating.plain mergeSeat = mergePlain
    Seating.RT* mergeSeat {q} {a} _ = LM* a (st* q)
    Seating.Lane* mergeSeat = LnM*
    Seating.Hand* mergeSeat = λ _ → ⊥
    Seating.rt*-tab mergeSeat = λ xo y → y
    Seating.rt*-of mergeSeat = λ xo _ y → y
    Seating.rt-of* mergeSeat = λ xo _ y → y
    Seating.lane-at* mergeSeat = λ xo y → mg-lane-at* xo y
    Seating.lane-of* mergeSeat = λ xo* y* → mg-lane-of* xo* (proj₁ y*)
    Seating.hand→* mergeSeat = λ xo y ()
    Seating.hand*← mergeSeat = λ xo y ()
    Seating.put-unhanded mergeSeat = λ xo y y* pu ()

    open Seated mergeSeat public

    -- THE MERGE: every value runs, no lane is cut off.
    mergeJ : Joiner
    Joiner.op        mergeJ = mergeᶠ nothing
    Joiner.Runs      mergeJ = λ _ → ⊤
    Joiner.Off       mergeJ = λ _ _ → ⊥
    Joiner.Runs*     mergeJ = λ _ → ⊤
    Joiner.Off*      mergeJ = λ _ _ → ⊥
    Joiner.tr→       mergeJ x = merge-tr→ n f s {ρ} p x
    Joiner.tr←       mergeJ j = merge-tr← n f s {ρ} p j
    Joiner.tr*→      mergeJ y = merge-tr→ n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} c₁ y
    Joiner.tr*←      mergeJ j = merge-tr← n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} c₁ j
    Joiner.done?     mergeJ = λ c → done-dec (λ _ → ⊤) (λ _ → ⊥) (λ _ → yes tt) (λ _ → no (λ ())) (Tab n s ρ p) (λ a q → Tab n (f a) ρ q) c
    Joiner.done*?    mergeJ = λ c → done-dec (λ _ → ⊤) (λ _ → ⊥) (λ _ → yes tt) (λ _ → no (λ ())) (Tab n eachS ρ*c c₁) (λ a q → Tab n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c q) c
    Joiner.runs→     mergeJ = λ _ _ → tt
    Joiner.runs←     mergeJ = λ _ _ → tt
    Joiner.off-up    mergeJ = λ { () }
    Joiner.left-on   mergeJ = λ _ _ _ _ → inj₁ (λ ())
    Joiner.left-on*  mergeJ = λ _ _ _ _ → inj₁ (λ ())
    Joiner.left-pin* mergeJ = λ { _ _ _ _ _ _ _ () }
    Joiner.img-on    mergeJ = λ { _ _ _ _ _ _ _ () }
    Joiner.put-on    mergeJ = λ { _ _ _ _ _ _ () }
    Joiner.on←       mergeJ = λ { _ _ _ _ _ _ _ _ () }
    Joiner.seat-runs mergeJ = λ { _ _ _ _ () }
    Joiner.lead-on   mergeJ = λ _ _ _ _ _ _ _ _ _ → inj₁ (λ ())

  -- THE MERGE'S CORRESPONDENCE, ITS PARTS.
  module Over (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    open Joiners Os Ls al lk public
    open Joins mergeJ public
