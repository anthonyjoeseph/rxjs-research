{-# OPTIONS --guardedness #-}

-- THE PLAIN MERGE'S CORRESPONDENCE (`Over.mg-corr`), assembled from its
-- parts'.  A merge row is its join constructor's (`part`): a value's
-- marker, a source row, or a row of the lane its value runs.  A source
-- row is the source's (`Rel.corr`), read through the shared hot and
-- `each` (`srcAt`); a marker its elaborated value's; a lane row its
-- lane's (`simultaneous.LaneCorr`), read through `laneˢ` (`lφ`).
--
-- One part's rows carry their part's correspondence over field by field.
-- Two rows of different parts order as nothing a part says: the `-x`
-- leaves state it, and the outer's two kinds of row (a marker, a source
-- row) the `-o` leaves.  A lane row placed by its lane leading its
-- instant leads the merge's only if no other part's row of that instant
-- comes first (`place-lead`).
--
-- A lane's row past the lane's end is a pin the lane's correspondence
-- does not place, the lane no longer live there; the merge, still live,
-- places it (`pin-past-end`, `place-past-end`).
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
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (T?; _×-dec_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)

open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; _<ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; Work; pin; _≼_; _≺_; Ev; out; skip; end; EmissionSet; Ended; At; module Joining)
open import simultaneous.Readings using (instantOf)
open import denotation.Laws.Worlds using (_⊑_; InvAt; world-after; ⊕-identityʳ)
open import denotation.Laws.Worlds.Leaves using (out-inj)
open import simultaneous.LaneEnd using (corr-end)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≼-refl; ticks; ≺→≼)
open import simultaneous.Horizon using (past-child)
open import simultaneous.HorizonJoin using (module MergeJ)
open import simultaneous.CutParts using (merge-tr→; merge-tr←)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableCorr using (Rel; Corr; nl-ev)
open import simultaneous.TableKit using (TR; m-ss; m-ee; ends) renaming (M to Matches)
open import simultaneous.Attribution using (One; Shown; Live)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TableEnv using (Ren; Tab; Admits; EnvR; lw; lw*; Linked; Aligned; maps; Out; tab-at; tab-func; _⊕ˡ_)
open import simultaneous.HorizonTree using (Cut)
open import simultaneous.TableFlat using (unpin-pin)
open import simultaneous.MergeEach using (module MergeEach)
open import simultaneous.LaneCorr using (module LaneCorr)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)

-- A row's instant is its descendants'.
inst-ˡ : ∀ x (ls : List Label) → instantOf (x ⊕ˡ ls) ≡ instantOf x
inst-ˡ x []       = refl
inst-ˡ x (l ∷ ls) = trans (inst-ˡ (x ⊕ [ l ]) ls) (inst-⊕ x [ l ])

-- An equivalence of equations, its sides rewritten.
⇔-subst : ∀ {X : Set} {a a′ b b′ c c′ d d′ : X} → a ≡ a′ → b ≡ b′ → c ≡ c′ → d ≡ d′ → (a ≡ b ⇔ c ≡ d) → (a′ ≡ b′ ⇔ c′ ≡ d′)
⇔-subst refl refl refl refl h = h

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
  -- An end row among rows, at or before `c`, holding `P`.
  endRows? : ∀ {X : Set} (P : Pos → Set) → (∀ k → Dec (P k)) → (rs : List (Tb.Row X)) → ∀ c
           → Dec (Σ Pos λ c₀ → (c₀ , end) ∈ rs × P c₀ × c₀ ≼ c)
  endRows? P P? [] c = no (λ { (_ , () , _) })
  endRows? {X} P P? ((k , e) ∷ rs) c with endRows? P P? rs c
  ... | yes (c₀ , m , pc , le) = yes (c₀ , there m , pc , le)
  ... | no nr = hd e (P? k) (T? (c <ᵖ k))
    where
      hd : ∀ (e′ : Ev X) → Dec (P k) → Dec (c ≺ k) → Dec (Σ Pos λ c₀ → (c₀ , end) ∈ ((k , e′) ∷ rs) × P c₀ × c₀ ≼ c)
      hd end (yes pk) (no nck) = yes (k , here refl , pk , nck)
      hd end (no npk) _ = no (λ { (_ , here refl , pk , _) → npk pk ; (c₀ , there m , pc , le) → nr (c₀ , m , pc , le) })
      hd end (yes _) (yes ck) = no (λ { (_ , here refl , _ , le) → le ck ; (c₀ , there m , pc , le) → nr (c₀ , m , pc , le) })
      hd (out _) _ _ = no (λ { (_ , here () , _) ; (c₀ , there m , pc , le) → nr (c₀ , m , pc , le) })
      hd skip    _ _ = no (λ { (_ , here () , _) ; (c₀ , there m , pc , le) → nr (c₀ , m , pc , le) })
      hd (pin _) _ _ = no (λ { (_ , here () , _) ; (c₀ , there m , pc , le) → nr (c₀ , m , pc , le) })

  -- An end of a listed table, at or before `c`, holding `P`.
  endedP? : ∀ {X : Set} (m : Maybe (Tb.Listed X)) (P : Pos → Set) → (∀ k → Dec (P k)) → ∀ c
          → Dec (Σ Pos λ c₀ → (TR m c₀ end × P c₀) × c₀ ≼ c)
  endedP? nothing  P P? c = no (λ { (_ , ((_ , () , _) , _) , _) })
  endedP? (just L) P P? c with endRows? P P? (Tb.rows L) c
  ... | yes (c₀ , m , pc , le) = yes (c₀ , ((L , refl , m) , pc) , le)
  ... | no nr = no (λ { (c₀ , ((_ , refl , m) , pc) , le) → nr (c₀ , m , pc , le) })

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

  -- What a plain merge's end waits on, over listed tables: each lane
  -- begun before it ended at or before it.
  LaneDone : ∀ {X Y : Set} → (X → Pos → Maybe (Tb.Listed Y)) → Pos → Pos → X → Set
  LaneDone L c q a = ⊤ → q ≺ c → ¬ ⊥ → Ended (At (λ a′ s′ → TR (L a′ s′)) q a) c

  LanesDone : ∀ {X Y : Set} → Maybe (Tb.Listed X) → (X → Pos → Maybe (Tb.Listed Y)) → Pos → Set
  LanesDone m L c = ∀ {q a} → TR m q (out a) → LaneDone L c q a

  lane-done? : ∀ {X Y : Set} (L : X → Pos → Maybe (Tb.Listed Y)) c q a → Dec (LaneDone L c q a)
  lane-done? L c q a with T? (q <ᵖ c) | endedP? (L a (q ⊕ [ ix 1 ])) ((q ⊕ [ ix 1 ]) ≺_) (λ k → T? ((q ⊕ [ ix 1 ]) <ᵖ k)) c
  ... | no nqc | _      = yes (λ _ qc _ → ⊥-elim (nqc qc))
  ... | yes qc | yes en = yes (λ _ _ _ → en)
  ... | yes qc | no ne  = no (λ h → ne (h tt qc (λ ())))

  lanes-done? : ∀ {X Y : Set} (m : Maybe (Tb.Listed X)) (L : X → Pos → Maybe (Tb.Listed Y)) c → Dec (LanesDone m L c)
  lanes-done? nothing  L c = yes (λ { (_ , () , _) })
  lanes-done? (just M) L c with vals? (LaneDone L c) (lane-done? L c) (Tb.rows M)
  ... | yes h = yes (λ { (_ , refl , m) → h m })
  ... | no nh = no (λ h → nh (λ m → h (M , refl , m)))

  -- A plain merge's end over listed tables.
  done-dec : ∀ {X Y : Set} (m : Maybe (Tb.Listed X)) (L : X → Pos → Maybe (Tb.Listed Y)) c → Dec (Ended (TR m) c × LanesDone m L c)
  done-dec m L c = ended? m c ×-dec lanes-done? m L c

module MergeCorr {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeEach n f s ρ uρ ρι ρ* uρ* env p p* ad ad* public
  module LC = LaneCorr n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  -- The share's reader and the lanes' flatMap begin in one instant.
  ic₁ : instantOf c₁ ≡ instantOf sp*
  ic₁ = trans (inst-⊕ c₂ [ ix 1 ]) (trans (inst-⊕ c₃ [ ix 0 ]) (trans (inst-⊕ (p* ⊕ [ ix 0 ]) [ ix 0 ]) (trans (inst-⊕ p* [ ix 0 ])
          (sym (inst-ˡ p* (ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []))))))

  module Over (Os : Src) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ p p*) (lk : Linked p p*) where
    open Each Os Ls Lc public
    open LC.Over Os Ls Lc using (lane-corr)

    Q′ : ℕ → Maybe (Tb.Listed (IE B))
    Q′ N = listC (3 + N) n (core (mergeᶠ nothing)) (ρ*c N) c₁

    RL : ∀ {N} → LaneRec N → Pos → Set
    RL {N} R = Rel.Late (Out.rel (LaneRec.lane R)) N

    LM : A → Pos → ℕ → EmissionSet B
    LM a q = Cut n (f a) ρ q

    LM* : A → Pos → ℕ → EmissionSet (IE B)
    LM* a q = Cut n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c q

    module MJ  = MergeJ oM LM
    module MJ* = MergeJ oM* LM*

    -- The merge's rows are its join's, the image's its elaborated join's.
    j→ : ∀ {N k e} → TR (Pd (mergeᶠ nothing) N) k e → MJ.Jc N k e
    j→ {N} x = merge-tr→ n f s uρ p (pd-sub {mergeᶠ nothing} {N} x)

    j← : ∀ {N k e} → MJ.Jc N k e → Unpinned e → TR (Pd (mergeᶠ nothing) N) k e
    j← {N} j un = pd-keep {mergeᶠ nothing} {N} (merge-tr← n f s uρ p j) un

    j*→ : ∀ {N l e} → TR (Q′ N) l e → MJ*.Jc N l e
    j*→ {N} y = merge-tr→ n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} y

    j*← : ∀ {N l e} → MJ*.Jc N l e → TR (Q′ N) l e
    j*← {N} j = merge-tr← n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} j

    -- WHAT THE MERGE'S CORRESPONDENCE OWES, field by field.
    MImaged : ℕ → Pos → Ev B → Set
    MImaged N k e = Σ (Ev (IE B)) λ e′ → TR (Q′ N) (φ′ N k) e′ × Matches e e′

    MHomed : ℕ → Pos → Set
    MHomed N k = instantOf k ≡ instantOf p
               ⊎ Σ Pos λ k₀ → Σ (Ev B) λ e₀ → TR (Pd (mergeᶠ nothing) N) k₀ e₀ × Unpinned e₀ × ¬ Late′ N k₀ × MImaged N k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

    MPutAt : ℕ → Pos → Set
    MPutAt N k = (Σ Pos λ l → Σ (Ev (IE B)) λ e′ → TR (Q′ N) l e′ × Put′ N k l) × MHomed N k

    MLeads : ℕ → Pos → Set
    MLeads N k = ∀ {k′ e′} → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′

    MPinAt : ℕ → Pos → Pos → Set
    MPinAt N k r = (Σ Pos λ l → Σ Pos λ p′ → TR (Q′ N) l (pin p′) × Put′ N k l
                     × (∀ {k₀ a} → TR (Pd (mergeᶠ nothing) N) k₀ (out a) → φ′ N k₀ ≺ p′ → k₀ ≺ r)) × MHomed N k

    MPlace : ℕ → Pos → Set
    MPlace N m = instantOf m ≡ instantOf c₁
               ⊎ Σ Pos λ k → Σ (Ev B) λ e → TR (Pd (mergeᶠ nothing) N) k e × Unpinned e × ¬ Late′ N k × MImaged N k e × (φ′ N k ≼ m ⊎ MLeads N k) × instantOf (φ′ N k) ≡ instantOf m

    -- The lane a value runs.
    RC : ∀ N {q a} → oM N q (out a) → LaneRec N
    RC N {q} {a} xo = valRec N (valAt q a (proj₁ (mg-valAt N xo)))

    o-func : ∀ {N q a a′} → oM N q (out a) → oM N q (out a′) → a ≡ a′
    o-func x x′ with tab-func n s uρ (lw env) ad x x′
    ... | refl = refl

    nj : ∀ {N} {R : LaneRec N} → nothing ≡ just R → ⊥
    nj ()

    lane-φ : ∀ {N q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → φ′ N k ≡ lφ (RC N xo) k
    lane-φ {N} {k = k} xo y lt = cong (λ h → rowφ N k h (ends-above k (Lns N))) (mg-holder N xo y lt)

    lane-late→ : ∀ {N q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Late′ N k → RL (RC N xo) k
    lane-late→ {N} {k = k} xo y lt l = subst (lateAt N k) (mg-holder N xo y lt) l

    lane-nl : ∀ {N q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → ¬ Late′ N k → ¬ RL (RC N xo) k
    lane-nl {N} {k = k} xo y lt nl l = nl (subst (lateAt N k) (sym (mg-holder N xo y lt)) l)

    lane-put← : ∀ {N q a k e l} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → lPut (RC N xo) k l → Put′ N k l
    lane-put← {N} {k = k} {l = l} xo y lt pu = subst (putAt N k l) (sym (mg-holder N xo y lt)) pu

    lane-put→ : ∀ {N q a k e l} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Put′ N k l → lPut (RC N xo) k l
    lane-put→ {N} {k = k} {l = l} xo y lt pu = subst (putAt N k l) (mg-holder N xo y lt) pu

    -- A row its lane puts is no end of the lane's.
    lane-at : ∀ {N q a k e₀ e l} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e₀ → (¬ e₀ ≡ end → e₀ ≡ e) → lPut (RC N xo) k l
            → LM a (q ⊕ [ ix 1 ]) N k e
    lane-at {N} {k = k} {end}   xo y ee (_ , ef) = ⊥-elim (subst T (trans (sym (endAt-I (LaneRec.tab (RC N xo)) y)) ef) tt)
    lane-at {N} {k = k} {out _} xo y ee _        = subst (TR (LaneRec.tab (RC N xo)) k) (ee (λ ())) y
    lane-at {N} {k = k} {skip}  xo y ee _        = subst (TR (LaneRec.tab (RC N xo)) k) (ee (λ ())) y
    lane-at {N} {k = k} {pin _} xo y ee _        = subst (TR (LaneRec.tab (RC N xo)) k) (ee (λ ())) y

    src-late→ : ∀ {N k e} → oM N k e → Late′ N k → RO.Late N k
    src-late→ {N} {k} x l = proj₂ (subst (lateAt N k) (mg-unheld N x) l)

    src-late← : ∀ {N k e} → oM N k e → RO.Late N k → Late′ N k
    src-late← {N} {k} x l = subst (lateAt N k) (sym (mg-unheld N x)) ((_ , x) , l)

    src-put← : ∀ {N k e l′} → oM N k e → RO.Put N k l′ → Put′ N k (srcAt N l′)
    src-put← {N} {k} {l′ = l′} x pu = subst (putAt N k (srcAt N l′)) (sym (mg-unheld N x)) (inj₁ (l′ , pu , refl))

    mark-late : ∀ {N q a} → oM N q (out a) → ¬ Late′ N (q ⊕ [ ix 0 ])
    mark-late {N} {q} xo l = RO.flat xo (proj₂ (proj₁ (subst (lateAt N (q ⊕ [ ix 0 ])) (mg-mark-unheld N xo) l)))

    end-late : ∀ {N c} → oM N c end → ¬ Late′ N c
    end-late {N} x l = nl-ev (RO.corr N) x (λ ()) (src-late→ x l)

    lane-end-late : ∀ {N q a c} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N c end → (q ⊕ [ ix 1 ]) ≺ c → ¬ Late′ N c
    lane-end-late {N} xo y lt l = nl-ev (lane-corr (RC N xo)) y (λ ()) (lane-late→ xo y lt l)

    -- A source's pin is no merge row.
    no-opin : ∀ {N k r} → TR (Pd (mergeᶠ nothing) N) k (pin r) → oM N k (pin r) → ⊥
    no-opin {N} x x₀ = unpin-pin (srcPins N) (P (mergeᶠ nothing) N) x (src-pk← x₀)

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

    each-func : ∀ {N q a a′} → oM* N q (out a) → oM* N q (out a′) → a ≡ a′
    each-func x x′ = out-inj (tab-func n eachS {ρ*c} uρ*c Dc ad₁ x x′)

    lane-past : ∀ N {q a k e} → oM N q (out a) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k
    lane-past N {q} {a} xo y = world-after (InvAt.world I y) (InvAt.real I y)
      where I = tab-at n (f a) uρ (lw env) (valAd N xo) N

    lane-past* : ∀ N {q a l e′} → oM N q (out a) → LM* a (st* N q) N l e′ → st* N q ≺ l
    lane-past* N {q} {a} xo y = world-after (InvAt.world I y) (InvAt.real I y)
      where I = tab-at n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) {ρ*c} uρ*c Dc (valAd* N xo) N

    -- An elaborated value's lane is its value's.
    lane-of* : ∀ N {q* a* l e*} → oM* N q* (out a*) → LM* a* (q* ⊕ [ ix 1 ]) N l e*
             → Σ Pos λ q → Σ A λ a → Σ (oM N q (out a)) λ _ → LM* a (st* N q) N l e*
    lane-of* N {q*} {a*} {l} {e*} xo* y* = q₀ , a₀ , xo , subst₂ (λ a′ q′ → LM* a′ q′ N l e*) a≡ (cong (_⊕ [ ix 1 ]) eq) y*
      where
        v = mg-val← N xo*
        q₀ = proj₁ v
        a₀ = proj₁ (proj₂ v)
        xo = proj₁ (proj₂ (proj₂ v))
        eq = proj₂ (proj₂ (proj₂ v))
        a≡ : a* ≡ a₀
        a≡ = each-func (subst (λ z → oM* N z (out a*)) eq xo*) (each-row xo)

    -- A JOIN ENDS OR PASSES AS ITS IMAGE DOES.
    done? : ∀ N c → Dec (MJ.J.Done N c)
    done? N c = done-dec (listC (3 + N) n s (ρ N) p) (λ a q → listC (3 + N) n (f a) (ρ N) q) c

    done*? : ∀ N c → Dec (MJ*.J.Done N c)
    done*? N c = done-dec (listC (3 + N) n eachS (ρ*c N) c₁) (λ a q → listC (3 + N) n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) (ρ*c N) q) c

    postulate
      done-src  : ∀ N {c} → oM N c end → MJ.J.Done N c ⇔ MJ*.J.Done N (srcφ N c)
      done-lane : ∀ N {q a c} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N c end → (q ⊕ [ ix 1 ]) ≺ c
                → MJ.J.Done N c ⇔ MJ*.J.Done N (lφ (RC N xo) c)

    s*-end : ∀ {N c} → oM N c end → S* N (RO.φ N c) end
    s*-end {N} {c} x with CO.row→ N x tt
    ... | inj₁ ((e′ , y , mt) , _) = subst (S* N (RO.φ N c)) (proj₁ mt tt) y
    ... | inj₂ (() , _)

    lane-end* : ∀ N {q a c} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N c end → LM* a (st* N q) N (lφ (RC N xo) c) end
    lane-end* N xo y = corr-end (lane-corr (RC N xo)) y

    -- An elaborated lane's row, not its end, is the elaborated merge's.
    lane-row* : ∀ N {q a l e′} → oM N q (out a) → LM* a (st* N q) N l e′ → Work e′ → TR (Q′ N) l e′
    lane-row* N xo y w = j*← (Joining.lane (each-row xo) tt (y , lane-past* N xo y) (λ ()) w)

    -- Any elaborated lane's row shows a row of the elaborated merge.
    lane-any* : ∀ N {q a l e′} → oM N q (out a) → LM* a (st* N q) N l e′ → Σ (Ev (IE B)) (TR (Q′ N) l)
    lane-any* N {l = l} {end} xo y = dec (done*? N l)
                                         (λ d → end , j*← (Joining.lend (each-row xo) tt (y , lane-past* N xo y) (λ ()) (λ ()) d))
                                         (λ nd → skip , j*← (Joining.lpass (each-row xo) tt (y , lane-past* N xo y) (λ ()) (λ ()) nd))
    lane-any* N {e′ = out v} xo y = out v , lane-row* N xo y tt
    lane-any* N {e′ = skip}  xo y = skip  , lane-row* N xo y tt
    lane-any* N {e′ = pin r} xo y = pin r , lane-row* N xo y tt

    -- Any row of the source's image shows a row of the elaborated merge,
    -- through `each`.
    src-row* : ∀ N {l e′} → S* N l e′ → (¬ e′ ≡ end → Live (S* N) l) → Σ (Ev (IE B)) (TR (Q′ N) (srcAt N l))
    src-row* N {l} {end} y _ = dec (done*? N (srcAt N l))
                               (λ d → end , j*← (Joining.oend (each-end N y) d))
                               (λ nd → skip , j*← (Joining.opass (each-end N y) nd))
    src-row* N {e′ = out _} y lv = skip , j*← (Joining.step (each-skip N y (λ ()) (lv (λ ()))))
    src-row* N {e′ = skip}  y lv = skip , j*← (Joining.step (each-skip N y (λ ()) (lv (λ ()))))
    src-row* N {e′ = pin _} y lv = skip , j*← (Joining.step (each-skip N y (λ ()) (lv (λ ()))))

    ----------------------------------------------------------------------
    -- IMAGES, part by part.
    img-mark : ∀ N {q a} → oM N q (out a) → MImaged N (q ⊕ [ ix 0 ]) skip
    img-mark N xo = skip , subst (λ z → TR (Q′ N) z skip) (sym (mg-φ-mark N xo)) (j*← (Joining.val (each-row xo))) , m-ss {B}

    img-step : ∀ N {k} → oM N k skip → ¬ RO.Late N k → CO.Imaged N k skip → MImaged N k skip
    img-step N x nl (e′ , y , mt) =
      skip , subst (λ z → TR (Q′ N) z skip) (sym (mg-φ-src N x (λ ()) tt))
               (j*← (Joining.step (each-skip N y (skip-not-end mt) (live-img N x tt nl (skip-live N x))))) , m-ss {B}

    img-end : ∀ N {c} → oM N c end → MJ.J.Done N c → MImaged N c end
    img-end N x d =
      end , subst (λ z → TR (Q′ N) z end) (sym (mg-φ-src N x (λ ()) tt))
              (j*← (Joining.oend (each-end N (s*-end x)) (Equivalence.to (done-src N x) d))) , m-ee {B}

    img-pass : ∀ N {c} → oM N c end → ¬ MJ.J.Done N c → MImaged N c skip
    img-pass N x nd =
      skip , subst (λ z → TR (Q′ N) z skip) (sym (mg-φ-src N x (λ ()) tt))
               (j*← (Joining.opass (each-end N (s*-end x)) (λ d* → nd (Equivalence.from (done-src N x) d*)))) , m-ss {B}

    img-lane : ∀ N {q a k e} (xo : oM N q (out a)) (y : LM a (q ⊕ [ ix 1 ]) N k e) (lt : (q ⊕ [ ix 1 ]) ≺ k) → Work e
             → Corr.Imaged (lane-corr (RC N xo)) k e → MImaged N k e
    img-lane N xo y lt w (e′ , y* , mt) = e′ , subst (λ z → TR (Q′ N) z e′) (sym (lane-φ xo y lt)) (lane-row* N xo y* (work* w mt)) , mt

    img-lend : ∀ N {q a c} (xo : oM N q (out a)) (y : LM a (q ⊕ [ ix 1 ]) N c end) (lt : (q ⊕ [ ix 1 ]) ≺ c) → MJ.J.Done N c → MImaged N c end
    img-lend N xo y lt d =
      end , subst (λ z → TR (Q′ N) z end) (sym (lane-φ xo y lt))
              (j*← (Joining.lend (each-row xo) tt (lane-end* N xo y , lane-past* N xo (lane-end* N xo y)) (λ ()) (λ ())
                     (Equivalence.to (done-lane N xo y lt) d))) , m-ee {B}

    img-lpass : ∀ N {q a c} (xo : oM N q (out a)) (y : LM a (q ⊕ [ ix 1 ]) N c end) (lt : (q ⊕ [ ix 1 ]) ≺ c) → ¬ MJ.J.Done N c → MImaged N c skip
    img-lpass N xo y lt nd =
      skip , subst (λ z → TR (Q′ N) z skip) (sym (lane-φ xo y lt))
               (j*← (Joining.lpass (each-row xo) tt (lane-end* N xo y , lane-past* N xo (lane-end* N xo y)) (λ ()) (λ ())
                      (λ d* → nd (Equivalence.from (done-lane N xo y lt) d*)))) , m-ss {B}

    -- A merge row with its image.
    MRow : ℕ → Pos → Set
    MRow N k = Σ (Ev B) λ e → TR (Pd (mergeᶠ nothing) N) k e × Unpinned e × ¬ Late′ N k × MImaged N k e

    -- A source row's: a skip itself, an end the merge's end or pass.
    src-merge : ∀ N {k e} → oM N k e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → ¬ RO.Late N k → CO.Imaged N k e → MRow N k
    src-merge N {e = out a} _ ne _ _ _ = ⊥-elim (ne refl)
    src-merge N {e = pin _} _ _ () _ _
    src-merge N {e = skip} x _ _ nl im = skip , j← (Joining.step x) tt , tt , (λ l → nl (src-late→ x l)) , img-step N x nl im
    src-merge N {k} {end} x _ _ _ _ =
      dec (done? N k) (λ d → end  , j← (Joining.oend x d) tt , tt , end-late x , img-end N x d)
                      (λ nd → skip , j← (Joining.opass x nd) tt , tt , end-late x , img-pass N x nd)

    -- A lane row's: its own, or at the lane's end the merge's end or pass.
    lane-merge : ∀ N {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → Unpinned e
               → ¬ RL (RC N xo) k → Corr.Imaged (lane-corr (RC N xo)) k e → MRow N k
    lane-merge N {e = pin _} _ _ () _ _
    lane-merge N {k = k} {end} xo y _ _ _ =
      dec (done? N k)
        (λ d → end  , j← (Joining.lend xo tt (y , lane-past N xo y) (λ ()) (λ ()) d) tt , tt , lane-end-late xo y (lane-past N xo y)
                    , img-lend N xo y (lane-past N xo y) d)
        (λ nd → skip , j← (Joining.lpass xo tt (y , lane-past N xo y) (λ ()) (λ ()) nd) tt , tt , lane-end-late xo y (lane-past N xo y)
                     , img-lpass N xo y (lane-past N xo y) nd)
    lane-merge N {e = out v} xo y _ nl im =
      out v , j← (Joining.lane xo tt (y , lane-past N xo y) (λ ()) tt) tt , tt , (λ l → nl (lane-late→ xo y (lane-past N xo y) l))
            , img-lane N xo y (lane-past N xo y) tt im
    lane-merge N {e = skip} xo y _ nl im =
      skip , j← (Joining.lane xo tt (y , lane-past N xo y) (λ ()) tt) tt , tt , (λ l → nl (lane-late→ xo y (lane-past N xo y) l))
           , img-lane N xo y (lane-past N xo y) tt im

    -- A merge row imaged before `k`, in `k`'s instant.
    homed-at : ∀ N {k₀ k} → MRow N k₀ → k₀ ≺ k → instantOf k₀ ≡ instantOf k → MHomed N k
    homed-at N {k₀} (e₁ , x₁ , un₁ , nl₁ , im₁) lt ie = inj₂ (k₀ , e₁ , x₁ , un₁ , nl₁ , im₁ , lt , ie)

    -- A value's marker.
    mark-row : ∀ N {q a} → oM N q (out a) → MRow N (q ⊕ [ ix 0 ])
    mark-row N xo = skip , j← (Joining.val xo) tt , tt , mark-late xo , img-mark N xo

    homed-src : ∀ N {k e} → oM N k e → CO.Homed N k → MHomed N k
    homed-src N x (inj₁ ie) = inj₁ ie
    homed-src N {k} x (inj₂ (k₀ , out a , x₀ , _ , _ , _ , lt , ie)) =
      homed-at N (mark-row N x₀) (past-child (ix 0) lt (src-apart x₀ x lt)) (trans (inst-⊕ k₀ [ ix 0 ]) ie)
    homed-src N x (inj₂ (k₀ , skip , x₀ , un₀ , nl₀ , im₀ , lt , ie)) = homed-at N (src-merge N x₀ (λ ()) un₀ nl₀ im₀) lt ie
    homed-src N x (inj₂ (k₀ , end , x₀ , un₀ , nl₀ , im₀ , lt , ie))  = homed-at N (src-merge N x₀ (λ ()) un₀ nl₀ im₀) lt ie
    homed-src N x (inj₂ (k₀ , pin _ , x₀ , () , _))

    homed-lane : ∀ N {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k
               → Corr.Homed (lane-corr (RC N xo)) k → MHomed N k
    homed-lane N {q} {k = k} xo y lt (inj₁ ie) =
      homed-at N (mark-row N xo) (≺-trans {q ⊕ [ ix 0 ]} {q ⊕ [ ix 1 ]} {k} (ticks q 0) lt)
        (trans (inst-⊕ q [ ix 0 ]) (trans (sym (inst-⊕ q [ ix 1 ])) (sym ie)))
    homed-lane N xo y lt (inj₂ (k₀ , e₀ , y₀ , un₀ , nl₀ , im₀ , lt₀ , ie)) = homed-at N (lane-merge N xo y₀ un₀ nl₀ im₀) lt₀ ie

    putAt-src : ∀ N {k} → oM N k skip → CO.PutAt N k → MPutAt N k
    putAt-src N x ((l , e′ , y , pu) , h) =
      (srcAt N l , proj₁ (src-row* N y (λ _ → put-live N x pu)) , proj₂ (src-row* N y (λ _ → put-live N x pu)) , src-put← x pu) , homed-src N x h

    putAt-lane : ∀ N {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k
               → Corr.PutAt (lane-corr (RC N xo)) k → MPutAt N k
    putAt-lane N xo y lt ((l , e′ , y* , pu) , h) =
      (l , proj₁ (lane-any* N xo y*) , proj₂ (lane-any* N xo y*) , lane-put← xo y lt pu) , homed-lane N xo y lt h

    ----------------------------------------------------------------------
    -- A ROW'S PART: a value's marker, a source row (the source's row and
    -- the merge's agreeing, unpinned alike), or a lane row (the lane's and
    -- the merge's agreeing but at the lane's end).
    data Part (N : ℕ) : Pos → Ev B → Set where
      pmark : ∀ {q a} → oM N q (out a) → Part N (q ⊕ [ ix 0 ]) skip
      psrc  : ∀ {k e₀ e} → oM N k e₀ → (∀ {a} → ¬ e₀ ≡ out a) → (Unpinned e → Unpinned e₀) → Part N k e
      plane : ∀ {q a k e₀ e} → oM N q (out a) → LM a (q ⊕ [ ix 1 ]) N k e₀ → (q ⊕ [ ix 1 ]) ≺ k
            → (¬ e₀ ≡ end → e₀ ≡ e) → Part N k e

    part : ∀ {N k e} → MJ.Jc N k e → Part N k e
    part (Joining.val xo)                    = pmark xo
    part (Joining.step x)                    = psrc x (λ ()) (λ u → u)
    part (Joining.opin x)                    = psrc x (λ ()) (λ u → u)
    part (Joining.oend x _)                  = psrc x (λ ()) (λ _ → tt)
    part (Joining.opass x _)                 = psrc x (λ ()) (λ _ → tt)
    part (Joining.lane xo _ (y , lt) _ _)    = plane xo y lt (λ _ → refl)
    part (Joining.lend xo _ (y , lt) _ _ _)  = plane xo y lt (λ _ → refl)
    part (Joining.lpass xo _ (y , lt) _ _ _) = plane xo y lt (λ ne → ⊥-elim (ne refl))
    part (Joining.hand _ _ _ _ ())
    part (Joining.left xo _ (y , lt) _ _)    = plane xo y lt (λ _ → refl)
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

    LaneAt : ℕ → Pos → Pos → Set
    LaneAt N q k = Σ A λ a → oM N q (out a) × Σ (Ev B) λ e₀ → LM a (q ⊕ [ ix 1 ]) N k e₀ × (q ⊕ [ ix 1 ]) ≺ k

    -- Two rows of different parts.
    Apart : ℕ → Pos → Pos → Set
    Apart N k k′ = (OuterAt N k × Σ Pos λ q′ → LaneAt N q′ k′) ⊎ ((Σ Pos λ q → LaneAt N q k) × OuterAt N k′)
                 ⊎ (Σ Pos λ q → Σ Pos λ q′ → LaneAt N q k × LaneAt N q′ k′ × ¬ q ≡ q′)

    -- Two rows: of one lane, both the outer's, or apart.
    data Pair (N : ℕ) (k k′ : Pos) (e e′ : Ev B) : Set where
      same  : ∀ {q a e₀ e₀′} (xo : oM N q (out a))
            → LM a (q ⊕ [ ix 1 ]) N k e₀ → (q ⊕ [ ix 1 ]) ≺ k → (¬ e₀ ≡ end → e₀ ≡ e)
            → LM a (q ⊕ [ ix 1 ]) N k′ e₀′ → (q ⊕ [ ix 1 ]) ≺ k′ → (¬ e₀′ ≡ end → e₀′ ≡ e′) → Pair N k k′ e e′
      outer : OuterAt N k → OuterAt N k′ → Pair N k k′ e e′
      apart : Apart N k k′ → Pair N k k′ e e′

    pair-same : ∀ {N k k′ e e′ q q′ a a′ e₀ e₀′} → q ≡ q′ → a ≡ a′ → (xo : oM N q (out a))
              → LM a (q ⊕ [ ix 1 ]) N k e₀ → (q ⊕ [ ix 1 ]) ≺ k → (¬ e₀ ≡ end → e₀ ≡ e)
              → LM a′ (q′ ⊕ [ ix 1 ]) N k′ e₀′ → (q′ ⊕ [ ix 1 ]) ≺ k′ → (¬ e₀′ ≡ end → e₀′ ≡ e′) → Pair N k k′ e e′
    pair-same refl refl xo y ly ee y′ ly′ ee′ = same xo y ly ee y′ ly′ ee′

    pair : ∀ {N k k′ e e′} → Part N k e → Part N k′ e′ → Pair N k k′ e e′
    pair {N} (plane {q = q} {a = a} xo y ly ee) (plane {q = q′} {a = a′} xo′ y′ ly′ ee′) =
      dec (q ≟ᵖ q′) (λ eq → pair-same eq (o-func xo (subst (λ z → oM N z (out a′)) (sym eq) xo′)) xo y ly ee y′ ly′ ee′)
                    (λ ne → apart (inj₂ (inj₂ (q , q′ , (a , xo , _ , y , ly) , (a′ , xo′ , _ , y′ , ly′) , ne))))
    pair (plane {q = q} {a = a} xo y ly _) (pmark xo′)       = apart (inj₂ (inj₁ ((q , a , xo , _ , y , ly) , inj₂ (_ , _ , xo′ , refl))))
    pair (plane {q = q} {a = a} xo y ly _) (psrc x′ ne′ _)   = apart (inj₂ (inj₁ ((q , a , xo , _ , y , ly) , inj₁ (_ , x′ , ne′))))
    pair (pmark xo) (plane {q = q′} {a = a′} xo′ y′ ly′ _)   = apart (inj₁ (inj₂ (_ , _ , xo , refl) , q′ , a′ , xo′ , _ , y′ , ly′))
    pair (psrc x ne _) (plane {q = q′} {a = a′} xo′ y′ ly′ _) = apart (inj₁ (inj₁ (_ , x , ne) , q′ , a′ , xo′ , _ , y′ , ly′))
    pair (pmark xo)    (pmark xo′)      = outer (inj₂ (_ , _ , xo , refl)) (inj₂ (_ , _ , xo′ , refl))
    pair (pmark xo)    (psrc x′ ne′ _)  = outer (inj₂ (_ , _ , xo , refl)) (inj₁ (_ , x′ , ne′))
    pair (psrc x ne _) (pmark xo′)      = outer (inj₁ (_ , x , ne)) (inj₂ (_ , _ , xo′ , refl))
    pair (psrc x ne _) (psrc x′ ne′ _)  = outer (inj₁ (_ , x , ne)) (inj₁ (_ , x′ , ne′))

    -- A lane's row is no outer row: the lane holds it.
    held-apart : ∀ {N q a k e₀} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e₀ → (q ⊕ [ ix 1 ]) ≺ k → OuterAt N k → ⊥
    held-apart {N} xo y ly (inj₁ (_ , x , _))           = nj (trans (sym (mg-unheld N x)) (mg-holder N xo y ly))
    held-apart {N} xo y ly (inj₂ (_ , _ , xo′ , refl)) = nj (trans (sym (mg-mark-unheld N xo′)) (mg-holder N xo y ly))

    -- The merge's pins are its lanes'.
    pin-not-j : ∀ {N k r} → TR (Pd (mergeᶠ nothing) N) k (pin r) → OuterAt N k → MJ.Jc N k (pin r) → ⊥
    pin-not-j x o (Joining.opin x₀)                = no-opin x x₀
    pin-not-j x o (Joining.lane xo _ (y , ly) _ _) = held-apart xo y ly o
    pin-not-j x o (Joining.left xo _ (y , ly) _ _) = held-apart xo y ly o
    pin-not-j x o (Joining.run () _)

    pin-not-outer : ∀ {N k r} → TR (Pd (mergeᶠ nothing) N) k (pin r) → OuterAt N k → ⊥
    pin-not-outer x o = pin-not-j x o (j→ x)

    ----------------------------------------------------------------------
    -- THE PARTS' ORDER AMONG THEMSELVES: the outer's two kinds of row, and
    -- rows of different parts.
    --
    -- DEAD ROUTE: the `-x` leaves off the parts' records.  Two parts' rows
    --   reading one hot row `h` lie at `h ⊕ [ sub e ]` and `h ⊕ [ sub e′ ]`,
    --   ordered by their readers' subscriptions; a record says of its images
    --   only their order against the hots' rows and its own (`Rest.cuts`,
    --   `Rest.self`), never that a read's image reads the hot row's image, so
    --   no record orders the one reader's elaborated subscription against
    --   the other's.
    postulate
      mono-o : ∀ N {k k′ e e′} → TR (Pd (mergeᶠ nothing) N) k e → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′
             → OuterAt N k → OuterAt N k′ → φ′ N k ≺ φ′ N k′
      mono-x : ∀ N {k k′ e e′} → TR (Pd (mergeᶠ nothing) N) k e → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′
             → Apart N k k′ → φ′ N k ≺ φ′ N k′
      inst-o : ∀ N {k k′ e e′} → TR (Pd (mergeᶠ nothing) N) k e → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
             → OuterAt N k → OuterAt N k′ → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
      inst-x : ∀ N {k k′ e e′} → TR (Pd (mergeᶠ nothing) N) k e → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
             → Apart N k k′ → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
      put-before-o : ∀ N {k l k′ e′} → TR (Pd (mergeᶠ nothing) N) k skip → Put′ N k l → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                   → OuterAt N k → OuterAt N k′ → l ≼ φ′ N k′
      put-before-x : ∀ N {k l k′ e′} → TR (Pd (mergeᶠ nothing) N) k skip → Put′ N k l → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                   → Apart N k k′ → l ≼ φ′ N k′
      pin-before-x : ∀ N {k r l k′ e′} → TR (Pd (mergeᶠ nothing) N) k (pin r) → Put′ N k l → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                   → Apart N k k′ → l ≼ φ′ N k′
      -- a lane row's image is in the image's first instant exactly when
      -- the row is in the merge's
      home-lane : ∀ N {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e
                → ¬ RL (RC N xo) k → (instantOf (lφ (RC N xo) k) ≡ instantOf c₁ ⇔ instantOf k ≡ instantOf p)
      -- a lane pin's connect bounds the other lanes' values imaged before
      -- its elaborated pin
      pin-past-x : ∀ N {q a k r l p′ q₀ a₀ k₀ b} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k
                 → LM* a (st* N q) N l (pin p′) → lPut (RC N xo) k l
                 → oM N q₀ (out a₀) → ¬ q₀ ≡ q → LM a₀ (q₀ ⊕ [ ix 1 ]) N k₀ (out b) → (q₀ ⊕ [ ix 1 ]) ≺ k₀ → φ′ N k₀ ≺ p′ → k₀ ≺ r
      -- a lane row leading its lane's instant, placed in the merge's
      place-lead : ∀ N {q a k e m} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e
                 → ¬ RL (RC N xo) k → Corr.Imaged (lane-corr (RC N xo)) k e
                 → Corr.Leads (lane-corr (RC N xo)) k → instantOf (lφ (RC N xo) k) ≡ instantOf m → MPlace N m

    -- The source's place, read through `each`.
    postulate
      place-each : ∀ N {m e*} → oM* N m e* → Live (TR (Q′ N)) m → MPlace N m

    -- A LANE PAST ITS END, the merge still live there.
    postulate
      pin-past-end : ∀ N {q a k r c} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k
                   → LM a (q ⊕ [ ix 1 ]) N c end → c ≺ k → Live (TR (Pd (mergeᶠ nothing) N)) k → MPinAt N k r
      place-past-end : ∀ N {q a m e* c} (xo : oM N q (out a)) → LM* a (st* N q) N m e* → LM* a (st* N q) N c end → c ≺ m
                     → Live (TR (Q′ N)) m → MPlace N m

    ----------------------------------------------------------------------
    -- THE FIELDS.  Each splits its row's join by pattern, never by a
    -- `with`: a `with` here abstracts over a context holding the
    -- elaborated tables.
    row-step : ∀ N {k} (x₀ : oM N k skip) → (CO.Imaged N k skip × ¬ RO.Late N k) ⊎ (_≡_ {A = Ev A} skip skip × CO.PutAt N k)
             → (MImaged N k skip × ¬ Late′ N k) ⊎ (_≡_ {A = Ev B} skip skip × MPutAt N k)
    row-step N x₀ (inj₁ (im , nl)) = inj₁ (img-step N x₀ nl im , λ l → nl (src-late→ x₀ l))
    row-step N x₀ (inj₂ (_ , pa))  = inj₂ (refl , putAt-src N x₀ pa)

    row-lane : ∀ N {q a k e} (xo : oM N q (out a)) (y : LM a (q ⊕ [ ix 1 ]) N k e) (ly : (q ⊕ [ ix 1 ]) ≺ k) → Work e
             → (Corr.Imaged (lane-corr (RC N xo)) k e × ¬ RL (RC N xo) k) ⊎ (e ≡ skip × Corr.PutAt (lane-corr (RC N xo)) k)
             → (MImaged N k e × ¬ Late′ N k) ⊎ (e ≡ skip × MPutAt N k)
    row-lane N xo y ly w (inj₁ (im , nl)) = inj₁ (img-lane N xo y ly w im , λ l → nl (lane-late→ xo y ly l))
    row-lane N xo y ly w (inj₂ (eq , pa)) = inj₂ (eq , putAt-lane N xo y ly pa)

    row-j : ∀ N {k e} → MJ.Jc N k e → Unpinned e → (MImaged N k e × ¬ Late′ N k) ⊎ (e ≡ skip × MPutAt N k)
    row-j N (Joining.val xo) un                    = inj₁ (img-mark N xo , mark-late xo)
    row-j N (Joining.step x₀) un                   = row-step N x₀ (CO.row→ N x₀ tt)
    row-j N (Joining.opin _) un                    = ⊥-elim un
    row-j N (Joining.oend x₀ d) un                 = inj₁ (img-end N x₀ d , end-late x₀)
    row-j N (Joining.opass x₀ nd) un               = inj₁ (img-pass N x₀ nd , end-late x₀)
    row-j N (Joining.lane xo _ (y , ly) _ w) un    = row-lane N xo y ly w (Corr.row→ (lane-corr (RC N xo)) y un)
    row-j N (Joining.lend xo _ (y , ly) _ _ d) un  = inj₁ (img-lend N xo y ly d , lane-end-late xo y ly)
    row-j N (Joining.lpass xo _ (y , ly) _ _ nd) un = inj₁ (img-lpass N xo y ly nd , lane-end-late xo y ly)
    row-j N (Joining.hand _ _ _ _ ()) un
    row-j N (Joining.left _ _ _ _ _) un            = ⊥-elim un
    row-j N (Joining.run () _) un
    row-j N (Joining.rend () _ _) un
    row-j N (Joining.rpass () _ _) un
    row-j N (Joining.rhand () _) un

    row→′ : ∀ N {k e} → TR (Pd (mergeᶠ nothing) N) k e → Unpinned e → (MImaged N k e × ¬ Late′ N k) ⊎ (e ≡ skip × MPutAt N k)
    row→′ N x un = row-j N (j→ x) un

    late-lane : ∀ N {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k
              → e ≡ skip × Corr.PutAt (lane-corr (RC N xo)) k → e ≡ skip × MPutAt N k
    late-lane N xo y ly (eq , pa) = eq , putAt-lane N xo y ly pa

    late-j : ∀ N {k e} → Late′ N k → MJ.Jc N k e → e ≡ skip × MPutAt N k
    late-j N l (Joining.val xo)    = ⊥-elim (mark-late xo l)
    late-j N l (Joining.step x₀)   = refl , putAt-src N x₀ (proj₂ (CO.late-put N (src-late→ x₀ l) x₀))
    late-j N l (Joining.opin x₀)   = ⊥-elim (pin-skip (proj₁ (CO.late-put N (src-late→ x₀ l) x₀)))
    late-j N l (Joining.oend x₀ _)  = ⊥-elim (end-late x₀ l)
    late-j N l (Joining.opass x₀ _) = ⊥-elim (end-late x₀ l)
    late-j N l (Joining.lane xo _ (y , ly) _ _) = late-lane N xo y ly (Corr.late-put (lane-corr (RC N xo)) (lane-late→ xo y ly l) y)
    late-j N l (Joining.lend xo _ (y , ly) _ _ _)  = ⊥-elim (lane-end-late xo y ly l)
    late-j N l (Joining.lpass xo _ (y , ly) _ _ _) = ⊥-elim (lane-end-late xo y ly l)
    late-j N l (Joining.hand _ _ _ _ ())
    late-j N l (Joining.left xo _ (y , ly) _ _) = ⊥-elim (pin-skip (proj₁ (Corr.late-put (lane-corr (RC N xo)) (lane-late→ xo y ly l) y)))
    late-j N l (Joining.run () _)
    late-j N l (Joining.rend () _ _)
    late-j N l (Joining.rpass () _ _)
    late-j N l (Joining.rhand () _)

    late-put′ : ∀ N {k e} → Late′ N k → TR (Pd (mergeᶠ nothing) N) k e → e ≡ skip × MPutAt N k
    late-put′ N l x = late-j N l (j→ x)

    -- A lane pin's connect bounds the values imaged before its elaborated
    -- pin: its own lane's as the lane says.
    bound-same : ∀ N {q a r p′ a₀ k₀ b} (xo : oM N q (out a)) → a₀ ≡ a
               → (∀ {k₀ b} → LM a (q ⊕ [ ix 1 ]) N k₀ (out b) → lφ (RC N xo) k₀ ≺ p′ → k₀ ≺ r)
               → LM a₀ (q ⊕ [ ix 1 ]) N k₀ (out b) → (q ⊕ [ ix 1 ]) ≺ k₀ → φ′ N k₀ ≺ p′ → k₀ ≺ r
    bound-same N {p′ = p′} xo refl bd y₀ ly₀ lt = bd y₀ (subst (_≺ p′) (lane-φ xo y₀ ly₀) lt)

    bound-at : ∀ N {q a r p′ q₀ a₀ k₀ b} (xo : oM N q (out a))
             → (∀ {k₀ b} → LM a (q ⊕ [ ix 1 ]) N k₀ (out b) → lφ (RC N xo) k₀ ≺ p′ → k₀ ≺ r)
             → q₀ ≡ q → oM N q₀ (out a₀) → LM a₀ (q₀ ⊕ [ ix 1 ]) N k₀ (out b) → (q₀ ⊕ [ ix 1 ]) ≺ k₀ → φ′ N k₀ ≺ p′ → k₀ ≺ r
    bound-at N xo bd refl xo₀ y₀ ly₀ lt = bound-same N xo (o-func xo₀ xo) bd y₀ ly₀ lt

    bound-j : ∀ N {q a k r l p′ k₀ b} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k
            → LM* a (st* N q) N l (pin p′) → lPut (RC N xo) k l
            → (∀ {k₀ b} → LM a (q ⊕ [ ix 1 ]) N k₀ (out b) → lφ (RC N xo) k₀ ≺ p′ → k₀ ≺ r)
            → MJ.Jc N k₀ (out b) → φ′ N k₀ ≺ p′ → k₀ ≺ r
    bound-j N {q} xo y ly y* pu bd (Joining.lane {q = q₀} xo₀ _ (y₀ , ly₀) _ _) lt =
      dec (q₀ ≟ᵖ q) (λ eq → bound-at N xo bd eq xo₀ y₀ ly₀ lt) (λ ne → pin-past-x N xo y ly y* pu xo₀ ne y₀ ly₀ lt)
    bound-j N xo y ly y* pu bd (Joining.run () _) lt

    pin-bound : ∀ N {q a k r l p′} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k
              → LM* a (st* N q) N l (pin p′) → lPut (RC N xo) k l
              → (∀ {k₀ b} → LM a (q ⊕ [ ix 1 ]) N k₀ (out b) → lφ (RC N xo) k₀ ≺ p′ → k₀ ≺ r)
              → ∀ {k₀ b} → TR (Pd (mergeᶠ nothing) N) k₀ (out b) → φ′ N k₀ ≺ p′ → k₀ ≺ r
    pin-bound N xo y ly y* pu bd x₀ lt = bound-j N xo y ly y* pu bd (j→ x₀) lt

    pin-at : ∀ N {q a k r} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k
           → Corr.PinAt (lane-corr (RC N xo)) k r → MPinAt N k r
    pin-at N xo y ly ((l , p′ , y* , pu , bd) , h) =
      (l , p′ , lane-row* N xo y* tt , lane-put← xo y ly pu , pin-bound N xo y ly y* pu bd) , homed-lane N xo y ly h

    pin-live : ∀ N {q a k r} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k
             → Live (TR (Pd (mergeᶠ nothing) N)) k → Live (LM a (q ⊕ [ ix 1 ]) N) k ⊎ (Σ Pos λ c → LM a (q ⊕ [ ix 1 ]) N c end × c ≺ k)
             → MPinAt N k r
    pin-live N xo y ly lv (inj₁ lv′)           = pin-at N xo y ly (Corr.pin→ (lane-corr (RC N xo)) y lv′)
    pin-live N xo y ly lv (inj₂ (c , yc , ck)) = pin-past-end N xo y ly yc ck lv

    pin-lane : ∀ N {q a k r} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k
             → Live (TR (Pd (mergeᶠ nothing) N)) k → MPinAt N k r
    pin-lane N {k = k} xo y ly lv = pin-live N xo y ly lv (live? (LaneRec.tab (RC N xo)) k)

    pin-j : ∀ N {k r} → TR (Pd (mergeᶠ nothing) N) k (pin r) → Live (TR (Pd (mergeᶠ nothing) N)) k → MJ.Jc N k (pin r) → MPinAt N k r
    pin-j N x lv (Joining.opin x₀)                = ⊥-elim (no-opin x x₀)
    pin-j N x lv (Joining.lane xo _ (y , ly) _ _) = pin-lane N xo y ly lv
    pin-j N x lv (Joining.left xo _ (y , ly) _ _) = pin-lane N xo y ly lv
    pin-j N x lv (Joining.run () _)

    pin→′ : ∀ N {k r} → TR (Pd (mergeᶠ nothing) N) k (pin r) → Live (TR (Pd (mergeᶠ nothing) N)) k → MPinAt N k r
    pin→′ N x lv = pin-j N x lv (j→ x)

    put-pair : ∀ N {k l k′ e′} → TR (Pd (mergeᶠ nothing) N) k skip → Put′ N k l → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
             → Pair N k k′ skip e′ → l ≼ φ′ N k′
    put-pair N {l = l} x pl x′ un′ nl′ lt (same xo y ly ee y′ ly′ ee′) =
      subst (l ≼_) (sym (lane-φ xo y′ ly′))
        (Corr.put-before (lane-corr (RC N xo)) (lane-at xo y ee pu) pu y′ (unp₀ ee′ un′) (lane-nl xo y′ ly′ nl′) lt)
      where pu = lane-put→ xo y ly pl
    put-pair N x pl x′ un′ nl′ lt (outer o o′) = put-before-o N x pl x′ un′ nl′ lt o o′
    put-pair N x pl x′ un′ nl′ lt (apart ap)   = put-before-x N x pl x′ un′ nl′ lt ap

    put-before′ : ∀ N {k l k′ e′} → TR (Pd (mergeᶠ nothing) N) k skip → Put′ N k l → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′ → l ≼ φ′ N k′
    put-before′ N x pl x′ un′ nl′ lt = put-pair N x pl x′ un′ nl′ lt (pair (part (j→ x)) (part (j→ x′)))

    pin-pair : ∀ N {k r l k′ e′} → TR (Pd (mergeᶠ nothing) N) k (pin r) → Put′ N k l → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
             → Pair N k k′ (pin r) e′ → l ≼ φ′ N k′
    pin-pair N {l = l} x pl x′ un′ nl′ lt (same xo y ly ee y′ ly′ ee′) =
      subst (l ≼_) (sym (lane-φ xo y′ ly′))
        (Corr.pin-before (lane-corr (RC N xo)) (lane-at xo y ee pu) pu y′ (unp₀ ee′ un′) (lane-nl xo y′ ly′ nl′) lt)
      where pu = lane-put→ xo y ly pl
    pin-pair N x pl x′ un′ nl′ lt (outer o _) = ⊥-elim (pin-not-outer x o)
    pin-pair N x pl x′ un′ nl′ lt (apart ap)  = pin-before-x N x pl x′ un′ nl′ lt ap

    pin-before′ : ∀ N {k r l k′ e′} → TR (Pd (mergeᶠ nothing) N) k (pin r) → Put′ N k l → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′ → l ≼ φ′ N k′
    pin-before′ N x pl x′ un′ nl′ lt = pin-pair N x pl x′ un′ nl′ lt (pair (part (j→ x)) (part (j→ x′)))

    -- What an elaborated row shows, read back to the merge.
    Back : ℕ → Pos → Ev (IE B) → Set
    Back N l e′ = Σ Pos λ k → Σ (Ev B) λ e → l ≡ φ′ N k × TR (Pd (mergeᶠ nothing) N) k e × Unpinned e × ¬ Late′ N k × Matches e e′

    LaneOf : ℕ → Pos → Ev (IE B) → Set
    LaneOf N l e′ = Σ Pos λ q → Σ A λ a → Σ (oM N q (out a)) λ _ → LM* a (st* N q) N l e′

    shown-at : ∀ N {q a l e′} (xo : oM N q (out a)) → Work e′
             → (Σ Pos λ k → Σ (Ev B) λ e → l ≡ lφ (RC N xo) k × LM a (q ⊕ [ ix 1 ]) N k e × Unpinned e × ¬ RL (RC N xo) k × Matches e e′)
             → Back N l e′
    shown-at N xo w (k , e , eq , yk , un , nl , mt) =
      k , e , trans eq (sym (lane-φ xo yk lt)) , j← (Joining.lane xo tt (yk , lt) (λ ()) (work← w mt)) un , un
        , (λ l → nl (lane-late→ xo yk lt l)) , mt
      where lt = lane-past N xo yk

    shown-of : ∀ N {l e′} → Shown (One valuesOf) e′ → Work e′ → LaneOf N l e′ → Back N l e′
    shown-of N sh w (q , a , xo , y*′) = shown-at N xo w (Corr.shown← (lane-corr (RC N xo)) y*′ sh)

    shown-lane : ∀ N {q* a* l e′} → oM* N q* (out a*) → LM* a* (q* ⊕ [ ix 1 ]) N l e′ → Shown (One valuesOf) e′ → Work e′ → Back N l e′
    shown-lane N xo* y* sh w = shown-of N sh w (lane-of* N xo* y*)

    lend-end : ∀ N {q a l} (xo : oM N q (out a)) → MJ*.J.Done N l → ∀ k {e} → l ≡ lφ (RC N xo) k → LM a (q ⊕ [ ix 1 ]) N k e
             → Unpinned e → ¬ RL (RC N xo) k → Matches e end → e ≡ end → Back N l end
    lend-end N xo d* k eq yk un nl mt refl =
      k , end , trans eq (sym (lane-φ xo yk lt))
        , j← (Joining.lend xo tt (yk , lt) (λ ()) (λ ()) (Equivalence.from (done-lane N xo yk lt) (subst (MJ*.J.Done N) eq d*))) tt , tt
        , (λ l′ → nl (lane-late→ xo yk lt l′)) , mt
      where lt = lane-past N xo yk

    lend-at : ∀ N {q a l} (xo : oM N q (out a)) → MJ*.J.Done N l
            → (Σ Pos λ k → Σ (Ev B) λ e → l ≡ lφ (RC N xo) k × LM a (q ⊕ [ ix 1 ]) N k e × Unpinned e × ¬ RL (RC N xo) k × Matches e end)
            → Back N l end
    lend-at N xo d* (k , e , eq , yk , un , nl , mt) = lend-end N xo d* k eq yk un nl mt (ends un mt)

    lend-of : ∀ N {l} → MJ*.J.Done N l → LaneOf N l end → Back N l end
    lend-of N d* (q , a , xo , y*′) = lend-at N xo d* (Corr.shown← (lane-corr (RC N xo)) y*′ tt)

    shown-lend : ∀ N {q* a* l} → oM* N q* (out a*) → LM* a* (q* ⊕ [ ix 1 ]) N l end → MJ*.J.Done N l → Back N l end
    shown-lend N xo* y* d* = lend-of N d* (lane-of* N xo* y*)

    shown-end : ∀ N {l} → MJ*.J.Done N l → (Σ Pos λ c → oM N c end × l ≡ srcφ N c) → Back N l end
    shown-end N d* (c , xc , refl) =
      c , end , sym (mg-φ-src N xc (λ ()) tt) , j← (Joining.oend xc (Equivalence.from (done-src N xc) d*)) tt , tt , end-late xc , m-ee {B}

    shown-j : ∀ N {l e′} → Shown (One valuesOf) e′ → MJ*.Jc N l e′ → Back N l e′
    shown-j N sh (Joining.val _)     = ⊥-elim sh
    shown-j N sh (Joining.step _)    = ⊥-elim sh
    shown-j N sh (Joining.opin _)    = ⊥-elim sh
    shown-j N sh (Joining.opass _ _) = ⊥-elim sh
    shown-j N sh (Joining.oend x* d*) = shown-end N d* (each-end← N x*)
    shown-j N sh (Joining.lane xo* _ (y* , _) _ w)    = shown-lane N xo* y* sh w
    shown-j N sh (Joining.lend xo* _ (y* , _) _ _ d*) = shown-lend N xo* y* d*
    shown-j N sh (Joining.lpass _ _ _ _ _ _) = ⊥-elim sh
    shown-j N sh (Joining.hand _ _ _ _ ())
    shown-j N sh (Joining.left _ _ _ _ _)    = ⊥-elim sh
    shown-j N sh (Joining.run () _)
    shown-j N sh (Joining.rend () _ _)
    shown-j N sh (Joining.rpass () _ _)
    shown-j N sh (Joining.rhand () _)

    shown←′ : ∀ N {l e′} → TR (Q′ N) l e′ → Shown (One valuesOf) e′ → Back N l e′
    shown←′ N y sh = shown-j N sh (j*→ y)

    -- A value's marker places what lies past its elaborated lane's
    -- subscription in its instant.
    place-mark : ∀ N {q a m} → oM N q (out a) → (val* N q ⊕ [ ix 0 ]) ≼ m → instantOf (val* N q) ≡ instantOf m → MPlace N m
    place-mark N {q} {m = m} xo le ie =
      inj₂ (q ⊕ [ ix 0 ] , skip , j← (Joining.val xo) tt , tt , mark-late xo , img-mark N xo
           , inj₁ (subst (_≼ m) (sym (mg-φ-mark N xo)) le)
           , trans (cong instantOf (mg-φ-mark N xo)) (trans (inst-⊕ (val* N q) [ ix 0 ]) ie))

    place-v : ∀ N {q*} → (Σ Pos λ q → Σ A λ a → oM N q (out a) × q* ≡ val* N q) → MPlace N (q* ⊕ [ ix 0 ])
    place-v N (q , a , xo , refl) = place-mark N {m = val* N q ⊕ [ ix 0 ]} xo (≼-refl {val* N q ⊕ [ ix 0 ]}) (sym (inst-⊕ (val* N q) [ ix 0 ]))

    place-val : ∀ N {q* a*} → oM* N q* (out a*) → MPlace N (q* ⊕ [ ix 0 ])
    place-val N xo* = place-v N (mg-val← N xo*)

    place-row : ∀ N {q a k e₀ m} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e₀
              → lφ (RC N xo) k ≼ m → instantOf (lφ (RC N xo) k) ≡ instantOf m → MRow N k → MPlace N m
    place-row N {k = k} {m = m} xo yk le ie (e₁ , x₁ , un₁ , nl₁ , im₁) =
      inj₂ (k , e₁ , x₁ , un₁ , nl₁ , im₁ , inj₁ (subst (_≼ m) (sym (lane-φ xo yk lt)) le)
           , subst (λ z → instantOf z ≡ instantOf m) (sym (lane-φ xo yk lt)) ie)
      where lt = lane-past N xo yk

    place-in : ∀ N {q a m e*} (xo : oM N q (out a)) → LM* a (st* N q) N m e*
             → instantOf m ≡ instantOf (st* N q)
               ⊎ Σ Pos (λ k → Σ (Ev B) λ e → LM a (q ⊕ [ ix 1 ]) N k e × Unpinned e × ¬ RL (RC N xo) k × Corr.Imaged (lane-corr (RC N xo)) k e
                   × (lφ (RC N xo) k ≼ m ⊎ Corr.Leads (lane-corr (RC N xo)) k) × instantOf (lφ (RC N xo) k) ≡ instantOf m)
             → MPlace N m
    place-in N {q} {m = m} xo y*′ (inj₁ ie) =
      place-mark N {m = m} xo (≺→≼ {val* N q ⊕ [ ix 0 ]} {m} (≺-trans {val* N q ⊕ [ ix 0 ]} {st* N q} {m} (ticks (val* N q) 0) (lane-past* N xo y*′)))
        (trans (sym (inst-⊕ (val* N q) [ ix 1 ])) (sym ie))
    place-in N {m = m} xo y*′ (inj₂ (k , e , yk , un , nl , im , inj₂ ld , ie)) = place-lead N {m = m} xo yk (lane-past N xo yk) un nl im ld ie
    place-in N {m = m} xo y*′ (inj₂ (k , e , yk , un , nl , im , inj₁ le , ie)) = place-row N {m = m} xo yk le ie (lane-merge N xo yk un nl im)

    place-live : ∀ N {q a m e*} (xo : oM N q (out a)) → LM* a (st* N q) N m e* → Live (TR (Q′ N)) m
               → Live (LM* a (st* N q) N) m ⊎ (Σ Pos λ c → LM* a (st* N q) N c end × c ≺ m) → MPlace N m
    place-live N xo y*′ lv (inj₁ lv′)           = place-in N xo y*′ (Corr.place (lane-corr (RC N xo)) y*′ lv′)
    place-live N xo y*′ lv (inj₂ (c , yc , cm)) = place-past-end N xo y*′ yc cm lv

    place-of : ∀ N {m e*} → Live (TR (Q′ N)) m → LaneOf N m e* → MPlace N m
    place-of N {m} lv (q , a , xo , y*′) = place-live N xo y*′ lv (live? (Tab n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c (st* N q) N) m)

    place-lane : ∀ N {q* a* m e*} → oM* N q* (out a*) → LM* a* (q* ⊕ [ ix 1 ]) N m e* → Live (TR (Q′ N)) m → MPlace N m
    place-lane N xo* y* lv = place-of N lv (lane-of* N xo* y*)

    place-j : ∀ N {m e′} → Live (TR (Q′ N)) m → MJ*.Jc N m e′ → MPlace N m
    place-j N lv (Joining.val xo*)                    = place-val N xo*
    place-j N lv (Joining.step x*)                    = place-each N x* lv
    place-j N lv (Joining.opin x*)                    = place-each N x* lv
    place-j N lv (Joining.oend x* _)                  = place-each N x* lv
    place-j N lv (Joining.opass x* _)                 = place-each N x* lv
    place-j N lv (Joining.lane xo* _ (y* , _) _ _)    = place-lane N xo* y* lv
    place-j N lv (Joining.lend xo* _ (y* , _) _ _ _)  = place-lane N xo* y* lv
    place-j N lv (Joining.lpass xo* _ (y* , _) _ _ _) = place-lane N xo* y* lv
    place-j N lv (Joining.hand _ _ _ _ ())
    place-j N lv (Joining.left xo* _ (y* , _) _ _)    = place-lane N xo* y* lv
    place-j N lv (Joining.run () _)
    place-j N lv (Joining.rend () _ _)
    place-j N lv (Joining.rpass () _ _)
    place-j N lv (Joining.rhand () _)

    place′ : ∀ N {m e′} → TR (Q′ N) m e′ → Live (TR (Q′ N)) m → MPlace N m
    place′ N y lv = place-j N lv (j*→ y)

    mono-pair : ∀ N {k k′ e e′} → TR (Pd (mergeᶠ nothing) N) k e → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′
              → Pair N k k′ e e′ → φ′ N k ≺ φ′ N k′
    mono-pair N x x′ un un′ nl nl′ lt (same xo y ly ee y′ ly′ ee′) =
      subst₂ _≺_ (sym (lane-φ xo y ly)) (sym (lane-φ xo y′ ly′))
        (Corr.mono (lane-corr (RC N xo)) y y′ (unp₀ ee un) (unp₀ ee′ un′) (lane-nl xo y ly nl) (lane-nl xo y′ ly′ nl′) lt)
    mono-pair N x x′ un un′ nl nl′ lt (outer o o′) = mono-o N x x′ un un′ nl nl′ lt o o′
    mono-pair N x x′ un un′ nl nl′ lt (apart ap)   = mono-x N x x′ un un′ nl nl′ lt ap

    mono′ : ∀ N {k k′ e e′} → TR (Pd (mergeᶠ nothing) N) k e → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′ → φ′ N k ≺ φ′ N k′
    mono′ N x x′ un un′ nl nl′ lt = mono-pair N x x′ un un′ nl nl′ lt (pair (part (j→ x)) (part (j→ x′)))

    inst-pair : ∀ N {k k′ e e′} → TR (Pd (mergeᶠ nothing) N) k e → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
              → Pair N k k′ e e′ → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
    inst-pair N x x′ un un′ nl nl′ (same xo y ly ee y′ ly′ ee′) =
      ⇔-subst (cong instantOf (sym (lane-φ xo y ly))) (cong instantOf (sym (lane-φ xo y′ ly′))) refl refl
        (Corr.inst (lane-corr (RC N xo)) y y′ (unp₀ ee un) (unp₀ ee′ un′) (lane-nl xo y ly nl) (lane-nl xo y′ ly′ nl′))
    inst-pair N x x′ un un′ nl nl′ (outer o o′) = inst-o N x x′ un un′ nl nl′ o o′
    inst-pair N x x′ un un′ nl nl′ (apart ap)   = inst-x N x x′ un un′ nl nl′ ap

    inst′ : ∀ N {k k′ e e′} → TR (Pd (mergeᶠ nothing) N) k e → TR (Pd (mergeᶠ nothing) N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
          → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
    inst′ N x x′ un un′ nl nl′ = inst-pair N x x′ un un′ nl nl′ (pair (part (j→ x)) (part (j→ x′)))

    home-part : ∀ N {k e} → Unpinned e → ¬ Late′ N k → Part N k e → (instantOf (φ′ N k) ≡ instantOf c₁ ⇔ instantOf k ≡ instantOf p)
    home-part N un nl (pmark {q} xo) =
      ⇔-subst (sym (trans (cong instantOf (mg-φ-mark N xo)) (trans (inst-⊕ (val* N q) [ ix 0 ]) (inst-ˡ (RO.φ N q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])))))
        (sym ic₁) (sym (inst-⊕ q [ ix 0 ])) refl
        (CO.home N xo tt (nl-ev (RO.corr N) xo (λ ())))
    home-part N un nl (psrc {k} x₀ ne up) =
      ⇔-subst (sym (trans (cong instantOf (mg-φ-src N x₀ ne (up un))) (src-inst N (RO.φ N k)))) (sym ic₁) refl refl
        (CO.home N x₀ (up un) (λ l → nl (src-late← x₀ l)))
    home-part N un nl (plane xo y ly ee) =
      ⇔-subst (cong instantOf (sym (lane-φ xo y ly))) refl refl refl (home-lane N xo y ly (unp₀ ee un) (lane-nl xo y ly nl))

    home′ : ∀ N {k e} → TR (Pd (mergeᶠ nothing) N) k e → Unpinned e → ¬ Late′ N k → (instantOf (φ′ N k) ≡ instantOf c₁ ⇔ instantOf k ≡ instantOf p)
    home′ N x un nl = home-part N un nl (part (j→ x))

    mg-corr : ∀ N → Corr {B} p c₁ (φ′ N) (Put′ N) (Late′ N) (TR (Pd (mergeᶠ nothing) N)) (TR (Q′ N))
    mg-corr N = record
      { row→ = row→′ N ; late-put = late-put′ N ; pin→ = pin→′ N ; put-before = put-before′ N ; pin-before = pin-before′ N
      ; shown← = shown←′ N ; place = place′ N ; mono = mono′ N ; inst = inst′ N ; home = home′ N }
