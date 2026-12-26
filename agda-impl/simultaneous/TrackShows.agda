{-# OPTIONS --safe --guardedness #-}

-- A BINDER'S TRACKER SHOWS ITS ANNOTATED ROWS through the trackers'
-- merges: a row of the annotation past where its tracker reads, below a
-- position the trackers have few rows before, is the tracker's own row
-- one `sub` below it, a value as its routes and a silent row silent.
module simultaneous.TrackShows where

open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (lookup)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Bool.Properties using (T-≡)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; map; connected; mergeᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh; <ᵖ-down)
open import denotation.EmissionSet using (EmissionSet; Den; Proper; module Op; hot; enter; DenEnv; Ev; out; skip; pin; end; Few;
  Truncate; Rejoin; shown; heard; ended; Bare; Work; LaneOf; MapT; map-out; map-skip; map-pin;
  map-end; module Merge; at-out; on-out; _≺_; _≼_)
open import denotation.Read using (Visible)
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-≺-≺; ≺→≼; ≼-or-≻)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; InvD; Shows; world-after; hot-shows)
open import denotation.Laws.Worlds.Leaves using (of-inv; of-reach)
open import denotation.Laws.Shows using (k-shows; shows-k)
open import denotation.Laws.ShowsOps using (sk-of; sk-mapT)
open import denotation.Laws.Lift using (few-lift; few-below)
open import denotation.Laws.Rejoined using (row-reach)
open import denotation.Laws.Count using (em)
open import denotation.Up using (up; up-⊕)
import denotation.Laws.ShowsJoin as SJ
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.HeldComb using (ev)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.HeldConnEv using (shows-ev)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; Routes; trackers) renaming (past to routes-past)

-- Where a binder stands among the binders: the index its tracker reports.
pos : ∀ {X : Set} {Γ : List Set} → X ∈ Γ → ℕ
pos (here _)  = zero
pos (there j) = suc (pos j)

-- Where the trackers merged at `s` read a binder's tracker: down the
-- merge's `false` side once per binder before it, then its `true` side.
Jt : ∀ {X : Set} {Γ : List Set} → X ∈ Γ → Pos → Pos
Jt (here _)  s = (s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]
Jt (there j) s = Jt j ((s ⊕ [ ix 1 ]) ⊕ [ ix 1 ])

-- A map, under every approximant as under the meaning.
map-ev : ∀ m {Δ A B} (g : A → B) (o : Obs Timeline Δ A) (env : DenEnv Δ) → ev m (map g o) env ≡ Op.map g (ev m o env)
map-ev nothing  g o env = refl
map-ev (just n) g o env = refl

-- A binder read, likewise.
conn-ev : ∀ m {Δ X} (x : X ∈ Δ) (env : DenEnv Δ) → ev m (connected x) env ≡ lookup env x
conn-ev nothing  x env = refl
conn-ev (just n) x env = refl

-- A TWO-WAY MERGE at `s`: each side read at its value's second child.
module Two {B H} (F : Bool → Den B) (IF : ∀ b → InvD H (F b)) (shF : ∀ b s → Ok H s → Shows (enter (F b) s)) (s : Pos) (oks : Ok H s) where
  o : EmissionSet Bool
  o = enter (Op.of (true ∷ false ∷ [])) s

  module MJ = Merge F o
  module FL (n : ℕ) = SJ.Flat {n = n} (Op.of (true ∷ false ∷ [])) F (of-inv _) IF s oks (sk-of _ s) (λ b s′ ok′ → shows-k (shF b s′ ok′))

  sh : Shows MJ.JoinT
  sh = k-shows λ n → FL.sk-merge n

  Oq : Bool → Pos
  Oq true  = s ⊕ [ ix 0 ]
  Oq false = s ⊕ [ ix 1 ]

  orow : ∀ b → o (Oq b) (out b)
  orow true  = at-out , of-reach s 0 (true ∷ false ∷ []) {s ⊕ [ ix 0 ]} {out true}
  orow false = on-out at-out , of-reach s 0 (true ∷ false ∷ []) {s ⊕ [ ix 1 ]} {out false}

  okL : ∀ b → Ok H (Oq b ⊕ [ ix 1 ])
  okL b = FL.val-ok 0 (orow b)

  lane-of : ∀ b {k e} → enter (F b) (Oq b ⊕ [ ix 1 ]) k e → LaneOf F (Oq b) b k e
  lane-of b y = y , world-after (InvAt.world I y) (InvAt.real I y)
    where I = IF b (Oq b ⊕ [ ix 1 ]) (okL b)

  join-row : ∀ b {k e} → enter (F b) (Oq b ⊕ [ ix 1 ]) k e → ¬ ¬ Σ (Ev B) (MJ.JoinT k)
  join-row b {e = out _} y ¬j = ¬j (_ , MJ.lane (orow b) tt (lane-of b y) (λ ()) tt)
  join-row b {e = skip}  y ¬j = ¬j (_ , MJ.lane (orow b) tt (lane-of b y) (λ ()) tt)
  join-row b {e = pin _} y ¬j = ¬j (_ , MJ.lane (orow b) tt (lane-of b y) (λ ()) tt)
  join-row b {k} {end}   y    =
    em {P = MJ.Done k} (λ d ¬j → ¬j (_ , MJ.lend (orow b) tt (lane-of b y) (λ ()) (λ ()) d))
                       (λ nd ¬j → ¬j (_ , MJ.lpass (orow b) tt (lane-of b y) (λ ()) (λ ()) nd))

  -- Each side has few rows wherever the merge does,
  down : ∀ {q} → Few (Truncate MJ.JoinT) q → ∀ b → Few (enter (F b) (Oq b ⊕ [ ix 1 ])) q
  down fq b = few-below sh fq λ {k} y _ ¬z → join-row b y λ (e′ , u) → ¬z (k , (e′ , u) , inj₁ refl)

  -- and shows its rows there.
  lift : ∀ {q} → Few (Truncate MJ.JoinT) q → ∀ b {k e} → enter (F b) (Oq b ⊕ [ ix 1 ]) k e → Work e → k ≼ q → ¬ ¬ Truncate MJ.JoinT k e
  lift fq b y w kq = few-lift sh fq (MJ.lane (orow b) tt (lane-of b y) (λ ()) w) kq

-- A MAP has few rows wherever its reading does.
module Mapped {A B} (g : A → B) (U : EmissionSet A) (shU : Shows U) where
  sh : Shows (MapT g U)
  sh = k-shows λ n → sk-mapT g (shows-k shU)

  map-row : ∀ {k e} → U k e → Σ (Ev B) (MapT g U k)
  map-row {e = out _} u = _ , map-out u
  map-row {e = skip}  u = _ , map-skip u
  map-row {e = pin _} u = _ , map-pin u
  map-row {e = end}   u = _ , map-end u

  down : ∀ {q} → Few (Truncate (MapT g U)) q → Few U q
  down fq = few-below sh fq λ {k} u _ ¬z → ¬z (k , map-row u , inj₁ refl)

-- A bare row stays silent or a value.
bare-work : ∀ {X} {e : Ev X} → Bare e → Work e
bare-work {e = out _} _ = tt
bare-work {e = skip}  _ = tt
bare-work {e = pin _} ()
bare-work {e = end}   ()

-- The trackers at `X ∷ Γ`, as a merge, under every approximant as under
-- the meaning.
trk-ev : ∀ m {Δ X} Γ i (ρ : ∀ {Y} → Y ∈ L.map AIE (X ∷ Γ) → Y ∈ Δ) (env : DenEnv Δ)
       → ev m (trackers (X ∷ Γ) i ρ) env
       ≡ Op.flatMap (mergeᶠ nothing) (λ b → ev m (if b then map (λ a → i , routes-past a) (connected (ρ (here refl))) else trackers Γ (suc i) (λ j → ρ (there j))) env)
                    (Op.of (true ∷ false ∷ []))
trk-ev nothing  Γ i ρ env = refl
trk-ev (just n) Γ i ρ env = refl

module Trk (m : Maybe ℕ) {Δ} (env : DenEnv Δ) (g : GoodEnv env) where

  -- The trackers at `X ∷ Γ`: the binder's own, and the rest's.
  Side : ∀ {X} Γ → ℕ → (∀ {Y} → Y ∈ L.map AIE (X ∷ Γ) → Y ∈ Δ) → Bool → Obs Timeline Δ (ℕ × Routes)
  Side Γ i ρ b = if b then map (λ a → i , routes-past a) (connected (ρ (here refl))) else trackers Γ (suc i) (λ j → ρ (there j))

  trk-op : ∀ {X} Γ i (ρ : ∀ {Y} → Y ∈ L.map AIE (X ∷ Γ) → Y ∈ Δ)
         → ev m (trackers (X ∷ Γ) i ρ) env ≡ Op.flatMap (mergeᶠ nothing) (λ b → ev m (Side Γ i ρ b) env) (Op.of (true ∷ false ∷ []))
  trk-op Γ i ρ = trk-ev m Γ i ρ env

  -- A ROW OF THE BINDER'S ANNOTATION past where its tracker reads, before
  -- a position the trackers have few rows before: the tracker's row.
  shown-trk : ∀ Γ i (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (T : ∀ {X} → X ∈ Γ → EmissionSet (AIE X))
            → (∀ {X} (j : X ∈ Γ) → lookup env (ρ (∈-map⁺ AIE j)) ≡ hot (Proper (T j)))
            → (∀ {X} (j : X ∈ Γ) → Lawful (Proper (T j))) → (∀ {X} (j : X ∈ Γ) → Shows (T j))
            → ∀ {X} (j : X ∈ Γ) s → Ok (Hots env) s
            → (Σ Pos λ y₀ → Few (T j) y₀ × Jt j s ≺ y₀)
            → ∀ {Y e₁} → Proper (T j) Y e₁ → (e₁ ≡ end → ⊥) → Jt j s ≺ Y
            → ∀ {q} → Few (enter (ev m (trackers Γ i ρ) env) s) q → (Y ⊕ [ sub (Jt j s) ]) ≼ q
            → ¬ ¬ (Σ (Ev (ℕ × Routes)) λ e′ → enter (ev m (trackers Γ i ρ) env) s (Y ⊕ [ sub (Jt j s) ]) e′ × Bare e′
                     × (Visible e₁ → Visible e′) × (Visible e′ → Σ Routes λ r′ → e′ ≡ out (pos j + i , r′)))
  shown-trk [] i ρ T hs LT ShT () s oks anc py ne jy fq yq
  shown-trk (X ∷ Γ) i ρ T hs LT ShT (there j) s oks anc py ne jy {q} fq yq κ =
    shown-trk Γ (suc i) (λ j′ → ρ (there j′)) (λ j′ → T (there j′)) (λ j′ → hs (there j′)) (λ j′ → LT (there j′)) (λ j′ → ShT (there j′))
              j (MG.Oq false ⊕ [ ix 1 ]) (MG.okL false) anc py ne jy (MG.down fq′ false) yq λ (e′ , r , b , v₁ , v₂) →
      MG.lift fq′ false r (bare-work b) yq λ t →
        κ (e′ , subst (λ d → enter d s _ e′) (sym (trk-op Γ i ρ)) t , b , v₁ ,
           λ v → proj₁ (v₂ v) , subst (λ n → e′ ≡ out (n , proj₁ (v₂ v))) (+-suc (pos j) i) (proj₂ (v₂ v)))
    where
      module MG = Two (λ b → ev m (Side Γ i ρ b) env) (λ b → inv-ev m (Side Γ i ρ b) env g) (λ b → shows-ev m (Side Γ i ρ b) env g) s oks
      fq′ : Few (Truncate MG.MJ.JoinT) q
      fq′ = subst (λ d → Few (enter d s) q) (trk-op Γ i ρ) fq
  shown-trk (X ∷ Γ) i ρ T hs LT ShT (here refl) s oks (y₀ , fy₀ , jy₀) {Y} {e₁} py ne jy {q} fq yq κ =
    ShT (here refl) (proj₁ fy₀ ++ L.map up (proj₁ fh) , pick) λ fT →
      fin py ne (proj₁ fT , λ x lt → proj₂ fT (proj₁ x) lt) κ
    where
      module MG = Two (λ b → ev m (Side Γ i ρ b) env) (λ b → inv-ev m (Side Γ i ρ b) env g) (λ b → shows-ev m (Side Γ i ρ b) env g) s oks

      J : Pos
      J = (s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]

      T₀ = T (here refl)
      PT = Proper T₀
      Lw = LT (here refl)
      Hh = enter (hot PT) J
      gr : AIE X → ℕ × Routes
      gr a = i , routes-past a

      module MP = Mapped gr Hh (hot-shows PT J)

      fq′ : Few (Truncate MG.MJ.JoinT) q
      fq′ = subst (λ d → Few (enter d s) q) (trk-op Γ i ρ) fq

      side : ev m (Side Γ i ρ true) env ≡ Op.map gr (hot PT)
      side = trans (map-ev m gr (connected (ρ (here refl))) env) (cong (Op.map gr) (trans (conn-ev m (ρ (here refl)) env) (hs (here refl))))

      fm : Few (Truncate (MapT gr Hh)) q
      fm = subst (λ d → Few (enter d J) q) side (MG.down fq′ true)

      fh : Few Hh q
      fh = MP.down fm

      -- Two rows of the hot, a `sub` down in order: in order.
      lower : ∀ {k e} → PT k e → k ≺ Y → (k ⊕ [ sub J ]) ≺ (Y ⊕ [ sub J ])
      lower {k} {e} pk kY = Equivalence.from T-≡ (<ᵖ-down k Y (sub J) (sub J) (Equivalence.to T-≡ kY)
                              (λ l ls eq → Lawful.flat Lw pk (subst (λ z → PT z e₁) eq py)))

      rj : ∀ {k} e → PT k e → J ≺ k → Σ (Ev (AIE X)) (Rejoin J PT (k ⊕ [ sub J ]))
      rj (out _) pk jk = _ , shown pk tt jk
      rj skip    pk jk = _ , shown pk tt jk
      rj (pin _) pk jk = _ , heard pk jk
      rj end     pk jk = _ , ended pk jk

      -- The annotation's rows before `Y`: the anchor's, or shown below `q`.
      past-J : ∀ {k e} → T₀ k e → Few T₀ k → k ≺ Y → J ≺ k → k ∈ L.map up (proj₁ fh)
      past-J {k} {e} x fk kY Jk = subst (_∈ L.map up (proj₁ fh)) (up-⊕ k (sub J)) (∈-map⁺ up (proj₂ fh hrow lt))
        where
          pk : PT k e
          pk = x , λ {c} ce → ≺→≼ {k} {c} (≺-≼-≺ {k} {Y} {c} kY (proj₂ py ce))

          hrow : Hh (k ⊕ [ sub J ]) (proj₁ (rj e pk Jk))
          hrow = proj₂ (rj e pk Jk) , row-reach Lw pk (proj₁ fk , λ x′ lt′ → proj₂ fk (proj₁ x′) lt′) Jk

          lt : (k ⊕ [ sub J ]) ≺ q
          lt = ≺-≼-≺ {k ⊕ [ sub J ]} {Y ⊕ [ sub J ]} {q} (lower pk kY) yq

      -- The annotation's rows before `Y`: the anchor's, or shown below `q`.
      pick : ∀ {k e} → T₀ k e → Few T₀ k → k ≺ Y → k ∈ proj₁ fy₀ ++ L.map up (proj₁ fh)
      pick {k} x fk kY =
        [ (λ kJ → ∈-++⁺ˡ (proj₂ fy₀ x (≼-≺-≺ {k} {J} {y₀} kJ jy₀))) , (λ Jk → ∈-++⁺ʳ (proj₁ fy₀) (past-J x fk kY Jk)) ]′ (≼-or-≻ k J)

      to : ∀ {k e} → Truncate MG.MJ.JoinT k e → enter (ev m (trackers (X ∷ Γ) i ρ) env) s k e
      to {k} {e} t = subst (λ d → enter d s k e) (sym (trk-op Γ i ρ)) t

      lift-map : ∀ {e′} → MapT gr Hh (Y ⊕ [ sub J ]) e′ → Bare e′ → ¬ ¬ enter (ev m (trackers (X ∷ Γ) i ρ) env) s (Y ⊕ [ sub J ]) e′
      lift-map {e′} mr b κ′ =
        few-lift MP.sh fm mr yq λ tm →
          MG.lift fq′ true (subst (λ d → enter d J (Y ⊕ [ sub J ]) e′) (sym side) tm) (bare-work b) yq λ t → κ′ (to t)

      fin : ∀ {e₁} → PT Y e₁ → (e₁ ≡ end → ⊥) → Few PT Y
          → ¬ ¬ (Σ (Ev (ℕ × Routes)) λ e′ → enter (ev m (trackers (X ∷ Γ) i ρ) env) s (Y ⊕ [ sub J ]) e′ × Bare e′
                   × (Visible e₁ → Visible e′) × (Visible e′ → Σ Routes λ r′ → e′ ≡ out (i , r′)))
      fin {out a} py′ _ fP κ′ = lift-map (map-out (shown py′ tt jy , row-reach Lw py′ fP jy {out a})) tt λ r →
        κ′ (out (i , routes-past a) , r , tt , (λ _ → tt) , λ _ → routes-past a , refl)
      fin {skip}  py′ _ fP κ′ = lift-map (map-skip (shown py′ tt jy , row-reach Lw py′ fP jy {skip})) tt λ r →
        κ′ (skip , r , tt , (λ ()) , λ ())
      fin {pin _} py′ _ fP κ′ = lift-map (map-skip (heard py′ jy , row-reach Lw py′ fP jy {skip})) tt λ r →
        κ′ (skip , r , tt , (λ ()) , λ ())
      fin {end}   _ ne′ _ = ⊥-elim (ne′ refl)
