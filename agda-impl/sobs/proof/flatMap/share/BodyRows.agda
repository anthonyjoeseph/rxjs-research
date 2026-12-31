{-# OPTIONS --safe --guardedness #-}

-- THE SHARE'S BODY'S ROWS (`body-view`): a merge of the source's begins
-- and the lanes' flatMap, both reading the shared hot.  The lanes'
-- flatMap's rows are the body's where they are (`core-body`), its end the
-- body's, since the begins end where the shared hot does and the lanes'
-- flatMap past it.  Every other row is hidden, and lies in the body's
-- subscription's instant or in one of the shared hot's.
module sobs.proof.flatMap.share.BodyRows where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; toℕ)
open import Data.List using ([]; _∷_; [_]; length; lookup)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; of; connected)
open import denotation.Position using (Pos; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Ev; Work; out; skip; end; pin; EmissionSet; _≺_; _≼_; module Joining)
import denotation.EmissionSet as ES
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-≼-≺; ≼-refl; ≺→≼; ≺-ext)
open import denotation.Laws.Worlds using (InvAt; world-after)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import quickcheck.Tabled.Exact using (rejoin-exact)
open import quickcheck.Tabled.Exact.Base using (complete)
open import library.Attribution using (One; Shown)
open import library.CutParts using (merge-tr→; merge-tr←)
open import sobs.proof.flatMap.EachRows using (module EachOf; rj-to; rj-fr)
open import library.HorizonJoin using (module MergeJ)
open import library.HorizonTree using (Cut; srcL)
open import sobs.proof.connect.HotReads using (sub-lt)
open import library.HotRows using (cd-tr)
open import library.HotSeat using (module HotFacts)
open import sobs.implementation.InstEmit using (begin; value; valuesOf; IE)
open import library.LayerEnds using (each-ended-at)
open import library.Listing using (listC; UncutEnv)
open import library.ListTR using (of2; Of2; o₀; o₁; oₑ)
open import sobs.proof.flatMap.MergeEach using (rejoined-end)
open import sobs.proof.flatMap.OuterStep using (module Step)
open import sobs.proof.common.PlaceNear using (Near)
open import library.Readings using (instantOf)
open import sobs.proof.flatMap.share.ShareSched using (tr-in)
open import sobs.implementation.Operators using (module Operators)
open import library.TableDen using (HotD; Admits; admits-ix; admits-step; den; den-ex; tab-at; tab-func)
open import sobs.proof.common.TableEnv using (EnvR; lw; lw*)
open import sobs.proof.flatMap.TableFlat using (module Flat)
open import library.TableKit using (TR; Rows)
open import library.TablePos using (_⊕ˡ_; inst-ˡ; pin-ok)
open import sobs.proof.common.ElabTab using (Ren; FlatE)
open import library.TableRows using (part-≺)

open Operators {C = Timeline} ending using (begins; beginsOf)

module BodyRows {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ℓ : FlatE Δ A B) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) (op : FlatOp) where

  open Flat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad*

  -- The lanes' flatMap's listing, the body's, and the begins'.
  CoreQ BodQ BegQ : ℕ → Maybe (Tb.Listed (IE B))
  CoreQ N = listC (3 + N) n (core op) (ρ*h N) c₁
  BodQ  N = listC (3 + N) n (body op) (ρ*h N) c₃
  BegQ  N = listC (3 + N) n begins (ρ*h N) c₂

  ----------------------------------------------------------------------
  -- The shared hot

  opaque
    unfolding sh-tab
    sh-is : ∀ N → sh-tab N ≡ hotOf (srcL n shared {ρ*s} uρ*s (p* ⊕ [ ix 0 ]) N)
    sh-is N = refl

  module ShF (N : ℕ) = HotFacts n shared {ρ*s} uρ*s Ds (p* ⊕ [ ix 0 ]) (admits-step Ds ad₄) N (sh-is N)

  Sh : ℕ → EmissionSet (IE A)
  Sh N = Rows (sh-tab N)

  -- Every row of it is past every subscription in the body.
  sh-past : ∀ N zs {k e} → Sh N k e → ((p* ⊕ [ ix 0 ]) ⊕ˡ (ix 0 ∷ zs)) ≺ k
  sh-past N zs {k} m = ≺-trans {(p* ⊕ [ ix 0 ]) ⊕ˡ (ix 0 ∷ zs)} {p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]} {k} (part-≺ (p* ⊕ [ ix 0 ]) zs [] refl) (ShF.past N m)

  past₂ : ∀ N {k e} → Sh N k e → c₂ ≺ k
  past₂ N = sh-past N (ix 0 ∷ ix 1 ∷ [])

  past₁ : ∀ N {k e} → Sh N k e → c₁ ≺ k
  past₁ N = sh-past N (ix 1 ∷ ix 1 ∷ [])

  sh-end-uniq : ∀ N {c c′} → Sh N c end → Sh N c′ end → c ≡ c′
  sh-end-uniq N m m′ = end-uniq (ShF.I N) (ShF.row N m) (ShF.row N m′)

  -- A position in an instant the shared hot shows a row in.
  Beside : ℕ → Pos → Set
  Beside N m = Σ Pos λ h → Σ (Ev (IE A)) λ e₀ → Sh N h e₀ × instantOf h ≡ instantOf m

  ----------------------------------------------------------------------
  -- The lanes' flatMap against it

  -- It ends past its reading of the shared hot's end.
  core-end : ∀ N {k} → TR (CoreQ N) k end → Σ Pos λ es → Sh N es end × (es ⊕ [ sub c₁ ]) ≼ k
  core-end N {k} y = go (each-ended-at c₁ (3 + N) n {o = core op} valuesOf refl (den Dh N) (HotD.hev shD N) refl
                           (tr-in (3 + N) n (core op) {ρ*h N} (den-ex Dh N) (uρ*h N) c₁ y))
    where
      go : ES.Ended (ES.enter (ES.hot (HotD.hev shD N)) c₁) k → Σ Pos λ es → Sh N es end × (es ⊕ [ sub c₁ ]) ≼ k
      go (c , t₀ , le) with rejoined-end c₁ (sh-tab N) (past₁ N) (complete (HotD.hex shD N c₁ (proj₁ (uρ*h N))) t₀)
      ... | (es , m , refl) = es , m , le

  -- It shows a row in every one of the shared hot's instants.
  core-near : ∀ N {m} → Beside N m → Σ Pos λ l → instantOf l ≡ instantOf m × Near (CoreQ N) l
  core-near N (h , _ , y , i) =
    let (l , e₀ , z , j) = Step.hot-core n op _ valuesOf (here refl) {ρ*h} uρ*h Dh c₁ ad₁ N (past₁ N) y
    in l , trans j i , inj₂ (l , e₀ , z , refl)

  core-after : ∀ {N k e} → TR (CoreQ N) k e → c₁ ≺ k
  core-after {N} y = world-after (InvAt.world I y) (InvAt.real I y)
    where I = tab-at n (core op) {ρ*h} uρ*h Dh ad₁ N

  ----------------------------------------------------------------------
  -- The begins

  private
    adᵇ : Admits Dh c₂
    adᵇ = admits-step Dh (admits-ix Dh 0 ad₃)

    module Ea (N : ℕ) = EachOf n (beginsOf {A} {B}) (connected (here refl)) {ρ*h} uρ*h Dh c₂ adᵇ N

    rd→ : ∀ N {k e} → Ea.O N k e → ES.Rejoin c₂ (Sh N) k e
    rd→ N = Equivalence.to (cd-tr (3 + N) n (here refl) {ρ*h N} (uρ*h N) c₂)

    rd← : ∀ N {k e} → ES.Rejoin c₂ (Sh N) k e → Ea.O N k e
    rd← N = Equivalence.from (cd-tr (3 + N) n (here refl) {ρ*h N} (uρ*h N) c₂)

    read : ∀ N zs {k e} → Ea.O N k e → Beside N (k ⊕ˡ zs)
    read N zs {k} x with rj-to (past₂ N) (rd→ N x)
    ... | (h , e₀ , y , refl , _) = h , e₀ , y , sym (trans (inst-ˡ (h ⊕ [ sub c₂ ]) zs) (inst-ˡ h (sub c₂ ∷ [])))

  -- Their end, where they read the shared hot's.
  beg-end : ∀ N {es} → Sh N es end → TR (BegQ N) (es ⊕ [ sub c₂ ]) end
  beg-end N y = Ea.ea-fr N (Ea.e-end (rd← N (rj-fr (past₂ N) end y)))

  beg-end← : ∀ N {c} → TR (BegQ N) c end → Σ Pos λ es → Sh N es end × c ≡ es ⊕ [ sub c₂ ]
  beg-end← N y with Ea.ea-to N y
  ... | Ea.e-end x = rejoined-end c₂ (sh-tab N) (past₂ N) (complete (rejoin-exact {l = sh-tab N} (λ _ → record { sound = λ m → m ; complete = λ m → m }) c₂ (proj₁ (uρ*h N))) (rd→ N x))

  beg-beside : ∀ N {k e} → TR (BegQ N) k e → Beside N k
  beg-beside N y with Ea.ea-to N y
  ... | Ea.e-skip x   = read N [] x
  ... | Ea.e-pin x    = read N [] x
  ... | Ea.e-in x     = read N (ix 0 ∷ []) x
  ... | Ea.e-item x i = read N (ix 1 ∷ ix (toℕ i) ∷ []) x
  ... | Ea.e-last x   = read N (ix 1 ∷ last ∷ []) x
  ... | Ea.e-end x    = read N [] x

  -- What they show before it is hidden.
  Hid : Ev (IE B) → Set
  Hid e = ¬ Shown (One valuesOf) e

  beg-hid : ∀ N {k e} → TR (BegQ N) k e → Work e → Hid e
  beg-hid N y w with Ea.ea-to N y
  ... | Ea.e-skip _        = λ ()
  ... | Ea.e-pin _         = λ ()
  ... | Ea.e-in _          = λ ()
  ... | Ea.e-item {x = x} _ i = item x i
    where
      item : ∀ (x : IE A) (i : Fin (length (beginsOf {A} {B} x))) → Hid (out (lookup (beginsOf x) i))
      item begin     Fin.zero (_ , ())
      item (value _) ()
  ... | Ea.e-last _        = λ ()
  ... | Ea.e-end _         = ⊥-elim w

  ----------------------------------------------------------------------
  -- THE MERGE

  private
    Lane : Bool → Obs Timeline _ (IE B)
    Lane = outᵉ op

    -- Its two lanes are the begins and the lanes' flatMap.
    lane← : ∀ {N k e} → TR (CoreQ N) k e → Cut n (Lane false) ρ*h c₁ N k e
    lane← {N} {k} {e} = subst (λ o → Cut n o ρ*h c₁ N k e) (sym (out-flat op))

    lane→ : ∀ {N k e} → Cut n (Lane false) ρ*h c₁ N k e → TR (CoreQ N) k e
    lane→ {N} {k} {e} = subst (λ o → Cut n o ρ*h c₁ N k e) (out-flat op)

    begs← : ∀ {N k e} → TR (BegQ N) k e → Cut n (Lane true) ρ*h c₂ N k e
    begs← {N} {k} {e} = subst (λ o → Cut n o ρ*h c₂ N k e) (sym (out-begins op))

    begs→ : ∀ {N k e} → Cut n (Lane true) ρ*h c₂ N k e → TR (BegQ N) k e
    begs→ {N} {k} {e} = subst (λ o → Cut n o ρ*h c₂ N k e) (out-begins op)

    O : ℕ → EmissionSet Bool
    O = Cut n (of (true ∷ false ∷ [])) ρ*h c₃

    open Joining using (val; step; opin; oend; opass; lane; lend; lpass; hand; left; run; rend; rpass; rhand)

    Mg : ℕ → EmissionSet (IE B)
    Mg = MergeJ.Jc O (λ a q → Cut n (Lane a) ρ*h q)

    b→ : ∀ {N y e} → TR (BodQ N) y e → Mg N y e
    b→ {N} = merge-tr→ n Lane (of (true ∷ false ∷ [])) {ρ*h} uρ*h c₃ {N}

    b← : ∀ {N y e} → Mg N y e → TR (BodQ N) y e
    b← {N} {y} {e} = merge-tr← n Lane (of (true ∷ false ∷ [])) {ρ*h} uρ*h c₃ {N} {y} {e}

    two : ∀ N {k e} → O N k e → Of2 c₃ true false k e
    two N = Equivalence.to (of2 (3 + N) n true false c₃)

    snd₀ : ∀ N → O N (c₃ ⊕ [ ix 1 ]) (out false)
    snd₀ N = Equivalence.from (of2 (3 + N) n true false c₃) o₁

    -- The lanes' flatMap's end is past the merge's outer's, and past the
    -- begins'.
    last-core : ∀ N {k} → TR (CoreQ N) k end → (c₃ ⊕ [ last ]) ≺ k
    last-core N {k} y with core-end N y
    ... | (es , m , le) = ≺-≼-≺ {c₃ ⊕ [ last ]} {es ⊕ [ sub c₁ ]} {k}
          (≺-trans {c₃ ⊕ [ last ]} {es} {es ⊕ [ sub c₁ ]} (sh-past N (last ∷ []) m) (≺-ext es [])) le

    beg-core : ∀ N {k es} → TR (CoreQ N) k end → Sh N es end → (es ⊕ [ sub c₂ ]) ≺ k
    beg-core N {k} {es} y m with core-end N y
    ... | (es′ , m′ , le) with sh-end-uniq N m m′
    ...   | refl = ≺-≼-≺ {es ⊕ [ sub c₂ ]} {es ⊕ [ sub c₁ ]} {k} (sub-lt es (part-≺ c₃ {ix 0} {ix 1} (ix 1 ∷ []) (ix 1 ∷ []) refl)) le

    2nd-past : ∀ N {es} → Sh N es end → (c₃ ⊕ [ ix 1 ]) ≺ (es ⊕ [ sub c₂ ])
    2nd-past N {es} m = ≺-trans {c₃ ⊕ [ ix 1 ]} {es} {es ⊕ [ sub c₂ ]} (sh-past N (ix 1 ∷ []) m) (≺-ext es [])

    -- So every part has ended by it.
    done : ∀ N {k} → TR (CoreQ N) k end
         → ES.Ended (O N) k × (∀ {q a} → O N q (out a) → ⊤ → q ≺ k → ¬ ⊥
                               → ES.Ended (λ l e → Cut n (Lane a) ρ*h (q ⊕ [ ix 1 ]) N l e × (q ⊕ [ ix 1 ]) ≺ l) k)
    done N {k} y = (c₃ ⊕ [ last ] , Equivalence.from (of2 (3 + N) n true false c₃) oₑ , ≺→≼ {c₃ ⊕ [ last ]} {k} (last-core N y))
                 , λ x _ _ _ → lanes (two N x)
      where
        lanes : ∀ {q a} → Of2 c₃ true false q (out a) → ES.Ended (λ l e → Cut n (Lane a) ρ*h (q ⊕ [ ix 1 ]) N l e × (q ⊕ [ ix 1 ]) ≺ l) k
        lanes o₁ = k , (lane← y , core-after y) , ≼-refl {k}
        lanes o₀ with core-end N y
        ... | (es , m , _) = es ⊕ [ sub c₂ ] , (begs← (beg-end N m) , ≺-trans {c₂} {es} {es ⊕ [ sub c₂ ]} (past₂ N m) (≺-ext es [])) , ≺→≼ {es ⊕ [ sub c₂ ]} {k} (beg-core N y m)

  core-body : ∀ {N k e} → TR (CoreQ N) k e → TR (BodQ N) k e
  core-body {N} {k} {out _} y = b← (lane (snd₀ N) tt (lane← y , core-after y) (λ ()) tt)
  core-body {N} {k} {skip}  y = b← (lane (snd₀ N) tt (lane← y , core-after y) (λ ()) tt)
  core-body {N} {k} {pin r} y = b← (left (snd₀ N) tt (lane← y , core-after y) (λ ()) (pin-ok (3 + N) n (core op) {ρ*h N} (uρ*h N) c₁ y))
  core-body {N} {k} {end}   y = b← (lend (snd₀ N) tt (lane← y , core-after y) (λ ()) (λ ()) (done N y))

  -- THE BODY'S ROWS: the lanes' flatMap's, or hidden.
  body-view : ∀ {N m e} → TR (BodQ N) m e → TR (CoreQ N) m e ⊎ (Hid e × (instantOf m ≡ instantOf c₃ ⊎ Beside N m))
  body-view {N} y = go (b→ y)
    where
      -- nothing ends the merge before the lanes' flatMap does
      not-done : ∀ {k} → (c₃ ⊕ [ ix 1 ]) ≺ k → (∀ {c} → TR (CoreQ N) c end → k ≺ c)
               → ¬ (∀ {q a} → O N q (out a) → ⊤ → q ≺ k → ¬ ⊥ → ES.Ended (λ l e → Cut n (Lane a) ρ*h (q ⊕ [ ix 1 ]) N l e × (q ⊕ [ ix 1 ]) ≺ l) k)
      not-done {k} pk al d with d (snd₀ N) tt pk (λ ())
      ... | (c , (z , _) , le) = ≺-irrefl {k} (≺-≼-≺ {k} {c} {k} (al (lane→ z)) le)

      go : ∀ {m e} → Mg N m e → TR (CoreQ N) m e ⊎ (Hid e × (instantOf m ≡ instantOf c₃ ⊎ Beside N m))
      go (val x) with two N x
      ... | o₀ = inj₂ ((λ ()) , inj₁ (inst-ˡ c₃ (ix 0 ∷ ix 0 ∷ [])))
      ... | o₁ = inj₂ ((λ ()) , inj₁ (inst-ˡ c₃ (ix 1 ∷ ix 0 ∷ [])))
      go (step x) with two N x
      ... | ()
      go (opin x) with two N x
      ... | ()
      go (oend x (_ , d)) with two N x
      ... | oₑ = ⊥-elim (not-done (part-≺ c₃ {ix 1} {last} [] [] refl) (last-core N) d)
      go (opass x _) with two N x
      ... | oₑ = inj₂ ((λ ()) , inj₁ (inst-ˡ c₃ (last ∷ [])))
      go (lane x _ (l , _) _ w) with two N x
      ... | o₀ = inj₂ (beg-hid N (begs→ l) w , inj₂ (beg-beside N (begs→ l)))
      ... | o₁ = inj₁ (lane→ l)
      go (lend x _ (l , _) _ _ (_ , d)) with two N x
      ... | o₁ = inj₁ (lane→ l)
      ... | o₀ with beg-end← N (begs→ l)
      ...   | (es , m , refl) = ⊥-elim (not-done (2nd-past N m) (λ z → beg-core N z m) d)
      go (lpass x _ (l , _) _ _ nd) with two N x
      ... | o₀ = inj₂ ((λ ()) , inj₂ (beg-beside N (begs→ l)))
      ... | o₁ = inj₂ ((λ ()) , ⊥-elim (nd (done N (lane→ l))))
      go (hand _ _ _ _ ())
      go (left x _ (l , _) _ _) with two N x
      ... | o₀ = inj₂ ((λ ()) , inj₂ (beg-beside N (begs→ l)))
      ... | o₁ = inj₁ (lane→ l)
      go (run () _)
      go (rend () _ _)
      go (rpass () _ _)
      go (rhand () _)

  -- At a row of the lanes' flatMap's, the body shows that row.
  body-core : ∀ {N l e e′} → TR (CoreQ N) l e → TR (BodQ N) l e′ → TR (CoreQ N) l e′
  body-core {N} {l} y z = subst (TR (CoreQ N) l) (tab-func n (body op) {ρ*h} uρ*h Dh ad₃ {N} (core-body y) z) y
