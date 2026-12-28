{-# OPTIONS --safe --guardedness #-}

-- A LANE'S END, AS `laneˢ` SHOWS IT.  The elaborated lane, queued behind
-- the blocker and ending at `e`, ends the share there; the reader of the share ends one label under that,
-- which frees the `laneDone` lane; the `counted` scan sends that
-- `laneDone` on, and the take stops one label past it (`lane-end`).
--
-- Nothing ends the take sooner: the burst's frame sends no `laneDone`,
-- the elaborated lane none (`Undone`), and the lane's frame only the one
-- its third part sends, which the schedule puts where the reader ends.
module simultaneous.LaneEnd where

open import Data.Bool using (Bool; true; false; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Nat using (ℕ; _+_; s≤s; z≤n)
open import Data.Maybe using (just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Tree using (Obs; mergeᶠ; empty; of; map; flatMap; takeWhile; scan; connect)
open import denotation.Position using (Pos; ix; sub; last; root; _≟ᵖ_; _⊕_; inside)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Den; MapT; Work; map-out; map-end; out; skip; end; pin; DenEnv; enter; Proper; ended; late; at-out; on-out; _≺_; _≼_; Few;
  module Op; module Joining; module Merge; module Connecting; module Scan; module TakeWhile)
import denotation.EmissionSet as ES
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≼-refl; ≺→≼; ≺-ext; ≼-≺-≺; ≺-≼-≺)
open import denotation.Laws.Worlds using (InvAt; world-after)
open import denotation.Laws.Worlds.Leaves using (out-inj)
open import denotation.Laws.Cut using (capprox; Step; capprox-is; inv-capprox)
open import denotation.Laws.Reads using (Reads; row-is; capprox-reads)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Fold using (fold)
open import denotation.Laws.Nth using (module Nths)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows)
open import quickcheck.Tabled.Exact.Base using (complete)
open import quickcheck.Tabled.Exact using (EnvRel)
open import simultaneous.SObs using (lone; Part; lanePart; burstPart; module Elaborate)
open import simultaneous.Listing using (listC; listC-ok; listC-exact; Raw; Uncut; UncutEnv)
open import simultaneous.TableCorr using (Corr)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (_⊕ˡ_; ≺-ˡ; Tab)
open import simultaneous.TableDen using (DenOf; den; den-ex; den-ok; Admits; admits-at)
open import simultaneous.TreeBounded using (admits-trig)
open import simultaneous.DenRows using (merge-out)
open import simultaneous.ElabUndone using (Undone)
open import simultaneous.InstEmit using (stop)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; laneˢ; shareˢ; elab; counted; framed; piece; laneStep; undone; marked)

open import simultaneous.TableRows using (part-≺)
open import simultaneous.LaneEndSched using (burst≢lane; laneX; readerR; raw-in; of-ent; pairs-is; hot-in; dec-end; acc-last; module Ending)
open import simultaneous.ListTR using (tr-in; tr-out)

------------------------------------------------------------------------
-- One layer's row, read forward

-- A plain end's image, an end.
corr-end : ∀ {A s s* φ Put Late Hd L L*} → Corr {A} s s* φ Put Late Hd L L* → ∀ {k} → L k end → L* (φ k) end
corr-end C x with Corr.row→ C x tt
... | inj₂ (() , _)
... | inj₁ ((_ , y , m) , _) with proj₁ m tt
...   | refl = y

-- A connect's row, its body's.
opaque
  conn-raw : ∀ {Γ X Y} K n (s : Obs Timeline Γ X) (b : Obs Timeline (X ∷ Γ) Y) (ρ : DenEnv Γ) p {k e}
           → enter (capprox K n b (ES.hot (Proper (enter (capprox K n s ρ) (p ⊕ [ ix 1 ]))) ∷ ρ)) (p ⊕ [ ix 0 ]) k e
           → Raw (Step K n (connect s b) ρ) p k e
  conn-raw K n s b ρ p x = Connecting.body x

-- A scan's value, its fold.
opaque
  scan-raw : ∀ {Γ X Y} K n (f : Y → X → Y) (z : Y) (s : Obs Timeline Γ X) (ρ : DenEnv Γ) p {q c}
           → Scan.Acc f z (enter (capprox K n s ρ) p) q c → Raw (Step K n (scan f z s) ρ) p q (out c)
  scan-raw K n f z s ρ p ac = Scan.sval ac

-- An inclusive take's end, at its first failing value.
opaque
  stop-raw : ∀ {Γ X} K n (keep : X → Bool) (s : Obs Timeline Γ X) (ρ : DenEnv Γ) p {q a}
           → enter (capprox K n s ρ) p q (out a) → T (not (keep a)) → ¬ TakeWhile.Failed true keep (enter (capprox K n s ρ) p) q
           → Raw (Step K n (takeWhile true keep s) ρ) p (q ⊕ [ last ]) end
  stop-raw K n keep s ρ p r nk nf = TakeWhile.stop r nk nf

-- A ROW KEPT FOLDED.  An application whose type is a row of a large
-- program has that type reduced to its head, which runs the program's
-- denotation; a `Row` stops there, and two of them compare as programs.
-- Each step below is checked once, over a variable program.
opaque
  Row : ∀ {Γ X} (K n : ℕ) (o : Obs Timeline Γ X) (ρ : DenEnv Γ) → Pos → Pos → ES.Ev X → Set
  Row K n o ρ p q e = enter (capprox K n o ρ) p q e

opaque
  unfolding Row

  toRow : ∀ {Γ X} (K n : ℕ) (o : Obs Timeline Γ X) (ρ : DenEnv Γ) p q e → enter (capprox K n o ρ) p q e → Row K n o ρ p q e
  toRow K n o ρ p q e x = x

  fromRow : ∀ {Γ X} (K n : ℕ) (o : Obs Timeline Γ X) (ρ : DenEnv Γ) p q e → Row K n o ρ p q e → enter (capprox K n o ρ) p q e
  fromRow K n o ρ p q e x = x

  connR : ∀ {Γ X Y} (K n : ℕ) (s : Obs Timeline Γ X) (b : Obs Timeline (X ∷ Γ) Y) {ρL ρD} → EnvRel ρL ρD → UncutEnv ρL → ∀ p q e
        → Row K n b (ES.hot (Proper (enter (capprox K n s ρD) (p ⊕ [ ix 1 ]))) ∷ ρD) (p ⊕ [ ix 0 ]) q e → Row K n (connect s b) ρD p q e
  connR K n s b ex u p q e r = raw-in K n (connect s b) tt (capprox-is K n (connect s b) _) ex u p (conn-raw K n s b _ p r)

  -- A merge's row, a lane's.
  mergeR : ∀ {Γ X Y} (K n : ℕ) (f : X → Obs Timeline Γ Y) (s : Obs Timeline Γ X) {ρL ρD} → EnvRel ρL ρD → UncutEnv ρL → ∀ p q a k (e : ES.Ev Y)
         → Row K n s ρD p q (out a) → Row K n (f a) ρD (q ⊕ [ ix 1 ]) k e → (q ⊕ [ ix 1 ]) ≺ k → Work e
         → Row K n (flatMap (mergeᶠ nothing) f s) ρD p k e
  mergeR K n f s ex u p q a k e oq l lt wk = raw-in K n (flatMap (mergeᶠ nothing) f s) tt (capprox-is K n (flatMap (mergeᶠ nothing) f s) _) ex u p (Joining.lane oq tt (l , lt) (λ ()) wk)

  stopR : ∀ {Γ X} (K n : ℕ) (keep : X → Bool) (s : Obs Timeline Γ X) {ρL ρD} → EnvRel ρL ρD → UncutEnv ρL → ∀ p q a
        → Row K n s ρD p q (out a) → T (not (keep a)) → ¬ TakeWhile.Failed true keep (Row K n s ρD p) q
        → Row K n (takeWhile true keep s) ρD p (q ⊕ [ last ]) end
  stopR K n keep s ex u p q a r nk nf = raw-in K n (takeWhile true keep s) tt (capprox-is K n (takeWhile true keep s) _) ex u p (stop-raw K n keep s _ p r nk nf)

  -- A take's value and skip, before its first failing value.
  passR : ∀ {Γ X} (K n : ℕ) (keep : X → Bool) (s : Obs Timeline Γ X) {ρL ρD} → EnvRel ρL ρD → UncutEnv ρL → ∀ p q a
        → Row K n s ρD p q (out a) → T (keep a) → ¬ TakeWhile.Failed true keep (Row K n s ρD p) q
        → Row K n (takeWhile true keep s) ρD p q (out a)
  passR K n keep s ex u p q a r kp nf = raw-in K n (takeWhile true keep s) tt (capprox-is K n (takeWhile true keep s) _) ex u p (TakeWhile.pass r kp nf)

  stepR : ∀ {Γ X} (K n : ℕ) (keep : X → Bool) (s : Obs Timeline Γ X) {ρL ρD} → EnvRel ρL ρD → UncutEnv ρL → ∀ p q
        → Row K n s ρD p q skip → ¬ TakeWhile.Failed true keep (Row K n s ρD p) q
        → Row K n (takeWhile true keep s) ρD p q skip
  stepR K n keep s ex u p q r nf = raw-in K n (takeWhile true keep s) tt (capprox-is K n (takeWhile true keep s) _) ex u p (TakeWhile.step r nf)

  -- A take's pin, its connect subscribed before the first failing value.
  leftR : ∀ {Γ X} (K n : ℕ) (keep : X → Bool) (s : Obs Timeline Γ X) {ρL ρD} → EnvRel ρL ρD → UncutEnv ρL → ∀ p q r
        → Row K n s ρD p q (pin r) → ¬ TakeWhile.Failed true keep (Row K n s ρD p) r → T (inside r q)
        → Row K n (takeWhile true keep s) ρD p q (pin r)
  leftR K n keep s ex u p q r x nf i = raw-in K n (takeWhile true keep s) tt (capprox-is K n (takeWhile true keep s) _) ex u p (TakeWhile.left x nf i)

  -- A row, listed.
  rowTR : ∀ {Γ A} (K n : ℕ) (o : Obs Timeline Γ A) {ρL ρD} → EnvRel ρL ρD → UncutEnv ρL → ∀ p q e
        → Row K n o ρD p q e → TR (listC K n o ρL p) q e
  rowTR K n o ex u p q e r = tr-out K n o ex u p r

  -- A row of a listed program, listed.
  rowIn : ∀ {Γ A} (K n : ℕ) (o : Obs Timeline Γ A) {ρL ρD} → EnvRel ρL ρD → ∀ p {l} → listC K n o ρL p ≡ just l → Uncut l → ∀ q e
        → Row K n o ρD p q e → (q , e) ∈ rows l
  rowIn K n o ex p eq ul q e r = complete (listC-exact K n o ex p eq ul) r

  -- A merged list's row, a lane's under one of its values.
  backR : ∀ {Γ X Y} (K n : ℕ) (o : Obs Timeline Γ Y) (f : X → Obs Timeline Γ Y) (xs : List X) (ρ : DenEnv Γ) → o ≡ flatMap (mergeᶠ nothing) f (of xs) → ∀ p k y
        → Row K n o ρ p k (out y)
        → Σ Pos λ q → Σ X λ a → enter (Op.of xs) p q (out a) × enter (capprox K n (f a) ρ) (q ⊕ [ ix 1 ]) k (out y) × (q ⊕ [ ix 1 ]) ≺ k
  backR K n o f xs ρ refl p k y x = merge-out (λ a → capprox K n (f a) ρ) (Op.of xs) p (row-is (Reads.pair-is (capprox-reads K n) (mergeᶠ nothing) f xs ρ) x)

  -- A merge's end: its outer and every lane ended.
  mergeEndR : ∀ {Γ X Y} (K n : ℕ) (f : X → Obs Timeline Γ Y) (s : Obs Timeline Γ X) (ρ : DenEnv Γ) p c
            → Row K n (flatMap (mergeᶠ nothing) f s) ρ p c end → Merge.Done (λ a → capprox K n (f a) ρ) (enter (capprox K n s ρ) p) c
  mergeEndR K n f s ρ p c r = go (row-is (capprox-is K n (flatMap (mergeᶠ nothing) f s) ρ) r)
    where
      go : ∀ {c} → enter (Step K n (flatMap (mergeᶠ nothing) f s) ρ) p c end → Merge.Done (λ a → capprox K n (f a) ρ) (enter (capprox K n s ρ) p) c
      go (Joining.oend _ d , _)         = d
      go (Joining.lend _ _ _ _ _ d , _) = d
      go (Joining.lane _ _ _ _ () , _)
      go (Joining.run () _ , _)
      go (Joining.rend () _ _ , _)

  -- A take's row, by its kind.
  takeR⁻ : ∀ {Γ X} (K n : ℕ) (keep : X → Bool) (s : Obs Timeline Γ X) (ρ : DenEnv Γ) p (Z : Pos → ES.Ev X → Set)
         → (∀ {q a} → Row K n s ρ p q (out a) → T (keep a) → Z q (out a))
         → (∀ {q a} → Row K n s ρ p q (out a) → T (not (keep a)) → Z (q ⊕ [ ix 0 ]) (out a))
         → (∀ {q a} → Row K n s ρ p q (out a) → T (not (keep a)) → Z (q ⊕ [ last ]) end)
         → (∀ {q} → Row K n s ρ p q skip → Z q skip)
         → (∀ {q} → Row K n s ρ p q end → ¬ TakeWhile.Failed true keep (Row K n s ρ p) q → Z q end)
         → (∀ {q r} → Row K n s ρ p q (pin r) → Z q (pin r))
         → ∀ {l e} → Row K n (takeWhile true keep s) ρ p l e → Z l e
  takeR⁻ K n keep s ρ p Z ps fl sp sk te lf r = go (row-is (capprox-is K n (takeWhile true keep s) ρ) r)
    where
      go : ∀ {l e} → enter (Step K n (takeWhile true keep s) ρ) p l e → Z l e
      go (TakeWhile.pass r kp _ , _)   = ps r kp
      go (TakeWhile.fail r nk _ _ , _) = fl r nk
      go (TakeWhile.stop r nk _ , _)   = sp r nk
      go (TakeWhile.step r _ , _)      = sk r
      go (TakeWhile.tend r nf , _)     = te r nf
      go (TakeWhile.left r _ _ , _)    = lf r


------------------------------------------------------------------------
-- The lane's end

module Lane {Θ : List Set} {B : Set} n {Γ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ′ → X ∈ ⊤ ∷ Θ) (o : Obs Timeline Γ′ B)
            {ρ : ℕ → All Tb.Listed Θ} (u : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) (st : Pos) (ad : Admits D st) (N : ℕ)
            (ux : ∀ h → Undone (capprox (3 + N) n (elab ρ′ o) (h ∷ den D N))) where
  open Ending n ρ′ o {ρ} u D st ad N ux
  open Nths Ob using (nth-inj)

  ----------------------------------------------------------------------
  -- A `laneDone` the take reads: past the elaborated lane's end

  Past : Pos → Set
  Past q = Σ Pos λ e → enter (capprox K n (x lanePart false) ρ₁) Xp e end × e ≺ q

  -- The reader ends past the share's end.
  rd-end : ∀ {c₁} → enter (ES.hot (Proper σ₂)) R c₁ end → Σ Pos λ E′ → σ₂ E′ end × E′ ≺ c₁
  rd-end (ended {c} h _ , _) = c , proj₁ h , ≺-ext c []
  rd-end (late {c} h le , _) = c , proj₁ h , ≼-≺-≺ {c} {R} {R ⊕ [ last ]} le (≺-ext R [])

  opaque
    reader : ∀ {c₁} → Bd.Ends 1 (Bd.Sched 1) c₁ → Σ Pos λ E′ → σ₂ E′ end × E′ ≺ c₁
    reader (_ , _ , _ , nq , sq , af) with BI.sub-fun (nq , sq) sb₁
    ... | refl , refl , refl = rd-end (row-is (capprox-is K n (piece lanePart 1) ρ₂) (proj₁ af))

  -- The third part starts past the reader's end.
  third-s : ∀ {s} → Bd.Starts 2 (Bc ⊕ [ ix 2 ]) (Bd.Sched 2) s → Σ Pos λ c₁ → Bd.Ends 1 (Bd.Sched 1) c₁ × c₁ ≺ s
  third-s (Bd.room (s≤s ()))
  third-s (Bd.freed _ (inj₁ ((c₁ , e1 , lt) , _))) =
    c₁ , e1 , ≺-trans {c₁} {Bc ⊕ [ ix 2 ]} {(Bc ⊕ [ ix 2 ]) ⊕ [ ix 1 ]} lt (≺-ext (Bc ⊕ [ ix 2 ]) [])
  third-s (Bd.freed _ (inj₂ (inj₁ (_ , ()))))
  third-s (Bd.freed _ (inj₂ (inj₂ ())))
  third-s (Bd.queued {c} _ _ _ (inj₁ ((c₁ , e1 , le) , _)) _) = c₁ , e1 , ≼-≺-≺ {c₁} {c} {c ⊕ [ ix 1 ]} le (≺-ext c [])
  third-s (Bd.queued _ _ _ (inj₂ (inj₁ (_ , ()))) _)
  third-s (Bd.queued _ _ _ (inj₂ (inj₂ ())) _)

  -- A third part's subscription is the second index's.
  sub₂ : ∀ {i s} → Bd.Sub i (Bc ⊕ [ ix 2 ]) s 2 → Bd.Sub 2 (Bc ⊕ [ ix 2 ]) s 2
  sub₂ {s = s} sb = subst (λ j → Bd.Sub j (Bc ⊕ [ ix 2 ]) s 2) (nth-inj (proj₁ sb) nth₂) sb

  third : ∀ {i s} → Bd.Sub i (Bc ⊕ [ ix 2 ]) s 2 → Σ Pos λ c₁ → Bd.Ends 1 (Bd.Sched 1) c₁ × c₁ ≺ s
  third sb = third-s (proj₂ (sub₂ sb))

  done-fin : ∀ {v i s} → Bd.Sub i (Bc ⊕ [ ix 2 ]) s 2 → v ≡ s ⊕ [ ix 0 ] → Past v
  done-fin {s = s} sb refl with third sb
  ... | c₁ , e1 , c₁s with reader e1
  ...   | E′ , σe , Ec with share-end⁻ σe
  ...     | e , xe , _ , eE =
            e , xe , ≼-≺-≺ {e} {E′} {s ⊕ [ ix 0 ]} eE
                       (≺-trans {E′} {c₁} {s ⊕ [ ix 0 ]} Ec (≺-trans {c₁} {s} {s ⊕ [ ix 0 ]} c₁s (≺-ext s [])))

  past-mono : ∀ {v c′} → Past v → v ≺ c′ → Past c′
  past-mono {v} {c′} (e , xe , es) lt = e , xe , ≺-trans {e} {v} {c′} es lt

  done-lane : ∀ {q} → lanePart ≡ lanePart × Σ ℕ (λ i → Σ Pos λ s → Bd.Sub i (Bc ⊕ [ ix 2 ]) s 2 × q ≡ s ⊕ [ ix 0 ]) → Past q
  done-lane (_ , _ , _ , sb , eq) = done-fin sb eq

  opaque
    done-v : ∀ {q₁ k q} → enter (Op.of (lanePart ∷ burstPart ∷ [])) st q₁ (out k)
           → (Σ (IE B) λ a₀ → Peel.FrP k (q₁ ⊕ [ ix 1 ]) q (out a₀) × T (not (undone a₀))) → Past q
    done-v (at-out , _)             (a₀ , fr , nu₀) = done-lane (Peel.fr-back lanePart L fr nu₀)
    done-v {q₁} (on-out at-out , _) (a₀ , fr , nu₀) = ⊥-elim (burst≢lane (proj₁ (Peel.fr-back burstPart (q₁ ⊕ [ ix 1 ]) fr nu₀)))
    done-v (on-out (on-out ()) , _) _

  -- A `laneDone` the take reads is the lane part's third part's, queued
  -- past the reader, which ends past the share, which ends past the
  -- elaborated lane.
  done-back : ∀ {q a} → Row K n M ρ₀ st q (out a) → T (not (undone a)) → Past q
  done-back {q} {a} r nu = done-v (proj₁ (proj₂ (proj₂ b))) (Peel.peel (proj₁ (proj₂ b)) (proj₁ b ⊕ [ ix 1 ]) {q} {a} (proj₁ (proj₂ (proj₂ (proj₂ b)))) nu)
    where
      b = backR K n M (λ k → shareˢ (x k) (counted (framed k))) (lanePart ∷ burstPart ∷ []) ρ₀ refl st q a r

  ----------------------------------------------------------------------
  -- The lane part's frame

  Fr : EmissionSet (IE B)
  Fr = enter (capprox K n (framed lanePart) ρ₂) Bc

  -- The frame, a concat of its three parts.
  frD : Den (IE B)
  frD = Op.flatMap (mergeᶠ (just 1)) Fj (Op.of (0 ∷ 1 ∷ 2 ∷ []))

  Fr-is : capprox K n (framed lanePart) ρ₂ ≡ frD
  Fr-is = pairs-is K n (piece lanePart) (0 ∷ 1 ∷ 2 ∷ []) ρ₂

  -- Its third part, the `laneDone`.
  ld-is : Fj 2 ≡ Op.of (ld ∷ [])
  ld-is = capprox-is K n (piece lanePart 2) ρ₂

  few-fr : ∀ {V} → Few Fr V
  few-fr =
    let (l , eq , ul) = listC-ok K n (framed lanePart) {ℓ₂ N} (u₂ N) Bc
    in L.map proj₁ (rows l) , λ y _ → ∈-map⁺ proj₁ (complete (listC-exact K n (framed lanePart) {ℓ₂ N} (den-ex D₂ N) Bc eq ul) y)

  IFr : InvAt _ Bc Fr
  IFr = inv-capprox K n (framed lanePart) ρ₂ (den-ok D₂ N) Bc okB

  -- The elaborated lane's rows.
  Ix : InvAt _ (laneX st) (enter (capprox K n (x lanePart false) ρ₁) (laneX st))
  Ix = inv-capprox K n (elab ρ′ o) ρ₁ (den-ok D₁ N) (laneX st) (admits-at D₁ (admits-trig n u D L aL) N)

  -- Every position and environment below is spelled as the operator
  -- above it computes it.
  P₀ : Pos
  P₀ = (st ⊕ [ ix 0 ]) ⊕ [ ix 1 ]

  ccf : Obs Timeline (IE B ∷ ⊤ ∷ Θ) (IE B)
  ccf = counted (framed lanePart)

  env₁ : DenEnv (⊤ ∷ Θ)
  env₁ = ES.hot (Proper (enter (capprox K n (empty {A = ⊤}) ρ₀) (P₀ ⊕ [ ix 1 ]))) ∷ ρ₀

  env₂ : DenEnv (IE B ∷ ⊤ ∷ Θ)
  env₂ = ES.hot (Proper (enter (capprox K n (Sh lanePart) env₁) ((P₀ ⊕ [ ix 0 ]) ⊕ [ ix 1 ]))) ∷ env₁

  Bp : Pos
  Bp = (P₀ ⊕ [ ix 0 ]) ⊕ [ ix 0 ]

  Sc : EmissionSet (Routes × IE B)
  Sc = enter (capprox K n (scan laneStep z₀ (framed lanePart)) env₂) Bp

  -- The scan's rows: a value where it folds, a skip as it is.
  scV : ∀ {V y} → Scan.Acc laneStep z₀ Fr V y → Sc V (out y)
  scV ac = raw-in K n (scan laneStep z₀ (framed lanePart)) tt {ℓ₂ N} {env₂} (capprox-is K n (scan laneStep z₀ (framed lanePart)) env₂) (den-ex D₂ N) (u₂ N) Bp
    (scan-raw K n laneStep z₀ (framed lanePart) env₂ Bp ac)

  opaque
    scS : ∀ {V} → Fr V skip → Sc V skip
    scS fr = raw-in K n (scan laneStep z₀ (framed lanePart)) tt {ℓ₂ N} {env₂} (capprox-is K n (scan laneStep z₀ (framed lanePart)) env₂) (den-ex D₂ N) (u₂ N) Bp (Scan.sstep fr)

  opaque
    oq : enter (capprox K n (of (lanePart ∷ burstPart ∷ [])) ρ₀) st (st ⊕ [ ix 0 ]) (out lanePart)
    oq = row-is (sym (capprox-is K n (of (lanePart ∷ burstPart ∷ [])) ρ₀)) (of-ent (lanePart ∷ burstPart ∷ []) st at-out)

  -- A row of the inner connect, through the outer connect's body and the
  -- merge.
  module Thru (V : Pos) {e : ES.Ev (IE B)} (c₁ : enter (capprox K n (connect (Sh lanePart) ccf) env₁) (P₀ ⊕ [ ix 0 ]) V e)
              (wk : Work e) (L-Q : L ≺ V) where
    c₀-val : Row K n (shareˢ (x lanePart) ccf) ρ₀ P₀ V e
    c₀-val = connR K n (empty {A = ⊤}) (connect (Sh lanePart) ccf) {ρ N} {ρ₀} (den-ex D N) (u N) P₀ V e
      (toRow K n (connect (Sh lanePart) ccf) env₁ (P₀ ⊕ [ ix 0 ]) V e c₁)

    m-val : Row K n M ρ₀ st V e
    m-val = mergeR K n (λ k → shareˢ (x k) (counted (framed k))) (of (lanePart ∷ burstPart ∷ [])) {ρ N} {ρ₀} (den-ex D N) (u N) st (st ⊕ [ ix 0 ]) lanePart V e
      (toRow K n (of (lanePart ∷ burstPart ∷ [])) ρ₀ st (st ⊕ [ ix 0 ]) (out lanePart) oq) c₀-val L-Q wk

  -- Forward: a row of `counted`, through both connects and the merge.
  module Fwd (V : Pos) {e : ES.Ev (IE B)} (ct : MapT proj₂ Sc V e) (wk : Work e) (L-Q : L ≺ V) where
    opaque
      ct-val : enter (capprox K n ccf env₂) Bp V e
      ct-val = raw-in K n ccf tt {ℓ₂ N} {env₂} (capprox-is K n ccf env₂) (den-ex D₂ N) (u₂ N) Bp ct

    c₁-val : enter (capprox K n (connect (Sh lanePart) ccf) env₁) (P₀ ⊕ [ ix 0 ]) V e
    c₁-val = raw-in K n (connect (Sh lanePart) ccf) tt {ℓ₁ N} {env₁} (capprox-is K n (connect (Sh lanePart) ccf) env₁) (den-ex D₁ N) (u₁ N) (P₀ ⊕ [ ix 0 ])
      (conn-raw K n (Sh lanePart) ccf env₁ (P₀ ⊕ [ ix 0 ]) ct-val)

    open Thru V c₁-val wk L-Q public

  ----------------------------------------------------------------------
  -- The frame ends past its third part's mark, which reaches the take

  ob-end : ∀ {c} → Ob c end → c ≡ Bc ⊕ [ last ]
  ob-end (on-out (on-out (on-out ES.at-end)) , _) = refl

  B2-l : (Bc ⊕ [ ix 2 ]) ≺ (Bc ⊕ [ last ])
  B2-l = part-≺ Bc {ix 2} {last} [] [] refl

  -- The third part starts past its value.
  third-at-s : ∀ {s} → Bd.Starts 2 (Bc ⊕ [ ix 2 ]) (Bd.Sched 2) s → (Bc ⊕ [ ix 2 ]) ≺ s
  third-at-s (Bd.room (s≤s ()))
  third-at-s (Bd.freed _ _) = ≺-ext (Bc ⊕ [ ix 2 ]) []
  third-at-s (Bd.queued {c} _ qc _ _ _) = ≺-trans {Bc ⊕ [ ix 2 ]} {c} {c ⊕ [ ix 1 ]} qc (≺-ext c [])

  Mark : Pos → Set
  Mark c′ = Σ Pos λ V → Fr V (out ld) × L ≺ V × V ≺ c′

  opaque
    mark-at₂ : ∀ {s c₂ c′} → Bd.Sub 2 (Bc ⊕ [ ix 2 ]) s 2 → enter (Fj 2) s c₂ end → c₂ ≼ c′ → Mark c′
    mark-at₂ {s = s} {c′ = c′} sb en = go (row-is ld-is en)
      where
        fv : Fr (s ⊕ [ ix 0 ]) (out ld)
        fv = raw-in K n (framed lanePart) tt {ℓ₂ N} Fr-is (den-ex D₂ N) (u₂ N) Bc
               (Joining.lane ob₂ (2 , 2 , nth₂)
                 (2 , s , sb , (row-is (sym ld-is) (of-ent (ld ∷ []) s at-out) , ≺-ext s [])) (λ ()) tt)
        lv : L ≺ (s ⊕ [ ix 0 ])
        lv = ≺-trans {L} {Bc ⊕ [ ix 2 ]} {s ⊕ [ ix 0 ]} (≺-ˡ L (ix 0) (ix 0 ∷ ix 2 ∷ []))
               (≺-trans {Bc ⊕ [ ix 2 ]} {s} {s ⊕ [ ix 0 ]} (third-at-s (proj₂ sb)) (≺-ext s []))

        go : ∀ {c₂} → enter (Op.of (ld ∷ [])) s c₂ end → c₂ ≼ c′ → Mark c′
        go (on-out ES.at-end , _) c₂c′ =
          s ⊕ [ ix 0 ] , fv , lv , ≺-≼-≺ {s ⊕ [ ix 0 ]} {s ⊕ [ last ]} {c′} (part-≺ s {ix 0} {last} [] [] refl) c₂c′

  mark-at : ∀ {i s c₂ c′} → Bd.Sub i (Bc ⊕ [ ix 2 ]) s 2 → enter (Fj 2) s c₂ end → c₂ ≼ c′ → Mark c′
  mark-at sb = mark-at₂ (sub₂ sb)

  mark-done : ∀ {c′} → Bd.Done c′ → Mark c′
  mark-done {c′} ((c₁ , oe , le) , ln)
    with ln ob₂ (2 , 2 , nth₂) (≺-≼-≺ {Bc ⊕ [ ix 2 ]} {c₁} {c′} (subst ((Bc ⊕ [ ix 2 ]) ≺_) (sym (ob-end oe)) B2-l) le) (λ ())
  ... | c₂ , (i , s , sb , (en , _)) , c₂c′ = mark-at sb en c₂c′

  opaque
    frame-mark : ∀ {c′} → Fr c′ end → Mark c′
    frame-mark r = go (row-is Fr-is r)
      where
        go : ∀ {c′} → enter frD Bc c′ end → Mark c′
        go (Joining.oend _ d , _)          = mark-done d
        go (Joining.lend _ _ _ _ _ d , _)  = mark-done d
        go (Joining.lane _ _ _ _ () , _)
        go (Joining.run () _ , _)
        go (Joining.rend () _ _ , _)

  -- The frame ends past the elaborated lane's end.
  opaque
    past-at₂ : ∀ {s c₂ c′} → Bd.Sub 2 (Bc ⊕ [ ix 2 ]) s 2 → enter (Fj 2) s c₂ end → c₂ ≼ c′ → Past c′
    past-at₂ {s = s} {c′ = c′} sb en c₂c′ with row-is ld-is en
    ... | (on-out ES.at-end , _) =
      past-mono {s ⊕ [ ix 0 ]} {c′} (done-fin sb refl) (≺-≼-≺ {s ⊕ [ ix 0 ]} {s ⊕ [ last ]} {c′} (part-≺ s {ix 0} {last} [] [] refl) c₂c′)

  past-done : ∀ {c′} → Bd.Done c′ → Past c′
  past-done {c′} ((c₁ , oe , le) , ln)
    with ln ob₂ (2 , 2 , nth₂) (≺-≼-≺ {Bc ⊕ [ ix 2 ]} {c₁} {c′} (subst ((Bc ⊕ [ ix 2 ]) ≺_) (sym (ob-end oe)) B2-l) le) (λ ())
  ... | c₂ , (i , s , sb , (en , _)) , c₂c′ = past-at₂ (sub₂ sb) en c₂c′

  opaque
    frame-past : ∀ {c′} → Fr c′ end → Past c′
    frame-past r = go (row-is Fr-is r)
      where
        go : ∀ {c′} → enter frD Bc c′ end → Past c′
        go (Joining.oend _ d , _)          = past-done d
        go (Joining.lend _ _ _ _ _ d , _)  = past-done d
        go (Joining.lane _ _ _ _ () , _)
        go (Joining.run () _ , _)
        go (Joining.rend () _ _ , _)

  opaque
    ccf-end : ∀ {c′} → enter (capprox K n (counted (framed lanePart)) ρ₂) Bc c′ end → Fr c′ end
    ccf-end r with row-is (capprox-is K n (counted (framed lanePart)) ρ₂) r
    ... | (map-end t , _) with row-is (capprox-is K n (scan laneStep z₀ (framed lanePart)) ρ₂) t
    ...   | (Scan.send t′ , _) = t′

  -- A `laneDone` the frame sends reaches the take, folded.
  done-fwd : ∀ {V} → Fr V (out ld) → L ≺ V → ¬ ¬ Σ (IE B) λ a′ → Row K n M ρ₀ st V (out a′) × T (not (undone a′))
  done-fwd {V} fv lv ¬r = fold laneStep z₀ Fr few-fr fv λ { (_ , ac) → go ac }
    where
      go′ : ∀ {y} → Scan.Acc laneStep z₀ Fr V y → (Σ (Routes × IE B) λ b → y ≡ laneStep b ld) → ⊥
      go′ ac (b , refl) = ¬r (proj₂ (laneStep b ld) , Fwd.m-val V (map-out (scV ac)) tt lv , tt)

      go : ∀ {y} → Scan.Acc laneStep z₀ Fr V y → ⊥
      go ac = go′ ac (acc-last (λ r → out-inj (InvAt.func IFr r fv)) ac)

  -- THE FRAME ENDS PAST A `laneDone` THE TAKE READS, folded.
  body-done : ∀ {c′} → TR (listC K n (counted (framed lanePart)) (ℓ₂ N) Bc) c′ end
            → ¬ ¬ Σ Pos λ V → Σ (IE B) λ a′ → Row K n M ρ₀ st V (out a′) × T (not (undone a′)) × V ≺ c′
  body-done {c′} x ¬r = done-fwd (proj₁ (proj₂ fm)) (proj₁ (proj₂ (proj₂ fm)))
    λ { (a′ , r , nu) → ¬r (proj₁ fm , a′ , r , nu , proj₂ (proj₂ (proj₂ fm))) }
    where
      fm : Mark c′
      fm = frame-mark (ccf-end (tr-in K n (counted (framed lanePart)) {ℓ₂ N} (den-ex D₂ N) (u₂ N) Bc x))

  ----------------------------------------------------------------------
  -- Past the elaborated lane's end at `e`

  module At {e : Pos} (xt : TR (listC K n (elab ρ′ o) (trig N ∷ ρ N) (laneX st)) e end) where

    xe : enter (capprox K n (x lanePart false) ρ₁) (laneX st) e end
    xe = tr-in K n (elab ρ′ o) {ℓ₁ N} (den-ex D₁ N) (u₁ N) (laneX st) xt

    lx : laneX st ≺ e
    lx = world-after (InvAt.world Ix xe) (InvAt.real Ix xe)

    open ShareEnd xe lx using (T-e; share-end)

    σ₂-end : σ₂ e end
    σ₂-end = share-end

    E : Pos
    E = e

    I₂ : InvAt _ S σ₂
    I₂ = inv-capprox K n (Sh lanePart) ρ₁ (den-ok D₁ N) S okS

    H₂-end : Proper σ₂ E end
    H₂-end = σ₂-end , λ c → subst (E ≼_) (end-uniq I₂ σ₂-end c) (≼-refl {E})

    H₂-end⁻ : ∀ {c} → Proper σ₂ c end → c ≡ E
    H₂-end⁻ (c , _) = end-uniq I₂ c σ₂-end

    R-E : R ≺ E
    R-E = ≺-trans {R} {T′} {E} R-T T-e

    -- The reader ends one label under the share's end.
    E₁ : Pos
    E₁ = E ⊕ [ sub R ]

    E-E₁ : E ≺ E₁
    E-E₁ = ≺-ext E []

    l₁-end : enter (ES.hot (Proper σ₂)) R E₁ end
    l₁-end = hot-in n (Sh lanePart) {ℓ₁} u₁ D₁ B₀ N R (ended H₂-end R-E)

    l₁-end⁻ : ∀ {c} → enter (ES.hot (Proper σ₂)) R c end → c ≡ E₁
    l₁-end⁻ (ended h _ , _) = cong (λ c′ → c′ ⊕ [ sub R ]) (H₂-end⁻ h)
    l₁-end⁻ (late h le , _) = ⊥-elim (le (subst (R ≺_) (sym (H₂-end⁻ h)) R-E))

    opaque
      l₁-ends : Bd.Ends 1 (Bd.Sched 1) E₁
      l₁-ends = Bc ⊕ [ ix 1 ] , 1 , R , nth₁ , fr₁ , (row-is (sym (capprox-is K n (piece lanePart 1) ρ₂)) l₁-end , ≺-trans {R} {E} {E₁} R-E E-E₁)

    opaque
      l₁-uniq : ∀ {c} → Bd.Ends 1 (Bd.Sched 1) c → c ≡ E₁
      l₁-uniq (_ , _ , _ , nq , sq , af) with BI.sub-fun (nq , sq) sb₁
      ... | refl , refl , refl = l₁-end⁻ (row-is (capprox-is K n (piece lanePart 1) ρ₂) (proj₁ af))

    -- The third part, queued where the reader ends.
    B2-E₁ : (Bc ⊕ [ ix 2 ]) ≺ E₁
    B2-E₁ = ≺-trans {Bc ⊕ [ ix 2 ]} {E} {E₁} (≺-trans {Bc ⊕ [ ix 2 ]} {T′} {E} B2-T T-e) E-E₁

    c₀-E₁ : c₀ ≼ E₁
    c₀-E₁ = ≺→≼ {c₀} {E₁} (≺-trans {c₀} {E} {E₁} (≺-trans {c₀} {T′} {E} c₀-T T-e) E-E₁)

    nK : ¬ Bd.Kth (_≺ E₁) (Bd.Sched 2) 1
    nK (inj₁ ((c , ec , lt) , _)) = ≺-irrefl {E₁} (subst (_≺ E₁) (l₁-uniq ec) lt)
    nK (inj₂ (inj₁ (_ , ())))
    nK (inj₂ (inj₂ ()))

    sb₂ : Bd.Sub 2 (Bc ⊕ [ ix 2 ]) (E₁ ⊕ [ ix 1 ]) 2
    sb₂ = nth₂ , Bd.queued (s≤s z≤n) B2-E₁ (inj₁ (E₁ , l₁-ends , refl))
                   (inj₁ ((E₁ , l₁-ends , ≼-refl {E₁}) , inj₁ (c₀ , l₀-end , c₀-E₁))) nK

    V Q : Pos
    V = (E₁ ⊕ [ ix 1 ]) ⊕ [ ix 0 ]
    Q = V

    opaque
      fr-val : Fr V (out ld)
      fr-val = raw-in K n (framed lanePart) tt {ℓ₂ N} Fr-is (den-ex D₂ N) (u₂ N) Bc
        (Joining.lane ob₂ (2 , 2 , nth₂)
          (2 , E₁ ⊕ [ ix 1 ] , sb₂ , (row-is (sym ld-is) (of-ent (ld ∷ []) (E₁ ⊕ [ ix 1 ]) at-out) , ≺-ext (E₁ ⊕ [ ix 1 ]) []))
          (λ ()) tt)

    -- The scan's state there folds the third part's mark.
    acc-at : ∀ {y} → Scan.Acc laneStep z₀ Fr V y → Σ (Routes × IE B) λ b → y ≡ laneStep b ld
    acc-at = acc-last (λ r → out-inj (InvAt.func IFr r fr-val))

    W : Pos
    W = V ⊕ [ ix 1 ]

    opaque
      lane-s : ∀ {i s} → i ≡ 2 → Bd.Sub i (Bc ⊕ [ ix 2 ]) s 2 → s ⊕ [ ix 0 ] ≡ Q
      lane-s refl sb = cong (λ s′ → s′ ⊕ [ ix 0 ]) (proj₂ (proj₂ (BI.sub-fun sb sb₂)))

    -- The lane part's `laneDone` is the third part's, at `Q`.
    lane-q : ∀ {v} → lanePart ≡ lanePart × Σ ℕ (λ i → Σ Pos λ s → Bd.Sub i (Bc ⊕ [ ix 2 ]) s 2 × v ≡ s ⊕ [ ix 0 ]) → v ≡ Q
    lane-q (_ , i , s , sb , refl) = lane-s (nth-inj (proj₁ sb) nth₂) sb



    opaque
      lane-p : ∀ {q P} → P ≡ L → (Σ (IE B) λ a₀ → Peel.FrP lanePart P q (out a₀) × T (not (undone a₀))) → q ≡ Q
      lane-p refl (a₀ , fr , nu₀) = lane-q (Peel.fr-back lanePart L fr nu₀)

    burst-p : ∀ {q P} → (Σ (IE B) λ a₀ → Peel.FrP burstPart P q (out a₀) × T (not (undone a₀))) → q ≡ Q
    burst-p {P = P} (a₀ , fr , nu₀) = ⊥-elim (burst≢lane (proj₁ (Peel.fr-back burstPart P fr nu₀)))

    back-v : ∀ {q₁ k q} → enter (Op.of (lanePart ∷ burstPart ∷ [])) st q₁ (out k)
           → (Σ (IE B) λ a₀ → Peel.FrP k (q₁ ⊕ [ ix 1 ]) q (out a₀) × T (not (undone a₀))) → q ≡ Q
    back-v (at-out , _)        pr = lane-p refl pr
    back-v (on-out at-out , _) pr = burst-p pr
    back-v (on-out (on-out ()) , _) _

    back-k : ∀ {q₁ k q a} → enter (Op.of (lanePart ∷ burstPart ∷ [])) st q₁ (out k)
           → enter (capprox K n (shareˢ (x k) (counted (framed k))) ρ₀) (q₁ ⊕ [ ix 1 ]) q (out a) → T (not (undone a)) → q ≡ Q
    back-k {q₁} {k} {q} {a} oq l nu = back-v oq (Peel.peel k (q₁ ⊕ [ ix 1 ]) {q} {a} l nu)

    back-m : ∀ {q a} → (Σ Pos λ q₁ → Σ Part λ k → enter (Op.of (lanePart ∷ burstPart ∷ [])) st q₁ (out k)
                        × enter (capprox K n (shareˢ (x k) (counted (framed k))) ρ₀) (q₁ ⊕ [ ix 1 ]) q (out a) × (q₁ ⊕ [ ix 1 ]) ≺ q)
           → T (not (undone a)) → q ≡ Q
    back-m {q} {a} (q₁ , k , oq , l , _) nu = back-k {q₁} {k} {q} {a} oq l nu

    -- No earlier `laneDone` reaches the take.
    back : ∀ {q a} → Row K n M ρ₀ st q (out a) → T (not (undone a)) → q ≡ Q
    back {q} {a} r = back-m {q} {a} (backR K n M (λ k → shareˢ (x k) (counted (framed k))) (lanePart ∷ burstPart ∷ []) ρ₀ refl st q a r)

    nf-at : ∀ {q} → q ≡ Q → q ≺ Q → ⊥
    nf-at refl lt = ≺-irrefl {Q} lt

    nf : ¬ TakeWhile.Failed true undone (Row K n M ρ₀ st) Q
    nf (q , a , mq , nu , lt) = nf-at {q} (back {q} {a} mq nu) lt

    L-Q : L ≺ Q
    L-Q = ≺-trans {L} {E} {Q} (≺-trans {L} {T′} {E} L-T T-e) (≺-ˡ E (sub R) (ix 1 ∷ ix 0 ∷ []))

    -- Forward, past the mark: the take stops.
    final : ∀ b → Scan.Acc laneStep z₀ Fr V (laneStep b ld) → Row K n (laneˢ x) ρ₀ st (Q ⊕ [ last ]) end
    final b ac = stopR K n undone M {ρ N} {ρ₀} (den-ex D N) (u N) st Q (proj₂ (laneStep b ld)) (Fwd.m-val V (map-out (scV ac)) tt L-Q) tt nf

    end-row : ¬ ¬ Row K n (laneˢ x) ρ₀ st (Q ⊕ [ last ]) end
    end-row ¬r = fold laneStep z₀ Fr few-fr fr-val λ { (_ , ac) → go ac }
      where
        go′ : ∀ {y} → Scan.Acc laneStep z₀ Fr V y → (Σ (Routes × IE B) λ b → y ≡ laneStep b ld) → ⊥
        go′ ac (b , refl) = ¬r (final b ac)

        go : ∀ {y} → Scan.Acc laneStep z₀ Fr V y → ⊥
        go ac = go′ ac (acc-at ac)

    row-of : ∀ {l} → listC K n (laneˢ x) (ρ N) st ≡ just l → Uncut l → Dec ((Q ⊕ [ last ] , end) ∈ rows l)
           → TR (listC K n (laneˢ x) (ρ N) st) (Q ⊕ [ last ]) end
    row-of eq ul (yes m) = _ , eq , m
    row-of eq ul (no ¬m) = ⊥-elim (end-row λ r → ¬m (rowIn K n (laneˢ x) (den-ex D N) st eq ul (Q ⊕ [ last ]) end r))

    row-at : (Σ (Tb.Listed (IE B)) λ l → listC K n (laneˢ x) (ρ N) st ≡ just l × Uncut l) → TR (listC K n (laneˢ x) (ρ N) st) (Q ⊕ [ last ]) end
    row-at (l , eq , ul) = row-of eq ul (dec-end (rows l) (Q ⊕ [ last ]))

    row : TR (listC K n (laneˢ x) (ρ N) st) (Q ⊕ [ last ]) end
    row = row-at (listC-ok K n (laneˢ x) (u N) st)

  -- The plain table, at a program not yet known: no listing is read.
  tr-tab : ∀ {X} {o : Obs Timeline Θ X} {q e} → TR (listC K n o (ρ N) st) q e → TR (Tab n o ρ st N) q e
  tr-tab t = t

  -- THE ELABORATED LANE'S END, AS `laneˢ` SHOWS IT, at the caller's own
  -- spelling of the trigger, the lane and the row: each equation is
  -- checked on its own small term, never under a listing.
  lane-end : ∀ {t o′ q e} → t ≡ trig N → o′ ≡ laneˢ x → q ≡ (e ⊕ˡ (sub (readerR st) ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ last ]
           → TR (listC K n (elab ρ′ o) (t ∷ ρ N) (laneX st)) e end → TR (Tab n o′ ρ st N) q end
  lane-end refl refl refl xt = tr-tab {o = laneˢ x} (At.row xt)
