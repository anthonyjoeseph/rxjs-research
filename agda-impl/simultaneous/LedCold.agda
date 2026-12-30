{-# OPTIONS --safe --guardedness #-}

-- THE ELABORATED COLD IS LED: each of its async steps shows its `begin`
-- first.  Up the plumbing: past the subscribe burst the concat shows only
-- values and the completion tag, and ends only after that tag; the merge
-- with the tick adds nothing there; the scan has met the tick, so it
-- reads every tag late; and a late tag's render starts with a `begin`.
module simultaneous.LedCold where

open import Data.Bool using (Bool; true; false; T; _∨_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
import Function
import Data.Bool.Properties
import Data.List.Membership.Propositional
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; mergeᶠ; cold; of; map; scan; flatMap; merge)
open import denotation.Position using (Pos; instant; ix; last; _⊕_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (EmissionSet; Ev; DenEnv; enter; approx; out; end; skip; pin; _≺_; _≼_; at-out; map-out; module Op; module Scan; module Bounded; module Merge;
  module Joining)
open import denotation.Read using (Visible)
open import denotation.Laws using (inv-approx)
open import denotation.Laws.Modulus using (≺→≼; ≼-refl; ≺-ext; ≼-split; ≺-irrefl; ≺-≼-≺)
open import denotation.Laws.Worlds using (GoodEnv; Hots; Ok; InvAt; ok-step; ok-in; step; here; plain-ix; real-snoc; shrink; plain-last)
open import denotation.Laws.Worlds.Leaves using (of-reach; of-idx)
open import denotation.Laws.BoundedInv using (end-uniq)
open import simultaneous.ConcatTwo using (module Two; starts₀)
open import simultaneous.DenRows using (of-mem)
open import simultaneous.InstEmit using (InstEmit; begin; value)
open import simultaneous.Instants using (_≺ⁱ_; irrⁱ; instant-≺)
open import simultaneous.Led using (LedAt; By; raise; of-calm; flat-led; scan-led; module Each)
open import simultaneous.SObs using (Tag; val; cdone; tick; module Elaborate)
open import simultaneous.TakeCut using (inst-⊕)

open Elaborate {C = Timeline} ending using (both; coldˢ; render; phase; concatˢ)

-- A value, or the completion.
Step : ∀ {A} → Tag A → Set
Step tick = ⊥
Step _    = ⊤

-- Read past the tick.
Late : ∀ {A} → Bool × Tag A → Set
Late (b , t) = T b × Step t

IsBegin : ∀ {A} → InstEmit A → Set
IsBegin v = v ≡ begin

-- An outer's two rows lie in its subscription's instant.
both-calm : ∀ p {q} {e : Ev Bool} → enter (Op.of both) p q e → instant p ≺ⁱ instant q → ⊥
both-calm p (x , _) lt with of-idx p 0 both x
... | inj₁ (j , _ , refl) = irrⁱ (subst (instant p ≺ⁱ_) (inst-⊕ p [ ix j ]) lt)
... | inj₂ refl           = irrⁱ (subst (instant p ≺ⁱ_) (inst-⊕ p [ last ]) lt)

module _ {Γ : List Set} (n : ℕ) (ρ : DenEnv Γ) (g : GoodEnv ρ) {A : Set} (c : Timeline A) where
  valsᵒ doneᵒ tickᵒ concᵒ : Obs Timeline Γ (Tag A)
  valsᵒ = map val (cold c)
  doneᵒ = of (cdone ∷ [])
  tickᵒ = of (tick ∷ [])
  concᵒ = concatˢ valsᵒ doneᵒ

  Fc Fm : Bool → Obs Timeline Γ (Tag A)
  Fc b = if b then valsᵒ else doneᵒ
  Fm b = if b then concᵒ else tickᵒ

  mergᵒ : Obs Timeline Γ (Tag A)
  mergᵒ = merge concᵒ tickᵒ

  -- The concat shows a value, the completion tag, or its own end, which
  -- the tag's lane shows just after the tag.
  conc-led : ∀ s → Ok (Hots ρ) s → LedAt Step (instant s) (enter (approx n concᵒ ρ) s)
  conc-led s ok {y} (raw , rch) v lt ¬b = go raw v
    where
      F = λ b → approx n (Fc b) ρ
      O = enter (Op.of both) s
      open Bounded 1 F O using (JoinT; Lane)
      module Tw = Two F O s true false (λ x → x) (λ x → x)

      self : ∀ {t} → JoinT y (out t) → Step t → ⊥
      self {t} x st = ¬b (y , t , raise {t = JoinT} (raw , rch) v (≼-refl {y}) x , st , refl , ≼-refl {y})

      -- The cold's end, were it the concat's, would find the tag's lane
      -- ended before it.
      vals-end : ∀ {q} → O q (out true) → Lane q true y end → Bounded.Done 1 F O y → ⊥
      vals-end x l@(_ , _ , sb , e₀) dn with Tw.nth-c (proj₁ sb)
      ... | Tw.n₀ with starts₀ (proj₂ sb)
      ...   | refl with proj₂ dn Tw.ob₁ (1 , false , Tw.nth₁) (instant-≺ Tw.q₁ y (subst (_≺ⁱ instant y) (sym (inst-⊕ s [ ix 1 ])) lt)) (λ ())
      ...     | c₁ , (_ , _ , sb₁ , e₁) , le = le (Tw.End.c₀c₁ e₀ u₀ (Tw.second (λ ()) refl sb₁) e₁)
        where
          s₀ = Tw.q₀ ⊕ [ ix 1 ]
          u₀ : ∀ {c} → denotation.EmissionSet.After (F true) s₀ c end → c ≡ y
          u₀ r = end-uniq (inv-approx n valsᵒ ρ g s₀ (ok-step Tw.q₀ (ok-in ok (step here plain-ix) (real-snoc s plain-ix (proj₁ ok))))) (proj₁ r) (proj₁ e₀)

      -- The tag's lane ends after the tag.
      done-end : ∀ {q} → O q (out false) → Bounded.Indexed 1 F O q → Lane q false y end → ⊥
      done-end x ix′ (i , s₁ , sb , (r , _)) with of-idx s₁ 0 (cdone ∷ []) (proj₁ r) | denotation.Laws.Worlds.Leaves.of-end s₁ 0 (cdone ∷ []) (proj₁ r)
      ... | _ | refl = ¬b (k , cdone , raise {t = JoinT} (raw , rch) v k≼ row , tt , trans (inst-⊕ s₁ [ ix 0 ]) (sym (inst-⊕ s₁ [ last ])) , k≼)
        where
          k = s₁ ⊕ [ ix 0 ]
          k≼ : k ≼ (s₁ ⊕ [ last ])
          k≼ = ≺→≼ {k} {s₁ ⊕ [ last ]} (Function.Equivalence.from Data.Bool.Properties.T-≡ (denotation.Events.<ᵖ-part s₁ [] [] refl))
          row : JoinT k (out cdone)
          row = Joining.lane x ix′ (i , s₁ , sb , ((at-out , of-reach s₁ 0 (cdone ∷ []) {k} {out cdone}) , ≺-ext s₁ [])) (λ ()) tt

      go : ∀ {e} → JoinT y e → Visible e → ⊥
      go {out t} z@(Joining.lane {a = a} _ _ (_ , s₁ , _ , r , _) _ _) _ = tag a z r
        where
          is-val : ∀ {t} → enter (F true) s₁ y (out t) → Step t
          is-val (map-out _ , _) = tt
          tg : ∀ {t} → JoinT y (out t) → t Data.List.Membership.Propositional.∈ (cdone ∷ []) → ⊥
          tg z (here refl) = self z tt
          tag : ∀ a {t} → JoinT y (out t) → enter (F a) s₁ y (out t) → ⊥
          tag true  z r = self z (is-val r)
          tag false z r = tg z (of-mem s₁ 0 (cdone ∷ []) (proj₁ r))
      go (Joining.oend x _) _ = both-calm s x lt
      go {end} (Joining.lane _ _ _ _ ())
      go {skip} _ ()
      go {pin _} _ ()
      go (Joining.lend {a = true} x _ l _ _ dn) _ = vals-end x l dn
      go (Joining.lend {a = false} x ix′ l _ _ _) _ = done-end x ix′ l
      go (Joining.run () _) _
      go (Joining.rend () _ _) _

  merg-led : ∀ p → Ok (Hots ρ) p → LedAt Step (instant p) (enter (approx n mergᵒ ρ) p)
  merg-led p ok = flat-led (mergeᶠ nothing) (Op.of both) (λ b → approx n (Fm b) ρ) (inv-approx n (of both) ρ g) (λ b → inv-approx n (Fm b) ρ g) p ok irrⁱ
    (λ x _ lt → both-calm p x lt) λ { true s oks _ → conc-led s oks ; false s _ _ → of-calm (tick ∷ []) s }

  ------------------------------------------------------------------------
  -- The scan reads late

  module _ (p : Pos) (ok : Ok (Hots ρ) p) where
    M : EmissionSet (Tag A)
    M = enter (approx n mergᵒ ρ) p

    private module Sc = Scan phase (false , tick) M

    IM : InvAt (Hots ρ) p M
    IM = inv-approx n mergᵒ ρ g p ok

    or-l : ∀ {x} y → T x → T (x ∨ y)
    or-l {true} _ _ = tt

    or-r : ∀ x → T (x ∨ true)
    or-r true  = tt
    or-r false = tt

    flag : ∀ {k q b} → M k (out tick) → k ≼ q → Sc.Acc q b → T (proj₁ b)
    flag {k} {q} mk le (Sc.acc₀ x least) with denotation.Laws.Modulus.≼-antisym {k} {q} le (least mk)
    ... | refl with InvAt.func IM mk x
    ...   | refl = tt
    flag {k} {q} mk le (Sc.acc {q = q₀} {b = b₀} r x lt nx) with denotation.Laws.Modulus.≼-or-≻ k q₀
    ... | inj₁ le₀ = or-l _ (flag mk le₀ r)
    ... | inj₂ gt with denotation.Laws.Modulus.≼-antisym {k} {q} le (nx mk gt)
    ...   | refl with InvAt.func IM mk x
    ...     | refl = or-r (proj₁ b₀)

    tk : Pos
    tk = ((p ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

    tk-inst : instant tk ≡ instant p
    tk-inst = trans (inst-⊕ ((p ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) [ ix 0 ]) (trans (inst-⊕ (p ⊕ [ ix 1 ]) [ ix 1 ]) (inst-⊕ p [ ix 1 ]))

    tick-row : Merge.JoinT (λ b → approx n (Fm b) ρ) (enter (Op.of both) p) tk (out tick)
    tick-row = Joining.lane (denotation.EmissionSet.on-out at-out , of-reach p 0 both {p ⊕ [ ix 1 ]} {out false}) tt
      ((at-out , of-reach ((p ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) 0 (tick ∷ []) {tk} {out tick}) , ≺-ext ((p ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) []) (λ ()) tt

    scan-late : LedAt Late (instant p) (enter (approx n (scan phase (false , tick) mergᵒ) ρ) p)
    scan-late = scan-led phase (false , tick) (approx n mergᵒ ρ) p (λ {q} {a} {b} → late {q} {a} {b}) (merg-led p ok)
      where
        late : ∀ {q a b} → M q (out a) → Step a → instant p ≺ⁱ instant q → Sc.Acc q (phase b a) → Late (phase b a)
        late {q} x st lt ac = flag (raise x tt le tick-row) le ac , st
          where le = ≺→≼ {tk} {q} (instant-≺ tk q (subst (_≺ⁱ instant q) (sym tk-inst) lt))

    cold-led : LedAt IsBegin (instant p) (enter (approx n (coldˢ c) ρ) p)
    cold-led = Each.each-led render (approx n (scan phase (false , tick) mergᵒ) ρ) p (inv-approx n (scan phase (false , tick) mergᵒ) ρ g p ok)
      (λ { {true , val a} _ → _ , _ , refl , refl ; {true , cdone} _ → _ , _ , refl , refl ; {true , tick} (_ , ()) ; {false , _} (() , _) }) scan-late
