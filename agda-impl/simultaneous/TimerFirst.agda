{-# OPTIONS --safe --guardedness #-}

-- A BINDER'S FIRST SHOWN ROW OF AN INSTANT OUTSIDE ITS SOURCE'S EXEMPT
-- INSTANTS BEGINS IT, or marks a subscription: a carried row of the
-- source holds a route its run opened with an earlier begin of the
-- instant, and that begin is annotated before the carried row's
-- annotation.

module simultaneous.TimerFirst where

open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)
open import Relation.Nullary using (¬_; yes; no)

open import denotation.Position using (Pos; Instant; root; _≟ᵖ_; ix; sub; _⊕_; _∙_; instant)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Den; out; end; skip; pin; _≺_; _≼_)
open import denotation.Read using (Run; Visible)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-trans; ≼-split; ≺-≼-≺)
open import denotation.Laws.Worlds using (InvAt)
open import denotation.Laws.Instants using (instant-⊕)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; value; begin; stop; over; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed)
open import simultaneous.Routed using (Held; Ex; Carried; c-value; c-stop; c-over; c-done; c-end; nameOf; nm-inst)
open import simultaneous.Relations using (Met)
open import simultaneous.Shut using (r₀)
open import simultaneous.HeldJoin using (cnt-begin)
open import simultaneous.HeldBase using (Bound; Ann)
open import simultaneous.HeldRead using (ann-row; ann-end; AnnEv; ann-just; ann-none; nameOf-rl)
open import simultaneous.HeldBase using (Src; s₀)
open import simultaneous.HeldBack using (src-ann; src-ann-end; ann-proper; module AnnRun)
open import simultaneous.HeldRead using (module AnnConn)
open import simultaneous.SrcLaws using (module SrcLaws)
open import simultaneous.AnnHolds using (ext≼)
open import simultaneous.ColdRuns using (after-in)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.Layers using (run-row; run-has)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE)

-- One name, one instant.
name-inst : ∀ y → instant (nameOf y) ≡ instant y
name-inst (i ∙ _) = nm-inst i

inst-name : ∀ {y z} → instant y ≡ instant z → nameOf y ≡ nameOf z
inst-name {_ ∙ _} {_ ∙ _} refl = refl

name-eq : ∀ {y z} → nameOf y ≡ nameOf z → instant y ≡ instant z
name-eq {y} {z} e = trans (sym (name-inst y)) (trans (cong instant e) (name-inst z))

-- The first entry of a list at a name.
first-at : ∀ {A : Set} N (rs : List (Pos × A)) {k e} → (k , e) ∈ rs → nameOf k ≡ N
         → Σ (List (Pos × A)) λ u → Σ Pos λ k₁ → Σ A λ e₁ → Σ (List (Pos × A)) λ v
           → rs ≡ u ++ (k₁ , e₁) ∷ v × nameOf k₁ ≡ N × (∀ {k′ e′} → (k′ , e′) ∈ u → nameOf k′ ≡ N → ⊥)
first-at N ((k₀ , e₀) ∷ rs) i nk with nameOf k₀ ≟ᵖ N
... | yes eq = [] , k₀ , e₀ , rs , refl , eq , λ ()
... | no ne with i
...   | here refl = ⊥-elim (ne nk)
...   | there i′ with first-at N rs i′ nk
...     | u , k₁ , e₁ , v , refl , n₁ , nu = (k₀ , e₀) ∷ u , k₁ , e₁ , v , refl , n₁ , out′
  where
    out′ : ∀ {k′ e′} → (k′ , e′) ∈ (k₀ , e₀) ∷ u → nameOf k′ ≡ N → ⊥
    out′ (here refl) n = ne n
    out′ (there m)   n = nu m n

-- A row a run meets before one of its entries lies in the run before it.
before-first : ∀ {A} {t : EmissionSet A} {c} u {k₁ e₁ v k e} → Run t c (u ++ (k₁ , e₁) ∷ v)
             → (k , e) ∈ (u ++ (k₁ , e₁) ∷ v) → k ≺ k₁ → (k , e) ∈ u
before-first u {k₁} {k = k} run m kk with ∈-++⁻ u m
... | inj₁ i         = i
... | inj₂ (here refl) = ⊥-elim (≺-irrefl {k} kk)
... | inj₂ (there m′)  = ⊥-elim (≺-irrefl {k} (≺-trans {k} {k₁} {k} kk (after-in u run m′)))

module TimerFirst {X} {d : Den (AIE X)} {cs} (b : Bound d cs) where
  open SrcLaws b using (HS; IS; past)
  open AnnRun b using (IA; run)

  Unexempt : Instant → Set
  Unexempt I = ∀ {w} → instant w ≡ I → ¬ Ex (s₀ b ∷ Bound.outer b) w

  -- No row of the instant shown before it.
  Earliest : Instant → Pos → Set
  Earliest I y₁ = ∀ {y₂ e₂} → Ann b y₂ e₂ → Visible e₂ → y₂ ≺ y₁ → instant y₂ ≡ I → ⊥

  -- What the first shown row of an instant shows.
  data Opens (y₁ : Pos) : Maybe (IE X) → Set where
    o-begin : ∀ {n} → n ≡ nameOf y₁ → Opens y₁ (just (instEmit (mark begin) n))
    o-sub   : ∀ {n} → Opens y₁ (just (instEmit (mark subscribed) n))

  -- A SHOWN ROW NO ROW OF ITS INSTANT IS SHOWN BEFORE OPENS IT: a carried
  -- row holds a route of its instant, begun earlier in the source's run,
  -- and that begin is annotated earlier.
  opened : ∀ {I} → Unexempt I → ∀ {y₁ r me} → Ann b y₁ (out (r , me)) → instant y₁ ≡ I → Earliest I y₁
         → ¬ ¬ Opens y₁ me
  opened {I} nx {y₁} {r} {me} ay i₁ fst κ with ann-row b ay
  ... | pre , w , e , srun , rc , qw , ann = go e ann srun κ
    where
      iw : instant w ≡ I
      iw = trans (sym (instant-⊕ w (proj₁ qw))) (trans (cong instant (sym (proj₂ qw))) i₁)

      w≼ : w ≼ y₁
      w≼ = subst (w ≼_) (sym (proj₂ qw)) (ext≼ w (proj₁ qw))

      sw-of : ∀ {e′} → Met (Src b) (pre ++ [ (w , e′) ]) → Src b w e′
      sw-of sr = proj₁ (run-row sr (∈-++⁺ʳ pre (here refl)))

      carried : ∀ {e′} → Met (Src b) (pre ++ [ (w , e′) ]) → Carried e′ → ⊥
      carried {e′} sr ce with Held.covered HS sr pre [] refl ce (nx iw)
      ... | k , ck with cnt-begin r₀ pre (cong proj₂ ck)
      ...   | inj₂ (_ , _ , ())
      ...   | inj₁ (q , qi) =
        src-ann b sq λ (r′ , a₂) →
          fst a₂ tt (≺-≼-≺ {q ⊕ [ sub (AnnConn.sb b) ]} {w} {y₁} (past [ sub (AnnConn.sb b) ] sq (sw-of sr) qw″) w≼)
              (trans (instant-⊕ q _) (trans (name-eq {q} {w} nq) iw))
        where
          sq = proj₁ (run-row sr (∈-++⁺ˡ qi))
          qw″ : q ≺ w
          qw″ = run-before pre sr qi
          nq : nameOf q ≡ nameOf w
          nq = trans (sym (Held.named HS sq)) (cong proj₁ ck)

      go : ∀ {me′} e′ → AnnEv me′ e′ → Met (Src b) (pre ++ [ (w , e′) ]) → (Opens y₁ me′ → ⊥) → ⊥
      go (out (instEmit (mark begin) n)) ann-just sr k = k (o-begin (trans (Held.named HS (sw-of sr)) (sym (nameOf-rl qw))))
      go (out (instEmit (mark subscribed) n)) ann-just sr k = k o-sub
      go (out (instEmit (value _) _)) ann-just sr _ = carried sr c-value
      go (out (instEmit (mark stop) _)) ann-just sr _ = carried sr c-stop
      go (out (instEmit (mark over) _)) ann-just sr _ = carried sr c-over
      go (out (instEmit (mark completed) _)) ann-just sr _ = carried sr c-done
      go end ann-none sr _ = carried sr c-end
      go (out (instEmit (mark outerOpen) _)) ann-just sr _ with Held.routing HS (sw-of sr)
      ... | ()
      go (out (instEmit (mark outerClose) _)) ann-just sr _ with Held.routing HS (sw-of sr)
      ... | ()
      go (out (instEmit (mark laneStart) _)) ann-just sr _ with Held.routing HS (sw-of sr)
      ... | ()
      go (out (instEmit (mark (laneDone _)) _)) ann-just sr _ with Held.routing HS (sw-of sr)
      ... | ()
      go (out (instEmit (mark burstEnd) _)) ann-just sr _ with Held.routing HS (sw-of sr)
      ... | ()
      go (out (instEmit (mark outerDone) _)) ann-just sr _ with Held.routing HS (sw-of sr)
      ... | ()

  -- An end lies past the annotation's nothing, of its instant.
  end-shown : ∀ {y₁} → Ann b y₁ end → ¬ ¬ (Σ Pos λ y₀ → Σ _ λ r → Ann b y₀ (out (r , nothing)) × y₀ ≺ y₁ × instant y₀ ≡ instant y₁)
  end-shown {y₁} ae κ with ann-end b ae
  ... | w , (zs , eq) , sw = src-ann-end b sw λ (r , an , _) →
    κ (_ , r , an , lt an , trans i₃ (trans (sym (instant-⊕ w zs)) (cong instant (sym eq))))
    where
      sb = AnnConn.sb b
      i₃ : instant (((w ⊕ [ sub sb ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ≡ instant w
      i₃ = trans (instant-⊕ ((w ⊕ [ sub sb ]) ⊕ [ ix 1 ]) [ ix 0 ]) (trans (instant-⊕ (w ⊕ [ sub sb ]) [ ix 1 ]) (instant-⊕ w [ sub sb ]))

      lt : ∀ {y₀ x} → Ann b y₀ (out x) → y₀ ≺ y₁
      lt {y₀} an with ≼-split {y₀} {y₁} (proj₂ (ann-proper b an tt) ae)
      ... | inj₁ l    = l
      ... | inj₂ refl with InvAt.func IA an ae
      ...   | ()

  -- THE FIRST SHOWN ROW OF AN INSTANT OUTSIDE THE SOURCE'S EXEMPT INSTANTS
  -- BEGINS IT, or marks a subscription; no shown row of the instant lies
  -- before it.
  first-begin : ∀ {I} → Unexempt I → ∀ {y x} → Ann b y (out x) → instant y ≡ I
              → ¬ ¬ (Σ Pos λ y₁ → Σ (AIE X) λ a₁ → Ann b y₁ (out a₁) × Opens y₁ (proj₂ a₁) × instant y₁ ≡ I × Earliest I y₁)
  first-begin {I} nx {y} {x} ay iy κ with run ay
  ... | ra , mr with first-at (nameOf y) (ra ++ [ (y , out x) ]) (∈-++⁺ʳ ra (here refl)) refl
  ...   | u , y₁ , e₁ , v , eq , n₁ , nu = pick e₁ (proj₁ (run-row mr′ yi)) (proj₂ (run-row mr′ yi))
    where
      mr′ : Met (Ann b) (u ++ (y₁ , e₁) ∷ v)
      mr′ = subst (Met (Ann b)) eq mr

      yi : (y₁ , e₁) ∈ (u ++ (y₁ , e₁) ∷ v)
      yi = ∈-++⁺ʳ u (here refl)

      i₁ : instant y₁ ≡ I
      i₁ = trans (name-eq {y₁} {y} n₁) iy

      fst : Earliest I y₁
      fst {y₂} a₂ v₂ lt i₂ = nu (before-first u mr′ (run-has (InvAt.func IA) mr′ a₂ v₂ tt (λ l → ≺-irrefl {y₂} (≺-trans {y₂} {y₁} {y₂} lt l)) yi) lt)
                               (inst-name {y₂} {y} (trans i₂ (sym iy)))

      pick : ∀ e → Ann b y₁ e → Visible e → ⊥
      pick (out (r , me)) a₁ _ = opened nx a₁ i₁ fst λ o → κ (y₁ , (r , me) , a₁ , o , i₁ , fst)
      pick end            a₁ _ = end-shown a₁ λ (y₀ , _ , a₀ , lt , i₀) → fst a₀ tt lt (trans i₀ i₁)
      pick skip    _ ()
      pick (pin _) _ ()
