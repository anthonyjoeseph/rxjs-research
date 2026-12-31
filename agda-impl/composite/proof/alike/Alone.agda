{-# OPTIONS --safe --guardedness #-}

-- THE FUNDAMENTAL THEOREM, OF WHOLE PROGRAMS: `composite.proof.common.Transfer`'s
-- lemmas put together along a tree, and the meaning reached from its
-- approximants.
--
-- A `defer` is why the induction is over an approximant: an unfolding is
-- a tree one shorter.  A row of the meaning waits on finitely many rows,
-- and so does the row answering it, on no more; an approximant past that
-- many agrees with the meaning on both.
module composite.proof.alike.Alone where

open import Data.Empty using (⊥)
open import Data.List using ([]; _∷_; length)
open import Data.List.Relation.Unary.All using ([]; _∷_; lookup)
open import Data.List.Relation.Unary.Any using () renaming (map to any-map)
open import Data.Nat using (ℕ; zero; suc; _≤_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

open import Tree using (Obs; cold)
open import denotation.Position using (Pos; root)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (DenEnv; module Op; approx; ⟦_⟧; enter; EmissionSet; Reach; Ev)
open import denotation.Laws using (from)
open import denotation.Laws.Worlds using (Ok; ⊑-refl)
open import denotation.Laws.Modulus using (entered-reach)
open import denotation.Laws.Count using (DCnt; AgC; dcnt-back)
open import composite.proof.common.Alike using (Alike; Alike∞; Handle; Handles; Itself; Leaves; Rel; SameRows; []; _∷_; coldᵃ; connectedᵃ; connectᵃ; deferᵃ; emptyᵃ; flatMapᵃ; here; itself; mapʳ; mapᵃ; ofᵃ; scanᵃ; takeWhileᵃ; there)
open import composite.proof.common.Transfer using (DenR; EvR; Fwd; Rows; Shift; _⁻; back; connectᴿ; deferᴿ; emptyᴿ; end; flatMapᴿ; flip; forth; hotᴿ; mapʳᴿ; mapᴿ; ofᴿ; on; out; pin; reach-over; rows; scanᴿ; skip; takeWhileᴿ; turn; ⊥ᴿ)

-- Handles related one by one.
record EnvR (φ : Shift) {Γ Δ} (G : Handles Γ Δ) (ρ : DenEnv Γ) (ρ′ : DenEnv Δ) : Set₁ where
  constructor env
  field of-handle : ∀ {A B} {R : Rel A B} {i j} → Handle G R i j → DenR φ R (lookup ρ i) (lookup ρ′ j)

open EnvR

under-connect : ∀ {φ Γ Δ A B} {G : Handles Γ Δ} {R : Rel A B} {ρ ρ′ d d′} → DenR φ R d d′ → EnvR φ G ρ ρ′ → EnvR φ (R ∷ G) (d ∷ ρ) (d′ ∷ ρ′)
under-connect h e .of-handle here      = h
under-connect h e .of-handle (there i) = of-handle e i

module _ (φ : Shift) {Leaf : Leaves} (leaf : ∀ {A B} {R : Rel A B} {c c′} → Leaf R c c′ → DenR φ R (Op.cold c) (Op.cold c′)) where

  along : ∀ {Γ Δ A B} {G : Handles Γ Δ} {R : Rel A B} {s t ρ ρ′} n → Alike Leaf G R s t → EnvR φ G ρ ρ′ → DenR φ R (approx n s ρ) (approx n t ρ′)
  along n       (coldᵃ c)             e = leaf c
  along n       emptyᵃ                e = emptyᴿ φ
  along n       (ofᵃ rs)              e = ofᴿ φ rs
  along n       (mapᵃ fg w)           e = mapᴿ φ fg (along n w e)
  along n       (mapʳ fg w)           e = mapʳᴿ φ fg (along n w e)
  along n       (scanᵃ fg yz w)       e = scanᴿ φ fg yz (along n w e)
  along n       (takeWhileᵃ i pq w)   e = takeWhileᴿ φ i pq (along n w e)
  along n       (flatMapᵃ op fg w)    e = flatMapᴿ φ op (λ r → along n (fg r) e) (along n w e)
  along {ρ = ρ} {ρ′} n (connectᵃ {b = b} {c} v w) e =
    connectᴿ φ {F = λ h → approx n b (h ∷ ρ)} {λ h → approx n c (h ∷ ρ′)} (along n v e) λ h → along n w (under-connect (hotᴿ φ h) e)
  along n       (connectedᵃ i)        e = of-handle e i
  along zero    (deferᵃ w)            e = ⊥ᴿ φ
  along (suc n) (deferᵃ w)            e = deferᴿ φ (along n (Alike∞.force w) e)

-- What a reached row waits on, counted.
counted : ∀ {A} {t : EmissionSet A} {q e} ((ks , _) : Reach t q e) → DCnt (length ks) t q e
counted (ks , h) = ks , ≤-refl , λ x l d → inj₂ (any-map (λ { refl → ⊑-refl _ }) (h x l d))

private
  -- One way, from a family close at every index.
  settled : ∀ (φ : Shift) {A B} {R : Rel A B} {X : EmissionSet A} {Y : EmissionSet B} {Xₙ : ℕ → EmissionSet A} {Yₙ : ℕ → EmissionSet B}
          → (∀ {q e} → X q e → Reach X q e) → (∀ n → AgC n X (Xₙ n)) → (∀ n → AgC n Y (Yₙ n)) → (∀ n → Rows φ R (Xₙ n) (Yₙ n)) → Fwd φ R X Y
  settled φ {A} {B} {R} {X} {Y} {Xₙ} {Yₙ} re ax ay w {q} {e} x = answer (forth (w n) (proj₁ (ax n q e (inj₁ c)) x))
    where
      n = length (proj₁ (re x))

      c : DCnt n X q e
      c = counted (re x)

      rx : Reach (Xₙ n) q e
      rx = proj₁ (re x) , λ z l d → proj₂ (re x) (dcnt-back (ax n) c z l d) l d

      answer : (Σ Pos λ q′ → Σ (Ev B) λ e′ → Shift._~_ φ q q′ × EvR φ R e e′ × Yₙ n q′ e′) → Σ Pos λ q′ → Σ (Ev B) λ e′ → Shift._~_ φ q q′ × EvR φ R e e′ × Y q′ e′
      answer (q′ , e′ , qq , ee , y) = q′ , e′ , qq , ee , proj₂ (ay n q′ e′ (inj₂ cy)) y
        where
          ry : Σ (Reach (Yₙ n) q′ e′) λ r → proj₁ r ≡ Shift.img φ (proj₁ (re x))
          ry = reach-over φ (back (w n)) qq ee rx

          cy : DCnt n (Yₙ n) q′ e′
          cy = proj₁ (proj₁ ry) , subst (λ ks → length ks ≤ n) (sym (proj₂ ry)) (Shift.img-len φ (proj₁ (re x)))
             , λ z l d → inj₂ (any-map (λ { refl → ⊑-refl _ }) (proj₂ (proj₁ ry) z l d))

-- RELATED PROGRAMS SHOW RELATED ROWS.
alikeᴿ : ∀ (φ : Shift) {Leaf : Leaves} → (∀ {A B} {R : Rel A B} {c c′} → Leaf R c c′ → DenR φ R (Op.cold c) (Op.cold c′))
       → ∀ {A B} {R : Rel A B} {s : Obs Timeline [] A} {t : Obs Timeline [] B} → Alike Leaf [] R s t
       → ∀ {p p′} → Ok (λ _ → ⊥) p → Ok (λ _ → ⊥) p′ → Shift._~_ φ p p′
       → Rows φ R (enter (⟦ s ⟧ []) p) (enter (⟦ t ⟧ []) p′)
alikeᴿ φ leaf {s = s} {t} w {p} {p′} o o′ pp = rows
  (settled φ (entered-reach (⟦ s ⟧ []) p) (λ n → from n s [] (λ ()) p o) (λ n → from n t [] (λ ()) p′ o′) at-n)
  (settled (flip φ) (entered-reach (⟦ t ⟧ []) p′) (λ n → from n t [] (λ ()) p′ o′) (λ n → from n s [] (λ ()) p o) (λ n → turn (at-n n)))
  where
    at-n : ∀ n → Rows φ _ (enter (approx n s []) p) (enter (approx n t []) p′)
    at-n n = on (along φ leaf n w (env λ ())) pp

------------------------------------------------------------------------
-- In place

same : Shift
same = record
  { _~_ = _≡_ ; img = λ ks → ks ; img-in = λ { refl i → i } ; img-len = λ _ → ≤-refl ; gmi = λ ks → ks ; gmi-in = λ { refl i → i } ; gmi-len = λ _ → ≤-refl
  ; cmp = λ { refl refl → (λ x → x) , (λ x → x) } ; ins = λ { refl refl → (λ x → x) , (λ x → x) }
  ; step = λ { refl _ → refl } ; deliver = λ { refl refl → refl } ; fire = λ { _ refl refl _ _ → refl } }

-- One set of rows, its values related to themselves.
selfsame : ∀ {A} {R : Rel A A} {X : EmissionSet A} → (∀ a → R a a) → Rows same R X X
selfsame {R = R} r = rows (λ x → _ , _ , refl , ev _ , x) (λ x → _ , _ , refl , ev⁻ _ , x)
  where
    ev : ∀ e → EvR same R e e
    ev (Ev.out a) = out (r a)
    ev Ev.skip    = skip
    ev Ev.end     = end
    ev (Ev.pin _) = pin refl

    ev⁻ : ∀ e → EvR (flip same) (R ⁻) e e
    ev⁻ (Ev.out a) = out (r a)
    ev⁻ Ev.skip    = skip
    ev⁻ Ev.end     = end
    ev⁻ (Ev.pin _) = pin refl

alike : ∀ {A B} {R : Rel A B} {s : Obs Timeline [] A} {t : Obs Timeline [] B} → Alike Itself [] R s t → SameRows R s t
alike {R = R} {s} {t} w =
    (λ x → val (forth r x)) , (λ y → val⁻ (back r y)) , (λ x → fin (forth r x)) , (λ y → fin⁻ (back r y))
  where
    ok : Ok (λ _ → ⊥) root
    ok = tt , λ ()

    r : Rows same R (enter (⟦ s ⟧ []) root) (enter (⟦ t ⟧ []) root)
    r = alikeᴿ same (λ { (itself c rfl) .on refl → selfsame rfl }) w ok ok refl

    val : ∀ {q a} → Σ Pos (λ q′ → Σ _ λ e′ → q ≡ q′ × EvR same R (Ev.out a) e′ × enter (⟦ t ⟧ []) root q′ e′) → Σ _ λ b → enter (⟦ t ⟧ []) root q (Ev.out b) × R a b
    val (_ , _ , refl , out r , y) = _ , y , r

    val⁻ : ∀ {q b} → Σ Pos (λ q′ → Σ _ λ e′ → q′ ≡ q × EvR (flip same) (R ⁻) (Ev.out b) e′ × enter (⟦ s ⟧ []) root q′ e′) → Σ _ λ a → enter (⟦ s ⟧ []) root q (Ev.out a) × R a b
    val⁻ (_ , _ , refl , out r , x) = _ , x , r

    fin : ∀ {q} → Σ Pos (λ q′ → Σ _ λ e′ → q ≡ q′ × EvR same R Ev.end e′ × enter (⟦ t ⟧ []) root q′ e′) → enter (⟦ t ⟧ []) root q Ev.end
    fin (_ , _ , refl , end , y) = y

    fin⁻ : ∀ {q} → Σ Pos (λ q′ → Σ _ λ e′ → q′ ≡ q × EvR (flip same) (R ⁻) Ev.end e′ × enter (⟦ s ⟧ []) root q′ e′) → enter (⟦ s ⟧ []) root q Ev.end
    fin⁻ (_ , _ , refl , end , x) = x
