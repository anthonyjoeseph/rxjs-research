{-# OPTIONS --safe --guardedness #-}

-- THE RUN SIMULATED: each step dispatched over the cursor invariant.
module adequacy.Simulated where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([])
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import denotation.Position using (root)
open import denotation.EmissionSet using (EmissionSet; enter; ⟦_⟧; out; end)
open import operation.driver.Pure using (PureObs; module Machine)
open import adequacy.KeyOrder using (module Driver)
open Machine using (Ctx; Conf; ⟨_,_,_,_⟩; rising; closed; load) renaming (Shown to Shownᴹ; step to stepᴹ)
open import adequacy.Rows using (Vis; Past; Lowest; _≃_; _⇄_; silent; shown)
open import adequacy.Cursor using (Cur; ≈-refl; origin)
open import adequacy.Cursor.Frame using (f-top)
open import adequacy.Cursor.Rise using (Inv; pending; RT; rise-top)
open import adequacy.Simulation using (Simulation)
open import adequacy.Path using (Path)
import adequacy.Path as P
open import adequacy.Dispatch using (module Over; τ-moved; val-moved; fin-moved; quiet-τ; quiet-val; quiet-fin; hush-val; hush-fin; hush-drained; mv-drained)

------------------------------------------------------------------------
-- THE CURSOR SIMULATES EVERY RUN: the carrier a cursor, the invariant at
-- it, read as what the root owes past it, and the run so far.

cursor : ∀ {R} (o : PureObs [] R) → Simulation o
cursor {R} o = record
  { I   = Car
  ; T   = λ i → RT Rt (proj₁ i)
  ; i₀  = origin , origin , pending {Rg = λ _ → ⊤} (f-top ≈-refl) (tt , (tt , λ ()) , tt , ≈-refl , tt , λ _ _ → tt) , [] , P.[]
  ; t₀  = (λ { ((x , v , _) , v′) → x , v′ }) ⇄ (λ { (x , v) → (x , v , tt) , v })
  ; tau = tau
  ; val = val
  ; fin = fin
  ; dry = dry
  }
  where
    Rt : EmissionSet R
    Rt = enter (⟦ o ⟧ []ᴬ) root
    open Over Rt

    Car : Conf R → Set₁
    Car k = Σ Cur λ Cr → Σ Cur λ C → Inv Rt Cr C k × Σ (Shownᴹ R) λ rs → Path (load o) rs k

    tau : ∀ {k k′ t} (i : Car k) → Driver.step R k ≡ Driver.silent t k′
        → Σ (Car k′) λ i′ → Vis (RT Rt (proj₁ i)) ≃ Vis (RT Rt (proj₁ i′))
    tau {k} {t = t} (Cr , C , i , rs , pth) e = go (reach k pth)
      where
        go : Reach k → _
        go (driven h sim) with sim e i
        ... | Cr′ , C′ , i′ , silent q = (Cr′ , C′ , i′ , rs , pth P.▹τ (t , e)) , q
        go (within mv sim) with τ-moved (stepᴹ k) mv e
        ... | _ , eq with sim eq i
        ...   | Cr′ , C′ , i′ , silent q = (Cr′ , C′ , i′ , rs , pth P.▹τ (t , e)) , q
        go (stills eq _) = ⊥-elim (quiet-τ eq e)

    val : ∀ {k k′ t p a} (i : Car k) → Driver.step R k ≡ Driver.value t p a k′
        → Σ (Car k′) λ i′ → Lowest (RT Rt (proj₁ i)) p (out a) × Vis (Past p (RT Rt (proj₁ i))) ≃ Vis (RT Rt (proj₁ i′))
    val {k} {k′} {t} {p} {a} (Cr , C , i , rs , pth) e = go (reach k pth)
      where
        go : Reach k → Σ (Car k′) λ i′ → Lowest (RT Rt Cr) p (out a) × Vis (Past p (RT Rt Cr)) ≃ Vis (RT Rt (proj₁ i′))
        go (driven h _) = ⊥-elim (hush-val h e)
        go (stills eq _) = ⊥-elim (quiet-val eq e)
        go (within mv sim) with val-moved (stepᴹ k) mv e
        ... | rest , tr , eq with sim eq i
        ...   | Cr′ , C′ , i′ , shown v l q = (Cr′ , C′ , i′ , _ , pth P.▹ P.val e P.[]) , (v , l) , q

    fin : ∀ {k p} (i : Car k) → Driver.step R k ≡ Driver.complete p → Lowest (RT Rt (proj₁ i)) p end
    fin {k} {p} (Cr , C , i , _ , pth) e = go (reach k pth)
      where
        go : Reach k → Lowest (RT Rt Cr) p end
        go (driven h _) = ⊥-elim (hush-fin h e)
        go (stills eq _) = ⊥-elim (quiet-fin eq e)
        go (within mv sim) with fin-moved (stepᴹ k) mv e
        ... | k′ , rest , tr , eq with sim eq i
        ...   | _ , _ , _ , shown v l q = v , l

    dry : ∀ {k} (i : Car k) → Driver.step R k ≡ Driver.drained → ∀ {q e} → Vis (RT Rt (proj₁ i)) q e → ⊥
    dry {k} (Cr , C , i , _ , pth) e = go (reach k pth)
      where
        go : Reach k → ∀ {q e′} → Vis (RT Rt Cr) q e′ → ⊥
        go (driven h _)   = ⊥-elim (hush-drained h e)
        go (within mv _)  = ⊥-elim (mv-drained (stepᴹ k) mv e)
        go (stills _ sp) v = sp i (proj₁ v)

-- THE CURSOR INVARIANT WHERE A RUN HAS REACHED, past the root's
-- completion too.
inv-at : ∀ {R} (o : PureObs [] R) {rs k} → Path (load o) rs k → Σ Cur λ Cr → Σ Cur λ C → Inv (enter (⟦ o ⟧ []ᴬ) root) Cr C k
inv-at o pth = let (Cr , C , i , _) = follow (Simulation.i₀ S) pth in Cr , C , i
  where
    S = cursor o
    follow : ∀ {k₀ rs k} → Simulation.I S k₀ → Path k₀ rs k → Simulation.I S k
    follow i P.[]          = i
    follow i (P.tau e pth) = follow (proj₁ (Simulation.tau S i e)) pth
    follow i (P.val e pth) = follow (proj₁ (Simulation.val S i e)) pth
    follow (_ , _ , i , _ , pre) (P.fin pth) with rise-top _ i
    ... | Cr , C , i′ , _ = follow (Cr , C , i′ , _ , pre P.▹ P.fin P.[]) pth
