{-# OPTIONS --safe --guardedness #-}

-- AN OLD HOT'S READER CUTS THE CONNECT'S HOT ALIKE.  The reader's
-- subscription may lie in a lane of the new hot, so a source row is not
-- seen from there as another part's; its plain children are (`kid-seen`),
-- and the reader's own order against them cuts the row alike
-- (`PosPinch`).  A placed row is seen so itself (`put-seen`), unless it
-- comes no later than the subscription.
module simultaneous.ConnOld where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (T)
open import Data.Bool.Properties using (T?)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Function using (module Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos; Label; ix; sub; cascade; inside; _⊕_)
open import denotation.EmissionSet using (Unpinned)
open import denotation.Events using (Timeline)
open import denotation.Laws.Modulus using (≼-or-≻)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-inside; inside-⊑; Plain; here; inW; module InvAt)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.HotRows using (cd-tr; reader-under)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.PosPinch using (Kids; pinch; pinch-lane; lane-kids; apart-kids; pl-ahead; ahead-pl; pl-past)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TableCorr using (OkAt; nl-ev; module Rel)
open import simultaneous.TableDen using (Admits; Aligned; dlist; drow; row-free; admits-step; tab-at; w-mono; Maps)
open import simultaneous.TableEnv using (RestAt; Out; EnvR; maps; lw; lw*; shown-un)
open import simultaneous.TableFair using (LinkedOn; Live; Fair; fair; fair-wk; Cue; Seated; in-lane; hots; lanes; over; held; mkLanes; under; seat-of; lv-of; seat-wk)
open import simultaneous.HotOff using (Lone; OffHot; ReadAt; gone; itself; laned; lies; within)
open import simultaneous.TableHot using (annZs; module ConnEnv)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.TablePos using (Mode; asRow; asRead; asPut; Order; Placed; Alike; alike; cut; cut-put; Ren; ψ; π; Tab; Tab*; shownᵇ;
  _⊕ˡ_; ⊕ˡ-⊕; ⊕ˡ-++; ⊑-⊕ˡ; lane-snoc)
open import simultaneous.TakeCut using (inst-⊕)

-- A pair seen from another subscription, given what is seen there of
-- whatever its lanes read and whatever made it.
recast : ∀ {Γ} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {N p p* q q* b u u*} → Fair Ψ ρ N p p* b u u* → Order b u u* q q*
       → (∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live Ψ ρ N i h → u ≡ h ⊕ˡ (sub x ∷ ys) → u* ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ys*) → Fair Ψ ρ N q q* asRead x x*)
       → (∀ {t l r r*} → instantOf u ≡ cascade t r l → instantOf u* ≡ cascade t r* l → Fair Ψ ρ N q q* Mode.asRoot r r*)
       → Fair Ψ ρ N q q* b u u*
recast (fair _ td cl la _ _) o rf ra = fair o td cl la (λ i {h} {x} {ys} {x*} {ys*} → rf i {h} {x} {ys} {x*} {ys*}) ra

-- A plain child lies in the lanes its parent does.
kid-lane : ∀ {l} → Plain l → ∀ y {h v ys} → y ⊕ [ l ] ≡ h ⊕ˡ (sub v ∷ ys) → Σ (List Label) λ ys′ → y ≡ h ⊕ˡ (sub v ∷ ys′)
kid-lane {l} pl y {h} {v} {ys} e with lane-snoc y l {h} {v} {ys} e
kid-lane {l} pl y e | inj₂ r = r
kid-lane {l} () y e | inj₁ (_ , refl)

-- A subscription live in a scope is live in the scope's tail.
lk-tail : ∀ {Γ X} {Ψ : Maps (X ∷ Γ)} {t : ℕ → Tb.Listed X} {ρ : ℕ → All Tb.Listed Γ} {Sp q q*}
        → LinkedOn Ψ (λ N → t N ∷ ρ N) Sp q q* → LinkedOn (λ i → Ψ (there i)) ρ Sp q q*
lk-tail {t = t} {ρ} lk N = proj₁ (lk N) , (λ i → proj₁ (proj₂ (lk N)) (there i)) , seat-wk {t = t} {ρ = ρ} (proj₂ (proj₂ (lk N)))

module ConnOld {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp₀) (lk₀ : LinkedOn (maps env) ρ Sp₀ p p*) where

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open ConnFair n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀ using (LiveS; ψσ; zs; RS; ct-body-src-good)

  SrcRows : ℕ → Pos → _ → Set
  SrcRows N = Rows (hotOf (σ N))

  -- A source row's child, seen from a subscription seated in the body's
  -- scope and ordered against it.
  kid-seen : ∀ N ⦃ _ : OkAt Sp₀ N ⦄ {q q*} → Seated (Ψ′ Rs) ρ′ N q q* → ∀ {y l} → LiveS N y → Plain l
           → Order asRow (y ⊕ [ l ]) (ψσ N y ⊕ [ l ]) q q* → Fair (maps env) ρ N q q* asRow (y ⊕ [ l ]) (ψσ N y ⊕ [ l ])
  kid-seen N {q} {q*} S {y} {l} ly@(_ , r , un , nl) pl o =
    recast (subst (λ z → Fair (maps env) ρ N A0 A0* asRow (y ⊕ [ l ]) z) (⊕ˡ-++ (Rel.φ (Out.rel Rs) N y) (zs N y) [ l ])
             (proj₁ (RestAt.fair-apart RS N (ct-body-src-good N)) [ l ] (zs N y L.++ [ l ]) (src-row N r) un nl _))
      o rf (λ e e* → fair-wk (proj₂ (hots S (here refl) cue) (trans (sym (inst-⊕ y [ l ])) e) (trans (sym (inst-⊕ (ψσ N y) [ l ])) e*)))
    where
      A0  = p ⊕ [ ix 0 ]
      A0* = p* ⊕ [ ix 0 ]
      cue : Cue (Ψ′ Rs) ρ′ N (here refl) y (ψσ N y)
      cue = inj₁ (ly , refl)
      rf : ∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live (maps env) ρ N i h → y ⊕ [ l ] ≡ h ⊕ˡ (sub x ∷ ys) → ψσ N y ⊕ [ l ] ≡ ψ (maps env i N) h ⊕ˡ (sub x* ∷ ys*)
         → Fair (maps env) ρ N q q* asRead x x*
      rf i {h} {x} {ys} {x*} {ys*} lv e e* =
        let (ys₁ , e₁) = kid-lane pl y {h} {x} {ys} e
            (ws₁ , f₁) = kid-lane pl (ψσ N y) {ψ (maps env i N) h} {x*} {ys*} e*
        in fair-wk (lanes S (here refl) cue (there i) {h} {x} {ys₁} {x*} {ws₁} lv e₁ f₁)

  -- A subscription, against each plain child of a live source row: in its
  -- lane, or under neither it nor its image.
  sub-kids : ∀ N {q q*} → Seated (Ψ′ Rs) ρ′ N q q* → Alike (Ψ′ Rs (here refl) N) (SrcRows N) q q* → ∀ {y} → LiveS N y → Kids y (ψσ N y) q q*
  sub-kids N {q} {q*} S al {y} ly@(_ , r , un , nl) = go (T? (inside y q))
    where
      go : Dec (T (inside y q)) → Kids y (ψσ N y) q q*
      go (no ni)  = apart-kids {q} {q*} {y} {ψσ N y} (cut al r un nl) (λ le → ni (⊑-inside le))
      go (yes i) {l} pl =
        let (v , ys , e)        = over S (here refl) ly (inside-⊑ y q i)
            (v* , ys* , e* , _) = in-lane S (here refl) {y} {v} {ys} ly e
        in subst₂ (λ a b → Order asRow (y ⊕ [ l ]) (ψσ N y ⊕ [ l ]) a b) (sym e) (sym e*) (lane-kids y (ψσ N y) {v} {v*} {ys} {ys*} pl)

  -- A placed source row, seen from a subscription it is ahead of.
  put-seen : ∀ N ⦃ _ : OkAt Sp₀ N ⦄ {q q*} → Seated (Ψ′ Rs) ρ′ N q q* → ∀ {y e m} → SrcRows N y e → π (Ψ′ Rs (here refl) N) y m
           → Order asPut y m q q* → Fair (maps env) ρ N q q* asPut y m
  put-seen N S {y} {e} r pu@(l , (pl , _) , _ , refl) o =
    recast (proj₂ (RestAt.fair-apart RS N (ct-body-src-good N)) [] (annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l) (src-row N r) pl _)
      o (λ i {h} {x} {ys} {x*} {ys*} lv e₁ e* → fair-wk (lanes S (here refl) cue (there i) {h} {x} {ys} {x*} {ys*} lv e₁ e*))
      (λ e₁ e* → fair-wk (proj₂ (hots S (here refl) cue) e₁ e*))
    where
      cue : Cue (Ψ′ Rs) ρ′ N (here refl) y _
      cue = inj₂ ((e , r) , pu)

  module _ {X} (j : X ∈ Γ) n′ q q* (ad : Admits (lw env) q) (ad′ : Admits D′ q) {Sp} (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
    (O : Out n′ (connected j) ρ uρ ρι ρ* uρ* (maps env) Sp (lw env) (lw* env) q q*) (N : ℕ) ⦃ o : OkAt Sp N ⦄ where

    private
      R  = Out.rel O
      T₁ = TR (Tab n′ (connected j) ρ q N)

      S : Seated (Ψ′ Rs) ρ′ N q q*
      S = seat-of lk N

      ok₀ : OkAt Sp₀ N
      ok₀ = lv-of lk N (here refl)

    -- Each live source row's children, against a reader's row: as the
    -- reader's own twin has it.
    row-kids : ∀ {k e} → T₁ k e → Unpinned e → ¬ Rel.Late R N k → ∀ {y} → LiveS N y → Kids y (ψσ N y) k (Rel.φ R N k)
    row-kids x un nl {y} ly {l} pl =
      RestAt.twin (Out.rest O) N (kid-seen N ⦃ ok₀ ⦄ S ly pl (sub-kids N S (al (here refl) N) ly pl)) x un nl

    -- A source row a reader's row lies in the lane of is live: the
    -- subscription lies there too, or the row is one of the reader's
    -- world, or leads an old hot's row.
    lane-live : ∀ {k e} → T₁ k e → ∀ {y e′ v ys} → SrcRows N y e′ → k ≡ y ⊕ˡ (sub v ∷ ys) → LiveS N y
    lane-live {k} x {y} {_} {v} {ys} r eq
      with reader-under (Equivalence.to (cd-tr (3 + N) n′ j (uρ N) q) x) (sub v ∷ ys , trans eq (⊕ˡ-⊕ y (sub v ∷ ys)))
    ... | inj₁ refl                        = ⊥-elim (proj₂ (proj₁ ad′) (N , drow D′ (here refl) r)
                                               (w-mono (λ hh → N , inj₂ hh) (InvAt.world (tab-at n′ (connected j) uρ (lw env) ad N) x)) (⊑-inside (⊑-refl y)))
    ... | inj₂ (inj₁ (_ , zs′ , e₁))       = held S (here refl) {y} {_} {v} {ys} zs′ r (trans (⊕ˡ-⊕ q zs′) (trans (sym e₁) eq))
    ... | inj₂ (inj₂ (_ , _ , r′ , le))    = ⊥-elim (row-free n s uρ (lw env) (admits-step (lw env) a) N (src-row N r) j r′ le)

    -- THE READER'S ROW CUTS THE NEW HOT ALIKE.
    old-cut : ∀ {k e} → T₁ k e → T (shownᵇ e) → Alike (Ψ′ Rs (here refl) N) (SrcRows N) k (Rel.φ R N k)
    old-cut {k} {e} x sh = alike (λ r un₁ nl₁ → pinch (row-kids x un nl (_ , r , un₁ , nl₁))) put
      (λ {y} {_} {v} {ys} r eq → pinch-lane {y} {ψσ N y} {k} {Rel.φ R N k} {v} {ys} (row-kids x un nl (lane-live x {v = v} {ys} r eq)) eq)
      where
        un : Unpinned e
        un = shown-un sh
        nl : ¬ Rel.Late R N k
        nl = nl-ev (Rel.corr R N) x λ { refl → sh }
        put : ∀ {y e′ m} → SrcRows N y e′ → π (Ψ′ Rs (here refl) N) y m → Placed k (Rel.φ R N k) y m
        put {y} {_} {m} r pu with ≼-or-≻ y q
        ... | inj₁ yq = pl-past {q} {q*} {y} {m} {k} {Rel.φ R N k} (cut-put (al (here refl) N) r pu) yq (Rel.after R x) (Rel.after-φ R x un nl)
        ... | inj₂ qy = ahead-pl {y} {m} {k} {Rel.φ R N k}
                          (RestAt.twin (Out.rest O) N (put-seen N ⦃ ok₀ ⦄ S r pu (pl-ahead {q} {q*} {y} {m} (cut-put (al (here refl) N) r pu) qy)) x un nl)

    -- AND READS THE OLD HOT AS BEFORE: a row in a lane of the new hot's
    -- would have a source row lead an old hot's.
    old-off : OffHot (maps env) ρ j N q q* T₁ (Rel.φ R N) (Rel.Put R N) (Rel.Late R N) → OffHot (Ψ′ Rs) ρ′ (there j) N q q* T₁ (Rel.φ R N) (Rel.Put R N) (Rel.Late R N)
    old-off off = record
      { rows = λ x un nl → at (λ ((e , r , _) , _) → e , r) (OffHot.rows off x un nl)
      ; puts = λ x pl → at (λ (r , _) → r) (OffHot.puts off x pl) }
      where
        at : ∀ {C y m} → (∀ {h h*} → C h h* → Σ _ (Rows (lookup (ρ N) j) h)) → ReadAt (maps env) ρ N C (Lone T₁ q) q q* y m → ReadAt (Ψ′ Rs) ρ′ N C (Lone T₁ q) q q* y m
        at _  (gone ws so e e*)              = gone ws (λ {_} {_} → so) e e*
        at rw (laned {h} {h*} ws c refl e li) = laned ws c refl e (lies it (mkLanes wi))
          where
            no-src : ∀ {k e} → SrcRows N k e → ¬ k ⊑ h
            no-src r = row-free n s uρ (lw env) (admits-step (lw env) a) N (src-row N r) j (proj₂ (rw c))

            it : ∀ {X} (i : X ∈ A ∷ Γ) → Live (Ψ′ Rs) ρ′ N i h → h* ≡ ψ (Ψ′ Rs i N) h
            it (here refl) (_ , r , _) = ⊥-elim (no-src r (⊑-refl h))
            it (there i)               = itself li i

            wi : ∀ {X} (i : X ∈ A ∷ Γ) {k x ys} → Live (Ψ′ Rs) ρ′ N i k → h ≡ k ⊕ˡ (sub x ∷ ys) → Σ Pos λ x* → Σ (List Label) λ ys* → h* ≡ ψ (Ψ′ Rs i N) k ⊕ˡ (sub x* ∷ ys*)
            wi (here refl) {k} {x} {ys} (_ , r , _) e₁ = ⊥-elim (no-src r (subst (k ⊑_) (sym e₁) (⊑-⊕ˡ k (sub x ∷ ys))))
            wi (there i)   {k} {x} {ys}                = under (within li) i {k} {x} {ys}
