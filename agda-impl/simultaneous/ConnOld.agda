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
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos; Label; ix; sub; cascade; inside; _⊕_)
open import denotation.EmissionSet using (Unpinned)
open import denotation.Events using (Timeline)
open import denotation.Laws.Modulus using (≼-or-≻)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-inside; inside-⊑; Plain; here; inW; module InvAt)
open import quickcheck.Tabled using (Table; proper)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.PosPinch using (Kids; pinch; pinch-lane; lane-kids; apart-kids; pl-ahead; ahead-pl; pl-past)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TableCorr using (nl-ev; module Rel)
open import simultaneous.TableDen using (Admits; Aligned; dlist; drow; row-free; admits-step; tab-at; under-w; Maps)
open import denotation.Laws.Ticks using (w-mono)
open import simultaneous.TableEnv using (RestAt; Out; EnvR; maps; lw; lw*; shown-un)
open import simultaneous.TableFair using (LinkedOn; Live; Fair; fair; fair-wk; Cue; Seated; in-lane; hots; lanes; over; held; mkLanes; under; seat-of; seat-wk)
open import simultaneous.HotOff using (Lone; OffHot; ReadAt; gone; itself; laned; lies; within)
open import simultaneous.TableHot using (annZs; module ConnEnv)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Mode; asRow; asRead; asPut; Order; Placed; Alike; alike; cut; cut-put; Ren; ψ; π; Tab*; shownᵇ; _⊕ˡ_; ⊕ˡ-⊕; ⊕ˡ-++; ⊑-⊕ˡ; lane-snoc)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.Budget using (Tab)

-- A pair seen from another subscription, given what is seen there of
-- whatever its lanes read and whatever made it.
recast : ∀ {Γ} {Ψ : Maps Γ} {ρ : All Table Γ} {p p* q q* b u u*} → Fair Ψ ρ p p* b u u* → Order b u u* q q*
       → (∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live Ψ ρ i h → u ≡ h ⊕ˡ (sub x ∷ ys) → u* ≡ ψ (Ψ i) h ⊕ˡ (sub x* ∷ ys*) → Fair Ψ ρ q q* asRead x x*)
       → (∀ {t l r r*} → instantOf u ≡ cascade t r l → instantOf u* ≡ cascade t r* l → Fair Ψ ρ q q* Mode.asRoot r r*)
       → Fair Ψ ρ q q* b u u*
recast (fair _ td cl la _ _) o rf ra = fair o td cl la (λ i {h} {x} {ys} {x*} {ys*} → rf i {h} {x} {ys} {x*} {ys*}) ra

-- A plain child lies in the lanes its parent does.
kid-lane : ∀ {l} → Plain l → ∀ y {h v ys} → y ⊕ [ l ] ≡ h ⊕ˡ (sub v ∷ ys) → Σ (List Label) λ ys′ → y ≡ h ⊕ˡ (sub v ∷ ys′)
kid-lane {l} pl y {h} {v} {ys} e with lane-snoc y l {h} {v} {ys} e
kid-lane {l} pl y e | inj₂ r = r
kid-lane {l} () y e | inj₁ (_ , refl)

-- A subscription live in a scope is live in the scope's tail.
lk-tail : ∀ {Γ X} {Ψ : Maps (X ∷ Γ)} {t : Table X} {ρ : All Table Γ} {q q*}
        → LinkedOn Ψ (t ∷ ρ) q q* → LinkedOn (λ i → Ψ (there i)) ρ q q*
lk-tail {t = t} {ρ} lk = proj₁ lk , seat-wk {t = t} {ρ = ρ} (proj₂ lk)

module ConnOld {Γ A} n (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  (Rs : ConnEnv.Src n s ρ ρι ρ* env p p* a a*) (lk₀ : LinkedOn (maps env) ρ p p*) where

  open ConnEnv n s ρ ρι ρ* env p p* a a*
  open ConnFair n s ρ ρι ρ* env p p* a a* Rs lk₀ using (LiveS; ψσ; zs; RS; ct-body-src-good)

  SrcRows : Pos → _ → Set
  SrcRows = TR (proper σ)

  -- A source row's child, seen from a subscription seated in the body's
  -- scope and ordered against it.
  kid-seen : ∀ {q q*} → Seated (Ψ′ Rs) ρ′ q q* → ∀ {y l} → LiveS y → Plain l
           → Order asRow (y ⊕ [ l ]) (ψσ y ⊕ [ l ]) q q* → Fair (maps env) ρ q q* asRow (y ⊕ [ l ]) (ψσ y ⊕ [ l ])
  kid-seen {q} {q*} S {y} {l} ly@(_ , r , un , nl) pl o =
    recast (subst (λ z → Fair (maps env) ρ A0 A0* asRow (y ⊕ [ l ]) z) (⊕ˡ-++ (Rel.φ (Out.rel Rs) y) (zs y) [ l ])
             (proj₁ (RestAt.fair-apart RS ct-body-src-good) [ l ] (zs y L.++ [ l ]) (src-row r) un nl _))
      o rf (λ e e* → fair-wk (proj₂ (hots S (here refl) cue) (trans (sym (inst-⊕ y [ l ])) e) (trans (sym (inst-⊕ (ψσ y) [ l ])) e*)))
    where
      A0  = p ⊕ [ ix 0 ]
      A0* = p* ⊕ [ ix 0 ]
      cue : Cue (Ψ′ Rs) ρ′ (here refl) y (ψσ y)
      cue = inj₁ (ly , refl)
      rf : ∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live (maps env) ρ i h → y ⊕ [ l ] ≡ h ⊕ˡ (sub x ∷ ys) → ψσ y ⊕ [ l ] ≡ ψ (maps env i) h ⊕ˡ (sub x* ∷ ys*)
         → Fair (maps env) ρ q q* asRead x x*
      rf i {h} {x} {ys} {x*} {ys*} lv e e* =
        let (ys₁ , e₁) = kid-lane pl y {h} {x} {ys} e
            (ws₁ , f₁) = kid-lane pl (ψσ y) {ψ (maps env i) h} {x*} {ys*} e*
        in fair-wk (lanes S (here refl) cue (there i) {h} {x} {ys₁} {x*} {ws₁} lv e₁ f₁)

  -- A subscription, against each plain child of a live source row: in its
  -- lane, or under neither it nor its image.
  sub-kids : ∀ {q q*} → Seated (Ψ′ Rs) ρ′ q q* → Alike (Ψ′ Rs (here refl)) SrcRows q q* → ∀ {y} → LiveS y → Kids y (ψσ y) q q*
  sub-kids {q} {q*} S al {y} ly@(_ , r , un , nl) = go (T? (inside y q))
    where
      go : Dec (T (inside y q)) → Kids y (ψσ y) q q*
      go (no ni)  = apart-kids {q} {q*} {y} {ψσ y} (cut al r un nl) (λ le → ni (⊑-inside le))
      go (yes i) {l} pl =
        let (v , ys , e)        = over S (here refl) ly (inside-⊑ y q i)
            (v* , ys* , e* , _) = in-lane S (here refl) {y} {v} {ys} ly e
        in subst₂ (λ a b → Order asRow (y ⊕ [ l ]) (ψσ y ⊕ [ l ]) a b) (sym e) (sym e*) (lane-kids y (ψσ y) {v} {v*} {ys} {ys*} pl)

  -- A placed source row, seen from a subscription it is ahead of.
  put-seen : ∀ {q q*} → Seated (Ψ′ Rs) ρ′ q q* → ∀ {y e m} → SrcRows y e → π (Ψ′ Rs (here refl)) y m
           → Order asPut y m q q* → Fair (maps env) ρ q q* asPut y m
  put-seen S {y} {e} r pu@(l , (pl , _) , _ , refl) o =
    recast (proj₂ (RestAt.fair-apart RS ct-body-src-good) [] (annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) p* l) (src-row r) pl _)
      o (λ i {h} {x} {ys} {x*} {ys*} lv e₁ e* → fair-wk (lanes S (here refl) cue (there i) {h} {x} {ys} {x*} {ys*} lv e₁ e*))
      (λ e₁ e* → fair-wk (proj₂ (hots S (here refl) cue) e₁ e*))
    where
      cue : Cue (Ψ′ Rs) ρ′ (here refl) y _
      cue = inj₂ ((e , r) , pu)

  module _ {X} (j : X ∈ Γ) n′ q q* (ad : Admits (lw env) q) (ad′ : Admits D′ q) (al : Aligned (Ψ′ Rs) ρ′ q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ q q*)
    (O : Out n′ (connected j) ρ ρι ρ* (maps env) (lw env) (lw* env) q q*) where

    private
      R  = Out.rel O
      T₁ = TR (Tab n′ (connected j) ρ q)

      S : Seated (Ψ′ Rs) ρ′ q q*
      S = seat-of lk

    -- Each live source row's children, against a reader's row: as the
    -- reader's own twin has it.
    row-kids : ∀ {k e} → T₁ k e → Unpinned e → ¬ Rel.Late R k → ∀ {y} → LiveS y → Kids y (ψσ y) k (Rel.φ R k)
    row-kids x un nl {y} ly {l} pl =
      RestAt.twin (Out.rest O) (kid-seen S ly pl (sub-kids S (al (here refl)) ly pl)) x un nl

    -- A source row a reader's row lies in the lane of is live: the
    -- subscription lies there too, or the row is one of the reader's
    -- world, or leads an old hot's row.
    lane-live : ∀ {k e} → T₁ k e → ∀ {y e′ v ys} → SrcRows y e′ → k ≡ y ⊕ˡ (sub v ∷ ys) → LiveS y
    lane-live {k} x {y} {_} {v} {ys} r eq with under-w (inW (InvAt.world (tab-at n′ (connected j) (lw env) ad) x)) (sub v ∷ ys , trans eq (⊕ˡ-⊕ y (sub v ∷ ys)))
    ... | inj₁ (zs′ , e₁)                   = held S (here refl) {y} {_} {v} {ys} zs′ r (trans (⊕ˡ-⊕ q zs′) (trans (sym e₁) eq))
    ... | inj₂ (inj₂ (_ , _ , hh , le , _)) = let (_ , i , _ , r′) = dlist (lw env) hh in ⊥-elim (row-free n s (lw env) (admits-step (lw env) a) (src-row r) i r′ le)
    ... | inj₂ (inj₁ here)                  = held S (here refl) {y} {_} {v} {ys} (sub v ∷ ys) r refl
    ... | inj₂ (inj₁ (inW w))               = ⊥-elim (proj₂ (proj₁ ad′) (drow D′ (here refl) r) (w-mono inj₂ w) (⊑-inside (⊑-refl y)))

    -- THE READER'S ROW CUTS THE NEW HOT ALIKE.
    old-cut : ∀ {k e} → T₁ k e → T (shownᵇ e) → Alike (Ψ′ Rs (here refl)) SrcRows k (Rel.φ R k)
    old-cut {k} {e} x sh = alike (λ r un₁ nl₁ → pinch (row-kids x un nl (_ , r , un₁ , nl₁))) put
      (λ {y} {_} {v} {ys} r eq → pinch-lane {y} {ψσ y} {k} {Rel.φ R k} {v} {ys} (row-kids x un nl (lane-live x {v = v} {ys} r eq)) eq)
      where
        un : Unpinned e
        un = shown-un sh
        nl : ¬ Rel.Late R k
        nl = nl-ev (Rel.corr R) x λ { refl → sh }
        put : ∀ {y e′ m} → SrcRows y e′ → π (Ψ′ Rs (here refl)) y m → Placed k (Rel.φ R k) y m
        put {y} {_} {m} r pu with ≼-or-≻ y q
        ... | inj₁ yq = pl-past {q} {q*} {y} {m} {k} {Rel.φ R k} (cut-put (al (here refl)) r pu) yq (Rel.after R x) (Rel.after-φ R x un nl)
        ... | inj₂ qy = ahead-pl {y} {m} {k} {Rel.φ R k}
                          (RestAt.twin (Out.rest O) (put-seen S r pu (pl-ahead {q} {q*} {y} {m} (cut-put (al (here refl)) r pu) qy)) x un nl)

    -- AND READS THE OLD HOT AS BEFORE: a row in a lane of the new hot's
    -- would have a source row lead an old hot's.
    old-off : OffHot (maps env) ρ j q q* T₁ (Rel.φ R) (Rel.Put R) (Rel.Late R) → OffHot (Ψ′ Rs) ρ′ (there j) q q* T₁ (Rel.φ R) (Rel.Put R) (Rel.Late R)
    old-off off = record
      { rows = λ x un nl → at (λ ((e , r , _) , _) → e , r) (OffHot.rows off x un nl)
      ; puts = λ x pl → at (λ (r , _) → r) (OffHot.puts off x pl) }
      where
        at : ∀ {C y m} → (∀ {h h*} → C h h* → Σ _ (TR (lookup ρ j) h)) → ReadAt (maps env) ρ C (Lone T₁ q) q q* y m → ReadAt (Ψ′ Rs) ρ′ C (Lone T₁ q) q q* y m
        at _  (gone ws so e e*)              = gone ws (λ {_} {_} → so) e e*
        at rw (laned {h} {h*} ws c refl e li) = laned ws c refl e (lies it (mkLanes wi))
          where
            no-src : ∀ {k e} → SrcRows k e → ¬ k ⊑ h
            no-src r = row-free n s (lw env) (admits-step (lw env) a) (src-row r) j (proj₂ (rw c))

            it : ∀ {X} (i : X ∈ A ∷ Γ) → Live (Ψ′ Rs) ρ′ i h → h* ≡ ψ (Ψ′ Rs i) h
            it (here refl) (_ , r , _) = ⊥-elim (no-src r (⊑-refl h))
            it (there i)               = itself li i

            wi : ∀ {X} (i : X ∈ A ∷ Γ) {k x ys} → Live (Ψ′ Rs) ρ′ i k → h ≡ k ⊕ˡ (sub x ∷ ys) → Σ Pos λ x* → Σ (List Label) λ ys* → h* ≡ ψ (Ψ′ Rs i) k ⊕ˡ (sub x* ∷ ys*)
            wi (here refl) {k} {x} {ys} (_ , r , _) e₁ = ⊥-elim (no-src r (subst (k ⊑_) (sym e₁) (⊑-⊕ˡ k (sub x ∷ ys))))
            wi (there i)   {k} {x} {ys}                = under (within li) i {k} {x} {ys}
