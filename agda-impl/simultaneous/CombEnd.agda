{-# OPTIONS --safe --guardedness #-}

-- THE COMBINED SCAN'S END (`CombEnd`): the last of its branches' ends,
-- one row of the scan's standing for the lanes' flatMap's.  Read off the
-- lanes' branch it lies under the flatMap's end's image; read off the
-- closer's, the flatMap ended reading the source's end, and it lies
-- under that end's image.  So every fact about it is the flatMap's
-- record's or the source's, one walk down (`end-walk`).
module simultaneous.CombEnd where

open import Data.Bool using (true; false; if_then_else_)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (∷-injectiveˡ)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Function using (Equivalence; mk⇔)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Events using (Timeline)
open import denotation.Position using (Pos; Label; ix; sub; last; _⊕_)
open import denotation.EmissionSet using (Unpinned; end; _≺_)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Count using (⊑?)
open import denotation.Laws.Modulus using (≺-ext; ≺-≼-≺; ≺-irrefl)
open import denotation.Laws.Worlds using (⊑-snoc; _⊑_; ⊑-refl; ⊑-trans; ⊕-identityʳ; ⊕-assoc; ⊕-cancelˡ)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact.Base using (fromT)
open import simultaneous.CombImage using (module Path)
open import simultaneous.LayerHots using (module LayerHots)
open import simultaneous.HorizonCorr using (Own)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.MergeCorr using (dec)
open import simultaneous.PosDown using (as-ext; Aside; lvl-sub*)
open import simultaneous.SrcSeen using (SrcSeen; EndSees)
open import simultaneous.TableCorr using (Side; OkAt; Rel; Corr; nl-ev)
open import simultaneous.TableDen using (Admits; Aligned; AlignedAt; alignedAt-r*; tab-at)
open import simultaneous.TableEnv using (EnvR; Out; RestAt; lw; lw*; maps)
open import simultaneous.TableFair using (BdFair; Fair; Good; good; there′; back; beyond; LinkedOn; Parts; Seated; fair-dn; fair-ext)
open import simultaneous.TableFlat using (module Flat; module TabRows; ≼-ˡ)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableLayers using (module Layers)
open import simultaneous.CombTab using (module Combs)
open import simultaneous.TablePos using (Ahead; ord-ext; ord-back; asRow; asRoot; Linked; Lvl; Order; Ren; Tab; _⊕ˡ_; ⊕-ˡ; apart-ext; cut; linked-r*; lt-up; ord-down; ≺-ˡ)
open import simultaneous.TableRows using (part-≺)
open TabRows using (endAt; endAt-E; outAt)

-- A position under another's continuation, first label read off.
head-of : ∀ y a w t b rest → ((y ⊕ (a ∷ w)) ⊕ˡ t) ⊑ (y ⊕ˡ (b ∷ rest)) → a ≡ b
head-of y a w t b rest (zs , eq) = sym (∷-injectiveˡ (⊕-cancelˡ y (b ∷ rest) ((a ∷ w) ++ t ++ zs) e))
  where
    e : y ⊕ (b ∷ rest) ≡ y ⊕ ((a ∷ w) ++ t ++ zs)
    e = trans (⊕-ˡ y (b ∷ rest)) (trans eq (trans (cong (_⊕ zs) (sym (⊕-ˡ (y ⊕ (a ∷ w)) t)))
          (trans (⊕-assoc (y ⊕ (a ∷ w)) t zs) (⊕-assoc y (a ∷ w) (t ++ zs)))))

-- Two pairs aside down a walk are aside, neither over the other above it.
as-back : ∀ {k m y y*} ys ys* → ¬ k ⊑ y → ¬ y ⊑ k → ¬ m ⊑ y* → ¬ y* ⊑ m → Aside k m (y ⊕ˡ ys) (y* ⊕ˡ ys*) → Aside k m y y*
as-back {k} {m} {y} {y*} ys ys* a b c d (o , _) =
  mk⇔ (λ h → ord-back [] ys* c d (Equivalence.to o (ord-ext [] ys a h))) (λ h → ord-back [] ys a b (Equivalence.from o (ord-ext [] ys* c h)))
  , a , b , c , d

-- A pair ahead of everything under a row is aside from the row.
as-over : ∀ {k m y y*} → ¬ k ⊑ y → (∀ l ls l* ls* → Ahead k m (y ⊕ˡ (l ∷ ls)) (y* ⊕ˡ (l* ∷ ls*))) → Aside k m y y*
as-over {k} {m} {y} {y*} na F = as-back (ix 0 ∷ []) (ix 0 ∷ []) na nb c d (o , a′ , b′ , c′ , d′)
  where
    under : ∀ {z x} zs → z ≡ x ⊕ zs → z ≡ x ⊕ˡ zs
    under {x = x} zs e = trans e (⊕-ˡ x zs)

    F₀ = F (ix 0) [] (ix 0) []
    o  = proj₁ F₀
    c′ = proj₁ (proj₂ F₀)
    d′ = proj₁ (proj₂ (proj₂ F₀))
    b′ = proj₂ (proj₂ (proj₂ F₀))

    nb : ¬ y ⊑ k
    nb ([] , e)     = na ([] , sym (trans (⊕-identityʳ k) (trans e (⊕-identityʳ y))))
    nb (l ∷ ls , e) = proj₂ (proj₂ (proj₂ (F l ls (ix 0) []))) (subst ((y ⊕ˡ (l ∷ ls)) ⊑_) (sym (under (l ∷ ls) e)) (⊑-refl (y ⊕ˡ (l ∷ ls))))

    c : ¬ m ⊑ y*
    c h = c′ (⊑-trans h ([ ix 0 ] , refl))

    d : ¬ y* ⊑ m
    d ([] , e)     = c ([] , sym (trans (⊕-identityʳ m) (trans e (⊕-identityʳ y*))))
    d (l ∷ ls , e) = proj₁ (proj₂ (proj₂ (F (ix 0) [] l ls))) (subst ((y* ⊕ˡ (l ∷ ls)) ⊑_) (sym (under (l ∷ ls) e)) (⊑-refl (y* ⊕ˡ (l ∷ ls))))

    a′ : ¬ k ⊑ (y ⊕ [ ix 0 ])
    a′ h = [ na , (λ e → b′ (subst ((y ⊕ [ ix 0 ]) ⊑_) (sym e) (⊑-refl (y ⊕ [ ix 0 ])))) ]′ (⊑-snoc y {ix 0} h)

module CombEnd {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (Pd; Src; Lanes; LanesCoh; sp*; c₁; c₃; sh-tab; pd-sub; core-side)
  open Layers n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (core-src)
  open Combs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (module CombTab)
  open LayerHots n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (CoreQ; cb-row-under)

  ----------------------------------------------------------------------
  -- The source's subscription, down the share's connect.
  srcZs : List Label
  srcZs = ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []

  fair-src : ∀ N {b u u*} → Fair (maps env) ρ N p p* b u u* → Fair (maps env) ρ N p sp* b u u*
  fair-src N = fair-dn {Ψ = maps env} {ρ = ρ} {N = N} {p = p} {p* = p*} [] srcZs

  good-src : ∀ N {w w*} → Good (maps env) ρ N p p* w w* → Good (maps env) ρ N p sp* w w*
  good-src N G = good (fair-src N (there′ G)) (fair-ext [] srcZs (back G)) (beyond G)

  module Of {Sp} (op : FlatOp) (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    module CB = CombTab op Os Ls Lc al lk
    open CB using (R; Rs; rB; Rd)
    RO = Out.rel Os
    module SR = RestAt (Out.rest Os)
    SS = core-src op Os Ls Lc al lk

    FairAt : ℕ → _
    FairAt = Fair (maps env) ρ

    Pc : ℕ → Pos → _ → Set
    Pc N = TR (Pd op N)

    Ps : ℕ → Pos → _ → Set
    Ps N = TR (Tab n s ρ p N)

    -- The path a row other than the end walks under the lanes' flatMap's
    -- image, label by label.
    hd : ℕ → Pos → Label
    hd N k = Path.hd (rB 1) (outAt (Pd op N) k)

    tl : ℕ → Pos → List Label
    tl N k = Path.rst (rB 1) (outAt (Pd op N) k)

    End : ℕ → Pos → Set
    End N k = endAt (Pd op N) k ≡ true

    byEnd : ∀ {ℓ} N k (Q : Pos → Set ℓ) → (End N k → Q (CB.φ′ N k))
          → (endAt (Pd op N) k ≡ false → Q (Rel.φ R N k ⊕ˡ CB.tail N k)) → Q (CB.φ′ N k)
    byEnd N k Q t e = go (endAt (Pd op N) k) refl
      where
        go : ∀ c → endAt (Pd op N) k ≡ c → Q (CB.φ′ N k)
        go true  eq = t eq
        go false eq = subst Q (sym (CB.φ′-re eq)) (e eq)

    -- No row of the lanes' flatMap's listing off an own row's image lies
    -- under it.
    off-row : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l e″} → TR (Pd op N) k e → Unpinned e → ¬ Rel.Late R N k → TR (CoreQ op N) l e″ → ¬ l ⊑ Rel.φ R N k → ¬ Rel.φ R N k ⊑ l
    off-row N {k} {l = l} {e″} x u nl y na (zs , eq) with Corr.row→ (Rel.corr R N) x u
    ... | inj₂ (_ , lt , _)      = nl lt
    ... | inj₁ ((_ , yφ , _) , _) = go zs eq
      where
        go : ∀ zs → l ≡ Rel.φ R N k ⊕ zs → ⊥
        go []      e = na ([] , sym (trans (⊕-identityʳ l) (trans e (⊕-identityʳ (Rel.φ R N k)))))
        go (a ∷ w) e = Side.flat (core-side op) {N} yφ (subst (λ z → TR (CoreQ op N) z e″) e y)

    ----------------------------------------------------------------------
    -- WHERE THE SCAN'S END LIES

    -- Down its last branch's reading: the lanes', or the closer's.
    t t′ : List Label
    t  = ix 1 ∷ ix 0 ∷ last ∷ []
    t′ = ix 1 ∷ last ∷ sub (rB 2) ∷ t

    c₁-Rd : c₁ ≺ Rd
    c₁-Rd = part-≺ c₃ {ix 0} {ix 1} (ix 1 ∷ []) (ix 0 ∷ ix 1 ∷ []) refl

    c₁≢Rd : ¬ sub c₁ ≡ sub Rd
    c₁≢Rd e = ≺-irrefl {c₁} (subst (c₁ ≺_) (sym (sub-inj e)) c₁-Rd)
      where
        sub-inj : ∀ {a b} → sub a ≡ sub b → a ≡ b
        sub-inj refl = refl

    ix≢sub : ∀ {a} → ¬ ix 0 ≡ sub a
    ix≢sub ()

    end-of : ∀ {N k e} → Pc N k e → End N k → Pc N k end
    end-of {N} x en = endAt-E (Pd op N) en

    end-nl : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → Pc N k e → End N k → ¬ Rel.Late R N k
    end-nl N x en = nl-ev (Rel.corr R N) (end-of {N} x en) (λ ())

    end-one : ∀ N {k k′ e e′} → Pc N k e → End N k → Pc N k′ e′ → End N k′ → k ≡ k′
    end-one N x en x′ en′ = end-uniq (tab-at n (flatMap op f s) uρ (lw env) ad N) (pd-sub {op} {N} (end-of {N} x en)) (pd-sub {op} {N} (end-of {N} x′ en′))

    -- The lanes' flatMap's elaboration ends at the end's image.
    core-end-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → Pc N k e → End N k → TR (CoreQ op N) (Rel.φ R N k) end
    core-end-at N {k} x en with Corr.row→ (Rel.corr R N) (end-of {N} x en) tt
    ... | inj₂ (() , _)
    ... | inj₁ ((_ , y , m) , _) = subst (TR (CoreQ op N) (Rel.φ R N k)) (proj₁ m tt) y

    src-nl : ∀ N ⦃ _ : OkAt Sp N ⦄ {k} → Ps N k end → ¬ Rel.Late RO N k
    src-nl N xs = nl-ev (Rel.corr RO N) xs (λ ())

    -- ONE WALK DOWN THE FLATMAP'S IMAGE OR THE SOURCE'S: what holds of
    -- both holds of the scan's end.
    end-walk : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → Pc N k e → End N k → ∀ {ℓ} (Q : Pos → Set ℓ) → Q (Rel.φ R N k ⊕ˡ (sub (rB 1) ∷ t))
             → (Ps N k end → (Rel.φ RO N k , end) ∈ Tb.rows (sh-tab N) → Rel.φ R N k ≡ Rel.φ RO N k ⊕ [ sub c₁ ] → Q (Rel.φ RO N k ⊕ˡ (sub Rd ∷ t′)))
             → Q (CB.φ′ N k)
    end-walk N {k} x en Q qa qb = subst Q (sym φe) (go (CB.Last.a-at N (core-end-at N x en)))
      where
        φe : CB.φ′ N k ≡ CB.aEnd N ⊕ˡ t
        φe = cong (λ b → if b then CB.aEnd N ⊕ˡ t else Rel.φ R N k ⊕ˡ CB.tail N k) en

        at : ∀ {es} → (es , end) ∈ Tb.rows (sh-tab N) → Rel.φ R N k ≡ es ⊕ [ sub c₁ ] → Ps N k end × es ≡ Rel.φ RO N k → Q (es ⊕ˡ (sub Rd ∷ t′))
        at ms eq (xs , refl) = qb xs ms eq

        go : _ → Q (CB.aEnd N ⊕ˡ t)
        go (inj₁ ea)                 = subst (λ a → Q (a ⊕ˡ t)) (sym ea) qa
        go (inj₂ (es , ms , eq , ea)) = subst (λ a → Q (a ⊕ˡ t)) (sym ea) (at ms eq (SrcSeen.src-end SS N (end-of {N} x en) eq))

    ----------------------------------------------------------------------
    -- THE SCAN'S END stands for the lanes' flatMap's: linked to it, cut
    -- alike, ordered against every pair seen as another part's as it is
    end-linked : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → Pc N k e → End N k → Linked k (CB.φ′ N k)
    end-linked N {k} x en = end-walk N x en (Linked k)
      (linked-r* (RestAt.linked Rs N (end-of {N} x en) tt (end-nl N x en)) (sub (rB 1) ∷ t))
      (λ xs _ _ → linked-r* (SR.linked N xs tt (src-nl N xs)) (sub Rd ∷ t′))

    end-cuts : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → Pc N k e → End N k → AlignedAt (maps env) ρ N k (CB.φ′ N k)
    end-cuts N {k} x en = end-walk N x en (AlignedAt (maps env) ρ N k)
      (alignedAt-r* {Ψ = maps env} {ρ = ρ} {N = N} {q = k} (RestAt.cuts Rs N (end-of {N} x en) tt) (sub (rB 1) ∷ t))
      (λ xs _ _ → alignedAt-r* {Ψ = maps env} {ρ = ρ} {N = N} {q = k} (SR.cuts N xs tt) (sub Rd ∷ t′))

    end-seen : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt (maps env) ρ N q q* → Lvl q q* p p* → q ≺ p
             → ∀ {k e} → Pc N k e → End N k → Lvl q q* k (CB.φ′ N k)
    end-seen N {q} {q*} al′ ct qp {k} x en = end-walk N x en (Lvl q q* k)
      (lvl-sub* (cut (RestAt.seen Rs N al′ ct qp) (end-of {N} x en) tt (end-nl N x en))
        (≺-≼-≺ {q*} {c₁} {Rel.φ R N k} (≺-≼-≺ {q*} {p*} {c₁} qp* (≼-ˡ p* (ix 0 ∷ ix 0 ∷ ix 0 ∷ ix 1 ∷ []))) (Rel.after-φ R (end-of {N} x en) tt (end-nl N x en)))
        (sub (rB 1) ∷ t))
      (λ xs _ _ → lvl-sub* (cut (SR.seen N al′ (lvl-sub* ct qp* srcZs) qp) xs tt (src-nl N xs))
        (≺-≼-≺ {q*} {sp*} {Rel.φ RO N k} (≺-≼-≺ {q*} {p*} {sp*} qp* (≼-ˡ p* srcZs)) (Rel.after-φ RO xs tt (src-nl N xs))) (sub Rd ∷ t′))
      where
        qp* : q* ≺ p*
        qp* = proj₁ ct qp

    end-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u*} → FairAt N p p* b u u* → ∀ {k e} → Pc N k e → End N k → Order b u u* k (CB.φ′ N k)
    end-twin N {b} {u} {u*} F {k} x en = end-walk N x en (Order b u u* k)
      (ord-down {b} {u} {u*} {k} {Rel.φ R N k} [] (sub (rB 1) ∷ t) (RestAt.twin Rs N F (end-of {N} x en) tt (end-nl N x en)))
      (λ xs _ _ → ord-down {b} {u} {u*} {k} {Rel.φ RO N k} [] (sub Rd ∷ t′) (SR.twin N (fair-src N F) xs tt (src-nl N xs)))

    -- The scan ends past its reading of the lanes' flatMap's end.
    end-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → Pc N k e → End N k → Rel.φ R N k ≺ CB.φ′ N k
    end-after N {k} x en = end-walk N x en (Rel.φ R N k ≺_) (≺-ˡ (Rel.φ R N k) (sub (rB 1)) t)
      (λ _ _ eq → subst (_≺ (Rel.φ RO N k ⊕ˡ (sub Rd ∷ t′))) (sym eq) (part-≺ (Rel.φ RO N k) {sub c₁} {sub Rd} [] t′ (fromT c₁-Rd)))

    ----------------------------------------------------------------------
    -- Apart from every other image and put

    -- Off every other row's image, whatever that walks down.
    end-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → Pc N k e → End N k → Pc N k′ e′ → Unpinned e′
              → ¬ Rel.Late R N k′ → ¬ k ≡ k′ → ∀ zs → ¬ CB.φ′ N k ⊑ (Rel.φ R N k′ ⊕ˡ zs) × ¬ (Rel.φ R N k′ ⊕ˡ zs) ⊑ CB.φ′ N k
    end-apart N {k} {k′} x en x′ u′ nl′ ne zs = end-walk N x en (λ v → ¬ v ⊑ (Rel.φ R N k′ ⊕ˡ zs) × ¬ (Rel.φ R N k′ ⊕ˡ zs) ⊑ v)
        (apart-ext (sub (rB 1) ∷ t) zs to fr , apart-ext zs (sub (rB 1) ∷ t) fr to)
        (λ _ ms eq → apart-ext (sub Rd ∷ t′) zs (off ms eq) (fr′ eq) , apart-ext zs (sub Rd ∷ t′) (fr′ eq) (off ms eq))
      where
        to : ¬ Rel.φ R N k ⊑ Rel.φ R N k′
        to = RestAt.apart Rs N (end-of {N} x en) x′ tt u′ (end-nl N x en) nl′ ne

        fr : ¬ Rel.φ R N k′ ⊑ Rel.φ R N k
        fr = RestAt.apart Rs N x′ (end-of {N} x en) u′ tt nl′ (end-nl N x en) (λ e → ne (sym e))

        fr′ : Rel.φ R N k ≡ Rel.φ RO N k ⊕ [ sub c₁ ] → ¬ Rel.φ R N k′ ⊑ Rel.φ RO N k
        fr′ eq h = fr (subst (Rel.φ R N k′ ⊑_) (sym eq) (⊑-trans h ([ sub c₁ ] , refl)))

        off : (Rel.φ RO N k , end) ∈ Tb.rows (sh-tab N) → Rel.φ R N k ≡ Rel.φ RO N k ⊕ [ sub c₁ ] → ¬ Rel.φ RO N k ⊑ Rel.φ R N k′
        off ms eq h with Corr.row→ (Rel.corr R N) x′ u′
        ... | inj₂ (_ , lt , _)       = nl′ lt
        ... | inj₁ ((_ , y , _) , _) = to (subst (Rel.φ R N k ⊑_) (trans eq (sym (cb-row-under op N y ms h))) (⊑-refl (Rel.φ R N k)))

    -- No earlier put of the scan's lies over its end.
    end-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → Pc N k e → CB.Put′ N k l → Pc N k′ e′ → End N k′ → k ≺ k′ → ¬ l ⊑ CB.φ′ N k′
    end-put N {k′ = k′} x (l′ , pu , refl , e″ , y) x′ en lt = end-walk N x′ en (λ v → ¬ (l′ ⊕ [ ix 0 ]) ⊑ v) (lane pa) shut
      where
        nl′ = end-nl N x′ en
        pa : ¬ l′ ⊑ Rel.φ R N k′ ⊎ l′ ≡ Rel.φ R N k′
        pa = RestAt.put-apart Rs N x pu (end-of {N} x′ en) tt nl′ lt

        lane : ¬ l′ ⊑ Rel.φ R N k′ ⊎ l′ ≡ Rel.φ R N k′ → ¬ (l′ ⊕ [ ix 0 ]) ⊑ (Rel.φ R N k′ ⊕ˡ (sub (rB 1) ∷ t))
        lane (inj₂ eq) h = ix≢sub (head-of (Rel.φ R N k′) (ix 0) [] [] (sub (rB 1)) t (subst (λ z → (z ⊕ [ ix 0 ]) ⊑ (Rel.φ R N k′ ⊕ˡ (sub (rB 1) ∷ t))) eq h))
        lane (inj₁ na)   = apart-ext (ix 0 ∷ []) (sub (rB 1) ∷ t) na (off-row N (end-of {N} x′ en) tt nl′ y na)

        shut : Ps N k′ end → (Rel.φ RO N k′ , end) ∈ Tb.rows (sh-tab N) → Rel.φ R N k′ ≡ Rel.φ RO N k′ ⊕ [ sub c₁ ] → ¬ (l′ ⊕ [ ix 0 ]) ⊑ (Rel.φ RO N k′ ⊕ˡ (sub Rd ∷ t′))
        shut _ ms eq = dec (⊑? (Rel.φ RO N k′) l′) under (λ nh → apart-ext (ix 0 ∷ []) (sub Rd ∷ t′) (over pa) nh)
          where
            over : ¬ l′ ⊑ Rel.φ R N k′ ⊎ l′ ≡ Rel.φ R N k′ → ¬ l′ ⊑ Rel.φ RO N k′
            over (inj₁ na) h = na (subst (l′ ⊑_) (sym eq) (⊑-trans h ([ sub c₁ ] , refl)))
            over (inj₂ e)  h = lt-up (≺-ext (Rel.φ RO N k′) []) (subst (_⊑ Rel.φ RO N k′) (trans e eq) h)

            under : Rel.φ RO N k′ ⊑ l′ → ¬ (l′ ⊕ [ ix 0 ]) ⊑ (Rel.φ RO N k′ ⊕ˡ (sub Rd ∷ t′))
            under h h′ = c₁≢Rd (head-of (Rel.φ RO N k′) (sub c₁) [] (ix 0 ∷ []) (sub Rd) t′
              (subst (λ z → (z ⊕ [ ix 0 ]) ⊑ (Rel.φ RO N k′ ⊕ˡ (sub Rd ∷ t′))) (cb-row-under op N y ms h) h′))

    -- And a put whose row is not live lies aside from it, as the lanes'
    -- flatMap's put from its end.
    end-put-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → Pc N k e → ¬ Own (Pc N) (Rel.Late R N) k → CB.Put′ N k l → Pc N k′ e′ → End N k′ → Aside k l k′ (CB.φ′ N k′)
    end-put-twin N {k} {k′ = k′} x nw (l′ , pu , refl , e″ , y) x′ en =
      end-walk N x′ en (Aside k (l′ ⊕ [ ix 0 ]) k′) (as-ext {k} {l′} {k′} {Rel.φ R N k′} [] (ix 0 ∷ []) [] (sub (rB 1) ∷ t) T) shut
      where
        T : Aside k l′ k′ (Rel.φ R N k′)
        T = RestAt.put-twin Rs N x nw pu (end-of {N} x′ en) tt (end-nl N x′ en)

        shut : Ps N k′ end → (Rel.φ RO N k′ , end) ∈ Tb.rows (sh-tab N) → Rel.φ R N k′ ≡ Rel.φ RO N k′ ⊕ [ sub c₁ ] → Aside k (l′ ⊕ [ ix 0 ]) k′ (Rel.φ RO N k′ ⊕ˡ (sub Rd ∷ t′))
        shut _ ms eq = as-ext {k} {l′} {k′} {Rel.φ RO N k′} [] (ix 0 ∷ []) [] (sub Rd ∷ t′)
            (as-back [] (sub c₁ ∷ []) (proj₁ (proj₂ T)) (proj₁ (proj₂ (proj₂ T))) (λ h → no (subst (l′ ⊑_) (sym eq) (⊑-trans h ([ sub c₁ ] , refl))))
              (λ h → no (subst (l′ ⊑_) (trans (cb-row-under op N y ms h) (sym eq)) (⊑-refl l′))) (subst (Aside k l′ k′) eq T))
          where
            no : ¬ l′ ⊑ Rel.φ R N k′
            no = proj₁ (proj₂ (proj₂ (proj₂ T)))

    -- The lanes' flatMap puts nothing at its end.
    end-noput : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l} → Pc N k e → End N k → ¬ Rel.Put R N k l
    end-noput N x en = SrcSeen.end-noput SS N (end-of {N} x en)

    ----------------------------------------------------------------------
    -- What subscribes under the end, and what sees it

    end-below : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e k e′} → Pc N y e → Unpinned e → ¬ Rel.Late R N y → Pc N k e′ → End N k → ¬ k ≡ y → ∀ l ls h w zs zs*
              → FairAt N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (h ∷ w)) asRow (k ⊕ˡ zs) (CB.φ′ N k ⊕ˡ zs*)
    end-below N {y} {k = k} xy un nl x en ne l ls h w zs zs* =
      end-walk N x en (λ v → FairAt N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (h ∷ w)) asRow (k ⊕ˡ zs) (v ⊕ˡ zs*))
        (proj₁ (RestAt.fair-below Rs N xy un nl l ls h w) zs (sub (rB 1) ∷ ix 1 ∷ ix 0 ∷ last ∷ zs*) (end-of {N} x en) tt (end-nl N x en) ne)
        (λ xs _ _ → SrcSeen.below-end SS N xs xy un nl ne l ls h w zs (sub Rd ∷ ix 1 ∷ last ∷ sub (rB 2) ∷ ix 1 ∷ ix 0 ∷ last ∷ zs*))

    below-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → Pc N y e → End N y → ∀ l ls l* ls*
              → Parts (maps env) ρ R N (y ⊕ˡ (l ∷ ls)) (CB.φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    below-end N {y} x en l ls l* ls* = end-walk N x en (λ v → Parts (maps env) ρ R N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y))
      (RestAt.fair-below Rs N (end-of {N} x en) tt (end-nl N x en) l ls (sub (rB 1)) (ix 1 ∷ ix 0 ∷ last ∷ l* ∷ ls*))
      (λ xs _ _ → SrcSeen.end-below SS N xs l ls (sub Rd) (ix 1 ∷ last ∷ sub (rB 2) ∷ ix 1 ∷ ix 0 ∷ last ∷ l* ∷ ls*))

    end-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Good (maps env) ρ N p p* w w* → ∀ {k e} → Pc N k e → End N k → ∀ zs zs*
             → FairAt N w w* asRow (k ⊕ˡ zs) (CB.φ′ N k ⊕ˡ zs*)
    end-fair N {w} {w*} G {k} x en zs zs* = end-walk N x en (λ v → FairAt N w w* asRow (k ⊕ˡ zs) (v ⊕ˡ zs*))
      (proj₁ (RestAt.fair-apart Rs N G) zs (sub (rB 1) ∷ ix 1 ∷ ix 0 ∷ last ∷ zs*) (end-of {N} x en) tt (end-nl N x en) tt)
      (λ xs _ _ → proj₁ (SR.fair-apart N (good-src N G)) zs (sub Rd ∷ ix 1 ∷ last ∷ sub (rB 2) ∷ ix 1 ∷ ix 0 ∷ last ∷ zs*) xs tt (src-nl N xs) tt)

    end-seat : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → Pc N y e → End N y → ∀ l ls l* ls* → Seated (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (CB.φ′ N y ⊕ˡ (l* ∷ ls*))
    end-seat N {y} x en l ls l* ls* = end-walk N x en (λ v → Seated (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)))
      (RestAt.own-seat Rs N (end-of {N} x en) tt (end-nl N x en) l ls (sub (rB 1)) (ix 1 ∷ ix 0 ∷ last ∷ l* ∷ ls*))
      (λ xs _ _ → SR.own-seat N xs tt (src-nl N xs) l ls (sub Rd) (ix 1 ∷ last ∷ sub (rB 2) ∷ ix 1 ∷ ix 0 ∷ last ∷ l* ∷ ls*))

    -- A pair every source end sees as a creator, and the flatMap's rows.
    Sees : ℕ → Pos → Pos → Set₁
    Sees N = EndSees (maps env) ρ N (Ps N) (Rel.φ RO N)

    end-bd : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → BdFair (maps env) ρ N p p* (Pc N) (Rel.φ R N) (Rel.Late R N) z z* → Sees N z z*
           → ∀ {y e} → Pc N y e → End N y → ∀ l ls l* ls* → FairAt N (y ⊕ˡ (l ∷ ls)) (CB.φ′ N y ⊕ˡ (l* ∷ ls*)) asRoot z z*
    end-bd N {z} {z*} bf sees {y} x en l ls l* ls* = end-walk N x en (λ v → FairAt N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) asRoot z z*)
      (BdFair.below bf (_ , end-of {N} x en , tt , end-nl N x en) l ls (sub (rB 1)) (ix 1 ∷ ix 0 ∷ last ∷ l* ∷ ls*))
      (λ xs _ _ → sees xs l ls (sub Rd) (ix 1 ∷ last ∷ sub (rB 2) ∷ ix 1 ∷ ix 0 ∷ last ∷ l* ∷ ls*))

    bcorr = λ N ⦃ ok : OkAt Sp N ⦄ → SrcSeen.bcorr-end SS N ⦃ ok ⦄
