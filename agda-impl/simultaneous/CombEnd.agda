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
open import quickcheck.Tabled using (Table)
open import quickcheck.Tabled.Exact.Base using (fromT)
open import simultaneous.CombImage using (module Path)
open import simultaneous.LayerHots using (module LayerHots)
open import simultaneous.OwnRows using (Own)
open import simultaneous.MergeCorr using (dec)
open import simultaneous.PosDown using (as-ext; Aside; lvl-sub*)
open import simultaneous.SrcSeen using (SrcSeen)
open import simultaneous.TableCorr using (Side; Rel; Corr; nl-ev)
open import simultaneous.TableDen using (Admits; Aligned; aligned-r*; tab-at)
open import simultaneous.TableEnv using (EnvR; Out; RestAt; lw; lw*; maps)
open import simultaneous.TableFair using (Fair; Good; good; there′; back; beyond; LinkedOn; Parts; Seated; fair-dn; fair-ext)
open import simultaneous.TableFlat using (module Flat; module TabRows; ≼-ˡ)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableLayers using (module Layers)
open import simultaneous.CombTab using (module Combs)
open import simultaneous.TablePos using (Ahead; ord-ext; ord-back; asRow; Linked; Lvl; Order; Ren; _⊕ˡ_; ⊕-ˡ; apart-ext; cut; linked-r*; lt-up; ord-down; ≺-ˡ)
open import simultaneous.TableRows using (part-≺)
open import simultaneous.Budget using (Tab)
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
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad* using (Pd; Src; Lanes; sp*; c₁; c₃; sh-tab; pd-sub; core-side)
  open Layers n f s ρ ρι ρ* env p p* ad ad* using (core-src)
  open Combs n f s ρ ρι ρ* env p p* ad ad* using (module CombTab)
  open LayerHots n f s ρ ρι ρ* env p p* ad ad* using (CoreQ; cb-row-under)

  ----------------------------------------------------------------------
  -- The source's subscription, down the share's connect.
  srcZs : List Label
  srcZs = ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []

  fair-src : ∀ {b u u*} → Fair (maps env) ρ p p* b u u* → Fair (maps env) ρ p sp* b u u*
  fair-src = fair-dn {Ψ = maps env} {ρ = ρ} {p = p} {p* = p*} [] srcZs

  good-src : ∀ {w w*} → Good (maps env) ρ p p* w w* → Good (maps env) ρ p sp* w w*
  good-src G = good (fair-src (there′ G)) (fair-ext [] srcZs (back G)) (beyond G)

  module Of (op : FlatOp) (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    module CB = CombTab op Os Ls al lk
    open CB using (R; Rs; rB; Rd)
    RO = Out.rel Os
    module SR = RestAt (Out.rest Os)
    SS = core-src op Os Ls al lk

    FairAt : _
    FairAt = Fair (maps env) ρ

    Pc : Pos → _ → Set
    Pc = TR (Pd op)

    Ps : Pos → _ → Set
    Ps = TR (Tab n s ρ p)

    -- The path a row other than the end walks under the lanes' flatMap's
    -- image, label by label.
    hd : Pos → Label
    hd k = Path.hd (rB 1) (outAt (Pd op) k)

    tl : Pos → List Label
    tl k = Path.rst (rB 1) (outAt (Pd op) k)

    End : Pos → Set
    End k = endAt (Pd op) k ≡ true

    byEnd : ∀ {ℓ} k (Q : Pos → Set ℓ) → (End k → Q (CB.φ′ k))
          → (endAt (Pd op) k ≡ false → Q (Rel.φ R k ⊕ˡ CB.tail k)) → Q (CB.φ′ k)
    byEnd k Q t e = go (endAt (Pd op) k) refl
      where
        go : ∀ c → endAt (Pd op) k ≡ c → Q (CB.φ′ k)
        go true  eq = t eq
        go false eq = subst Q (sym (CB.φ′-re eq)) (e eq)

    -- No row of the lanes' flatMap's listing off an own row's image lies
    -- under it.
    off-row : ∀ {k e l e″} → TR (Pd op) k e → Unpinned e → ¬ Rel.Late R k → TR (CoreQ op) l e″ → ¬ l ⊑ Rel.φ R k → ¬ Rel.φ R k ⊑ l
    off-row {k} {l = l} {e″} x u nl y na (zs , eq) with Corr.row→ (Rel.corr R) x u
    ... | inj₂ (_ , lt , _)      = nl lt
    ... | inj₁ ((_ , yφ , _) , _) = go zs eq
      where
        go : ∀ zs → l ≡ Rel.φ R k ⊕ zs → ⊥
        go []      e = na ([] , sym (trans (⊕-identityʳ l) (trans e (⊕-identityʳ (Rel.φ R k)))))
        go (a ∷ w) e = Side.flat (core-side op) yφ (subst (λ z → TR (CoreQ op) z e″) e y)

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

    end-of : ∀ {k e} → Pc k e → End k → Pc k end
    end-of x en = endAt-E (Pd op) en

    end-nl : ∀ {k e} → Pc k e → End k → ¬ Rel.Late R k
    end-nl x en = nl-ev (Rel.corr R) (end-of x en) (λ ())

    end-one : ∀ {k k′ e e′} → Pc k e → End k → Pc k′ e′ → End k′ → k ≡ k′
    end-one x en x′ en′ = end-uniq (tab-at n (flatMap op f s) (lw env) ad) (pd-sub {op} (end-of x en)) (pd-sub {op} (end-of x′ en′))

    -- The lanes' flatMap's elaboration ends at the end's image.
    core-end-at : ∀ {k e} → Pc k e → End k → TR (CoreQ op) (Rel.φ R k) end
    core-end-at {k} x en with Corr.row→ (Rel.corr R) (end-of x en) tt
    ... | inj₂ (() , _)
    ... | inj₁ ((_ , y , m) , _) = subst (TR (CoreQ op) (Rel.φ R k)) (proj₁ m tt) y

    src-nl : ∀ {k} → Ps k end → ¬ Rel.Late RO k
    src-nl xs = nl-ev (Rel.corr RO) xs (λ ())

    -- ONE WALK DOWN THE FLATMAP'S IMAGE OR THE SOURCE'S: what holds of
    -- both holds of the scan's end.
    end-walk : ∀ {k e} → Pc k e → End k → ∀ {ℓ} (Q : Pos → Set ℓ) → Q (Rel.φ R k ⊕ˡ (sub (rB 1) ∷ t))
             → (Ps k end → (Rel.φ RO k , end) ∈ sh-tab → Rel.φ R k ≡ Rel.φ RO k ⊕ [ sub c₁ ] → Q (Rel.φ RO k ⊕ˡ (sub Rd ∷ t′)))
             → Q (CB.φ′ k)
    end-walk {k} x en Q qa qb = subst Q (sym φe) (go (CB.Last.a-at (core-end-at x en)))
      where
        φe : CB.φ′ k ≡ CB.aEnd ⊕ˡ t
        φe = cong (λ b → if b then CB.aEnd ⊕ˡ t else Rel.φ R k ⊕ˡ CB.tail k) en

        at : ∀ {es} → (es , end) ∈ sh-tab → Rel.φ R k ≡ es ⊕ [ sub c₁ ] → Ps k end × es ≡ Rel.φ RO k → Q (es ⊕ˡ (sub Rd ∷ t′))
        at ms eq (xs , refl) = qb xs ms eq

        go : _ → Q (CB.aEnd ⊕ˡ t)
        go (inj₁ ea)                 = subst (λ a → Q (a ⊕ˡ t)) (sym ea) qa
        go (inj₂ (es , ms , eq , ea)) = subst (λ a → Q (a ⊕ˡ t)) (sym ea) (at ms eq (SrcSeen.src-end SS (end-of x en) eq))

    ----------------------------------------------------------------------
    -- THE SCAN'S END stands for the lanes' flatMap's: linked to it, cut
    -- alike, ordered against every pair seen as another part's as it is
    end-linked : ∀ {k e} → Pc k e → End k → Linked k (CB.φ′ k)
    end-linked {k} x en = end-walk x en (Linked k)
      (linked-r* (RestAt.linked Rs (end-of x en) tt (end-nl x en)) (sub (rB 1) ∷ t))
      (λ xs _ _ → linked-r* (SR.linked xs tt (src-nl xs)) (sub Rd ∷ t′))

    end-cuts : ∀ {k e} → Pc k e → End k → Aligned (maps env) ρ k (CB.φ′ k)
    end-cuts {k} x en = end-walk x en (Aligned (maps env) ρ k)
      (aligned-r* {Ψ = maps env} {ρ = ρ} {q = k} (RestAt.cuts Rs (end-of x en) tt) (sub (rB 1) ∷ t))
      (λ xs _ _ → aligned-r* {Ψ = maps env} {ρ = ρ} {q = k} (SR.cuts xs tt) (sub Rd ∷ t′))

    end-seen : ∀ {q q*} → Aligned (maps env) ρ q q* → Lvl q q* p p* → q ≺ p
             → ∀ {k e} → Pc k e → End k → Lvl q q* k (CB.φ′ k)
    end-seen {q} {q*} al′ ct qp {k} x en = end-walk x en (Lvl q q* k)
      (lvl-sub* (cut (RestAt.seen Rs al′ ct qp) (end-of x en) tt (end-nl x en))
        (≺-≼-≺ {q*} {c₁} {Rel.φ R k} (≺-≼-≺ {q*} {p*} {c₁} qp* (≼-ˡ p* (ix 0 ∷ ix 0 ∷ ix 0 ∷ ix 1 ∷ []))) (Rel.after-φ R (end-of x en) tt (end-nl x en)))
        (sub (rB 1) ∷ t))
      (λ xs _ _ → lvl-sub* (cut (SR.seen al′ (lvl-sub* ct qp* srcZs) qp) xs tt (src-nl xs))
        (≺-≼-≺ {q*} {sp*} {Rel.φ RO k} (≺-≼-≺ {q*} {p*} {sp*} qp* (≼-ˡ p* srcZs)) (Rel.after-φ RO xs tt (src-nl xs))) (sub Rd ∷ t′))
      where
        qp* : q* ≺ p*
        qp* = proj₁ ct qp

    end-twin : ∀ {b u u*} → FairAt p p* b u u* → ∀ {k e} → Pc k e → End k → Order b u u* k (CB.φ′ k)
    end-twin {b} {u} {u*} F {k} x en = end-walk x en (Order b u u* k)
      (ord-down {b} {u} {u*} {k} {Rel.φ R k} [] (sub (rB 1) ∷ t) (RestAt.twin Rs F (end-of x en) tt (end-nl x en)))
      (λ xs _ _ → ord-down {b} {u} {u*} {k} {Rel.φ RO k} [] (sub Rd ∷ t′) (SR.twin (fair-src F) xs tt (src-nl xs)))

    -- The scan ends past its reading of the lanes' flatMap's end.
    end-after : ∀ {k e} → Pc k e → End k → Rel.φ R k ≺ CB.φ′ k
    end-after {k} x en = end-walk x en (Rel.φ R k ≺_) (≺-ˡ (Rel.φ R k) (sub (rB 1)) t)
      (λ _ _ eq → subst (_≺ (Rel.φ RO k ⊕ˡ (sub Rd ∷ t′))) (sym eq) (part-≺ (Rel.φ RO k) {sub c₁} {sub Rd} [] t′ (fromT c₁-Rd)))

    ----------------------------------------------------------------------
    -- Apart from every other image and put

    -- Off every other row's image, whatever that walks down.
    end-apart : ∀ {k k′ e e′} → Pc k e → End k → Pc k′ e′ → Unpinned e′
              → ¬ Rel.Late R k′ → ¬ k ≡ k′ → ∀ zs → ¬ CB.φ′ k ⊑ (Rel.φ R k′ ⊕ˡ zs) × ¬ (Rel.φ R k′ ⊕ˡ zs) ⊑ CB.φ′ k
    end-apart {k} {k′} x en x′ u′ nl′ ne zs = end-walk x en (λ v → ¬ v ⊑ (Rel.φ R k′ ⊕ˡ zs) × ¬ (Rel.φ R k′ ⊕ˡ zs) ⊑ v)
        (apart-ext (sub (rB 1) ∷ t) zs to fr , apart-ext zs (sub (rB 1) ∷ t) fr to)
        (λ _ ms eq → apart-ext (sub Rd ∷ t′) zs (off ms eq) (fr′ eq) , apart-ext zs (sub Rd ∷ t′) (fr′ eq) (off ms eq))
      where
        to : ¬ Rel.φ R k ⊑ Rel.φ R k′
        to = RestAt.apart Rs (end-of x en) x′ tt u′ (end-nl x en) nl′ ne

        fr : ¬ Rel.φ R k′ ⊑ Rel.φ R k
        fr = RestAt.apart Rs x′ (end-of x en) u′ tt nl′ (end-nl x en) (λ e → ne (sym e))

        fr′ : Rel.φ R k ≡ Rel.φ RO k ⊕ [ sub c₁ ] → ¬ Rel.φ R k′ ⊑ Rel.φ RO k
        fr′ eq h = fr (subst (Rel.φ R k′ ⊑_) (sym eq) (⊑-trans h ([ sub c₁ ] , refl)))

        off : (Rel.φ RO k , end) ∈ sh-tab → Rel.φ R k ≡ Rel.φ RO k ⊕ [ sub c₁ ] → ¬ Rel.φ RO k ⊑ Rel.φ R k′
        off ms eq h with Corr.row→ (Rel.corr R) x′ u′
        ... | inj₂ (_ , lt , _)       = nl′ lt
        ... | inj₁ ((_ , y , _) , _) = to (subst (Rel.φ R k ⊑_) (trans eq (sym (cb-row-under op y ms h))) (⊑-refl (Rel.φ R k)))

    -- No earlier put of the scan's lies over its end.
    end-put : ∀ {k e l k′ e′} → Pc k e → CB.Put′ k l → Pc k′ e′ → End k′ → k ≺ k′ → ¬ l ⊑ CB.φ′ k′
    end-put {k′ = k′} x (l′ , pu , refl , e″ , y) x′ en lt = end-walk x′ en (λ v → ¬ (l′ ⊕ [ ix 0 ]) ⊑ v) (lane pa) shut
      where
        nl′ = end-nl x′ en
        pa : ¬ l′ ⊑ Rel.φ R k′ ⊎ l′ ≡ Rel.φ R k′
        pa = RestAt.put-apart Rs x pu (end-of x′ en) tt nl′ lt

        lane : ¬ l′ ⊑ Rel.φ R k′ ⊎ l′ ≡ Rel.φ R k′ → ¬ (l′ ⊕ [ ix 0 ]) ⊑ (Rel.φ R k′ ⊕ˡ (sub (rB 1) ∷ t))
        lane (inj₂ eq) h = ix≢sub (head-of (Rel.φ R k′) (ix 0) [] [] (sub (rB 1)) t (subst (λ z → (z ⊕ [ ix 0 ]) ⊑ (Rel.φ R k′ ⊕ˡ (sub (rB 1) ∷ t))) eq h))
        lane (inj₁ na)   = apart-ext (ix 0 ∷ []) (sub (rB 1) ∷ t) na (off-row (end-of x′ en) tt nl′ y na)

        shut : Ps k′ end → (Rel.φ RO k′ , end) ∈ sh-tab → Rel.φ R k′ ≡ Rel.φ RO k′ ⊕ [ sub c₁ ] → ¬ (l′ ⊕ [ ix 0 ]) ⊑ (Rel.φ RO k′ ⊕ˡ (sub Rd ∷ t′))
        shut _ ms eq = dec (⊑? (Rel.φ RO k′) l′) under (λ nh → apart-ext (ix 0 ∷ []) (sub Rd ∷ t′) (over pa) nh)
          where
            over : ¬ l′ ⊑ Rel.φ R k′ ⊎ l′ ≡ Rel.φ R k′ → ¬ l′ ⊑ Rel.φ RO k′
            over (inj₁ na) h = na (subst (l′ ⊑_) (sym eq) (⊑-trans h ([ sub c₁ ] , refl)))
            over (inj₂ e)  h = lt-up (≺-ext (Rel.φ RO k′) []) (subst (_⊑ Rel.φ RO k′) (trans e eq) h)

            under : Rel.φ RO k′ ⊑ l′ → ¬ (l′ ⊕ [ ix 0 ]) ⊑ (Rel.φ RO k′ ⊕ˡ (sub Rd ∷ t′))
            under h h′ = c₁≢Rd (head-of (Rel.φ RO k′) (sub c₁) [] (ix 0 ∷ []) (sub Rd) t′
              (subst (λ z → (z ⊕ [ ix 0 ]) ⊑ (Rel.φ RO k′ ⊕ˡ (sub Rd ∷ t′))) (cb-row-under op y ms h) h′))

    -- And a put whose row is not live lies aside from it, as the lanes'
    -- flatMap's put from its end.
    end-put-twin : ∀ {k e l k′ e′} → Pc k e → ¬ Own Pc (Rel.Late R) k → CB.Put′ k l → Pc k′ e′ → End k′ → Aside k l k′ (CB.φ′ k′)
    end-put-twin {k} {k′ = k′} x nw (l′ , pu , refl , e″ , y) x′ en =
      end-walk x′ en (Aside k (l′ ⊕ [ ix 0 ]) k′) (as-ext {k} {l′} {k′} {Rel.φ R k′} [] (ix 0 ∷ []) [] (sub (rB 1) ∷ t) T) shut
      where
        T : Aside k l′ k′ (Rel.φ R k′)
        T = RestAt.put-twin Rs x nw pu (end-of x′ en) tt (end-nl x′ en)

        shut : Ps k′ end → (Rel.φ RO k′ , end) ∈ sh-tab → Rel.φ R k′ ≡ Rel.φ RO k′ ⊕ [ sub c₁ ] → Aside k (l′ ⊕ [ ix 0 ]) k′ (Rel.φ RO k′ ⊕ˡ (sub Rd ∷ t′))
        shut _ ms eq = as-ext {k} {l′} {k′} {Rel.φ RO k′} [] (ix 0 ∷ []) [] (sub Rd ∷ t′)
            (as-back [] (sub c₁ ∷ []) (proj₁ (proj₂ T)) (proj₁ (proj₂ (proj₂ T))) (λ h → no (subst (l′ ⊑_) (sym eq) (⊑-trans h ([ sub c₁ ] , refl))))
              (λ h → no (subst (l′ ⊑_) (trans (cb-row-under op y ms h) (sym eq)) (⊑-refl l′))) (subst (Aside k l′ k′) eq T))
          where
            no : ¬ l′ ⊑ Rel.φ R k′
            no = proj₁ (proj₂ (proj₂ (proj₂ T)))

    -- The lanes' flatMap puts nothing at its end.
    end-noput : ∀ {k e l} → Pc k e → End k → ¬ Rel.Put R k l
    end-noput x en = SrcSeen.end-noput SS (end-of x en)

    ----------------------------------------------------------------------
    -- What subscribes under the end, and what sees it

    end-below : ∀ {y e k e′} → Pc y e → Unpinned e → ¬ Rel.Late R y → Pc k e′ → End k → ¬ k ≡ y → ∀ l ls h w zs zs*
              → FairAt (y ⊕ˡ (l ∷ ls)) (Rel.φ R y ⊕ˡ (h ∷ w)) asRow (k ⊕ˡ zs) (CB.φ′ k ⊕ˡ zs*)
    end-below {y} {k = k} xy un nl x en ne l ls h w zs zs* =
      end-walk x en (λ v → FairAt (y ⊕ˡ (l ∷ ls)) (Rel.φ R y ⊕ˡ (h ∷ w)) asRow (k ⊕ˡ zs) (v ⊕ˡ zs*))
        (proj₁ (RestAt.fair-below Rs xy un nl l ls h w) zs (sub (rB 1) ∷ ix 1 ∷ ix 0 ∷ last ∷ zs*) (end-of x en) tt (end-nl x en) ne)
        (λ xs _ _ → SrcSeen.below-end SS xs xy un nl ne l ls h w zs (sub Rd ∷ ix 1 ∷ last ∷ sub (rB 2) ∷ ix 1 ∷ ix 0 ∷ last ∷ zs*))

    below-end : ∀ {y e} → Pc y e → End y → ∀ l ls l* ls*
              → Parts (maps env) ρ R (y ⊕ˡ (l ∷ ls)) (CB.φ′ y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    below-end {y} x en l ls l* ls* = end-walk x en (λ v → Parts (maps env) ρ R (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y))
      (RestAt.fair-below Rs (end-of x en) tt (end-nl x en) l ls (sub (rB 1)) (ix 1 ∷ ix 0 ∷ last ∷ l* ∷ ls*))
      (λ xs _ _ → SrcSeen.end-below SS xs l ls (sub Rd) (ix 1 ∷ last ∷ sub (rB 2) ∷ ix 1 ∷ ix 0 ∷ last ∷ l* ∷ ls*))

    end-fair : ∀ {w w*} → Good (maps env) ρ p p* w w* → ∀ {k e} → Pc k e → End k → ∀ zs zs*
             → FairAt w w* asRow (k ⊕ˡ zs) (CB.φ′ k ⊕ˡ zs*)
    end-fair {w} {w*} G {k} x en zs zs* = end-walk x en (λ v → FairAt w w* asRow (k ⊕ˡ zs) (v ⊕ˡ zs*))
      (proj₁ (RestAt.fair-apart Rs G) zs (sub (rB 1) ∷ ix 1 ∷ ix 0 ∷ last ∷ zs*) (end-of x en) tt (end-nl x en) tt)
      (λ xs _ _ → proj₁ (SR.fair-apart (good-src G)) zs (sub Rd ∷ ix 1 ∷ last ∷ sub (rB 2) ∷ ix 1 ∷ ix 0 ∷ last ∷ zs*) xs tt (src-nl xs) tt)

    end-seat : ∀ {y e} → Pc y e → End y → ∀ l ls l* ls* → Seated (maps env) ρ (y ⊕ˡ (l ∷ ls)) (CB.φ′ y ⊕ˡ (l* ∷ ls*))
    end-seat {y} x en l ls l* ls* = end-walk x en (λ v → Seated (maps env) ρ (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)))
      (RestAt.own-seat Rs (end-of x en) tt (end-nl x en) l ls (sub (rB 1)) (ix 1 ∷ ix 0 ∷ last ∷ l* ∷ ls*))
      (λ xs _ _ → SR.own-seat xs tt (src-nl xs) l ls (sub Rd) (ix 1 ∷ last ∷ sub (rB 2) ∷ ix 1 ∷ ix 0 ∷ last ∷ l* ∷ ls*))
