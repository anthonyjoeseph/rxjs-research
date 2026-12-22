{-# OPTIONS --guardedness #-}

-- THE CONNECT'S ORDER FACTS, from its children's.  A connect row is a
-- body row, imaged along the body's map, or a source row's first child,
-- imaged at the source row's annotated image one label down
-- (`Conn.ConnTab`).  Each fact of the connect's rows is the body's for a
-- body row and the source's, carried one label down, for the rest; the
-- body's facts are stated in the scope the source's hot extends, so a
-- pair before the connect is carried into that scope first: before the
-- source too, it cuts the source's rows alike (the source's `seen`).
module simultaneous.ConnOrder where

open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (Bool; true; false; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst; subst₂; sym)
open import Relation.Nullary using (¬_)
open import Data.Unit using (⊤; tt)
open import Data.Maybe using (Maybe)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; _⊕_)
open import Function using (Equivalence; mk⇔; _⇔_)
open import simultaneous.Readings using (instantOf)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; end; skip; pin; Unpinned; _≺_; module Connecting)
open import denotation.Laws.Modulus using (≺-ext; ≺-≼-≺; ≺-trans; ≺-irrefl; ≺-absurd)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-snoc; ⊑-snoc⁺; ⊑-≼; ⊑-cmp; ⊑-trans)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (Rel; module Rel; OkAt; Corr; module Corr)
open import simultaneous.JoinGenRest using (tw-ah; fair-tf)
open import Data.List.Relation.Unary.All using (lookup)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.HorizonCorr using (module Inter; module SubX; Own; OwnPut)
open import simultaneous.HorizonConn using (Mark)
open import denotation.Up using (up; up-⊕)
open import simultaneous.TableEnv
  using (Ren; ψ; π; Tab; Linked; Lvl; Placed; shownᵇ; Alike; alike; cut; cut-put; before-lane; lane-of; lane-of-ext; row-free; linked-l; linked-r; linked-r*;
  Aligned; AlignedAt; LinkedOn; Rest; RestAt; Out; EnvR; maps; lw; lw*; Admits; EnvCut; BdFair; Fair; Parts; PutPast;
  Order; Ahead; Twin; relMap; _⊕ˡ_; ⊑-⊕ˡ; Maps; apart-ext; fair; fair-wk; fair-ord; fair-dn; fair-flip; LaneAt; LaneFair; LaneFree; NoSub; ord-down; twin-sym; late; other)
open import simultaneous.TableHot using (reader*; annZs; module ConnEnv)
open import simultaneous.JoinRest using (lvl-sub*; lvl-dn*; lvl-wk; pl-sub*; down)
open import simultaneous.ConnTable using (module Conn; if-t; if-t→; if-t←; if-f→; if-f←)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate)

-- A placement past a position's subscription stays placed one label down.
pl-dn : ∀ {q q* y l} → Placed q q* y l → q ≺ y → ∀ x → Placed q q* (y ⊕ [ x ]) l
pl-dn {q} {y = y} (to , nq , nq*) qy x = (λ _ → to qy) , nsub , nq*
  where
    nsub : ¬ (q ⊑ (y ⊕ [ x ]))
    nsub u with ⊑-snoc y u
    ... | inj₁ v  = nq v
    ... | inj₂ eq = ≺-irrefl {q} (≺-≼-≺ {q} {y} {q} qy (⊑-≼ (subst (y ⊑_) (sym eq) (⊑-snoc⁺ y))))

-- Labels appended in two runs, or in one.
⊕ˡ-++ : ∀ q xs ys → q ⊕ˡ (xs ++ ys) ≡ (q ⊕ˡ xs) ⊕ˡ ys
⊕ˡ-++ q []       ys = refl
⊕ˡ-++ q (x ∷ xs) ys = ⊕ˡ-++ (q ⊕ [ x ]) xs ys

-- NOTHING FAIR TO A RECORD'S ANCHOR LIES AT OR UNDER ONE OF ITS ROWS: a
-- row, under any labels, is fair to the pair, so neither over the other.
fair-off : ∀ {Γ A} {Ψ : Maps Γ} {ρ f f* Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {s s*} {R : Rel Sp P Q s s*}
         → RestAt Ψ ρ f f* R → ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair Ψ ρ N f f* true u u* → ∀ {k e} → TR (P N) k e → ∀ zs → ¬ u ≡ k ⊕ˡ zs
fair-off {R = R} Rr N F {k} x zs refl = go x
  where
    C = Rel.corr R N
    pa = RestAt.fair-apart Rr N F

    put-off : ∀ {e l} → TR _ k e → Rel.Put R N k l → ⊥
    put-off y pt = proj₂ (proj₂ (proj₂ (fair-ord (proj₂ pa zs [] y pt tt)))) (⊑-refl (k ⊕ˡ zs))

    unp-off : ∀ {e} → TR _ k e → Unpinned e → ⊥
    unp-off y un with Corr.row→ C y un
    ... | inj₁ (_ , nl)  = proj₁ (proj₂ (proj₂ (fair-ord (proj₁ pa zs [] y un nl tt)))) (⊑-refl (k ⊕ˡ zs))
    ... | inj₂ (_ , pa′) = put-off y (proj₂ (proj₂ (proj₂ (proj₁ pa′))))

    go : ∀ {e} → TR _ k e → ⊥
    go {pin r} y = put-off y (proj₁ (proj₂ (proj₂ (proj₂ (proj₁ (Corr.pin→ C y))))))
    go {out a} y = unp-off y tt
    go {skip}  y = unp-off y tt
    go {end}   y = unp-off y tt

-- A row seen alike is placed alike at its image.
lvl-placed : ∀ {b q q* y y*} → Lvl b q q* y y* → Placed q q* y y*
lvl-placed (to , _ , _ , nq , nq*) = to , nq , nq*

-- `subst` over positions, implicits nameable.
substᴾ : ∀ {ℓ} {x y : Pos} (P : Pos → Set ℓ) → x ≡ y → P x → P y
substᴾ P refl p = p

-- A row seen alike, where it is shown or is before the pair imaged
-- before it, cuts the pair alike.
lvl-btw : ∀ {b z z* h h*} → Lvl b z z* h h* → (T (not b) → h ≺ z → h* ≺ z*) → (h ≺ z → h* ≺ z*) × (h* ≺ z* → h ≺ z)
lvl-btw {true}  {z} {z*} {h} {h*} (to , fr , _ , nq , nq*) _ =
  (λ hz → other {z*} {h*} nq* (λ zq → ≺-absurd {h} {z} hz (fr tt zq))) , (λ qz → other {z} {h} nq (λ zh → ≺-absurd {h*} {z*} qz (to zh)))
lvl-btw {false} {z} {z*} {h} {h*} (to , _ , _ , nq , _) sk = sk tt , (λ qz → other {z} {h} nq (λ zh → ≺-absurd {h*} {z*} qz (to zh)))

-- A row seen alike, neither it nor its image under the pair, and where
-- unshown and before the pair imaged before it: twin to the pair.
lvl-twin : ∀ {b z z* h h*} → Lvl b z z* h h* → (T (not b) → h ≺ z → h* ≺ z*) → ¬ h ⊑ z → ¬ h* ⊑ z* → Twin z z* h h*
lvl-twin {b} {z} {z*} {h} {h*} lv@(to , _ , ie , nq , nq*) sk nh nh* =
  mk⇔ to (λ q → other {h} {z} nh (λ hz → ≺-absurd {h*} {z*} (proj₁ (lvl-btw lv sk) hz) q))
  , mk⇔ (λ e → sym (Equivalence.to ie (sym e))) (λ e → sym (Equivalence.from ie (sym e)))
  , nq , nh , nq* , nh*

private
  lk-hd : ∀ {X Γ} (xs : All Tb.Listed (X ∷ Γ)) → All.head xs ≡ lookup xs (here refl)
  lk-hd (_ ∷ _) = refl

  lk-tl : ∀ {X Y Γ} (xs : All Tb.Listed (X ∷ Γ)) (i : Y ∈ Γ) → lookup (All.tail xs) i ≡ lookup xs (there i)
  lk-tl (_ ∷ _) i = refl

-- A SUBSCRIPTION'S PAIR CUTS ITS SCOPE ALIKE where every unshown row and
-- every placement before the one is imaged before the other: its
-- alignment brings the rest.
env-cut : ∀ {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) N {z z*} → AlignedAt Ψ ρ N z z*
        → (∀ {X} (i : X ∈ Γ) {h e} → Rows (lookup (ρ N) i) h e → Unpinned e → ¬ late (Ψ i N) h → T (not (shownᵇ e)) → h ≺ z → ψ (Ψ i N) h ≺ z*)
        → (∀ {X} (i : X ∈ Γ) {h e l} → Rows (lookup (ρ N) i) h e → π (Ψ i N) h l → h ≺ z → l ≺ z*)
        → EnvCut Ψ ρ N z z*
env-cut {[]}    Ψ ρ N al sk pb = tt
env-cut {X ∷ Γ} Ψ ρ N {z} {z*} al sk pb =
  ( (λ { (_ , x , un , nl) → lvl-btw (cut (al (here refl)) (hd x) un nl) (sk (here refl) (hd x) un nl) })
  , (λ { ((_ , x) , q) → pb (here refl) (hd x) q })
  , (λ { {k} {l} ((_ , x) , q) lz → pa (cut-put (al (here refl)) (hd x) q) lz }) )
  , env-cut (λ i → Ψ (there i)) (λ N′ → All.tail (ρ N′)) N
      (λ i → subst (λ L → Alike (Ψ (there i) N) (Rows L) z z*) (sym (lk-tl (ρ N) i)) (al (there i)))
      (λ i x → sk (there i) (tl i x)) (λ i x → pb (there i) (tl i x))
  where
    hd : ∀ {h e} → Rows (All.head (ρ N)) h e → Rows (lookup (ρ N) (here refl)) h e
    hd {h} {e} = subst (λ L → Rows L h e) (lk-hd (ρ N))

    pa : ∀ {k l} → Placed z z* k l → l ≺ z* → k ≺ z
    pa {k} {l} (to , nq , _) lz = other {z} {k} nq (λ zk → ≺-absurd {l} {z*} lz (to zk))

    tl : ∀ {Y} (i : Y ∈ Γ) {h e} → Rows (lookup (All.tail (ρ N)) i) h e → Rows (lookup (ρ N) (there i)) h e
    tl i {h} {e} = subst (λ L → Rows L h e) (lk-tl (ρ N) i)

module ConnOrd {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp)
  (Ob : Out n b (ConnEnv.ρ′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (ConnEnv.uρ′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (ext ρι)
            (ConnEnv.ρ*′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (ConnEnv.uρ*′ n s ρ uρ ρι ρ* uρ* env p p* a a*)
            (ConnEnv.Ψ′ n s ρ uρ ρι ρ* uρ* env p p* a a* Rs) Sp
            (ConnEnv.D′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (ConnEnv.D*′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]))
  (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*) where

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open Conn n s b ρ uρ ρι ρ* uρ* env p p* a a* using (P; Q; isBody; module ConnTab)
  open ConnTab Rs Ob

  -- The children's order facts.
  RB = Out.rest Ob
  RR = Out.rest Rs

  -- The annotation's labels under a source row's image.
  zs : ℕ → Pos → List _
  zs N = annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p*

  ----------------------------------------------------------------------
  -- A connect row

  -- A CONNECT ROW: the body's, or a source row's first child: a skip
  -- where the source row is unpinned, else a pin.
  data Row (N : ℕ) (y : Pos) (e : Ev B) : Set where
    bodyR : isBody N y ≡ true → βc N y e → Row N y e
    echoR : ∀ {j e₀} → y ≡ j ⊕ [ ix 0 ] → σc N j e₀ → Unpinned e₀ → e ≡ skip → Row N y e
    pinR  : ∀ {j e₀ r} → y ≡ j ⊕ [ ix 0 ] → σc N j e₀ → e ≡ pin r → Row N y e

  row : ∀ {N y e} → TR (P N) y e → Row N y e
  row x with ct-conn→ x
  ... | Connecting.body bx         = bodyR (body-true bx) bx
  ... | Connecting.burst sx _      = pinR refl sx refl
  ... | Connecting.echo sx _ u _   = echoR refl sx u refl
  ... | Connecting.kept sx _ _ _   = pinR refl sx refl

  -- Late as the body is, on a body row; on a source row's first child,
  -- late where the source row is.
  nl-body : ∀ {N y} → isBody N y ≡ true → ¬ Late′ N y → ¬ Rel.Late Rb N y
  nl-body eq nl l = nl (if-t← eq l)

  nl-echo : ∀ {N j e₀} → σc N j e₀ → ¬ Late′ N (j ⊕ [ ix 0 ]) → ¬ Rel.Late RS N j
  nl-echo {N} {j} x nl l = nl (if-f← (echo-false x) (inj₁ (subst (Rel.Late RS N) (sym (up-⊕ j (ix 0))) l)))

  ----------------------------------------------------------------------
  -- Each row linked to its image; each shown row, a body row, cutting the
  -- hots as the body's does.

  c-linked : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → Unpinned e → ¬ Late′ N k → Linked k (φ′ N k)
  c-linked N x un nl with row x
  ... | bodyR eq bx = subst (Linked _) (sym (if-t eq)) (RestAt.linked RB N bx un (nl-body eq nl))
  ... | echoR {j} refl sx u₀ refl =
    subst (Linked (j ⊕ [ ix 0 ])) (sym (ct-φc-echo sx))
      (linked-r (linked-l (linked-r* (RestAt.linked RR N sx u₀ (nl-echo sx nl)) (zs N j)) (ix 0)) (ix 0))
  ... | pinR refl _ refl = ⊥-elim un

  c-cuts : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → T (shownᵇ e) → AlignedAt (maps env) ρ N k (φ′ N k)
  c-cuts N x sh with row x
  ... | bodyR eq bx    = subst (AlignedAt (maps env) ρ N _) (sym (if-t eq)) (λ i → RestAt.cuts RB N bx sh (there i))
  ... | echoR refl _ _ refl = ⊥-elim sh
  ... | pinR refl _ refl    = ⊥-elim sh

  ----------------------------------------------------------------------
  -- A pair before the connect, cutting it alike: before the source too,
  -- so it cuts the source's rows, and so the new hot's, alike; in the
  -- body's scope, before the body, so it cuts the body's rows alike.

  module Seen (N : ℕ) ⦃ _ : OkAt Sp N ⦄ {q q*} (al₀ : AlignedAt (maps env) ρ N q q*) (lv : Lvl true q q* p p*) (qp : q ≺ p) where
    qp* : q* ≺ p*
    qp* = proj₁ lv qp

    q1 : q ≺ (p ⊕ [ ix 1 ])
    q1 = ≺-trans {q} {p} {p ⊕ [ ix 1 ]} qp (≺-ext p [])

    q1* : q* ≺ (p* ⊕ [ ix 1 ])
    q1* = ≺-trans {q*} {p*} {p* ⊕ [ ix 1 ]} qp* (≺-ext p* [])

    q11* : q* ≺ (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
    q11* = ≺-trans {q*} {p* ⊕ [ ix 1 ]} {p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]} q1* (≺-ext (p* ⊕ [ ix 1 ]) [])

    srcS : Alike (relMap RS N) (σc N) q q*
    srcS = RestAt.seen RR N al₀ (lvl-sub* (down lv qp qp* [ ix 1 ] [ ix 1 ]) q1* [ ix 1 ]) q1

    -- A source row and its image past the pair.
    qj : ∀ {j e₀} → σc N j e₀ → q ≺ j
    qj {j} x = ≺-≼-≺ {q} {p ⊕ [ ix 1 ]} {j} q1 (Rel.after RS x)

    qj* : ∀ {j e₀} → σc N j e₀ → Unpinned e₀ → ¬ Rel.Late RS N j → q* ≺ Rel.φ RS N j
    qj* {j} x un nl = ≺-≼-≺ {q*} {p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]} {Rel.φ RS N j} q11* (Rel.after-φ RS x un nl)

    hotS : Alike (srcMap Rs N) (Rows (hotOf (σ N))) q q*
    hotS = alike
      (λ {k} x un nl → lvl-sub* (cut srcS (src-row N x) un nl) (qj* (src-row N x) un nl) (zs N k))
      (λ { x (l , pr , refl) → pl-sub* (cut-put srcS (src-row N x) pr)
             (≺-≼-≺ {q*} {p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]} {l} q11* (Rel.after* RS (proj₂ (proj₂ pr)))) [ sub (reader* p*) ] })
      (λ x eq → ⊥-elim (before-lane {p = p ⊕ [ ix 1 ]} q1 (Rel.after RS (src-row N x)) eq))

    alB : AlignedAt (Ψ′ Rs) ρ′ N q q*
    alB (here refl) = hotS
    alB (there i)   = al₀ i

    bodyS : Alike (relMap Rb N) (βc N) q q*
    bodyS = RestAt.seen RB N alB (down lv qp qp* [ ix 0 ] [ ix 0 ]) (≺-trans {q} {p} {p ⊕ [ ix 0 ]} qp (≺-ext p []))

    -- A source row not late, its first child against its image's.
    src-lvl : ∀ {j e₀} → σc N j e₀ → Unpinned e₀ → ¬ Rel.Late RS N j → Lvl false q q* (j ⊕ [ ix 0 ]) (φσ N j ⊕ [ ix 0 ])
    src-lvl {j} x un nl =
      lvl-sub* (lvl-sub* (lvl-dn* (lvl-wk (λ ()) (cut srcS x un nl)) (qj x) [ ix 0 ]) (qj* x un nl) (zs N j))
        (≺-≼-≺ {q*} {Rel.φ RS N j} {φσ N j} (qj* x un nl) (⊑-≼ (⊑-⊕ˡ (Rel.φ RS N j) (zs N j)))) [ ix 0 ]

    c-cut : ∀ {k e} → TR (P N) k e → Unpinned e → ¬ Late′ N k → Lvl (shownᵇ e) q q* k (φ′ N k)
    c-cut x un nl with row x
    ... | bodyR eq bx = subst (Lvl _ q q* _) (sym (if-t eq)) (cut bodyS bx un (nl-body eq nl))
    ... | echoR {j} refl sx u₀ refl = subst (Lvl false q q* (j ⊕ [ ix 0 ])) (sym (ct-φc-echo sx)) (src-lvl sx u₀ (nl-echo sx nl))
    ... | pinR refl _ refl = ⊥-elim un

    -- A source row's put, where the source puts it, one label down.
    src-put : ∀ {j e₀ l′} → σc N j e₀ → π (srcMap Rs N) j l′ → Placed q q* (j ⊕ [ ix 0 ]) (l′ ⊕ [ ix 0 ])
    src-put {j} x (l , pr , refl) =
      pl-sub* (pl-dn (pl-sub* (cut-put srcS x pr) ql [ sub (reader* p*) ]) (qj x) (ix 0))
        (≺-trans {q*} {l} {l ⊕ [ sub (reader* p*) ]} ql (≺-ext l [])) [ ix 0 ]
      where ql = ≺-≼-≺ {q*} {p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]} {l} q11* (Rel.after* RS (proj₂ (proj₂ pr)))

    c-src-put : ∀ {j e₀ l} → σc N j e₀ → Put′ N (j ⊕ [ ix 0 ]) l → Placed q q* (j ⊕ [ ix 0 ]) l
    c-src-put {j} x pu with if-f→ (echo-false x) pu
    ... | _ , inj₁ (refl , (_ , x′ , u′ , nl′)) =
      subst (Placed q q* (j ⊕ [ ix 0 ])) (sym (ct-φc-echo x))
        (lvl-placed (src-lvl (subst (λ z → σc N z _) (up-⊕ j (ix 0)) x′) u′ (subst (λ z → ¬ Rel.Late RS N z) (up-⊕ j (ix 0)) nl′)))
    ... | _ , inj₂ (l′ , pl , refl) = src-put x (subst (λ z → π (srcMap Rs N) z l′) (up-⊕ j (ix 0)) pl)

    c-put : ∀ {k e l} → TR (P N) k e → π (relMap ct-rel N) k l → Placed q q* k l
    c-put x (pu , _) with row x
    ... | bodyR eq bx            = cut-put bodyS bx (if-t→ eq pu)
    ... | echoR refl sx _ refl   = c-src-put sx pu
    ... | pinR refl sx refl      = c-src-put sx pu

  -- The connect under a row in scope lies under its image: the pair is
  -- cut alike.
  c-sub-p : ∀ N ⦃ _ : OkAt Sp N ⦄ → LaneAt (maps env) ρ N p p*
  c-sub-p N = lane-of {Ψ = maps env} {ρ = ρ} {N = N} (λ i → al i N)

  -- A connect row's descendant under a row in scope: under its image, the
  -- row cut alike and no hot row in its world.
  c-rows-lane-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e l ls l* ls*} → TR (P N) y e → T (shownᵇ e) → ¬ Late′ N y → ¬ p ⊑ y
                 → LaneAt (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*))
  c-rows-lane-at N {l = l} {ls} {l*} {ls*} x sh _ _ =
    lane-of-ext {Ψ = maps env} {ρ = ρ} {N = N} (c-cuts N x sh) (λ i r → row-free n (connect s b) uρ (lw env) a N x i r) (l ∷ ls) (l* ∷ ls*)

  c-seen : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt (maps env) ρ N q q* → Lvl true q q* p p* → q ≺ p → Alike (relMap ct-rel N) (TR (P N)) q q*
  c-seen N al₀ lv qp = alike (Seen.c-cut N al₀ lv qp) (Seen.c-put N al₀ lv qp) (λ x eq → ⊥-elim (before-lane {p = p} qp (Rel.after ct-rel x) eq))

  ----------------------------------------------------------------------
  -- The rest of the connect's order facts

  -- The source's rows' first children and their puts', and their
  -- descendants, seen from a pair as another part's.
  SrcParts : ℕ → Pos → Pos → Set₁
  SrcParts N w w* =
      (∀ {j e₀} zs′ zs* → σc N j e₀ → Unpinned e₀ → ¬ Rel.Late RS N j
       → Fair (maps env) ρ N w w* true (j ⊕ˡ (ix 0 ∷ zs′)) (Rel.φ RS N j ⊕ˡ zs*))
    × (∀ {j e₀ l} zs′ zs* → σc N j e₀ → Rel.Put RS N j l → Fair (maps env) ρ N w w* false (j ⊕ˡ (ix 0 ∷ zs′)) (l ⊕ˡ zs*))

  postulate
    -- A shown body row's subscriptions see a source boundary pair as
    -- another part's.
    c-body-src-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → CP.IS.Between N z z* → SrcX N z z*
                    → ∀ {y e l ls l* ls*} → βc N y e → T (shownᵇ e) → ¬ Rel.Late Rb N y → ¬ z ⊑ y → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z
                    → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (Rel.φ Rb N y ⊕ˡ (l* ∷ ls*)) true z z*
    -- THE CONNECT'S OWN PAIR, which its burst holds, as a boundary pair:
    -- cutting the scope alike, seen from its shown rows' subscriptions,
    -- and seeing every pair fair to it.
    -- An unshown row in scope before the pair imaged before it, and a
    -- placement likewise.
    -- DEAD ROUTE: `c-skip-p` from the pair's alignment — `Alike` brings an
    -- image back past the pair only for a shown row, and a truncated end's
    -- skip images ahead of its position (`Lvl`).
    c-skip-p : ∀ N ⦃ _ : OkAt Sp N ⦄ {X} (i : X ∈ Γ) {h e} → Rows (lookup (ρ N) i) h e → Unpinned e → ¬ late (maps env i N) h
             → T (not (shownᵇ e)) → h ≺ p → ψ (maps env i N) h ≺ p*
    c-put-p  : ∀ N ⦃ _ : OkAt Sp N ⦄ {X} (i : X ∈ Γ) {h e l} → Rows (lookup (ρ N) i) h e → π (maps env i N) h l → h ≺ p → l ≺ p*
    -- A SHOWN BODY ROW NOT UNDER THE CONNECT (a row of a hot in scope):
    -- its image not under the connect's, at the connect's instant exactly
    -- where the image is at its partner's.
    c-body-img-off : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → βc N y e → T (shownᵇ e) → ¬ Rel.Late Rb N y → ¬ p ⊑ y → ¬ p* ⊑ Rel.φ Rb N y
    c-body-inst : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → βc N y e → T (shownᵇ e) → ¬ Rel.Late Rb N y → ¬ p ⊑ y
                → (instantOf p ≡ instantOf y ⇔ instantOf p* ≡ instantOf (Rel.φ Rb N y))
    -- The connect under a row in scope seen fair by a row off it.
    c-rows-sub : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e l ls l* ls*} → TR (P N) y e → T (shownᵇ e) → ¬ Late′ N y → ¬ p ⊑ y
               → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) p → ∀ {X} (i : X ∈ Γ) {h e′ x ys x* ys*} → Rows (lookup (ρ N) i) h e′ → p ≡ h ⊕ˡ (sub x ∷ ys)
               → p* ≡ ψ (maps env i N) h ⊕ˡ (sub x* ∷ ys*) → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true x x*
    -- A row in scope not over the pair: its image not over it either.
    c-img-up : ∀ N ⦃ _ : OkAt Sp N ⦄ {X} (i : X ∈ Γ) {h e} → Rows (lookup (ρ N) i) h e → Unpinned e → ¬ late (maps env i N) h
             → ¬ h ⊑ p → ¬ ψ (maps env i N) h ⊑ p*
    -- THE CONNECT UNDER A ROW IN SCOPE: what is fair to the connect sees
    -- the row's lane fair to it.
    --
    -- DEAD ROUTE: from the module's hypotheses.  `Admits`, `Aligned` and
    -- `LinkedOn` relate the connect's pair to each hot row, never order
    -- the reader's subscription against a pair twin to the connect.  Owed
    -- by the reader that subscribed the lane, threaded as context.
    c-lane-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {X} (i : X ∈ Γ) {h e v ys v* ys*} → Rows (lookup (ρ N) i) h e → p ≡ h ⊕ˡ (sub v ∷ ys)
                → p* ≡ ψ (maps env i N) h ⊕ˡ (sub v* ∷ ys*) → Fair (maps env) ρ N p p* true v v*
    -- A CONNECT ROW UNDER A ROW IN SCOPE (a body reader's): the reader
    -- seeing the connect fair.
    c-rows-lane-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e l ls l* ls*} → TR (P N) y e → T (shownᵇ e) → ¬ Late′ N y → ¬ p ⊑ y
                     → LaneFair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) p p*
    -- A BODY PAIR UNDER THE SOURCE'S HOT: the lane's reader in the body,
    -- under no subscription under a shown body row.
    c-body-lane-in : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → BodyX N z z* → ∀ {h e x ys} → Rows (hotOf (σ N)) h e → z ≡ h ⊕ˡ (sub x ∷ ys)
                   → (p ⊕ [ ix 0 ]) ⊑ x
    c-body-lane-free : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → BodyX N z z* → ∀ {y e l ls} → βc N y e → T (shownᵇ e) → ¬ Rel.Late Rb N y → ¬ z ⊑ y
                     → ∀ {h e′ x ys} → Rows (hotOf (σ N)) h e′ → z ≡ h ⊕ˡ (sub x ∷ ys) → ¬ (y ⊕ˡ (l ∷ ls)) ⊑ x
    -- A body row's image and a source row's first child's apart.
    c-apart-bs : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e j e₀} → βc N y e → Unpinned e → ¬ Rel.Late Rb N y → σc N j e₀ → Unpinned e₀ → ¬ Rel.Late RS N j
               → ¬ Rel.φ Rb N y ⊑ (φσ N j ⊕ [ ix 0 ]) × ¬ (φσ N j ⊕ [ ix 0 ]) ⊑ Rel.φ Rb N y
    c-put-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (P N) k e → Put′ N k l → TR (P N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                → ¬ l ⊑ φ′ N k′ ⊎ l ≡ φ′ N k′
    c-put-past : ∀ N ⦃ _ : OkAt Sp N ⦄ → PutPast ct-rel N
    -- A source row's first child pinned, its put's elaborated pin past
    -- a fair pair's image: the row's pin past the pair.
    c-pin-fair-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair (maps env) ρ N p p* true u u* → ∀ {j e₀ r l p′} → σc N j e₀ → TR (P N) (j ⊕ [ ix 0 ]) (pin r)
                   → Put′ N (j ⊕ [ ix 0 ]) l → TR (Q N) l (pin p′) → u* ≺ p′ → u ≺ r
    -- A SUBSCRIPTION UNDER A SHOWN BODY ROW SEES THE SOURCE'S FIRST
    -- CHILDREN as another part's.
    --
    -- DEAD ROUTE: the pair under the row fair to the source's
    -- subscription, through the body's mark against a body row twin to
    -- it.  A body reading the source's hot has rows under the source's
    -- subscription, which no pair twin to it lies under.
    echo-below : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e l ls l* ls*} → βc N y e → T (shownᵇ e) → ¬ Rel.Late Rb N y
               → SrcParts N (y ⊕ˡ (l ∷ ls)) (Rel.φ Rb N y ⊕ˡ (l* ∷ ls*))

  -- Past a pair and under neither side of it: twin to it.
  off-twin : ∀ {u u* y y*} → u ≺ y → ¬ u ⊑ y → u* ≺ y* → ¬ u* ⊑ y*
           → (instantOf u ≡ instantOf y ⇔ instantOf u* ≡ instantOf y*) → Twin u u* y y*
  off-twin lt nu lt* nu* ie = mk⇔ (λ _ → lt*) (λ _ → lt) , ie , nu , (λ yu → ⊑-≼ yu lt) , nu* , (λ yu → ⊑-≼ yu lt*)

  -- A ROW NOT UNDER THE CONNECT is a shown body row's: past the connect,
  -- as the body is, and its image likewise.
  c-rows-tw : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e l ls l* ls*} → TR (P N) y e → T (shownᵇ e) → ¬ Late′ N y → ¬ p ⊑ y
            → Twin p p* (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*))
  c-rows-tw N {y} {e} {l} {ls} {l*} {ls*} x sh nl np with row x
  ... | bodyR eq bx = twin-ext [] [] (l ∷ ls) (l* ∷ ls*) (subst (Twin p p* y) (sym (if-t eq))
          (off-twin (≺-≼-≺ {p} {p ⊕ [ ix 0 ]} {y} (≺-ext p []) (Rel.after Rb bx)) np
                    (≺-≼-≺ {p*} {p* ⊕ [ ix 0 ]} {Rel.φ Rb N y} (≺-ext p* []) (Rel.after-φ Rb bx (un e sh) nlb))
                    (c-body-img-off N bx sh nlb np) (c-body-inst N bx sh nlb np)))
    where
      nlb = nl-body eq nl
      un : ∀ (e₀ : Ev B) → T (shownᵇ e₀) → Unpinned e₀
      un (out _) _ = tt
      un end     _ = tt
  ... | echoR refl _ _ refl = ⊥-elim sh
  ... | pinR refl _ refl    = ⊥-elim sh

  ----------------------------------------------------------------------
  -- A pair fair to the connect

  -- Ordered against the connect's anchor, so against the source's.
  to-src : ∀ {N c u u*} → Fair (maps env) ρ N p p* c u u* → Fair (maps env) ρ N (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) c u u*
  to-src = fair-dn (ix 1 ∷ []) (ix 1 ∷ ix 1 ∷ []) ns-ix

  ns-ix : ∀ {n} → NoSub (ix n ∷ [])
  ns-ix (here ())
  ns-ix (there ())

  -- The connect lies under no row of its source's hot: each lies past it.
  p-off : ∀ N {h e v ys} → Rows (hotOf (σ N)) h e → p ≡ h ⊕ˡ (sub v ∷ ys) → ⊥
  p-off N {h} {v = v} {ys} r eq =
    ⊑-≼ (subst (h ⊑_) (sym eq) (⊑-⊕ˡ h (sub v ∷ ys))) (≺-≼-≺ {p} {p ⊕ [ ix 1 ]} {h} (≺-ext p []) (Rel.after RS (src-row N r)))

  as-true : ∀ {N c u u*} → T c → Fair (maps env) ρ N p p* c u u* → Fair (maps env) ρ N p p* true u u*
  as-true {c = true} _ F = F

  -- A PAIR SEEN FROM A SUBSCRIPTION IS SEEN SO IN THE BODY'S SCOPE, the
  -- subscription under no source row's lane, the pair and each reader of
  -- a lane the subscription lies under fair to the connect: ordered
  -- against a source row as the source orders it, and read off none.
  fair-ext : ∀ N ⦃ _ : OkAt Sp N ⦄ {s s* c u u*} → Fair (maps env) ρ N s s* c u u* → Fair (maps env) ρ N p p* c u u*
           → (∀ {X} (i : X ∈ Γ) {h e v ys v* ys*} → Rows (lookup (ρ N) i) h e → s ≡ h ⊕ˡ (sub v ∷ ys)
              → s* ≡ ψ (maps env i N) h ⊕ˡ (sub v* ∷ ys*) → Fair (maps env) ρ N p p* true v v*)
           → (∀ {h e v ys} → Rows (hotOf (σ N)) h e → s ≡ h ⊕ˡ (sub v ∷ ys) → ⊥)
           → Fair (Ψ′ Rs) ρ′ N s s* c u u*
  fair-ext N {s} {s*} {c} {u} {u*} (fair o td al rd rf la lf) G L ns = fair o td al′ rd′ rf′ la′ lf′
    where
      off : ∀ {h e x ys} → T c → Rows (hotOf (σ N)) h e → u ≡ h ⊕ˡ (sub x ∷ ys) → ⊥
      off {x = x} {ys} tb r = fair-off RR N (to-src (as-true tb G)) (src-row N r) (sub x ∷ ys)

      G5 : T c → ∀ {X} (i : X ∈ Γ) {h e x ys x* ys*} → Rows (lookup (ρ N) i) h e → u ≡ h ⊕ˡ (sub x ∷ ys)
         → u* ≡ ψ (maps env i N) h ⊕ˡ (sub x* ∷ ys*) → Fair (maps env) ρ N p p* true x x*
      G5 tb with G
      ... | fair _ _ _ _ rfG _ _ = rfG tb

      al′ : ∀ {X} (i : X ∈ A ∷ Γ) {h e} → Rows (lookup (ρ′ N) i) h e → Unpinned e → ¬ late (Ψ′ Rs i N) h → ¬ h ⊑ u
          → Order c u u* h (ψ (Ψ′ Rs i N) h)
      al′ (here refl) {h} r un nl _ = ord-down {c} {u} {u*} [] (zs N h) (RestAt.twin RR N (to-src G) (src-row N r) un nl)
      al′ (there i) r un nl nu = al i r un nl nu

      rd′ : T c → ∀ {X} (i : X ∈ A ∷ Γ) {h e x ys} → Rows (lookup (ρ′ N) i) h e → u ≡ h ⊕ˡ (sub x ∷ ys)
          → Σ Pos λ x* → Σ (List Label) λ ys* → u* ≡ ψ (Ψ′ Rs i N) h ⊕ˡ (sub x* ∷ ys*)
      rd′ tb (here refl) {h} {e} {x} {ys} r eq = ⊥-elim (off {h} {e} {x} {ys} tb r eq)
      rd′ tb (there i) {h} {e} {x} {ys} r eq = rd tb i {h} {e} {x} {ys} r eq

      rf′ : T c → ∀ {X} (i : X ∈ A ∷ Γ) {h e x ys x* ys*} → Rows (lookup (ρ′ N) i) h e → u ≡ h ⊕ˡ (sub x ∷ ys)
          → u* ≡ ψ (Ψ′ Rs i N) h ⊕ˡ (sub x* ∷ ys*) → Fair (Ψ′ Rs) ρ′ N s s* true x x*
      rf′ tb (here refl) {h} {e} {x} {ys} r eq _ = ⊥-elim (off {h} {e} {x} {ys} tb r eq)
      rf′ tb (there i) {h} {e} {x} {ys} {x*} {ys*} r eq e* =
        fair-ext N (rf tb i {h} {e} {x} {ys} {x*} {ys*} r eq e*) (G5 tb i {h} {e} {x} {ys} {x*} {ys*} r eq e*) L ns

      la′ : T c → ∀ {X} (i : X ∈ A ∷ Γ) {h e v ys} → Rows (lookup (ρ′ N) i) h e → s ≡ h ⊕ˡ (sub v ∷ ys)
          → Σ Pos λ v* → Σ (List Label) λ ys* → s* ≡ ψ (Ψ′ Rs i N) h ⊕ˡ (sub v* ∷ ys*)
      la′ tb (here refl) {h} {e} {v} {ys} r eq = ⊥-elim (ns {h} {e} {v} {ys} r eq)
      la′ tb (there i) {h} {e} {v} {ys} r eq = la tb i {h} {e} {v} {ys} r eq

      lf′ : T c → ∀ {X} (i : X ∈ A ∷ Γ) {h e v ys v* ys*} → Rows (lookup (ρ′ N) i) h e → s ≡ h ⊕ˡ (sub v ∷ ys)
          → s* ≡ ψ (Ψ′ Rs i N) h ⊕ˡ (sub v* ∷ ys*) → ¬ u ⊑ v → Fair (Ψ′ Rs) ρ′ N u u* true v v*
      lf′ tb (here refl) {h} {e} {v} {ys} r eq _ _ = ⊥-elim (ns {h} {e} {v} {ys} r eq)
      lf′ tb (there i) {h} {e} {v} {ys} {v*} {ys*} r eq e* nu =
        fair-ext N (lf tb i {h} {e} {v} {ys} {v*} {ys*} r eq e* nu) (L i {h} {e} {v} {ys} {v*} {ys*} r eq e*)
          (λ {X} j {h′} {e′} {x} {ys′} {x*} {ys*′} r′ eq′ e*′ → G5 tb j {h′} {e′} {x} {ys′} {x*} {ys*′} r′ eq′ e*′)
          (λ {h′} {e′} {x} {ys′} r′ eq′ → off {h′} {e′} {x} {ys′} tb r′ eq′)

  -- A PAIR FAIR TO THE CONNECT IS FAIR TO ITS BODY.
  fair-up : ∀ N ⦃ _ : OkAt Sp N ⦄ {c u u*} → Fair (maps env) ρ N p p* c u u* → Fair (Ψ′ Rs) ρ′ N (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]) c u u*
  fair-up N F = fair-dn (ix 0 ∷ []) (ix 0 ∷ []) ns-ix
    (fair-ext N F F (λ {X} i {h} {e} {v} {ys} {v*} {ys*} → c-lane-fair N i {h} {e} {v} {ys} {v*} {ys*}) (λ {h} {e} {v} {ys} → p-off N {h} {e} {v} {ys}))

  -- A source row's first child ordered against a fair pair as the
  -- source row is, one label down.
  src-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {c u u*} → Fair (maps env) ρ N p p* c u u* → ∀ {j e₀} → σc N j e₀ → Unpinned e₀ → ¬ Rel.Late RS N j
           → Order c u u* (j ⊕ [ ix 0 ]) (φσ N j ⊕ [ ix 0 ])
  src-twin N {c} {u} {u*} F {j} x un nl =
    ord-down {c} {u} {u*} (ix 0 ∷ []) (ix 0 ∷ []) (ord-down {c} {u} {u*} [] (zs N j) (RestAt.twin RR N (to-src F) x un nl))

  -- Two source rows' first children, apart as the rows' images are.
  echo-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {j j′ e e′} → σc N j e → σc N j′ e′ → Unpinned e → Unpinned e′ → ¬ Rel.Late RS N j → ¬ Rel.Late RS N j′ → ¬ j ≡ j′
             → ¬ (φσ N j ⊕ [ ix 0 ]) ⊑ (φσ N j′ ⊕ [ ix 0 ])
  echo-apart N {j} {j′} x x′ un un′ nl nl′ ne =
    subst₂ (λ a b → ¬ a ⊑ b) (⊕ˡ-++ (Rel.φ RS N j) (zs N j) (ix 0 ∷ [])) (⊕ˡ-++ (Rel.φ RS N j′) (zs N j′) (ix 0 ∷ []))
      (apart-ext (zs N j ++ ix 0 ∷ []) (zs N j′ ++ ix 0 ∷ [])
        (RestAt.apart RR N x x′ un un′ nl nl′ ne) (RestAt.apart RR N x′ x un′ un nl′ nl (λ e → ne (sym e))))

  c-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (P N) k e → TR (P N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → ¬ k ≡ k′
          → ¬ φ′ N k ⊑ φ′ N k′
  c-apart N x x′ un un′ nl nl′ ne with row x | row x′
  ... | bodyR eq bx | bodyR eq′ bx′ =
    subst₂ (λ a b → ¬ a ⊑ b) (sym (ct-φc-body bx)) (sym (ct-φc-body bx′)) (RestAt.apart RB N bx bx′ un un′ (nl-body eq nl) (nl-body eq′ nl′) ne)
  ... | bodyR eq bx | echoR refl sx′ u₀′ refl =
    subst₂ (λ a b → ¬ a ⊑ b) (sym (ct-φc-body bx)) (sym (ct-φc-echo sx′)) (proj₁ (c-apart-bs N bx un (nl-body eq nl) sx′ u₀′ (nl-echo sx′ nl′)))
  ... | echoR refl sx u₀ refl | bodyR eq′ bx′ =
    subst₂ (λ a b → ¬ a ⊑ b) (sym (ct-φc-echo sx)) (sym (ct-φc-body bx′)) (proj₂ (c-apart-bs N bx′ un′ (nl-body eq′ nl′) sx u₀ (nl-echo sx nl)))
  ... | echoR refl sx u₀ refl | echoR refl sx′ u₀′ refl =
    subst₂ (λ a b → ¬ a ⊑ b) (sym (ct-φc-echo sx)) (sym (ct-φc-echo sx′))
      (echo-apart N sx sx′ u₀ u₀′ (nl-echo sx nl) (nl-echo sx′ nl′) (λ e → ne (cong (_⊕ [ ix 0 ]) e)))
  ... | pinR refl _ refl | _ = ⊥-elim un
  ... | _ | pinR refl _ refl = ⊥-elim un′

  c-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {c u u*} → Fair (maps env) ρ N p p* c u u* → ∀ {k e} → TR (P N) k e → Unpinned e → ¬ Late′ N k
         → Order c u u* k (φ′ N k)
  c-twin N {c} {u} {u*} F {k} x un nl with row x
  ... | bodyR eq bx = subst (Order c u u* k) (sym (ct-φc-body bx)) (RestAt.twin RB N (fair-up N F) bx un (nl-body eq nl))
  ... | echoR {j} refl sx u₀ refl = subst (Order c u u* (j ⊕ [ ix 0 ])) (sym (ct-φc-echo sx)) (src-twin N F sx u₀ (nl-echo sx nl))
  ... | pinR refl _ refl = ⊥-elim un

  -- A source row's first child's put, seen from a fair pair: as the
  -- source row's image or its put, one label down, are.
  -- A source row's first child, seen from a pair fair to the source: as
  -- the source row is, one label down.
  -- Seen from a pair fair to the source, as the source's parts.
  src-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Fair (maps env) ρ N (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) true w w* → SrcParts N w w*
  src-fair N G = (λ zs′ zs* x un nl → proj₁ PS (ix 0 ∷ zs′) zs* x un nl tt) , (λ zs′ zs* x pt → proj₂ PS (ix 0 ∷ zs′) zs* x pt tt)
    where PS = RestAt.fair-apart RR N G

  -- Opaque: unfolded, it runs the source's listing at every consumer.
  opaque
    src-rows : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → SrcParts N w w*
             → ∀ {j e₀} zs′ zs* → σc N j e₀ → Unpinned e₀ → ¬ Rel.Late RS N j
             → Fair (maps env) ρ N w w* true (j ⊕ [ ix 0 ] ⊕ˡ zs′) (φσ N j ⊕ [ ix 0 ] ⊕ˡ zs*)
    src-rows N {w} {w*} G {j} zs′ zs* x un nl =
      subst (Fair (maps env) ρ N w w* true (j ⊕ [ ix 0 ] ⊕ˡ zs′)) (⊕ˡ-++ (Rel.φ RS N j) (zs N j) (ix 0 ∷ zs*))
        (proj₁ G zs′ (zs N j ++ ix 0 ∷ zs*) x un nl)

  -- A put the hot's map makes, one label down.
  src-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → SrcParts N w w* → ∀ {j e₀ l l′} zs′ zs* → σc N j e₀ → π (srcMap Rs N) j l′ → l ≡ l′ ⊕ [ ix 0 ]
          → Fair (maps env) ρ N w w* false (j ⊕ [ ix 0 ] ⊕ˡ zs′) (l ⊕ˡ zs*)
  src-put N G zs′ zs* x (l₀ , (pt , _) , refl) refl = proj₂ G zs′ (sub (reader* p*) ∷ ix 0 ∷ zs*) x pt

  -- At the row's image, the row unpinned and not late.
  src-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → SrcParts N w w* → ∀ {j e₀ l} zs′ zs* → σc N j e₀
          → l ≡ φ′ N (j ⊕ [ ix 0 ]) → Own (σc N) (Rel.Late RS N) (up (j ⊕ [ ix 0 ]))
          → Fair (maps env) ρ N w w* false (j ⊕ [ ix 0 ] ⊕ˡ zs′) (l ⊕ˡ zs*)
  src-img N {w} {w*} G {j} {e₀} {l} zs′ zs* x eq (e′ , x′ , u′ , nl′) =
    substᴾ {x = φσ N j ⊕ [ ix 0 ]} {y = l} (λ z → Fair (maps env) ρ N w w* false (j ⊕ [ ix 0 ] ⊕ˡ zs′) (z ⊕ˡ zs*)) (sym (trans eq (ct-φc-echo {N} {j} {e₀} x)))
      (fair-tf {Γ} {maps env} {ρ} {N} {w} {w*} {j ⊕ [ ix 0 ] ⊕ˡ zs′} {φσ N j ⊕ [ ix 0 ] ⊕ˡ zs*} (src-rows N {w} {w*} G {j} {e′} zs′ zs* x₀ u′ nl₀))
    where
      x₀ : σc N j e′
      x₀ = substᴾ {x = up (j ⊕ [ ix 0 ])} {y = j} (λ z → σc N z e′) (up-⊕ j (ix 0)) x′

      nl₀ : ¬ Rel.Late RS N j
      nl₀ = substᴾ {x = up (j ⊕ [ ix 0 ])} {y = j} (λ z → ¬ Rel.Late RS N z) (up-⊕ j (ix 0)) nl′

  src-parts : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → SrcParts N w w*
            → ∀ {j e₀ l} zs′ zs* → σc N j e₀ → Put′ N (j ⊕ [ ix 0 ]) l
            → Fair (maps env) ρ N w w* false (j ⊕ [ ix 0 ] ⊕ˡ zs′) (l ⊕ˡ zs*)
  src-parts N {w} {w*} G {j} {e₀} {l} zs′ zs* x pu = arms (proj₂ (if-f→ (echo-false x) pu))
    where
      arms : (l ≡ φ′ N (j ⊕ [ ix 0 ]) × Own (σc N) (Rel.Late RS N) (up (j ⊕ [ ix 0 ])))
             ⊎ (Σ Pos λ l′ → π (srcMap Rs N) (up (j ⊕ [ ix 0 ])) l′ × l ≡ l′ ⊕ [ ix 0 ])
           → Fair (maps env) ρ N w w* false (j ⊕ [ ix 0 ] ⊕ˡ zs′) (l ⊕ˡ zs*)
      arms (inj₁ (eq , o))         = src-img N G zs′ zs* x eq o
      arms (inj₂ (l′ , pl , eq))   = src-put N G zs′ zs* x (subst (λ z → π (srcMap Rs N) z l′) (up-⊕ j (ix 0)) pl) eq

  c-put-ahead : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair (maps env) ρ N p p* true u u* → ∀ {k e l} → TR (P N) k e → Put′ N k l → Ahead k l u u*
  c-put-ahead N F x pu with row x
  ... | bodyR eq bx          = RestAt.put-ahead RB N (fair-up N F) bx (proj₁ (if-t→ eq pu))
  ... | echoR refl sx _ refl = fair-ord (src-parts N (src-fair N (to-src F)) [] [] sx pu)
  ... | pinR refl sx refl    = fair-ord (src-parts N (src-fair N (to-src F)) [] [] sx pu)

  -- THE CONNECT'S PARTS SEEN FROM A PAIR: the body's rows as the body
  -- sees them, the source's first children as the source does.
  c-parts : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} {K : Pos → Set}
          → Parts (Ψ′ Rs) ρ′ Rb N w w* K → SrcParts N w w* → Parts (maps env) ρ ct-rel N w w* K
  c-parts N {w} {w*} {K} PB G = rows , puts
    where
      rows : ∀ {k e} zs′ zs* → TR (P N) k e → Unpinned e → ¬ Late′ N k → K k → Fair (maps env) ρ N w w* true (k ⊕ˡ zs′) (φ′ N k ⊕ˡ zs*)
      rows {k} zs′ zs* x un nl kk with row x
      ... | bodyR eq bx = subst (λ z → Fair (maps env) ρ N w w* true (k ⊕ˡ zs′) (z ⊕ˡ zs*)) (sym (ct-φc-body bx))
                            (fair-wk {t = λ N′ → hotOf (σ N′)} {ρ = ρ} (proj₁ PB zs′ zs* bx un (nl-body eq nl) kk))
      ... | echoR {j} refl sx u₀ refl =
        subst (λ z → Fair (maps env) ρ N w w* true (j ⊕ [ ix 0 ] ⊕ˡ zs′) (z ⊕ˡ zs*)) (sym (ct-φc-echo sx)) (src-rows N G zs′ zs* sx u₀ (nl-echo sx nl))
      ... | pinR refl _ refl = ⊥-elim un

      puts : ∀ {k e l} zs′ zs* → TR (P N) k e → Put′ N k l → K k → Fair (maps env) ρ N w w* false (k ⊕ˡ zs′) (l ⊕ˡ zs*)
      puts zs′ zs* x pu kk with row x
      ... | bodyR eq bx = fair-wk {t = λ N′ → hotOf (σ N′)} {ρ = ρ} (proj₂ PB zs′ zs* bx (proj₁ (if-t→ eq pu)) kk)
      ... | echoR refl sx _ refl = src-parts N G zs′ zs* sx pu
      ... | pinR refl sx refl    = src-parts N G zs′ zs* sx pu

  c-fair-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Fair (maps env) ρ N p p* true w w* → Parts (maps env) ρ ct-rel N w w* (λ _ → ⊤)
  c-fair-apart N F = c-parts N (RestAt.fair-apart RB N (fair-up N F)) (src-fair N (to-src F))

  c-fair-below : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e l ls l* ls*} → TR (P N) y e → T (shownᵇ e) → ¬ Late′ N y
               → Parts (maps env) ρ ct-rel N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
  c-fair-below N {y} {l = l} {ls} {l*} {ls*} x sh nl with row x
  ... | bodyR eq bx = subst (λ z → Parts (maps env) ρ ct-rel N (y ⊕ˡ (l ∷ ls)) (z ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)) (sym (ct-φc-body bx))
                        (c-parts N (RestAt.fair-below RB N {l = l} {ls} {l*} {ls*} bx sh (nl-body eq nl)) (echo-below N {l = l} {ls} {l*} {ls*} bx sh (nl-body eq nl)))
  ... | echoR refl _ _ refl = ⊥-elim sh
  ... | pinR refl _ refl    = ⊥-elim sh

  c-fair-mark : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e u u* w w*} → TR (P N) y e → T (shownᵇ e) → ¬ Late′ N y → y ⊑ u → φ′ N y ⊑ u*
              → Linked u u* → Twin u u* w w* → Fair (maps env) ρ N w w* true u u*
  c-fair-mark N {u* = u*} x sh nl yu φu L tw with row x
  ... | bodyR eq bx = fair-wk {t = λ N′ → hotOf (σ N′)} {ρ = ρ}
                        (RestAt.fair-mark RB N bx sh (nl-body eq nl) yu (subst (_⊑ u*) (ct-φc-body bx) φu) L tw)
  ... | echoR refl _ _ refl = ⊥-elim sh
  ... | pinR refl _ refl    = ⊥-elim sh

  -- A pinned row: the body's, as the body's pin; a source row's first
  -- child, as the source's.
  c-pin-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair (maps env) ρ N p p* true u u* → ∀ {k r l p′} → TR (P N) k (pin r) → Put′ N k l → TR (Q N) l (pin p′)
             → u* ≺ p′ → u ≺ r
  c-pin-fair N F x = pin-row F x (row x)
    where
      pin-body : ∀ {u u*} → Fair (maps env) ρ N p p* true u u* → ∀ {k r l p′} → βc N k (pin r)
               → Rel.Put Rb N k l × Σ _ (βc* N l) → TR (Q N) l (pin p′) → u* ≺ p′ → u ≺ r
      pin-body F′ bx (pt , _ , y₁) y lt =
        RestAt.pin-fair RB N (fair-up N F′) bx pt (subst (βc* N _) (sym (ct-func* y (ct-conn*← (Connecting.body y₁)))) y₁) lt

      pin-row : ∀ {u u*} → Fair (maps env) ρ N p p* true u u* → ∀ {k r l p′} → TR (P N) k (pin r) → Row N k (pin r)
              → Put′ N k l → TR (Q N) l (pin p′) → u* ≺ p′ → u ≺ r
      pin-row F′ _ (bodyR eq bx) pu = pin-body F′ bx (if-t→ eq pu)
      pin-row F′ _ (echoR _ _ _ ())
      pin-row F′ x′ (pinR refl sx refl) pu = c-pin-fair-src N F′ sx x′ pu

  ----------------------------------------------------------------------
  -- The connect's partners cut alike what its parts' do

  ZC : ℕ → Pos → Pos → Set₁
  ZC N z z* = EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N p p* (TR (P N)) (φ′ N) (Late′ N) z z*

  no-skip : ∀ {e : Ev B} → e ≡ skip → T (shownᵇ e) → ⊥
  no-skip refl ()

  no-pin : ∀ {e : Ev B} {r} → e ≡ pin r → T (shownᵇ e) → ⊥
  no-pin refl ()

  -- A shown connect row is a body row, its image the body's.
  shown-body : ∀ N {z z*} → (∀ {y e l ls l* ls*} → βc N y e → T (shownᵇ e) → ¬ Rel.Late Rb N y → ¬ z ⊑ y → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z
                              → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (Rel.φ Rb N y ⊕ˡ (l* ∷ ls*)) true z z*)
             → ∀ {y e l ls l* ls*} → TR (P N) y e → T (shownᵇ e) → ¬ Late′ N y → ¬ z ⊑ y → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z
             → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*
  shown-body N {z} {z*} f {y} {e} {l} {ls} {l*} {ls*} x sh nl nz lf with row x
  ... | bodyR eq bx    = subst (λ w → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (w ⊕ˡ (l* ∷ ls*)) true z z*) (sym (ct-φc-body bx)) (f {y} {e} {l} {ls} {l*} {ls*} bx sh (nl-body eq nl) nz lf)
  ... | echoR _ _ _ es = ⊥-elim (no-skip es sh)
  ... | pinR _ _ ep    = ⊥-elim (no-pin ep sh)

  -- A body pair: the scope's tail, and fair to the connect as to the body.
  βZ : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → BodyX N z z* → ZC N z z*
  βZ N {z} {z*} bX@((ec , b1 , b2 , b3) , _) =
    proj₂ ec
    , (λ {y} {e} {l} {ls} {l*} {ls*} → shown-body N (λ {y′} {e′} {l′} {ls′} {l*′} {ls*′} bx sh nl nz lf → fair-wk {t = λ N′ → hotOf (σ N′)} {ρ = ρ}
                    (b1 {y′} {e′} {l′} {ls′} {l*′} {ls*′} bx sh nl nz (free-up lf (λ {h} {e″} {x} {ys} → c-body-lane-free N bX {y′} {e′} {l′} {ls′} bx sh nl nz {h} {e″} {x} {ys}))))
                 {y} {e} {l} {ls} {l*} {ls*})
    , (λ F → b2 (fair-up N F))
    , (λ {w} {w*} F lf → fair-wk {t = λ N′ → hotOf (σ N′)} {ρ = ρ} (b3 (fair-up N F) (free-up lf (body-free F))))
    where
      -- Free of the body's scope's lanes: of the scope's, and of the
      -- source's hot's.
      free-up : ∀ {w} → LaneFree ρ N w z → (∀ {h e x ys} → Rows (hotOf (σ N)) h e → z ≡ h ⊕ˡ (sub x ∷ ys) → ¬ w ⊑ x) → LaneFree ρ′ N w z
      free-up lf hf (here refl) {h} {e} {x} {ys} r eq = hf {h} {e} {x} {ys} r eq
      free-up lf hf (there i) {h} {e} {x} {ys} r eq = lf i {h} {e} {x} {ys} r eq

      -- A pair fair to the connect is over no reader in the body: the
      -- reader under the connect, the pair beside it.
      body-free : ∀ {w w*} → Fair (maps env) ρ N p p* true w w* → ∀ {h e x ys} → Rows (hotOf (σ N)) h e → z ≡ h ⊕ˡ (sub x ∷ ys) → ¬ w ⊑ x
      body-free {w} F {h} {e} {x} {ys} r eq wx with ⊑-cmp w (p ⊕ [ ix 0 ]) wx (c-body-lane-in N bX {h} {e} {x} {ys} r eq)
      ... | inj₂ pw = proj₁ (proj₂ (proj₂ (proj₂ (fair-ord F)))) (⊑-trans {p} {p ⊕ [ ix 0 ]} {w} (⊑-snoc⁺ p) pw)
      ... | inj₁ wp with ⊑-snoc p wp
      ...   | inj₁ w⊑p = proj₁ (proj₂ (proj₂ (fair-ord F))) w⊑p
      ...   | inj₂ refl = proj₁ (proj₂ (proj₂ (proj₂ (fair-ord F)))) (⊑-snoc⁺ p)

  -- A source pair: fair to the connect as to the source.
  σZ : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → CP.IS.Between N z z* → SrcX N z z* → ZC N z z*
  σZ N m m* btw x@(ec , s1 , s2 , s3) =
    ec , (λ {y} {e} {l} {ls} {l*} {ls*} → shown-body N (λ {y′} {e′} {l′} {ls′} {l*′} {ls*′} → c-body-src-fair N m m* btw x {y′} {e′} {l′} {ls′} {l*′} {ls*′}) {y} {e} {l} {ls} {l*} {ls*})
       , (λ F → s2 (to-src F)) , (λ F lf → s3 (to-src F) lf)

  -- THE CONNECT'S PAIR CUTS ITS SCOPE ALIKE: aligned there.
  c-env-p : ∀ N ⦃ _ : OkAt Sp N ⦄ → EnvCut (maps env) ρ N p p*
  c-env-p N = env-cut (maps env) ρ N (λ {X} i → al {X} i N) (λ {X} i {h} {e} → c-skip-p N {X} i {h} {e}) (λ {X} i {h} {e} {l} → c-put-p N {X} i {h} {e} {l})

  -- THE CONNECT TWIN TO EVERY ROW IN SCOPE NOT OVER IT.
  al-p : ∀ N ⦃ _ : OkAt Sp N ⦄ {X} (i : X ∈ Γ) {h e} → Rows (lookup (ρ N) i) h e → Unpinned e → ¬ late (maps env i N) h → ¬ h ⊑ p
       → Order true p p* h (ψ (maps env i N) h)
  al-p N i {h} {e} x un nl nh = lvl-twin (cut (al i N) x un nl) (c-skip-p N i x un nl) nh (c-img-up N i x un nl nh)

  -- WHAT THE CONNECT IS FAIR TO IS FAIR TO IT, over none of its lanes'
  -- readers.
  c-back-p : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Fair (maps env) ρ N p p* true w w* → LaneFree ρ N w p → Fair (maps env) ρ N w w* true p p*
  c-back-p N F = fair-flip F (proj₁ (lk N)) (λ {X} i {h} {e} → al-p N {X} i {h} {e})

  -- THE CONNECT'S ROWS NOT UNDER IT SEE IT FAIR.
  c-rows-p : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e l ls l* ls*} → TR (P N) y e → T (shownᵇ e) → ¬ Late′ N y → ¬ p ⊑ y → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) p
           → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true p p*
  c-rows-p N {y} {e} {l} {ls} {l*} {ls*} x sh nl np lf =
    fair (c-rows-tw N x sh nl np) (proj₁ (lk N)) (λ {X} i {h} {e′} → al-p N {X} i {h} {e′})
      (λ _ {X} i {h} {e′} {x′} {ys} → c-sub-p N {X} i {h} {e′} {x′} {ys})
      (λ _ {X} i {h} {e′} {x′} {ys} {x*} {ys*} r eq eq* → c-rows-sub N {y} {e} {l} {ls} {l*} {ls*} x sh nl np lf i {h} {e′} {x′} {ys} {x*} {ys*} r eq eq*)
      (λ _ {X} i {h} {e′} {v} {ys} → c-rows-lane-at N {y} {e} {l} {ls} {l*} {ls*} x sh nl np {X} i {h} {e′} {v} {ys})
      (λ _ {X} i {h} {e′} {v} {ys} {v*} {ys*} → c-rows-lane-fair N {y} {e} {l} {ls} {l*} {ls*} x sh nl np {X} i {h} {e′} {v} {ys} {v*} {ys*})

  pZ : ∀ N ⦃ _ : OkAt Sp N ⦄ → ZC N p p*
  pZ N = c-env-p N , (λ {y} {e} {l} {ls} {l*} {ls*} → c-rows-p N {y} {e} {l} {ls} {l*} {ls*}) , (λ F → fair-ord F) , c-back-p N

  c-bcorr-env : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (P N)) (Late′ N)) (φ′ N) (OwnPut (TR (P N)) (Put′ N)) (ct-bd N) (ct-bd* N) (ZC N)
  c-bcorr-env N = SubX.restrict
    (λ { (e , x , un , nl) → inj₁ (e , ct-conn→ x , un , nl) })
    (λ { ((e , x) , pl) → inj₁ ((e , ct-conn→ x) , pl) })
    (λ bd → bd) (λ bd → bd) (λ bd → bd) (λ bd → bd)
    (CX.PairX.conn-corrX N (SrcX N) (ct-src-bcorr N) (BodyX N) (ct-body-pins N) (ZC N)
      (λ {z} {z*} → body-cut {N} {z} {z*}) (βZ N) (σZ N) (pZ N)
      (λ {k} {e} → ct-φc-body {N} {k} {e}) (λ {k} {e} → ct-φc-echo {N} {k} {e}) (λ ())
      (λ {k} {e} → ct-late-body {N} {k} {e}) (λ {k} {e} → ct-late-echo {N} {k} {e})
      (λ {k} {e} {l} → ct-put-split {N} {k} {e} {l}) (λ {k} {z*} → ct-img-off {N} {k} {z*}) (λ {k} → ct-img-after {N} {k})
      (λ {k} {e} {l} {z*} → ct-put-off {N} {k} {e} {l} {z*})
      (λ {b} {g} {y} {e} → ct-gap-src {N} {b} {g} {y} {e}) (λ {b} {g} {y} {e} → ct-gap-src* {N} {b} {g} {y} {e})
      (λ {b} {q} {y} {e} → ct-held-src {N} {b} {q} {y} {e}) (λ {b} {q} {y} {e} → ct-held-src* {N} {b} {q} {y} {e})
      (λ {b} {q} {y} {e} → ct-held-body {N} {b} {q} {y} {e})
      (λ {z} {z*} → ct-body-src {N} {z} {z*}) (λ {z} {z*} → ct-body-src-put {N} {z} {z*}) (λ {z} {z*} → ct-body-src-put← {N} {z} {z*})
      (λ {c} → ct-end→ {N} {c}) (λ {c*} → ct-end← {N} {c*})
      (λ {k} {e} → ct-rows-after {N} {k} {e}) (λ ()))

  -- Typed by the table's own name, not the opened copy: the copy's head
  -- differs, so a caller would compare the two records field by field.
  conn-order : Rest (maps env) ρ (Conn.ConnTab.ct-rel n s b ρ uρ ρι ρ* uρ* env p p* a a* Rs Ob)
  conn-order = record
    { linked = c-linked ; cuts = c-cuts ; seen = c-seen ; bcorr-env = c-bcorr-env
    ; apart = c-apart ; put-apart = c-put-apart ; put-past = c-put-past ; twin = c-twin
    ; put-ahead = c-put-ahead ; pin-fair = c-pin-fair ; fair-below = c-fair-below ; fair-apart = c-fair-apart
    ; fair-mark = c-fair-mark }
