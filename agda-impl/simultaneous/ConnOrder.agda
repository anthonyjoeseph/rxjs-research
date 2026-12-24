{-# OPTIONS --guardedness #-}

-- THE CONNECT'S ORDER FACTS (`conn-order`): its rows' (`ConnRows`), and
-- its partners' pairs.  A boundary of the source's is seen from the
-- body as from any part of the source's scope; a body's, from the
-- source's rows' first children; and the connect itself, partnered with
-- the elaborated one, cuts its own rows as its second child would, no
-- row of either under it reaching so far (`ConnLow`).
module simultaneous.ConnOrder where

open import Data.List using ([]; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (true; T)
open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; _+_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (n≮n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (mk⇔; _⇔_; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; subst; sym)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh; <ᵖ-part; ix-<)
open import denotation.EmissionSet using (Ev; out; end; Unpinned; _≺_; _≼_; module Connecting)
open import denotation.Laws.Modulus using (≺-ext; ≺-≼-≺; ≼-≺-≺; ≺-trans; ≺→≼; ≺-irrefl; ≺-absurd)
open import denotation.Laws.Worlds using (module InvAt; inW; W⁼; Hots; _⊑_; ⊑-≼; ⊑-trans; ⊑-snoc; ⊑-snoc⁺)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf; ends; rows)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Listing using (UncutEnv; listC-ok)
open import simultaneous.TableCorr using (Rel; module Rel; OkAt; Corr; module Corr)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.TableRows using (proper⊆)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.Horizon using (module Cuts; sub-between)
open import simultaneous.HorizonCorr using (module Inter; module SubX; Own; OwnPut)
open import simultaneous.HorizonConn using (Mark)
open import simultaneous.TablePos using (twin-ext; Ren; π; Lvl; Placed; shownᵇ; Alike; alike; cut; cut-put; Twin; _⊕ˡ_; ⊕ˡ-++; ⊑-⊕ˡ; ord-down; other; under-past)
open import simultaneous.TableDen using (Aligned; AlignedAt; Admits; admits-step; tab-at; den)
open import simultaneous.TableFair using (LinkedOn; BdFair; bdFair; Fair; Good; back; Parts; Seated; free; leads; fair-wk; fair-ord; seat-of; seat-view)
open import simultaneous.TableEnv using (Rest; RestAt; Out; EnvR; maps; lw; lw*; EnvCut; PutPast; relMap)
open import simultaneous.TableHot using (reader*; module ConnEnv)
open import simultaneous.PosDown using (before-lane; lvl-sub*; lvl-dn*; pl-sub*; down)
open import simultaneous.CutAlike using (pl-dn; lvl-placed; env-cut)
open import simultaneous.SibFair using (sib-fair; sib-off)
open import simultaneous.ConnLow using (low-child; low-body)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnRecord using (module ConnRec)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.ConnPast using (module ConnPas)
open import simultaneous.ConnStable using (module ConnStab)
open import simultaneous.ConnCorr using (module ConnCor)
open import simultaneous.ConnRows using (module ConnRow)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; elab; annotate)

-- Shown, so unpinned.
shown-un : ∀ {X : Set} {e : Ev X} → T (shownᵇ e) → Unpinned e
shown-un {e = out _} _ = tt
shown-un {e = end}   _ = tt

-- What lies under an earlier child lies before a later one.
under-first : ∀ {q y} i j → i < j → (q ⊕ [ ix i ]) ⊑ y → y ≺ (q ⊕ [ ix j ])
under-first {q} {y} i j lt = under-past {q ⊕ [ ix i ]} {q ⊕ [ ix j ]} {y} (sib-off q (λ { refl → n≮n i lt })) (Equivalence.from T-≡ (<ᵖ-part q [] [] (ix-< lt)))

-- Two rows past a pair, under both of it or neither: twin to it where
-- twin to its later children.
past-over : ∀ {q q* y y*} → Twin (q ⊕ [ ix 2 ]) (q* ⊕ [ ix 2 ]) y y* → (q ⊑ y → y ≺ (q ⊕ [ ix 2 ])) → q* ≼ y* → q ⊑ y → q* ⊑ y*
past-over {q} {q*} {y} {y*} (o , _ , _ , _ , nq , _) lo p≼ qy =
  sub-between (⊑-snoc⁺ q*) p≼ (≺→≼ {y*} {q* ⊕ [ ix 2 ]} (other {q* ⊕ [ ix 2 ]} {y*} nq (λ h → ≺-absurd {y} {q ⊕ [ ix 2 ]} (lo qy) (Equivalence.from o h))))

past-twin : ∀ {q q* y y*} → Twin (q ⊕ [ ix 2 ]) (q* ⊕ [ ix 2 ]) y y* → q ≺ y → ¬ q ⊑ y → q* ≺ y* → ¬ q* ⊑ y* → Twin q q* y y*
past-twin {q} {q*} {y} {y*} (_ , i , _) lt nq lt* nq* =
  mk⇔ (λ _ → lt*) (λ _ → lt)
  , mk⇔ (λ e → trans (sym (inst-⊕ q* [ ix 2 ])) (Equivalence.to i (trans (inst-⊕ q [ ix 2 ]) e)))
        (λ e → trans (sym (inst-⊕ q [ ix 2 ])) (Equivalence.from i (trans (inst-⊕ q* [ ix 2 ]) e)))
  , nq , (λ yq → ⊑-≼ yq lt) , nq* , (λ yq → ⊑-≼ yq lt*)

module ConnOrd {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp)
  (Ob : Out n b (ConnEnv.ρ′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (ConnEnv.uρ′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (ext ρι)
            (ConnEnv.ρ*′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (ConnEnv.uρ*′ n s ρ uρ ρι ρ* uρ* env p p* a a*)
            (ConnEnv.Ψ′ n s ρ uρ ρι ρ* uρ* env p p* a a* Rs) Sp
            (ConnEnv.D′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (ConnEnv.D*′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]))
  (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open Conn n s b ρ uρ ρι ρ* uρ* env p p* a a* using (P; Q; module ConnTab)
  open ConnTab Rs Ob al lk
  open ConnRec n s b ρ uρ ρι ρ* uρ* env p p* a a* Rs Ob al lk using (ct-rel; ct-owes)
  open ConnFair n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk using (A0; A0*; A1; A1*; zs; up; free-up; to-src; fair-up; ct-sib-fair; src-good; body-good)
  open ConnPas n s b ρ uρ ρι ρ* uρ* env p p* a a* Rs Ob al lk
    using (RB; RR; ez; zs*; Fair₀; row₁; from-body; mark-under; src-seen; body-over; ct-body-src; ct-body-src-put; ct-body-src-put←; ct-body-pins)
  open ConnStab n s b ρ uρ ρι ρ* uρ* env p p* a a* Rs Ob al lk using (sib-free; img-⊑)
  open ConnCor n s b ρ uρ ρι ρ* uρ* env p p* a a* Rs Ob al lk using (OwnC; bodyC; echoC; own-c)
  open ConnRow n s b ρ uρ ρι ρ* uρ* env p p* a a* Rs Ob al lk

  ----------------------------------------------------------------------
  -- Each shown row, a body row, cutting the hots as the body's does; and
  -- a pair before the connect cutting its rows alike

  c-cuts : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → T (shownᵇ e) → AlignedAt (maps env) ρ N k (φ′ N k)
  c-cuts N x sh with ct-conn→ x
  ... | Connecting.body bx      = subst (AlignedAt (maps env) ρ N _) (sym (ct-φc-body bx)) (λ i → RestAt.cuts RB N bx sh (there i))
  ... | Connecting.burst _ _    = ⊥-elim sh
  ... | Connecting.echo _ _ _ _ = ⊥-elim sh
  ... | Connecting.kept _ _ _ _ = ⊥-elim sh

  -- A pair before the connect, cutting it alike: before the source too,
  -- so it cuts the source's rows, and so the new hot's, alike; in the
  -- body's scope, before the body, so it cuts the body's rows alike.

  module Seen (N : ℕ) ⦃ _ : OkAt Sp N ⦄ {q q*} (al₀ : AlignedAt (maps env) ρ N q q*) (lv : Lvl q q* p p*) (qp : q ≺ p) where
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
      (λ { x (l , pr , _ , refl) → pl-sub* (cut-put srcS (src-row N x) pr)
             (≺-≼-≺ {q*} {p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]} {l} q11* (Rel.after* RS (proj₂ (proj₂ pr)))) (zs* N l) })
      (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p ⊕ [ ix 1 ]} {k = k} {v = v} {ys = ys} q1 (Rel.after RS (src-row N x)) eq))

    alB : AlignedAt (Ψ′ Rs) ρ′ N q q*
    alB (here refl) = hotS
    alB (there i)   = al₀ i

    bodyS : Alike (relMap Rb N) (βc N) q q*
    bodyS = RestAt.seen RB N alB (down lv qp qp* [ ix 0 ] [ ix 0 ]) (≺-trans {q} {p} {p ⊕ [ ix 0 ]} qp (≺-ext p []))

    -- A source row not late, its first child against its image's.
    src-lvl : ∀ {j e₀} → σc N j e₀ → Unpinned e₀ → ¬ Rel.Late RS N j → Lvl q q* (j ⊕ [ ix 0 ]) (φσ N j ⊕ [ ix 0 ])
    src-lvl {j} x un nl =
      lvl-sub* (lvl-sub* (lvl-dn* (cut srcS x un nl) (qj x) [ ix 0 ]) (qj* x un nl) (zs N j))
        (≺-≼-≺ {q*} {Rel.φ RS N j} {φσ N j} (qj* x un nl) (⊑-≼ (⊑-⊕ˡ (Rel.φ RS N j) (zs N j)))) [ ix 0 ]

    c-cut : ∀ {k l} → OwnC N k l → Lvl q q* k l
    c-cut (bodyC x un nl) = cut bodyS x un nl
    c-cut (echoC x un nl) = src-lvl x un nl

    -- A source row put on an elaborated source row, both labels down.
    src-dn : ∀ {j e₀ l} → σc N j e₀ → Rel.Put RS N j l → ∀ {e*} → σe N l e* → ∀ ys → Placed q q* (j ⊕ [ ix 0 ]) (l ⊕ˡ ys)
    src-dn {j} {l = l} x pt y ys =
      pl-sub* (pl-dn (cut-put srcS x (pt , _ , y)) (qj x) (ix 0)) (≺-≼-≺ {q*} {p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]} {l} q11* (Rel.after* RS y)) ys

    -- A source row's put, one label down.
    src-put : ∀ {j e₀ l′} → σc N j e₀ → Pσ N j l′ → Placed q q* (j ⊕ [ ix 0 ]) (l′ ⊕ [ ix 0 ])
    src-put x (inj₁ (refl , (_ , x′ , u′ , nl′))) = lvl-placed (src-lvl x′ u′ nl′)
    src-put {j} x (inj₂ (inj₁ (_ , _ , l , (pt , _ , y) , _ , refl))) =
      subst (Placed q q* (j ⊕ [ ix 0 ])) (⊕ˡ-++ l (zs* N l) [ ix 0 ]) (src-dn x pt y (zs* N l ++ [ ix 0 ]))
    src-put x (inj₂ (inj₂ (_ , _ , _ , _ , pt , y , refl))) = src-dn x pt y (ix 0 ∷ ix 0 ∷ [])

    c-put : ∀ {k l} → PutC N k l → Placed q q* k l
    c-put (bodyP x pl y) = cut-put bodyS x (pl , _ , y)
    c-put (echoP sx ps)  = src-put sx ps

  c-seen : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt (maps env) ρ N q q* → Lvl q q* p p* → q ≺ p → Alike (relMap ct-rel N) (TR (P N)) q q*
  c-seen N al₀ lv qp = alike (λ x un nl → Seen.c-cut N al₀ lv qp (own-c x un nl)) (λ { x (pl , _) → Seen.c-put N al₀ lv qp (put-c x pl) })
    (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p} {k = k} {v = v} {ys = ys} qp (Rel.after ct-rel x) eq))

  -- A put past every earlier shown row's image: a shown row is the body's.
  c-put-past : ∀ N ⦃ _ : OkAt Sp N ⦄ → PutPast ct-rel N
  c-put-past N {k} {e} {k′} {_} {l} x sh nl x′ (pu , _) lt with ct-conn→ x
  ... | Connecting.burst _ _    = ⊥-elim sh
  ... | Connecting.echo _ _ _ _ = ⊥-elim sh
  ... | Connecting.kept _ _ _ _ = ⊥-elim sh
  ... | Connecting.body bx = subst (_≺ l) (sym (ct-φc-body bx)) (past {k′} {l} (put-c x′ pu) lt)
    where
      nlb = λ lb → nl (ct-late-body bx lb)

      past : ∀ {k′ l′} → PutC N k′ l′ → k ≺ k′ → Rel.φ Rb N k ≺ l′
      past {k₁} {l₁} (bodyP {e = e₁} bx′ pl y) lt′ = RestAt.put-past RB N {k} {e} {k₁} {e₁} {l₁} bx sh nlb bx′ (pl , _ , y) lt′
      past (echoP {j} {l₀ = l₀} sx ps) lt′ = past-echo N {j} {l₀ = l₀} {k} sx ps bx (shown-un sh) nlb lt′

  ----------------------------------------------------------------------
  -- A partner's pair, fair to the connect's rows

  Bd₀ : ℕ → Pos → Pos → Set₁
  Bd₀ N z z* = BdFair (maps env) ρ N p p* (TR (P N)) (φ′ N) (Late′ N) z z*

  ZC : ℕ → Pos → Pos → Set₁
  ZC N z z* = EnvCut (maps env) ρ N z z* × Bd₀ N z z*

  Below : ℕ → Pos → Pos → Set₁
  Below N z z* = ∀ {y m} → OwnC N y m → ¬ z ⊑ y → ∀ l ls l* ls* → Fair₀ N (y ⊕ˡ (l ∷ ls)) (m ⊕ˡ (l* ∷ ls*)) true z z*

  -- A SOURCE BOUNDARY'S.
  src-over : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (Rel.Bd RS N) z → SrcX N z z* → ∀ {y m} → OwnC N y m → z ⊑ y → z* ⊑ m
  src-over N {z} {z*} m sX (bodyC x un nl) zy = body-over N {z} {z*} m sX x un nl zy
  src-over N {z} {z*} m (mkSrcX _ bf) (echoC {j} x un nl) zy with ⊑-snoc j zy
  ... | inj₁ zj   = ⊑-trans (BdFair.over bf (_ , x , un , nl) zj) (⊑-trans (img-⊑ N j) (⊑-snoc⁺ (φσ N j)))
  ... | inj₂ refl = let (_ , _ , bd , zb) = mark-under {N} {z} m in ⊥-elim (Cuts.Bounded.gap (Rel.bounded RS) bd x (⊑-trans (⊑-snoc⁺ j) zb))

  src-below : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → SrcX N z z* → Below N z z*
  src-below N sX (bodyC x un nl) nz l ls l* ls* = fair-wk (seen-under N x un nl (src-seen N sX) nz l ls l* ls*)
  src-below N {z} {z*} (mkSrcX _ bf) (echoC {j} x un nl) nz l ls l* ls* =
    subst (λ w* → Fair₀ N (j ⊕ˡ (ix 0 ∷ l ∷ ls)) w* true z z*) (img-walk N j (ix 0 ∷ l* ∷ ls*))
      (BdFair.below bf (_ , x , un , nl) (λ zj → nz (⊑-trans zj (⊑-snoc⁺ j))) (ix 0) (l ∷ ls) (sub (reader* p*)) (ez N j ++ ix 0 ∷ l* ∷ ls*))

  src-bd : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (Rel.Bd RS N) z → SrcX N z z* → Bd₀ N z z*
  src-bd N {z} {z*} m sX@(mkSrcX _ bf) = bdFair
    (λ (_ , x , un , nl) → src-over N {z} {z*} m sX (own-c x un nl))
    (λ (_ , x , un , nl) → src-below N sX (own-c x un nl))
    (λ F fr → BdFair.ords bf (to-src F) fr)
    (λ G → BdFair.apart bf (src-good N G))
    (BdFair.hots bf)

  σZ : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (Rel.Bd RS N) z → Mark (ct-ann-bd* N) z* → CP.IS.Between N z z* → SrcX N z z* → ZC N z z*
  σZ N {z} {z*} m _ _ sX@(mkSrcX ec _) = ec , src-bd N {z} {z*} m sX

  -- A BODY BOUNDARY'S: over no source row's first child, which the body
  -- sees as another part's.
  body-bd-over : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → BodyX N z z* → ∀ {y m} → OwnC N y m → z ⊑ y → z* ⊑ m
  body-bd-over N (mkBodyX _ bf _ _) (bodyC x un nl) zy = BdFair.over bf (_ , x , un , nl) zy
  body-bd-over N (mkBodyX _ bf _ _) (echoC x un nl) zy =
    ⊥-elim (proj₁ (proj₂ (proj₂ (proj₂ (BdFair.ords bf (row₁ N (from-body N) x un nl tt [] []) (inj₂ (tt , echo-fresh N x [])))))) zy)

  body-bd-below : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → BodyX N z z* → Below N z z*
  body-bd-below N (mkBodyX _ bf _ _) (bodyC x un nl) nz l ls l* ls* = fair-wk (BdFair.below bf (_ , x , un , nl) nz l ls l* ls*)
  body-bd-below N (mkBodyX _ bf _ _) (echoC x un nl) _ l ls l* ls*  = fair-wk (BdFair.apart bf (echo-good N x un nl (l ∷ ls) (l* ∷ ls*)))

  body-bd : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → BodyX N z z* → Bd₀ N z z*
  body-bd N {z} {z*} bX@(mkBodyX _ bf _ _) = bdFair
    (λ (_ , x , un , nl) → body-bd-over N bX (own-c x un nl))
    (λ (_ , x , un , nl) → body-bd-below N bX (own-c x un nl))
    (λ F fr → BdFair.ords bf (fair-up N F) (free-up N (to-src F) fr))
    (λ G → fair-wk (BdFair.apart bf (body-good N G)))
    (λ i → BdFair.hots bf (there i))

  βZ : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → BodyX N z z* → ZC N z z*
  βZ N bX@(mkBodyX ec _ _ _) = proj₂ ec , body-bd N bX

  ----------------------------------------------------------------------
  -- The connect's own pair: a live row under it lies before its second
  -- child, and so does an image, so the two lie under it together

  src-row* : ∀ N {h} {e : Ev (AIE A)} → Rows (hotOf (σ* N)) h e → σc* N h e
  src-row* N x = σ* N , proj₁ (proj₂ (listC-ok (3 + N) n (annotate (elab ρι s)) (uρ* N) (p* ⊕ [ ix 1 ]))) , proper⊆ (ends (rows (σ* N))) (rows (σ* N)) x

  c-low : ∀ N {y m} → OwnC N y m → p ⊑ y → y ≺ (p ⊕ [ ix 2 ])
  c-low N (bodyC x _ _) py
    with low-body (lw env) hD a N (λ r → inW (InvAt.world (tab-at n s uρ (lw env) (admits-step (lw env) a) N) (src-row N r))) (inW (InvAt.world (tab-at n b uρ′ D′ body-ad N) x)) py
  ... | inj₁ u = under-first 0 2 (s≤s z≤n) u
  ... | inj₂ u = under-first 1 2 (s≤s (s≤s z≤n)) u
  c-low N (echoC {j} x _ _) py with ⊑-snoc j py
  ... | inj₂ refl = ⊥-elim (≺-irrefl {p} (src-after x))
  ... | inj₁ pj   = under-first 1 2 (s≤s (s≤s z≤n)) (⊑-trans (low-child (lw env) a 1 N (inW (InvAt.world (tab-at n s uρ (lw env) (admits-step (lw env) a) N) x)) pj) (⊑-snoc⁺ j))

  ann-world : ∀ N {k e} → σc* N k e → W⁼ (Hots (den (lw* env) N)) (p* ⊕ [ ix 1 ]) k
  ann-world N y = inW (InvAt.world (tab-at n (annotate (elab ρι s)) uρ* (lw* env) (admits-step (lw* env) a*) N) y)

  body-low* : ∀ N {k e} → βc* N k e → p* ⊑ k → k ≺ (p* ⊕ [ ix 2 ])
  body-low* N y py with low-body (lw* env) hD* a* N (λ r → ann-world N (src-row* N r)) (inW (InvAt.world (tab-at n (elab (ext ρι) b) uρ*′ D*′ body-ad* N) y)) py
  ... | inj₁ u = under-first 0 2 (s≤s z≤n) u
  ... | inj₂ u = under-first 1 2 (s≤s (s≤s z≤n)) u

  c-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {y m} → OwnC N y m → p ≺ y × p* ≺ m
  c-after N (bodyC {k} x un nl) =
    ≺-≼-≺ {p} {A0} {k} (≺-ext p []) (Rel.after Rb x) , ≺-≼-≺ {p*} {A0*} {Rel.φ Rb N k} (≺-ext p* []) (Rel.after-φ Rb x un nl)
  c-after N (echoC {j} x un nl) = src-after x ,
    ≺-≼-≺ {p*} {φσ N j} {φσ N j ⊕ [ ix 0 ]}
      (≺-≼-≺ {p*} {Rel.φ RS N j} {φσ N j}
        (≺-≼-≺ {p*} {A1*} {Rel.φ RS N j} (≺-trans {p*} {p* ⊕ [ ix 1 ]} {A1*} (≺-ext p* []) (≺-ext (p* ⊕ [ ix 1 ]) [])) (Rel.after-φ RS x un nl))
        (⊑-≼ (img-⊑ N j)))
      (⊑-≼ (⊑-snoc⁺ (φσ N j)))

  c-low* : ∀ N ⦃ _ : OkAt Sp N ⦄ {y m} → OwnC N y m → p* ⊑ m → m ≺ (p* ⊕ [ ix 2 ])
  c-low* N (bodyC {k} x un nl) pm with Corr.row→ (Rel.corr Rb N) x un
  ... | inj₁ ((_ , y , _) , _) = body-low* N y pm
  ... | inj₂ (_ , lt , _)      = ⊥-elim (nl lt)
  c-low* N (echoC {j} x un nl) pm with ⊑-snoc (φσ N j) pm
  ... | inj₂ eq = ⊥-elim (≺-irrefl {p*} (subst (p* ≺_) (sym eq) (proj₂ (c-after N (echoC x un nl)))))
  ... | inj₁ pj = under-first 1 2 (s≤s (s≤s z≤n)) (⊑-trans (low-child (lw* env) a* 1 N (ann-world N (proj₁ (proj₂ (φσ-row x un nl)))) pj) (⊑-snoc⁺ (φσ N j)))

  second-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {y m} → OwnC N y m → Twin (p ⊕ [ ix 2 ]) (p* ⊕ [ ix 2 ]) y m
  second-twin N o = o-twin N (ct-sib-fair N {2} (λ ())) (sib-fair (proj₁ (lk N)) (seat-of lk N) {0} {2} (λ ()) [] []) (sib-free N) o

  p-over : ∀ N ⦃ _ : OkAt Sp N ⦄ {y m} → OwnC N y m → p ⊑ y → p* ⊑ m
  p-over N {y} {m} o = past-over {p} {p*} {y} {m} (second-twin N o) (c-low N o) (≺→≼ {p*} {m} (proj₂ (c-after N o)))

  p-over← : ∀ N ⦃ _ : OkAt Sp N ⦄ {y m} → OwnC N y m → p* ⊑ m → p ⊑ y
  p-over← N {y} {m} o = past-over {p*} {p} {m} {y} (swap (second-twin N o)) (c-low* N o) (≺→≼ {p} {y} (proj₁ (c-after N o)))
    where
      swap : ∀ {u u* w w*} → Twin u u* w w* → Twin u* u w* w
      swap (o′ , i , c , d , c* , d*) = mk⇔ (Equivalence.from o′) (Equivalence.to o′) , mk⇔ (Equivalence.from i) (Equivalence.to i) , c* , d* , c , d

  p-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {y m} → OwnC N y m → ¬ p ⊑ y → Twin p p* y m
  p-twin N {y} {m} o np = past-twin {p} {p*} {y} {m} (second-twin N o) (proj₁ (c-after N o)) np (proj₂ (c-after N o)) (λ h → np (p-over← N o h))

  p-below : ∀ N ⦃ _ : OkAt Sp N ⦄ → Below N p p*
  p-below N {y} {m} o np l ls l* ls* =
    seat-view (seat-of lk N) (proj₁ (lk N)) (twin-ext {p} {p*} {y} {m} [] [] (l ∷ ls) (l* ∷ ls*) (p-twin N o np))
      (λ {x} {x*} F fr → ord-down {true} {x} {x*} {y} {m} (l ∷ ls) (l* ∷ ls*) (c-twin N F (inj₂ (tt , fr)) o))

  pZ : ∀ N ⦃ _ : OkAt Sp N ⦄ → ZC N p p*
  pZ N = env-cut (maps env) ρ N (λ i → al i N) , bdFair
    (λ (_ , x , un , nl) → p-over N (own-c x un nl))
    (λ (_ , x , un , nl) → p-below N (own-c x un nl))
    (λ F _ → fair-ord F) back
    (λ i l ph → ⊥-elim (leads (free (seat-of lk N)) i l ph))

  ----------------------------------------------------------------------
  -- The record

  c-bcorr-env : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (P N)) (Late′ N)) (φ′ N) (OwnPut (TR (P N)) (Put′ N)) (ct-bd N) (ct-bd* N) (ZC N)
  c-bcorr-env N = SubX.restrict
    (λ { (e , x , un , nl) → inj₁ (e , ct-conn→ x , un , nl) })
    (λ { ((e , x) , pl) → inj₁ ((e , ct-conn→ x) , pl) })
    (λ bd → bd) (λ bd → bd) (λ bd → bd) (λ bd → bd)
    (CX.PairX.conn-corrX N (SrcX N) (ct-src-bcorr N) (BodyX N) (ct-body-pins N) (ZC N)
      (λ {z} {z*} → body-cut {N} {z} {z*}) (βZ N) (σZ N) (pZ N)
      (ct-owes N)
      (λ {b} {g} {y} {e} → ct-gap-src {N} {b} {g} {y} {e}) (λ {b} {g} {y} {e} → ct-gap-src* {N} {b} {g} {y} {e})
      (λ {b} {q} {y} {e} → ct-held-src {N} {b} {q} {y} {e}) (λ {b} {q} {y} {e} → ct-held-src* {N} {b} {q} {y} {e})
      (λ {b} {q} {y} {e} → ct-held-body {N} {b} {q} {y} {e})
      (λ {z} {z*} → ct-body-src {N} {z} {z*}) (λ {z} {z*} → ct-body-src-put {N} {z} {z*}) (λ {z} {z*} → ct-body-src-put← {N} {z} {z*}))

  own-parts : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} {K K′ : Pos → Set} → (∀ {j} → K (j ⊕ [ ix 0 ]) → K′ j) → BParts N w w* K → EParts N w w* K′
            → Parts (maps env) ρ ct-rel N w w* K
  own-parts N t PB G = (λ zs′ zs″ x un nl k → o-part N t PB G (own-c x un nl) k zs′ zs″) , (λ zs′ zs″ x pl k → p-part N t PB G (put-c x pl) k zs′ zs″)

  -- Typed by the table's own name, not the opened copy: the copy's head
  -- differs, so a caller would compare the two records field by field.
  conn-order : Rest (maps env) ρ (ConnRec.ct-rel n s b ρ uρ ρι ρ* uρ* env p p* a a* Rs Ob al lk)
  conn-order = record
    { linked     = λ N x un nl → o-linked N (own-c x un nl)
    ; cuts       = c-cuts
    ; seen       = c-seen
    ; bcorr-env  = c-bcorr-env
    ; apart      = λ N x x′ un un′ nl nl′ → o-apart N (own-c x un nl) (own-c x′ un′ nl′)
    ; put-apart  = λ N x pl x′ un nl → p-apart N (put-c x pl) (own-c x′ un nl)
    ; put-past   = c-put-past
    ; twin       = λ N F fr x un nl → c-twin N F fr (own-c x un nl)
    ; put-ahead  = λ N F nu x pl → p-ahead N F nu (put-c x pl)
    ; pin-fair   = c-pin-fair
    ; pin-own    = λ N {y} xy un nl → c-pin-own N (own-c xy un nl) (ct-after-φ xy un nl)
    ; fair-below = λ N x un nl l ls l* ls* → own-parts N (λ ne → ne) (below-body N (own-c x un nl) l ls l* ls*) (below-echo N (own-c x un nl) l ls l* ls*)
    ; fair-apart = λ N G → own-parts N (λ _ → tt) (apart-body N G) (apart-echo N G)
    ; own-seat   = λ N x un nl → o-seat N (own-c x un nl)
    ; lanes      = λ N x un nl i {h} {_} {v} {ys} → o-lanes N (own-c x un nl) i {h} {_} {v} {ys}
    ; put-lanes  = λ N x pl i {h} {_} {v} {ys} → p-lanes N (put-c x pl) i {h} {_} {v} {ys} }
