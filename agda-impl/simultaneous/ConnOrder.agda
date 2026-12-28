{-# OPTIONS --safe --guardedness #-}

-- THE CONNECT'S ORDER FACTS (`conn-order`), its rows' (`ConnRows`): a
-- pair before the connect is before its source and its body, so it cuts
-- the source's hot alike, and the body's rows.
module simultaneous.ConnOrder where

open import Data.List using ([]; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (T)
open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (refl; subst; sym)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; _≺_; module Connecting)
open import denotation.Laws.Modulus using (≺-ext; ≺-≼-≺; ≺-trans)
open import denotation.Laws.Worlds using (⊑-≼; ⊑-snoc⁺)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; module Rel; OkAt)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.OwnRows using (Own; OwnPut)
open import simultaneous.TablePos using (asRoot; Order; Lvl; Placed; shownᵇ; Alike; alike; cut; cut-put; _⊕ˡ_; ⊕ˡ-++; ⊑-⊕ˡ; ord-down)
open import simultaneous.TableDen using (AlignedAt)
open import simultaneous.TableFair using (back; Parts; fair-rt; fair-wk; fair-ord; seat-of; seat-root; clears; puts)
open import simultaneous.TableEnv using (Rest; RestAt; maps; PutPast; relMap; shown-un)
open import simultaneous.TableHot using (reader*; module ConnEnv)
open import simultaneous.PosDown using (before-lane; lvl-sub*; lvl-dn*; pl-sub*; down)
open import simultaneous.CutAlike using (pl-dn; lvl-placed; env-cut)
open import simultaneous.SibFair using (sib-fair)
open import simultaneous.OwnSib using (past-behind)
open import simultaneous.ConnCx using (ConnCx; module ConnCx)
open import simultaneous.ConnPos using (if-t→)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnRecord using (module ConnRec)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.ConnPast using (module ConnPas)
open import simultaneous.ConnCorr using (module ConnCor)
open import simultaneous.ConnRows using (module ConnRow)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; elab; annotate)

module ConnOrd {Γ A B} (cx : ConnCx Γ A B) where

  open ConnCx cx

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open Conn n s b ρ uρ ρι ρ* uρ* env p p* a a* using (P; Q; module ConnTab)
  open ConnTab Rs Ob al lk
  open ConnRec cx using (ct-rel)
  open ConnFair n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk using (zs)
  open ConnPas cx using (RB; RR; zs*)
  open ConnCor cx using (OwnC; bodyC; echoC; own-c)
  open ConnRow cx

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
  -- The record

  own-parts : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} {K K′ : Pos → Set} → (∀ {j} → K (j ⊕ [ ix 0 ]) → K′ j) → BParts N w w* K → EParts N w w* K′
            → Parts (maps env) ρ ct-rel N w w* K
  own-parts N t PB G = (λ zs′ zs″ x un nl k → o-part N t PB G (own-c x un nl) k zs′ zs″) , (λ zs′ zs″ x pl k → p-part N t PB G (put-c x pl) k zs′ zs″)

  -- Typed by the table's own name, not the opened copy: the copy's head
  -- differs, so a caller would compare the two records field by field.
  conn-order : Rest (maps env) ρ (ConnRec.ct-rel cx)
  conn-order = record
    { linked     = λ N x un nl → o-linked N (own-c x un nl)
    ; cuts       = c-cuts
    ; seen       = c-seen
    ; apart      = λ N x x′ un un′ nl nl′ → o-apart N (own-c x un nl) (own-c x′ un′ nl′)
    ; put-apart  = λ N x pl x′ un nl → p-apart N (put-c x pl) (own-c x′ un nl)
    ; put-past   = c-put-past
    ; twin       = λ N F x un nl → c-twin N F (own-c x un nl)
    ; put-ahead  = λ N F x pl → p-ahead N F (put-c x pl)
    ; put-twin   = λ N x nw pl x′ un nl → p-twin N (put-c x pl) (λ (e , bx , un₀ , nl₀) → nw (e , ct-conn← (Connecting.body bx) , un₀ , (λ lt → nl₀ (if-t→ (body-true bx) lt))))
        (λ { refl → nw (_ , x′ , un , nl) }) (own-c x′ un nl)
    ; pin-fair   = c-pin-fair
    ; pin-own    = λ N {y} xy un nl → c-pin-own N (own-c xy un nl) (ct-after-φ xy un nl)
    ; fair-below = λ N x un nl l ls l* ls* → own-parts N (λ ne → ne) (below-body N (own-c x un nl) l ls l* ls*) (below-echo N (own-c x un nl) l ls l* ls*)
    ; fair-apart = λ N G → own-parts N (λ _ → tt) (apart-body N G) (apart-echo N G)
    ; own-seat   = λ N x un nl → o-seat N (own-c x un nl)
    ; put-roots  = λ N x un nl x′ pl → p-roots N (own-c x un nl) (put-c x′ pl) refl }
