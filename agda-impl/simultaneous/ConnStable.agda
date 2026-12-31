{-# OPTIONS --safe --guardedness #-}

-- THE CONNECT'S HANGS ACROSS CUTS, from its children's.  A row or a pin of
-- a deeper cut's connect, its image or placement before a shallower cut's
-- elaborated hangs, is the shallower cut's: a body row by the body's
-- record; a source row by the source's, whose elaborated boundaries are
-- the connect's wherever the body is alive (`CB*.src-clear`), and in the
-- burst always (`CB*.src-burst`).  The body is alive at a source row where
-- its image's is at the image: the body's ends cut the source's hot alike.
module simultaneous.ConnStable where

open import Data.List using ([]; [_])
open import Data.List.Relation.Unary.Any using (here)
open import Data.Bool using (T; not)
open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst; sym)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import denotation.Position using (Pos; ix; inside; _⊕_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Ev; end; skip; pin; Unpinned; _≺_; _≼_; module Connecting)
open import denotation.Laws.Modulus using (AgreeTo; upto; ≺-absurd; ≺-ext; ≺-≼-≺; ≼-≺-≺; ≺-irrefl; ≺-trans; ≼-refl; ≼-or-≻; ≼-split)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼; ⊑-trans; ⊑-snoc⁺; ⊑-inside; inside-⊑)
open import library.PosDown using (as-ah)
open import simultaneous.SObs using (ext; module Elaborate)
open import simultaneous.TableCorr using (Corr)
open import library.OkAt using (OkAt)
open import simultaneous.RelRecord using (Rel; Stable; rel-pull; rel-put-pull)
open import denotation.Laws.BoundedInv using (end-uniq)
open import library.HorizonCorr using (module Inter)
open import library.HorizonConn using (mark)
open import library.Horizon using (Tag; held; T-not; not-T; sub-between; module Cuts)
open import library.SibPos using (sib-in; sib-out)
open import library.TableKit using (TR)
open import library.CutAlike using (lvl-btw; pl-btw)
open import library.TablePos using (asRow; π; Lvl; Placed; cut; cut-put; other; Ahead)
open import simultaneous.ElabTab using (Tab*)
open import library.TableDen using (tab-at)
open import library.TableFair using (ord-meet)
open import simultaneous.TableEnv using (RestAt)
open import simultaneous.TableHot using (module ConnEnv)
open import simultaneous.ConnCx using (ConnCx; module ConnCx)
open import simultaneous.ConnTable using (module Conn)
open import library.ConnPos using (if-t→; if-t←; if-f→; if-f←; end-by)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.ConnHangs using (home-by)
open import simultaneous.ConnPast using (module ConnPas)

open Elaborate {C = Timeline} ending using (elab)

module ConnStab {Γ A B} (cx : ConnCx Γ A B) where

  open ConnCx cx

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open Conn n s b ρ uρ ρι ρ* uρ* env p p* a a* using (P; Q; isBody; module ConnTab)
  open ConnTab Rs Ob al lk

  open ConnFair n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk using (ct-sib-fair)
  open ConnPas cx using (RB; RR; pin-alive; pin-before-body; ct-body-src)

  r* : Pos
  r* = p* ⊕ [ ix 1 ]

  -- Before the elaborated connect's hangs, before those one connect holds,
  -- and before the elaborated source's.
  ClQ : ℕ → Pos → Set
  ClQ N = Cuts.Clear (λ M → TR (Q M)) ct-bd* N

  HcQ : ℕ → Pos → Pos → Set
  HcQ N = Cuts.HeldClear (λ M → TR (Q M)) ct-bd* N

  ClS : ℕ → Pos → Set
  ClS N = Cuts.Clear σe (Rel.Bd* RS) N

  ----------------------------------------------------------------------
  -- The body, alive on both sides alike

  body-lvl : ∀ {N c k e} ⦃ _ : OkAt Sp N ⦄ → βc N c end → σc N k e → Unpinned e → ¬ Rel.Late RS N k → Lvl c (Rel.φ Rb N c) k (φσ N k)
  body-lvl {N} xc x un nl = cut (RestAt.cuts RB N xc tt (here refl)) (ct-src-hot x un) un nl

  body-pl : ∀ {N c k l} ⦃ _ : OkAt Sp N ⦄ → βc N c end → σc N k skip → π (srcMap Rs N) k l → Placed c (Rel.φ Rb N c) k l
  body-pl {N} xc x pt = cut-put (RestAt.cuts RB N xc tt (here refl)) (ct-src-hot x tt) pt

  -- At a source row and where it is put.
  alive-put : ∀ {N j e l} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Unpinned e → Pσ N j l → (CB.Al N j → CB*.Al N l) × (CB*.Al N l → CB.Al N j)
  alive-put {N} {j} x un (inj₁ (refl , (e′ , x′ , un′ , nl))) =
    (λ al₀ y → let (c , xc , _ , eq) = ct-end← y in subst (φσ N j ≺_) (sym eq) (proj₁ (lvl-btw {c} {Rel.φ Rb N c} {j} {φσ N j} (body-lvl xc x′ un′ nl)) (al₀ xc)))
    , (λ al₀ {c} xc → proj₂ (lvl-btw {c} {Rel.φ Rb N c} {j} {φσ N j} (body-lvl xc x′ un′ nl)) (al₀ (proj₂ (ct-end→ xc))))
  alive-put {N} {j} {l = l} x un (inj₂ (inj₁ (x′ , _ , pt))) =
    (λ al₀ y → let (c , xc , _ , eq) = ct-end← y in subst (l ≺_) (sym eq) (proj₁ (pl-btw {c} {Rel.φ Rb N c} {j} {l} (body-pl xc x′ pt)) (al₀ xc)))
    , (λ al₀ {c} xc → proj₂ (pl-btw {c} {Rel.φ Rb N c} {j} {l} (body-pl xc x′ pt)) (al₀ (proj₂ (ct-end→ xc))))
  alive-put x un (inj₂ (inj₂ (_ , x′ , _))) = ⊥-elim (subst Unpinned (Rel.func RS x x′) un)

  -- THE ELABORATED BODY IS ALIVE AT A POSITION BEFORE THE HANGS at both
  -- cuts or neither.
  alive-back : ∀ {N N′ z} → N ≤ N′ → ClQ N z → CB*.Al N′ z → CB*.Al N z
  alive-back {N} {N′} {z} le cl = CB*.alive← {N} {N′} {z} {z} (CB*.BB.fwd {N} {z} (λ bd → cl (CB*.bodyB bd)) le) (≼-refl {z})

  ----------------------------------------------------------------------
  -- The elaborated source's hangs, before the connect's

  under-cl : ∀ {N z l} → ClS N z → l ≼ z → ClS N l
  under-cl {N} {z} {l} cl lz {b} bd = ≼-≺-≺ {l} {z} {b} lz (cl bd)

  src-cl : ∀ {N z l} ⦃ _ : OkAt Sp N ⦄ → ClQ N z → CB*.Al N z → l ≼ z → ClS N l
  src-cl {N} {z} {l} cl al₀ = under-cl {N} {z} {l} (CB*.src-clear {N} {z} cl al₀)

  -- In the burst: before the connect's own held hangs, itself before them all.
  burst-cl : ∀ {N z w l} ⦃ _ : OkAt Sp N ⦄ → ClQ N p* → HcQ N p* w → z ≺ w → T (inside r* z) → l ≼ z → ClS N l
  burst-cl {N} {z} {w} {l} cp hc zw ins = under-cl {N} {z} {l}
    (CB*.src-burst {N} {z} (λ {b} bd i → ≺-trans {z} {w} {b} zw (hc (CB*.burstB bd i)))
                           (λ {b} {g} bd bp → ⊥-elim (≺-absurd {b} {p*} bp (cp (proj₂ (CB*.early {N} {b} {g} bd bp))))) ins)

  ----------------------------------------------------------------------
  -- A source row across cuts

  -- The elaborated source's cuts agree up to a position before its hangs.
  σe-ag : ∀ {N N′ l} → N ≤ N′ → ClS N l → AgreeTo l (σe N) (σe N′)
  σe-ag {N} {N′} {l} le cl = Cuts.Bounded.fwd (Rel.bounded* RS) {N} {l} cl le

  σe-back : ∀ {N N′ l e} → N ≤ N′ → ClS N l → σe N′ l e → σe N l e
  σe-back {l = l} {e} le cl y = proj₂ (upto (σe-ag {l = l} le cl) {l} {e} (≼-refl {l})) y

  -- A SOURCE ROW PUT BEFORE THE ELABORATED SOURCE'S HANGS IS THE SHALLOWER
  -- CUT'S, put there too.
  row-pull : ∀ {N N′ j e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → σc N′ j e → Unpinned e → ¬ Rel.Late RS N′ j → ClS N (Rel.φ RS N′ j)
           → σc N j e × ¬ Rel.Late RS N j × φσ N j ≡ φσ N′ j
  row-pull le x un nl cl = let (x₀ , nl₀ , eq , _) = rel-pull RS le x un nl cl in x₀ , nl₀ , eq

  pσ-pull : ∀ {N N′ j e l₀} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → σc N′ j e → Pσ N′ j l₀ → ClS N l₀
          → σc N j e × Pσ N j l₀ × (Rel.Late RS N′ j → Rel.Late RS N j)
  pσ-pull {N} {N′} {j} le x (inj₁ (refl , (e′ , x′ , un , nl))) cl with Rel.func RS x x′
  ... | refl = let (x₀ , nl₀ , eq) = row-pull le x un nl cl in x₀ , inj₁ (sym eq , (_ , x₀ , un , nl₀))
             , (λ lt → ⊥-elim (nl lt))
  pσ-pull {l₀ = l} le x (inj₂ (inj₁ (x′ , lt , ((pl , (e* , y)) , _)))) cl with Rel.func RS x x′
  ... | refl =
    let (x₀ , pl₀ , _ , ll) = rel-put-pull RS le x pl cl
    in x₀ , inj₂ (inj₁ (x₀ , ll lt , ((pl₀ , (e* , σe-back {l = l} le cl y)) , (λ _ _ → ll lt)))) , (λ _ → ll lt)
  pσ-pull {N′ = N′} {l₀ = l} le x (inj₂ (inj₂ (q , x′ , q* , pl , y))) cl with Rel.func RS x x′
  ... | refl =
    let (x₀ , pl₀ , _) = rel-put-pull RS le x pl cl
    in x₀ , inj₂ (inj₂ (q , x₀ , q* , pl₀ , σe-back {l = l} le cl y)) , (λ lt → ⊥-elim (subst (λ e → ¬ e ≡ skip) (Rel.func RS x′ x) (λ ()) (proj₁ (Corr.late-put (Rel.corr RS N′) lt x))))

  ----------------------------------------------------------------------
  -- In the burst on both sides alike

  put-home→ : ∀ {j l} → Ahead j l (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]) → Ahead j l (p ⊕ [ ix 2 ]) (p* ⊕ [ ix 2 ]) → T (inside (p ⊕ [ ix 1 ]) j) → T (inside r* l)
  put-home→ {j} {l} (o₀ , nl₀ , n₀l , _) (o₂ , _ , n₂l , _) ins with sib-out p j ins
  ... | a₀ , j₂ = sib-in p* l (other {l} {p* ⊕ [ ix 0 ]} nl₀ (λ lt → ≺-absurd {j} {p ⊕ [ ix 0 ]} (Equivalence.from o₀ lt) a₀)) n₀l
                    (λ lt → ≺-absurd {p* ⊕ [ ix 2 ]} {l} lt (Equivalence.to o₂ j₂)) n₂l

  put-home← : ∀ {j l} → (p ⊕ [ ix 0 ]) ≺ j → Ahead j l (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]) → Ahead j l (p ⊕ [ ix 2 ]) (p* ⊕ [ ix 2 ]) → T (inside r* l) → T (inside (p ⊕ [ ix 1 ]) j)
  put-home← {j} {l} a₀ (_ , _ , _ , n₀j) (o₂ , _ , _ , n₂j) ins with sib-out p* l ins
  ... | _ , l₂ = sib-in p j a₀ n₀j (λ lt → ≺-absurd {p ⊕ [ ix 2 ]} {j} lt (Equivalence.from o₂ l₂)) n₂j

  sib-ahead : ∀ N ⦃ _ : OkAt Sp N ⦄ {i} → ¬ i ≡ 1 → ∀ {j e l} → σc N j e → Rel.Put RS N j l → Ahead j l (p ⊕ [ ix i ]) (p* ⊕ [ ix i ])
  sib-ahead N ne x pl = as-ah (RestAt.put-ahead RR N (ct-sib-fair N ne) x pl)

  burst→ : ∀ {N j e l₀} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Pσ N j l₀ → T (inside (p ⊕ [ ix 1 ]) j) → T (inside r* l₀)
  burst→ {N} {j} x (inj₁ (refl , (_ , x′ , un , nl))) ins =
    home-by p p* (ord-meet {asRow} (RestAt.twin RR N (ct-sib-fair N {0} (λ ())) x′ un nl)) (ord-meet {asRow} (RestAt.twin RR N (ct-sib-fair N {2} (λ ())) x′ un nl)) ins
  burst→ {N} x (inj₂ (inj₁ (x′ , _ , ((pl , _) , _)))) ins     = put-home→ (sib-ahead N {0} (λ ()) x′ pl) (sib-ahead N {2} (λ ()) x′ pl) ins
  burst→ {N} x (inj₂ (inj₂ (_ , x′ , _ , pl , _))) ins         = put-home→ (sib-ahead N {0} (λ ()) x′ pl) (sib-ahead N {2} (λ ()) x′ pl) ins

  -- A source row lies past the body's subscription.
  past-body : ∀ {N j e} → σc N j e → (p ⊕ [ ix 0 ]) ≺ j
  past-body {N} {j} x = ≺-≼-≺ {p ⊕ [ ix 0 ]} {p ⊕ [ ix 1 ]} {j} (proj₁ (sib-out p (p ⊕ [ ix 1 ]) (⊑-inside {p ⊕ [ ix 1 ]} (⊑-refl (p ⊕ [ ix 1 ]))))) (Rel.after RS x)

  burst← : ∀ {N j e l} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Rel.Put RS N j l → T (inside r* l) → T (inside (p ⊕ [ ix 1 ]) j)
  burst← {N} x pl = put-home← (past-body x) (sib-ahead N {0} (λ ()) x pl) (sib-ahead N {2} (λ ()) x pl)

  ----------------------------------------------------------------------
  -- A source row's first child put

  echo-un : ∀ {N j e l} → σc N j e → Put′ N (j ⊕ [ ix 0 ]) l → Σ Pos λ l₀ → Pσ N j l₀ × l ≡ l₀ ⊕ [ ix 0 ]
  echo-un {N} {j} x pu with proj₂ (if-f→ (echo-false x) pu)
  ... | l₀ , pl , eq = l₀ , subst (λ z → Pσ N z l₀) (up-⊕ j (ix 0)) pl , eq
    where open import denotation.Up using (up-⊕)

  echo-re : ∀ {N j e e₀ l₀} → σc N j e₀ → TR (P N) (j ⊕ [ ix 0 ]) e → Pσ N j l₀ → Put′ N (j ⊕ [ ix 0 ]) (l₀ ⊕ [ ix 0 ])
  echo-re {N} {j} {l₀ = l₀} x y pl = if-f← (echo-false x) ((_ , y) , l₀ , subst (λ z → Pσ N z l₀) (sym (up-⊕ j (ix 0))) pl , refl)
    where open import denotation.Up using (up-⊕)

  Pulled : ℕ → Pos → Ev B → Pos → Set
  Pulled N k e l = TR (P N) k e × Put′ N k l

  -- The burst's.
  burst-pull : ∀ {N N′ j e l₀} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → σc N′ j e → T (inside (p ⊕ [ ix 1 ]) j) → Pσ N′ j l₀
             → ClQ N p* → HcQ N p* (l₀ ⊕ [ ix 0 ]) → Pulled N (j ⊕ [ ix 0 ]) (pin p) (l₀ ⊕ [ ix 0 ])
  burst-pull {N} {N′} {j} {l₀ = l₀} le x ins ps cp hc =
    let (x₀ , ps₀ , _) = pσ-pull le x ps (burst-cl {N} {l₀} {l₀ ⊕ [ ix 0 ]} {l₀} cp hc (≺-ext l₀ []) (burst→ x ps ins) (≼-refl {l₀}))
        y = ct-conn← (Connecting.burst x₀ ins)
    in y , echo-re x₀ y ps₀

  -- Past it, while the body is alive.
  echo-pull : ∀ {N N′ j e l₀} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → σc N′ j e → CB.Al N′ j → Unpinned e → T (not (inside (p ⊕ [ ix 1 ]) j)) → Pσ N′ j l₀
            → ClQ N l₀ → σc N j e × Pσ N j l₀ × CB.Al N j × (Rel.Late RS N′ j → Rel.Late RS N j)
  echo-pull {N} {N′} {j} {l₀ = l₀} le x al₀ un nins ps cl = proj₁ pp , proj₁ (proj₂ pp) , proj₂ (alive-put (proj₁ pp) un (proj₁ (proj₂ pp))) al* , proj₂ (proj₂ pp)
    where
      al* = alive-back {N} {N′} {l₀} le cl (proj₁ (alive-put x un ps) al₀)
      pp = pσ-pull le x ps (src-cl {N} {l₀} {l₀} cl al* (≼-refl {l₀}))

  nin-put : ∀ {N j e l} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Rel.Put RS N j l → T (not (inside (p ⊕ [ ix 1 ]) j)) → ¬ T (inside r* l)
  nin-put x pl nins i = T-not nins (burst← x pl i)

  -- THE ELABORATED SIDE KEEPS THE PIN, one label down.
  kept-row : ∀ {N j q l q*} ⦃ _ : OkAt Sp N ⦄ → σc N j (pin q) → CB.Al N q → T (not (inside (p ⊕ [ ix 1 ]) j)) → Rel.Put RS N j l → σe N l (pin q*)
           → TR (Q N) (l ⊕ [ ix 0 ]) (pin q*)
  kept-row {N} x al₀ nins pl y = ct-conn*← (Connecting.kept y (pin-alive N x pl y al₀) (not-T (nin-put x pl nins)) (Rel.pin-in* RS y))

  -- AN ELABORATED BODY END BEFORE THE HANGS IS THE DEEPER CUT'S: so a
  -- position the deeper cut's body is alive at lies before it.
  end-keeps : ∀ {N N′ d q z} ⦃ _ : OkAt Sp N ⦄ → N ≤ N′ → ClQ N z → βc N d end → Rel.φ Rb N d ≼ z → CB.Al N′ q → q ≺ d
  end-keeps {N} {N′} {d} {q} {z} le cl xd dz al₀ = al₀ (proj₁ (upto (CB.BB.fwd {N} {d} cld le) {d} {end} (≼-refl {d})) xd)
    where
      cld : Cuts.Clear βc (Rel.Bd Rb) N d
      cld = Inter.clear← _ _ _ _ _ (Rel.bcorr Rb N) (end , xd , tt , proj₁ (ct-end→ xd)) (λ {b₁} bd → ≼-≺-≺ {Rel.φ Rb N d} {z} {b₁} dz (cl (CB*.bodyB bd)))

  -- A source boundary's elaborated partner.
  src-partner : ∀ N ⦃ _ : OkAt Sp N ⦄ {b₁ g} → Rel.Bd RS N b₁ g → Σ Pos λ b* → Σ Tag λ g* → Rel.Bd* RS N b* g* × SrcX N b₁ b*
  src-partner N bd with Inter.BCorrX.to (RestAt.bcorr-env RR N) bd
  ... | b* , _ , bd* , _ , _ , (ec , bf) , _ = b* , _ , bd* , mkSrcX ec bf

  -- A kept pin, by the source's pins of its connect.
  module Kept {N N′ j q l q*} ⦃ o : OkAt Sp N ⦄ ⦃ o′ : OkAt Sp N′ ⦄ (le : N ≤ N′) (x : σc N′ j (pin q)) (al₀ : CB.Al N′ q) (nins : T (not (inside (p ⊕ [ ix 1 ]) j)))
    (ins : T (inside q j)) (pl : Rel.Put RS N′ j l) (y : σe N′ l (pin q*)) (cp : ClQ N q*) (hc : HcQ N q* (l ⊕ [ ix 0 ])) where

    nin* : ¬ T (inside r* l)
    nin* = nin-put x pl nins

    al* : CB*.Al N q*
    al* = alive-back {N} {N′} {q*} le cp (pin-alive N′ x pl y al₀)

    cl : ClS N q*
    cl = src-cl {N} {q*} {q*} cp al* (≼-refl {q*})

    rq : r* ≼ q*
    rq = Rel.pin-after* RS y

    lm : l ≺ (l ⊕ [ ix 0 ])
    lm = ≺-ext l []

    hcS : Cuts.HeldClear σe (Rel.Bd* RS) N q* l
    hcS {b} bd with T? (inside r* b)
    ... | yes i = ⊥-elim (nin* (⊑-inside {r*} {l} (⊑-trans (sub-between {r*} {b} {q*} (inside-⊑ r* b i) rq (⊑-≼ (Cuts.Bounded.held-under (Rel.bounded* RS) {N} {b} {q*} bd)))
                                   (inside-⊑ q* l (Rel.pin-in* RS y)))))
    ... | no ni = ≺-trans {l} {l ⊕ [ ix 0 ]} {b} lm (hc (CB*.keptB bd (not-T ni) al*))

    y₀ : σe N l (pin q*)
    y₀ = proj₂ (Cuts.Bounded.fwd-pin (Rel.bounded* RS) {N} {q*} {l} cl hcS le {l} (≼-refl {l})) y

    Res : Set
    Res = Pulled N (j ⊕ [ ix 0 ]) (pin q) (l ⊕ [ ix 0 ])

    pulled : σc N j (pin q) → Rel.Put RS N j l → CB.Al N q → Res
    pulled x₀ pl₀ alq = row , echo-re x₀ row (inj₂ (inj₂ (q , x₀ , q* , pl₀ , y₀)))
      where row = ct-conn← (Connecting.kept x₀ alq nins ins)

    -- Where the shallower body is alive at the connect.
    by-alive : CB.Al N q → Cuts.Clear σc (Rel.Bd RS) N q → Res
    by-alive alq clq = let (x₀ , pl₀) = Stable.pin-pull (Rel.stable RS) le x pl y clq cl hcS in pulled x₀ pl₀ alq

    -- BEFORE THE HANGS AS PUT: with no elaborated end up to where the pin
    -- is put, the source's hangs lie past it, and the pin is the shallower
    -- cut's; past an end that far, the source's hangs lie past the end,
    -- so past the connect the body is alive at.
    by-put : ClQ N (l ⊕ [ ix 0 ]) → Res
    by-put clm with end-by (Tab* n (ext ρι) b ρ*′ (p* ⊕ [ ix 0 ]) N) l
    ... | inj₂ al-l = pulled x₀ pl₀ alq
      where
        clS : ClS N l
        clS = src-cl {N} {l} {l} (λ {b} bd → ≺-trans {l} {l ⊕ [ ix 0 ]} {b} lm (clm bd)) al-l (≼-refl {l})

        pp = rel-put-pull RS le x pl clS
        x₀ = proj₁ pp
        pl₀ = proj₁ (proj₂ pp)

        alq : CB.Al N q
        alq {d} xd = ≼-≺-≺ {q} {j} {d} (⊑-≼ (inside-⊑ q j (Rel.pin-in RS x)))
                       (pin-before-body N xd tt (proj₁ (ct-end→ xd)) x₀ pl₀ (al-l (proj₂ (ct-end→ xd))))
    ... | inj₁ (d* , yd , dl) with ct-end← yd
    ...   | d , xd , nld , refl = by-alive alq clq
      where
        qd : q ≺ d
        qd = end-keeps {N} {N′} {d} {q} {l} le (λ {b} bd → ≺-trans {l} {l ⊕ [ ix 0 ]} {b} lm (clm bd)) xd dl al₀

        alq : CB.Al N q
        alq xc = subst (q ≺_) (end-uniq (tab-at n b uρ′ D′ body-ad N) xd xc) qd

        -- An elaborated source hang lies past the elaborated end.
        past-end : ∀ {b* g*} → Rel.Bd* RS N b* g* → Rel.φ Rb N d ≺ b*
        past-end {b*} bd* with ≼-or-≻ b* (Rel.φ Rb N d)
        ... | inj₂ lt = lt
        ... | inj₁ bd≼ with ≼-split {b*} {Rel.φ Rb N d} bd≼
        ...   | inj₂ eq = ⊥-elim (ct-gap-sb* bd* yd (subst (_⊑ b*) eq (⊑-refl b*)))
        ...   | inj₁ lt = ⊥-elim (≺-irrefl {b*} (CB*.src-clear {N} {b*}
                 (λ {b₂} bd₂ → ≺-trans {b*} {Rel.φ Rb N d} {b₂} lt (≼-≺-≺ {Rel.φ Rb N d} {l} {b₂} dl (≺-trans {l} {l ⊕ [ ix 0 ]} {b₂} lm (clm bd₂))))
                 (λ yc → subst (b* ≺_) (end-uniq (tab-at n (elab (ext ρι) b) uρ*′ D*′ body-ad* N) yd yc) lt) bd*))

        clq : Cuts.Clear σc (Rel.Bd RS) N q
        clq {b₁} {g} bd with src-partner N bd
        ... | b* , _ , bd* , sX = ≺-trans {q} {d} {b₁} qd (proj₂ (ct-body-src {N} {b₁} {b*} (mark bd) (mark bd*) sX (end , xd , tt , nld)) (past-end bd*))

  pin-inj : ∀ {X : Set} {q q′} → _≡_ {A = Ev X} (pin q) (pin q′) → q ≡ q′
  pin-inj refl = refl

  -- A body row, placed.
  body-put : ∀ {N k e l e*} → βc N k e → Rel.Put Rb N k l → βc* N l e* → Pulled N k e l
  body-put bx pb y = ct-conn← (Connecting.body bx) , if-t← (body-true bx) (pb , (_ , y))

  ----------------------------------------------------------------------
  -- The three

  pull : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → CB.Cc N′ k e → Unpinned e → ¬ Late′ N′ k → ClQ N (φ′ N′ k)
       → TR (P N) k e × ¬ Late′ N k × φ′ N k ≡ φ′ N′ k
  pull {N} {N′} {k} le (Connecting.body x) un nl cl =
    let (x₀ , nl₀ , eq , _) = rel-pull Rb le x un (λ l → nl (ct-late-body x l)) (λ {b} bd → subst (_≺ b) (ct-φc-body x) (cl (CB*.bodyB bd)))
    in ct-conn← (Connecting.body x₀) , (λ l → nl₀ (if-t→ (body-true x₀) l)) , trans (ct-φc-body x₀) (trans eq (sym (ct-φc-body x)))
  pull le (Connecting.burst _ _) () _ _
  pull le (Connecting.kept _ _ _ _) () _ _
  pull {N} {N′} le (Connecting.echo {j} x al₀ un nins) _ nl cl =
    let (x₀ , ps₀ , al₁ , _) = echo-pull {l₀ = φσ N′ j} le x al₀ un nins (inj₁ (refl , (_ , x , un , nlS))) cl₀
    in ct-conn← (Connecting.echo x₀ al₁ un nins) , late₀ x₀ , trans (ct-φc-echo x₀) (trans (cong (_⊕ [ ix 0 ]) (same x₀)) (sym (ct-φc-echo x)))
    where
      nlS : ¬ Rel.Late RS N′ j
      nlS l = nl (ct-late-echo x nins l)

      cl₀ : ClQ N (φσ N′ j)
      cl₀ {b} bd = ≺-trans {φσ N′ j} {φσ N′ j ⊕ [ ix 0 ]} {b} (≺-ext (φσ N′ j) []) (subst (_≺ b) (ct-φc-echo x) (cl bd))

      clS : ClS N (Rel.φ RS N′ j)
      clS = src-cl {N} {φσ N′ j} {Rel.φ RS N′ j} cl₀ (alive-back {N} {N′} {φσ N′ j} le cl₀ (proj₁ (alive-put {l = φσ N′ j} x un (inj₁ (refl , (_ , x , un , nlS)))) al₀)) (≼-refl {φσ N′ j})

      rp = row-pull le x un nlS clS

      same : ∀ {e₀} → σc N j e₀ → φσ N j ≡ φσ N′ j
      same _ = proj₂ (proj₂ rp)

      late₀ : ∀ {e₀} → σc N j e₀ → ¬ Late′ N (j ⊕ [ ix 0 ])
      late₀ y l = proj₁ (proj₂ rp) (proj₁ (ct-late-echo→ y l))

  put-pull : ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → CB.Cc N′ k e → Put′ N′ k l → ClQ N l → Pulled N k e l × (Late′ N′ k → Late′ N k)
  put-pull {N} {N′} {l = l} le (Connecting.body x) pu cl with if-t→ (body-true x) pu
  ... | pb , e* , y =
    let clB = λ {b} {g} (bd : Rel.Bd* Rb N b g) → cl (CB*.bodyB bd)
        (x₀ , pb₀ , _ , ll) = rel-put-pull Rb le x pb clB
    in body-put x₀ pb₀ (proj₂ (upto (CB*.BB.fwd {N} {l} clB le) {l} {e*} (≼-refl {l})) y) , (λ lt → ct-late-body x₀ (ll (if-t→ (body-true x) lt)))
  put-pull {N} le (Connecting.burst {j} x ins) pu cl with echo-un x pu
  ... | l₀ , ps , refl = burst-pull le x ins ps (λ {b} c → ≺-trans {p*} {l₀ ⊕ [ ix 0 ]} {b} pl (cl c)) (λ c → cl c) , (λ lt → ⊥-elim (T-not (proj₂ (ct-late-echo→ x lt)) ins))
    where
      pl : p* ≺ (l₀ ⊕ [ ix 0 ])
      pl = ≺-≼-≺ {p*} {r*} {l₀ ⊕ [ ix 0 ]} (≺-ext p* []) (⊑-≼ (⊑-trans (inside-⊑ r* l₀ (burst→ x ps ins)) (⊑-snoc⁺ l₀)))
  put-pull {N} le (Connecting.echo {j} x al₀ un nins) pu cl with echo-un x pu
  ... | l₀ , ps , refl =
    let (x₀ , ps₀ , al₁ , ll) = echo-pull {l₀ = l₀} le x al₀ un nins ps (λ {b} c → ≺-trans {l₀} {l₀ ⊕ [ ix 0 ]} {b} (≺-ext l₀ []) (cl c))
        y = ct-conn← (Connecting.echo x₀ al₁ un nins)
    in (y , echo-re x₀ y ps₀) , (λ lt → ct-late-echo x₀ nins (ll (proj₁ (ct-late-echo→ x lt))))
  put-pull {N} {N′} le (Connecting.kept {j} {q} x al₀ nins ins) pu cl with echo-un x pu
  ... | l₀ , inj₁ (_ , (_ , x′ , un , _)) , _ = ⊥-elim (subst Unpinned (Rel.func RS x′ x) un)
  ... | l₀ , inj₂ (inj₁ (x′ , _)) , _ = ⊥-elim (subst Unpinned (Rel.func RS x′ x) tt)
  ... | l₁ , inj₂ (inj₂ (_ , x′ , q* , pl , y)) , refl with Rel.func RS x x′
  ...   | refl = Kept.by-put le x al₀ nins ins pl y (λ {b} c → ≼-≺-≺ {q*} {l₁ ⊕ [ ix 0 ]} {b} ql (cl c)) (λ c → cl c) (λ c → cl c) , (λ lt → ⊥-elim (subst (λ e → ¬ e ≡ skip) (Rel.func RS x x) (λ ()) (proj₁ (Corr.late-put (Rel.corr RS N′) (proj₁ (ct-late-echo→ x lt)) x))))
    where
      ql : q* ≼ (l₁ ⊕ [ ix 0 ])
      ql = ⊑-≼ (⊑-trans (inside-⊑ q* l₁ (Rel.pin-in* RS y)) (⊑-snoc⁺ l₁))

  -- A body pin's.
  pin-body : ∀ {N N′ k q l q*} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → βc N′ k (pin q) → Rel.Put Rb N′ k l → βc* N′ l (pin q*)
           → Cuts.Clear (λ M → TR (P M)) ct-bd N q → ClQ N q* → HcQ N q* l → Pulled N k (pin q) l
  pin-body {N} {N′} {l = l} {q*} le x pb y cq cp hc =
    let cl = λ {b} {g} (bd : Rel.Bd* Rb N b g) → cp (CB*.bodyB bd)
        hl = λ {b} (bd : Rel.Bd* Rb N b (held q*)) → hc (CB*.bodyB bd)
        (x₀ , pb₀) = Stable.pin-pull (Rel.stable Rb) le x pb y (λ bd → cq (CB.bodyB bd)) cl hl
    in body-put x₀ pb₀ (proj₂ (Cuts.Bounded.fwd-pin (Rel.bounded* Rb) {N} {q*} {l} cl hl le {l} (≼-refl {l})) y)

  -- A burst pin's, the elaborated pin the connect's own.
  pin-burst : ∀ {N N′ j e l₀ l q*} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → σc N′ j e → T (inside (p ⊕ [ ix 1 ]) j) → Pσ N′ j l₀
            → l ≡ l₀ ⊕ [ ix 0 ] → p* ≡ q* → ClQ N q* → HcQ N q* l → Pulled N (j ⊕ [ ix 0 ]) (pin p) l
  pin-burst le x ins ps refl refl cp hc = burst-pull le x ins ps cp hc

  -- A kept pin's: only the source's own pin is put as one.
  pin-kept : ∀ {N N′ j q l₀ l q*} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → σc N′ j (pin q) → CB.Al N′ q → T (not (inside (p ⊕ [ ix 1 ]) j)) → T (inside q j)
           → Pσ N′ j l₀ → l ≡ l₀ ⊕ [ ix 0 ] → TR (Q N′) l (pin q*)
           → Cuts.Clear (λ M → TR (P M)) ct-bd N q → ClQ N q* → HcQ N q* l → Pulled N (j ⊕ [ ix 0 ]) (pin q) l
  pin-kept le x al₀ nins ins (inj₁ (_ , (_ , x′ , un , _))) = ⊥-elim (subst Unpinned (Rel.func RS x′ x) un)
  pin-kept le x al₀ nins ins (inj₂ (inj₁ (x′ , _)))         = ⊥-elim (subst Unpinned (Rel.func RS x′ x) tt)
  pin-kept {N} {N′} {q = q} {l₀ = l₁} le x al₀ nins ins (inj₂ (inj₂ (_ , _ , _ , pl , y₁))) refl y cq cp hc =
    Kept.by-alive le x al₀ nins ins pl (subst (λ z → σe N′ l₁ (pin z)) (pin-inj (ct-func* (kept-row x al₀ nins pl y₁) y)) y₁) cp hc alq (CB.src-clear {N} {q} cq alq)
    where
      alq = CB.alive← {N} {N′} {q} {q} (CB.BB.fwd {N} {q} (λ bd → cq (CB.bodyB bd)) le) (≼-refl {q}) al₀

  pin-pull : ∀ {N N′ k q l q*} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → CB.Cc N′ k (pin q) → Put′ N′ k l → TR (Q N′) l (pin q*)
           → Cuts.Clear (λ M → TR (P M)) ct-bd N q → ClQ N q* → HcQ N q* l → Pulled N k (pin q) l
  pin-pull {N′ = N′} {l = l} le (Connecting.body x) pu y cq cp hc =
    let (pb , _ , y′) = if-t→ (body-true x) pu
    in pin-body le x pb (subst (βc* N′ l) (ct-func* (ct-conn*← (Connecting.body y′)) y) y′) cq cp hc
  pin-pull {N′ = N′} le (Connecting.burst x ins) pu y _ cp hc =
    let (_ , ps , eq) = echo-un x pu
    in pin-burst le x ins ps eq (pin-inj (ct-func* (ct-conn*← (Connecting.burst (proj₂ (pσ-row ps)) (burst→ x ps ins))) (subst (λ z → TR (Q N′) z _) eq y))) cp hc
  pin-pull le (Connecting.kept x al₀ nins ins) pu y cq cp hc =
    let (_ , ps , eq) = echo-un x pu in pin-kept le x al₀ nins ins ps eq y cq cp hc

  stable : Stable Sp (λ N → TR (P N)) (λ N → TR (Q N)) φ′ Put′ Late′ ct-bd ct-bd*
  stable = record
    { pull     = λ le x un nl cl → pull le (ct-conn→ x) un nl cl
    ; put-pull = λ le x pl cl → let ((x₀ , pl₀) , ll) = put-pull le (ct-conn→ x) pl cl in (_ , x₀) , pl₀ , ll
    ; pin-pull = λ le x pl y cq cp hc → pin-pull le (ct-conn→ x) pl y cq cp hc }
