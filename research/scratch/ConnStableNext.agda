{-# OPTIONS --safe --guardedness #-}

-- THE CONNECT'S ROWS ACROSS CUTS, WITH NO HANG MATCHED TO ANOTHER.
-- `simultaneous.ConnStable`, but for the two places it asks a hang of the
-- plain parts for its elaborated partner:
--
-- a body's end imaged before the elaborated hangs is the deeper cut's end
-- (`end-up`), by the body's rows and their stability alone;
--
-- the plain source is clear at a pin's connect before such an end (`clq`),
-- since a hang there would be a source row a deeper cut adds
-- (`scratch.NextRow.None`), imaged or placed before the end's image, where
-- the elaborated source is settled.
--
-- What it asks of the parts beside their rows: that a deeper cut adds a row
-- at each plain hang of the source (`nextσ`), that no source hang lies over
-- a pin's connect (`σ-off`), and that a pulled placement keeps its event
-- (`sameσ`, `sameβ`), which the connect then keeps too (`put-same`).
module scratch.ConnStableNext where

open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Bool using (T; not)
open import Data.Empty using (⊥-elim)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _≤_; _<_)
open import Data.Nat.Properties using (m≤n⇒m<n∨m≡n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst; sym)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; end; skip; pin; Unpinned; _≺_; _≼_; module Connecting)
open import denotation.Laws.Modulus using (AgreeTo; upto; ≺-absurd; ≺-ext; ≺→≼; ≺-≼-≺; ≼-≺-≺; ≺-irrefl; ≺-trans; ≼-refl; ≼-trans; ≼-or-≻; ≼-split)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼; ⊑-trans; ⊑-snoc; ⊑-snoc⁺; ⊑-inside; inside-⊑)
import quickcheck.Tabled as Tb
open import simultaneous.PosDown using (as-ah)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.TableCorr using (Rel; OkAt; Corr; Stable)
open import scratch.NextRow using (Next; New; PutSame; at-≺; next-any; module None)
open import denotation.Laws.BoundedInv using (end-uniq)
open import simultaneous.HorizonCorr using (ix0-first)
open import simultaneous.HorizonConn using (mark)
open import simultaneous.Horizon using (Tag; held; T-not; not-T; sub-between; module Cuts)
open import simultaneous.SibPos using (sib-in; sib-out)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableFlat using (end-agree)
open import simultaneous.AnnRows using (module Ann)
open import simultaneous.CutAlike using (lvl-btw; pl-btw)
open import simultaneous.TablePos using (asRow; Tab; Tab*; π; Lvl; Placed; cut; cut-put; other; Ahead; _⊕ˡ_; ⊑-⊕ˡ)
open import simultaneous.TableDen using (admits-step; tab-at)
open import simultaneous.TableFair using (ord-meet)
open import simultaneous.TableEnv using (RestAt; lw*)
open import simultaneous.TableHot using (annZs; endZs; reader*; module ConnEnv)
open import simultaneous.ConnCx using (ConnCx; module ConnCx)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnPos using (if-t→; if-t←; if-f→; if-f←; end-by)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.ConnHangs using (home-by; module ConnHangs)
open import simultaneous.ConnPast using (module ConnPas)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate)

module ConnStab {Γ A B} (cx : ConnCx Γ A B) where

  open ConnCx cx

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open Conn n s b ρ uρ ρι ρ* uρ* env p p* a a* using (P; Q; isBody; module ConnTab)
  open ConnTab Rs Ob al lk
  open ConnHangs n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al lk using (ann-of)

  open ConnFair n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk using (ct-sib-fair)
  open ConnPas cx using (RB; RR; pin-alive; pin-before-body; pin-put)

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

  -- Annotated, an elaborated source boundary lies where it was.
  ann-cl : ∀ {N z l} ⦃ _ : OkAt Sp N ⦄ → (∀ {b g} → ct-ann-bd* N b g → z ≺ b) → l ≼ z → ClS N l
  ann-cl {N} {z} {l} cl lz {b} bd = ≼-≺-≺ {l} {z} {b} lz (cl (ann-of bd))

  src-cl : ∀ {N z l} ⦃ _ : OkAt Sp N ⦄ → ClQ N z → CB*.Al N z → l ≼ z → ClS N l
  src-cl {N} {z} {l} cl al₀ = ann-cl {N} {z} {l} (CB*.src-clear {N} {z} cl al₀)

  -- In the burst: before the connect's own held hangs, itself before them all.
  burst-cl : ∀ {N z w l} ⦃ _ : OkAt Sp N ⦄ → ClQ N p* → HcQ N p* w → z ≺ w → T (inside r* z) → l ≼ z → ClS N l
  burst-cl {N} {z} {w} {l} cp hc zw ins = ann-cl {N} {z} {l}
    (CB*.src-burst {N} {z} (λ {b} bd i → ≺-trans {z} {w} {b} zw (hc (CB*.burstB bd i)))
                           (λ {b} {g} bd bp → ⊥-elim (≺-absurd {b} {p*} bp (cp (proj₂ (CB*.early {N} {b} {g} bd bp))))) ins)

  ----------------------------------------------------------------------
  -- A source row across cuts

  -- One event at both cuts, imaged alike in the source, imaged alike under
  -- the annotation.
  φσ-same : ∀ {N N′ j e} → σc N j e → σc N′ j e → Rel.φ RS N j ≡ Rel.φ RS N′ j → φσ N j ≡ φσ N′ j
  φσ-same {N} {N′} {j} {e} x x′ eq = at e x x′
    where
      val : ∀ {e₀} → σc N j e₀ → σc N′ j e₀ → ¬ e₀ ≡ end → φσ N j ≡ φσ N′ j
      val y y′ ne = trans (ψ-val Rs N y ne) (trans (cong (λ z → z ⊕ [ sub (reader* p*) ]) eq) (sym (ψ-val Rs N′ y′ ne)))

      at : ∀ e₀ → σc N j e₀ → σc N′ j e₀ → φσ N j ≡ φσ N′ j
      at end     y y′ = trans (ψ-end Rs N y) (trans (cong (λ z → z ⊕ˡ (sub (reader* p*) ∷ ix 1 ∷ last ∷ [])) eq) (sym (ψ-end Rs N′ y′)))
      at (out _) y y′ = val y y′ (λ ())
      at skip    y y′ = val y y′ (λ ())
      at (pin _) y y′ = val y y′ (λ ())

  S* : ℕ → Maybe (Tb.Listed (IE A))
  S* = Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])

  -- The elaborated source's cuts agree up to a position before its hangs.
  σe-ag : ∀ {N N′ l} → N ≤ N′ → ClS N l → AgreeTo l (σe N) (σe N′)
  σe-ag {N} {N′} {l} le cl = Cuts.Bounded.fwd (Rel.bounded* RS) {N} {l} cl le

  σe-back : ∀ {N N′ l e} → N ≤ N′ → ClS N l → σe N′ l e → σe N l e
  σe-back {l = l} {e} le cl y = proj₂ (upto (σe-ag {l = l} le cl) {l} {e} (≼-refl {l})) y

  annZs-same : ∀ {N N′ l} → N ≤ N′ → ClS N l → annZs (S* N) p* l ≡ annZs (S* N′) p* l
  annZs-same {N} {N′} {l} le cl =
    cong (λ c → sub (reader* p*) ∷ endZs c)
      (end-agree (S* N) (S* N′) (proj₁ (upto (σe-ag {l = l} le cl) {l} {end} (≼-refl {l}))) (proj₂ (upto (σe-ag {l = l} le cl) {l} {end} (≼-refl {l}))))

  -- A pulled placement, its event kept.
  rpp : ∀ {X : Set} {Sp′ P₁ Q₁ H₁ H₁* s₁ s₁*} (R : Rel {X} Sp′ P₁ Q₁ H₁ H₁* s₁ s₁*) → PutSame R → ∀ {N N′ k e l} ⦃ _ : OkAt Sp′ N ⦄ ⦃ _ : OkAt Sp′ N′ ⦄ → N ≤ N′
      → TR (P₁ N′) k e → Rel.Put R N′ k l → Cuts.Clear (λ M → TR (Q₁ M)) H₁* N l
      → TR (P₁ N) k e × Rel.Put R N k l × ⊤ × (Rel.Late R N′ k → Rel.Late R N k)
  rpp R same le x pl cl = let st = Stable.put-pull (Rel.stable R) le x pl cl in same le x pl cl , proj₁ (proj₂ st) , tt , proj₂ (proj₂ st)

  module _
    (nextσ : Next σc (Rel.Bd RS))
    (σ-off : ∀ {N N′ b g y q} → Rel.Bd RS N b g → σc N′ y (pin q) → ¬ b ⊑ q)
    (sameσ : PutSame RS) (sameβ : PutSame Rb)
    where

    -- A SOURCE ROW PUT BEFORE THE ELABORATED SOURCE'S HANGS IS THE SHALLOWER
    -- CUT'S, put there too.
    row-pull : ∀ {N N′ j e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → σc N′ j e → Unpinned e → ¬ Rel.Late RS N′ j → ClS N (Rel.φ RS N′ j)
             → σc N j e × ¬ Rel.Late RS N j × φσ N j ≡ φσ N′ j
    row-pull le x un nl cl = let (x₀ , nl₀ , eq) = Stable.pull (Rel.stable RS) le x un nl cl in x₀ , nl₀ , φσ-same x₀ x eq

    img-⊑ : ∀ N j → Rel.φ RS N j ⊑ φσ N j
    img-⊑ N j = ⊑-⊕ˡ (Rel.φ RS N j) (annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* j)

    pσ-pull : ∀ {N N′ j e l₀} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → σc N′ j e → Pσ N′ j l₀ → (∀ {l} → l ⊑ l₀ → ClS N l)
            → σc N j e × Pσ N j l₀ × (Rel.Late RS N′ j → Rel.Late RS N j)
    pσ-pull {N} {N′} {j} le x (inj₁ (refl , (e′ , x′ , un , nl))) cl with Rel.func RS x x′
    ... | refl = let (x₀ , nl₀ , eq) = row-pull le x un nl (cl (img-⊑ N′ j)) in x₀ , inj₁ (sym eq , (_ , x₀ , un , nl₀))
               , (λ lt → ⊥-elim (nl lt))
    pσ-pull {N} {N′} {j} le x (inj₂ (inj₁ (x′ , lt , l , (pl , e* , y) , ns , refl))) cl with Rel.func RS x x′
    ... | refl =
      let cll = cl (⊑-⊕ˡ l (annZs (S* N′) p* l)) ; (x₀ , pl₀ , _ , ll) = rpp RS sameσ le x pl cll
      in x₀ , inj₂ (inj₁ (x₀ , ll lt , l , (pl₀ , e* , σe-back {l = l} le cll y) , (λ _ _ → ll lt)
                         , cong (l ⊕ˡ_) (sym (annZs-same {l = l} le cll))))
         , (λ _ → ll lt)
    pσ-pull {N} {N′} {j} le x (inj₂ (inj₂ (q , x′ , l , q* , pl , y , refl))) cl with Rel.func RS x x′
    ... | refl =
      let cll = cl (⊑-snoc⁺ l) ; (x₀ , pl₀ , _) = rpp RS sameσ le x pl cll
      in x₀ , inj₂ (inj₂ (q , x₀ , l , q* , pl₀ , σe-back {l = l} le cll y , refl)) , (λ lt → ⊥-elim (subst (λ e → ¬ e ≡ skip) (Rel.func RS x′ x) (λ ()) (proj₁ (Corr.late-put (Rel.corr RS N′) lt x))))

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
      ⊑-inside {r*} {φσ N j} (⊑-trans (inside-⊑ r* (Rel.φ RS N j)
        (home-by p p* (ord-meet {asRow} (RestAt.twin RR N (ct-sib-fair N {0} (λ ())) x′ un nl)) (ord-meet {asRow} (RestAt.twin RR N (ct-sib-fair N {2} (λ ())) x′ un nl)) ins)) (img-⊑ N j))
    burst→ {N} {j} x (inj₂ (inj₁ (x′ , _ , l , (pl , _) , _ , refl))) ins =
      ⊑-inside {r*} {l ⊕ˡ annZs (S* N) p* l} (⊑-trans (inside-⊑ r* l (put-home→ (sib-ahead N {0} (λ ()) x′ pl) (sib-ahead N {2} (λ ()) x′ pl) ins)) (⊑-⊕ˡ l (annZs (S* N) p* l)))
    burst→ {N} {j} x (inj₂ (inj₂ (_ , x′ , l , _ , pl , _ , refl))) ins =
      ⊑-inside {r*} {l ⊕ [ ix 0 ]} (⊑-trans (inside-⊑ r* l (put-home→ (sib-ahead N {0} (λ ()) x′ pl) (sib-ahead N {2} (λ ()) x′ pl) ins)) (⊑-snoc⁺ l))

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
      let (x₀ , ps₀ , _) = pσ-pull le x ps (λ {l} u → burst-cl {N} {l₀} {l₀ ⊕ [ ix 0 ]} {l} cp hc (≺-ext l₀ []) (burst→ x ps ins) (⊑-≼ u))
          y = ct-conn← (Connecting.burst x₀ ins)
      in y , echo-re x₀ y ps₀

    -- Past it, while the body is alive.
    echo-pull : ∀ {N N′ j e l₀} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → σc N′ j e → CB.Al N′ j → Unpinned e → T (not (inside (p ⊕ [ ix 1 ]) j)) → Pσ N′ j l₀
              → ClQ N l₀ → σc N j e × Pσ N j l₀ × CB.Al N j × (Rel.Late RS N′ j → Rel.Late RS N j)
    echo-pull {N} {N′} {j} {l₀ = l₀} le x al₀ un nins ps cl = proj₁ pp , proj₁ (proj₂ pp) , proj₂ (alive-put (proj₁ pp) un (proj₁ (proj₂ pp))) al* , proj₂ (proj₂ pp)
      where
        al* = alive-back {N} {N′} {l₀} le cl (proj₁ (alive-put x un ps) al₀)
        pp = pσ-pull le x ps (λ {l} u → src-cl {N} {l₀} {l} cl al* (⊑-≼ u))

    nin-put : ∀ {N j e l} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Rel.Put RS N j l → T (not (inside (p ⊕ [ ix 1 ]) j)) → ¬ T (inside r* l)
    nin-put x pl nins i = T-not nins (burst← x pl i)

    -- THE ELABORATED SIDE KEEPS THE PIN: the annotation shows it one label
    -- down, and the connect one more.
    kept-row : ∀ {N j q l q*} ⦃ _ : OkAt Sp N ⦄ → σc N j (pin q) → CB.Al N q → T (not (inside (p ⊕ [ ix 1 ]) j)) → Rel.Put RS N j l → σe N l (pin q*)
             → TR (Q N) (l ⊕ [ ix 0 ] ⊕ [ ix 0 ]) (pin q*)
    kept-row {N} {j} {q} {l} {q*} x al₀ nins pl y =
      ct-conn*← (Connecting.kept (Ann.ann-kep n (elab ρι s) uρ* (lw* env) r* (admits-step (lw* env) a*) N y (not-T nin₂) (Rel.pin-in* RS y))
                                 (pin-alive N x pl y al₀) (not-T nin₁)
                                 (⊑-inside {q*} {l ⊕ [ ix 0 ]} (⊑-trans (inside-⊑ q* l (Rel.pin-in* RS y)) (⊑-snoc⁺ l))))
      where
        nin₂ : ¬ T (inside (r* ⊕ [ ix 1 ]) l)
        nin₂ i = nin-put x pl nins (⊑-inside {r*} {l} (⊑-trans (⊑-snoc⁺ r*) (inside-⊑ (r* ⊕ [ ix 1 ]) l i)))

        nin₁ : ¬ T (inside r* (l ⊕ [ ix 0 ]))
        nin₁ i with ⊑-snoc l (inside-⊑ r* (l ⊕ [ ix 0 ]) i)
        ... | inj₁ u  = nin-put x pl nins (⊑-inside {r*} {l} u)
        ... | inj₂ eq = ≺-irrefl {l} (≺-≼-≺ {l} {l ⊕ [ ix 0 ]} {l} (≺-ext l [])
                          (subst (_≼ l) eq (≼-trans {r*} {r* ⊕ [ ix 1 ]} {l} (⊑-≼ (⊑-snoc⁺ r*)) (Rel.after* RS y))))

    -- AN ELABORATED BODY END BEFORE THE HANGS IS THE DEEPER CUT'S: so a
    -- position the deeper cut's body is alive at lies before it.
    end-up : ∀ {N N′ d z} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → ClQ N z → βc N d end → Rel.φ Rb N d ≼ z
           → βc N′ d end × ¬ Rel.Late Rb N′ d × Rel.φ Rb N d ≡ Rel.φ Rb N′ d
    end-up {N} {N′} {d} {z} le cl xd dz with ct-end← (proj₁ (upto (CB*.BB.fwd {N} {Rel.φ Rb N d} clB le) {Rel.φ Rb N d} {end} (≼-refl {Rel.φ Rb N d})) (proj₂ (ct-end→ xd)))
      where
        clB : Cuts.Clear βc* (Rel.Bd* Rb) N (Rel.φ Rb N d)
        clB {b₁} bd = ≼-≺-≺ {Rel.φ Rb N d} {z} {b₁} dz (cl {b₁} (CB*.bodyB bd))
    ... | c , xc , nl , eq with Stable.pull (Rel.stable Rb) le xc tt nl (λ {b₁} bd → subst (_≺ b₁) eq (≼-≺-≺ {Rel.φ Rb N d} {z} {b₁} dz (cl {b₁} (CB*.bodyB bd))))
    ...   | x₀ , _ , _ with end-uniq (tab-at n b uρ′ D′ body-ad N) xd x₀
    ...     | refl = xc , nl , eq

    end-keeps : ∀ {N N′ d q z} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → ClQ N z → βc N d end → Rel.φ Rb N d ≼ z → CB.Al N′ q → q ≺ d
    end-keeps {N} {N′} {d} {q} {z} le cl xd dz al₀ = al₀ (proj₁ (end-up {N} {N′} {d} {z} le cl xd dz))

    -- A kept pin, by the source's pins of its connect.
    module Kept {N N′ j q l q*} ⦃ o : OkAt Sp N ⦄ ⦃ o′ : OkAt Sp N′ ⦄ (le : N ≤ N′) (x : σc N′ j (pin q)) (al₀ : CB.Al N′ q) (nins : T (not (inside (p ⊕ [ ix 1 ]) j)))
      (ins : T (inside q j)) (pl : Rel.Put RS N′ j l) (y : σe N′ l (pin q*)) (cp : ClQ N q*) (hc : HcQ N q* (l ⊕ [ ix 0 ] ⊕ [ ix 0 ])) where

      nin* : ¬ T (inside r* l)
      nin* = nin-put x pl nins

      al* : CB*.Al N q*
      al* = alive-back {N} {N′} {q*} le cp (pin-alive N′ x pl y al₀)

      cl : ClS N q*
      cl = src-cl {N} {q*} {q*} cp al* (≼-refl {q*})

      rq : r* ≼ q*
      rq = ≼-trans {r*} {r* ⊕ [ ix 1 ]} {q*} (⊑-≼ (⊑-snoc⁺ r*)) (Rel.pin-after* RS y)

      lm : l ≺ (l ⊕ [ ix 0 ] ⊕ [ ix 0 ])
      lm = ≺-trans {l} {l ⊕ [ ix 0 ]} {l ⊕ [ ix 0 ] ⊕ [ ix 0 ]} (≺-ext l []) (≺-ext (l ⊕ [ ix 0 ]) [])

      hcS : Cuts.HeldClear σe (Rel.Bd* RS) N q* l
      hcS {b} bd with T? (inside r* b)
      ... | yes i = ⊥-elim (nin* (⊑-inside {r*} {l} (⊑-trans (sub-between {r*} {b} {q*} (inside-⊑ r* b i) rq (⊑-≼ (Cuts.Bounded.held-under (Rel.bounded* RS) {N} {b} {q*} bd)))
                                     (inside-⊑ q* l (Rel.pin-in* RS y)))))
      ... | no ni = ≺-trans {l} {l ⊕ [ ix 0 ] ⊕ [ ix 0 ]} {b} lm (hc (CB*.keptB (ann-of bd) (not-T ni) al*))

      y₀ : σe N l (pin q*)
      y₀ = proj₂ (Cuts.Bounded.fwd-pin (Rel.bounded* RS) {N} {q*} {l} cl hcS le {l} (≼-refl {l})) y

      Res : Set
      Res = Pulled N (j ⊕ [ ix 0 ]) (pin q) (l ⊕ [ ix 0 ] ⊕ [ ix 0 ])

      pulled : σc N j (pin q) → Rel.Put RS N j l → CB.Al N q → Res
      pulled x₀ pl₀ alq = row , echo-re x₀ row (inj₂ (inj₂ (q , x₀ , l , q* , pl₀ , y₀ , refl)))
        where row = ct-conn← (Connecting.kept x₀ alq nins ins)

      -- Where the shallower body is alive at the connect.
      by-alive : CB.Al N q → Cuts.Clear σc (Rel.Bd RS) N q → Res
      by-alive alq clq = let (x₀ , pl₀) = Stable.pin-pull (Rel.stable RS) le x pl y clq cl hcS in pulled x₀ pl₀ alq

      -- BEFORE THE HANGS AS PUT: with no elaborated end up to where the pin
      -- is put, the source's hangs lie past it, and the pin is the shallower
      -- cut's; past an end that far, the source's hangs lie past the end,
      -- so past the connect the body is alive at.
      by-put : ClQ N (l ⊕ [ ix 0 ] ⊕ [ ix 0 ]) → Res
      by-put clm with end-by (Tab* n (ext ρι) b ρ*′ (p* ⊕ [ ix 0 ]) N) l
      ... | inj₂ al-l = pulled x₀ pl₀ alq
        where
          clS : ClS N l
          clS = src-cl {N} {l} {l} (λ {b} bd → ≺-trans {l} {l ⊕ [ ix 0 ] ⊕ [ ix 0 ]} {b} lm (clm bd)) al-l (≼-refl {l})

          pp = rpp RS sameσ le x pl clS
          x₀ = proj₁ pp
          pl₀ = proj₁ (proj₂ pp)

          alq : CB.Al N q
          alq {d} xd = ≼-≺-≺ {q} {j} {d} (⊑-≼ (inside-⊑ q j (Rel.pin-in RS x)))
                         (pin-before-body N xd tt (proj₁ (ct-end→ xd)) x₀ pl₀ (al-l (proj₂ (ct-end→ xd))))
      ... | inj₁ (d* , yd , dl) with ct-end← yd
      ...   | d , xd , nld , refl = res (m≤n⇒m<n∨m≡n le)
        where
          qd : q ≺ d
          qd = end-keeps {N} {N′} {d} {q} {l} le (λ {b} bd → ≺-trans {l} {l ⊕ [ ix 0 ] ⊕ [ ix 0 ]} {b} lm (clm bd)) xd dl al₀

          alq : CB.Al N q
          alq xc = subst (q ≺_) (end-uniq (tab-at n b uρ′ D′ body-ad N) xd xc) qd

          -- An annotated source hang lies past the elaborated end.
          past-end : ∀ {b* g*} → ct-ann-bd* N b* g* → Rel.φ Rb N d ≺ b*
          past-end {b*} bd* with ≼-or-≻ b* (Rel.φ Rb N d)
          ... | inj₂ lt = lt
          ... | inj₁ bd≼ with ≼-split {b*} {Rel.φ Rb N d} bd≼
          ...   | inj₂ eq = ⊥-elim (ct-gap-sb* bd* yd (subst (_⊑ b*) eq (⊑-refl b*)))
          ...   | inj₁ lt = ⊥-elim (≺-irrefl {b*} (CB*.src-clear {N} {b*}
                   (λ {b₂} bd₂ → ≺-trans {b*} {Rel.φ Rb N d} {b₂} lt (≼-≺-≺ {Rel.φ Rb N d} {l} {b₂} dl (≺-trans {l} {l ⊕ [ ix 0 ] ⊕ [ ix 0 ]} {b₂} lm (clm bd₂))))
                   (λ yc → subst (b* ≺_) (end-uniq (tab-at n (elab (ext ρι) b) uρ*′ D*′ body-ad* N) yd yc) lt) bd*))

          -- Deeper, where anything is new: the end is still the body's, and
          -- every source row before it is imaged or placed before its image.
          clq< : N < N′ → Cuts.Clear σc (Rel.Bd RS) N q
          clq< lt {b₁} {g} bd with ≼-or-≻ b₁ q
          ... | inj₂ qb = qb
          ... | inj₁ bq with next-any {b = b₁} g (λ { refl → Cuts.Bounded.held-under (Rel.bounded RS) bd }) (nextσ lt bd)
          ...   | v , _ , nw , at = ⊥-elim (None.none RS lt nextσ σ-off d (Rel.φ Rb N d) (ann-cl {N} {Rel.φ Rb N d} {Rel.φ Rb N d} past-end (≼-refl {Rel.φ Rb N d})) img put-skip put-pin
                                      nw (≺-trans {v} {q} {d} (at-≺ at bq (σ-off bd x)) qd))
            where
              up = end-up {N} {N′} {d} {l} le (λ {b} bd → ≺-trans {l} {l ⊕ [ ix 0 ] ⊕ [ ix 0 ]} {b} lm (clm bd)) xd dl
              xd′ = proj₁ up
              nl′ = proj₁ (proj₂ up)
              eq′ = proj₂ (proj₂ up)

              img : ∀ {y e} → σc N′ y e → Unpinned e → ¬ Rel.Late RS N′ y → y ≺ d → Rel.φ RS N′ y ≼ Rel.φ Rb N d
              img {y} xy un nly yd′ = ≼-trans {Rel.φ RS N′ y} {φσ N′ y} {Rel.φ Rb N d} (⊑-≼ (img-⊑ N′ y))
                (λ h → ≺-absurd {y} {d} yd′ (proj₁ (proj₂ (body-lvl xd′ xy un nly)) (subst (_≺ φσ N′ y) eq′ h)))

              put-skip : ∀ {y l₁ e′} → σc N′ y skip → Rel.Late RS N′ y → Rel.Put RS N′ y l₁ → σe N′ l₁ e′ → y ≺ d → l₁ ≼ Rel.φ Rb N d
              put-skip {y} {l₁} xy lty ply y* yd′ = ≼-trans {l₁} {l₁ ⊕ˡ annZs (S* N′) p* l₁} {Rel.φ Rb N d} (⊑-≼ (⊑-⊕ˡ l₁ (annZs (S* N′) p* l₁)))
                (λ h → ≺-absurd {y} {d} yd′ (proj₂ (proj₂ (proj₂ (body-pl xd′ xy (l₁ , (ply , _ , y*) , (λ _ _ → lty) , refl)))) (subst (_≺ (l₁ ⊕ˡ annZs (S* N′) p* l₁)) eq′ h)))

              put-pin : ∀ {y q₁ l₁ q₁*} → σc N′ y (pin q₁) → Rel.Put RS N′ y l₁ → σe N′ l₁ (pin q₁*) → y ≺ d → l₁ ≼ Rel.φ Rb N d
              put-pin {y} {l₁ = l₁} xy ply _ yd′ = ≺→≼ {l₁} {Rel.φ Rb N d} (≺-trans {l₁} {l₁ ⊕ [ ix 0 ]} {Rel.φ Rb N d} (≺-ext l₁ [])
                (subst ((l₁ ⊕ [ ix 0 ]) ≺_) (sym eq′) (Equivalence.to (proj₁ (pin-put N′ xd′ tt nl′ xy ply)) (ix0-first {y} {d} yd′ (proj₂ (ct-apart-bs xd′ xy))))))

          res : N < N′ ⊎ N ≡ N′ → Res
          res (inj₁ lt) = by-alive alq (clq< lt)
          res (inj₂ refl) = pulled x pl alq

    -- WHERE A SOURCE ROW IS PUT IS AN ANNOTATED ROW.
    pσ-row : ∀ {N j e l₀} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Pσ N j l₀ → Σ (Ev (AIE A)) (σc* N l₀)
    pσ-row _ (inj₁ (refl , (_ , x , un , nl))) = let (e , y , _) = φσ-row x un nl in e , y
    pσ-row _ (inj₂ (inj₁ (x , _ , l , (pl , _ , y) , _ , refl))) = let (e , y′ , _) = ann-row y (λ yc → σ-put-before x pl yc) in e , y′
    pσ-row _ (inj₂ (inj₂ (_ , _ , l , _ , _ , y , refl))) = pin-echo y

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
      let (x₀ , nl₀ , eq) = Stable.pull (Rel.stable Rb) le x un (λ l → nl (ct-late-body x l)) (λ {b} bd → subst (_≺ b) (ct-φc-body x) (cl (CB*.bodyB bd)))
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
        clS = src-cl {N} {φσ N′ j} {Rel.φ RS N′ j} cl₀ (alive-back {N} {N′} {φσ N′ j} le cl₀ (proj₁ (alive-put {l = φσ N′ j} x un (inj₁ (refl , (_ , x , un , nlS)))) al₀)) (⊑-≼ (img-⊑ N′ j))

        rp = row-pull le x un nlS clS

        same : ∀ {e₀} → σc N j e₀ → φσ N j ≡ φσ N′ j
        same _ = proj₂ (proj₂ rp)

        late₀ : ∀ {e₀} → σc N j e₀ → ¬ Late′ N (j ⊕ [ ix 0 ])
        late₀ y l = proj₁ (proj₂ rp) (proj₁ (ct-late-echo→ y l))

    put-pull : ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → CB.Cc N′ k e → Put′ N′ k l → ClQ N l → Pulled N k e l × (Late′ N′ k → Late′ N k)
    put-pull {N} {N′} {l = l} le (Connecting.body x) pu cl with if-t→ (body-true x) pu
    ... | pb , e* , y =
      let clB = λ {b} {g} (bd : Rel.Bd* Rb N b g) → cl (CB*.bodyB bd)
          (x₀ , pb₀ , _ , ll) = rpp Rb sameβ le x pb clB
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
    ... | _ , inj₂ (inj₂ (_ , x′ , l₁ , q* , pl , y , refl)) , refl with Rel.func RS x x′
    ...   | refl = Kept.by-put le x al₀ nins ins pl y (λ {b} c → ≼-≺-≺ {q*} {l₁ ⊕ [ ix 0 ] ⊕ [ ix 0 ]} {b} ql (cl c)) (λ c → cl c) (λ c → cl c) , (λ lt → ⊥-elim (subst (λ e → ¬ e ≡ skip) (Rel.func RS x x) (λ ()) (proj₁ (Corr.late-put (Rel.corr RS N′) (proj₁ (ct-late-echo→ x lt)) x))))
      where
        ql : q* ≼ (l₁ ⊕ [ ix 0 ] ⊕ [ ix 0 ])
        ql = ⊑-≼ (⊑-trans (inside-⊑ q* l₁ (Rel.pin-in* RS y)) (⊑-trans (⊑-snoc⁺ l₁) (⊑-snoc⁺ (l₁ ⊕ [ ix 0 ]))))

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
    pin-kept {N} {N′} {q = q} le x al₀ nins ins (inj₂ (inj₂ (_ , _ , l₁ , _ , pl , y₁ , refl))) refl y cq cp hc =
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
      in pin-burst le x ins ps eq (pin-inj (ct-func* (ct-conn*← (Connecting.burst (proj₂ (pσ-row x ps)) (burst→ x ps ins))) (subst (λ z → TR (Q N′) z _) eq y))) cp hc
    pin-pull le (Connecting.kept x al₀ nins ins) pu y cq cp hc =
      let (_ , ps , eq) = echo-un x pu in pin-kept le x al₀ nins ins ps eq y cq cp hc

    stable : Stable Sp (λ N → TR (P N)) (λ N → TR (Q N)) φ′ Put′ Late′ ct-bd ct-bd*
    stable = record
      { pull     = λ le x un nl cl → pull le (ct-conn→ x) un nl cl
      ; put-pull = λ le x pl cl → let ((x₀ , pl₀) , ll) = put-pull le (ct-conn→ x) pl cl in (_ , x₀) , pl₀ , ll
      ; pin-pull = λ le x pl y cq cp hc → pin-pull le (ct-conn→ x) pl y cq cp hc }

    -- THE CONNECT'S PULLED PLACEMENT KEEPS ITS EVENT.
    put-same : ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P N′) k e → Put′ N′ k l → ClQ N l → TR (P N) k e
    put-same le x pl cl = proj₁ (proj₁ (put-pull le (ct-conn→ x) pl cl))

