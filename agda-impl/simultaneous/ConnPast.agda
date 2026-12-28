{-# OPTIONS --safe --guardedness #-}

-- THE CONNECT'S BODY AND ITS SOURCE, each seen past the other.  A source
-- row or its put is another part's from under every other source row, so,
-- with the source's hot in scope, from the body (`row-up`, `put-up`): it
-- lies in no other row's lane, and beside its own readers' only.  A
-- body row
-- lies before a source pin's connect where its image lies before the
-- elaborated pin's (`pin-past`): between the two it would lie in the lane
-- of a source row under the connect.
module simultaneous.ConnPast where

open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence; mk⇔; _⇔_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; subst; subst₂; sym; cong)
open import Relation.Nullary using (¬_; yes; no)

open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; Unpinned; end; pin; _≺_)
open import denotation.Laws.Modulus using (≺-ext; ≺-≼-≺; ≺-trans; ≼-≺-≺; ≺-irrefl; ≺-absurd; ≼-or-≻; ≼-split; ≺→≼)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼; ⊑-trans; ⊑-snoc⁺; inside-⊑; InvAt)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.TableCorr using (Rel; module Rel; OkAt)
open import simultaneous.TableKit using (Rows)
open import simultaneous.PosUnder using (sub-between)
open import simultaneous.OwnRows using (Own)
open import simultaneous.ConnApart using (conn-through; conn-apart)
open import simultaneous.PosUnder using (ix0-first)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TablePos using (asRow; asPut; asRoot; inst-ˡ; Tab*; Order; Ahead; _⊕ˡ_; ⊕ˡ-++; ⊕-ˡ; ⊑-⊕ˡ; other)
open import simultaneous.TableDen using (admits-step; row-free; tab-at)
open import simultaneous.TableFair using (Fair; Parts; fair-ord; fair-read; fair-root; fair-tf; module Seated)
open import simultaneous.TableEnv using (own-lane; RestAt; Out; World; maps; lw; lw*)
open import simultaneous.TableHot using (annZs; reader*; module ConnEnv)
open import simultaneous.PosDown using (lane-dn; as-ext; bh-btw; ext⇔; lane-or-over; ix-lane; past-dn)
open import simultaneous.ConnCx using (ConnCx; module ConnCx)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnFair using (module ConnFair)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (elab; annotate)

module ConnPas {Γ A B} (cx : ConnCx Γ A B) where

  open ConnCx cx

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open Conn n s b ρ uρ ρι ρ* uρ* env p p* a a* using (module ConnTab)
  open ConnTab Rs Ob al lk
  open ConnFair n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk using (A0; A0*; A1; A1*; LiveS; zs; ez; ψσ; mkSeen; Readers; Makers; extend; row-made; row-read; own-aside; ct-body-src-good)

  -- The children's order facts.
  RB = Out.rest Ob
  RR = Out.rest Rs

  -- An elaborated source row, down the annotation.
  zs* : ℕ → Pos → List Label
  zs* N l = annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l

  Fair₀ Fair₁ : ℕ → Pos → Pos → _ → Pos → Pos → Set₁
  Fair₀ = Fair (maps env) ρ
  Fair₁ = Fair (Ψ′ Rs) ρ′

  -- A live source row is the source's; a pinned or a late one is not live.
  live-row : ∀ {N j} → LiveS N j → Own (σc N) (Rel.Late RS N) j
  live-row {N} (e , r , un , nl) = e , src-row N r , un , nl

  pin-dead : ∀ {N k j r} → σc N k (pin r) → LiveS N j → ¬ k ≡ j
  pin-dead {N} x l refl = let (_ , x′ , un , _) = live-row l in subst Unpinned (Rel.func RS x′ x) un

  late-dead : ∀ {N k j} → Rel.Late RS N k → LiveS N j → ¬ k ≡ j
  late-dead lt l refl = proj₂ (proj₂ (proj₂ l)) lt

  ----------------------------------------------------------------------
  -- Another source row, seen from under a live one's lane

  below-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {j j′ e} → σc N j e → Unpinned e → ¬ Rel.Late RS N j → LiveS N j′ → ¬ j ≡ j′ → ∀ y y* ws ws*
            → Fair₀ N (j′ ⊕ [ sub y ]) (ψσ N j′ ⊕ [ sub y* ]) asRow (j ⊕ˡ ws) (ψσ N j ⊕ˡ ws*)
  below-src N {j} {j′} x un nl l ne y y* ws ws* = let (_ , x′ , un′ , nl′) = live-row l in
    subst₂ (λ f u → Fair₀ N (j′ ⊕ [ sub y ]) f asRow (j ⊕ˡ ws) u)
      (⊕ˡ-++ (Rel.φ RS N j′) (zs N j′) [ sub y* ]) (⊕ˡ-++ (Rel.φ RS N j) (zs N j) ws*)
      (proj₁ (RestAt.fair-below RR N x′ un′ nl′ (sub y) [] (sub (reader* p*)) (ez N j′ ++ [ sub y* ])) ws (zs N j ++ ws*) x un nl ne)

  below-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {k j′ e l} → σc N k e → Rel.Put RS N k l → LiveS N j′ → ¬ k ≡ j′ → ∀ y y* ws ws*
            → Fair₀ N (j′ ⊕ [ sub y ]) (ψσ N j′ ⊕ [ sub y* ]) asPut (k ⊕ˡ ws) (l ⊕ˡ ws*)
  below-put N {k} {j′} {e} {l} x pl lv ne y y* ws ws* = let (_ , x′ , un′ , nl′) = live-row lv in
    subst (λ f → Fair₀ N (j′ ⊕ [ sub y ]) f asPut (k ⊕ˡ ws) (l ⊕ˡ ws*)) (⊕ˡ-++ (Rel.φ RS N j′) (zs N j′) [ sub y* ])
      (proj₂ (RestAt.fair-below RR N x′ un′ nl′ (sub y) [] (sub (reader* p*)) (ez N j′ ++ [ sub y* ])) ws ws* x pl ne)

  ----------------------------------------------------------------------
  -- Seen with the source's hot in scope

  -- A SOURCE ROW'S PLAIN DESCENDANT: beside its own row's lanes, and
  -- another part's from every other's.
  row-up : ∀ N ⦃ _ : OkAt Sp N ⦄ {f f* j e c} → σc N j e → Unpinned e → ¬ Rel.Late RS N j → ∀ ws ws*
         → Fair₀ N f f* asRow (j ⊕ˡ (ix c ∷ ws)) (ψσ N j ⊕ˡ (ix c ∷ ws*)) → Fair₁ N f f* asRow (j ⊕ˡ (ix c ∷ ws)) (ψσ N j ⊕ˡ (ix c ∷ ws*))
  row-up N {f} {f*} {j} {e} {c} x un nl ws ws* F = extend N F (λ _ q → as-ext {y = j} {ψσ N j} [] [] (ix c ∷ ws) (ix c ∷ ws*) (as-ext {y = j} {Rel.φ RS N j} [] [] [] (zs N j) (own-aside N x un nl q))) ords rds mks
    where
      ords : ∀ {j′} → LiveS N j′ → ∀ y y* → Order asRow (j ⊕ˡ (ix c ∷ ws)) (ψσ N j ⊕ˡ (ix c ∷ ws*)) (j′ ⊕ [ sub y ]) (ψσ N j′ ⊕ [ sub y* ])
      ords {j′} l y y* with j ≟ᵖ j′
      ... | yes refl = ix-lane j (ψσ N j) ws ws*
      ... | no ne    = fair-ord (below-src N x un nl l ne y y* (ix c ∷ ws) (ix c ∷ ws*))

      img : ψσ N j ⊕ˡ (ix c ∷ ws*) ≡ Rel.φ RS N j ⊕ˡ (zs N j ++ ix c ∷ ws*)
      img = sym (⊕ˡ-++ (Rel.φ RS N j) (zs N j) (ix c ∷ ws*))

      rds : Readers N (j ⊕ˡ (ix c ∷ ws)) (ψσ N j ⊕ˡ (ix c ∷ ws*))
      rds i {h} {v} {ys} {v*} {ys*} l@(_ , r , _) e₁ e* with lane-or-over j (ix c ∷ ws) {h} {v} {ys} e₁
      ... | inj₂ jh          = ⊥-elim (row-free n s uρ (lw env) (admits-step (lw env) a) N x i r jh)
      ... | inj₁ (ys′ , eqj) = row-read N (zs N j ++ ix c ∷ ws*) x un nl i {h} {v} {ys′} {v*} {ys*} l eqj (trans (sym img) e*)

      mks : Makers N (j ⊕ˡ (ix c ∷ ws)) (ψσ N j ⊕ˡ (ix c ∷ ws*))
      mks {t} {l} e₁ e* = row-made N x un nl (t , l , trans (sym (inst-ˡ j (ix c ∷ ws))) e₁ , trans (sym (trans (cong instantOf img) (inst-ˡ (Rel.φ RS N j) (zs N j ++ ix c ∷ ws*)))) e*)

  -- A SOURCE ROW'S PUT, the row not live: another part's from every lane.
  put-up : ∀ N ⦃ _ : OkAt Sp N ⦄ {f f* k e l} → σc N k e → Rel.Put RS N k l → (∀ {j} → LiveS N j → ¬ k ≡ j) → ∀ ws ws*
         → Fair₀ N f f* asPut (k ⊕ˡ ws) (l ⊕ˡ ws*) → Fair₁ N f f* asPut (k ⊕ˡ ws) (l ⊕ˡ ws*)
  put-up N x pl ne ws ws* F = extend N F (λ ()) (λ lv y y* → fair-ord (below-put N x pl lv (ne lv) y y* ws ws*))
    (λ i {h} {v} {ys} {v*} {ys*} l e e* → mkSeen λ lv y y* → fair-read (below-put N x pl lv (ne lv) y y* ws ws*) i {h} {v} {ys} {v*} {ys*} l e e*)
    (λ e e* → mkSeen λ lv y y* → fair-root (below-put N x pl lv (ne lv) y y* ws ws*) e e*)

  ----------------------------------------------------------------------
  -- The source's parts seen from a pair, down the annotation

  SParts : ℕ → Pos → Pos → (Pos → Set) → Set₁
  SParts N w w* K = Parts (maps env) ρ RS N w w* K

  row₀ : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w* K} → SParts N w w* K → ∀ {j e} → σc N j e → Unpinned e → ¬ Rel.Late RS N j → K j → ∀ ws ws*
       → Fair₀ N w w* asRow (j ⊕ˡ ws) (φσ N j ⊕ˡ ws*)
  row₀ N {w} {w*} PS {j} x un nl kj ws ws* = subst (Fair₀ N w w* asRow (j ⊕ˡ ws)) (⊕ˡ-++ (Rel.φ RS N j) (zs N j) ws*) (proj₁ PS ws (zs N j ++ ws*) x un nl kj)

  row₁ : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w* K} → SParts N w w* K → ∀ {j e c} → σc N j e → Unpinned e → ¬ Rel.Late RS N j → K j → ∀ ws ws*
       → Fair₁ N w w* asRow (j ⊕ˡ (ix c ∷ ws)) (φσ N j ⊕ˡ (ix c ∷ ws*))
  row₁ N PS {c = c} x un nl kj ws ws* = row-up N x un nl ws ws* (row₀ N PS x un nl kj (ix c ∷ ws) (ix c ∷ ws*))

  put₀ : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w* K} → SParts N w w* K → ∀ {j l₀} → Pσ N j l₀ → K j → ∀ ws ws*
       → Fair₀ N w w* asPut (j ⊕ˡ ws) (l₀ ⊕ˡ ws*)
  put₀ N PS (inj₁ (refl , (_ , x , un , nl))) kj ws ws* = fair-tf (row₀ N PS x un nl kj ws ws*)
  put₀ N {w} {w*} PS {j} (inj₂ (inj₁ (x , _ , l , (pl , _) , _ , refl))) kj ws ws* =
    subst (Fair₀ N w w* asPut (j ⊕ˡ ws)) (⊕ˡ-++ l (zs* N l) ws*) (proj₂ PS ws (zs* N l ++ ws*) x pl kj)
  put₀ N PS (inj₂ (inj₂ (_ , x , _ , _ , pl , _ , refl))) kj ws ws* = proj₂ PS ws (ix 0 ∷ ws*) x pl kj

  put₁ : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w* K} → SParts N w w* K → ∀ {j l₀ c} → Pσ N j l₀ → K j → ∀ ws ws*
       → Fair₁ N w w* asPut (j ⊕ˡ (ix c ∷ ws)) (l₀ ⊕ˡ (ix c ∷ ws*))
  put₁ N PS (inj₁ (refl , (_ , x , un , nl))) kj ws ws* = fair-tf (row₁ N PS x un nl kj ws ws*)
  put₁ N {w} {w*} PS {j} {c = c} (inj₂ (inj₁ (x , lt , l , (pl , _) , _ , refl))) kj ws ws* =
    subst (Fair₁ N w w* asPut (j ⊕ˡ (ix c ∷ ws))) (⊕ˡ-++ l (zs* N l) (ix c ∷ ws*))
      (put-up N x pl (late-dead lt) (ix c ∷ ws) (zs* N l ++ (ix c ∷ ws*)) (proj₂ PS (ix c ∷ ws) (zs* N l ++ (ix c ∷ ws*)) x pl kj))
  put₁ N PS {c = c} (inj₂ (inj₂ (_ , x , _ , _ , pl , _ , refl))) kj ws ws* =
    put-up N x pl (pin-dead x) (ix c ∷ ws) (ix 0 ∷ ix c ∷ ws*) (proj₂ PS (ix c ∷ ws) (ix 0 ∷ ix c ∷ ws*) x pl kj)

  -- The source's parts, seen from the body's subscription.
  from-body : ∀ N ⦃ _ : OkAt Sp N ⦄ → SParts N A0 A0* (λ _ → ⊤)
  from-body N = RestAt.fair-apart RR N (ct-body-src-good N)

  ----------------------------------------------------------------------
  -- The body's rows against the source's pins

  -- An elaborated body row leads no annotated source row's first child.
  ct-apart-bs* : ∀ {N y e k e₀} → βc* N y e → σc* N k e₀ → ¬ y ⊑ (k ⊕ [ ix 0 ]) × ¬ (k ⊕ [ ix 0 ]) ⊑ y
  ct-apart-bs* = conn-apart ρ* uρ* (lw* env) n (annotate (elab ρι s)) (elab (ext ρι) b) p* a* hD* uρ*′ body-ad* hD*-row

  -- A body row where a source pin is put: ordered as its image is.
  pin-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e j q l} → βc N k e → Unpinned e → ¬ Rel.Late Rb N k → σc N j (pin q) → Rel.Put RS N j l
          → Ahead (j ⊕ [ ix 0 ]) (l ⊕ [ ix 0 ]) k (Rel.φ Rb N k)
  pin-put N {j = j} {l = l} xb un nl x pl =
    RestAt.twin RB N (put-up N x pl (pin-dead x) [ ix 0 ] [ ix 0 ] (proj₂ (from-body N) [ ix 0 ] [ ix 0 ] x pl tt)) xb un nl

  -- So where the pin is put before the image, the pin lies before the row.
  pin-before-body : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e j q l} → βc N k e → Unpinned e → ¬ Rel.Late Rb N k → σc N j (pin q) → Rel.Put RS N j l
                  → l ≺ Rel.φ Rb N k → j ≺ k
  pin-before-body N {k} {j = j} {l = l} xb un nl x pl lt =
    let (o , nlk , _) = pin-put N xb un nl x pl
    in ≺-trans {j} {j ⊕ [ ix 0 ]} {k} (≺-ext j []) (Equivalence.from o (ix0-first {l} {Rel.φ Rb N k} lt nlk))

  -- A BODY ROW IMAGED BEFORE AN ELABORATED PIN'S CONNECT LIES BEFORE THE
  -- PIN'S OWN.
  pin-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e j q l q*} → βc N k e → Unpinned e → ¬ Rel.Late Rb N k → σc N j (pin q) → Rel.Put RS N j l → σe N l (pin q*)
           → Rel.φ Rb N k ≺ q* → k ≺ q
  pin-past N {k} {j = j} {q} {l} {q*} xb un nl x pl y lt with ≼-or-≻ q k
  ... | inj₂ kq = kq
  ... | inj₁ qk = ⊥-elim (in-lane (conn-through ρ uρ (lw env) n s b p a hD uρ′ body-ad hD-row (proj₁ (InvAt.pinned (tab-at n s uρ (lw env) (admits-step (lw env) a) N) x)) xb qk′))
    where
      -- the row lies before where the pin is, so under its connect
      kj : k ≺ (j ⊕ [ ix 0 ])
      kj = let (o , nlk , _ , njk) = pin-put N xb un nl x pl
               lk′ = ≺-≼-≺ {Rel.φ Rb N k} {q*} {l ⊕ [ ix 0 ]} lt (⊑-≼ (⊑-trans (inside-⊑ q* l (Rel.pin-in* RS y)) (⊑-snoc⁺ l)))
           in other {j ⊕ [ ix 0 ]} {k} (proj₂ (ct-apart-bs xb x)) (λ jk → ≺-absurd {Rel.φ Rb N k} {l ⊕ [ ix 0 ]} lk′ (Equivalence.to o jk))

      qk′ : q ⊑ k
      qk′ = sub-between {q} {j ⊕ [ ix 0 ]} {k} (⊑-trans (inside-⊑ q j (Rel.pin-in RS x)) (⊑-snoc⁺ j)) qk (≺→≼ {k} {j ⊕ [ ix 0 ]} kj)

      in-lane : ¬ (Σ Pos λ h → Σ Pos λ v → Σ (Ev A) λ e₀ → Rows (hotOf (σ N)) h e₀ × q ⊑ h × (h ⊕ [ sub v ]) ⊑ k)
      in-lane (h , v , _ , r , qh , ys , eq₀)
        with Seated.held (RestAt.own-seat RB N xb un nl (ix 0) [] (ix 0) []) (here refl) {h} {_} {v} {ys ++ [ ix 0 ]} [] r
               (lane-dn {k} {h} {v} {ys} [ ix 0 ] (trans eq₀ (⊕-ˡ (h ⊕ [ sub v ]) ys)))
      ... | lv with live-row lv | own-lane RB N xb un nl (here refl) {h} {v} {ys} lv (trans eq₀ (⊕-ˡ (h ⊕ [ sub v ]) ys))
      ...   | (_ , xh , unh , nlh) | v* , ys* , e* , _ = let u = subst (ψσ N h ⊑_) (sym e*) (⊑-⊕ˡ (ψσ N h) (sub v* ∷ ys*)) in ≺-irrefl {h} (≺-≼-≺ {h} {q} {h}
                (RestAt.pin-own RR N xh unh nlh x pl y (≼-≺-≺ {Rel.φ RS N h} {Rel.φ Rb N k} {q*} (⊑-≼ (⊑-trans (⊑-⊕ˡ (Rel.φ RS N h) (zs N h)) u)) lt)) (⊑-≼ qh))

  -- THE BODY IS ALIVE AT AN ELABORATED PIN'S CONNECT where it is at the
  -- pin's own: no elaborated end falls before it.
  Alive Alive* : ℕ → Pos → Set
  Alive  N z = ∀ {c} → βc N c end → z ≺ c
  Alive* N z = ∀ {c} → βc* N c end → z ≺ c

  pin-alive : ∀ N ⦃ _ : OkAt Sp N ⦄ {j q l q*} → σc N j (pin q) → Rel.Put RS N j l → σe N l (pin q*) → Alive N q → Alive* N q*
  pin-alive N {j} {q} {l} {q*} x pl y al₀ {c*} yc with ct-end← yc
  ... | c , xc , nl , refl with ≼-or-≻ (Rel.φ Rb N c) q*
  ...   | inj₂ lt = lt
  ...   | inj₁ le with ≼-split {Rel.φ Rb N c} {q*} le
  ...     | inj₁ lt = ⊥-elim (≺-absurd {q} {c} (al₀ xc) (pin-past N xc tt nl x pl y lt))
  ...     | inj₂ eq = ⊥-elim (proj₁ (ct-apart-bs* yc (proj₂ (pin-echo y)))
                        (subst (_⊑ (l ⊕ [ ix 0 ] ⊕ [ ix 0 ])) (sym eq) (⊑-trans (inside-⊑ q* l (Rel.pin-in* RS y)) (⊑-trans (⊑-snoc⁺ l) (⊑-snoc⁺ (l ⊕ [ ix 0 ]))))))
