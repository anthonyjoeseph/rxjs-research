{-# OPTIONS --guardedness #-}

-- A READER OF THE CONNECT'S HOT, RELATED TO THE ELABORATED READER
-- (`conn-hot`): its correspondence, its hangs and its order facts, over
-- the map `HotReader` reads off the two.
module simultaneous.ConnReader where

open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (true; false; T; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Unit using (⊤; tt)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (¬_; no)
open import Function using (Equivalence)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; cascade; _⊕_)
open import denotation.Events using (Timeline; fresh; <ᵖ-part)
open import Data.Bool.Properties using (T-≡)
open import denotation.EmissionSet using (out; end; Unpinned; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺→≼; ≺-≼-≺; ≼-≺-≺; ≼-refl)
open import denotation.Laws.Worlds using (_⊑_; ⊑-snoc⁺; ⊑-≼; here; ⊕-assoc)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf; rows)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (Rel; Stable; OkAt; across-of; steady-of; Same; same; φ≡; nl→; lt→; put→; Corr)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.Horizon using (Tag; module Cuts)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut)
open import denotation.Up using (up; up-⊕)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TablePos using (asRow; asRoot; Ren; Tab; _⊕ˡ_; ⊑-⊕ˡ; Linked; Lvl; cut; Alike; shownᵇ; cut-put; Order;
  Placed; lane-snoc; inst-ˡ; ord-ext; ⊕-ˡ; ψ; ⊕ˡ-⊕; ⊕ˡ-++)
open import simultaneous.TableHot using (reader*; endZs; annZs; module ConnEnv)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.HotOff using (LaneOff; OffHot; ReadAt; Shown; above; gone; laned; own)
open import simultaneous.PosDown using (Aside; lane-dn)
open import simultaneous.HotReader using (headOr; false≢true; module ReaderTab)
open import simultaneous.TableDen using (Aligned; AlignedAt; Admits; dbd)
open import simultaneous.TableFair using (EnvCut; Hid; LinkedOn; BdFair; Prior; Fair; Good; Parts; Seated; Live; fair-lanes)
open import simultaneous.TableFair using () renaming (under to lane-of)
open import simultaneous.TableEnv using (Heard; relMap; Rest; Out; out; same-bd; EnvR; maps; lw; lw*; EnvTo; EnvFrom; World; PutPast;
  RestAt; HotOffR)
open import simultaneous.TreeBounded using (tree-bounded)
open import simultaneous.HorizonTree using (bd; bdP)
open import simultaneous.TableFlat using (if-≡; module TabRows)
open import simultaneous.TableRows using (RjRow; unpin)
open import simultaneous.LaneEnd using (corr-end)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; reader)
open TabRows using (endAt; endsOf; endAt-I; ends-tr; endAt-E; outAt; outAt-E)

module ReaderRec {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp₀)
  (al₀ : Aligned (maps env) ρ Sp₀ p p*) (lk₀ : LinkedOn (maps env) ρ Sp₀ p p*) n′ (q q* : Pos) where
  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*

  open ReaderTab n s ρ uρ ρι ρ* uρ* env p p* a a* Rs n′ q q*
  open ConnFair n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀ using (ct-body-src-good)

  -- THE READER'S CORRESPONDENCE.
  postulate
    rd-corr : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → Aligned (Ψ′ Rs) ρ′ Sp q q* → LinkedOn (Ψ′ Rs) ρ′ Sp q q*
            → ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr q q* (φᵣ N) (Putᵣ N) (Lateᵣ N) (Heard (ext ρι) ρ*′ N) (TR (P N)) (TR (Q N))

  -- The reader's boundaries, its hot's; the elaborated reader's, its
  -- tree's.
  rd-bd : ℕ → Pos → Tag → Set
  rd-bd = bdP n′ (connected (here refl)) ρ′ uρ′ (dbd D′) q

  rd-bd* : ℕ → Pos → Tag → Set
  rd-bd* = bd n′ (elab (ext ρι) (connected (here refl))) ρ*′ uρ*′ (dbd D*′) q*

  -- THE READER'S HANGS: each partner pair cuts every hot in scope alike,
  -- the read hot as the source's own pair cuts it.
  postulate
    rd-bcorr-env : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                 → ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (P N)) (Lateᵣ N)) (φᵣ N) (OwnPut (TR (P N)) (Putᵣ N)) (rd-bd N) (rd-bd* N)
                                      (λ z z* → EnvCut (Ψ′ Rs) ρ′ N z z* × BdFair (Ψ′ Rs) ρ′ N q q* (TR (P N)) (φᵣ N) (Lateᵣ N) z z*)
    rd-stable : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → Aligned (Ψ′ Rs) ρ′ Sp q q* → LinkedOn (Ψ′ Rs) ρ′ Sp q q*
              → Stable Sp (λ N → TR (P N)) (λ N → TR (Q N)) φᵣ Putᵣ Lateᵣ rd-bd rd-bd*

  rd-bounded* : Admits D*′ q* → Cuts.Bounded (λ N → TR (Q N)) rd-bd*
  rd-bounded* ad* = tree-bounded false n′ (elab (ext ρι) (connected (here refl))) ρ*′ uρ*′ D*′ q* ad*

  rd-bcorr : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
           → ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (P N)) (Lateᵣ N)) (φᵣ N) (OwnPut (TR (P N)) (Putᵣ N)) (rd-bd N) (rd-bd* N)
  rd-bcorr ad ad* al lk N = Inter.forget _ _ _ _ _ (rd-bcorr-env ad ad* al lk N)

  rd-bounded : Admits D′ q → Cuts.Bounded (λ N → TR (P N)) rd-bd
  rd-bounded ad = tree-bounded true n′ (connected (here refl)) ρ′ uρ′ D′ q ad

  rel′ : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → LinkedOn (Ψ′ Rs) ρ′ Sp q q* → Rel Sp P Q q q*
  rel′ ad ad* al lk = record
    { φ = φᵣ ; Put = Putᵣ ; Late = Lateᵣ ; Hd = Heard (ext ρι) ρ*′ ; corr = rd-corr ad ad* al lk ; bk = bkᵣ ; in-bk = λ x → rd-in-bk x ; pb-few = rd-pb-few
    ; func = Gen.rd-func ad ad* ; func* = Gen.rd-func* ad ad* ; flat = Gen.rd-flat ad ad* ; flat* = Gen.rd-flat* ad ad*
    ; pin-in = rd-pin-in ; pin-in* = rd-pin-in* ; got = rd-got ; got* = rd-got*
    ; after = rd-after ; after* = rd-after* ; after-φ = rd-after-φ al ; pin-after* = rd-pin-after*
    ; Bd = rd-bd ; Bd* = rd-bd* ; bounded = rd-bounded ad ; bounded* = rd-bounded* ad* ; bcorr = rd-bcorr ad ad* al lk
    ; across = across-of (rd-bcorr ad ad* al lk) (rd-stable ad ad* al lk) ; steady = steady-of (rd-stable ad ad* al lk) }

  -- THE READER'S ORDER FACTS: each row linked to its image; its end
  -- cutting every hot alike with the elaborated reader's; every pair
  -- before the reader cutting its rows alike; and a put past every
  -- earlier shown row's image.
  postulate
    rd-linked : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
              → ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → Unpinned e → ¬ Lateᵣ N k → Linked k (φᵣ N k)
    rd-cuts-end : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                → ∀ N ⦃ _ : OkAt Sp N ⦄ {k} → TR (P N) k end → AlignedAt (Ψ′ Rs) ρ′ N k (headOr (q* ⊕ [ last ]) (endsOf (Q N)))
    -- the elaborated reader ends in its own subscribe, or one label
    -- under the annotation's end past the subscription, that end under
    -- its source's end: the annotation's concat ends its `of` past the
    -- source's reader
    rd-end-src* : Admits D*′ q* → ∀ N {c} → TR (Q N) c end
                → c ≡ q* ⊕ [ last ] × (∀ {w} → TR (S* N) w end → ¬ q* ≺ annEnd w)
                ⊎ Σ Pos λ w → TR (S* N) w end × q* ≺ annEnd w × c ≡ annEnd w ⊕ [ sub q* ]
    rd-seen   : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
              → ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → AlignedAt (Ψ′ Rs) ρ′ N u u* → Lvl u u* q q* → u ≺ q → Alike (relMap (rel′ ad ad* al lk) N) (TR (P N)) u u*

  -- THE ELABORATED READER ENDS NO LATER THAN ITS SOURCE'S END READ PAST
  -- THE SUBSCRIPTION.  The annotation's end lies under the image a label
  -- before the reader's subscription's, and a reader ending in its own
  -- subscribe lies before the image, which the subscription is not over.
  rd-end-at : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
            → ∀ N ⦃ _ : OkAt Sp N ⦄ {h} → Rows (hotOf (σ N)) h end → q ≺ h → headOr (q* ⊕ [ last ]) (endsOf (Q N)) ≼ imgAt N (Rel.φ R₀ N h)
  rd-end-at ad ad* al lk N {h} m qh =
    subst (headOr (q* ⊕ [ last ]) (endsOf (Q N)) ≼_) (sym img≡)
      (heads (_≼ (x ⊕ [ sub q* ])) (endsOf (Q N)) dflt (λ c∈ → ends′ (ends-tr (Q N) c∈)))
    where
      open EndRow N (src-ok lk N) m

      lv : Lvl q q* h (annEnd φh)
      lv = ann-lvl (cut (al (here refl) N) m tt nl₀)

      dflt : (q* ⊕ [ last ]) ≼ (x ⊕ [ sub q* ])
      dflt = ≺→≼ {q* ⊕ [ last ]} {x ⊕ [ sub q* ]} (last-under φh (proj₁ lv qh) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ lv))))))

      before : (annEnd φh ⊕ [ sub q* ]) ≼ (x ⊕ [ sub q* ])
      before = ≺→≼ {annEnd φh ⊕ [ sub q* ]} {x ⊕ [ sub q* ]}
                 (subst (_≺ (x ⊕ [ sub q* ])) (sym (⊕-assoc x (ix 1 ∷ last ∷ []) [ sub q* ]))
                   (Equivalence.from T-≡ (<ᵖ-part x (last ∷ sub q* ∷ []) [] refl)))

      case : ∀ {c} → c ≡ q* ⊕ [ last ] × (∀ {w} → TR (S* N) w end → ¬ q* ≺ annEnd w) ⊎ (Σ Pos λ w → TR (S* N) w end × q* ≺ annEnd w × c ≡ annEnd w ⊕ [ sub q* ]) → c ≼ (x ⊕ [ sub q* ])
      case (inj₁ (eq , _))                = subst (_≼ (x ⊕ [ sub q* ])) (sym eq) dflt
      case (inj₂ (w , yw , _ , eq)) = subst (_≼ (x ⊕ [ sub q* ])) (sym (trans eq (cong (λ z → annEnd z ⊕ [ sub q* ]) (at-end yw)))) before

      ends′ : ∀ {c} → TR (Q N) c end → c ≼ (x ⊕ [ sub q* ])
      ends′ y = case (rd-end-src* ad* N y)

  -- A SOURCE ENDED BEFORE THE READER: the elaborated reader ends in its
  -- own subscribe, its subscription not before the annotation's end, the
  -- source's end's image.
  rd-late-end : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
              → ∀ N ⦃ _ : OkAt Sp N ⦄ {h} → Rows (hotOf (σ N)) h end → ¬ q ≺ h → headOr (q* ⊕ [ last ]) (endsOf (Q N)) ≼ (q* ⊕ [ last ])
  rd-late-end ad ad* al lk N {h} m nqh =
    heads (_≼ (q* ⊕ [ last ])) (endsOf (Q N)) (≼-refl {q* ⊕ [ last ]}) (λ c∈ → ends′ (ends-tr (Q N) c∈))
    where
      open EndRow N (src-ok lk N) m

      lv : Lvl q q* h (annEnd φh)
      lv = ann-lvl (cut (al (here refl) N) m tt nl₀)

      case : ∀ {c} → c ≡ q* ⊕ [ last ] × (∀ {w} → TR (S* N) w end → ¬ q* ≺ annEnd w) ⊎ (Σ Pos λ w → TR (S* N) w end × q* ≺ annEnd w × c ≡ annEnd w ⊕ [ sub q* ]) → c ≼ (q* ⊕ [ last ])
      case (inj₁ (eq , _))                 = subst (_≼ (q* ⊕ [ last ])) (sym eq) (≼-refl {q* ⊕ [ last ]})
      case (inj₂ (w , yw , qc , _)) =
        ⊥-elim (nqh (proj₁ (proj₂ lv) (subst (λ z → q* ≺ annEnd z) (at-end yw) qc)))

      ends′ : ∀ {c} → TR (Q N) c end → c ≼ (q* ⊕ [ last ])
      ends′ y = case (rd-end-src* ad* N y)

  -- THE READER AS ANOTHER PART: its rows' and puts' order against a pair
  -- fair to it, and fair to a pair under or apart from it.
  postulate
    rd-img-apart  : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (P N) k e → TR (P N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Lateᵣ N k → ¬ Lateᵣ N k′ → ¬ k ≡ k′
                  → ¬ φᵣ N k ⊑ φᵣ N k′
    rd-put-img    : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (P N) k e → Putᵣ N k l → TR (P N) k′ e′ → Unpinned e′ → ¬ Lateᵣ N k′ → k ≺ k′
                  → ¬ l ⊑ φᵣ N k′ ⊎ l ≡ φᵣ N k′
    rd-twin       : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u*} → Fair (Ψ′ Rs) ρ′ N q q* b u u* → ∀ {k e} → TR (P N) k e → Unpinned e → ¬ Lateᵣ N k
                  → Order b u u* k (φᵣ N k)
    rd-put-ahead  : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair (Ψ′ Rs) ρ′ N q q* asRow u u* → ∀ {k e l} → TR (P N) k e → Putᵣ N k l → Aside k l u u*
    rd-put-twin   : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (P N) k e → ¬ Own (TR (P N)) (Lateᵣ N) k → Putᵣ N k l → TR (P N) k′ e′ → Unpinned e′ → ¬ Lateᵣ N k′
                  → Aside k l k′ (φᵣ N k′)
    rd-put-to     : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → EnvTo (Ψ′ Rs) ρ′ N z z* → Fair (Ψ′ Rs) ρ′ N q q* asRoot z z* → ∀ {k e l} → TR (P N) k e → Putᵣ N k l
                  → k ≺ z → Prior l z*
    rd-put-from   : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {X z z*} → (World ρ′ N q z → X) → EnvFrom X (Ψ′ Rs) ρ′ N z z* → Fair (Ψ′ Rs) ρ′ N q q* asRoot z z* → ∀ {k e l} → TR (P N) k e → Putᵣ N k l
                  → l ≺ z* → Prior k z ⊎ X
    rd-fair-below : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (P N) y e → Unpinned e → ¬ Lateᵣ N y → ∀ l ls l* ls*
                  → Parts (Ψ′ Rs) ρ′ (rel′ ad ad* al lk) N (y ⊕ˡ (l ∷ ls)) (φᵣ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    rd-fair-apart : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Good (Ψ′ Rs) ρ′ N q q* w w* → Parts (Ψ′ Rs) ρ′ (rel′ ad ad* al lk) N w w* (λ _ → ⊤)
    rd-own-seat   : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (P N) y e → Unpinned e → ¬ Lateᵣ N y → ∀ l ls l* ls*
                  → Seated (Ψ′ Rs) ρ′ N (y ⊕ˡ (l ∷ ls)) (φᵣ N y ⊕ˡ (l* ∷ ls*))
    rd-put-roots  : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {y e e′ m} → TR (P N) y e → Unpinned e → ¬ Lateᵣ N y → TR (P N) y e′ → Putᵣ N y m → ∀ l ls l* ls*
                  → ∀ {t c r r*} → instantOf y ≡ cascade t r c → instantOf m ≡ cascade t r* c → Fair (Ψ′ Rs) ρ′ N (y ⊕ˡ (l ∷ ls)) (φᵣ N y ⊕ˡ (l* ∷ ls*)) asRoot r r*

  -- A put past the reader's end: a source pin's past the source's end,
  -- the elaborated reader's end no later than that end's image; or, the
  -- source ended before the reader, past the subscription as its cut.
  rd-end-past : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
              → ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e′ l₀ e₁} → TR (P N) k′ e′ → RjRow q (hotOf (σ N)) k end → RjRow q (hotOf (σ N)) k′ e′
              → endAt (P N) k′ ≡ false → (∀ {e} → TR (S N) (up k′) e → Unpinned e → Rel.Late R₀ N (up k′)) → Rel.Put R₀ N (up k′) l₀ → TR (S* N) l₀ e₁ → k ≺ k′ → headOr (q* ⊕ [ last ]) (endsOf (Q N)) ≺ imgAt N l₀
  rd-end-past ad ad* al lk N {k′ = k′} x′ _ (inj₂ (_ , _ , _ , _ , ee)) ef _ _ _ _ =
    ⊥-elim (false≢true (trans (sym ef) (endAt-I (P N) (subst (TR (P N) k′) ee x′))))
  rd-end-past ad ad* al lk N {l₀ = l₀} x′ (inj₁ (h₀ , e₀ , m₀ , qh , refl , ee)) (inj₁ (h′ , _ , m′ , _ , refl , _)) _ _ pu y₀ lt =
    ≼-≺-≺ {headOr (q* ⊕ [ last ]) (endsOf (Q N))} {imgAt N (Rel.φ R₀ N h₀)} {imgAt N l₀} (rd-end-at ad ad* al lk N m₁ qh)
      (rd-src-past lk N m₁ tt m′ (subst (λ z → Rel.Put R₀ N z l₀) (up-⊕ h′ (sub q)) pu) y₀ (rd-src-lt N m₀ m′ lt))
    where
      m₁ : Rows (hotOf (σ N)) h₀ end
      m₁ = subst (Rows (hotOf (σ N)) h₀) (unpin-end e₀ (sym ee)) m₀
  rd-end-past ad ad* al lk N {l₀ = l₀} {e₁} x′ (inj₂ (_ , m , nqh , refl , _)) (inj₁ (h′ , _ , m′ , qh′ , refl , _)) _ hid pu y₀ lt =
    ≼-≺-≺ {headOr (q* ⊕ [ last ]) (endsOf (Q N))} {q* ⊕ [ last ]} {imgAt N l₀} (rd-late-end ad ad* al lk N m nqh)
      (≺-≼-≺ {q* ⊕ [ last ]} {under l₀} {imgAt N l₀} (at (endAt (S* N) l₀) pl)
        (subst (under l₀ ≼_) (sym (img-ˡ N l₀)) (⊑-≼ {under l₀} {under l₀ ⊕ˡ zs} (⊑-⊕ˡ (under l₀) zs))))
    where
      w = l₀ ⊕ [ sub (reader* p*) ]
      zs = emitZs (outAt (S* N) l₀)

      -- the put a row under the annotation's reader, or the source's end,
      -- so the annotation's
      at : ∀ b → Placed q q* h′ (w ⊕ˡ endZs b) → (q* ⊕ [ last ]) ≺ under l₀
      at false (to , _ , nq , _) = ≺-≼-≺ {q* ⊕ [ last ]} {w} {under l₀} (ord-ext (last ∷ []) [] nq (to qh′)) (⊑-≼ (⊑-snoc⁺ w))
      at true  (to , _ , nq , _) = last-under l₀ (subst (q* ≺_) eq (to qh′)) (subst (λ z → ¬ q* ⊑ z) eq nq)
        where eq = sym (⊕-ˡ w (ix 1 ∷ last ∷ []))

      pl : Placed q q* h′ (w ⊕ˡ endZs (endAt (S* N) l₀))
      pl = cut-put (al (here refl) N) m′ (l₀ , (subst (λ z → Rel.Put R₀ N z l₀) (up-⊕ h′ (sub q)) pu , e₁ , y₀) , (λ {e} x un → subst (Rel.Late R₀ N) (up-⊕ h′ (sub q)) (hid (subst (λ z → TR (S N) z e) (sym (up-⊕ h′ (sub q))) x) un)) , refl)

  -- A put past every earlier shown row's image: the reader's end's as
  -- the elaborated reader's end lies before it, a value's as its source.
  rd-put-past : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
              → ∀ N ⦃ _ : OkAt Sp N ⦄ → PutPast (rel′ ad ad* al lk) N
  rd-put-past ad ad* al lk N {k} x sh nl x′ ((_ , l₀ , pu , (_ , y₀) , refl , ef , hid) , _) lt = go (endAt (P N) k) refl
    where
      go : ∀ c → endAt (P N) k ≡ c → (if c then headOr (q* ⊕ [ last ]) (endsOf (Q N)) else imgAt N (Rel.φ R₀ N (up k))) ≺ imgAt N l₀
      go true  ek = rd-end-past ad ad* al lk N x′ (rd-row (endAt-E (P N) ek)) (rd-row x′) ef hid pu y₀ lt
      go false ek = rd-val-past lk N x sh (rd-row x) ek x′ (rd-row x′) ef pu y₀ lt

  -- Each shown row cuts every hot alike with its image: the end as
  -- the elaborated reader's, a value as its hot row.
  rd-cuts : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
          → ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → T (shownᵇ e) → AlignedAt (Ψ′ Rs) ρ′ N k (φᵣ N k)
  rd-cuts ad ad* al lk N {k} x sh = go (endAt (P N) k) refl
    where
      go : ∀ c → endAt (P N) k ≡ c → AlignedAt (Ψ′ Rs) ρ′ N k (if c then headOr (q* ⊕ [ last ]) (endsOf (Q N)) else imgAt N (Rel.φ R₀ N (up k)))
      go true  ek = rd-cuts-end ad ad* al lk N (endAt-E (P N) ek)
      go false ek = rd-cut-row lk N x sh (rd-row x) ek

  rest′ : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*) → Rest (Ψ′ Rs) ρ′ (rel′ ad ad* al lk)
  rest′ ad ad* al lk = record
    { linked = rd-linked ad ad* al lk ; cuts = rd-cuts ad ad* al lk
    ; seen = rd-seen ad ad* al lk ; bcorr-env = rd-bcorr-env ad ad* al lk
    ; apart = rd-img-apart ad ad* al lk ; put-apart = rd-put-img ad ad* al lk ; put-past = rd-put-past ad ad* al lk ; twin = rd-twin ad ad* al lk
    ; put-ahead = rd-put-ahead ad ad* al lk ; put-twin = rd-put-twin ad ad* al lk ; put-to = rd-put-to ad ad* al lk ; put-from = rd-put-from ad ad* al lk ; pin-fair = λ _ _ x _ _ _ → ⊥-elim (rd-no-pin x) ; pin-own = λ _ _ _ _ x _ _ _ → ⊥-elim (rd-no-pin x) ; fair-below = rd-fair-below ad ad* al lk ; fair-apart = rd-fair-apart ad ad* al lk
    ; own-seat = rd-own-seat ad ad* al lk ; put-roots = rd-put-roots ad ad* al lk }

  -- THE READER READS THE SOURCE'S ROWS: a value and a put off a source
  -- row, under its image one label on; the end off the source's where
  -- that lies past the subscription, for so does its image, which the
  -- elaborated reader then ends on.
  src-lane : ∀ N ⦃ _ : OkAt Sp₀ N ⦄ {b h m m′ e} → Rows (hotOf (σ N)) h e → Fair (maps env) ρ N (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]) b h m
           → (zs zs′ : List Label) → m ⊕ˡ zs′ ≡ m′
           → ∀ {X} (i : X ∈ Γ) {h′ v ys} → Live (maps env) ρ N i h′ → h ⊕ [ sub q ] ≡ h′ ⊕ˡ (sub v ∷ ys) → LaneOff q q* h (m ⊕ˡ zs) m′ h′ (ψ (maps env i N) h′) v
  src-lane N {h = h} {m} r F zs zs′ refl i {h′} {v} {ys} lv eq with lane-snoc h (sub q) {h′} {v} {ys} eq
  ... | inj₁ (e , _)   = ⊥-elim (hot-src-fresh N i r (proj₁ (proj₂ lv)) e)
  ... | inj₂ (ys₁ , e) =
    let (v* , ys* , e*) = lane-of (fair-lanes F) i {h′} {v} {ys₁} lv e
    in above {ys₁ = ys₁} v* (ys* L.++ zs) (ys* L.++ zs′) e (lane-dn {m} {ψ (maps env i N) h′} {v*} {ys*} zs e*) (lane-dn {m} {ψ (maps env i N) h′} {v*} {ys*} zs′ e*)

  rd-off : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
         → ∀ N ⦃ _ : OkAt Sp N ⦄ → OffHot (Ψ′ Rs) ρ′ (here refl) (rel′ ad ad* al lk) N
  rd-off ad ad* al lk N = record { rows = λ x un nl → row x un nl (rd-row x) ; puts = λ { x (_ , l₀ , pu , y₀ , refl , ef , hid) → put x (rd-row x) l₀ pu y₀ ef hid } }
    where
      instance
        ok₀ : OkAt Sp₀ N
        ok₀ = src-ok lk N

      RS = Out.rest Rs

      -- a live source row, seen from the body
      far : ∀ {h e} → Rows (hotOf (σ N)) h e → Unpinned e → ¬ Rel.Late R₀ N h → Fair (maps env) ρ N (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]) asRow h (Rel.φ R₀ N h)
      far r un nl = proj₁ (RestAt.fair-apart RS N (ct-body-src-good N)) [] [] (src-row N r) un nl _

      -- off a source row, imaged there one label on
      value : ∀ {h e k m} zs → Rows (hotOf (σ N)) h e → Unpinned e → ¬ Rel.Late R₀ N h → k ≡ h ⊕ [ sub q ]
            → m ≡ ψ (srcMap Rs N) h ⊕ˡ (sub q* ∷ zs) → ReadAt (Ψ′ Rs) ρ′ N (Shown (Ψ′ Rs) ρ′ N (here refl)) q q* k m
      value {h} {e} {_} {m} zs r un nl refl em =
        laned ((e , r , un , nl) , refl) refl (trans (cong instantOf em) (inst-ˡ (ψ (srcMap Rs N) h) (sub q* ∷ zs))) fn
        where
          as = annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* h
          fn : ∀ {X} (i : X ∈ A ∷ Γ) {h′ v ys} → Live (Ψ′ Rs) ρ′ N i h′ → h ⊕ [ sub q ] ≡ h′ ⊕ˡ (sub v ∷ ys) → LaneOff q q* h (ψ (srcMap Rs N) h) m h′ (ψ (Ψ′ Rs i N) h′) v
          fn (there i) {h′} {v} {ys} = src-lane N r (far r un nl) as (as L.++ (sub q* ∷ zs)) (trans (⊕ˡ-++ (Rel.φ R₀ N h) as (sub q* ∷ zs)) (sym em)) i {h′} {v} {ys}
          fn (here refl) {h′} {v} {ys} (_ , r′ , _) eq with lane-snoc h (sub q) {h′} {v} {ys} eq
          ... | inj₁ (refl , refl) = own zs refl em
          ... | inj₂ (ys₁ , e₁)    = ⊥-elim (Rel.flat R₀ (src-row N r′) (subst (λ z → TR (S N) z _) (trans e₁ (⊕ˡ-⊕ h′ (sub v ∷ ys₁))) (src-row N r)))

      -- the reader's end: its hot's, imaged past the elaborated
      -- subscription as it lies past the plain one, or its own
      ends′ : ∀ {k} → TR (P N) k end → RjRow q (hotOf (σ N)) k end → ∀ {c} → c ≡ headOr (q* ⊕ [ last ]) (endsOf (Q N)) → TR (Q N) c end
            → ReadAt (Ψ′ Rs) ρ′ N (Shown (Ψ′ Rs) ρ′ N (here refl)) q q* k c
      ends′ x (inj₁ (h , e₀ , m₀ , qh , kk , ee)) {c} _ y with rd-end-src* ad* N y
      ... | inj₁ (_ , nq)            = ⊥-elim (nq (ER.ye) (proj₁ lv qh))
        where
          m₁ = subst (Rows (hotOf (σ N)) h) (unpin-end e₀ (sym ee)) m₀
          module ER = EndRow N ok₀ m₁
          lv = ER.ann-lvl (cut (al (here refl) N) m₁ tt ER.nl₀)
      ... | inj₂ (w , yw , _ , refl) =
        value [] m₁ tt ER.nl₀ kk (cong (_⊕ [ sub q* ]) (trans (cong annEnd (ER.at-end yw)) (trans (⊕-ˡ ER.x (ix 1 ∷ last ∷ [])) (sym (ψ-end Rs N (src-row N m₁))))))
        where
          m₁ = subst (Rows (hotOf (σ N)) h) (unpin-end e₀ (sym ee)) m₀
          module ER = EndRow N ok₀ m₁
      ends′ x (inj₂ (h , m₁ , nqh , kk , _)) {c} _ y with rd-end-src* ad* N y
      ... | inj₁ (eq , _)          = gone [ last ] kk eq
      ... | inj₂ (w , yw , qc , _) = ⊥-elim (nqh (proj₁ (proj₂ lv) (subst (λ z → q* ≺ annEnd z) (ER.at-end yw) qc)))
        where
          module ER = EndRow N ok₀ m₁
          lv = ER.ann-lvl (cut (al (here refl) N) m₁ tt ER.nl₀)

      row : ∀ {k e} → TR (P N) k e → Unpinned e → ¬ Lateᵣ N k → RjRow q (hotOf (σ N)) k e → ReadAt (Ψ′ Rs) ρ′ N (Shown (Ψ′ Rs) ρ′ N (here refl)) q q* k (φᵣ N k)
      row {k} x un nl rj = go (endAt (P N) k) refl rj
        where
          go : ∀ b → endAt (P N) k ≡ b → RjRow q (hotOf (σ N)) k _
             → ReadAt (Ψ′ Rs) ρ′ N (Shown (Ψ′ Rs) ρ′ N (here refl)) q q* k (if b then headOr (q* ⊕ [ last ]) (endsOf (Q N)) else imgAt N (Rel.φ R₀ N (up k)))
          go true  ek _ = let xe = endAt-E (P N) ek in
            ends′ xe (rd-row xe) refl (subst (λ z → TR (Q N) z end) (cong (λ b → if b then headOr (q* ⊕ [ last ]) (endsOf (Q N)) else imgAt N (Rel.φ R₀ N (up k))) ek)
              (corr-end (rd-corr ad ad* al lk N) xe))
          go false ek (inj₁ (h , e₀ , r , _ , kk , ee)) =
            value (emitZs (outAt (S* N) φh)) r (proj₁ src) (proj₂ src) kk
              (trans (cong (λ z → imgAt N (Rel.φ R₀ N z)) (trans (cong up kk) (up-⊕ h (sub q))))
                (trans (img-ˡ N φh) (cong (_⊕ˡ (sub q* ∷ emitZs (outAt (S* N) φh))) (sym (ψ-val Rs N (src-row N r) ne)))))
            where
              φh  = Rel.φ R₀ N h
              src = rd-src kk ek r nl
              ne : ¬ e₀ ≡ end
              ne e0 = false≢true (trans (sym ek) (endAt-I (P N) (subst (TR (P N) k) (trans ee (cong unpin e0)) x)))
          go false ek (inj₂ (_ , _ , _ , _ , ee)) = ⊥-elim (false≢true (trans (sym ek) (endAt-I (P N) (subst (TR (P N) k) ee x))))

      put : ∀ {k e} → TR (P N) k e → RjRow q (hotOf (σ N)) k e → ∀ l₀ → Rel.Put R₀ N (up k) l₀ → (Σ _ λ e′ → TR (S* N) l₀ e′) → endAt (P N) k ≡ false
          → (∀ {e} → TR (S N) (up k) e → Unpinned e → Rel.Late R₀ N (up k)) → ReadAt (Ψ′ Rs) ρ′ N (Hid (hotOf (σ N)) (srcMap Rs N)) q q* k (imgAt N l₀)
      put {k} x (inj₂ (_ , _ , _ , _ , ee)) _ _ _ ef _ = ⊥-elim (false≢true (trans (sym ef) (endAt-I (P N) (subst (TR (P N) k) ee x))))
      put {k} x (inj₁ (h , e₀ , r , _ , refl , _)) l₀ pu₀ y₀ _ hid₀ =
        laned ((e₀ , r) , (λ (_ , r′ , un , nl) → nl (hid (src-row N r′) un)) , l₀ , (pu , y₀) , hid , refl) refl
          (trans (cong instantOf (img-ˡ N l₀)) (trans (inst-ˡ l₀ (imgZs N l₀)) (sym (inst-ˡ l₀ as)))) fn
        where
          as = annZs (S* N) p* l₀
          pu : Rel.Put R₀ N h l₀
          pu = subst (λ z → Rel.Put R₀ N z l₀) (up-⊕ h (sub q)) pu₀
          hid : ∀ {e} → TR (S N) h e → Unpinned e → Rel.Late R₀ N h
          hid x′ un = subst (Rel.Late R₀ N) (up-⊕ h (sub q)) (hid₀ (subst (λ z → TR (S N) z _) (sym (up-⊕ h (sub q))) x′) un)
          fn : ∀ {X} (i : X ∈ A ∷ Γ) {h′ v ys} → Live (Ψ′ Rs) ρ′ N i h′ → h ⊕ [ sub q ] ≡ h′ ⊕ˡ (sub v ∷ ys) → LaneOff q q* h (l₀ ⊕ˡ as) (imgAt N l₀) h′ (ψ (Ψ′ Rs i N) h′) v
          fn (there i) {h′} {v} {ys} =
            src-lane N r (proj₂ (RestAt.fair-apart RS N (ct-body-src-good N)) [] [] (src-row N r) pu _) as (imgZs N l₀) (sym (img-ˡ N l₀)) i {h′} {v} {ys}
          fn (here refl) {h′} {v} {ys} (_ , r′ , un , nl) eq with lane-snoc h (sub q) {h′} {v} {ys} eq
          ... | inj₁ (refl , _) = ⊥-elim (nl (hid (src-row N r′) un))
          ... | inj₂ (ys₁ , e₁) = ⊥-elim (Rel.flat R₀ (src-row N r′) (subst (λ z → TR (S N) z _) (trans e₁ (⊕ˡ-⊕ h′ (sub v ∷ ys₁))) (src-row N r)))

-- THE CONNECT'S HOT: each reader's record, wherever it is subscribed.
opaque
  conn-hot : ∀ {Γ A} n (s : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) uρ {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) uρ*
               (env : EnvR ρ ρι ρ*) p p* (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
           → ∀ {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp₀) → Aligned (maps env) ρ Sp₀ p p* → LinkedOn (maps env) ρ Sp₀ p p*
           → ConnEnv.HotS n s ρ uρ ρι ρ* uρ* env p p* a a* Rs
  conn-hot n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al₀ lk₀ _ _ n′ q q* ad ad* al lk =
    out (rel′ ad ad* al lk) (rest′ ad ad* al lk) same-bd same-bd (λ h → h)
    where open ReaderRec n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al₀ lk₀ n′ q q*

  -- Its readers read its rows.
  conn-hot-off : ∀ {Γ A} n (s : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) uρ {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) uρ*
                   (env : EnvR ρ ρι ρ*) p p* (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
                   {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp₀) (al₀ : Aligned (maps env) ρ Sp₀ p p*) (lk₀ : LinkedOn (maps env) ρ Sp₀ p p*)
               → HotOffR (here refl) (ConnEnv.Ψ′ n s ρ uρ ρι ρ* uρ* env p p* a a* Rs) (ConnEnv.D′ n s ρ uρ ρι ρ* uρ* env p p* a a*)
                   (ConnEnv.D*′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (conn-hot n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al₀ lk₀)
  conn-hot-off n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al₀ lk₀ _ _ n′ q q* ad ad* al lk N =
    ReaderRec.rd-off n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al₀ lk₀ n′ q q* ad ad* al lk N

-- THE HOT'S MAP IS ITS SOURCE'S: two scopes whose sources map alike and
-- are late alike give their hots one map and late rows, however the
-- scopes and the readers are admitted.
module ConnTwo {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (E E′ : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw E) p) (a′ : Admits (lw E′) p) (a* : Admits (lw* E) p*) (a*′ : Admits (lw* E′) p*) where
  module C  = ConnEnv n s ρ uρ ρι ρ* uρ* E  p p* a  a*
  module C′ = ConnEnv n s ρ uρ ρι ρ* uρ* E′ p p* a′ a*′

  HotCoh : Set₁
  HotCoh = ∀ {S₀ S₀′} (Rs : C.Src S₀) (Rs′ : C′.Src S₀′) → (∀ N y → Same (Out.rel Rs) (Out.rel Rs′) N y)
         → ∀ (al₀ : Aligned (maps E) ρ S₀ p p*) (al₀′ : Aligned (maps E′) ρ S₀′ p p*) (lk₀ : LinkedOn (maps E) ρ S₀ p p*) (lk₀′ : LinkedOn (maps E′) ρ S₀′ p p*)
         → ∀ u u* n′ q q* (ad : Admits C.D′ q) (ad′ : Admits C′.D′ q) (ad* : Admits C.D*′ q*) (ad*′ : Admits C′.D*′ q*)
             {Sp Sp′} (al : Aligned (C.Ψ′ Rs) C.ρ′ Sp q q*) (al′ : Aligned (C′.Ψ′ Rs′) C′.ρ′ Sp′ q q*)
             (lk : LinkedOn (C.Ψ′ Rs) C.ρ′ Sp q q*) (lk′ : LinkedOn (C′.Ψ′ Rs′) C′.ρ′ Sp′ q q*) N y
         → Same (Out.rel (conn-hot n s ρ uρ ρι ρ* uρ* E p p* a a* Rs al₀ lk₀ u u* n′ q q* ad ad* al lk))
                (Out.rel (conn-hot n s ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ Rs′ al₀′ lk₀′ u u* n′ q q* ad′ ad*′ al′ lk′)) N y

-- Two scopes whose sources map alike and are late alike: a reader's
-- image is its source row's, carried alike, and it is late where its
-- source row is a pin or late.
opaque
  unfolding conn-hot
  conn-hot-coh : ∀ {Γ A} n (s : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) uρ {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) uρ*
                   (E E′ : EnvR ρ ρι ρ*) p p* a a′ a* a*′ → ConnTwo.HotCoh n s ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′
  conn-hot-coh n s ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ Rs Rs′ hs _ _ _ _ _ _ n′ q q* ad ad′ ad* ad*′ al al′ lk lk′ N y =
    same (if-≡ {b = endAt (X.P N) y} refl (λ _ → refl) (λ _ → cong (X.imgAt N) (φ≡ (hs N (up y)))))
         (λ { nl (ne , inj₁ pn)  → nl (ne , inj₁ pn)
            ; nl (ne , inj₂ lt′) → nl→ (hs N (up y)) (λ lt → nl (ne , inj₂ lt)) lt′ })
         (λ { (ne , inj₁ pn) → ne , inj₁ pn ; (ne , inj₂ l) → ne , inj₂ (lt→ (hs N (up y)) l) })
         (λ { (r , l₀ , pu , y* , e , ef , hid) → r , l₀ , put→ (hs N (up y)) pu , y* , e , ef , (λ x un → lt→ (hs N (up y)) (hid x un)) })
    where
      module X = ReaderTab n s ρ uρ ρι ρ* uρ* E p p* a a* Rs n′ q q*
