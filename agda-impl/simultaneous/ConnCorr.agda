{-# OPTIONS --safe --guardedness #-}

-- THE CONNECT'S ROWS CORRESPOND (`ConnCor.ct-corr`), from its parts': a
-- body row as the body's; a source row's first child under its
-- image, one label down on each side.  Two parts' rows are ordered and
-- timed by the pair the one makes seen from the other's subscription
-- (`ConnPast.row₁`, `put₁`).
--
-- A live elaborated row's instant is an own row's: the body's or the
-- source's say whose, or, where the source's row falls past the body's
-- end, the body's end, between the row and that row's image.  The first
-- unpinned row of that instant leads it, and is no late one: a late row
-- is homed on a row before it.
module simultaneous.ConnCorr where

open import Data.Bool using (T; not)
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Fin using () renaming (zero to fzero; suc to fsuc)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence; _⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst; sym)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import denotation.Position using (Pos; Instant; _≟ᵖ_; _≟ⁱ_; ix; inside; _⊕_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Ev; out; end; skip; pin; Unpinned; _≺_; _≼_; module Connecting)
open import denotation.Laws.Modulus using (≺-absurd; ≺-ext; ≺-≼-≺; ≼-≺-≺; ≺-irrefl; ≺-trans; ≼-refl; ≼-or-≻; ≼-split; ≺→≼)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼; ⊑-snoc⁺; inside-⊑; InvAt)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf; ends; rows)
open import library.Listing using (listC-ok)
open import library.Attribution using (Live; Shown; One)
open import simultaneous.InstEmit using (valuesOf)
open import library.Readings using (instantOf)
open import simultaneous.SObs using (ext; module Elaborate)
open import simultaneous.TableCorr using (Corr; Muted; nl-ev)
open import library.OkAt using (OkAt)
open import simultaneous.RelRecord using (Rel)
open import library.Horizon using (T-not; not-T)
open import library.TableKit using (Rows; TR)
open import simultaneous.Matched using (M; m-ss)
open import library.TablePos using (asRow; Twin; Ahead; ord-ext; ord-back; twin-sym)
open import simultaneous.ElabTab using (Tab*)
open import library.TableRows using (proper⊆)
open import library.Readings using (inst-⊕)
open import library.InsideInst using (inside-inst; sw-inst-in; left-inst)
open import library.TableDen using (admits-step; tab-at)
open import library.TableFair using (ord-meet)
open import simultaneous.TableEnv using (RestAt; Out; Heard; heard-in; lw*; rel-pre)
open import simultaneous.TableHot using (module ConnEnv)
open import simultaneous.ConnCx using (ConnCx; module ConnCx)
open import simultaneous.ConnTable using (module Conn)
open import library.ConnPos using (if-t→; if-t←; end-by)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.ConnHangs using (home-by; meet-swap)
open import simultaneous.ConnPast using (module ConnPas)
open import simultaneous.ConnStable using (module ConnStab)

open Elaborate {C = Timeline} ending using (IE; elab)

-- THE FIRST UNPINNED ROW OF AN INSTANT, where there is one.
First : ∀ {X : Set} → L.List (Pos × Ev X) → Instant → Set
First {X} xs i = Σ Pos λ k₀ → Σ (Ev X) λ e₀ → (k₀ , e₀) ∈ xs × Unpinned e₀ × instantOf k₀ ≡ i
               × (∀ {k e} → (k , e) ∈ xs → Unpinned e → instantOf k ≡ i → k₀ ≼ k)

unpinned? : ∀ {X : Set} (e : Ev X) → Unpinned e ⊎ ¬ Unpinned e
unpinned? (out _) = inj₁ tt
unpinned? skip    = inj₁ tt
unpinned? end     = inj₁ tt
unpinned? (pin _) = inj₂ λ ()

first? : ∀ {X : Set} (xs : L.List (Pos × Ev X)) i → First xs i ⊎ (∀ {k e} → (k , e) ∈ xs → Unpinned e → ¬ instantOf k ≡ i)
first? [] i = inj₂ λ ()
first? ((c , e) ∷ xs) i with first? xs i | unpinned? e | instantOf c ≟ⁱ i
... | inj₂ n | inj₂ pd | _      = inj₂ λ { (here refl) un _ → pd un ; (there m) → n m }
... | inj₂ n | inj₁ _  | no ne  = inj₂ λ { (here refl) _ → ne ; (there m) → n m }
... | inj₂ n | inj₁ un | yes eq = inj₁ (c , e , here refl , un , eq , λ { (here refl) _ _ → ≼-refl {c} ; (there m) u q → ⊥-elim (n m u q) })
... | inj₁ (k₀ , e₀ , m₀ , un₀ , eq₀ , le) | inj₂ pd | _     = inj₁ (k₀ , e₀ , there m₀ , un₀ , eq₀ , λ { (here refl) u _ → ⊥-elim (pd u) ; (there m) → le m })
... | inj₁ (k₀ , e₀ , m₀ , un₀ , eq₀ , le) | inj₁ _  | no ne = inj₁ (k₀ , e₀ , there m₀ , un₀ , eq₀ , λ { (here refl) _ q → ⊥-elim (ne q) ; (there m) → le m })
... | inj₁ (k₀ , e₀ , m₀ , un₀ , eq₀ , le) | inj₁ un | yes eq with ≼-or-≻ k₀ c
...   | inj₁ kc = inj₁ (k₀ , e₀ , there m₀ , un₀ , eq₀ , λ { (here refl) _ _ → kc ; (there m) → le m })
...   | inj₂ ck = inj₁ (c , e , here refl , un , eq , λ { (here refl) _ _ → ≼-refl {c} ; {k} (there m) u q → ≺→≼ {c} {k} (≺-≼-≺ {c} {k₀} {k} ck (le m u q)) })

module ConnCor {Γ A B} (cx : ConnCx Γ A B) where

  open ConnCx cx

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open Conn n s b ρ uρ ρι ρ* uρ* env p p* a a* using (P; Q; Bp; module ConnTab)
  open ConnTab Rs Ob al lk
  open ConnFair n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk using (A0; A0*; ct-sib-fair)
  open ConnPas cx using (RB; RR; Fair₁; row₁; put₁; from-body; pin-past)
  open ConnStab cx using (r*; body-lvl; alive-put; nin-put; burst→; kept-row; echo-un; echo-re)

  ----------------------------------------------------------------------
  -- The connect's own rows, by part, each at its image

  data OwnC (N : ℕ) : Pos → Pos → Set where
    bodyC : ∀ {k e} → βc N k e → Unpinned e → ¬ Rel.Late Rb N k → OwnC N k (Rel.φ Rb N k)
    echoC : ∀ {j e} → σc N j e → Unpinned e → ¬ Rel.Late RS N j → OwnC N (j ⊕ [ ix 0 ]) (φσ N j ⊕ [ ix 0 ])

  own-c : ∀ {N k e} → TR (P N) k e → Unpinned e → ¬ Late′ N k → OwnC N k (φ′ N k)
  own-c {N} {k} x un nl with ct-conn→ x
  ... | Connecting.body bx          = subst (OwnC N k) (sym (ct-φc-body bx)) (bodyC bx un (λ l → nl (ct-late-body bx l)))
  ... | Connecting.burst _ _        = ⊥-elim un
  ... | Connecting.kept _ _ _ _     = ⊥-elim un
  ... | Connecting.echo {j} sx _ u₀ nin = subst (OwnC N (j ⊕ [ ix 0 ])) (sym (ct-φc-echo sx)) (echoC sx u₀ (λ l → nl (ct-late-echo sx nin l)))

  -- A source row's first child, seen from the body, and where it is put.
  echo-body : ∀ {N j e k e₀} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Unpinned e → ¬ Rel.Late RS N j → βc N k e₀ → Unpinned e₀ → ¬ Rel.Late Rb N k
            → Twin (j ⊕ [ ix 0 ]) (φσ N j ⊕ [ ix 0 ]) k (Rel.φ Rb N k)
  echo-body {N} x un nl bx un₀ nl₀ = RestAt.twin RB N (row₁ N (from-body N) x un nl tt [] []) bx un₀ nl₀

  put-body : ∀ {N j e l₀ k e₀} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Pσ N j l₀ → βc N k e₀ → Unpinned e₀ → ¬ Rel.Late Rb N k
           → Ahead (j ⊕ [ ix 0 ]) (l₀ ⊕ [ ix 0 ]) k (Rel.φ Rb N k)
  put-body {N} x ps bx un₀ nl₀ = RestAt.twin RB N (put₁ N (from-body N) ps tt [] []) bx un₀ nl₀

  -- Two source rows, one label down.
  src-ne : ∀ {N j j′ e e′} → σc N j e → σc N j′ e′ → j ≺ j′ → ¬ j ⊑ j′
  src-ne {j = j} x x′ lt = rel-pre RS x x′ (λ { refl → ≺-irrefl {j} lt })

  src-back : ∀ {N j j′ e e′} → σc N j e → σc N j′ e′ → (j ⊕ [ ix 0 ]) ≺ (j′ ⊕ [ ix 0 ]) → j ≺ j′
  src-back {j = j} {j′} x x′ lt with j ≟ᵖ j′
  ... | yes refl = ⊥-elim (≺-irrefl {j ⊕ [ ix 0 ]} lt)
  ... | no ne    = ord-back [ ix 0 ] [ ix 0 ] (rel-pre RS x x′ ne) (rel-pre RS x′ x (λ e → ne (sym e))) lt

  img-mono : ∀ {N j j′ e e′} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Unpinned e → ¬ Rel.Late RS N j → σc N j′ e′ → Unpinned e′ → ¬ Rel.Late RS N j′ → j ≺ j′
           → (φσ N j ⊕ [ ix 0 ]) ≺ (φσ N j′ ⊕ [ ix 0 ])
  img-mono {N} {j} {j′} x un nl x′ un′ nl′ lt =
    ord-ext [ ix 0 ] [ ix 0 ] (RestAt.apart RR N x x′ un un′ nl nl′ (λ { refl → ≺-irrefl {j} lt })) (Corr.mono (Rel.corr RS N) x x′ un un′ nl nl′ lt)

  -- THE IMAGES KEEP THE ORDER.
  c-mono : ∀ {N k k′ l l′} ⦃ _ : OkAt Sp N ⦄ → OwnC N k l → OwnC N k′ l′ → k ≺ k′ → l ≺ l′
  c-mono {N} (bodyC x un nl) (bodyC x′ un′ nl′) lt = Corr.mono (Rel.corr Rb N) x x′ un un′ nl nl′ lt
  c-mono (bodyC x un nl) (echoC x′ un′ nl′) lt = Equivalence.to (proj₁ (twin-sym (echo-body x′ un′ nl′ x un nl))) lt
  c-mono (echoC x un nl) (bodyC x′ un′ nl′) lt = Equivalence.to (proj₁ (echo-body x un nl x′ un′ nl′)) lt
  c-mono (echoC x un nl) (echoC x′ un′ nl′) lt = img-mono x un nl x′ un′ nl′ (src-back x x′ lt)

  -- An image's instant is the source's image's.
  inst-img : ∀ N j → instantOf (φσ N j ⊕ [ ix 0 ]) ≡ instantOf (Rel.φ RS N j)
  inst-img N j = inst-⊕ (φσ N j) [ ix 0 ]

  ⇔-by : ∀ {i i′ j j′ u u′ v v′ : Instant} → i ≡ u → i′ ≡ u′ → j ≡ v → j′ ≡ v′ → (u ≡ u′ ⇔ v ≡ v′) → (i ≡ i′ ⇔ j ≡ j′)
  ⇔-by refl refl refl refl e = e

  ⇔-sym : ∀ {i i′ j j′ : Instant} → (i ≡ i′ ⇔ j ≡ j′) → (j ≡ j′ ⇔ i ≡ i′)
  ⇔-sym e = mk⇔ (Equivalence.from e) (Equivalence.to e)

  -- AND THE INSTANTS.
  c-inst : ∀ {N k k′ l l′} ⦃ _ : OkAt Sp N ⦄ → OwnC N k l → OwnC N k′ l′ → (instantOf l ≡ instantOf l′ ⇔ instantOf k ≡ instantOf k′)
  c-inst {N} (bodyC x un nl) (bodyC x′ un′ nl′) = Corr.inst (Rel.corr Rb N) x x′ un un′ nl nl′
  c-inst (bodyC x un nl) (echoC x′ un′ nl′) = ⇔-sym (proj₁ (proj₂ (twin-sym (echo-body x′ un′ nl′ x un nl))))
  c-inst (echoC x un nl) (bodyC x′ un′ nl′) = ⇔-sym (proj₁ (proj₂ (echo-body x un nl x′ un′ nl′)))
  c-inst {N} (echoC {j} x un nl) (echoC {j′} x′ un′ nl′) =
    ⇔-by (inst-img N j) (inst-img N j′) (inst-⊕ j [ ix 0 ]) (inst-⊕ j′ [ ix 0 ]) (Corr.inst (Rel.corr RS N) x x′ un un′ nl nl′)

  inst-p : ∀ i → instantOf (p ⊕ [ ix i ]) ≡ instantOf p
  inst-p i = inst-⊕ p [ ix i ]

  inst-q* : instantOf (p* ⊕ [ ix 1 ]) ≡ instantOf p*
  inst-q* = inst-⊕ p* [ ix 1 ]

  c-home : ∀ {N k l} ⦃ _ : OkAt Sp N ⦄ → OwnC N k l → (instantOf l ≡ instantOf p* ⇔ instantOf k ≡ instantOf p)
  c-home {N} (bodyC x un nl)     = ⇔-by refl (sym (inst-⊕ p* [ ix 0 ])) refl (sym (inst-p 0)) (Corr.home (Rel.corr Rb N) x un nl)
  c-home {N} (echoC {j} x un nl) = ⇔-by (inst-img N j) (sym inst-q*) (inst-⊕ j [ ix 0 ]) (sym (inst-p 1)) (Corr.home (Rel.corr RS N) x un nl)

  ----------------------------------------------------------------------
  -- Placements before later images

  no-skip : ∀ {N j q} ⦃ _ : OkAt Sp N ⦄ → σc N j (pin q) → ¬ Rel.Late RS N j
  no-skip {N} x lt with Corr.late-put (Rel.corr RS N) lt x
  ... | () , _

  -- A put at or before an image, over it only where it is it: so one label
  -- down each.
  down : ∀ {l m} → ¬ l ⊑ m ⊎ l ≡ m → l ≼ m → (l ⊕ [ ix 0 ]) ≼ (m ⊕ [ ix 0 ])
  down {l} (inj₂ refl) _ = ≼-refl {l ⊕ [ ix 0 ]}
  down {l} {m} (inj₁ na) le with ≼-split {l} {m} le
  ... | inj₂ refl = ⊥-elim (na (⊑-refl l))
  ... | inj₁ lt   = ≺→≼ {l ⊕ [ ix 0 ]} {m ⊕ [ ix 0 ]} (ord-ext [ ix 0 ] [ ix 0 ] na lt)

  -- A source row put before a later row's image, one label down each.
  pσ-before : ∀ {N j l₀ j′ e′} ⦃ _ : OkAt Sp N ⦄ → Pσ N j l₀ → σc N j′ e′ → Unpinned e′ → ¬ Rel.Late RS N j′ → j ≺ j′
            → (l₀ ⊕ [ ix 0 ]) ≼ (φσ N j′ ⊕ [ ix 0 ])
  pσ-before {N} {j} {j′ = j′} (inj₁ (refl , (_ , x , un , nl))) x′ un′ nl′ lt =
    ≺→≼ {φσ N j ⊕ [ ix 0 ]} {φσ N j′ ⊕ [ ix 0 ]} (img-mono x un nl x′ un′ nl′ lt)
  pσ-before {N} {l₀ = l} {j′ = j′} (inj₂ (inj₁ (x , _ , ((pl , _) , _)))) x′ un′ nl′ lt =
    down {l} {φσ N j′} (RestAt.put-apart RR N x pl x′ un′ nl′ lt) (Corr.put-before (Rel.corr RS N) x pl x′ un′ nl′ lt)
  pσ-before {N} {l₀ = l} {j′ = j′} (inj₂ (inj₂ (_ , x , _ , pl , _))) x′ un′ nl′ lt =
    down {l} {φσ N j′} (RestAt.put-apart RR N x pl x′ un′ nl′ lt) (Corr.pin-before (Rel.corr RS N) x pl x′ un′ nl′ lt)

  -- EVERY CONNECT ROW NOT IMAGED IS PUT NO LATER THAN ANY LATER IMAGE.
  body-before : ∀ {N k e l k′ l′} ⦃ _ : OkAt Sp N ⦄ → βc N k e → Muted e → Rel.Put Rb N k l → OwnC N k′ l′ → k ≺ k′ → l ≼ l′
  body-before {N} bx (inj₁ refl)       pb (bodyC x′ un′ nl′) lt = Corr.put-before (Rel.corr Rb N) bx pb x′ un′ nl′ lt
  body-before {N} bx (inj₂ (_ , refl)) pb (bodyC x′ un′ nl′) lt = Corr.pin-before (Rel.corr Rb N) bx pb x′ un′ nl′ lt
  body-before {N} {l = l} bx _ pb (echoC {j′} x′ un′ nl′) lt = ≺→≼ {l} {φσ N j′ ⊕ [ ix 0 ]}
    (Equivalence.to (proj₁ (RestAt.put-ahead RB N (row₁ N (from-body N) x′ un′ nl′ tt [] []) bx pb)) lt)

  src-before : ∀ {N j e₀ l₀ k′ l′} ⦃ _ : OkAt Sp N ⦄ → σc N j e₀ → Pσ N j l₀ → OwnC N k′ l′ → (j ⊕ [ ix 0 ]) ≺ k′ → (l₀ ⊕ [ ix 0 ]) ≼ l′
  src-before {l₀ = l₀} {l′ = l′} sx ps (bodyC x′ un′ nl′) lt = ≺→≼ {l₀ ⊕ [ ix 0 ]} {l′} (Equivalence.to (proj₁ (put-body sx ps x′ un′ nl′)) lt)
  src-before sx ps (echoC x′ un′ nl′) lt = pσ-before ps x′ un′ nl′ (src-back sx x′ lt)

  c-before : ∀ {N k e l k′ l′} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → Muted e → Put′ N k l → OwnC N k′ l′ → k ≺ k′ → l ≼ l′
  c-before {N} {l′ = l′} x mu pu o lt with ct-conn→ x
  ... | Connecting.body bx        = body-before bx mu (proj₁ (if-t→ (body-true bx) pu)) o lt
  ... | Connecting.burst sx _     = let (_ , ps , eq) = echo-un sx pu in subst (_≼ l′) (sym eq) (src-before sx ps o lt)
  ... | Connecting.echo sx _ _ _  = let (_ , ps , eq) = echo-un sx pu in subst (_≼ l′) (sym eq) (src-before sx ps o lt)
  ... | Connecting.kept sx _ _ _  = let (_ , ps , eq) = echo-un sx pu in subst (_≼ l′) (sym eq) (src-before sx ps o lt)

  ----------------------------------------------------------------------
  -- Each own row on its image

  Imaged Row : ℕ → Pos → Ev B → Set
  Imaged N k e = Σ (Ev (IE B)) λ e′ → TR (Q N) (φ′ N k) e′ × M e e′
  Row N k e    = TR (P N) k e × Unpinned e × ¬ Late′ N k × Imaged N k e

  body-own : ∀ {N k e e′} → βc N k e → Unpinned e → ¬ Rel.Late Rb N k → βc* N (Rel.φ Rb N k) e′ → M e e′ → Row N k e
  body-own {N} x un nl y m = ct-conn← (Connecting.body x) , un , (λ l → nl (if-t→ (body-true x) l))
                           , (_ , subst (λ z → TR (Q N) z _) (sym (ct-φc-body x)) (ct-conn*← (Connecting.body y)) , m)

  -- Not in the burst.
  nin-img : ∀ {N j e} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Unpinned e → ¬ Rel.Late RS N j → T (not (inside (p ⊕ [ ix 1 ]) j)) → ¬ T (inside r* (φσ N j))
  nin-img {N} {j} x un nl nins i =
    T-not nins (home-by p* p (meet-swap (ord-meet {asRow} (tw 0 (λ ())))) (meet-swap (ord-meet {asRow} (tw 2 (λ ())))) i)
    where
      tw : ∀ i → ¬ i ≡ 1 → Twin (p ⊕ [ ix i ]) (p* ⊕ [ ix i ]) j (Rel.φ RS N j)
      tw i ne = RestAt.twin RR N (ct-sib-fair N ne) x un nl

  nin-pσ : ∀ {N j l₀} ⦃ _ : OkAt Sp N ⦄ → Pσ N j l₀ → T (not (inside (p ⊕ [ ix 1 ]) j)) → ¬ T (inside r* l₀)
  nin-pσ (inj₁ (refl , (_ , x , un , nl)))         = nin-img x un nl
  nin-pσ (inj₂ (inj₁ (x , _ , ((pl , _) , _)))) = nin-put x pl
  nin-pσ (inj₂ (inj₂ (_ , x , _ , pl , _)))     = nin-put x pl

  -- AN ELABORATED SOURCE ROW PAST THE BURST, the body alive there, shows
  -- nothing one label down: a pin the connect keeps, and any other a skip.
  echo* : ∀ {N l e} → σe N l e → CB*.Al N l → ¬ T (inside r* l) → Σ (Ev (IE B)) λ e′ → TR (Q N) (l ⊕ [ ix 0 ]) e′ × Muted e′
  echo* {e = out _} y al₀ ni = skip , ct-conn*← (Connecting.echo y al₀ tt (not-T ni)) , inj₁ refl
  echo* {e = skip}  y al₀ ni = skip , ct-conn*← (Connecting.echo y al₀ tt (not-T ni)) , inj₁ refl
  echo* {e = end}   y al₀ ni = skip , ct-conn*← (Connecting.echo y al₀ tt (not-T ni)) , inj₁ refl
  echo* {l = l} {pin q*} y al₀ ni =
    pin q* , ct-conn*← (Connecting.kept y (λ {c} yc → ≼-≺-≺ {q*} {l} {c} (⊑-≼ (inside-⊑ q* l (Rel.pin-in* RS y))) (al₀ yc)) (not-T ni) (Rel.pin-in* RS y)) , inj₂ (q* , refl)

  echo-put* : ∀ {N j e l₀} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Unpinned e → CB.Al N j → T (not (inside (p ⊕ [ ix 1 ]) j)) → Pσ N j l₀
            → Σ (Ev (IE B)) λ e′ → TR (Q N) (l₀ ⊕ [ ix 0 ]) e′ × Muted e′
  echo-put* x un al₀ nins ps = echo* (proj₂ (pσ-row ps)) (proj₁ (alive-put x un ps) al₀) (nin-pσ ps nins)

  m-mute : ∀ {e′ : Ev (IE B)} → Muted e′ → M {B} skip e′
  m-mute (inj₁ refl)       = m-ss {B}
  m-mute (inj₂ (_ , refl)) = (λ ()) , (λ _ ())

  echo-own : ∀ {N j e} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Unpinned e → ¬ Rel.Late RS N j → CB.Al N j → T (not (inside (p ⊕ [ ix 1 ]) j)) → Row N (j ⊕ [ ix 0 ]) skip
  echo-own {N} {j} x un nl al₀ nins with echo-put* {l₀ = φσ N j} x un al₀ nins (inj₁ (refl , (_ , x , un , nl)))
  ... | e′ , y , mu = ct-conn← (Connecting.echo x al₀ un nins) , tt , (λ l → nl (proj₁ (ct-late-echo→ x l)))
                    , (e′ , subst (λ z → TR (Q N) z e′) (sym (ct-φc-echo x)) y , m-mute mu)

  ----------------------------------------------------------------------
  -- Homed in the subscription's instant or an own row's

  Homed : ℕ → Pos → Set
  Homed N k = instantOf k ≡ instantOf p ⊎ Σ Pos λ k₀ → Σ (Ev B) λ e₀ → TR (P N) k₀ e₀ × Unpinned e₀ × ¬ Late′ N k₀ × Imaged N k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

  homed : ∀ {N k k₀ e₀} → Row N k₀ e₀ → k₀ ≺ k → instantOf k₀ ≡ instantOf k → Homed N k
  homed (x , un , nl , im) lt eq = inj₂ (_ , _ , x , un , nl , im , lt , eq)

  homed-body : ∀ {N k} ⦃ _ : OkAt Sp N ⦄ → Corr.Homed (Rel.corr Rb N) k → Homed N k
  homed-body (inj₁ eq) = inj₁ (trans eq (inst-p 0))
  homed-body (inj₂ (_ , _ , x , un , nl , (_ , y , m) , lt , eq)) = homed (body-own x un nl y m) lt eq

  in-burst : ∀ {j} → T (inside (p ⊕ [ ix 1 ]) j) → instantOf j ≡ instantOf p
  in-burst {j} i = trans (inside-inst (p ⊕ [ ix 1 ]) j i) (inst-p 1)

  -- The body's end, between a source row and its first child where it is
  -- not past them.
  end-row : ∀ {N c} ⦃ _ : OkAt Sp N ⦄ → βc N c end → Row N c end
  end-row xc = let (nl , y) = ct-end→ xc in body-own xc tt nl y ((λ _ → refl) , (λ ne → ⊥-elim (ne tt)))

  end-ne : ∀ {N j c e} → σc N j e → βc N c end → c ≼ j → c ≺ j
  end-ne {j = j} {c} x xc cj with ≼-split {c} {j} cj
  ... | inj₁ lt   = lt
  ... | inj₂ refl = ⊥-elim (proj₁ (ct-apart-bs xc x) (⊑-snoc⁺ c))

  homed-src : ∀ {N j e} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Corr.Homed (Rel.corr RS N) j → (∀ {c} → βc N c end → c ≺ j → instantOf c ≡ instantOf j) → Homed N (j ⊕ [ ix 0 ])
  homed-src {N} {j} x (inj₁ eq) _ = inj₁ (trans (inst-⊕ j [ ix 0 ]) (trans eq (inst-p 1)))
  homed-src {N} {j} x (inj₂ (k₀ , e₀ , x₀ , un , nl , _ , lt , eq)) aw with T? (inside (p ⊕ [ ix 1 ]) k₀)
  ... | yes i = inj₁ (trans (inst-⊕ j [ ix 0 ]) (trans (sym eq) (in-burst {k₀} i)))
  ... | no ni with end-by (Bp N) k₀
  ...   | inj₂ al₀ = homed (echo-own x₀ un nl al₀ (not-T ni)) (ord-ext [ ix 0 ] [ ix 0 ] (src-ne x₀ x lt) lt) (trans (inst-⊕ k₀ [ ix 0 ]) (trans eq (sym (inst-⊕ j [ ix 0 ]))))
  ...   | inj₁ (c , xc , ck) = homed (end-row xc) (≺-trans {c} {j} {j ⊕ [ ix 0 ]} cj (≺-ext j [])) (trans (aw xc cj) (sym (inst-⊕ j [ ix 0 ])))
    where
      cj : c ≺ j
      cj = ≼-≺-≺ {c} {k₀} {j} ck lt

  ----------------------------------------------------------------------
  -- Rows and pins put

  PutOn : ℕ → Pos → Set
  PutOn N k = (Σ Pos λ l → Σ (Ev (IE B)) λ e′ → TR (Q N) l e′ × Put′ N k l) × Homed N k

  body-put-on : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → βc N k e → Corr.PutAt (Rel.corr Rb N) k → PutOn N k
  body-put-on x ((l , e′ , y , pl) , hm) = (l , e′ , ct-conn*← (Connecting.body y) , if-t← (body-true x) (pl , (_ , y))) , homed-body hm

  -- A late source skip, past the burst while the body is alive.
  late-put-on : ∀ {N j} ⦃ _ : OkAt Sp N ⦄ → σc N j skip → Rel.Late RS N j → CB.Al N j → T (not (inside (p ⊕ [ ix 1 ]) j)) → Corr.PutAt (Rel.corr RS N) j → PutOn N (j ⊕ [ ix 0 ])
  late-put-on {N} {j} x lt al₀ nins ((l , e* , y , pl) , hm) =
    let ps : Pσ N j l
        ps = inj₂ (inj₁ (x , lt , ((pl , (e* , y)) , (λ _ _ → lt))))
        (e′ , y′ , _) = echo-put* x tt al₀ nins ps
    in (l ⊕ [ ix 0 ] , e′ , y′ , echo-re x (ct-conn← (Connecting.echo x al₀ tt nins)) ps)
      , homed-src x hm (λ {c} xc cj → ⊥-elim (≺-absurd {c} {j} cj (al₀ xc)))

  -- WHERE A SKIP IS PUT SHOWS NOTHING.
  c-put-mute : ∀ {N k l} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k skip → Put′ N k l → Σ (Ev (IE B)) λ e* → TR (Q N) l e* × Muted e*
  c-put-mute {N} x pu with ct-conn→ x
  ... | Connecting.body bx = let (_ , y , mu) = Corr.put-mute (Rel.corr Rb N) bx (proj₁ (if-t→ (body-true bx) pu)) in _ , ct-conn*← (Connecting.body y) , mu
  ... | Connecting.echo sx al₀ un nins with echo-un sx pu
  ...   | _ , ps , refl = echo-put* sx un al₀ nins ps

  c-row→ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → Unpinned e → (Imaged N k e × ¬ Late′ N k) ⊎ (e ≡ skip × Late′ N k × PutOn N k)
  c-row→ {N} x un with ct-conn→ x
  ... | Connecting.burst _ _    = ⊥-elim un
  ... | Connecting.kept _ _ _ _ = ⊥-elim un
  ... | Connecting.body bx with Corr.row→ (Rel.corr Rb N) bx un
  ...   | inj₁ ((_ , y , m) , nl) = let (_ , _ , nl′ , im) = body-own bx un nl y m in inj₁ (im , nl′)
  ...   | inj₂ (eq , lt , pa)     = inj₂ (eq , ct-late-body bx lt , body-put-on bx pa)
  c-row→ {N} x un | Connecting.echo sx al₀ u₀ nins with Corr.row→ (Rel.corr RS N) sx u₀
  ... | inj₁ (_ , nl)        = let (_ , _ , nl′ , im) = echo-own sx u₀ nl al₀ nins in inj₁ (im , nl′)
  ... | inj₂ (refl , lt , pa) = inj₂ (refl , ct-late-echo sx nins lt , late-put-on sx lt al₀ nins pa)

  c-late-put : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → Late′ N k → TR (P N) k e → e ≡ skip × PutOn N k
  c-late-put {N} lt x with ct-conn→ x
  ... | Connecting.body bx = let (eq , pa) = Corr.late-put (Rel.corr Rb N) (if-t→ (body-true bx) lt) bx in eq , body-put-on bx pa
  ... | Connecting.burst sx ins = ⊥-elim (T-not (proj₂ (ct-late-echo→ sx lt)) ins)
  ... | Connecting.kept sx _ _ _ = ⊥-elim (no-skip sx (proj₁ (ct-late-echo→ sx lt)))
  ... | Connecting.echo sx al₀ _ nins with Corr.late-put (Rel.corr RS N) (proj₁ (ct-late-echo→ sx lt)) sx
  ...   | refl , pa = refl , late-put-on sx (proj₁ (ct-late-echo→ sx lt)) al₀ nins pa

  -- Every source row is put.
  src-put : ∀ {N j e} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Σ Pos λ l₀ → Pσ N j l₀
  src-put {N} {j} {e} x with unpinned? e
  src-put {N} {j} {e} x | inj₁ un with Corr.row→ (Rel.corr RS N) x un
  ... | inj₁ (_ , nl) = φσ N j , inj₁ (refl , (_ , x , un , nl))
  ... | inj₂ (refl , lt , ((l , e* , y , pl) , _)) = l , inj₂ (inj₁ (x , lt , ((pl , (e* , y)) , (λ _ _ → lt))))
  src-put {e = out _} x | inj₂ pd = ⊥-elim (pd tt)
  src-put {e = skip}  x | inj₂ pd = ⊥-elim (pd tt)
  src-put {e = end}   x | inj₂ pd = ⊥-elim (pd tt)
  src-put {N} {e = pin _} x | inj₂ _ with Corr.pin→ (Rel.corr RS N) x
  ... | (l , q* , y , pl , _) , _ = l , inj₂ (inj₂ (_ , x , q* , pl , y))

  -- A value of the connect is the body's.
  val-own : ∀ {N k v} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k (out v) → βc N k (out v) × ¬ Rel.Late Rb N k
  val-own {N} x with ct-conn→ x
  ... | Connecting.body bx = bx , nl-ev (Rel.corr Rb N) bx (λ ())

  PinOn : ℕ → Pos → Pos → Set
  PinOn N k q = (Σ Pos λ l → Σ Pos λ q* → TR (Q N) l (pin q*) × Put′ N k l × (∀ {k₀ v} → TR (P N) k₀ (out v) → φ′ N k₀ ≺ q* → k₀ ≺ q)) × Homed N k

  c-pin→ : ∀ {N k q} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k (pin q) → PinOn N k q
  c-pin→ {N} {k} {q} x with ct-conn→ x
  ... | Connecting.body bx with Corr.pin→ (Rel.corr Rb N) bx
  ...   | (l , q* , y , pl , vs) , hm = (l , q* , ct-conn*← (Connecting.body y) , if-t← (body-true bx) (pl , (_ , y)) , vals) , homed-body hm
    where
      vals : ∀ {k₀ v} → TR (P N) k₀ (out v) → φ′ N k₀ ≺ q* → k₀ ≺ q
      vals x₀ lt = let (b₀ , _) = val-own x₀ in vs b₀ (subst (_≺ q*) (ct-φc-body b₀) lt)
  c-pin→ {N} {k} {q} x | Connecting.burst {j} sx ins with src-put sx
  ... | l₀ , ps = (l₀ ⊕ [ ix 0 ] , p* , ct-conn*← (Connecting.burst (proj₂ (pσ-row ps)) (burst→ sx ps ins)) , echo-re sx x ps , vals)
      , inj₁ (trans (inst-⊕ j [ ix 0 ]) (in-burst {j} ins))
    where
      vals : ∀ {k₀ v} → TR (P N) k₀ (out v) → φ′ N k₀ ≺ p* → k₀ ≺ p
      vals {k₀} x₀ lt = let (b₀ , nl₀) = val-own x₀ in
        ⊥-elim (≺-irrefl {φ′ N k₀} (≺-≼-≺ {φ′ N k₀} {p*} {φ′ N k₀} lt (ct-after-φ x₀ tt (λ l → nl₀ (if-t→ (body-true b₀) l)))))
  c-pin→ {N} {k} {q} x | Connecting.kept {j} sx al₀ nins ins with Corr.pin→ (Rel.corr RS N) sx
  ... | (l , q* , y , pl , _) , hm = (l ⊕ [ ix 0 ] , q* , kept-row sx al₀ nins pl y , echo-re sx x (inj₂ (inj₂ (q , sx , q* , pl , y))) , vals)
      , homed-src sx hm (λ {c} xc cj → left-inst {q} {c} {j} ins (≺→≼ {q} {c} (al₀ xc)) cj)
    where
      vals : ∀ {k₀ v} → TR (P N) k₀ (out v) → φ′ N k₀ ≺ q* → k₀ ≺ q
      vals x₀ lt = let (b₀ , nl₀) = val-own x₀ in pin-past N b₀ tt nl₀ sx pl y (subst (_≺ q*) (ct-φc-body b₀) lt)

  c-shown← : ∀ {N l e′} ⦃ _ : OkAt Sp N ⦄ → TR (Q N) l e′ → Shown (One valuesOf) e′
           → Σ Pos λ k → Σ (Ev B) λ e → l ≡ φ′ N k × TR (P N) k e × Unpinned e × ¬ Late′ N k × M e e′
  c-shown← {N} y sh with ct-conn*→ y
  ... | Connecting.burst _ _    = ⊥-elim sh
  ... | Connecting.echo _ _ _ _ = ⊥-elim sh
  ... | Connecting.kept _ _ _ _ = ⊥-elim sh
  ... | Connecting.body by with Corr.shown← (Rel.corr Rb N) by sh
  ...   | k , e , eq , x , un , nl , m = k , e , trans eq (sym (ct-φc-body x)) , ct-conn← (Connecting.body x) , un , (λ l → nl (if-t→ (body-true x) l)) , m

  ----------------------------------------------------------------------
  -- Every live elaborated row in an own row's instant

  Leads : ℕ → Pos → Set
  Leads N k = ∀ {k′ e′} → TR (P N) k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′

  Placed : ℕ → Pos → Set
  Placed N m = instantOf m ≡ instantOf p* ⊎ Σ Pos λ k → Σ (Ev B) λ e → TR (P N) k e × Unpinned e × ¬ Late′ N k × Imaged N k e × (φ′ N k ≼ m ⊎ Leads N k) × instantOf (φ′ N k) ≡ instantOf m

  -- From any own row of its instant, by the first there.
  placed : ∀ {N m k e} ⦃ _ : OkAt Sp N ⦄ → Row N k e → instantOf (φ′ N k) ≡ instantOf m → Placed N m
  placed {N} {m} {k} (x@(Lp , eqL , i) , un , nl , _) im with first? (Tb.rows Lp) (instantOf k)
  ... | inj₂ none = ⊥-elim (none i un refl)
  ... | inj₁ (k₀ , e₀ , i₀ , un₀ , eq₀ , le) = at (c-row→ x₀ un₀)
    where
      x₀ : TR (P N) k₀ e₀
      x₀ = Lp , eqL , i₀

      least : ∀ {k′ e′} → TR (P N) k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k₀ → k₀ ≼ k′
      least (L′ , eq′ , i′) un′ q with trans (sym eqL) eq′
      ... | refl = le i′ un′ (trans q eq₀)

      at : (Imaged N k₀ e₀ × ¬ Late′ N k₀) ⊎ (e₀ ≡ skip × Late′ N k₀ × PutOn N k₀) → Placed N m
      at (inj₁ (im₀ , nl₀)) = inj₂ (k₀ , e₀ , x₀ , un₀ , nl₀ , im₀ , inj₂ least , trans (Equivalence.from (c-inst (own-c x₀ un₀ nl₀) (own-c x un nl)) eq₀) im)
      at (inj₂ (_ , _ , _ , inj₁ q)) = inj₁ (trans (sym im) (Equivalence.from (c-home (own-c x un nl)) (trans (sym eq₀) q)))
      at (inj₂ (_ , _ , _ , inj₂ (k₁ , _ , x₁ , un₁ , _ , _ , lt , q))) = ⊥-elim (≺-irrefl {k₁} (≺-≼-≺ {k₁} {k₀} {k₁} lt (least x₁ un₁ q)))

  -- An elaborated source row lies in the source's instants: an own row's,
  -- or, past the end, in the end's, whose burst holds it; or in one a hot
  -- in scope emits in.
  SrcIn : ℕ → Instant → Set
  SrcIn N i = i ≡ instantOf p* ⊎ (Σ Pos λ j → Σ (Ev A) λ e → σc N j e × Unpinned e × ¬ Rel.Late RS N j × instantOf (Rel.φ RS N j) ≡ i)
            ⊎ Σ Pos λ m → Heard ρι ρ* N m × instantOf m ≡ i

  elab-in : ∀ {N l e} ⦃ _ : OkAt Sp N ⦄ → σe N l e → SrcIn N (instantOf l)
  elab-in {N} {l} y with end-by (Tab* n ρι s ρ* r* N) l
  ... | inj₂ n′ with Corr.place (Rel.corr RS N) y (λ {c} yc → ≺→≼ {l} {c} (n′ yc))
  ...   | inj₁ (inj₁ eq) = inj₁ (trans eq inst-q*)
  ...   | inj₁ (inj₂ (j , e , x , un , nl , _ , _ , eq)) = inj₂ (inj₁ (j , e , x , un , nl , eq))
  ...   | inj₂ h = inj₂ (inj₂ (l , Out.hears Rs h , refl))
  elab-in {N} {l} y | inj₁ (c* , yc , le) with σ-end← yc
  ... | j , x , nl , refl = inj₂ (inj₁ (j , end , x , tt , nl , same (≼-split {c*} {l} le)))
    where
      same : c* ≺ l ⊎ c* ≡ l → instantOf c* ≡ instantOf l
      same (inj₂ eq) = cong instantOf eq
      same (inj₁ lt) with InvAt.quiet (tab-at n (elab ρι s) uρ* (lw* env) (admits-step (lw* env) a*) N) yc y lt
      ... | q , refl , qc = left-inst {q} {c*} {l} (Rel.pin-in* RS y) (≺→≼ {q} {c*} qc) lt

  -- An elaborated hot's row is its source's.
  hot-src* : ∀ N {k e} → Rows (hotOf (σ* N)) k e → σe N k e
  hot-src* N x = σ* N , proj₁ (proj₂ (listC-ok (3 + N) n (elab ρι s) (uρ* N) (p* ⊕ [ ix 1 ]))) , proper⊆ (ends (rows (σ* N))) (rows (σ* N)) x

  -- A live row in a source row's instant: by that source row, or by the
  -- body's end before it.
  src-place : ∀ {N l e m} ⦃ _ : OkAt Sp N ⦄ → σe N l e → instantOf m ≡ instantOf l → Live (TR (Q N)) m → Placed N m ⊎ Heard ρι ρ* N m
  src-place {N} {l} {m = m} y ml lv with elab-in y
  ... | inj₁ eq = inj₁ (inj₁ (trans ml eq))
  ... | inj₂ (inj₂ (m₀ , h , eq)) = inj₂ (heard-in ρι ρ* m₀ m (trans eq (sym ml)) h)
  ... | inj₂ (inj₁ (j , e , x , un , nl , eq)) with T? (inside (p ⊕ [ ix 1 ]) j)
  ...   | yes i = inj₁ (inj₁ (trans ml (trans (sym eq) (trans (Equivalence.from (Corr.home (Rel.corr RS N) x un nl) (inside-inst (p ⊕ [ ix 1 ]) j i)) inst-q*))))
  ...   | no ni with end-by (Bp N) j
  ...     | inj₂ al₀ = inj₁ (placed {m = m} (echo-own x un nl al₀ (not-T ni)) (trans (cong instantOf (ct-φc-echo x)) (trans (inst-img N j) (trans eq (sym ml)))))
  ...     | inj₁ (c , xc , cj) = inj₁ (placed {m = m} (end-row xc) (trans (cong instantOf (ct-φc-body xc)) (sw-inst-in {m} {Rel.φ Rb N c} {φσ N j} m-j (lv (ct-conn*← (Connecting.body (proj₂ (ct-end→ xc))))) c-j)))
    where
      m-j : instantOf m ≡ instantOf (φσ N j)
      m-j = trans ml (sym eq)

      c-j : Rel.φ Rb N c ≺ φσ N j
      c-j = proj₁ (body-lvl xc x un nl) (end-ne x xc cj)

  c-place : ∀ {N m e′} ⦃ _ : OkAt Sp N ⦄ → TR (Q N) m e′ → Live (TR (Q N)) m → Placed N m ⊎ Heard ρι ρ* N m
  c-place {N} {m} y lv with ct-conn*→ y
  ... | Connecting.burst {k} ya _    = src-place {l = k} ya (inst-⊕ k [ ix 0 ]) lv
  ... | Connecting.echo {k} ya _ _ _ = src-place {l = k} ya (inst-⊕ k [ ix 0 ]) lv
  ... | Connecting.kept {k} ya _ _ _ = src-place {l = k} ya (inst-⊕ k [ ix 0 ]) lv
  ... | Connecting.body by with Corr.place (Rel.corr Rb N) by (λ yc → lv (ct-conn*← (Connecting.body yc)))
  ...   | inj₁ (inj₁ eq) = inj₁ (inj₁ (trans eq (inst-⊕ p* [ ix 0 ])))
  ...   | inj₁ (inj₂ (_ , _ , x , un , nl , (_ , y₀ , mm) , _ , eq)) = inj₁ (placed {m = m} (body-own x un nl y₀ mm) (trans (cong instantOf (ct-φc-body x)) eq))
  ...   | inj₂ h = heard (Out.hears Ob h)
    where
      -- Heard by the body: from the connect's own hot, a source row; from
      -- an older one, as the connect hears it.
      heard : Heard (ext ρι) ρ*′ N m → Placed N m ⊎ Heard ρι ρ* N m
      heard (fzero , h₀ , e₀ , yh , eq) = src-place {l = h₀} (hot-src* N yh) (sym eq) lv
      heard (fsuc i , r)                = inj₂ (i , r)

  ct-corr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p p* (φ′ N) (Put′ N) (Late′ N) (Heard ρι ρ* N) (TR (P N)) (TR (Q N))
  ct-corr N = record
    { row→ = λ x un → c-row→ x un ; late-put = λ lt x → c-late-put lt x ; pin→ = λ x → c-pin→ x
    ; put-before = λ x pl x′ un′ nl lt → c-before x (inj₁ refl) pl (own-c x′ un′ nl) lt
    ; pin-before = λ x pl x′ un′ nl lt → c-before x (inj₂ (_ , refl)) pl (own-c x′ un′ nl) lt
    ; put-mute = λ x pl → c-put-mute x pl
    ; shown← = λ y sh → c-shown← y sh ; place = λ y lv → c-place y lv
    ; mono = λ x x′ un un′ nl nl′ → c-mono (own-c x un nl) (own-c x′ un′ nl′)
    ; inst = λ x x′ un un′ nl nl′ → c-inst (own-c x un nl) (own-c x′ un′ nl′)
    ; home = λ x un nl → c-home (own-c x un nl) }
