{-# OPTIONS --safe --guardedness #-}

-- THE CONNECT'S ROWS CORRESPOND (`ConnCor.ct-corr`), from its parts': a
-- body row as the body's; a source row's first child under its annotated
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
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence; _⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst; sym)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import denotation.Position using (Pos; Instant; root; _≟ᵖ_; _≟ⁱ_; ix; sub; last; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; end; skip; pin; Unpinned; _≺_; _≼_; module Connecting)
open import denotation.Laws.Modulus using (≺-absurd; ≺-ext; ≺-≼-≺; ≼-≺-≺; ≺-irrefl; ≺-trans; ≼-refl; ≼-or-≻; ≼-split; ≺→≼)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼; ⊑-snoc⁺; ⊑-inside; inside-⊑; InvAt)
open import quickcheck.Tabled using (proper; ends)
open import simultaneous.Attribution using (Live; Shown; One)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.Readings using (instantOf)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.TableCorr using (Rel; Corr; nl-ev)
open import simultaneous.PosUnder using (T-not; not-T)
open import simultaneous.TableKit using (TR; M; m-ss)
open import simultaneous.AnnRows using (module Ann)
open import simultaneous.TablePos using (Tab*; Twin; Ahead; _⊕ˡ_; ⊑-⊕ˡ; ⊑-cmp; apart-ext; ord-ext; ord-back; inst-ˡ; twin-sym)
open import simultaneous.TableRows using (part-≺; proper⊆)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.InsideInst using (inside-inst; sw-inst-in; left-inst)
open import simultaneous.TableDen using (admits-step; tab-at)
open import simultaneous.TableEnv using (RestAt; Out; Heard; heard-in; lw*; rel-pre)
open import simultaneous.TableHot using (annZs; endZs; reader*; module ConnEnv)
open import simultaneous.TableFlat using (module TabRows)
open TabRows using (endAt)
open import simultaneous.ConnCx using (ConnCx; module ConnCx)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnPos using (if-t→; if-t←; end-by)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.ConnPast using (module ConnPas)
open import simultaneous.ConnEcho using (module ConnEch)
open import simultaneous.Budget using (Tab)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate)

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

  open ConnEnv n s ρ ρι ρ* env p p* a a*
  open Conn n s b ρ ρι ρ* env p p* a a* using (P; Q; Bp; module ConnTab)
  open ConnTab Rs Ob al lk
  open ConnFair n s ρ ρι ρ* env p p* a a* Rs lk using (A0; A0*; ct-sib-fair)
  open ConnPas cx using (Alive; RB; RR; zs*; Fair₁; row₁; put₁; from-body; pin-past)
  open ConnEch cx using (r*; put-home←; past-body; body-lvl; alive-put; nin-put; img-⊑; burst→; pσ-row; kept-row; echo-un; echo-re)

  ----------------------------------------------------------------------
  -- The connect's own rows, by part, each at its image

  data OwnC : Pos → Pos → Set where
    bodyC : ∀ {k e} → βc k e → Unpinned e → ¬ Rel.Late Rb k → OwnC k (Rel.φ Rb k)
    echoC : ∀ {j e} → σc j e → Unpinned e → ¬ Rel.Late RS j → OwnC (j ⊕ [ ix 0 ]) (φσ j ⊕ [ ix 0 ])

  own-c : ∀ {k e} → TR P k e → Unpinned e → ¬ Late′ k → OwnC k (φ′ k)
  own-c {k} x un nl with ct-conn→ x
  ... | Connecting.body bx          = subst (OwnC k) (sym (ct-φc-body bx)) (bodyC bx un (λ l → nl (ct-late-body bx l)))
  ... | Connecting.burst _ _        = ⊥-elim un
  ... | Connecting.kept _ _ _ _     = ⊥-elim un
  ... | Connecting.echo {j} sx _ u₀ nin = subst (OwnC (j ⊕ [ ix 0 ])) (sym (ct-φc-echo sx)) (echoC sx u₀ (λ l → nl (ct-late-echo sx nin l)))

  -- A source row's first child, seen from the body, and where it is put.
  echo-body : ∀ {j e k e₀} → σc j e → Unpinned e → ¬ Rel.Late RS j → βc k e₀ → Unpinned e₀ → ¬ Rel.Late Rb k
            → Twin (j ⊕ [ ix 0 ]) (φσ j ⊕ [ ix 0 ]) k (Rel.φ Rb k)
  echo-body x un nl bx un₀ nl₀ = RestAt.twin RB (row₁ from-body x un nl tt [] []) bx un₀ nl₀

  put-body : ∀ {j e l₀ k e₀} → σc j e → Pσ j l₀ → βc k e₀ → Unpinned e₀ → ¬ Rel.Late Rb k
           → Ahead (j ⊕ [ ix 0 ]) (l₀ ⊕ [ ix 0 ]) k (Rel.φ Rb k)
  put-body x ps bx un₀ nl₀ = RestAt.twin RB (put₁ from-body ps tt [] []) bx un₀ nl₀

  -- Two source rows, one label down.
  src-ne : ∀ {j j′ e e′} → σc j e → σc j′ e′ → j ≺ j′ → ¬ j ⊑ j′
  src-ne {j = j} x x′ lt = rel-pre RS x x′ (λ { refl → ≺-irrefl {j} lt })

  src-back : ∀ {j j′ e e′} → σc j e → σc j′ e′ → (j ⊕ [ ix 0 ]) ≺ (j′ ⊕ [ ix 0 ]) → j ≺ j′
  src-back {j = j} {j′} x x′ lt with j ≟ᵖ j′
  ... | yes refl = ⊥-elim (≺-irrefl {j ⊕ [ ix 0 ]} lt)
  ... | no ne    = ord-back [ ix 0 ] [ ix 0 ] (rel-pre RS x x′ ne) (rel-pre RS x′ x (λ e → ne (sym e))) lt

  -- A position before a row's image, not over it: down both, before it.
  img-past : ∀ {l j′} us → ¬ l ⊑ Rel.φ RS j′ → l ≺ Rel.φ RS j′ → (l ⊕ˡ us ⊕ [ ix 0 ]) ≺ (φσ j′ ⊕ [ ix 0 ])
  img-past {l} {j′} us na lt =
    ord-ext [ ix 0 ] [ ix 0 ] (apart-ext us zz na (λ u → ≺-irrefl {l} (≺-≼-≺ {l} {Rel.φ RS j′} {l} lt (⊑-≼ u)))) (ord-ext us zz na lt)
    where zz = annZs (Tab n s ρ (p ⊕ [ ix 1 ])) p* j′

  img-mono : ∀ {j j′ e e′} → σc j e → Unpinned e → ¬ Rel.Late RS j → σc j′ e′ → Unpinned e′ → ¬ Rel.Late RS j′ → j ≺ j′
           → (φσ j ⊕ [ ix 0 ]) ≺ (φσ j′ ⊕ [ ix 0 ])
  img-mono {j} {j′} x un nl x′ un′ nl′ lt =
    img-past {Rel.φ RS j} {j′} (annZs (Tab n s ρ (p ⊕ [ ix 1 ])) p* j) (RestAt.apart RR x x′ un un′ nl nl′ (λ { refl → ≺-irrefl {j} lt }))
      (Corr.mono (Rel.corr RS) x x′ un un′ nl nl′ lt)

  -- THE IMAGES KEEP THE ORDER.
  c-mono : ∀ {k k′ l l′} → OwnC k l → OwnC k′ l′ → k ≺ k′ → l ≺ l′
  c-mono (bodyC x un nl) (bodyC x′ un′ nl′) lt = Corr.mono (Rel.corr Rb) x x′ un un′ nl nl′ lt
  c-mono (bodyC x un nl) (echoC x′ un′ nl′) lt = Equivalence.to (proj₁ (twin-sym (echo-body x′ un′ nl′ x un nl))) lt
  c-mono (echoC x un nl) (bodyC x′ un′ nl′) lt = Equivalence.to (proj₁ (echo-body x un nl x′ un′ nl′)) lt
  c-mono (echoC x un nl) (echoC x′ un′ nl′) lt = img-mono x un nl x′ un′ nl′ (src-back x x′ lt)

  -- An image's instant is the source's image's.
  inst-img : ∀ j → instantOf (φσ j ⊕ [ ix 0 ]) ≡ instantOf (Rel.φ RS j)
  inst-img j = trans (inst-⊕ (φσ j) [ ix 0 ]) (inst-ˡ (Rel.φ RS j) (annZs (Tab n s ρ (p ⊕ [ ix 1 ])) p* j))

  ⇔-by : ∀ {i i′ j j′ u u′ v v′ : Instant} → i ≡ u → i′ ≡ u′ → j ≡ v → j′ ≡ v′ → (u ≡ u′ ⇔ v ≡ v′) → (i ≡ i′ ⇔ j ≡ j′)
  ⇔-by refl refl refl refl e = e

  ⇔-sym : ∀ {i i′ j j′ : Instant} → (i ≡ i′ ⇔ j ≡ j′) → (j ≡ j′ ⇔ i ≡ i′)
  ⇔-sym e = mk⇔ (Equivalence.from e) (Equivalence.to e)

  -- AND THE INSTANTS.
  c-inst : ∀ {k k′ l l′} → OwnC k l → OwnC k′ l′ → (instantOf l ≡ instantOf l′ ⇔ instantOf k ≡ instantOf k′)
  c-inst (bodyC x un nl) (bodyC x′ un′ nl′) = Corr.inst (Rel.corr Rb) x x′ un un′ nl nl′
  c-inst (bodyC x un nl) (echoC x′ un′ nl′) = ⇔-sym (proj₁ (proj₂ (twin-sym (echo-body x′ un′ nl′ x un nl))))
  c-inst (echoC x un nl) (bodyC x′ un′ nl′) = ⇔-sym (proj₁ (proj₂ (echo-body x un nl x′ un′ nl′)))
  c-inst (echoC {j} x un nl) (echoC {j′} x′ un′ nl′) =
    ⇔-by (inst-img j) (inst-img j′) (inst-⊕ j [ ix 0 ]) (inst-⊕ j′ [ ix 0 ]) (Corr.inst (Rel.corr RS) x x′ un un′ nl nl′)

  inst-p : ∀ i → instantOf (p ⊕ [ ix i ]) ≡ instantOf p
  inst-p i = inst-⊕ p [ ix i ]

  inst-q* : instantOf (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) ≡ instantOf p*
  inst-q* = trans (inst-⊕ (p* ⊕ [ ix 1 ]) [ ix 1 ]) (inst-⊕ p* [ ix 1 ])

  c-home : ∀ {k l} → OwnC k l → (instantOf l ≡ instantOf p* ⇔ instantOf k ≡ instantOf p)
  c-home (bodyC x un nl)     = ⇔-by refl (sym (inst-⊕ p* [ ix 0 ])) refl (sym (inst-p 0)) (Corr.home (Rel.corr Rb) x un nl)
  c-home (echoC {j} x un nl) = ⇔-by (inst-img j) (sym inst-q*) (inst-⊕ j [ ix 0 ]) (sym (inst-p 1)) (Corr.home (Rel.corr RS) x un nl)

  ----------------------------------------------------------------------
  -- Placements before later images

  no-skip : ∀ {j q} → σc j (pin q) → ¬ Rel.Late RS j
  no-skip x lt with Corr.late-put (Rel.corr RS) lt x
  ... | () , _

  -- A source row put before a later row's image, one label down each.
  pσ-before : ∀ {j l₀ j′ e′} → Pσ j l₀ → σc j′ e′ → Unpinned e′ → ¬ Rel.Late RS j′ → j ≺ j′
            → (l₀ ⊕ [ ix 0 ]) ≼ (φσ j′ ⊕ [ ix 0 ])
  pσ-before {j} {j′ = j′} (inj₁ (refl , (_ , x , un , nl))) x′ un′ nl′ lt =
    ≺→≼ {φσ j ⊕ [ ix 0 ]} {φσ j′ ⊕ [ ix 0 ]} (img-mono x un nl x′ un′ nl′ lt)
  pσ-before {j} {j′ = j′} (inj₂ (inj₁ (x , _ , l , (pl , _) , _ , refl))) x′ un′ nl′ lt with RestAt.put-apart RR x pl x′ un′ nl′ lt
  ... | inj₁ na = ≺→≼ {l ⊕ˡ zs* l ⊕ [ ix 0 ]} {φσ j′ ⊕ [ ix 0 ]} (img-past {l} {j′} (zs* l) na (strict (≼-split {l} {Rel.φ RS j′} (Corr.put-before (Rel.corr RS) x pl x′ un′ nl′ lt))))
    where
      strict : l ≺ Rel.φ RS j′ ⊎ l ≡ Rel.φ RS j′ → l ≺ Rel.φ RS j′
      strict (inj₁ h)  = h
      strict (inj₂ eq) = ⊥-elim (na (subst (l ⊑_) eq (⊑-refl l)))
  ... | inj₂ refl with Corr.row→ (Rel.corr RS) x′ un′
  ...   | inj₂ (_ , lt′ , _)       = ⊥-elim (nl′ lt′)
  ...   | inj₁ ((_ , y′ , m) , _) =
    subst (λ zs → (l ⊕ˡ zs* l ⊕ [ ix 0 ]) ≼ (l ⊕ˡ zs ⊕ [ ix 0 ])) (sym (annZs-img x′ y′ un′ m)) (≼-refl {l ⊕ˡ zs* l ⊕ [ ix 0 ]})
  pσ-before {j} {j′ = j′} (inj₂ (inj₂ (_ , x , l , _ , pl , _ , refl))) x′ un′ nl′ lt with RestAt.put-apart RR x pl x′ un′ nl′ lt
  ... | inj₁ na = ≺→≼ {l ⊕ [ ix 0 ] ⊕ [ ix 0 ]} {φσ j′ ⊕ [ ix 0 ]} (img-past {l} {j′} [ ix 0 ] na (strict (≼-split {l} {Rel.φ RS j′} (Corr.pin-before (Rel.corr RS) x pl x′ un′ nl′ lt))))
    where
      strict : l ≺ Rel.φ RS j′ ⊎ l ≡ Rel.φ RS j′ → l ≺ Rel.φ RS j′
      strict (inj₁ h)  = h
      strict (inj₂ eq) = ⊥-elim (na (subst (l ⊑_) eq (⊑-refl l)))
  ... | inj₂ refl = ≺→≼ {l ⊕ [ ix 0 ] ⊕ [ ix 0 ]} {φσ j′ ⊕ [ ix 0 ]}
                      (≺-trans {l ⊕ [ ix 0 ] ⊕ [ ix 0 ]} {φσ j′} {φσ j′ ⊕ [ ix 0 ]} (part-≺ l {ix 0} {sub (reader* p*)} [ ix 0 ] (endZs (endAt (Tab n s ρ (p ⊕ [ ix 1 ])) j′)) refl) (≺-ext (φσ j′) []))

  -- EVERY CONNECT ROW NOT IMAGED IS PUT NO LATER THAN ANY LATER IMAGE.
  Mute : ∀ {X : Set} → Ev X → Set
  Mute e = e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r

  body-before : ∀ {k e l k′ l′} → βc k e → Mute e → Rel.Put Rb k l → OwnC k′ l′ → k ≺ k′ → l ≼ l′
  body-before bx (inj₁ refl)       pb (bodyC x′ un′ nl′) lt = Corr.put-before (Rel.corr Rb) bx pb x′ un′ nl′ lt
  body-before bx (inj₂ (_ , refl)) pb (bodyC x′ un′ nl′) lt = Corr.pin-before (Rel.corr Rb) bx pb x′ un′ nl′ lt
  body-before {l = l} bx _ pb (echoC {j′} x′ un′ nl′) lt = ≺→≼ {l} {φσ j′ ⊕ [ ix 0 ]}
    (Equivalence.to (proj₁ (RestAt.put-ahead RB (row₁ from-body x′ un′ nl′ tt [] []) bx pb)) lt)

  src-before : ∀ {j e₀ l₀ k′ l′} → σc j e₀ → Pσ j l₀ → OwnC k′ l′ → (j ⊕ [ ix 0 ]) ≺ k′ → (l₀ ⊕ [ ix 0 ]) ≼ l′
  src-before {l₀ = l₀} {l′ = l′} sx ps (bodyC x′ un′ nl′) lt = ≺→≼ {l₀ ⊕ [ ix 0 ]} {l′} (Equivalence.to (proj₁ (put-body sx ps x′ un′ nl′)) lt)
  src-before sx ps (echoC x′ un′ nl′) lt = pσ-before ps x′ un′ nl′ (src-back sx x′ lt)

  c-before : ∀ {k e l k′ l′} → TR P k e → Mute e → Put′ k l → OwnC k′ l′ → k ≺ k′ → l ≼ l′
  c-before {l′ = l′} x mu pu o lt with ct-conn→ x
  ... | Connecting.body bx        = body-before bx mu (proj₁ (if-t→ (body-true bx) pu)) o lt
  ... | Connecting.burst sx _     = let (_ , ps , eq) = echo-un sx pu in subst (_≼ l′) (sym eq) (src-before sx ps o lt)
  ... | Connecting.echo sx _ _ _  = let (_ , ps , eq) = echo-un sx pu in subst (_≼ l′) (sym eq) (src-before sx ps o lt)
  ... | Connecting.kept sx _ _ _  = let (_ , ps , eq) = echo-un sx pu in subst (_≼ l′) (sym eq) (src-before sx ps o lt)

  ----------------------------------------------------------------------
  -- Each own row on its image

  Imaged Row : Pos → Ev B → Set
  Imaged k e = Σ (Ev (IE B)) λ e′ → TR Q (φ′ k) e′ × M e e′
  Row k e    = TR P k e × Unpinned e × ¬ Late′ k × Imaged k e

  body-own : ∀ {k e e′} → βc k e → Unpinned e → ¬ Rel.Late Rb k → βc* (Rel.φ Rb k) e′ → M e e′ → Row k e
  body-own x un nl y m = ct-conn← (Connecting.body x) , un , (λ l → nl (if-t→ (body-true x) l))
                           , (_ , subst (λ z → TR Q z _) (sym (ct-φc-body x)) (ct-conn*← (Connecting.body y)) , m)

  -- Not in the burst, nor is anything under it.
  nin-ext : ∀ {l} zs → r* ≺ l → ¬ T (inside r* l) → ¬ T (inside r* (l ⊕ˡ zs))
  nin-ext {l} zs lt ni i with ⊑-cmp {r*} {l} {l ⊕ˡ zs} (inside-⊑ r* (l ⊕ˡ zs) i) (⊑-⊕ˡ l zs)
  ... | inj₁ u = ni (⊑-inside {r*} {l} u)
  ... | inj₂ u = ≺-irrefl {r*} (≺-≼-≺ {r*} {l} {r*} lt (⊑-≼ u))

  past-r* : ∀ {l} → (r* ⊕ [ ix 1 ]) ≼ l → r* ≺ l
  past-r* {l} le = ≺-≼-≺ {r*} {r* ⊕ [ ix 1 ]} {l} (≺-ext r* []) le

  nin-img : ∀ {j e} → σc j e → Unpinned e → ¬ Rel.Late RS j → T (not (inside (p ⊕ [ ix 1 ]) j)) → ¬ T (inside r* (φσ j))
  nin-img {j} x un nl nins = nin-ext {Rel.φ RS j} (annZs (Tab n s ρ (p ⊕ [ ix 1 ])) p* j) (past-r* (Rel.after-φ RS x un nl))
    (λ i → T-not nins (put-home← (past-body x) (ah 0 (λ ())) (ah 2 (λ ())) i))
    where
      ah : ∀ i → ¬ i ≡ 1 → Ahead j (Rel.φ RS j) (p ⊕ [ ix i ]) (p* ⊕ [ ix i ])
      ah i ne = let (o , _ , _ , c , d , e′) = twin-sym (RestAt.twin RR (ct-sib-fair ne) x un nl) in o , d , e′ , c

  echo-own : ∀ {j e} → σc j e → Unpinned e → ¬ Rel.Late RS j → Alive j → T (not (inside (p ⊕ [ ix 1 ]) j)) → Row (j ⊕ [ ix 0 ]) skip
  echo-own {j} x un nl al₀ nins with φσ-row x un nl
  ... | (_ , y , uy) = ct-conn← (Connecting.echo x al₀ un nins) , tt , (λ l → nl (proj₁ (ct-late-echo→ x l)))
    , (skip , subst (λ z → TR Q z skip) (sym (ct-φc-echo x))
                (ct-conn*← (Connecting.echo y (proj₁ (alive-put {l = φσ j} x un (inj₁ (refl , (_ , x , un , nl)))) al₀) uy (not-T (nin-img x un nl nins)))) , m-ss {B})

  ----------------------------------------------------------------------
  -- Homed in the subscription's instant or an own row's

  Homed : Pos → Set
  Homed k = instantOf k ≡ instantOf p ⊎ Σ Pos λ k₀ → Σ (Ev B) λ e₀ → TR P k₀ e₀ × Unpinned e₀ × ¬ Late′ k₀ × Imaged k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

  homed : ∀ {k k₀ e₀} → Row k₀ e₀ → k₀ ≺ k → instantOf k₀ ≡ instantOf k → Homed k
  homed (x , un , nl , im) lt eq = inj₂ (_ , _ , x , un , nl , im , lt , eq)

  homed-body : ∀ {k} → Corr.Homed (Rel.corr Rb) k → Homed k
  homed-body (inj₁ eq) = inj₁ (trans eq (inst-p 0))
  homed-body (inj₂ (_ , _ , x , un , nl , (_ , y , m) , lt , eq)) = homed (body-own x un nl y m) lt eq

  in-burst : ∀ {j} → T (inside (p ⊕ [ ix 1 ]) j) → instantOf j ≡ instantOf p
  in-burst {j} i = trans (inside-inst (p ⊕ [ ix 1 ]) j i) (inst-p 1)

  -- The body's end, between a source row and its first child where it is
  -- not past them.
  end-row : ∀ {c} → βc c end → Row c end
  end-row xc = let (nl , y) = ct-end→ xc in body-own xc tt nl y ((λ _ → refl) , (λ ne → ⊥-elim (ne tt)))

  end-ne : ∀ {j c e} → σc j e → βc c end → c ≼ j → c ≺ j
  end-ne {j = j} {c} x xc cj with ≼-split {c} {j} cj
  ... | inj₁ lt   = lt
  ... | inj₂ refl = ⊥-elim (proj₁ (ct-apart-bs xc x) (⊑-snoc⁺ c))

  homed-src : ∀ {j e} → σc j e → Corr.Homed (Rel.corr RS) j → (∀ {c} → βc c end → c ≺ j → instantOf c ≡ instantOf j) → Homed (j ⊕ [ ix 0 ])
  homed-src {j} x (inj₁ eq) _ = inj₁ (trans (inst-⊕ j [ ix 0 ]) (trans eq (inst-p 1)))
  homed-src {j} x (inj₂ (k₀ , e₀ , x₀ , un , nl , _ , lt , eq)) aw with T? (inside (p ⊕ [ ix 1 ]) k₀)
  ... | yes i = inj₁ (trans (inst-⊕ j [ ix 0 ]) (trans (sym eq) (in-burst {k₀} i)))
  ... | no ni with end-by Bp k₀
  ...   | inj₂ al₀ = homed (echo-own x₀ un nl al₀ (not-T ni)) (ord-ext [ ix 0 ] [ ix 0 ] (src-ne x₀ x lt) lt) (trans (inst-⊕ k₀ [ ix 0 ]) (trans eq (sym (inst-⊕ j [ ix 0 ]))))
  ...   | inj₁ (c , xc , ck) = homed (end-row xc) (≺-trans {c} {j} {j ⊕ [ ix 0 ]} cj (≺-ext j [])) (trans (aw xc cj) (sym (inst-⊕ j [ ix 0 ])))
    where
      cj : c ≺ j
      cj = ≼-≺-≺ {c} {k₀} {j} ck lt

  ----------------------------------------------------------------------
  -- TR and pins put

  PutOn : Pos → Set
  PutOn k = (Σ Pos λ l → Σ (Ev (IE B)) λ e′ → TR Q l e′ × Put′ k l) × Homed k

  body-put-on : ∀ {k e} → βc k e → Corr.PutAt (Rel.corr Rb) k → PutOn k
  body-put-on x ((l , e′ , y , pl) , hm) = (l , e′ , ct-conn*← (Connecting.body y) , if-t← (body-true x) (pl , (_ , y))) , homed-body hm

  -- A late source skip, past the burst while the body is alive.
  late-put-on : ∀ {j} → σc j skip → Rel.Late RS j → Alive j → T (not (inside (p ⊕ [ ix 1 ]) j)) → Corr.PutAt (Rel.corr RS) j → PutOn (j ⊕ [ ix 0 ])
  late-put-on {j} x lt al₀ nins ((l , e* , y , pl) , hm) with ann-row y (λ yc → σ-put-before x pl yc)
  ... | (_ , ya , uy) = (l₀ ⊕ [ ix 0 ] , skip , ct-conn*← (Connecting.echo ya (proj₁ (alive-put x tt ps) al₀) uy (not-T nin₀)) , echo-re x (ct-conn← (Connecting.echo x al₀ tt nins)) ps)
      , homed-src x hm (λ {c} xc cj → ⊥-elim (≺-absurd {c} {j} cj (al₀ xc)))
    where
      l₀ = l ⊕ˡ zs* l

      ps : Pσ j l₀
      ps = inj₂ (inj₁ (x , lt , l , (pl , e* , y) , (λ _ _ → lt) , refl))

      nin₀ : ¬ T (inside r* l₀)
      nin₀ = nin-ext {l} (zs* l) (past-r* (Rel.after* RS y)) (nin-put x pl nins)

  c-row→ : ∀ {k e} → TR P k e → Unpinned e → (Imaged k e × ¬ Late′ k) ⊎ (e ≡ skip × Late′ k × PutOn k)
  c-row→ x un with ct-conn→ x
  ... | Connecting.burst _ _    = ⊥-elim un
  ... | Connecting.kept _ _ _ _ = ⊥-elim un
  ... | Connecting.body bx with Corr.row→ (Rel.corr Rb) bx un
  ...   | inj₁ ((_ , y , m) , nl) = let (_ , _ , nl′ , im) = body-own bx un nl y m in inj₁ (im , nl′)
  ...   | inj₂ (eq , lt , pa)     = inj₂ (eq , ct-late-body bx lt , body-put-on bx pa)
  c-row→ x un | Connecting.echo sx al₀ u₀ nins with Corr.row→ (Rel.corr RS) sx u₀
  ... | inj₁ (_ , nl)        = let (_ , _ , nl′ , im) = echo-own sx u₀ nl al₀ nins in inj₁ (im , nl′)
  ... | inj₂ (refl , lt , pa) = inj₂ (refl , ct-late-echo sx nins lt , late-put-on sx lt al₀ nins pa)

  c-late-put : ∀ {k e} → Late′ k → TR P k e → e ≡ skip × PutOn k
  c-late-put lt x with ct-conn→ x
  ... | Connecting.body bx = let (eq , pa) = Corr.late-put (Rel.corr Rb) (if-t→ (body-true bx) lt) bx in eq , body-put-on bx pa
  ... | Connecting.burst sx ins = ⊥-elim (T-not (proj₂ (ct-late-echo→ sx lt)) ins)
  ... | Connecting.kept sx _ _ _ = ⊥-elim (no-skip sx (proj₁ (ct-late-echo→ sx lt)))
  ... | Connecting.echo sx al₀ _ nins with Corr.late-put (Rel.corr RS) (proj₁ (ct-late-echo→ sx lt)) sx
  ...   | refl , pa = refl , late-put-on sx (proj₁ (ct-late-echo→ sx lt)) al₀ nins pa

  -- Every source row is put.
  src-put : ∀ {j e} → σc j e → Σ Pos λ l₀ → Pσ j l₀
  src-put {j} {e} x with unpinned? e
  src-put {j} {e} x | inj₁ un with Corr.row→ (Rel.corr RS) x un
  ... | inj₁ (_ , nl) = φσ j , inj₁ (refl , (_ , x , un , nl))
  ... | inj₂ (refl , lt , ((l , e* , y , pl) , _)) =
    l ⊕ˡ zs* l , inj₂ (inj₁ (x , lt , l , (pl , e* , y) , (λ _ _ → lt) , refl))
  src-put {e = out _} x | inj₂ pd = ⊥-elim (pd tt)
  src-put {e = skip}  x | inj₂ pd = ⊥-elim (pd tt)
  src-put {e = end}   x | inj₂ pd = ⊥-elim (pd tt)
  src-put {e = pin _} x | inj₂ _ with Corr.pin→ (Rel.corr RS) x
  ... | (l , q* , y , pl , _) , _ = l ⊕ [ ix 0 ] , inj₂ (inj₂ (_ , x , l , q* , pl , y , refl))

  -- A value of the connect is the body's.
  val-own : ∀ {k v} → TR P k (out v) → βc k (out v) × ¬ Rel.Late Rb k
  val-own x with ct-conn→ x
  ... | Connecting.body bx = bx , nl-ev (Rel.corr Rb) bx (λ ())

  PinOn : Pos → Pos → Set
  PinOn k q = (Σ Pos λ l → Σ Pos λ q* → TR Q l (pin q*) × Put′ k l × (∀ {k₀ v} → TR P k₀ (out v) → φ′ k₀ ≺ q* → k₀ ≺ q)) × Homed k

  c-pin→ : ∀ {k q} → TR P k (pin q) → PinOn k q
  c-pin→ {k} {q} x with ct-conn→ x
  ... | Connecting.body bx with Corr.pin→ (Rel.corr Rb) bx
  ...   | (l , q* , y , pl , vs) , hm = (l , q* , ct-conn*← (Connecting.body y) , if-t← (body-true bx) (pl , (_ , y)) , vals) , homed-body hm
    where
      vals : ∀ {k₀ v} → TR P k₀ (out v) → φ′ k₀ ≺ q* → k₀ ≺ q
      vals x₀ lt = let (b₀ , _) = val-own x₀ in vs b₀ (subst (_≺ q*) (ct-φc-body b₀) lt)
  c-pin→ {k} {q} x | Connecting.burst {j} sx ins with src-put sx
  ... | l₀ , ps = (l₀ ⊕ [ ix 0 ] , p* , ct-conn*← (Connecting.burst (proj₂ (pσ-row sx ps)) (burst→ sx ps ins)) , echo-re sx x ps , vals)
      , inj₁ (trans (inst-⊕ j [ ix 0 ]) (in-burst {j} ins))
    where
      vals : ∀ {k₀ v} → TR P k₀ (out v) → φ′ k₀ ≺ p* → k₀ ≺ p
      vals {k₀} x₀ lt = let (b₀ , nl₀) = val-own x₀ in
        ⊥-elim (≺-irrefl {φ′ k₀} (≺-≼-≺ {φ′ k₀} {p*} {φ′ k₀} lt (ct-after-φ x₀ tt (λ l → nl₀ (if-t→ (body-true b₀) l)))))
  c-pin→ {k} {q} x | Connecting.kept {j} sx al₀ nins ins with Corr.pin→ (Rel.corr RS) sx
  ... | (l , q* , y , pl , _) , hm = (l ⊕ [ ix 0 ] ⊕ [ ix 0 ] , q* , kept-row sx al₀ nins pl y , echo-re sx x (inj₂ (inj₂ (q , sx , l , q* , pl , y , refl))) , vals)
      , homed-src sx hm (λ {c} xc cj → left-inst {q} {c} {j} ins (≺→≼ {q} {c} (al₀ xc)) cj)
    where
      vals : ∀ {k₀ v} → TR P k₀ (out v) → φ′ k₀ ≺ q* → k₀ ≺ q
      vals x₀ lt = let (b₀ , nl₀) = val-own x₀ in pin-past b₀ tt nl₀ sx pl y (subst (_≺ q*) (ct-φc-body b₀) lt)

  c-shown← : ∀ {l e′} → TR Q l e′ → Shown (One valuesOf) e′
           → Σ Pos λ k → Σ (Ev B) λ e → l ≡ φ′ k × TR P k e × Unpinned e × ¬ Late′ k × M e e′
  c-shown← y sh with ct-conn*→ y
  ... | Connecting.burst _ _    = ⊥-elim sh
  ... | Connecting.echo _ _ _ _ = ⊥-elim sh
  ... | Connecting.kept _ _ _ _ = ⊥-elim sh
  ... | Connecting.body by with Corr.shown← (Rel.corr Rb) by sh
  ...   | k , e , eq , x , un , nl , m = k , e , trans eq (sym (ct-φc-body x)) , ct-conn← (Connecting.body x) , un , (λ l → nl (if-t→ (body-true x) l)) , m

  ----------------------------------------------------------------------
  -- Every live elaborated row in an own row's instant

  Leads : Pos → Set
  Leads k = ∀ {k′ e′} → TR P k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′

  Placed : Pos → Set
  Placed m = instantOf m ≡ instantOf p* ⊎ Σ Pos λ k → Σ (Ev B) λ e → TR P k e × Unpinned e × ¬ Late′ k × Imaged k e × (φ′ k ≼ m ⊎ Leads k) × instantOf (φ′ k) ≡ instantOf m

  -- From any own row of its instant, by the first there.
  placed : ∀ {m k e} → Row k e → instantOf (φ′ k) ≡ instantOf m → Placed m
  placed {m} {k} (x , un , nl , _) im with first? P (instantOf k)
  ... | inj₂ none = ⊥-elim (none x un refl)
  ... | inj₁ (k₀ , e₀ , x₀ , un₀ , eq₀ , le) = at (c-row→ x₀ un₀)
    where
      least : ∀ {k′ e′} → TR P k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k₀ → k₀ ≼ k′
      least x′ un′ q = le x′ un′ (trans q eq₀)

      at : (Imaged k₀ e₀ × ¬ Late′ k₀) ⊎ (e₀ ≡ skip × Late′ k₀ × PutOn k₀) → Placed m
      at (inj₁ (im₀ , nl₀)) = inj₂ (k₀ , e₀ , x₀ , un₀ , nl₀ , im₀ , inj₂ least , trans (Equivalence.from (c-inst (own-c x₀ un₀ nl₀) (own-c x un nl)) eq₀) im)
      at (inj₂ (_ , _ , _ , inj₁ q)) = inj₁ (trans (sym im) (Equivalence.from (c-home (own-c x un nl)) (trans (sym eq₀) q)))
      at (inj₂ (_ , _ , _ , inj₂ (k₁ , _ , x₁ , un₁ , _ , _ , lt , q))) = ⊥-elim (≺-irrefl {k₁} (≺-≼-≺ {k₁} {k₀} {k₁} lt (least x₁ un₁ q)))

  -- An elaborated source row lies in the source's instants: an own row's,
  -- or, past the end, in the end's, whose burst holds it; or in one a hot
  -- in scope emits in.
  SrcIn : Instant → Set
  SrcIn i = i ≡ instantOf p* ⊎ (Σ Pos λ j → Σ (Ev A) λ e → σc j e × Unpinned e × ¬ Rel.Late RS j × instantOf (Rel.φ RS j) ≡ i)
            ⊎ Σ Pos λ m → Heard ρι ρ* m × instantOf m ≡ i

  elab-in : ∀ {l e} → σe l e → SrcIn (instantOf l)
  elab-in {l} y with end-by (Tab* n ρι s ρ* (r* ⊕ [ ix 1 ])) l
  ... | inj₂ n′ with Corr.place (Rel.corr RS) y (λ {c} yc → ≺→≼ {l} {c} (n′ yc))
  ...   | inj₁ (inj₁ eq) = inj₁ (trans eq inst-q*)
  ...   | inj₁ (inj₂ (j , e , x , un , nl , _ , _ , eq)) = inj₂ (inj₁ (j , e , x , un , nl , eq))
  ...   | inj₂ h = inj₂ (inj₂ (l , Out.hears Rs h , refl))
  elab-in {l} y | inj₁ (c* , yc , le) with σ-end← yc
  ... | j , x , nl , refl = inj₂ (inj₁ (j , end , x , tt , nl , same (≼-split {c*} {l} le)))
    where
      same : c* ≺ l ⊎ c* ≡ l → instantOf c* ≡ instantOf l
      same (inj₂ eq) = cong instantOf eq
      same (inj₁ lt) with InvAt.quiet (tab-at n (elab ρι s) (lw* env) (admits-step (lw* env) (admits-step (lw* env) a*))) yc y lt
      ... | q , refl , qc = left-inst {q} {c*} {l} (Rel.pin-in* RS y) (≺→≼ {q} {c*} qc) lt

  ann-in : ∀ {l e} → σc* l e → SrcIn (instantOf l)
  ann-in y = at (Ann.ann-to n (elab ρι s) (lw* env) r* (admits-step (lw* env) a*) y)
    where
      R* : Pos
      R* = r* ⊕ [ ix 0 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ]

      dn : ∀ {l e₀} zs → σe l e₀ → SrcIn (instantOf (l ⊕ˡ zs))
      dn {l} zs y₀ = subst SrcIn (sym (inst-ˡ l zs)) (elab-in y₀)

      sbs : ∀ zs → SrcIn (instantOf (p* ⊕ˡ zs))
      sbs zs = inj₁ (inst-ˡ p* zs)

      at : ∀ {l e} → Ann.AnnRow n (elab ρι s) (lw* env) r* (admits-step (lw* env) a*) l e → SrcIn (instantOf l)
      at Ann.a-v₀          = sbs (ix 1 ∷ ix 0 ∷ ix 0 ∷ ix 0 ∷ [])
      at Ann.a-v₁          = sbs (ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 0 ∷ [])
      at Ann.a-cl          = sbs (ix 1 ∷ ix 0 ∷ last ∷ [])
      at (Ann.a-out y₀)    = dn [ sub R* ] y₀
      at (Ann.a-skp y₀)    = dn [ sub R* ] y₀
      at (Ann.a-pin y₀ _)  = dn [ sub R* ] y₀
      at (Ann.a-hnd y₀)    = dn (sub R* ∷ ix 0 ∷ []) y₀
      at (Ann.a-nil y₀)    = dn (sub R* ∷ ix 1 ∷ ix 0 ∷ []) y₀
      at (Ann.a-end y₀)    = dn (sub R* ∷ ix 1 ∷ last ∷ []) y₀
      at (Ann.a-brs y₀ _)   = dn [ ix 0 ] y₀
      at (Ann.a-ech y₀ _ _) = dn [ ix 0 ] y₀
      at (Ann.a-kep y₀ _ _) = dn [ ix 0 ] y₀

  -- An elaborated hot's row is its source's.
  hot-src* : ∀ {k e} → TR (proper σ*) k e → σc* k e
  hot-src* = proper⊆ (ends σ*) σ*

  -- A live row in a source row's instant: by that source row, or by the
  -- body's end before it.
  src-place : ∀ {l e m} → σc* l e → instantOf m ≡ instantOf l → Live (TR Q) m → Placed m ⊎ Heard ρι ρ* m
  src-place {l} {m = m} y ml lv with ann-in y
  ... | inj₁ eq = inj₁ (inj₁ (trans ml eq))
  ... | inj₂ (inj₂ (m₀ , h , eq)) = inj₂ (heard-in ρι ρ* m₀ m (trans eq (sym ml)) h)
  ... | inj₂ (inj₁ (j , e , x , un , nl , eq)) with T? (inside (p ⊕ [ ix 1 ]) j)
  ...   | yes i = inj₁ (inj₁ (trans ml (trans (sym eq) (trans (Equivalence.from (Corr.home (Rel.corr RS) x un nl) (inside-inst (p ⊕ [ ix 1 ]) j i)) inst-q*))))
  ...   | no ni with end-by Bp j
  ...     | inj₂ al₀ = inj₁ (placed {m = m} (echo-own x un nl al₀ (not-T ni)) (trans (cong instantOf (ct-φc-echo x)) (trans (inst-img j) (trans eq (sym ml)))))
  ...     | inj₁ (c , xc , cj) = inj₁ (placed {m = m} (end-row xc) (trans (cong instantOf (ct-φc-body xc)) (sw-inst-in {m} {Rel.φ Rb c} {φσ j} m-j (lv (ct-conn*← (Connecting.body (proj₂ (ct-end→ xc))))) c-j)))
    where
      m-j : instantOf m ≡ instantOf (φσ j)
      m-j = trans ml (trans (sym eq) (sym (inst-ˡ (Rel.φ RS j) (annZs (Tab n s ρ (p ⊕ [ ix 1 ])) p* j))))

      c-j : Rel.φ Rb c ≺ φσ j
      c-j = proj₁ (body-lvl xc x un nl) (end-ne x xc cj)

  c-place : ∀ {m e′} → TR Q m e′ → Live (TR Q) m → Placed m ⊎ Heard ρι ρ* m
  c-place {m} y lv with ct-conn*→ y
  ... | Connecting.burst {k} ya _    = src-place {l = k} ya (inst-⊕ k [ ix 0 ]) lv
  ... | Connecting.echo {k} ya _ _ _ = src-place {l = k} ya (inst-⊕ k [ ix 0 ]) lv
  ... | Connecting.kept {k} ya _ _ _ = src-place {l = k} ya (inst-⊕ k [ ix 0 ]) lv
  ... | Connecting.body by with Corr.place (Rel.corr Rb) by (λ yc → lv (ct-conn*← (Connecting.body yc)))
  ...   | inj₁ (inj₁ eq) = inj₁ (inj₁ (trans eq (inst-⊕ p* [ ix 0 ])))
  ...   | inj₁ (inj₂ (_ , _ , x , un , nl , (_ , y₀ , mm) , _ , eq)) = inj₁ (placed {m = m} (body-own x un nl y₀ mm) (trans (cong instantOf (ct-φc-body x)) eq))
  ...   | inj₂ h = heard (Out.hears Ob h)
    where
      -- Heard by the body: from the connect's own hot, a source row; from
      -- an older one, as the connect hears it.
      heard : Heard (ext ρι) ρ*′ m → Placed m ⊎ Heard ρι ρ* m
      heard (fzero , h₀ , e₀ , yh , eq) = src-place {l = h₀} (hot-src* yh) (sym eq) lv
      heard (fsuc i , r)                = inj₂ (i , r)

  ct-corr : Corr p p* φ′ Put′ Late′ (Heard ρι ρ*) (TR P) (TR Q)
  ct-corr = record
    { row→ = λ x un → c-row→ x un ; late-put = λ lt x → c-late-put lt x ; pin→ = λ x → c-pin→ x
    ; put-before = λ x pl x′ un′ nl lt → c-before x (inj₁ refl) pl (own-c x′ un′ nl) lt
    ; pin-before = λ x pl x′ un′ nl lt → c-before x (inj₂ (_ , refl)) pl (own-c x′ un′ nl) lt
    ; shown← = λ y sh → c-shown← y sh ; place = λ y lv → c-place y lv
    ; mono = λ x x′ un un′ nl nl′ → c-mono (own-c x un nl) (own-c x′ un′ nl′)
    ; inst = λ x x′ un un′ nl nl′ → c-inst (own-c x un nl) (own-c x′ un′ nl′)
    ; home = λ x un nl → c-home (own-c x un nl) }
