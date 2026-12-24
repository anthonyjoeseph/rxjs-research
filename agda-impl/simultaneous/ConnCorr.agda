{-# OPTIONS --guardedness #-}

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
open import Data.List using ([]; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence; _⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst; subst₂; sym)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import Tree using (Obs)
open import denotation.Position using (Pos; Instant; root; _≟ᵖ_; _≟ⁱ_; ix; sub; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; end; skip; pin; Unpinned; _≺_; _≼_; module Connecting)
open import denotation.Laws.Modulus using (≺-absurd; ≺-ext; ≺-≼-≺; ≼-≺-≺; ≺-irrefl; ≺-trans; ≼-refl; ≼-trans; ≼-or-≻; ≼-split; ≺→≼)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼; ⊑-trans; ⊑-snoc⁺; ⊑-inside; inside-⊑; InvAt)
import quickcheck.Tabled as Tb
open import simultaneous.Attribution using (Live; Shown; One)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.Readings using (instantOf)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (Rel; OkAt; Corr; nl-ev)
open import simultaneous.Horizon using (T-not; not-T)
open import simultaneous.TableKit using (TR; M; m-ss)
open import simultaneous.AnnRows using (module Ann)
open import simultaneous.TablePos using (Ren; Twin; Ahead; shownᵇ; _⊕ˡ_; ⊑-⊕ˡ; ⊑-cmp; apart-ext; ord-ext; ord-back; inst-ˡ; twin-sym; other)
open import simultaneous.TableRows using (part-≺)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.InsideInst using (inside-inst; sw-inst-in; left-inst)
open import simultaneous.TableDen using (Aligned; Admits; admits-step; tab-at)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (RestAt; Out; EnvR; maps; lw; lw*; Tab; Tab*; rel-pre)
open import simultaneous.TableHot using (annZs; module ConnEnv)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnPos using (if-t→; if-t←; end-by)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.ConnPast using (module ConnPas)
open import simultaneous.ConnStable using (module ConnStab)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab)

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

module ConnCor {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp)
  (Ob : Out n b (ConnEnv.ρ′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (ConnEnv.uρ′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (ext ρι)
            (ConnEnv.ρ*′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (ConnEnv.uρ*′ n s ρ uρ ρι ρ* uρ* env p p* a a*)
            (ConnEnv.Ψ′ n s ρ uρ ρι ρ* uρ* env p p* a a* Rs) Sp
            (ConnEnv.D′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (ConnEnv.D*′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]))
  (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open Conn n s b ρ uρ ρι ρ* uρ* env p p* a a* using (P; Q; Bp; module ConnTab)
  open ConnTab Rs Ob al lk
  open ConnFair n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk using (A0; A0*; ct-sib-fair)
  open ConnPas n s b ρ uρ ρι ρ* uρ* env p p* a a* Rs Ob al lk using (RB; RR; zs*; Fair₁; row₁; put₁; from-body; pin-past)
  open ConnStab n s b ρ uρ ρι ρ* uρ* env p p* a a* Rs Ob al lk using (r*; body-lvl; alive-put; nin-put; sib-free; img-⊑; burst→; pσ-row; kept-row; echo-un; echo-re)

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
  echo-body {N} x un nl bx un₀ nl₀ = RestAt.twin RB N (row₁ N (from-body N) x un nl tt [] []) (inj₁ (proj₂ (ct-apart-bs bx x))) bx un₀ nl₀

  put-body : ∀ {N j e l₀ k e₀} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Pσ N j l₀ → βc N k e₀ → Unpinned e₀ → ¬ Rel.Late Rb N k
           → Ahead (j ⊕ [ ix 0 ]) (l₀ ⊕ [ ix 0 ]) k (Rel.φ Rb N k)
  put-body {N} x ps bx un₀ nl₀ = RestAt.twin RB N (put₁ N (from-body N) ps tt [] []) (inj₁ (proj₂ (ct-apart-bs bx x))) bx un₀ nl₀

  -- Two source rows, one label down.
  src-ne : ∀ {N j j′ e e′} → σc N j e → σc N j′ e′ → j ≺ j′ → ¬ j ⊑ j′
  src-ne {j = j} x x′ lt = rel-pre RS x x′ (λ { refl → ≺-irrefl {j} lt })

  src-back : ∀ {N j j′ e e′} → σc N j e → σc N j′ e′ → (j ⊕ [ ix 0 ]) ≺ (j′ ⊕ [ ix 0 ]) → j ≺ j′
  src-back {j = j} {j′} x x′ lt with j ≟ᵖ j′
  ... | yes refl = ⊥-elim (≺-irrefl {j ⊕ [ ix 0 ]} lt)
  ... | no ne    = ord-back [ ix 0 ] [ ix 0 ] (rel-pre RS x x′ ne) (rel-pre RS x′ x (λ e → ne (sym e))) lt

  -- A position before a row's image, not over it: down both, before it.
  img-past : ∀ N {l j′} us → ¬ l ⊑ Rel.φ RS N j′ → l ≺ Rel.φ RS N j′ → (l ⊕ˡ us ⊕ [ ix 0 ]) ≺ (φσ N j′ ⊕ [ ix 0 ])
  img-past N {l} {j′} us na lt =
    ord-ext [ ix 0 ] [ ix 0 ] (apart-ext us zz na (λ u → ≺-irrefl {l} (≺-≼-≺ {l} {Rel.φ RS N j′} {l} lt (⊑-≼ u)))) (ord-ext us zz na lt)
    where zz = annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* j′

  img-mono : ∀ {N j j′ e e′} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Unpinned e → ¬ Rel.Late RS N j → σc N j′ e′ → Unpinned e′ → ¬ Rel.Late RS N j′ → j ≺ j′
           → (φσ N j ⊕ [ ix 0 ]) ≺ (φσ N j′ ⊕ [ ix 0 ])
  img-mono {N} {j} {j′} x un nl x′ un′ nl′ lt =
    img-past N {Rel.φ RS N j} {j′} (annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* j) (RestAt.apart RR N x x′ un un′ nl nl′ (λ { refl → ≺-irrefl {j} lt }))
      (Corr.mono (Rel.corr RS N) x x′ un un′ nl nl′ lt)

  -- THE IMAGES KEEP THE ORDER.
  c-mono : ∀ {N k k′ l l′} ⦃ _ : OkAt Sp N ⦄ → OwnC N k l → OwnC N k′ l′ → k ≺ k′ → l ≺ l′
  c-mono {N} (bodyC x un nl) (bodyC x′ un′ nl′) lt = Corr.mono (Rel.corr Rb N) x x′ un un′ nl nl′ lt
  c-mono (bodyC x un nl) (echoC x′ un′ nl′) lt = Equivalence.to (proj₁ (twin-sym (echo-body x′ un′ nl′ x un nl))) lt
  c-mono (echoC x un nl) (bodyC x′ un′ nl′) lt = Equivalence.to (proj₁ (echo-body x un nl x′ un′ nl′)) lt
  c-mono (echoC x un nl) (echoC x′ un′ nl′) lt = img-mono x un nl x′ un′ nl′ (src-back x x′ lt)

  -- An image's instant is the source's image's.
  inst-img : ∀ N j → instantOf (φσ N j ⊕ [ ix 0 ]) ≡ instantOf (Rel.φ RS N j)
  inst-img N j = trans (inst-⊕ (φσ N j) [ ix 0 ]) (inst-ˡ (Rel.φ RS N j) (annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* j))

  ⇔-by : ∀ {i i′ j j′ u u′ v v′ : Instant} → i ≡ u → i′ ≡ u′ → j ≡ v → j′ ≡ v′ → (u ≡ u′ ⇔ v ≡ v′) → (i ≡ i′ ⇔ j ≡ j′)
  ⇔-by refl refl refl refl e = e

  ⇔-sym : ∀ {i i′ j j′ : Instant} → (i ≡ i′ ⇔ j ≡ j′) → (j ≡ j′ ⇔ i ≡ i′)
  ⇔-sym e = mk⇔ (Equivalence.from e) (Equivalence.to e)

  ⇔-flip : ∀ {i i′ j j′ : Instant} → (i ≡ i′ ⇔ j ≡ j′) → (i′ ≡ i ⇔ j′ ≡ j)
  ⇔-flip e = mk⇔ (λ q → sym (Equivalence.to e (sym q))) (λ q → sym (Equivalence.from e (sym q)))

  -- AND THE INSTANTS.
  c-inst : ∀ {N k k′ l l′} ⦃ _ : OkAt Sp N ⦄ → OwnC N k l → OwnC N k′ l′ → (instantOf l ≡ instantOf l′ ⇔ instantOf k ≡ instantOf k′)
  c-inst {N} (bodyC x un nl) (bodyC x′ un′ nl′) = Corr.inst (Rel.corr Rb N) x x′ un un′ nl nl′
  c-inst (bodyC x un nl) (echoC x′ un′ nl′) = ⇔-sym (proj₁ (proj₂ (twin-sym (echo-body x′ un′ nl′ x un nl))))
  c-inst (echoC x un nl) (bodyC x′ un′ nl′) = ⇔-sym (proj₁ (proj₂ (echo-body x un nl x′ un′ nl′)))
  c-inst {N} (echoC {j} x un nl) (echoC {j′} x′ un′ nl′) =
    ⇔-by (inst-img N j) (inst-img N j′) (inst-⊕ j [ ix 0 ]) (inst-⊕ j′ [ ix 0 ]) (Corr.inst (Rel.corr RS N) x x′ un un′ nl nl′)

  inst-p : ∀ i → instantOf (p ⊕ [ ix i ]) ≡ instantOf p
  inst-p i = inst-⊕ p [ ix i ]

  inst-q* : instantOf (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) ≡ instantOf p*
  inst-q* = trans (inst-⊕ (p* ⊕ [ ix 1 ]) [ ix 1 ]) (inst-⊕ p* [ ix 1 ])

  c-home : ∀ {N k l} ⦃ _ : OkAt Sp N ⦄ → OwnC N k l → (instantOf l ≡ instantOf p* ⇔ instantOf k ≡ instantOf p)
  c-home {N} (bodyC x un nl)     = ⇔-by refl (sym (inst-⊕ p* [ ix 0 ])) refl (sym (inst-p 0)) (Corr.home (Rel.corr Rb N) x un nl)
  c-home {N} (echoC {j} x un nl) = ⇔-by (inst-img N j) (sym inst-q*) (inst-⊕ j [ ix 0 ]) (sym (inst-p 1)) (Corr.home (Rel.corr RS N) x un nl)

  ----------------------------------------------------------------------
  -- Placements before later images

  no-skip : ∀ {N j q} ⦃ _ : OkAt Sp N ⦄ → σc N j (pin q) → ¬ Rel.Late RS N j
  no-skip {N} x lt with Corr.late-put (Rel.corr RS N) lt x
  ... | () , _

  -- A source row put before a later row's image, one label down each.
  pσ-before : ∀ {N j l₀ j′ e′} ⦃ _ : OkAt Sp N ⦄ → Pσ N j l₀ → σc N j′ e′ → Unpinned e′ → ¬ Rel.Late RS N j′ → j ≺ j′
            → (l₀ ⊕ [ ix 0 ]) ≼ (φσ N j′ ⊕ [ ix 0 ])
  pσ-before {N} {j} {j′ = j′} (inj₁ (refl , (_ , x , un , nl))) x′ un′ nl′ lt =
    ≺→≼ {φσ N j ⊕ [ ix 0 ]} {φσ N j′ ⊕ [ ix 0 ]} (img-mono x un nl x′ un′ nl′ lt)
  pσ-before {N} {j} {j′ = j′} (inj₂ (inj₁ (x , _ , l , (pl , _) , _ , refl))) x′ un′ nl′ lt with RestAt.put-apart RR N x pl x′ un′ nl′ lt
  ... | inj₁ na = ≺→≼ {l ⊕ˡ zs* N l ⊕ [ ix 0 ]} {φσ N j′ ⊕ [ ix 0 ]} (img-past N {l} {j′} (zs* N l) na (strict (≼-split {l} {Rel.φ RS N j′} (Corr.put-before (Rel.corr RS N) x pl x′ un′ nl′ lt))))
    where
      strict : l ≺ Rel.φ RS N j′ ⊎ l ≡ Rel.φ RS N j′ → l ≺ Rel.φ RS N j′
      strict (inj₁ h)  = h
      strict (inj₂ eq) = ⊥-elim (na (subst (l ⊑_) eq (⊑-refl l)))
  ... | inj₂ refl with Corr.row→ (Rel.corr RS N) x′ un′
  ...   | inj₂ (_ , lt′ , _)       = ⊥-elim (nl′ lt′)
  ...   | inj₁ ((_ , y′ , m) , _) =
    subst (λ zs → (l ⊕ˡ zs* N l ⊕ [ ix 0 ]) ≼ (l ⊕ˡ zs ⊕ [ ix 0 ])) (sym (annZs-img x′ y′ un′ m)) (≼-refl {l ⊕ˡ zs* N l ⊕ [ ix 0 ]})
  pσ-before {N} {j} {j′ = j′} (inj₂ (inj₂ (_ , x , l , _ , pl , _ , refl))) x′ un′ nl′ lt with RestAt.put-apart RR N x pl x′ un′ nl′ lt
  ... | inj₁ na = ≺→≼ {l ⊕ [ ix 0 ] ⊕ [ ix 0 ]} {φσ N j′ ⊕ [ ix 0 ]} (img-past N {l} {j′} [ ix 0 ] na (strict (≼-split {l} {Rel.φ RS N j′} (Corr.pin-before (Rel.corr RS N) x pl x′ un′ nl′ lt))))
    where
      strict : l ≺ Rel.φ RS N j′ ⊎ l ≡ Rel.φ RS N j′ → l ≺ Rel.φ RS N j′
      strict (inj₁ h)  = h
      strict (inj₂ eq) = ⊥-elim (na (subst (l ⊑_) eq (⊑-refl l)))
  ... | inj₂ refl = ≺→≼ {l ⊕ [ ix 0 ] ⊕ [ ix 0 ]} {φσ N j′ ⊕ [ ix 0 ]}
                      (≺-trans {l ⊕ [ ix 0 ] ⊕ [ ix 0 ]} {φσ N j′} {φσ N j′ ⊕ [ ix 0 ]} (part-≺ l [ ix 0 ] _ refl) (≺-ext (φσ N j′) []))

  -- EVERY CONNECT ROW NOT IMAGED IS PUT NO LATER THAN ANY LATER IMAGE.
  Mute : ∀ {X : Set} → Ev X → Set
  Mute e = e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r

  c-before : ∀ {N k e l k′ l′} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → Mute e → Put′ N k l → OwnC N k′ l′ → k ≺ k′ → l ≼ l′
  c-before {N} {l = l} x mu pu o lt with ct-conn→ x
  ... | Connecting.body bx = at mu o lt
    where
      pb = proj₁ (if-t→ (body-true bx) pu)

      at : ∀ {k′ l′} → Mute _ → OwnC N k′ l′ → _ ≺ k′ → l ≼ l′
      at (inj₁ refl)       (bodyC x′ un′ nl′) lt = Corr.put-before (Rel.corr Rb N) bx pb x′ un′ nl′ lt
      at (inj₂ (_ , refl)) (bodyC x′ un′ nl′) lt = Corr.pin-before (Rel.corr Rb N) bx pb x′ un′ nl′ lt
      at _ (echoC {j′} x′ un′ nl′) lt = ≺→≼ {l} {φσ N j′ ⊕ [ ix 0 ]}
        (Equivalence.to (proj₁ (RestAt.put-ahead RB N (row₁ N (from-body N) x′ un′ nl′ tt [] []) (inj₁ (proj₂ (ct-apart-bs bx x′))) bx pb)) lt)
  ... | Connecting.burst sx _     = src sx (echo-un sx pu) o lt
    where
      src : ∀ {j e₀ k′ l′} → σc N j e₀ → (Σ Pos λ l₀ → Pσ N j l₀ × l ≡ l₀ ⊕ [ ix 0 ]) → OwnC N k′ l′ → (j ⊕ [ ix 0 ]) ≺ k′ → l ≼ l′
      src {l′ = l′} sx (l₀ , ps , refl) (bodyC x′ un′ nl′) lt = ≺→≼ {l₀ ⊕ [ ix 0 ]} {l′} (Equivalence.to (proj₁ (put-body sx ps x′ un′ nl′)) lt)
      src sx (_ , ps , refl) (echoC x′ un′ nl′) lt = pσ-before ps x′ un′ nl′ (src-back sx x′ lt)
  ... | Connecting.echo sx _ _ _  = src sx (echo-un sx pu) o lt
    where
      src : ∀ {j e₀ k′ l′} → σc N j e₀ → (Σ Pos λ l₀ → Pσ N j l₀ × l ≡ l₀ ⊕ [ ix 0 ]) → OwnC N k′ l′ → (j ⊕ [ ix 0 ]) ≺ k′ → l ≼ l′
      src {l′ = l′} sx (l₀ , ps , refl) (bodyC x′ un′ nl′) lt = ≺→≼ {l₀ ⊕ [ ix 0 ]} {l′} (Equivalence.to (proj₁ (put-body sx ps x′ un′ nl′)) lt)
      src sx (_ , ps , refl) (echoC x′ un′ nl′) lt = pσ-before ps x′ un′ nl′ (src-back sx x′ lt)
  ... | Connecting.kept sx _ _ _  = src sx (echo-un sx pu) o lt
    where
      src : ∀ {j e₀ k′ l′} → σc N j e₀ → (Σ Pos λ l₀ → Pσ N j l₀ × l ≡ l₀ ⊕ [ ix 0 ]) → OwnC N k′ l′ → (j ⊕ [ ix 0 ]) ≺ k′ → l ≼ l′
      src {l′ = l′} sx (l₀ , ps , refl) (bodyC x′ un′ nl′) lt = ≺→≼ {l₀ ⊕ [ ix 0 ]} {l′} (Equivalence.to (proj₁ (put-body sx ps x′ un′ nl′)) lt)
      src sx (_ , ps , refl) (echoC x′ un′ nl′) lt = pσ-before ps x′ un′ nl′ (src-back sx x′ lt)

  ----------------------------------------------------------------------
  -- Each own row on its image

  Imaged Row : ℕ → Pos → Ev B → Set
  Imaged N k e = Σ (Ev (IE B)) λ e′ → TR (Q N) (φ′ N k) e′ × M e e′
  Row N k e    = TR (P N) k e × Unpinned e × ¬ Late′ N k × Imaged N k e

  body-own : ∀ {N k e e′} → βc N k e → Unpinned e → ¬ Rel.Late Rb N k → βc* N (Rel.φ Rb N k) e′ → M e e′ → Row N k e
  body-own {N} x un nl y m = ct-conn← (Connecting.body x) , un , (λ l → nl (if-t→ (body-true x) l))
                           , (_ , subst (λ z → TR (Q N) z _) (sym (ct-φc-body x)) (ct-conn*← (Connecting.body y)) , m)

  -- Not in the burst, nor is anything under it.
  nin-ext : ∀ {l} zs → r* ≺ l → ¬ T (inside r* l) → ¬ T (inside r* (l ⊕ˡ zs))
  nin-ext {l} zs lt ni i with ⊑-cmp {r*} {l} {l ⊕ˡ zs} (inside-⊑ r* (l ⊕ˡ zs) i) (⊑-⊕ˡ l zs)
  ... | inj₁ u = ni (⊑-inside {r*} {l} u)
  ... | inj₂ u = ≺-irrefl {r*} (≺-≼-≺ {r*} {l} {r*} lt (⊑-≼ u))

  past-r* : ∀ {l} → (r* ⊕ [ ix 1 ]) ≼ l → r* ≺ l
  past-r* {l} le = ≺-≼-≺ {r*} {r* ⊕ [ ix 1 ]} {l} (≺-ext r* []) le

  nin-img : ∀ {N j e} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Unpinned e → ¬ Rel.Late RS N j → T (not (inside (p ⊕ [ ix 1 ]) j)) → ¬ T (inside r* (φσ N j))
  nin-img {N} {j} x un nl nins = nin-ext {Rel.φ RS N j} (annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* j) (past-r* (Rel.after-φ RS x un nl))
    (λ i → T-not nins (home-by p* p (twin-swap (tw 0 (λ ()))) (twin-swap (tw 2 (λ ()))) i))
    where
      tw : ∀ i → ¬ i ≡ 1 → Twin (p ⊕ [ ix i ]) (p* ⊕ [ ix i ]) j (Rel.φ RS N j)
      tw i ne = RestAt.twin RR N (ct-sib-fair N ne) (sib-free N) x un nl

  echo-own : ∀ {N j e} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Unpinned e → ¬ Rel.Late RS N j → CB.Al N j → T (not (inside (p ⊕ [ ix 1 ]) j)) → Row N (j ⊕ [ ix 0 ]) skip
  echo-own {N} {j} x un nl al₀ nins with φσ-row x un nl
  ... | (_ , y , uy) = ct-conn← (Connecting.echo x al₀ un nins) , tt , (λ l → nl (proj₁ (ct-late-echo→ x l)))
    , (skip , subst (λ z → TR (Q N) z skip) (sym (ct-φc-echo x))
                (ct-conn*← (Connecting.echo y (proj₁ (alive-put {l = φσ N j} x un (inj₁ (refl , (_ , x , un , nl)))) al₀) uy (not-T (nin-img x un nl nins)))) , m-ss)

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
  late-put-on {N} {j} x lt al₀ nins ((l , e* , y , pl) , hm) with ann-row y (λ yc → σ-put-before x pl yc)
  ... | (_ , ya , uy) = (l₀ ⊕ [ ix 0 ] , skip , ct-conn*← (Connecting.echo ya (proj₁ (alive-put x tt ps) al₀) uy (not-T nin₀)) , echo-re x (ct-conn← (Connecting.echo x al₀ tt nins)) ps)
      , homed-src x hm (λ {c} xc cj → ⊥-elim (≺-absurd {c} {j} cj (al₀ xc)))
    where
      l₀ = l ⊕ˡ zs* N l

      ps : Pσ N j l₀
      ps = inj₂ (inj₁ (x , lt , l , (pl , e* , y) , (λ z → subst (λ w → ¬ T (shownᵇ w)) (Rel.func RS x z) (λ ())) , refl))

      nin₀ : ¬ T (inside r* l₀)
      nin₀ = nin-ext {l} (zs* N l) (past-r* (Rel.after* RS y)) (nin-put x pl nins)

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
  ... | inj₂ (refl , lt , ((l , e* , y , pl) , _)) =
    l ⊕ˡ zs* N l , inj₂ (inj₁ (x , lt , l , (pl , e* , y) , (λ z → subst (λ w → ¬ T (shownᵇ w)) (Rel.func RS x z) (λ ())) , refl))
  src-put {e = out _} x | inj₂ pd = ⊥-elim (pd tt)
  src-put {e = skip}  x | inj₂ pd = ⊥-elim (pd tt)
  src-put {e = end}   x | inj₂ pd = ⊥-elim (pd tt)
  src-put {N} {e = pin _} x | inj₂ _ with Corr.pin→ (Rel.corr RS N) x
  ... | (l , q* , y , pl , _) , _ = l ⊕ [ ix 0 ] , inj₂ (inj₂ (_ , x , l , q* , pl , y , refl))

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
  ... | l₀ , ps = (l₀ ⊕ [ ix 0 ] , p* , ct-conn*← (Connecting.burst (proj₂ (pσ-row sx ps)) (burst→ sx ps ins)) , echo-re sx x ps , vals)
      , inj₁ (trans (inst-⊕ j [ ix 0 ]) (in-burst {j} ins))
    where
      vals : ∀ {k₀ v} → TR (P N) k₀ (out v) → φ′ N k₀ ≺ p* → k₀ ≺ p
      vals {k₀} x₀ lt = let (b₀ , nl₀) = val-own x₀ in
        ⊥-elim (≺-irrefl {φ′ N k₀} (≺-≼-≺ {φ′ N k₀} {p*} {φ′ N k₀} lt (ct-after-φ x₀ tt (λ l → nl₀ (if-t→ (body-true b₀) l)))))
  c-pin→ {N} {k} {q} x | Connecting.kept {j} sx al₀ nins ins with Corr.pin→ (Rel.corr RS N) sx
  ... | (l , q* , y , pl , _) , hm = (l ⊕ [ ix 0 ] ⊕ [ ix 0 ] , q* , kept-row sx al₀ nins pl y , echo-re sx x (inj₂ (inj₂ (q , sx , l , q* , pl , y , refl))) , vals)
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
  -- or, past the end, in the end's, whose burst holds it.
  SrcIn : ℕ → Instant → Set
  SrcIn N i = i ≡ instantOf p* ⊎ Σ Pos λ j → Σ (Ev A) λ e → σc N j e × Unpinned e × ¬ Rel.Late RS N j × instantOf (Rel.φ RS N j) ≡ i

  elab-in : ∀ {N l e} ⦃ _ : OkAt Sp N ⦄ → σe N l e → SrcIn N (instantOf l)
  elab-in {N} {l} y with end-by (Tab* n ρι s ρ* (r* ⊕ [ ix 1 ]) N) l
  ... | inj₂ n′ with Corr.place (Rel.corr RS N) y (λ {c} yc → ≺→≼ {l} {c} (n′ yc))
  ...   | inj₁ eq = inj₁ (trans eq inst-q*)
  ...   | inj₂ (j , e , x , un , nl , _ , _ , eq) = inj₂ (j , e , x , un , nl , eq)
  elab-in {N} {l} y | inj₁ (c* , yc , le) with σ-end← yc
  ... | j , x , nl , refl = inj₂ (j , end , x , tt , nl , same (≼-split {c*} {l} le))
    where
      same : c* ≺ l ⊎ c* ≡ l → instantOf c* ≡ instantOf l
      same (inj₂ eq) = cong instantOf eq
      same (inj₁ lt) with InvAt.quiet (tab-at n (elab ρι s) uρ* (lw* env) (admits-step (lw* env) (admits-step (lw* env) a*)) N) yc y lt
      ... | q , refl , qc = left-inst {q} {c*} {l} (Rel.pin-in* RS y) (≺→≼ {q} {c*} qc) lt

  ann-in : ∀ {N l e} ⦃ _ : OkAt Sp N ⦄ → σc* N l e → SrcIn N (instantOf l)
  ann-in {N} y = at (Ann.ann-to n (elab ρι s) uρ* (lw* env) r* (admits-step (lw* env) a*) N y)
    where
      R* : Pos
      R* = r* ⊕ [ ix 0 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ]

      dn : ∀ {l e₀} zs → σe N l e₀ → SrcIn N (instantOf (l ⊕ˡ zs))
      dn {l} zs y₀ = subst (SrcIn N) (sym (inst-ˡ l zs)) (elab-in y₀)

      sbs : ∀ zs → SrcIn N (instantOf (p* ⊕ˡ zs))
      sbs zs = inj₁ (inst-ˡ p* zs)

      at : ∀ {l e} → Ann.AnnRow n (elab ρι s) uρ* (lw* env) r* (admits-step (lw* env) a*) N l e → SrcIn N (instantOf l)
      at Ann.a-v₀          = sbs (ix 1 ∷ ix 0 ∷ ix 0 ∷ ix 0 ∷ [])
      at Ann.a-v₁          = sbs (ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 0 ∷ [])
      at Ann.a-cl          = sbs (ix 1 ∷ ix 0 ∷ last ∷ [])
        where open import denotation.Position using (last)
      at (Ann.a-out y₀)    = dn [ sub R* ] y₀
      at (Ann.a-skp y₀)    = dn [ sub R* ] y₀
      at (Ann.a-pin y₀ _)  = dn [ sub R* ] y₀
      at (Ann.a-hnd y₀)    = dn (sub R* ∷ ix 0 ∷ []) y₀
      at (Ann.a-nil y₀)    = dn (sub R* ∷ ix 1 ∷ ix 0 ∷ []) y₀
      at (Ann.a-end y₀)    = dn (sub R* ∷ ix 1 ∷ last ∷ []) y₀
        where open import denotation.Position using (last)
      at (Ann.a-brs y₀ _)   = dn [ ix 0 ] y₀
      at (Ann.a-ech y₀ _ _) = dn [ ix 0 ] y₀
      at (Ann.a-kep y₀ _ _) = dn [ ix 0 ] y₀

  -- A source row's echo, live: by its source row, or by the body's end
  -- before that.
  src-place : ∀ {N l e m} ⦃ _ : OkAt Sp N ⦄ → σc* N l e → m ≡ l ⊕ [ ix 0 ] → Live (TR (Q N)) m → Placed N m
  src-place {N} {l} {m = m} y refl lv with ann-in y
  ... | inj₁ eq = inj₁ (trans (inst-⊕ l [ ix 0 ]) eq)
  ... | inj₂ (j , e , x , un , nl , eq) with T? (inside (p ⊕ [ ix 1 ]) j)
  ...   | yes i = inj₁ (trans (inst-⊕ l [ ix 0 ]) (trans (sym eq) (trans (Equivalence.from (Corr.home (Rel.corr RS N) x un nl) (inside-inst (p ⊕ [ ix 1 ]) j i)) inst-q*)))
  ...   | no ni with end-by (Bp N) j
  ...     | inj₂ al₀ = placed (echo-own x un nl al₀ (not-T ni)) (trans (cong instantOf (ct-φc-echo x)) (trans (inst-img N j) (trans eq (sym (inst-⊕ l [ ix 0 ])))))
  ...     | inj₁ (c , xc , cj) = placed (end-row xc) (trans (cong instantOf (ct-φc-body xc)) (sw-inst-in {m} {Rel.φ Rb N c} {φσ N j} m-j (lv (ct-conn*← (Connecting.body (proj₂ (ct-end→ xc))))) c-j))
    where
      m-j : instantOf m ≡ instantOf (φσ N j)
      m-j = trans (inst-⊕ l [ ix 0 ]) (trans (sym eq) (sym (inst-ˡ (Rel.φ RS N j) (annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* j))))

      c-j : Rel.φ Rb N c ≺ φσ N j
      c-j = proj₁ (body-lvl xc x un nl) (end-ne x xc cj)

  c-place : ∀ {N m e′} ⦃ _ : OkAt Sp N ⦄ → TR (Q N) m e′ → Live (TR (Q N)) m → Placed N m
  c-place {N} y lv with ct-conn*→ y
  ... | Connecting.burst ya _    = src-place ya refl lv
  ... | Connecting.echo ya _ _ _ = src-place ya refl lv
  ... | Connecting.kept ya _ _ _ = src-place ya refl lv
  ... | Connecting.body by with Corr.place (Rel.corr Rb N) by (λ yc → lv (ct-conn*← (Connecting.body yc)))
  ...   | inj₁ eq = inj₁ (trans eq (inst-⊕ p* [ ix 0 ]))
  ...   | inj₂ (_ , _ , x , un , nl , (_ , y₀ , m) , _ , eq) = placed (body-own x un nl y₀ m) (trans (cong instantOf (ct-φc-body x)) eq)

  ct-corr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p p* (φ′ N) (Put′ N) (Late′ N) (TR (P N)) (TR (Q N))
  ct-corr N = record
    { row→ = λ x un → c-row→ x un ; late-put = λ lt x → c-late-put lt x ; pin→ = λ x → c-pin→ x
    ; put-before = λ x pl x′ un′ nl lt → c-before x (inj₁ refl) pl (own-c x′ un′ nl) lt
    ; pin-before = λ x pl x′ un′ nl lt → c-before x (inj₂ (_ , refl)) pl (own-c x′ un′ nl) lt
    ; shown← = λ y sh → c-shown← y sh ; place = λ y lv → c-place y lv
    ; mono = λ x x′ un un′ nl nl′ → c-mono (own-c x un nl) (own-c x′ un′ nl′)
    ; inst = λ x x′ un un′ nl nl′ → c-inst (own-c x un nl) (own-c x′ un′ nl′)
    ; home = λ x un nl → c-home (own-c x un nl) }
