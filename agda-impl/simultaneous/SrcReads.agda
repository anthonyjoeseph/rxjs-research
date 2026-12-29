{-# OPTIONS --safe --guardedness #-}

-- THE CONNECT'S SOURCE'S HOT, READ FROM A SEATED SUBSCRIPTION IN THE
-- BODY'S SCOPE: two of its live rows are ordered as the source's record
-- orders them, and a put row against a live one so; and each row one
-- label down clears every lane in scope, an old hot's as the source's
-- row does, seen from the body, and the source's own as another row of
-- it.  So the reader's rows and puts clear them, and it seats what
-- subscribes under one.
module simultaneous.SrcReads where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.EmissionSet using (end; _≺_; _≼_)
open import denotation.Events using (Timeline)
open import denotation.Laws.Modulus using (≺-ext; ≺-irrefl)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-snoc; ⊕-identityʳ)
open import denotation.Position using (Pos; Label; root; ix; sub; _⊕_)
open import quickcheck.Tabled using (Table; proper)
open import simultaneous.ConnFair using (module ConnFair)
open import quickcheck.Tabled.Exact.Base using (sound)
open import simultaneous.Cut using (hot-ex)
open import simultaneous.HotOff using (Lies; gone; laned; lies)
open import simultaneous.HotReads using (InLane; fair-clears; module Reading)
open import simultaneous.PosDown using (Aside; as-ah; as-ext; lane-or-over)
open import simultaneous.TableCorr using (module Rel)
open import simultaneous.TableDen using (Admits; admits-step; row-free)
open import simultaneous.TableEnv using (EnvR; Out; RestAt; lw; lw*; maps; rel-twin)
open import simultaneous.TableFair using (Clears; Fair; Fresh; Hid; LinkedOn; Live; Seated; clear; clears-lead; fair-lanes; held; mkClears; mkFresh; mkLanes; over; puts; under)
open import simultaneous.TableHot using (annZs; module ConnEnv)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Linked; Order; Ren; Tab*; Twin; _⊕ˡ_; ⊑-⊕ˡ; ⊕ˡ-++; asPut; asRow; lt-up; twin-ext; ψ; ≺-ˡ)

module SrcReads {Γ A} n (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  (Rs : ConnEnv.Src n s ρ ρι ρ* env p p* a a*) (lk₀ : LinkedOn (maps env) ρ p p*)
 where

  open ConnEnv n s ρ ρι ρ* env p p* a a*
  open ConnFair n s ρ ρι ρ* env p p* a a* Rs lk₀ using (LiveS; RS; ct-body-src-good; own-aside; ψσ) renaming (zs to sz)

  private
    R₀ = Out.rel Rs
    FA = RestAt.fair-apart RS ct-body-src-good

    Hidden : Pos → Pos → Set
    Hidden = Hid (proper σ) (srcMap Rs)

  -- No source row is an older hot's.
  old-row : ∀ {X} (j : X ∈ Γ) {h e k e′} → TR (proper σ) h e → TR (lookup ρ j) k e′ → ¬ h ≡ k
  old-row j {h} r r′ refl = row-free n s (lw env) (admits-step (lw env) a) (src-row r) j r′ (⊑-refl h)

  -- Its hot stops at its end.
  src-last : ∀ {h e c} → TR (proper σ) h e → TR (proper σ) c end → h ≼ c
  src-last r c = proj₂ (sound (hot-ex n s ρ p) r) (proj₁ (sound (hot-ex n s ρ p) c))

  -- TR of one table, the one over the other, are one.
  same-row : ∀ {h k e e′} → TR (proper σ) h e → TR (proper σ) k e′ → h ⊑ k → h ≡ k
  same-row {h} r r′ ([] , e)       = sym (trans e (⊕-identityʳ h))
  same-row r r′ (_ ∷ _ , refl)     = ⊥-elim (Rel.flat R₀ (src-row r) (src-row r′))

  same-lane : ∀ {h k e e′} x zs {v ys} → TR (proper σ) h e → TR (proper σ) k e′ → h ⊕ˡ (x ∷ zs) ≡ k ⊕ˡ (sub v ∷ ys) → h ≡ k
  same-lane {h} {k} x zs {v} {ys} r r′ e with lane-or-over h (x ∷ zs) {k} {v} {ys} e
  ... | inj₁ (ys′ , e′) = sym (same-row r′ r (subst (k ⊑_) (sym e′) (⊑-⊕ˡ k (sub v ∷ ys′))))
  ... | inj₂ le         = same-row r r′ le

  own-lane : ∀ {h k e e′} → TR (proper σ) h e → TR (proper σ) k e′ → ∀ {x ys} → ¬ h ≡ k ⊕ˡ (sub x ∷ ys)
  own-lane {h} {k} r r′ {x} {ys} e =
    ≺-irrefl {h} (subst (h ≺_) (sym (trans e (cong (_⊕ˡ (sub x ∷ ys)) (same-row r′ r (subst (k ⊑_) (sym e) (⊑-⊕ˡ k (sub x ∷ ys))))))) (≺-ˡ h (sub x) ys))

  pair-rows : ∀ {h k} → LiveS h → LiveS k → ¬ h ≡ k → Twin h (ψσ h) k (ψσ k)
  pair-rows {h} {k} (_ , r , un , nl) (_ , r′ , un′ , nl′) ne =
    twin-ext {h} {Rel.φ R₀ h} {k} {Rel.φ R₀ k} [] (sz h) [] (sz k) (rel-twin RS (src-row r) (src-row r′) un un′ nl nl′ ne)

  pair-puts : ∀ {h m k} → Hidden h m → LiveS k → Aside h m k (ψσ k)
  pair-puts {h} {m} {k} hd (_ , r , un , nl) = as-ext {h} {m} {k} {Rel.φ R₀ k} [] [] [] (sz k) (own-aside (src-row r) un nl hd)

  -- A live row, any walk down, clears every lane but its own.
  row-clears : ∀ {h} v v* zs zs* → LiveS h → Clears (Ψ′ Rs) ρ′ asRow (h ⊕ˡ (sub v ∷ zs)) (ψσ h ⊕ˡ (sub v* ∷ zs*))
  row-clears {h} v v* zs zs* lv@(_ , r , un , nl) = mkClears pt cl
    where
      old : Clears (maps env) ρ asRow (h ⊕ˡ (sub v ∷ zs)) (ψσ h ⊕ˡ (sub v* ∷ zs*))
      old = subst (Clears (maps env) ρ asRow (h ⊕ˡ (sub v ∷ zs))) (⊕ˡ-++ (Rel.φ R₀ h) (sz h) (sub v* ∷ zs*))
              (fair-clears (proj₁ FA (sub v ∷ zs) (sz h L.++ (sub v* ∷ zs*)) (src-row r) un nl _))

      pt : asRow ≡ asRow → ∀ {X} (i : X ∈ A ∷ Γ) {k m} → Hid (lookup ρ′ i) (Ψ′ Rs i) k m → Aside k m (h ⊕ˡ (sub v ∷ zs)) (ψσ h ⊕ˡ (sub v* ∷ zs*))
      pt _ (here refl) {k} {m} hd = as-ext {k} {m} {h} {ψσ h} [] [] (sub v ∷ zs) (sub v* ∷ zs*) (pair-puts hd lv)
      pt e (there i)              = puts old e i

      cl : ∀ {X} (i : X ∈ A ∷ Γ) {k} → Live (Ψ′ Rs) ρ′ i k → (∀ x ys → ¬ h ⊕ˡ (sub v ∷ zs) ≡ k ⊕ˡ (sub x ∷ ys))
         → ∀ x x* → Order asRow (h ⊕ˡ (sub v ∷ zs)) (ψσ h ⊕ˡ (sub v* ∷ zs*)) (k ⊕ [ sub x ]) (_ ⊕ [ sub x* ])
      cl (here refl) {k} lk nl′ x x* =
        twin-ext {h} {ψσ h} {k} {ψσ k} (sub v ∷ zs) (sub v* ∷ zs*) [ sub x ] [ sub x* ] (pair-rows lv lk (λ { refl → nl′ v zs refl }))
      cl (there i) = clear old i

  -- And a put one.
  put-clears : ∀ {h m} v v* zs zs* → Hidden h m → Clears (Ψ′ Rs) ρ′ asPut (h ⊕ˡ (sub v ∷ zs)) (m ⊕ˡ (sub v* ∷ zs*)) × Fresh (Ψ′ Rs) ρ′ (h ⊕ [ sub v ])
  put-clears {h} {m} v v* zs zs* hd@((_ , r) , nw , (l , (pl , _) , _ , refl)) = mkClears (λ ()) cl , mkFresh fr
    where
      as : List Label
      as = annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) p* l

      part : ∀ ys ys* → Fair (maps env) ρ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]) asPut (h ⊕ˡ ys) (l ⊕ˡ ys*)
      part ys ys* = proj₂ FA ys ys* (src-row r) pl _

      cl : ∀ {X} (i : X ∈ A ∷ Γ) {k} → Live (Ψ′ Rs) ρ′ i k → (∀ x ys → ¬ h ⊕ˡ (sub v ∷ zs) ≡ k ⊕ˡ (sub x ∷ ys))
         → ∀ x x* → Order asPut (h ⊕ˡ (sub v ∷ zs)) (m ⊕ˡ (sub v* ∷ zs*)) (k ⊕ [ sub x ]) (_ ⊕ [ sub x* ])
      cl (here refl) {k} lk _ x x* =
        as-ah (as-ext {h} {m} {k} {ψσ k} (sub v ∷ zs) (sub v* ∷ zs*) [ sub x ] [ sub x* ] (pair-puts hd lk))
      cl (there i) = clear (subst (Clears (maps env) ρ asPut (h ⊕ˡ (sub v ∷ zs))) (⊕ˡ-++ l as (sub v* ∷ zs*)) (fair-clears (part (sub v ∷ zs) (as L.++ (sub v* ∷ zs*))))) i

      fr : ∀ {X} (i : X ∈ A ∷ Γ) {k} → Live (Ψ′ Rs) ρ′ i k → ¬ (h ⊕ [ sub v ]) ⊑ k
      fr i {k} lk le = go i lk (⊑-trans {h} {h ⊕ [ sub v ]} {k} ([ sub v ] , refl) le)
        where
          go : ∀ {X} (i : X ∈ A ∷ Γ) → Live (Ψ′ Rs) ρ′ i k → ¬ h ⊑ k
          go (here refl) (_ , r′ , _) hk = lt-up {h} {h ⊕ [ sub v ]} (≺-ext h []) (subst ((h ⊕ [ sub v ]) ⊑_) (sym (same-row r r′ hk)) le)
          go (there i)   (_ , r′ , _) hk = row-free n s (lw env) (admits-step (lw env) a) (src-row r) i r′ hk

  -- WHERE A ROW LIES: in no other row's lane of this hot, and in an old
  -- hot's as the source's record has it, seen from the body.
  live-lies : ∀ {h} → LiveS h → Lies (Ψ′ Rs) ρ′ h (ψσ h)
  live-lies {h} (_ , r , un , nl) = lies it (mkLanes wi)
    where
      it : ∀ {X} (i : X ∈ A ∷ Γ) → Live (Ψ′ Rs) ρ′ i h → ψσ h ≡ ψ (Ψ′ Rs i) h
      it (here refl) _            = refl
      it (there i)   (_ , r′ , _) = ⊥-elim (row-free n s (lw env) (admits-step (lw env) a) (src-row r) i r′ (⊑-refl h))

      wi : ∀ {X} (i : X ∈ A ∷ Γ) {k x ys} → Live (Ψ′ Rs) ρ′ i k → h ≡ k ⊕ˡ (sub x ∷ ys) → Σ Pos λ x* → Σ (List Label) λ ys* → ψσ h ≡ ψ (Ψ′ Rs i) k ⊕ˡ (sub x* ∷ ys*)
      wi (here refl) {k} {x} {ys} (_ , r′ , _) e = ⊥-elim (own-lane r r′ {x} {ys} e)
      wi (there i) {k} {x} {ys} = under (fair-lanes (proj₁ FA [] (sz h) (src-row r) un nl _)) i {k} {x} {ys}

  put-lies : ∀ {h m} → Hidden h m → Lies (Ψ′ Rs) ρ′ h m
  put-lies {h} ((_ , r) , nw , (l , (pl , _) , _ , refl)) = lies it (mkLanes wi)
    where
      as : List Label
      as = annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) p* l

      it : ∀ {X} (i : X ∈ A ∷ Γ) → Live (Ψ′ Rs) ρ′ i h → l ⊕ˡ as ≡ ψ (Ψ′ Rs i) h
      it (here refl) lv           = ⊥-elim (nw lv)
      it (there i)   (_ , r′ , _) = ⊥-elim (row-free n s (lw env) (admits-step (lw env) a) (src-row r) i r′ (⊑-refl h))

      wi : ∀ {X} (i : X ∈ A ∷ Γ) {k x ys} → Live (Ψ′ Rs) ρ′ i k → h ≡ k ⊕ˡ (sub x ∷ ys) → Σ Pos λ x* → Σ (List Label) λ ys* → l ⊕ˡ as ≡ ψ (Ψ′ Rs i) k ⊕ˡ (sub x* ∷ ys*)
      wi (here refl) {k} {x} {ys} (_ , r′ , _) e = ⊥-elim (own-lane r r′ {x} {ys} e)
      wi (there i) {k} {x} {ys} = under (fair-lanes (proj₂ FA [] as (src-row r) pl _)) i {k} {x} {ys}

  -- What a reader of this hot reads.
  module _ {q q*} (S : Seated (Ψ′ Rs) ρ′ q q*) (lkq : Linked q q*) (Sole : Set) where
    open Reading (Ψ′ Rs) ρ′ (here refl) S lkq Sole using (Put; Row; Set-in; gone-put; gone-row; gone-set)

    -- A live row's place among the hots' rows, one label down.
    lane-set : ∀ {h} v → LiveS h → Set-in (h ⊕ [ sub v ])
    lane-set {h} v (_ , r , un , nl) = record { above = ab ; alive = al }
      where
        OS = RestAt.own-seat RS (src-row r) un nl (sub v) [] (sub root) []

        ab : ∀ {X} (i : X ∈ A ∷ Γ) {k} → Live (Ψ′ Rs) ρ′ i k → k ⊑ (h ⊕ [ sub v ]) → InLane k (h ⊕ [ sub v ])
        ab (there i)       lk le = over OS i lk le
        ab (here refl) {k} (_ , r′ , _) le with ⊑-snoc h le
        ... | inj₂ refl = ⊥-elim (Rel.flat R₀ (src-row r) (src-row r′))
        ... | inj₁ kh   = v , [] , subst (λ z → h ⊕ [ sub v ] ≡ z ⊕ [ sub v ]) (sym (same-row r′ r kh)) refl

        al : ∀ {X} (i : X ∈ A ∷ Γ) {k e x ys} zs → TR (lookup ρ′ i) k e → (h ⊕ [ sub v ]) ⊕ˡ zs ≡ k ⊕ˡ (sub x ∷ ys) → Live (Ψ′ Rs) ρ′ i k
        al (there i)   {k} {e} {x} {ys} zs r′ eq = held OS i {k} {e} {x} {ys} zs r′ eq
        al (here refl) {k} {_} {x} {ys} zs r′ eq = subst LiveS (same-lane (sub v) zs {x} {ys} r r′ eq) (_ , r , un , nl)

    row-cleared : ∀ {y m} → Row y m → ∀ zs zs* → Clears (Ψ′ Rs) ρ′ asRow (y ⊕ˡ zs) (m ⊕ˡ zs*)
    row-cleared (gone ws _ refl refl) zs zs* = gone-row ws zs zs*
    row-cleared (laned {h} ws (lv , refl) refl refl _) zs zs* =
      subst (Clears (Ψ′ Rs) ρ′ asRow (h ⊕ˡ (sub q ∷ zs))) (⊕ˡ-++ (ψσ h) (sub q* ∷ ws) zs*) (row-clears q q* zs (ws L.++ zs*) lv)

    put-cleared : ∀ {y m} → Put y m → ∀ zs zs* → Clears (Ψ′ Rs) ρ′ asPut (y ⊕ˡ zs) (m ⊕ˡ zs*) × Fresh (Ψ′ Rs) ρ′ y
    put-cleared (gone ws _ refl refl) zs zs* = gone-put ws zs zs* , clears-lead (gone-row ws [] [])
    put-cleared (laned {h} {h*} ws hd refl refl _) zs zs* =
      let (cl , fr) = put-clears q q* zs (ws L.++ zs*) hd
      in subst (Clears (Ψ′ Rs) ρ′ asPut (h ⊕ˡ (sub q ∷ zs))) (⊕ˡ-++ h* (sub q* ∷ ws) zs*) cl , fr

    row-set : ∀ {y m} → Row y m → Set-in y
    row-set (gone _ _ refl refl)              = gone-set
    row-set (laned _ (lv , refl) refl refl _) = lane-set q lv

    -- Two rows a reader lists, and a put against a row.
    two-rows : (Sole → ⊥) → ∀ {y m y′ m′} → Row y m → Row y′ m′ → ¬ y ≡ y′ → Twin y m y′ m′
    two-rows ns (gone _ so _ _) _ _ = ⊥-elim (ns so)
    two-rows ns (laned _ _ _ _ _) (gone _ so _ _) _ = ⊥-elim (ns so)
    two-rows ns (laned {h} ws (lv , refl) refl refl _) (laned {k} ws′ (lv′ , refl) refl refl _) ne =
      twin-ext {h} {ψσ h} {k} {ψσ k} [ sub q ] (sub q* ∷ ws) [ sub q ] (sub q* ∷ ws′) (pair-rows lv lv′ (λ e → ne (cong (_⊕ [ sub q ]) e)))

    put-row : (Sole → ⊥) → ∀ {y m y′ m′} → Put y m → Row y′ m′ → Aside y m y′ m′
    put-row ns (gone _ so _ _) _ = ⊥-elim (ns so)
    put-row ns (laned _ _ _ _ _) (gone _ so _ _) = ⊥-elim (ns so)
    put-row ns (laned {h} {h*} ws hd refl refl _) (laned {k} ws′ (lv′ , refl) refl refl _) =
      as-ext {h} {h*} {k} {ψσ k} [ sub q ] (sub q* ∷ ws) [ sub q ] (sub q* ∷ ws′) (pair-puts hd lv′)
