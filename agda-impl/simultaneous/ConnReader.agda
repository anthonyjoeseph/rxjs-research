{-# OPTIONS --safe --guardedness #-}

-- A READER OF THE CONNECT'S HOT, RELATED TO THE ELABORATED READER
-- (`conn-hot`): its correspondence and its order facts, over
-- the map `HotReader` reads off the two.
module simultaneous.ConnReader where

open import Data.List using (_∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Bool using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; _+_; s≤s; z≤n)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl; cong; sym; subst)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; sub)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; _≺_)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-≼-≺)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼; here)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (Rel; OkAt)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren; ⊑-⊕ˡ; Lvl; Alike; alike; Run; Run*)
open import simultaneous.TableHot using (module ConnEnv)
open import simultaneous.OverStill using (read-still)
open import simultaneous.ReaderCorr using (module ReaderCorr)
open import simultaneous.ReaderSeat using (module ReaderSeat)
open import simultaneous.HotReader using (module ReaderTab)
open import simultaneous.TableSide using (tab-side)
open import simultaneous.TableDen using (Aligned; AlignedAt; Admits)
open import simultaneous.TableFair using (seat-of; lv-of; LinkedOn)
open import simultaneous.TableEnv using (Heard; relMap; Rest; Out; out; EnvR; maps; lw; lw*; HotOffR)
open import simultaneous.TableFlat using (module TabRows)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; reader)
open TabRows using (endAt; endsOf; endAt-I; ends-tr; endAt-E; outAt; outAt-E)

module ReaderRec {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp₀)
  (al₀ : Aligned (maps env) ρ Sp₀ p p*) (lk₀ : LinkedOn (maps env) ρ Sp₀ p p*) n′ (q q* : Pos) where
  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*

  open ReaderTab n s ρ uρ ρι ρ* uρ* env p p* a a* Rs n′ q q*
  open ReaderSeat n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀ n′ q q* using (module Cut)

  rel′ : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → LinkedOn (Ψ′ Rs) ρ′ Sp q q* → Rel Sp P Q (Run n′ (connected (here refl)) ρ′ q) (Run* n′ (ext ρι) (connected (here refl)) ρ*′ q*) q q*
  rel′ ad ad* al lk = record
    { φ = φᵣ ; Put = Putᵣ ; Late = Lateᵣ ; Hd = Heard (ext ρι) ρ*′ ; corr = λ N → ReaderCorr.AtCut.rd-corr n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀ n′ q q* ad ad* al lk N
    ; side = tab-side n′ (connected (here refl)) ρ′ uρ′ D′ q ad ; side* = tab-side n′ (elab (ext ρι) (connected (here refl))) ρ*′ uρ*′ D*′ q* ad*
    ; after-φ = rd-after-φ al 
    ; over = λ N x → ⊥-elim (read-still (3 + N) n′ (connected (here refl)) (ρ*′ N) q* (s≤s (s≤s (s≤s z≤n))) tt x) }

  -- Every pair before the reader cuts its rows and puts alike, and none
  -- is under them.
  rd-seen : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
          → ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → AlignedAt (Ψ′ Rs) ρ′ N u u* → Lvl u u* q q* → u ≺ q → Alike (relMap (rel′ ad ad* al lk) N) (TR (P N)) u u*
  rd-seen ad ad* al lk N {u} au lv lt = alike
    (λ x un nl → Cut.seen-cut ad ad* al lk N au lv lt x un nl) (λ x (pl , _) → Cut.seen-put ad ad* al lk N au lv lt x pl)
    (λ {k} {_} {v} {ys} x eq → ⊥-elim (≺-irrefl {u} (≺-≼-≺ {u} {k} {u} (≺-≼-≺ {u} {q} {k} lt (rd-after x)) (⊑-≼ {k} {u} (subst (k ⊑_) (sym eq) (⊑-⊕ˡ k (sub v ∷ ys)))))))

  rest′ : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*) → Rest (Ψ′ Rs) ρ′ (rel′ ad ad* al lk)
  rest′ ad ad* al lk = record
    { linked = λ N x un nl → Cut.linked ad ad* al lk N x un nl ; cuts = λ N x sh → Cut.cuts ad ad* al lk N x sh
    ; seen = rd-seen ad ad* al lk
    ; apart = λ N → Cut.apart ad ad* al lk N ; put-apart = λ N → Cut.put-apart ad ad* al lk N
    ; put-past = λ N x sh nl x′ (pl , _) lt → Cut.put-past ad ad* al lk N x sh nl x′ pl lt
    ; twin = λ N {b} F x un nl → Cut.twin ad ad* al lk N {b} F x un nl ; put-ahead = λ N F x pl → Cut.put-ahead ad ad* al lk N F x pl
    ; put-twin = λ N x _ pl x′ un nl → Cut.put-pair ad ad* al lk N x pl (_ , x′ , un , nl)
    ; pin-fair = λ _ _ x _ _ _ → ⊥-elim (rd-no-pin x) ; pin-own = λ _ _ _ _ x _ _ _ → ⊥-elim (rd-no-pin x)
    ; fair-below = λ N x un nl → Cut.fair-below ad ad* al lk N x un nl ; fair-apart = λ N G → Cut.fair-apart ad ad* al lk N G
    ; own-seat = λ N x un nl → Cut.own-seat ad ad* al lk N x un nl ; put-roots = λ N x un nl x′ pl → Cut.put-roots ad ad* al lk N x un nl x′ pl }

-- THE CONNECT'S HOT: each reader's record, wherever it is subscribed.
opaque
  conn-hot : ∀ {Γ A} n (s : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) uρ {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) uρ*
               (env : EnvR ρ ρι ρ*) p p* (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
           → ∀ {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp₀) → Aligned (maps env) ρ Sp₀ p p* → LinkedOn (maps env) ρ Sp₀ p p*
           → ConnEnv.HotS n s ρ uρ ρι ρ* uρ* env p p* a a* Rs
  conn-hot n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al₀ lk₀ _ _ n′ q q* ad ad* al lk =
    out (rel′ ad ad* al lk) (rest′ ad ad* al lk) (λ h → h)
    where open ReaderRec n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al₀ lk₀ n′ q q*

  -- Its readers read its rows.
  conn-hot-off : ∀ {Γ A} n (s : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) uρ {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) uρ*
                   (env : EnvR ρ ρι ρ*) p p* (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
                   {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp₀) (al₀ : Aligned (maps env) ρ Sp₀ p p*) (lk₀ : LinkedOn (maps env) ρ Sp₀ p p*)
               → HotOffR (here refl) (ConnEnv.Ψ′ n s ρ uρ ρι ρ* uρ* env p p* a a* Rs) (ConnEnv.D′ n s ρ uρ ρι ρ* uρ* env p p* a a*)
                   (ConnEnv.D*′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (conn-hot n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al₀ lk₀)
  conn-hot-off n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al₀ lk₀ _ _ n′ q q* ad ad* al lk N =
    ReaderSeat.Cut.off n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀ n′ q q* ad ad* al lk N
