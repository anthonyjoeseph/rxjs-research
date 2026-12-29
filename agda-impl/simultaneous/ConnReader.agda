{-# OPTIONS --safe --guardedness #-}

-- A READER OF THE CONNECT'S HOT, RELATED TO THE ELABORATED READER
-- (`conn-hot`): its correspondence and its order facts, over
-- the map `HotReader` reads off the two.
module simultaneous.ConnReader where

open import Data.List using (_∷_)
import Data.List as L
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Empty using (⊥-elim)
open import Data.Nat using (_+_)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (refl; sym; subst)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; sub)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; _≺_)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-≼-≺)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼; here)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.TableCorr using (Rel)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren; ⊑-⊕ˡ; Lvl; Alike; alike; Run*)
open import simultaneous.TableHot using (module ConnEnv)
open import simultaneous.OverStill using (read-still)
open import simultaneous.ReaderCorr using (module ReaderCorr)
open import simultaneous.ReaderSeat using (module ReaderSeat)
open import simultaneous.HotReader using (module ReaderTab)
open import simultaneous.TableSide using (tab-side)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (Heard; relMap; Rest; out; EnvR; maps; lw; lw*; HotOffR)
open import simultaneous.TableFlat using (module TabRows)
open import simultaneous.Budget using (Run; defers; leaves)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; reader)
open TabRows using (endAt; endsOf; endAt-I; ends-tr; endAt-E; outAt; outAt-E)

module ReaderRec {Γ A} n (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  (Rs : ConnEnv.Src n s ρ ρι ρ* env p p* a a*)
  (al₀ : Aligned (maps env) ρ p p*) (lk₀ : LinkedOn (maps env) ρ p p*) n′ (q q* : Pos) where
  open ConnEnv n s ρ ρι ρ* env p p* a a*

  open ReaderTab n s ρ ρι ρ* env p p* a a* Rs n′ q q*
  open ReaderSeat n s ρ ρι ρ* env p p* a a* Rs lk₀ n′ q q* using (module Cut)

  rel′ : Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ q q* → LinkedOn (Ψ′ Rs) ρ′ q q* → Rel P Q (Run n′ (connected (here refl)) ρ′ q) (Run* n′ (ext ρι) (connected (here refl)) ρ*′ q*) q q*
  rel′ ad ad* al lk = record
    { φ = φᵣ ; Put = Putᵣ ; Late = Lateᵣ ; Hd = Heard (ext ρι) ρ*′ ; corr = ReaderCorr.AtCut.rd-corr n s ρ ρι ρ* env p p* a a* Rs lk₀ n′ q q* ad ad* al lk
    ; side = tab-side n′ (connected (here refl)) ρ′ D′ q ad ; side* = tab-side n′ (elab (ext ρι) (connected (here refl))) ρ*′ D*′ q* ad*
    ; after-φ = rd-after-φ al
    ; over = λ x → ⊥-elim (read-still (3 + leaves n′) (defers n′) (connected (here refl)) ρ*′ q* tt x) }

  -- Every pair before the reader cuts its rows and puts alike, and none
  -- is under them.
  rd-seen : ∀ (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ q q*)
          → ∀ {u u*} → Aligned (Ψ′ Rs) ρ′ u u* → Lvl u u* q q* → u ≺ q → Alike (relMap (rel′ ad ad* al lk)) (TR P) u u*
  rd-seen ad ad* al lk {u} au lv lt = alike
    (λ x un nl → Cut.seen-cut ad ad* al lk au lv lt x un nl) (λ x (pl , _) → Cut.seen-put ad ad* al lk au lv lt x pl)
    (λ {k} {_} {v} {ys} x eq → ⊥-elim (≺-irrefl {u} (≺-≼-≺ {u} {k} {u} (≺-≼-≺ {u} {q} {k} lt (rd-after x)) (⊑-≼ {k} {u} (subst (k ⊑_) (sym eq) (⊑-⊕ˡ k (sub v ∷ ys)))))))

  rest′ : ∀ (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ q q*) → Rest (Ψ′ Rs) ρ′ (rel′ ad ad* al lk)
  rest′ ad ad* al lk = record
    { linked = λ x un nl → Cut.linked ad ad* al lk x un nl ; cuts = λ x sh → Cut.cuts ad ad* al lk x sh
    ; seen = rd-seen ad ad* al lk
    ; apart = Cut.apart ad ad* al lk ; put-apart = Cut.put-apart ad ad* al lk
    ; put-past = λ x sh nl x′ (pl , _) lt → Cut.put-past ad ad* al lk x sh nl x′ pl lt
    ; twin = λ {b} F x un nl → Cut.twin ad ad* al lk {b} F x un nl ; put-ahead = λ F x pl → Cut.put-ahead ad ad* al lk F x pl
    ; put-twin = λ x _ pl x′ un nl → Cut.put-pair ad ad* al lk x pl (_ , x′ , un , nl)
    ; pin-fair = λ _ x _ _ _ → ⊥-elim (rd-no-pin x) ; pin-own = λ _ _ _ x _ _ _ → ⊥-elim (rd-no-pin x)
    ; fair-below = λ x un nl → Cut.fair-below ad ad* al lk x un nl ; fair-apart = λ G → Cut.fair-apart ad ad* al lk G
    ; own-seat = λ x un nl → Cut.own-seat ad ad* al lk x un nl ; put-roots = λ x un nl x′ pl → Cut.put-roots ad ad* al lk x un nl x′ pl }

-- THE CONNECT'S HOT: each reader's record, wherever it is subscribed.
opaque
  conn-hot : ∀ {Γ A} n (s : Obs Timeline Γ A) (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
               (env : EnvR ρ ρι ρ*) p p* (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
           → ∀ (Rs : ConnEnv.Src n s ρ ρι ρ* env p p* a a*) → Aligned (maps env) ρ p p* → LinkedOn (maps env) ρ p p*
           → ConnEnv.HotS n s ρ ρι ρ* env p p* a a* Rs
  conn-hot n s ρ ρι ρ* env p p* a a* Rs al₀ lk₀ n′ q q* ad ad* al lk =
    out (rel′ ad ad* al lk) (rest′ ad ad* al lk) (λ h → h)
    where open ReaderRec n s ρ ρι ρ* env p p* a a* Rs al₀ lk₀ n′ q q*

  -- Its readers read its rows.
  conn-hot-off : ∀ {Γ A} n (s : Obs Timeline Γ A) (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
                   (env : EnvR ρ ρι ρ*) p p* (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
                   (Rs : ConnEnv.Src n s ρ ρι ρ* env p p* a a*) (al₀ : Aligned (maps env) ρ p p*) (lk₀ : LinkedOn (maps env) ρ p p*)
               → HotOffR (here refl) (ConnEnv.Ψ′ n s ρ ρι ρ* env p p* a a* Rs) (ConnEnv.D′ n s ρ ρι ρ* env p p* a a*)
                   (ConnEnv.D*′ n s ρ ρι ρ* env p p* a a*) (conn-hot n s ρ ρι ρ* env p p* a a* Rs al₀ lk₀)
  conn-hot-off n s ρ ρι ρ* env p p* a a* Rs al₀ lk₀ n′ q q* ad ad* al lk =
    ReaderSeat.Cut.off n s ρ ρι ρ* env p p* a a* Rs lk₀ n′ q q* ad ad* al lk
