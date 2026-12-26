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
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (¬_; no)
open import Function using (Equivalence)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; cascade; _⊕_)
open import denotation.Events using (Timeline; fresh; <ᵖ-part)
open import Data.Bool.Properties using (T-≡)
open import denotation.EmissionSet using (out; end; Unpinned; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺→≼; ≺-irrefl; ≺-≼-≺; ≼-≺-≺; ≼-refl)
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
open import simultaneous.TablePos using (asRow; asRoot; Ren; Tab; _⊕ˡ_; ⊑-⊕ˡ; Linked; Lvl; cut; Alike; alike; shownᵇ; cut-put; Order;
  Placed; lane-snoc; inst-ˡ; ord-ext; ⊕-ˡ; ψ; ⊕ˡ-⊕; ⊕ˡ-++)
open import simultaneous.TableHot using (reader*; endZs; annZs; module ConnEnv)
open import simultaneous.ConnHangs using (new-hangs→; new-hangs←)
import simultaneous.HotHangs as HotHangs
open import simultaneous.ReaderCorr using (module ReaderCorr)
open import simultaneous.ReaderStable using (module ReaderStable)
open import simultaneous.ReaderSeat using (module ReaderSeat)
open import simultaneous.HotReader using (headOr; false≢true; module ReaderTab)
open import simultaneous.TableDen using (Aligned; AlignedAt; Admits; dbd)
open import simultaneous.TableFair using (seat-of; lv-of; watch; wcut; EnvCut; Hid; LinkedOn; BdFair; Prior; Fair; Good; Parts; Seated; Live; fair-lanes)
open import simultaneous.TableFair using () renaming (under to lane-of)
open import simultaneous.TableEnv using (cut-to; cut-from; Heard; relMap; Rest; Out; out; same-bd; EnvR; maps; lw; lw*; EnvTo; EnvFrom; World; PutPast;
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
  open ReaderSeat n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀ n′ q q* using (module Cut)
  open ReaderStable n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀ n′ q q* using (rd-bd; rd-bd*; rd-bounded*; rd-stable)

  -- THE READER'S HANGS: each partner pair cuts every hot in scope alike,
  -- the read hot as the source's own pair cuts it.
  rd-bcorr-env : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                 → ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (P N)) (Lateᵣ N)) (φᵣ N) (OwnPut (TR (P N)) (Putᵣ N)) (rd-bd N) (rd-bd* N)
                                      (λ z z* → EnvCut (Ψ′ Rs) ρ′ N z z* × BdFair (Ψ′ Rs) ρ′ N q q* (TR (P N)) (φᵣ N) (Lateᵣ N) z z*)
  rd-bcorr-env ad ad* al lk N = HotHangs.Reads.reader-bcorr (Ψ′ Rs) ρ′ N (here refl) (seat-of lk N) (TR (P N)) (φᵣ N) (Lateᵣ N) (Putᵣ N)
    (λ F (_ , x , un , nl) → Cut.twin ad ad* al lk N F x un nl)
    (λ h (_ , x , pl) lt → proj₁ (Cut.puts-to ad ad* al lk N (cut-to (Ψ′ Rs) ρ′ N (wcut (seat-of lk N) (here refl) h)) (watch (seat-of lk N) (here refl) h) x pl lt))
    (λ h (_ , x , pl) lt → [ proj₁ , ⊥-elim ]′ (Cut.puts-from ad ad* al lk N {X = ⊥} (cut-from (Ψ′ Rs) ρ′ N (wcut (seat-of lk N) (here refl) h)) (watch (seat-of lk N) (here refl) h) x pl lt))
    (λ (_ , x , un , nl) → Cut.own-seat ad ad* al lk N x un nl) (rd-bd N) (rd-bd* N)
    (λ {b} {g} bd₁ → let (b* , g* , bd* , h) = new-hangs→ n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al₀ lk₀ N (lv-of lk N (here refl)) bd₁
                     in b* , g* , HotHangs.read-bd← n′ (here refl) ρ*′ uρ*′ (dbd D*′) q* bd* , h)
    (λ {b*} {g*} bd* → new-hangs← n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al₀ lk₀ N (lv-of lk N (here refl)) (HotHangs.read-bd→ n′ (here refl) ρ*′ uρ*′ (dbd D*′) q* bd*))

  rd-bcorr : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
           → ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (P N)) (Lateᵣ N)) (φᵣ N) (OwnPut (TR (P N)) (Putᵣ N)) (rd-bd N) (rd-bd* N)
  rd-bcorr ad ad* al lk N = Inter.forget _ _ _ _ _ (rd-bcorr-env ad ad* al lk N)

  rd-bounded : Admits D′ q → Cuts.Bounded (λ N → TR (P N)) rd-bd
  rd-bounded ad = tree-bounded true n′ (connected (here refl)) ρ′ uρ′ D′ q ad

  rel′ : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → LinkedOn (Ψ′ Rs) ρ′ Sp q q* → Rel Sp P Q q q*
  rel′ ad ad* al lk = record
    { φ = φᵣ ; Put = Putᵣ ; Late = Lateᵣ ; Hd = Heard (ext ρι) ρ*′ ; corr = λ N → ReaderCorr.AtCut.rd-corr n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀ n′ q q* ad ad* al lk N ; bk = bkᵣ ; in-bk = λ x → rd-in-bk x ; pb-few = rd-pb-few
    ; func = Gen.rd-func ad ad* ; func* = Gen.rd-func* ad ad* ; flat = Gen.rd-flat ad ad* ; flat* = Gen.rd-flat* ad ad*
    ; pin-in = rd-pin-in ; pin-in* = rd-pin-in* ; got = rd-got ; got* = rd-got*
    ; after = rd-after ; after* = rd-after* ; after-φ = rd-after-φ al ; pin-after* = rd-pin-after*
    ; Bd = rd-bd ; Bd* = rd-bd* ; bounded = rd-bounded ad ; bounded* = rd-bounded* ad* ; bcorr = rd-bcorr ad ad* al lk
    ; across = across-of (rd-bcorr ad ad* al lk) (rd-stable ad ad* al lk) ; steady = steady-of (rd-stable ad ad* al lk) }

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
    ; seen = rd-seen ad ad* al lk ; bcorr-env = rd-bcorr-env ad ad* al lk
    ; apart = λ N → Cut.apart ad ad* al lk N ; put-apart = λ N → Cut.put-apart ad ad* al lk N
    ; put-past = λ N x sh nl x′ (pl , _) lt → Cut.put-past ad ad* al lk N x sh nl x′ pl lt
    ; twin = λ N {b} F x un nl → Cut.twin ad ad* al lk N {b} F x un nl ; put-ahead = λ N F x pl → Cut.put-ahead ad ad* al lk N F x pl
    ; put-twin = λ N x _ pl x′ un nl → Cut.put-pair ad ad* al lk N x pl (_ , x′ , un , nl)
    ; put-to = λ N ec F x pl → Cut.puts-to ad ad* al lk N ec F x pl ; put-from = λ N _ ec F x pl → Cut.puts-from ad ad* al lk N ec F x pl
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
    out (rel′ ad ad* al lk) (rest′ ad ad* al lk) same-bd same-bd (λ h → h)
    where open ReaderRec n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al₀ lk₀ n′ q q*

  -- Its readers read its rows.
  conn-hot-off : ∀ {Γ A} n (s : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) uρ {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) uρ*
                   (env : EnvR ρ ρι ρ*) p p* (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
                   {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp₀) (al₀ : Aligned (maps env) ρ Sp₀ p p*) (lk₀ : LinkedOn (maps env) ρ Sp₀ p p*)
               → HotOffR (here refl) (ConnEnv.Ψ′ n s ρ uρ ρι ρ* uρ* env p p* a a* Rs) (ConnEnv.D′ n s ρ uρ ρι ρ* uρ* env p p* a a*)
                   (ConnEnv.D*′ n s ρ uρ ρι ρ* uρ* env p p* a a*) (conn-hot n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al₀ lk₀)
  conn-hot-off n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al₀ lk₀ _ _ n′ q q* ad ad* al lk N =
    ReaderSeat.Cut.off n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀ n′ q q* ad ad* al lk N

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
