{-# OPTIONS --guardedness #-}

-- A READER OF THE CONNECT'S HOT IS CUT-INDEPENDENT BEFORE ITS ELABORATED
-- HANGS (`rd-stable`): the elaborated reader hangs wherever the
-- elaborated source does, the annotation adding only hangs, and each
-- image and placement lies past its source row's.  So what lies before
-- the reader's hangs is a source row before the source's (`rel-pull`,
-- `rel-put-pull`), and the elaborated source lists it alike at both cuts.
module simultaneous.ReaderStable where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Nat using (ℕ; _≤_; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; connected)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; _≺_; _≼_; late)
open import denotation.Events using (Timeline; fresh)
open import denotation.Laws.Modulus using (upto; ≺→≼; ≺-ext; ≺-irrefl; ≺-≼-≺; ≼-≺-≺; ≼-refl; ≼-or-≻)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-≼)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Up using (up)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import simultaneous.AnnBd using (annotate-to)
open import simultaneous.AnnRows using (cd-tr)
open import simultaneous.ElabRead using (module ElabRead)
open import simultaneous.Horizon using (Tag; module Cuts)
open import simultaneous.HorizonTree using (bd; bdP)
open import simultaneous.HotHangs using (read-bd←)
open import simultaneous.HotReader using (false≢true; module ReaderTab)
open import simultaneous.LaneEnd using (corr-end)
open import simultaneous.LaneEndSched using (emitAt)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.ReaderCorr using (module ReaderCorr)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.TableCorr using (OkAt; Stable; module Rel; nl-ev; rel-pull; rel-put-pull)
open import simultaneous.TableDen using (Admits; Aligned; dbd)
open import simultaneous.TableEnv using (EnvR; Out; lw; lw*; maps; to)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableFlat using (module TabRows)
open import simultaneous.TableHot using (annZs; endZs; reader*; module ConnEnv)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.TablePos using (Ren; _⊕ˡ_; ⊑-⊕ˡ)
open import simultaneous.TableRows using (RjRow; unpin)
open import simultaneous.TreeBounded using (tree-bounded)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (elab)
open TabRows using (endAt; endAt-E; endAt-I; outAt; outAt-E; outAt-t)

-- Two tests that hold together are one.
bool-ext : ∀ (a b : Bool) → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
bool-ext true  b     f _ = sym (f refl)
bool-ext false true  _ g = g refl
bool-ext false false _ _ = refl

module ReaderStable {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp₀) (lk₀ : LinkedOn (maps env) ρ Sp₀ p p*) n′ (q q* : Pos) where
  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open ReaderTab n s ρ uρ ρι ρ* uρ* env p p* a a* Rs n′ q q*
  open ReaderCorr n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀ n′ q q* using (module AtCut)
  open ElabRead n s ρ uρ ρι ρ* uρ* env p p* a a* Rs n′ q q* using (module Elab)

  -- The reader's boundaries, its hot's; the elaborated reader's, its
  -- tree's.
  rd-bd : ℕ → Pos → Tag → Set
  rd-bd = bdP n′ (connected (here refl)) ρ′ uρ′ (dbd D′) q

  rd-bd* : ℕ → Pos → Tag → Set
  rd-bd* = bd n′ (elab (ext ρι) (connected (here refl))) ρ*′ uρ*′ (dbd D*′) q*

  rd-bounded* : Admits D*′ q* → Cuts.Bounded (λ N → TR (Q N)) rd-bd*
  rd-bounded* ad* = tree-bounded false n′ (elab (ext ρι) (connected (here refl))) ρ*′ uρ*′ D*′ q* ad*

  Clearᵣ Clear₀ : ℕ → Pos → Set
  Clearᵣ = Cuts.Clear (λ N → TR (Q N)) rd-bd*
  Clear₀ = Cuts.Clear (λ N → TR (S* N)) (Rel.Bd* R₀)

  -- THE ELABORATED READER HANGS WHERE THE ELABORATED SOURCE DOES.
  clear-src : ∀ {N l m} → Clearᵣ N m → l ≼ m → Clear₀ N l
  clear-src {N} {l} {m} cl le {b} {g} bd₀ = ≼-≺-≺ {l} {m} {b} le
    (cl (read-bd← n′ (here refl) ρ*′ uρ*′ (dbd D*′) q* (subst (λ B → B N b g) (sym hD*-bd)
      (annotate-to n (elab ρι s) ρ* uρ* (dbd (lw* env)) (p* ⊕ [ ix 1 ]) (to (Out.bd-pin* Rs) bd₀)))))

  module _ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*) where

    -- TWO CUTS, the first shallower.
    module Two {N N′ : ℕ} ⦃ o : OkAt Sp N ⦄ ⦃ o′ : OkAt Sp N′ ⦄ (le : N ≤ N′) where

      private
        module X  = AtCut ad ad* al lk N
        module X′ = AtCut ad ad* al lk N′

        instance
          s₁ : OkAt Sp₀ N
          s₁ = src-ok lk N
          s₂ : OkAt Sp₀ N′
          s₂ = src-ok lk N′

        φ₀ = λ M → Rel.φ R₀ M

      -- The elaborated source lists a clear position alike.
      same← : ∀ {l e} → Clear₀ N l → TR (S* N′) l e → TR (S* N) l e
      same← {l} cl = proj₂ (upto (Cuts.Bounded.fwd (Rel.bounded* R₀) {N} {l} cl le) (≼-refl {l}))

      same→ : ∀ {l e} → Clear₀ N l → TR (S* N) l e → TR (S* N′) l e
      same→ {l} cl = proj₁ (upto (Cuts.Bounded.fwd (Rel.bounded* R₀) {N} {l} cl le) (≼-refl {l}))

      out-same : ∀ {l} → Clear₀ N l → outAt (S* N) l ≡ outAt (S* N′) l
      out-same {l} cl = bool-ext _ _ (λ h → outAt-t (same→ cl (proj₂ (outAt-E (S* N) h)))) (λ h → outAt-t (same← cl (proj₂ (outAt-E (S* N′) h))))

      end-same : ∀ {l} → Clear₀ N l → endAt (S* N) l ≡ endAt (S* N′) l
      end-same {l} cl = bool-ext _ _ (λ h → endAt-I (S* N′) (same→ cl (endAt-E (S* N) h))) (λ h → endAt-I (S* N) (same← cl (endAt-E (S* N′) h)))

      img-same : ∀ {l} → Clear₀ N l → imgAt N l ≡ imgAt N′ l
      img-same {l} cl = cong (λ b → if b then emitAt (under l) else under l) (out-same cl)

      put-same : ∀ {l} → Clear₀ N l → putAt N l ≡ putAt N′ l
      put-same {l} cl = cong₂ (λ e b → (l ⊕ˡ (sub (reader* p*) ∷ endZs e)) ⊕ˡ (sub q* ∷ (if b then ix 1 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ [] else []))) (end-same cl) (out-same cl)

      -- Every image and placement lies past its source row's.
      img-past* : ∀ M l → l ≼ imgAt M l
      img-past* M l = ⊑-≼ {l} {imgAt M l} (subst (l ⊑_) (sym (img-ˡ M l)) (⊑-⊕ˡ l (imgZs M l)))

      put-past* : ∀ M l → l ≼ putAt M l
      put-past* M l = ⊑-≼ {l} {putAt M l} (⊑-trans (⊑-⊕ˡ l (annZs (S* M) p* l)) (⊑-⊕ˡ (l ⊕ˡ annZs (S* M) p* l) (sub q* ∷ (if outAt (S* M) l then ix 1 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ [] else []))))

      -- The reader's end, past its source's image.
      end-past : ∀ {h c} → TR (S N′) h end → TR (Q N′) c end → φ₀ N′ h ≼ c
      end-past {h} {c} x y = go (Elab.rd-end-src* ad* N′ y)
        where
          ye : TR (S* N′) (φ₀ N′ h) end
          ye = corr-end (Rel.corr R₀ N′) x
          w⊑ : ∀ w → w ⊑ annEnd w
          w⊑ w = ⊑-trans (⊑-snoc⁺ w) (ix 1 ∷ last ∷ [] , refl)
          go : ∀ {c} → c ≡ q* ⊕ [ last ] × (∀ {w} → TR (S* N′) w end → ¬ q* ≺ annEnd w)
                     ⊎ (Σ Pos λ w → TR (S* N′) w end × q* ≺ annEnd w × c ≡ annEnd w ⊕ [ sub q* ]) → φ₀ N′ h ≼ c
          go (inj₁ (refl , nq)) = ≺→≼ {φ₀ N′ h} {q* ⊕ [ last ]} (≼-≺-≺ {φ₀ N′ h} {q*} {q* ⊕ [ last ]} (λ lt → nq ye (≺-≼-≺ {q*} {φ₀ N′ h} {annEnd (φ₀ N′ h)} lt (⊑-≼ (w⊑ (φ₀ N′ h))))) (≺-ext q* []))
          go (inj₂ (w , yw , _ , refl)) with Elab.one-end ad* N′ ye yw
          ... | refl = ⊑-≼ {w} {annEnd w ⊕ [ sub q* ]} (⊑-trans (w⊑ w) (⊑-snoc⁺ (annEnd w)))

      ------------------------------------------------------------------
      -- Rows

      Pulled : Pos → Ev A → Set
      Pulled k e = TR (P N) k e × ¬ Lateᵣ N k × φᵣ N k ≡ φᵣ N′ k

      -- The end: both readers', settled before the hangs.
      pull-end : ∀ {k h} → TR (P N′) k end → Rows (hotOf (σ N′)) h end → (TR (S N) h end → TR (P N) k end) → Clearᵣ N (φᵣ N′ k) → Pulled k end
      pull-end {k} {h} x m mk cl = r , X.end-nl r , Elab.one-q ad* N (X.end-img r) y₀
        where
          y  = X′.end-img x
          xh = src-row N′ m
          r  = mk (proj₁ (rel-pull R₀ le xh tt (nl-ev (Rel.corr R₀ N′) xh (λ ())) (clear-src {N} {φ₀ N′ h} {φᵣ N′ k} cl (end-past xh y))))
          y₀ : TR (Q N) (φᵣ N′ k) end
          y₀ = proj₂ (upto (Cuts.Bounded.fwd (rd-bounded* ad*) {N} {φᵣ N′ k} cl le) (≼-refl {φᵣ N′ k})) y

      -- Any other row, off its hot row.
      pull-row : ∀ {h e} → TR (P N′) (h ⊕ [ sub q ]) e → TR (S N′) h e → Unpinned e → ¬ e ≡ end → ¬ Rel.Late R₀ N′ h → q ≺ h
               → Clearᵣ N (φᵣ N′ (h ⊕ [ sub q ])) → Pulled (h ⊕ [ sub q ]) e
      pull-row {h} {e} x xh un ne nl qh cl = r , X.nl-read x₀ un nl₀ , at
        where
          im′ : φᵣ N′ (h ⊕ [ sub q ]) ≡ imgAt N′ (φ₀ N′ h)
          im′ = X′.φ-at (X′.end-off x ne)
          cl₀ : Clear₀ N (φ₀ N′ h)
          cl₀ = clear-src {N} {φ₀ N′ h} {φᵣ N′ (h ⊕ [ sub q ])} cl (subst (φ₀ N′ h ≼_) (sym im′) (img-past* N′ (φ₀ N′ h)))
          pl  = rel-pull R₀ le xh un nl cl₀
          x₀  = proj₁ pl
          nl₀ = proj₁ (proj₂ pl)
          r   = X.read (X.hot-in x₀ un) un qh
          at : φᵣ N (h ⊕ [ sub q ]) ≡ φᵣ N′ (h ⊕ [ sub q ])
          at = trans (X.φ-at (X.end-off r ne)) (trans (cong (imgAt N) (proj₁ (proj₂ (proj₂ pl)))) (trans (img-same cl₀) (sym im′)))

      pull : ∀ {k e} → TR (P N′) k e → Unpinned e → ¬ Lateᵣ N′ k → Clearᵣ N (φᵣ N′ k) → Pulled k e
      pull x un nl cl = go x (rd-row x) nl cl
        where
          go : ∀ {k e} → TR (P N′) k e → RjRow q (hotOf (σ N′)) k e → ¬ Lateᵣ N′ k → Clearᵣ N (φᵣ N′ k) → Pulled k e
          go r (inj₂ (h , m , nq , refl , refl)) nl cl =
            pull-end r m (λ x₀ → Equivalence.from (cd-tr (3 + N) n′ (here refl) (uρ′ N) q) (late (X.hot-in x₀ tt) (λ lt → nq lt))) cl
          go r (inj₁ (h , end , m , qh , refl , refl)) nl cl = pull-end r m (λ x₀ → X.read (X.hot-in x₀ tt) tt qh) cl
          go r (inj₁ (h , pin _ , m , qh , refl , refl)) nl cl = ⊥-elim (proj₁ (rd-src {N′} refl (X′.end-off r (λ ())) m nl))
          go r (inj₁ (h , out _ , m , qh , refl , refl)) nl cl = pull-row r (src-row N′ m) tt (λ ()) (proj₂ (rd-src {N′} refl (X′.end-off r (λ ())) m nl)) qh cl
          go r (inj₁ (h , skip , m , qh , refl , refl)) nl cl = pull-row r (src-row N′ m) tt (λ ()) (proj₂ (rd-src {N′} refl (X′.end-off r (λ ())) m nl)) qh cl

      ------------------------------------------------------------------
      -- Placements

      PulledPut : Pos → Pos → Set
      PulledPut k l = Σ (Ev A) (TR (P N) k) × Putᵣ N k l × (Lateᵣ N′ k → Lateᵣ N k)

      -- A hot row the shallower cut lists is in its hot.
      hot-still : ∀ {h e} → Rows (hotOf (σ N′)) h e → TR (S N) h e → Cuts.Clear (λ M → TR (S M)) (Rel.Bd R₀) N h → Rows (hotOf (σ N)) h e
      hot-still {h} m x cl = X.hot-by x bf
        where
          bf : ∀ {c} → TR (S N) c end → h ≼ c
          bf {c} xc with ≼-or-≻ h c
          ... | inj₁ hc = hc
          ... | inj₂ ch = X′.hot-le m (proj₁ (upto (Cuts.Bounded.fwd (Rel.bounded R₀) {N} {h} cl le) (≺→≼ {c} {h} ch)) xc)

      put-pull : ∀ {k e l} → TR (P N′) k e → Putᵣ N′ k l → Clearᵣ N l → PulledPut k l
      put-pull x pl cl = go x (rd-row x) pl cl
        where
          go : ∀ {k e l} → TR (P N′) k e → RjRow q (hotOf (σ N′)) k e → Putᵣ N′ k l → Clearᵣ N l → PulledPut k l
          go r (inj₂ (_ , _ , _ , _ , refl)) (_ , _ , _ , _ , _ , ef , _) _ = ⊥-elim (false≢true (trans (sym ef) (endAt-I (P N′) r)))
          go {l = l} r (inj₁ (h , e₀ , m , qh , refl , refl)) (_ , l₀ , pu , (e* , y) , refl , ef , hid) cl =
            (_ , r₀) , ((_ , r₀) , l₀ , subst (λ z → Rel.Put R₀ N z l₀) (sym (X.up-sub h)) (proj₁ (proj₂ pp)) , (e* , same← cl₀ y) , sym (put-same cl₀) , ef₀ , hid₀)
            , λ { (_ , inj₁ (r′ , yr)) → ef₀ , inj₁ (r′ , subst (λ z → TR (S N) z (pin r′)) (sym (X.up-sub h)) (still (subst (λ z → TR (S N′) z (pin r′)) (X′.up-sub h) yr)))
                ; (_ , inj₂ lt)        → ef₀ , inj₂ (subst (Rel.Late R₀ N) (sym (X.up-sub h)) (late₀ (subst (Rel.Late R₀ N′) (X′.up-sub h) lt))) }
            where
              cl₀ : Clear₀ N l₀
              cl₀ = clear-src {N} {l₀} {putAt N′ l₀} cl (put-past* N′ l₀)
              pp : TR (S N) h e₀ × Rel.Put R₀ N h l₀ × Cuts.Clear (λ M → TR (S M)) (Rel.Bd R₀) N h × (Rel.Late R₀ N′ h → Rel.Late R₀ N h)
              pp = rel-put-pull R₀ le (src-row N′ m) (subst (λ z → Rel.Put R₀ N′ z l₀) (X′.up-sub h) pu) cl₀
              late₀ = proj₂ (proj₂ (proj₂ pp))
              ne₀ : ¬ e₀ ≡ end
              ne₀ refl = false≢true (trans (sym ef) (endAt-I (P N′) r))
              ne₁ : ¬ unpin e₀ ≡ end
              ne₁ eq = ne₀ (unpin-end e₀ eq)
              r₀ : TR (P N) (h ⊕ [ sub q ]) (unpin e₀)
              r₀ = X.read-any (hot-still m (proj₁ pp) (proj₁ (proj₂ (proj₂ pp)))) qh
              ef₀ = X.end-off r₀ ne₁
              -- the source's row there, the same event at both cuts
              still : ∀ {e₁} → TR (S N′) h e₁ → TR (S N) h e₁
              still x′ = subst (TR (S N) h) (Rel.func R₀ (src-row N′ m) x′) (proj₁ pp)
              hid₀ : ∀ {e₁} → TR (S N) (up (h ⊕ [ sub q ])) e₁ → Unpinned e₁ → Rel.Late R₀ N (up (h ⊕ [ sub q ]))
              hid₀ {e₁} x₁ un = subst (Rel.Late R₀ N) (sym (X.up-sub h)) (late₀ (subst (Rel.Late R₀ N′) (X′.up-sub h)
                (hid (subst (λ z → TR (S N′) z e₀) (sym (X′.up-sub h)) (src-row N′ m))
                     (subst Unpinned (Rel.func R₀ (subst (λ z → TR (S N) z e₁) (X.up-sub h) x₁) (proj₁ pp)) un))))

    rd-stable : Stable Sp (λ N → TR (P N)) (λ N → TR (Q N)) φᵣ Putᵣ Lateᵣ rd-bd rd-bd*
    rd-stable = record
      { pull     = λ le x un nl cl → Two.pull le x un nl cl
      ; put-pull = λ le x pl cl → Two.put-pull le x pl cl
      ; pin-pull = λ _ x _ _ _ _ _ → ⊥-elim (rd-no-pin x) }
