{-# OPTIONS --guardedness #-}

-- A READER OF THE CONNECT'S HOT READS ITS ROWS (`rd-off`), AND SO ITS
-- ORDER FACTS (`Cut`): each row one label under a hot row, imaged one
-- label under its image, or the reader's own end; so ordered, linked,
-- cut and seated as the hot's rows are (`SrcReads`, `HotReads`).
module simultaneous.ReaderSeat where

open import Data.Bool using (Bool; true; false; T; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Tree using (Obs; connected)
open import denotation.EmissionSet using (end; out; pin; skip; Unpinned; _≺_)
open import denotation.Events using (Timeline)
open import denotation.Laws.Modulus using (≺-absurd; ≺-ext; ≺-irrefl; ≺-trans; ≺-≼-≺; ≼-or-≻; ≼-split)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼; ⊑-snoc⁺; ⊕-injʳ)
open import denotation.Position using (Pos; Label; ix; sub; last; cascade; _⊕_; _≟ᵖ_)
open import denotation.Up using (up; up-⊕)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.HorizonCorr using (Own)
open import simultaneous.HotOff using (Lone; OffHot; ReadAt; Shown; gone; laned)
open import simultaneous.HotReader using (false≢true; headOr; module ReaderTab)
open import simultaneous.HotReads using (module Reader; module Reading)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.PosDown using (Aside; as-ah; as-ext; as-from; down; lane-dn)
open import simultaneous.PosPinch using (ahead-pl)
open import simultaneous.Readings using (instantOf)
open import simultaneous.SrcReads using (module SrcReads)
open import simultaneous.TableCorr using (OkAt; module Rel; nl-ev)
open import simultaneous.TableDen using (Admits; Aligned; AlignedAt)
open import simultaneous.TableEnv using (EnvFrom; EnvR; EnvTo; Out; RestAt; lw; lw*; maps; shown-un)
open import simultaneous.TableFair using (Fair; Good; Hid; LinkedOn; PartsOf; Prior; Seated; lv-of; seat-of) renaming (under to lane-of)
open import simultaneous.TableFlat using (module TabRows)
open import simultaneous.TableHot using (annZs; endZs; reader*; module ConnEnv)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.TablePos using (Alike; Linked; Lvl; Order; Placed; Ren; Twin; _⊕ˡ_; ⊑-⊕ˡ; ⊕-ˡ; ⊕ˡ-++; ⊑-cmp; alike; alike-l; alike-r*;
  asRoot; asRow; cut; cut-put; inst-ˡ; lt-up; ord-ext; other; shownᵇ; twin-ext; ψ; π; ≺-ˡ)
open import simultaneous.TableRows using (RjRow; unpin)

open TabRows using (endAt; endAt-E; endAt-I; endsOf; ends-tr; outAt)

-- Ordered, timed and apart as another pair: cut alike with it.
twin-lvl : ∀ {u u* y y*} → Twin u u* y y* → Lvl u u* y y*
twin-lvl (o , i , a , _ , c , d) =
  Equivalence.to o , Equivalence.from o , mk⇔ (λ e → sym (Equivalence.to i (sym e))) (λ e → sym (Equivalence.from i (sym e))) , a , c , (λ u → ⊥-elim (d u))

-- One label under a pair, against the pair.
under-lvl : ∀ y y* {v v*} ws → Lvl (y ⊕ [ sub v ]) (y* ⊕ˡ (sub v* ∷ ws)) y y*
under-lvl y y* {v} {v*} ws =
    (λ lt → ⊥-elim (lt-up {y ⊕ [ sub v ]} {y} lt (⊑-snoc⁺ y)))
  , (λ lt → ⊥-elim (lt-up {y* ⊕ˡ (sub v* ∷ ws)} {y*} lt (⊑-⊕ˡ y* (sub v* ∷ ws))))
  , mk⇔ (λ _ → sym (inst-ˡ y* (sub v* ∷ ws))) (λ _ → sym (inst-ˡ y (sub v ∷ [])))
  , lt-up {y} {y ⊕ [ sub v ]} (≺-ext y [])
  , lt-up {y*} {y* ⊕ˡ (sub v* ∷ ws)} (≺-ˡ y* (sub v*) ws)
  , (λ _ → ⊑-snoc⁺ y)

-- Placed before a pair, and so before its descendants.
pl-down : ∀ {u u* y l} → u ≺ y → ¬ u ⊑ y → u* ≺ l → ¬ u* ⊑ l → ∀ ys ls → Placed u u* (y ⊕ˡ ys) (l ⊕ˡ ls)
pl-down {u} {u*} {y} {l} lt n lt* n* ys ls =
    (λ _ → ≺-≼-≺ {u*} {l} {l ⊕ˡ ls} lt* (⊑-≼ (⊑-⊕ˡ l ls)))
  , off lt n ys , off lt* n* ls
  , (λ _ → ≺-≼-≺ {u} {y} {y ⊕ˡ ys} lt (⊑-≼ (⊑-⊕ˡ y ys)))
  where
    off : ∀ {a b} → a ≺ b → ¬ a ⊑ b → ∀ zs → ¬ a ⊑ (b ⊕ˡ zs)
    off {a} {b} h ne zs le with ⊑-cmp {a} {b} {b ⊕ˡ zs} le (⊑-⊕ˡ b zs)
    ... | inj₁ ab = ne ab
    ... | inj₂ ba = lt-up {a} {b} h ba

-- A pair ahead of nothing and under nothing lies past what it is not
-- before.
as-past : ∀ {u u* y y*} → Aside u u* y y* → y ≺ u → y* ≺ u*
as-past {u} {u*} {y} {y*} (o , _ , _ , c , _) lt = other {u*} {y*} c (λ h → ≺-absurd {y} {u} lt (Equivalence.from o h))

module ReaderSeat {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp₀) (lk₀ : LinkedOn (maps env) ρ Sp₀ p p*) n′ (q q* : Pos) where
  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open ReaderTab n s ρ uρ ρι ρ* uρ* env p p* a a* Rs n′ q q*

  postulate
    -- the elaborated reader ends in its own subscribe, or one label
    -- under the annotation's end past the subscription, that end under
    -- its source's end: the annotation's concat ends its `of` past the
    -- source's reader
    rd-end-src* : Admits D*′ q* → ∀ N {c} → TR (Q N) c end
                → c ≡ q* ⊕ [ last ] × (∀ {w} → TR (S* N) w end → ¬ q* ≺ annEnd w)
                ⊎ Σ Pos λ w → TR (S* N) w end × q* ≺ annEnd w × c ≡ annEnd w ⊕ [ sub q* ]
    -- the plain reader ended, so has the elaborated one
    rd-ends*    : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → Aligned (Ψ′ Rs) ρ′ Sp q q* → LinkedOn (Ψ′ Rs) ρ′ Sp q q*
                → ∀ N ⦃ _ : OkAt Sp N ⦄ {k} → TR (P N) k end → TR (Q N) (headOr (q* ⊕ [ last ]) (endsOf (Q N))) end

  -- THE READER AT ONE CUT.
  module Cut {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*) (N : ℕ) ⦃ okN : OkAt Sp N ⦄ where

    instance
      ok₀ : OkAt Sp₀ N
      ok₀ = src-ok lk N

    open SrcReads n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀ N
    open ConnFair n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀ using (LiveS; ψσ; RS) renaming (zs to sz)

    t = TR (P N)
    Sole = Lone t q

    St : Seated (Ψ′ Rs) ρ′ N q q*
    St = seat-of lk N

    lkq : Linked q q*
    lkq = proj₁ (lk N)

    open Reading (Ψ′ Rs) ρ′ N (here refl) St lkq Sole

    ----------------------------------------------------------------------
    -- Its rows

    private
      -- One label under one row only.
      same-sub : ∀ {h h′} → h ⊕ [ sub q ] ≡ h′ ⊕ [ sub q ] → h ≡ h′
      same-sub {h} {h′} e = trans (sym (up-⊕ h (sub q))) (trans (cong up e) (up-⊕ h′ (sub q)))

      -- A row under a hot row: the hot row past the subscription.
      hot-past : ∀ {h e} → RjRow q (hotOf (σ N)) (h ⊕ [ sub q ]) e → q ≺ h
      hot-past (inj₁ (h′ , _ , _ , qh , kk , _)) = subst (q ≺_) (sym (same-sub kk)) qh
      hot-past {h} (inj₂ (_ , _ , _ , kk , _)) with ⊕-injʳ h q kk
      ... | ()

    -- off a live source row, imaged there one label on
    value : ∀ {h e k m} ws → Rows (hotOf (σ N)) h e → Unpinned e → ¬ Rel.Late R₀ N h → k ≡ h ⊕ [ sub q ] → m ≡ ψσ N h ⊕ˡ (sub q* ∷ ws) → Row k m
    value ws r un nl e e* = laned ws ((_ , r , un , nl) , refl) e e* (live-lies (_ , r , un , nl))

    -- The end of a hot past the subscription is the reader's, on both
    -- sides; of one before it, the reader's own is.
    end-row : ∀ {k} → t k end → RjRow q (hotOf (σ N)) k end → ∀ {c} → TR (Q N) c end → Row k c
    end-row _ (inj₁ (h , e₀ , m₀ , qh , kk , ee)) y = go (rd-end-src* ad* N y)
      where
        m₁ = subst (Rows (hotOf (σ N)) h) (unpin-end e₀ (sym ee)) m₀
        module ER = EndRow N ok₀ m₁
        go : ∀ {c} → c ≡ q* ⊕ [ last ] × (∀ {w} → TR (S* N) w end → ¬ q* ≺ annEnd w) ⊎ (Σ Pos λ w → TR (S* N) w end × q* ≺ annEnd w × c ≡ annEnd w ⊕ [ sub q* ]) → Row _ c
        go (inj₁ (_ , nq))              = ⊥-elim (nq ER.ye (proj₁ (ER.ann-lvl (cut (al (here refl) N) m₁ tt ER.nl₀)) qh))
        go (inj₂ (w , yw , _ , refl)) =
          value [] m₁ tt ER.nl₀ kk (cong (_⊕ [ sub q* ]) (trans (cong annEnd (ER.at-end yw)) (trans (⊕-ˡ ER.x (ix 1 ∷ last ∷ [])) (sym (ψ-end Rs N (src-row N m₁))))))
    end-row x (inj₂ (h , m₁ , nqh , kk , _)) y = go (rd-end-src* ad* N y)
      where
        module ER = EndRow N ok₀ m₁
        -- a hot ended before the reader shows it nothing else
        lone : Sole
        lone y′ with rd-row y′
        ... | inj₂ (_ , _ , _ , e , _)         = e
        ... | inj₁ (h′ , _ , m′ , qh′ , _ , _) = ⊥-elim (nqh (≺-≼-≺ {q} {h′} {h} qh′ (src-last m′ m₁)))
        go : ∀ {c} → c ≡ q* ⊕ [ last ] × (∀ {w} → TR (S* N) w end → ¬ q* ≺ annEnd w) ⊎ (Σ Pos λ w → TR (S* N) w end × q* ≺ annEnd w × c ≡ annEnd w ⊕ [ sub q* ]) → Row _ c
        go (inj₁ (eq , _))          = gone [ last ] (λ {_} {_} → lone) kk eq
        go (inj₂ (w , yw , qc , _)) = ⊥-elim (nqh (proj₁ (proj₂ (ER.ann-lvl (cut (al (here refl) N) m₁ tt ER.nl₀))) (subst (λ z → q* ≺ annEnd z) (ER.at-end yw) qc)))

    row : ∀ {k e} → t k e → Unpinned e → ¬ Lateᵣ N k → Row k (φᵣ N k)
    row {k} x un nl = go (endAt (P N) k) refl (rd-row x)
      where
        go : ∀ b → endAt (P N) k ≡ b → RjRow q (hotOf (σ N)) k _
           → Row k (if b then headOr (q* ⊕ [ last ]) (endsOf (Q N)) else imgAt N (Rel.φ R₀ N (up k)))
        go true  ek _ = let xe = endAt-E (P N) ek in end-row xe (rd-row xe) (rd-ends* ad ad* al lk N xe)
        go false ek (inj₁ (h , e₀ , r , _ , kk , ee)) =
          value (emitZs (outAt (S* N) φh)) r (proj₁ src) (proj₂ src) kk
            (trans (cong (λ z → imgAt N (Rel.φ R₀ N z)) (trans (cong up kk) (up-⊕ h (sub q))))
              (trans (img-ˡ N φh) (cong (_⊕ˡ (sub q* ∷ emitZs (outAt (S* N) φh))) (sym (ψ-val Rs N (src-row N r) ne)))))
          where
            φh  = Rel.φ R₀ N h
            src = rd-src kk ek r nl
            ne : ¬ e₀ ≡ end
            ne e0 = false≢true (trans (sym ek) (endAt-I (P N) (subst (t k) (trans ee (cong unpin e0)) x)))
        go false ek (inj₂ (_ , _ , _ , _ , ee)) = ⊥-elim (false≢true (trans (sym ek) (endAt-I (P N) (subst (t k) ee x))))

    put : ∀ {k e l} → t k e → Putᵣ N k l → Put k l
    put {k} x (_ , l₀ , pu₀ , y₀ , refl , ef , hid₀) = go (rd-row x)
      where
        go : RjRow q (hotOf (σ N)) k _ → Put k (putAt N l₀)
        go (inj₂ (_ , _ , _ , _ , ee)) = ⊥-elim (false≢true (trans (sym ef) (endAt-I (P N) (subst (t k) ee x))))
        go (inj₁ (h , e₀ , r , _ , refl , _)) = laned (emitZs (outAt (S* N) l₀)) hd refl refl (put-lies hd)
          where
            hid : ∀ {e} → TR (S N) h e → Unpinned e → Rel.Late R₀ N h
            hid x′ un = subst (Rel.Late R₀ N) (up-⊕ h (sub q)) (hid₀ (subst (λ z → TR (S N) z _) (sym (up-⊕ h (sub q))) x′) un)
            hd : Hidden h (l₀ ⊕ˡ annZs (S* N) p* l₀)
            hd = (e₀ , r) , (λ (_ , r′ , un , nl) → nl (hid (src-row N r′) un)) , l₀ , (subst (λ z → Rel.Put R₀ N z l₀) (up-⊕ h (sub q)) pu₀ , y₀) , hid , refl

    off : OffHot (Ψ′ Rs) ρ′ (here refl) N q q* t (φᵣ N) (Putᵣ N) (Lateᵣ N)
    off = record { rows = row ; puts = put }

    -- A put row is late.
    put-late : ∀ {k e l} → t k e → Putᵣ N k l → Lateᵣ N k
    put-late {k} x (_ , _ , _ , _ , _ , ef , hid) = ef , go (rd-row x)
      where
        go : RjRow q (hotOf (σ N)) k _ → (Σ Pos λ r → TR (S N) (up k) (pin r)) ⊎ Rel.Late R₀ N (up k)
        go (inj₂ (_ , _ , _ , _ , ee))        = ⊥-elim (false≢true (trans (sym ef) (endAt-I (P N) (subst (t k) ee x))))
        go (inj₁ (h , e₀ , r , _ , refl , _)) = of e₀ (subst (λ z → TR (S N) z e₀) (sym (up-⊕ h (sub q))) (src-row N r))
          where
            of : ∀ e → TR (S N) (up k) e → (Σ Pos λ r → TR (S N) (up k) (pin r)) ⊎ Rel.Late R₀ N (up k)
            of (pin r) y = inj₁ (r , y)
            of (out _) y = inj₂ (hid y tt)
            of skip    y = inj₂ (hid y tt)
            of end     y = inj₂ (hid y tt)

    ----------------------------------------------------------------------
    -- Its order facts

    private
      Ownᵣ : Pos → Set
      Ownᵣ = Own t (Lateᵣ N)

      own-row : ∀ {k} → Ownᵣ k → Row k (φᵣ N k)
      own-row (_ , x , un , nl) = row x un nl

    linked : ∀ {k e} → t k e → Unpinned e → ¬ Lateᵣ N k → Linked k (φᵣ N k)
    linked x un nl = read-linked shown (row x un nl)

    twin : ∀ {b u u*} → Fair (Ψ′ Rs) ρ′ N q q* b u u* → ∀ {k e} → t k e → Unpinned e → ¬ Lateᵣ N k → Order b u u* k (φᵣ N k)
    twin F x un nl = read-twin F (row x un nl)

    put-ahead : ∀ {u u*} → Fair (Ψ′ Rs) ρ′ N q q* asRow u u* → ∀ {k e l} → t k e → Putᵣ N k l → Aside k l u u*
    put-ahead F x pl = read-put F (put x pl)

    pair : ∀ {k k′} → Ownᵣ k → Ownᵣ k′ → ¬ k ≡ k′ → Twin k (φᵣ N k) k′ (φᵣ N k′)
    pair o o′ ne = two-rows St lkq Sole (λ so → ne (trans (so (proj₁ (proj₂ o))) (sym (so (proj₁ (proj₂ o′)))))) (own-row o) (own-row o′) ne

    put-pair : ∀ {k e l k′} → t k e → Putᵣ N k l → Ownᵣ k′ → Aside k l k′ (φᵣ N k′)
    put-pair x pl o@(_ , x′ , _ , nl) = put-row St lkq Sole (λ so → nl (subst (Lateᵣ N) (trans (so x) (sym (so x′))) (put-late x pl))) (put x pl) (own-row o)

    apart : ∀ {k k′ e e′} → t k e → t k′ e′ → Unpinned e → Unpinned e′ → ¬ Lateᵣ N k → ¬ Lateᵣ N k′ → ¬ k ≡ k′ → ¬ φᵣ N k ⊑ φᵣ N k′
    apart x x′ un un′ nl nl′ ne = let (_ , _ , _ , _ , c , _) = pair (_ , x , un , nl) (_ , x′ , un′ , nl′) ne in c

    put-apart : ∀ {k e l k′ e′} → t k e → Putᵣ N k l → t k′ e′ → Unpinned e′ → ¬ Lateᵣ N k′ → k ≺ k′ → ¬ l ⊑ φᵣ N k′ ⊎ l ≡ φᵣ N k′
    put-apart x pl x′ un nl _ = let (_ , _ , _ , c , _) = put-pair x pl (_ , x′ , un , nl) in inj₁ c

    put-past : ∀ {k e k′ e′ l} → t k e → T (shownᵇ e) → ¬ Lateᵣ N k → t k′ e′ → Putᵣ N k′ l → k ≺ k′ → φᵣ N k ≺ l
    put-past {k} {_} {k′} {_} {l} x sh nl x′ pl lt = as-past {k′} {l} {k} {φᵣ N k} (put-pair x′ pl (_ , x , shown-un sh , nl)) lt

    ----------------------------------------------------------------------
    -- It as another part

    private
      module R = Reader (Ψ′ Rs) ρ′ N (here refl) St lkq t (φᵣ N) (Putᵣ N) (Lateᵣ N) off

      clrd : ∀ {Keep} → R.Cleared Keep
      clrd = record { rows = λ zs zs* o _ → row-cleared St lkq Sole (own-row o) zs zs* ; puts = λ zs zs* x pl _ → put-cleared St lkq Sole (put x pl) zs zs* }

    fair-below : ∀ {y e} → t y e → Unpinned e → ¬ Lateᵣ N y → ∀ l ls l* ls*
               → PartsOf (Ψ′ Rs) ρ′ N t (φᵣ N) (Putᵣ N) (Lateᵣ N) (y ⊕ˡ (l ∷ ls)) (φᵣ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    fair-below {y} x un nl l ls l* ls* = R.read-below (_ , x , un , nl) l ls l* ls* 
      (λ {k} o ne → twin-ext {k} {φᵣ N k} {y} {φᵣ N y} [] [] (l ∷ ls) (l* ∷ ls*) (pair o (_ , x , un , nl) ne))
      (λ {k} {_} {l′} zs zs* x′ pl _ → as-ah (as-ext {k} {l′} {y} {φᵣ N y} zs zs* (l ∷ ls) (l* ∷ ls*) (put-pair x′ pl (_ , x , un , nl)))) clrd

    fair-apart : ∀ {w w*} → Good (Ψ′ Rs) ρ′ N q q* w w* → PartsOf (Ψ′ Rs) ρ′ N t (φᵣ N) (Putᵣ N) (Lateᵣ N) w w* (λ _ → ⊤)
    fair-apart G = R.read-apart G clrd

    own-seat : ∀ {y e} → t y e → Unpinned e → ¬ Lateᵣ N y → ∀ l ls l* ls* → Seated (Ψ′ Rs) ρ′ N (y ⊕ˡ (l ∷ ls)) (φᵣ N y ⊕ˡ (l* ∷ ls*))
    own-seat x un nl = let o = _ , x , un , nl in R.read-seat o (row-cleared St lkq Sole (own-row o) [] []) (row-set St lkq Sole (own-row o))

    put-roots : ∀ {y e e′ m} → t y e → Unpinned e → ¬ Lateᵣ N y → t y e′ → Putᵣ N y m → ∀ l ls l* ls*
              → ∀ {t′ c r r*} → instantOf y ≡ cascade t′ r c → instantOf m ≡ cascade t′ r* c → Fair (Ψ′ Rs) ρ′ N (y ⊕ˡ (l ∷ ls)) (φᵣ N y ⊕ˡ (l* ∷ ls*)) asRoot r r*
    put-roots x un nl x′ pl = R.read-roots (_ , x , un , nl) x′ pl

    ----------------------------------------------------------------------
    -- Cut alike

    private
      -- A shown source row is no pin and not late.
      off-late : ∀ {h} e₀ → TR (S N) h e₀ → T (shownᵇ e₀) → (Σ Pos λ r → TR (S N) h (pin r)) ⊎ Rel.Late R₀ N h → ⊥
      off-late e₀ y sh (inj₂ lt)       = nl-ev (Rel.corr R₀ N) y (λ { refl → sh }) lt
      off-late e₀ y sh (inj₁ (_ , y′)) = subst (λ z → T (shownᵇ z)) (Rel.func R₀ y y′) sh

    -- Under a hot row, the hot is cut as its rows are ordered; an older
    -- one as the source's row cuts it; the reader's own end, as the
    -- reader does.
    cuts : ∀ {k e} → t k e → T (shownᵇ e) → AlignedAt (Ψ′ Rs) ρ′ N k (φᵣ N k)
    cuts {k} {e} x sh = go (row x (shown-un sh) nl) (rd-row x)
      where
        nl : ¬ Lateᵣ N k
        nl (ef , lt) = of (rd-row x)
          where
            of : RjRow q (hotOf (σ N)) k e → ⊥
            of (inj₂ (_ , _ , _ , _ , ee))        = false≢true (trans (sym ef) (endAt-I (P N) (subst (t k) ee x)))
            of (inj₁ (h , e₀ , r , _ , kk , ee)) = off-late e₀ (src-row N r) (sh-un e₀ (subst (λ z → T (shownᵇ z)) ee sh))
                (subst (λ z → (Σ Pos λ r₀ → TR (S N) z (pin r₀)) ⊎ Rel.Late R₀ N z) (trans (cong up kk) (up-⊕ h (sub q))) lt)

        go : ∀ {m} → Row k m → RjRow q (hotOf (σ N)) k e → AlignedAt (Ψ′ Rs) ρ′ N k m
        go (gone ws _ refl refl) _ i = alike-r* (alike-l (al i N) last (λ _ _ ())) ws
        go rw@(laned {h} ws (lv , refl) refl refl _) rj (here refl) = alike ct pt (λ {y} {e₁} {v} {ys} → ln {y} {e₁} {v} {ys})
          where
            ct : ∀ {y e₁} → Rows (hotOf (σ N)) y e₁ → Unpinned e₁ → ¬ Rel.Late R₀ N y → Lvl (h ⊕ [ sub q ]) (ψσ N h ⊕ˡ (sub q* ∷ ws)) y (ψσ N y)
            ct {y} r un₁ nl₁ with y ≟ᵖ h
            ... | yes refl = under-lvl h (ψσ N h) ws
            ... | no ne    = twin-lvl {h ⊕ [ sub q ]} {ψσ N h ⊕ˡ (sub q* ∷ ws)} {y} {ψσ N y}
                               (twin-ext {h} {ψσ N h} {y} {ψσ N y} [ sub q ] (sub q* ∷ ws) [] [] (pair-rows lv (_ , r , un₁ , nl₁) (λ eq → ne (sym eq))))
            pt : ∀ {y e₁ l} → Rows (hotOf (σ N)) y e₁ → π (srcMap Rs N) y l → Placed (h ⊕ [ sub q ]) (ψσ N h ⊕ˡ (sub q* ∷ ws)) y l
            pt {y} {_} {l} r pl@(_ , _ , hid , _) = ahead-pl {y} {l} {h ⊕ [ sub q ]} {ψσ N h ⊕ˡ (sub q* ∷ ws)}
              (as-ah (as-ext {y} {l} {h} {ψσ N h} [] [] [ sub q ] (sub q* ∷ ws) (pair-puts ((_ , r) , (λ (_ , r′ , un , nl) → nl (hid (src-row N r′) un)) , pl) lv)))
            ln : ∀ {y e₁ v ys} → Rows (hotOf (σ N)) y e₁ → h ⊕ [ sub q ] ≡ y ⊕ˡ (sub v ∷ ys) → Σ Pos λ v* → Σ (List Label) λ ys* → ψσ N h ⊕ˡ (sub q* ∷ ws) ≡ ψσ N y ⊕ˡ (sub v* ∷ ys*)
            ln {y} {_} {v} {ys} r eq =
              lane-of (read-lanes shown rw) (here refl) {y} {v} {ys} (subst (LiveS N) (same-lane (sub q) [] {v} {ys} (proj₁ (proj₂ lv)) r eq) lv) eq
        go (laned {h} ws (lv , refl) kk refl _) (inj₂ (_ , _ , _ , kk′ , _)) (there j) = ⊥-elim (last≢ (⊕-injʳ h q (trans (sym kk) kk′)))
          where
            last≢ : ¬ sub q ≡ last
            last≢ ()
        go (laned {h} ws (lv , refl) refl refl _) (inj₁ (h₀ , e₀ , r , _ , kk , ee)) (there j) =
          subst (Alike _ _ (h ⊕ [ sub q ])) (⊕ˡ-++ (Rel.φ R₀ N h) (sz N h) (sub q* ∷ ws))
            (alike-r* (alike-l (RestAt.cuts RS N (src-row N (subst (λ z → Rows (hotOf (σ N)) z e₀) (sym (same-sub kk)) r)) (sh-un e₀ (subst (λ z → T (shownᵇ z)) ee sh)) j) (sub q)
              (λ y eq _ → old-row j (proj₁ (proj₂ lv)) y eq)) (sz N h L.++ (sub q* ∷ ws)))

    -- What cuts the hots before the reader cuts its rows so.
    seen-cut : ∀ {u u*} → AlignedAt (Ψ′ Rs) ρ′ N u u* → Lvl u u* q q* → u ≺ q → ∀ {k e} → t k e → Unpinned e → ¬ Lateᵣ N k → Lvl u u* k (φᵣ N k)
    seen-cut {u} {u*} au lv lt x un nl = go (row x un nl) (rd-row x)
      where
        go : ∀ {k m} → Row k m → RjRow q (hotOf (σ N)) k _ → Lvl u u* k m
        go (gone ws _ refl refl) _ = down {u} {u*} {q} {q*} lv lt (proj₁ lv lt) [ last ] ws
        go (laned {h} ws (lh , refl) refl refl _) rj =
          let c = cut (au (here refl)) (proj₁ (proj₂ lh)) (proj₁ (proj₂ (proj₂ lh))) (proj₂ (proj₂ (proj₂ lh)))
              uh = ≺-trans {u} {q} {h} lt (hot-past rj)
          in down {u} {u*} {h} {ψσ N h} c uh (proj₁ c uh) [ sub q ] (sub q* ∷ ws)

    seen-put : ∀ {u u*} → AlignedAt (Ψ′ Rs) ρ′ N u u* → Lvl u u* q q* → u ≺ q → ∀ {k e l} → t k e → Putᵣ N k l → Placed u u* k l
    seen-put {u} {u*} au (to , _ , _ , nq , nq* , _) lt x pl = go (put x pl) (rd-row x)
      where
        go : ∀ {k m} → Put k m → RjRow q (hotOf (σ N)) k _ → Placed u u* k m
        go (gone ws _ refl refl) _ = pl-down {u} {u*} {q} {q*} lt nq (to lt) nq* [ last ] ws
        go (laned {h} {h*} ws ((_ , r) , _ , pi) refl refl _) rj =
          let (to′ , n , n* , _) = cut-put (au (here refl)) r pi
              uh = ≺-trans {u} {q} {h} lt (hot-past rj)
          in pl-down {u} {u*} {h} {h*} uh n (to′ uh) n* [ sub q ] (sub q* ∷ ws)

    -- A hot in scope cut one way cuts its reader's puts so.
    puts-to : ∀ {z z*} → EnvTo (Ψ′ Rs) ρ′ N z z* → Fair (Ψ′ Rs) ρ′ N q q* asRoot z z* → ∀ {k e l} → t k e → Putᵣ N k l → k ≺ z → Prior l z*
    puts-to ec F x pl = put-to ec F (put x pl)

    puts-from : ∀ {X z z*} → EnvFrom X (Ψ′ Rs) ρ′ N z z* → Fair (Ψ′ Rs) ρ′ N q q* asRoot z z* → ∀ {k e l} → t k e → Putᵣ N k l → l ≺ z* → Prior k z ⊎ X
    puts-from ec F x pl = put-from ec F (put x pl)
