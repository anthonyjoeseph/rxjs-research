{-# OPTIONS --guardedness #-}

-- THE ELABORATED READER OF THE CONNECT'S HOT, OFF THE ELABORATED SOURCE:
-- it reads the annotated hot (`ReadRows`), whose rows are the elaborated
-- source's (`AnnRows`).  So a source row past the subscription is read at
-- its image under both readers (`at-image`), a placed one at its
-- placement (`at-put`); a shown reader row is a source value's or the end
-- (`q-shown`); and the reader ends where the source does (`rd-end-src*`,
-- `rd-ends*`).
module simultaneous.ElabRead where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using () renaming (zero to fzero)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; connected)
open import denotation.EmissionSet using (Ev; EmissionSet; out; skip; end; pin; _≺_; _≼_; shown; heard; ended; late)
open import denotation.Events using (Timeline; fresh)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Modulus using (≺→≼; ≼-refl; ≺-irrefl; ≺-≼-≺; ≼-or-≻; ≼-split)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-≼; ⊕-assoc)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import quickcheck.Tabled.Exact.Base using (sound; complete)
import simultaneous.AnnRows as AnnRows
import simultaneous.ReadRows as ReadRows
open import simultaneous.Attribution using (Shown; One)
open import simultaneous.HorizonTree using (Cut)
open import simultaneous.HotReader using (headOr; false≢true; module ReaderTab)
open import simultaneous.HotRows using (hot-ex)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.LaneEnd using (corr-end)
open import simultaneous.LaneEndSched using (emitAt)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.Readings using (instantOf)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.TableCorr using (OkAt; module Rel)
open import simultaneous.TableDen using (Admits; admits-ix; admits-step; tab-at; tab-func)
open import simultaneous.TableEnv using (EnvR; Heard; flat-ap; lw; lw*)
open import simultaneous.TableFlat using (module TabRows)
open import simultaneous.TableHot using (annZs; endZs; end-false; reader*; module ConnEnv)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TablePos using (Ren; _⊕ˡ_; ord-ext; ⊕-ˡ)
open import simultaneous.TableRows using (RjRow)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate)
open TabRows using (endAt; endAt-I; endsOf; ends-in; ends-tr; outAt; outAt-E; outAt-t)

private
  skip≢end : ∀ {X : Set} → ¬ skip {X} ≡ end
  skip≢end ()

  pin≢end : ∀ {X : Set} {r} → ¬ pin {X} r ≡ end
  pin≢end ()

-- A row the elaborated source does not show.
Mute : ∀ {X : Set} → Ev X → Set
Mute e = e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r

module ElabRead {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp₀) n′ (q q* : Pos) where
  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open ReaderTab n s ρ uρ ρι ρ* uρ* env p p* a a* Rs n′ q q*

  module Elab (ad* : Admits D*′ q*) (N : ℕ) where

    private
      ann : Obs Timeline Δ (AIE A)
      ann = annotate (elab ρι s)

      module An = AnnRows.Ann n (elab ρι s) uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) N
      module Rd = ReadRows.Read n′ (here refl) uρ*′ D*′ q* ad* N

      AC : EmissionSet (AIE A)
      AC = Cut n ann ρ* (p* ⊕ [ ix 1 ]) N

      H* : EmissionSet (AIE A)
      H* = Rows (hotOf (σ* N))

      R* : Pos
      R* = reader* p*

      hot← : ∀ {k e} → AC k e → (∀ {c} → AC c end → k ≼ c) → H* k e
      hot← x pr = complete (hot-ex n ann uρ* p* N) (x , pr)

      hot→ : ∀ {k e} → H* k e → AC k e
      hot→ m = proj₁ (sound (hot-ex n ann uρ* p* N) m)

      ad₂ : Admits (lw* env) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
      ad₂ = admits-ix (lw* env) 1 (admits-ix (lw* env) 1 a*)

      -- The annotation's end, one label chain under its source's.
      end-at : ∀ {c} → AC c end → Σ Pos λ w → TR (S* N) w end × c ≡ annEnd w
      end-at x = go (An.ann-to x)
        where
          go : ∀ {c} → An.AnnRow c end → Σ Pos λ w → TR (S* N) w end × c ≡ annEnd w
          go (An.a-end {w} y) = w , y , ⊕-assoc (w ⊕ [ sub R* ]) [ ix 1 ] [ last ]

      end-in : ∀ {w} → TR (S* N) w end → AC (annEnd w) end
      end-in {w} y = subst (λ z → AC z end) (⊕-assoc (w ⊕ [ sub R* ]) [ ix 1 ] [ last ]) (An.ann-end y)

    -- One end.
    one-end : ∀ {w w′} → TR (S* N) w end → TR (S* N) w′ end → w ≡ w′
    one-end = end-uniq (tab-at n (elab ρι s) uρ* (lw* env) ad₂ N)

    private
      ann-ends : ∀ {w} → TR (S* N) w end → ∀ {c} → AC c end → annEnd w ≼ c
      ann-ends {w} y xc with end-at xc
      ... | w′ , yw , refl with one-end y yw
      ...   | refl = ≼-refl {annEnd w}

      w⊑ : ∀ w → w ⊑ annEnd w
      w⊑ w = ⊑-trans (⊑-snoc⁺ w) (ix 1 ∷ last ∷ [] , refl)

      -- A source row no later than the source's end is read no later than
      -- the annotation's.
      past : ∀ {l e′} → TR (S* N) l e′ → (∀ {c} → TR (S* N) c end → l ≼ c) → ∀ {c} → AC c end → (l ⊕ [ sub R* ]) ≼ c
      past {l} y pr xc with end-at xc
      ... | w , yw , refl with ≼-split {l} {w} (pr yw)
      ...   | inj₂ refl = ⊑-≼ {l ⊕ [ sub R* ]} {annEnd l} (ix 1 ∷ last ∷ [] , refl)
      ...   | inj₁ lt   = ≺→≼ {l ⊕ [ sub R* ]} {annEnd w} (≺-≼-≺ {l ⊕ [ sub R* ]} {w} {annEnd w}
                            (ord-ext {l} {w} [ sub R* ] [] (flat-ap R₀ {M = N} y yw lt) lt) (⊑-≼ {w} {annEnd w} (w⊑ w)))

      func* : ∀ {l e e′} → TR (S* N) l e → TR (S* N) l e′ → e ≡ e′
      func* = tab-func n (elab ρι s) uρ* (lw* env) ad₂

      mute-off : ∀ {l e′} → TR (S* N) l e′ → (∀ {x} → ¬ e′ ≡ out x) → outAt (S* N) l ≡ false
      mute-off {l} y ne = go (outAt (S* N) l) refl
        where
          go : ∀ b → outAt (S* N) l ≡ b → b ≡ false
          go false _  = refl
          go true  eq = ⊥-elim (ne (func* y (proj₂ (outAt-E (S* N) eq))))

      -- its image, by whether it emits
      Im : Pos → Bool → Pos
      Im l b = if b then emitAt (under l) else under l

    -- A SOURCE ROW PAST THE SUBSCRIPTION IS READ AT ITS IMAGE: a value's
    -- emit, or a skip.
    at-image : ∀ {l e′} → TR (S* N) l e′ → ¬ e′ ≡ end → (∀ {c} → TR (S* N) c end → l ≼ c) → q* ≺ (l ⊕ [ sub R* ])
             → (Σ _ λ x → e′ ≡ out x × TR (Q N) (imgAt N l) (out x)) ⊎ (Mute e′ × TR (Q N) (imgAt N l) skip)
    at-image {l} {out x} y _ pr lt =
      inj₁ (x , refl , subst (λ b → TR (Q N) (Im l b) (out x)) (sym (outAt-t y)) (Rd.rd-emit (shown (hot← (proj₂ (An.ann-val y)) (past y pr)) tt lt)))
    at-image {l} {skip} y _ pr lt =
      inj₂ (inj₁ refl , subst (λ b → TR (Q N) (Im l b) skip) (sym (mute-off y (λ ()))) (Rd.rd-skip (shown (hot← (An.ann-skp y) (past y pr)) tt lt)))
    at-image {l} {pin r} y _ pr lt =
      inj₂ (inj₂ (r , refl) , subst (λ b → TR (Q N) (Im l b) skip) (sym (mute-off y (λ ()))) (Rd.rd-skip (shown (hot← (An.ann-pin y pr) (past y pr)) tt lt)))
    at-image {l} {end} _ ne _ _ = ⊥-elim (ne refl)

    -- The source's end: the reader's, past the subscription at the
    -- annotation's, else its own.
    at-end : ∀ {w} → TR (S* N) w end → q* ≺ annEnd w → TR (Q N) (annEnd w ⊕ [ sub q* ]) end
    at-end y lt = Rd.rd-end (ended (hot← (end-in y) (ann-ends y)) lt)

    own-end : ∀ {w} → TR (S* N) w end → annEnd w ≼ q* → TR (Q N) (q* ⊕ [ last ]) end
    own-end y le = Rd.rd-end (late (hot← (end-in y) (ann-ends y)) le)

    -- A PLACED SOURCE ROW IS READ AT ITS PLACEMENT.
    at-put : ∀ {l e′} → TR (S* N) l e′ → (∀ {c} → TR (S* N) c end → l ≼ c) → q* ≺ (l ⊕ˡ annZs (S* N) p* l) → Σ _ (TR (Q N) (putAt N l))
    at-put {l} {e′} y pr lt = by e′ refl
      where
        Pt : Bool → Bool → Pos
        Pt ae b = (l ⊕ˡ (sub R* ∷ endZs ae)) ⊕ˡ (sub q* ∷ (if b then ix 1 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ [] else []))

        img : ∀ b → Im l b ≡ Pt false b
        img true  = refl
        img false = refl

        val : ¬ e′ ≡ end → Σ _ (TR (Q N) (putAt N l))
        val ne = go (at-image y ne pr (subst (λ b → q* ≺ (l ⊕ˡ (sub R* ∷ endZs b))) ef lt))
          where
            ef : endAt (S* N) l ≡ false
            ef = end-false (S* N) (λ y′ → ne (func* y y′))
            at : imgAt N l ≡ putAt N l
            at = trans (img (outAt (S* N) l)) (cong (λ b → Pt b (outAt (S* N) l)) (sym ef))
            go : (Σ _ λ x → e′ ≡ out x × TR (Q N) (imgAt N l) (out x)) ⊎ (Mute e′ × TR (Q N) (imgAt N l) skip) → Σ _ (TR (Q N) (putAt N l))
            go (inj₁ (x , _ , z)) = _ , subst (λ m → TR (Q N) m (out x)) at z
            go (inj₂ (_ , z))     = _ , subst (λ m → TR (Q N) m skip) at z

        by : ∀ e → e′ ≡ e → Σ _ (TR (Q N) (putAt N l))
        by end eq = _ , subst (λ m → TR (Q N) m end) at (at-end ye (subst (q* ≺_) en lt))
          where
            ye : TR (S* N) l end
            ye = subst (TR (S* N) l) eq y
            en : l ⊕ˡ annZs (S* N) p* l ≡ annEnd l
            en = trans (cong (λ b → l ⊕ˡ (sub R* ∷ endZs b)) (endAt-I (S* N) ye)) (sym (⊕-ˡ (l ⊕ [ sub R* ]) (ix 1 ∷ last ∷ [])))
            at : annEnd l ⊕ [ sub q* ] ≡ putAt N l
            at = trans (cong (_⊕ [ sub q* ]) (sym en))
                   (cong (λ b → (l ⊕ˡ annZs (S* N) p* l) ⊕ˡ (sub q* ∷ (if b then ix 1 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ [] else []))) (sym (mute-off ye (λ ()))))
        by (out _) eq = val (λ e → out≢end (trans (sym eq) e))
        by skip    eq = val (λ e → skip≢end (trans (sym eq) e))
        by (pin _) eq = val (λ e → pin≢end (trans (sym eq) e))

    -- THE READER ENDS in its own subscribe, or one label under the
    -- annotation's end past the subscription, that end under its source's
    -- end: the annotation's concat ends its `of` past the source's reader.
    rd-end-src* : ∀ {c} → TR (Q N) c end
                → c ≡ q* ⊕ [ last ] × (∀ {w} → TR (S* N) w end → ¬ q* ≺ annEnd w)
                ⊎ Σ Pos λ w → TR (S* N) w end × q* ≺ annEnd w × c ≡ annEnd w ⊕ [ sub q* ]
    rd-end-src* y = go (Rd.rd-to y)
      where
        go : ∀ {c} → Rd.RdRow c end → c ≡ q* ⊕ [ last ] × (∀ {w} → TR (S* N) w end → ¬ q* ≺ annEnd w)
                                      ⊎ Σ Pos λ w → TR (S* N) w end × q* ≺ annEnd w × c ≡ annEnd w ⊕ [ sub q* ]
        go (Rd.r-end (shown _ () _))
        go (Rd.r-end (ended m lt)) with end-at (hot→ m)
        ... | w , yw , refl = inj₂ (w , yw , lt , refl)
        go (Rd.r-end (late {h} m le)) with end-at (hot→ m)
        ... | w , yw , refl = inj₁ (refl , λ {w′} yw′ lt → ≺-irrefl {q*} (≺-≼-≺ {q*} {annEnd w} {q*} (subst (λ z → q* ≺ annEnd z) (one-end yw′ yw) lt) le))

    -- So the elaborated source has ended, and there is one reader end.
    src-end : ∀ {c} → TR (Q N) c end → Σ Pos λ w → TR (S* N) w end
    src-end y = go (Rd.rd-to y)
      where
        go : ∀ {c} → Rd.RdRow c end → Σ Pos λ w → TR (S* N) w end
        go (Rd.r-end (shown _ () _))
        go (Rd.r-end (ended m _)) = let (w , yw , _) = end-at (hot→ m) in w , yw
        go (Rd.r-end (late m _))  = let (w , yw , _) = end-at (hot→ m) in w , yw

    one-q : ∀ {c c′} → TR (Q N) c end → TR (Q N) c′ end → c ≡ c′
    one-q = end-uniq (tab-at n′ (elab (ext ρι) (connected (here refl))) uρ*′ D*′ ad* N)

    -- EVERY READER ROW IS IN THE SUBSCRIPTION'S INSTANT, or a hot row's.
    q-inst : ∀ {m e} → TR (Q N) m e → instantOf m ≡ instantOf q* ⊎ Heard (ext ρι) ρ*′ N m
    q-inst y = go (Rd.rd-to y)
      where
        At : Pos → Set
        At m = instantOf m ≡ instantOf q* ⊎ Heard (ext ρι) ρ*′ N m

        rj : ∀ {k e} → Rd.Rj k e → ∀ zs → At (k ⊕ zs)
        rj (shown {h} m _ _) zs = inj₂ (fzero , h , _ , m , sym (trans (inst-⊕ (h ⊕ [ sub q* ]) zs) (inst-⊕ h [ sub q* ])))
        rj (heard {h} m _)   zs = inj₂ (fzero , h , _ , m , sym (trans (inst-⊕ (h ⊕ [ sub q* ]) zs) (inst-⊕ h [ sub q* ])))
        rj (ended {h} m _)   zs = inj₂ (fzero , h , _ , m , sym (trans (inst-⊕ (h ⊕ [ sub q* ]) zs) (inst-⊕ h [ sub q* ])))
        rj (late _ _)        zs = inj₁ (trans (inst-⊕ (q* ⊕ [ last ]) zs) (inst-⊕ q* [ last ]))

        go : ∀ {m e} → Rd.RdRow m e → At m
        go (Rd.r-emit {k} x)        = subst At (⊕-ˡ k (ix 1 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ [])) (rj x (ix 1 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ []))
        go (Rd.r-hid x _ _ zs refl) = rj x zs
        go (Rd.r-join x zs refl _)  = rj x zs
        go (Rd.r-end (ended {h} m _)) = inj₂ (fzero , h , _ , m , sym (inst-⊕ h [ sub q* ]))
        go (Rd.r-end (shown _ () _))
        go (Rd.r-end (late _ _))    = inj₁ (inst-⊕ q* [ last ])

    -- A SHOWN READER ROW is a source value's, at its image, or the end.
    q-shown : ∀ {m e′} → TR (Q N) m e′ → Shown (One valuesOf) e′
            → (Σ Pos λ l → Σ _ λ x → TR (S* N) l (out x) × q* ≺ (l ⊕ [ sub R* ]) × m ≡ imgAt N l × e′ ≡ out x) ⊎ e′ ≡ end
    q-shown y sh = go (Rd.rd-to y) sh
      where
        val : ∀ {h r x} → An.AnnRow h (out (r , just x)) → q* ≺ h
            → Σ Pos λ l → Σ _ λ x′ → TR (S* N) l (out x′) × q* ≺ (l ⊕ [ sub R* ]) × emitAt (h ⊕ [ sub q* ]) ≡ imgAt N l × out x ≡ out x′
        val (An.a-out {l} {x} yl) lt = l , x , yl , lt , cong (Im l) (sym (outAt-t yl)) , refl

        go : ∀ {m e′} → Rd.RdRow m e′ → Shown (One valuesOf) e′
           → (Σ Pos λ l → Σ _ λ x → TR (S* N) l (out x) × q* ≺ (l ⊕ [ sub R* ]) × m ≡ imgAt N l × e′ ≡ out x) ⊎ e′ ≡ end
        go (Rd.r-emit (shown m _ lt)) _     = inj₁ (val (An.ann-to (hot→ m)) lt)
        go (Rd.r-hid _ _ _ _ _) ()
        go (Rd.r-join _ _ _ (_ , refl)) (_ , ())
        go (Rd.r-end _) _                   = inj₂ refl

    ----------------------------------------------------------------------
    -- Its end, where the plain reader has ended

    module _ ⦃ ok₀ : OkAt Sp₀ N ⦄ where

      -- The plain hot ended, the elaborated reader has.
      hot-ends* : ∀ {h} → Rows (hotOf (σ N)) h end → Σ Pos λ c → TR (Q N) c end
      hot-ends* {h} m with ≼-or-≻ (annEnd (Rel.φ R₀ N h)) q*
      ... | inj₁ le = _ , own-end (corr-end (Rel.corr R₀ N) (src-row N m)) le
      ... | inj₂ lt = _ , at-end (corr-end (Rel.corr R₀ N) (src-row N m)) lt

      -- The plain reader ended, so has the elaborated one.
      rd-ends* : ∀ {k} → TR (P N) k end → TR (Q N) (headOr (q* ⊕ [ last ]) (endsOf (Q N))) end
      rd-ends* x = let (_ , y) = hot-ends* (proj₂ (hot-end (rd-row x))) in head (endsOf (Q N)) (ends-tr (Q N)) (ends-in (Q N) y)
        where
          hot-end : ∀ {k} → RjRow q (hotOf (σ N)) k end → Σ Pos λ h → Rows (hotOf (σ N)) h end
          hot-end (inj₁ (h , e₀ , m , _ , _ , ee)) = h , subst (Rows (hotOf (σ N)) h) (unpin-end e₀ (sym ee)) m
          hot-end (inj₂ (h , m , _))               = h , m

          head : ∀ cs → (∀ {c} → c ∈ cs → TR (Q N) c end) → ∀ {c} → c ∈ cs → TR (Q N) (headOr (q* ⊕ [ last ]) cs) end
          head (c ∷ _) f _ = f (here refl)
