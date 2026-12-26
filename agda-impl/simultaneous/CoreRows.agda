{-# OPTIONS --guardedness #-}

-- WHAT THE TOP'S PLUMBING KEEPS OF THE CORE.  Every row of the top lies in
-- the subscribe frame at one of eight fixed places, or under a row of the
-- core at one of seven fixed tails (`Placed`), so in that row's instant
-- and between it and the core's next.  Each core value is the top's, one
-- join down; each core row the run reaches shows one step down
-- (`cover`), until the completion; and the top ends just past where the
-- core does.
--
-- So the top's values are the core's, index for index, each at the same
-- rank, its instant left of values and over exactly when the core's is,
-- and one ends exactly when the other does.  No lawfulness of the core is
-- asked past what every program has.
module simultaneous.CoreRows where

open import Data.Bool using (Bool; true; false; T; not)
open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁺)
open import Data.List.Relation.Unary.All using (All; lookup) renaming ([] to []ᵉ; _∷_ to _∷ᵉ_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)

open import Tree using (Obs; scan; map)
open import denotation.Position using (Pos; Path; root; frame; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh; <ᵖ-split; <ᵖ-step)
open import denotation.EmissionSet using (EmissionSet; Ev; out; end; Few; Seen; enter; ⟦_⟧; hot; _≺_; _≼_; module Values; module Connecting; module Scan)
open import denotation.Read using (Visible)
open import denotation.Laws using (inv-⟦⟧; good-cons)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-absurd; ≺-ext; ≺→≼; ≼-refl; ≼-or-≻; ≼-split; ≼-≺-≺; ≺-≼-≺)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.Shows using (k-shows)
open import denotation.Laws.ShowsEv using (sk-⟦⟧)
open import denotation.Laws.Worlds using (Hots; Ok; InvAt; InvD; Lawful; _∪ʰ_; _⊑_; ok-step; ⊕-assoc)
open import simultaneous.Attribution using (Live; V; vrow)
open import simultaneous.Attributed using (module Past)
open import simultaneous.CombSent using (assoc³)
open import simultaneous.HeldConnect using (module ConnRun)
open import simultaneous.HeldTrigger using (≺-part)
open import simultaneous.HeldBeside using (sb₀)
open import simultaneous.HeldWrap using (closing; closerˢ)
open import simultaneous.InstEmit using (instEmit; value; mark; valuesOf; begin; stop; over; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed)
open import simultaneous.Instants using (triⁱ; ≺-instant; frame-least)
open import simultaneous.Layers using (at; at-func)
open import simultaneous.Listing using (listed; Listed; Listing)
open import simultaneous.Readings using (instantOf; parent; parent-snoc)
open import simultaneous.Relations using (stamp₀; Before; Rank; Left; Over; Exits; Spent)
open import simultaneous.Sends using (Wrap; w-done)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TopRows using (inst-ext; frame-first; failing; scan-row; module Top)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; marked; unfinished; wrapped; restamp)
open Values using (Nth; first; next)
open Equivalence using (to; from)

-- A restamp keeps what an emit carries.
restamp-vals : ∀ {A : Set} (c : Pos × IE A) (x : IE A) → valuesOf (proj₂ (restamp c x)) ≡ valuesOf x
restamp-vals c (instEmit (value _) _)         = refl
restamp-vals c (instEmit (mark begin) _)      = refl
restamp-vals c (instEmit (mark stop) _)       = refl
restamp-vals c (instEmit (mark over) _)       = refl
restamp-vals c (instEmit (mark outerOpen) _)  = refl
restamp-vals c (instEmit (mark outerClose) _) = refl
restamp-vals c (instEmit (mark laneStart) _)  = refl
restamp-vals c (instEmit (mark (laneDone _)) _) = refl
restamp-vals c (instEmit (mark burstEnd) _)   = refl
restamp-vals c (instEmit (mark outerDone) _)  = refl
restamp-vals c (instEmit (mark subscribed) _) = refl
restamp-vals c (instEmit (mark completed) _)  = refl

module Rows {A : Set} (s : Obs Timeline [] (IE A))
            (no-wrap  : ∀ {y m n} → enter (⟦ s ⟧ []ᵉ) (sb₀ ⊕ [ ix 1 ]) y (out (instEmit (mark m) n)) → ¬ Wrap m)
            (no-begin : ∀ {y n} → enter (⟦ s ⟧ []ᵉ) (sb₀ ⊕ [ ix 1 ]) y (out (instEmit (mark begin) n)) → (sb₀ ⊕ [ ix 1 ]) ⊑ y → ⊥) where

  open Top s no-wrap no-begin

  private
    ok₀ : Ok (Hots []ᵉ) sb₀
    ok₀ = tt , λ ()

    IF : ∀ {t : EmissionSet (IE A)} → Lawful t → InvD (Hots []ᵉ ∪ʰ t) (closing {A} (hot t))
    IF L = inv-⟦⟧ (closerˢ {A}) (hot _ ∷ᵉ []ᵉ) (good-cons L (λ ()))

    module CR = ConnRun D (closing {A}) Is IF sb₀ ok₀ (k-shows λ n → sk-⟦⟧ n s []ᵉ (λ ()) r (ok-step sb₀ ok₀))

  shift : Pos → Pos
  shift k = k ⊕ [ sub CC.sb ]

  -- Where the core ends at `c`: the completion, and the top's end.
  markAt endAt : Pos → Pos
  markAt c = CC.mpos (shift c)
  endAt c  = markAt c ⊕ [ last ]

  ----------------------------------------------------------------------
  -- Where the top's rows lie

  tails : List Path
  tails = (ix 0 ∷ []) ∷ (sub CC.sb ∷ []) ∷ (sub CC.sb ∷ ix 0 ∷ []) ∷ (sub CC.sb ∷ ix 1 ∷ ix 0 ∷ []) ∷ (sub CC.sb ∷ ix 1 ∷ last ∷ [])
        ∷ (sub CC.sb ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []) ∷ (sub CC.sb ∷ ix 1 ∷ ix 0 ∷ last ∷ []) ∷ []

  bases : List Pos
  bases = B.base ++ m₁ ∷ m₂ ∷ CC.base

  data Placed (y : Pos) : Set where
    based : y ∈ bases → Placed y
    near  : ∀ {k e} → S k e → ∀ {zs} → zs ∈ tails → y ≡ k ⊕ zs → Placed y

  private
    bases-frame : All (λ y → instantOf y ≡ frame) bases
    bases-frame = refl ∷ᵉ refl ∷ᵉ refl ∷ᵉ refl ∷ᵉ refl ∷ᵉ refl ∷ᵉ refl ∷ᵉ refl ∷ᵉ []ᵉ

    tails-under : ∀ k → All (λ zs → k ≺ (k ⊕ zs)) tails
    tails-under k = ≺-ext k _ ∷ᵉ ≺-ext k _ ∷ᵉ ≺-ext k _ ∷ᵉ ≺-ext k _ ∷ᵉ ≺-ext k _ ∷ᵉ ≺-ext k _ ∷ᵉ ≺-ext k _ ∷ᵉ []ᵉ

    under : ∀ k {zs} → zs ∈ tails → k ≺ (k ⊕ zs)
    under k m = lookup (tails-under k) m

    mark-pos : ∀ c → markAt c ≡ c ⊕ (sub CC.sb ∷ ix 1 ∷ ix 0 ∷ [])
    mark-pos c = assoc³ c (sub CC.sb) (ix 1) (ix 0)

    mark-ext : ∀ c l → markAt c ⊕ [ l ] ≡ c ⊕ (sub CC.sb ∷ ix 1 ∷ ix 0 ∷ l ∷ [])
    mark-ext c l = trans (cong (_⊕ [ l ]) (mark-pos c)) (⊕-assoc c (sub CC.sb ∷ ix 1 ∷ ix 0 ∷ []) [ l ])

    m0 : (ix 0 ∷ []) ∈ tails
    m0 = here refl

  -- Where the reading ends, the core does.
  cat-end : ∀ {c} → CC.R c end → Σ Pos λ c₀ → S c₀ end × c ≡ shift c₀
  cat-end y with HR.src-vis (proj₁ y) tt
  ... | c₀ , eq , (sc , _) = c₀ , sc , eq

  place-cat : ∀ {k e} → CC.C k e → Placed k
  place-cat (j , _) with CC.classify j
  ... | inj₁ m = based (∈-++⁺ʳ B.base (there (there m)))
  ... | inj₂ (_ , CC.src y _) with HR.src (proj₁ y)
  ...   | k , refl , _ , sk = near sk (there (here refl)) refl
  place-cat (j , _) | inj₂ (_ , CC.hnd y) with cat-end y
  ...   | c , sc , refl = near sc (there (there (here refl))) (⊕-assoc c [ sub CC.sb ] [ ix 0 ])
  place-cat (j , _) | inj₂ (_ , CC.mk y) with cat-end y
  ...   | c , sc , refl = near sc (there (there (there (here refl)))) (mark-pos c)
  place-cat (j , _) | inj₂ (_ , CC.fin y) with cat-end y
  ...   | c , sc , refl = near sc (there (there (there (there (here refl))))) (assoc³ c (sub CC.sb) (ix 1) last)

  place-conn : ∀ {k e} → R k e → Placed k
  place-conn (Connecting.body y , _)       = place-cat y
  place-conn (Connecting.burst y _ , _)    = near y m0 refl
  place-conn (Connecting.echo y _ _ _ , _) = near y m0 refl
  place-conn (Connecting.kept y _ _ _ , _) = near y m0 refl

  place-merge : ∀ {k e} → C k e → Placed k
  place-merge (j , _) with B.classify j
  ... | B.outer m = based (∈-++⁺ˡ m)
  ... | B.src y _ = place-conn y
  ... | B.fin y   = place-conn y
  ... | B.mk refl = based (∈-++⁺ʳ B.base (here refl))
  ... | B.sk refl = based (∈-++⁺ʳ B.base (there (here refl)))

  -- The cut's completion lies where the core ended.
  completion : ∀ {q x} → C q (out x) → T (not (unfinished x)) → Σ Pos λ c → S c end × q ≡ markAt c
  completion y na with failing na
  ... | _ , refl with core (fails-main y na)
  ...   | src z _     = ⊥-elim (no-wrap z w-done)
  ...   | done c eq _ with cat-end c
  ...     | c₀ , sc , refl = c₀ , sc , eq

  place-cut : ∀ {k e} → K.Tk k e → Placed k
  place-cut (K.pass y _ _ , _)   = place-merge y
  place-cut (K.step y _ , _)     = place-merge y
  place-cut (K.tend y _ , _)     = place-merge y
  place-cut (K.left y _ _ , _)   = place-merge y
  place-cut (K.fail y na _ _ , _) with completion y na
  ... | c , sc , refl = near sc (there (there (there (there (there (here refl)))))) (mark-ext c (ix 0))
  place-cut (K.stop y na _ , _) with completion y na
  ... | c , sc , refl = near sc (there (there (there (there (there (there (here refl))))))) (mark-ext c last)

  place : ∀ {k e} → X k e → Placed k
  place y with N.Mr.unmap y
  ... | _ , (Scan.sval ac , _) , refl with N.Sr.accv ac
  ...   | _ , _ , z , _ = place-cut z
  place y | _ , (Scan.sstep z , _) , refl = place-cut z
  place y | _ , (Scan.spin z , _) , refl  = place-cut z
  place y | _ , (Scan.send z , _) , refl  = place-cut z

  ----------------------------------------------------------------------
  -- Few rows

  nears : List Pos → List Pos
  nears []       = []
  nears (k ∷ ks) = L.map (k ⊕_) tails ++ nears ks

  in-nears : ∀ {k ks zs} → k ∈ ks → zs ∈ tails → (k ⊕ zs) ∈ nears ks
  in-nears {k} (here refl) z = ∈-++⁺ˡ (∈-map⁺ (k ⊕_) z)
  in-nears {ks = k′ ∷ _} (there m) z = ∈-++⁺ʳ (L.map (k′ ⊕_) tails) (in-nears m z)

  opaque
    -- Where few core rows lie before a core row, few of the plumbing's lie
    -- before anywhere under it.
    few-by : ∀ {Y : Set} {t : EmissionSet Y} → (∀ {y e} → t y e → Placed y) → ∀ {q e} → S q e → Few S q → ∀ zs → Few t (q ⊕ zs)
    few-by pl {q} sq (ks , cov) zs = bases ++ nears (q ∷ ks) , λ {y} ty lt → pick (pl ty) lt
      where
        pick : ∀ {y} → Placed y → y ≺ (q ⊕ zs) → y ∈ (bases ++ nears (q ∷ ks))
        pick (based m) _ = ∈-++⁺ˡ m
        pick (near {k} sk {ws} m refl) lt with ≼-or-≻ k q
        ... | inj₂ qk = ⊥-elim (≺-absurd {k ⊕ ws} {q ⊕ zs} lt (≺-trans {q ⊕ zs} {k} {k ⊕ ws} (HR.past zs sq sk qk) (under k m)))
        ... | inj₁ kq with ≼-split {k} {q} kq
        ...   | inj₁ kq′  = ∈-++⁺ʳ bases (in-nears {ks = q ∷ ks} (there (cov sk kq′)) m)
        ...   | inj₂ refl = ∈-++⁺ʳ bases (in-nears {ks = q ∷ ks} (here refl) m)

  ----------------------------------------------------------------------
  -- Where the completion lies

  -- A row of the reading shows, where few rows lie before one past it.
  body-seen : ∀ {k e w} → CC.C k e → Few R w → k ≺ w → R k e
  body-seen y Fw lt = Connecting.body y , CR.conn-seen Fw (Connecting.body y) lt

  -- The completion shows where few rows lie before a position past it.
  comp : ∀ {c w} → S c end → Few R w → markAt c ≺ w → R (markAt c) (out (marked completed))
  comp sc Fw lt = body-seen (CC.lift (CC.mk (HR.lift-vis sc tt))) Fw lt

  comp-fails : ∀ {c w} → S c end → Few R w → markAt c ≺ w → K.Failed w
  comp-fails {c} sc Fw lt = markAt c , marked completed , B.liftR (comp sc Fw lt) (λ ()) , tt , lt

  failed-end : ∀ {w} → K.Failed w → Σ Pos λ c → S c end × markAt c ≺ w
  failed-end (q , _ , y , na , lt) with completion y na
  ... | c , sc , refl = c , sc , lt

  c≺mark : ∀ c → c ≺ markAt c
  c≺mark c = subst (c ≺_) (sym (mark-pos c)) (≺-ext c _)

  mark≺end : ∀ c → markAt c ≺ endAt c
  mark≺end c = ≺-ext (markAt c) []

  -- One end of the core.
  one-end : ∀ {c c′} → S c end → S c′ end → c ≡ c′
  one-end {c} {c′} sc sc′ with ≼-split {c} {c′} (proper-vis sc′ sc tt)
  ... | inj₂ eq = eq
  ... | inj₁ lt = ⊥-elim (proper-vis sc sc′ tt lt)

  -- One step below a live core row, nothing has completed.
  unfailed : ∀ {k e} → S k e → Live S k → ¬ K.Failed (k ⊕ (ix 0 ∷ ix 0 ∷ []))
  unfailed {k} sk lv F with failed-end F
  ... | c , sc , lt with ≼-split {k} {c} (lv sc)
  ...   | inj₁ kc   = ≺-absurd {markAt c} {k ⊕ (ix 0 ∷ ix 0 ∷ [])} lt
                        (≺-trans {k ⊕ (ix 0 ∷ ix 0 ∷ [])} {c} {markAt c} (HR.past (ix 0 ∷ ix 0 ∷ []) sk sc kc) (c≺mark c))
  ...   | inj₂ refl = ≺-absurd {markAt k} {k ⊕ (ix 0 ∷ ix 0 ∷ [])} lt
                        (subst ((k ⊕ (ix 0 ∷ ix 0 ∷ [])) ≺_) (sym (mark-pos k)) (≺-part k (ix 0 ∷ []) (ix 1 ∷ ix 0 ∷ []) refl))

  -- Nor at a core value, one join down.
  value-before : ∀ {q x c} → S q (out x) → S c end → q ≺ c
  value-before {q} {c = c} sq sc with ≼-split {q} {c} (proper-vis sc sq tt)
  ... | inj₁ lt = lt
  ... | inj₂ refl with InvAt.func IS sq sc
  ...   | ()

  unfailed-value : ∀ {q x} → S q (out x) → ¬ K.Failed (shift q)
  unfailed-value {q} sq F with failed-end F
  ... | c , sc , lt = ≺-absurd {markAt c} {shift q} lt
                        (≺-trans {shift q} {c} {markAt c} (HR.past [ sub CC.sb ] sq sc (value-before sq sc)) (c≺mark c))

  ----------------------------------------------------------------------
  -- The core's rows, shown by the top

  opaque
    -- EACH CORE ROW SHOWS, one step down, while nothing has completed.
    cover : ∀ {w k e} → Few R w → ¬ K.Failed w → S k e → (k ⊕ [ ix 0 ]) ≺ w → Σ (Ev (IE A)) (X (k ⊕ [ ix 0 ]))
    cover {w} {k} Fw nF sk lt with CR.show-at sk alive
      where
        alive : ∀ {c} → CC.C c end → k ≺ c
        alive y with CC.end-row y
        ... | CC.src _ ne = ⊥-elim (ne refl)
        ... | CC.fin {c′} z with cat-end z
        ...   | c , sc , refl with ≼-or-≻ k c
        ...     | inj₁ kc = ≼-≺-≺ {k} {c} {CC.fpos (shift c)} kc
                              (≺-trans {c} {shift c} {CC.fpos (shift c)} (≺-ext c []) (CC.c≺f (shift c)))
        ...     | inj₂ ck = ⊥-elim (nF (comp-fails sc Fw (≺-trans {markAt c} {k} {w}
                              (subst (_≺ k) (sym (mark-pos c)) (HR.past (sub CC.sb ∷ ix 1 ∷ ix 0 ∷ []) sc sk ck))
                              (≺-trans {k} {k ⊕ [ ix 0 ]} {w} (≺-ext k []) lt))))
    ... | _ , x with B.lift-any (x , CR.conn-seen Fw x lt)
    ...   | _ , y = up-any (K.below nF y lt)

    -- A live core row with few before it does.
    cover-up : ∀ {k e} → S k e → Few S k → Live S k → Σ (Ev (IE A)) (X (k ⊕ [ ix 0 ]))
    cover-up {k} sk fk lv = cover (few-by place-conn sk fk (ix 0 ∷ ix 0 ∷ [])) (unfailed sk lv) sk (≺-part₀ k)
      where
        ≺-part₀ : ∀ k → (k ⊕ [ ix 0 ]) ≺ (k ⊕ (ix 0 ∷ ix 0 ∷ []))
        ≺-part₀ k = subst ((k ⊕ [ ix 0 ]) ≺_) (⊕-assoc k [ ix 0 ] [ ix 0 ]) (≺-ext (k ⊕ [ ix 0 ]) [])

    kept-un : ∀ {q} (x : IE A) → S q (out x) → T (unfinished x)
    kept-un x sq with unfinished x in eq
    ... | true  = tt
    ... | false with failing {x = x} (subst (λ b → T (not b)) (sym eq) tt)
    ...   | _ , refl = ⊥-elim (no-wrap sq w-done)

    -- EACH CORE VALUE IS THE TOP'S, one join down.
    val-up : ∀ {q x} → S q (out x) → Σ (IE A) λ x′ → X (shift q) (out x′) × valuesOf x′ ≡ valuesOf x
    val-up {q} {x} sq = shown (scan-row restamp stamp₀ (wrapped s) (K.up (K.pass (B.liftR rr (λ ())) (kept-un x sq) (unfailed-value sq))))
      where
        rr : R (shift q) (out x)
        rr = body-seen (CC.lift (CC.src (HR.lift-vis sq tt) (λ ()))) (few-by place-conn sq (few-vis sq tt) (sub CC.sb ∷ ix 0 ∷ []))
               (subst (shift q ≺_) (⊕-assoc q [ sub CC.sb ] [ ix 0 ]) (≺-ext (shift q) []))

        shown : (Σ (Pos × IE A) λ c → at (scan restamp stamp₀ (wrapped s)) (shift q) (out (restamp c x)))
              → Σ (IE A) λ x′ → X (shift q) (out x′) × valuesOf x′ ≡ valuesOf x
        shown (c , z) = _ , N.Mr.lift z , restamp-vals c x

    -- Each value of the top is the core's.
    val-down : ∀ {y x a} → X y (out x) → valuesOf x ≡ a ∷ [] → Σ Pos λ q → Σ (IE A) λ x₀ → y ≡ shift q × S q (out x₀) × valuesOf x₀ ≡ a ∷ []
    val-down {y} {x} {a} xy v with N.Mr.unmap xy
    ... | out _ , (Scan.sval ac , _) , refl with N.Sr.accv ac
    ...   | c , x₀ , z , eq = go (taken z)
      where
        v₀ : valuesOf x₀ ≡ a ∷ []
        v₀ = trans (sym (trans (cong (λ b → valuesOf (proj₂ b)) eq) (restamp-vals c x₀))) v

        no-mark : ∀ {m n} → x₀ ≡ instEmit (mark m) n → ⊥
        no-mark refl with v₀
        ... | ()

        go : Tops y x₀ → Σ Pos λ q → Σ (IE A) λ x₁ → y ≡ shift q × S q (out x₁) × valuesOf x₁ ≡ a ∷ []
        go (cut _ na _ _) = ⊥-elim (no-mark (proj₂ (failing na)))
        go (kept t _ _) with side t
        ... | told _ e = ⊥-elim (no-mark e)
        ... | main t′ with core t′
        ...   | done _ _ e     = ⊥-elim (no-mark e)
        ...   | src {q} sq eq′ = q , x₀ , eq′ , sq , v₀

    -- WHERE THE CORE ENDS, THE TOP DOES, just past it.
    end-up : ∀ {c} → S c end → X (endAt c) end
    end-up {c} sc = N.Mr.lift (N.Sr.toSc (Scan.send (K.up (K.stop (B.liftR rr (λ ())) tt nF))))
      where
        rr : R (markAt c) (out (marked completed))
        rr = comp sc (few-by place-conn sc (few-vis sc tt) (sub CC.sb ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []))
                     (subst (markAt c ≺_) (mark-ext c (ix 0)) (≺-ext (markAt c) []))

        nF : ¬ K.Failed (markAt c)
        nF F with failed-end F
        ... | c₁ , sc₁ , lt with one-end sc₁ sc
        ...   | refl = ≺-irrefl {markAt c} lt

    end-down : ∀ {y} → X y end → Σ Pos λ c → S c end × y ≡ endAt c
    end-down y with N.end-row y
    ... | K.tend z _ , _ = ⊥-elim (B-endless z)
      where
        B-endless : ∀ {k} → C k end → ⊥
        B-endless (j , _) with B.classify j
        ... | B.src _ ne = ne refl
    ... | K.stop z na _ , _ with completion z na
    ...   | c , sc , refl = c , sc , refl

  ----------------------------------------------------------------------
  -- Order

  past-end : ∀ {q e c} → S q e → S c end → q ≼ c → shift q ≺ endAt c
  past-end {q} {c = c} sq sc qc with ≼-split {q} {c} qc
  ... | inj₁ lt   = ≺-trans {shift q} {c} {endAt c} (HR.past [ sub CC.sb ] sq sc lt) (≺-trans {c} {markAt c} {endAt c} (c≺mark c) (mark≺end c))
  ... | inj₂ refl = ≺-trans {shift q} {markAt q} {endAt q} (CC.c≺m (shift q)) (mark≺end q)

  ≼-up : ∀ {q m e e′} → S q e → S m e′ → q ≼ m → shift q ≼ shift m
  ≼-up sq sm qm lt = qm (HR.reflect sm sq lt)

  ≼-down : ∀ {q m e e′} → S q e → S m e′ → shift q ≼ shift m → q ≼ m
  ≼-down sq sm qm lt = qm (HR.down sm sq lt)

  live-value : ∀ {q x} → S q (out x) → Live S q
  live-value sq sc = proper-vis sc sq tt

  live-up : ∀ {q e} → S q e → Live S q → Live X (shift q)
  live-up {q} sq lv xc with end-down xc
  ... | c , sc , refl = ≺→≼ {shift q} {endAt c} (past-end sq sc (lv sc))

  few-shift : ∀ {q x} → S q (out x) → Few X (shift q)
  few-shift sq = few-by place sq (few-vis sq tt) [ sub CC.sb ]

  -- A row of the top past a core value's is under a core row no earlier.
  above : ∀ {q k e e′ zs} → S q e → S k e′ → shift q ≺ (k ⊕ zs) → q ≼ k
  above {q} {k} {zs = zs} sq sk lt kq = ≺-absurd {shift q} {k ⊕ zs} lt (≺-trans {k ⊕ zs} {q} {shift q} (HR.past zs sk sq kq) (≺-ext q []))

  ----------------------------------------------------------------------
  -- Values, index for index

  VS VX : EmissionSet A
  VS = V valuesOf S
  VX = V valuesOf X

  v-up : ∀ {q a} → VS q (out a) → VX (shift q) (out a)
  v-up (vrow sq fx) with val-up sq
  ... | _ , xq , eq = vrow xq (trans eq fx)

  v-down : ∀ {y a} → VX y (out a) → Σ Pos λ q → y ≡ shift q × VS q (out a)
  v-down (vrow xy fx) with val-down xy fx
  ... | q , _ , eq , sq , fx₀ = q , eq , vrow sq fx₀

  v-row : ∀ {q a} → VS q (out a) → Σ (IE A) λ x → S q (out x)
  v-row (vrow sq _) = _ , sq

  private
    v≼-up : ∀ {q m a b} → VS q (out a) → VS m (out b) → q ≼ m → shift q ≼ shift m
    v≼-up {q} {m} vq vm = ≼-up {q} {m} (proj₂ (v-row vq)) (proj₂ (v-row vm))

    v≼-down : ∀ {q m a b} → VS q (out a) → VS m (out b) → shift q ≼ shift m → q ≼ m
    v≼-down {q} {m} vq vm = ≼-down {q} {m} (proj₂ (v-row vq)) (proj₂ (v-row vm))

    v≺-up : ∀ {q m a b} → VS q (out a) → VS m (out b) → q ≺ m → shift q ≺ shift m
    v≺-up vq vm = HR.down (proj₂ (v-row vq)) (proj₂ (v-row vm))

    v≺-down : ∀ {q m a b} → VS q (out a) → VS m (out b) → shift q ≺ shift m → q ≺ m
    v≺-down vq vm = HR.reflect (proj₂ (v-row vq)) (proj₂ (v-row vm))

  module NS = Nths VS

  nth-down : ∀ {i y a} → Nth VX i y a → Σ Pos λ q → y ≡ shift q × Nth VS i q a
  nth-down (first v least) with v-down v
  ... | q , refl , vs = q , refl , first vs λ {m} vm → v≼-down vs vm (least (v-up vm))
  nth-down (next n v lt nx) with nth-down n | v-down v
  ... | q₀ , refl , n₀ | q , refl , vs = q , refl , next n₀ vs (v≺-down (NS.nth-val n₀) vs lt) λ {m} vm qm →
    v≼-down vs vm (nx (v-up vm) (v≺-up (NS.nth-val n₀) vm qm))

  nth-up : ∀ {i q a} → Nth VS i q a → Nth VX i (shift q) a
  nth-up {q = q} (first v least) = first (v-up v) λ {m} vm → back (v-down vm)
    where
      back : ∀ {m b} → Σ Pos (λ k → m ≡ shift k × VS k (out b)) → shift q ≼ m
      back (_ , refl , vk) = v≼-up v vk (least vk)
  nth-up {q = q} (next {q = q₀} n v lt nx) = next (nth-up n) (v-up v) (v≺-up (NS.nth-val n) v lt) λ {m} vm lt′ → back (v-down vm) lt′
    where
      back : ∀ {m b} → Σ Pos (λ k → m ≡ shift k × VS k (out b)) → shift q₀ ≺ m → shift q ≼ m
      back (_ , refl , vk) lt′ = v≼-up v vk (nx vk (v≺-down (NS.nth-val n) vk lt′))

  ----------------------------------------------------------------------
  -- Ranks

  before-same : ∀ {q x i} → S q (out x) → Before X (shift q) i ⇔ Before S q i
  before-same {q} {i = i} sq = mk⇔ down′ up′
    where
      down′ : Before X (shift q) i → Before S q i
      down′ (ne , inj₁ fr) = (λ e → ne (trans e (sym (inst-ext q [ sub CC.sb ])))) , inj₁ fr
      down′ (ne , inj₂ (y , _ , xy , lt , refl)) with place xy
      ... | based m = (λ e → ne (trans e (sym (inst-ext q [ sub CC.sb ])))) , inj₁ (lookup bases-frame m)
      ... | near {k} {e} sk {zs} m refl = ne′ , inj₂ (k , e , sk , kq , sym (inst-ext k zs))
        where
          ne′ : instantOf (k ⊕ zs) ≢ instantOf q
          ne′ e = ne (trans e (sym (inst-ext q [ sub CC.sb ])))
          kq : k ≺ q
          kq with ≼-or-≻ q k
          ... | inj₂ lt′ = lt′
          ... | inj₁ qk with ≼-split {q} {k} qk
          ...   | inj₂ refl = ⊥-elim (ne′ (inst-ext q zs))
          ...   | inj₁ qk′  = ⊥-elim (≺-absurd {k ⊕ zs} {shift q} lt (≺-trans {shift q} {k} {k ⊕ zs} (HR.past [ sub CC.sb ] sq sk qk′) (under k m)))

      up′ : Before S q i → Before X (shift q) i
      up′ (ne , inj₁ fr) = (λ e → ne (trans e (inst-ext q [ sub CC.sb ]))) , inj₁ fr
      up′ (ne , inj₂ (k , _ , sk , kq , refl)) with cover-up sk fk lk
        where
          fk : Few S k
          fk = proj₁ (few-vis sq tt) , λ {j} y jk → proj₂ (few-vis sq tt) y (≺-trans {j} {k} {q} jk kq)
          lk : Live S k
          lk {c} sc = ≺→≼ {k} {c} (≺-trans {k} {q} {c} kq (value-before sq sc))
      ... | e , xk = (λ e → ne (trans e (inst-ext q [ sub CC.sb ])))
                   , inj₂ (k ⊕ [ ix 0 ] , e , xk , ≺-trans {k ⊕ [ ix 0 ]} {q} {shift q} (HR.past [ ix 0 ] sk sq kq) (≺-ext q []) , inst-ext k [ ix 0 ])

  rank-down : ∀ {q x n} → S q (out x) → Rank X (shift q) n → Rank S q n
  rank-down sq (is , ps , len , mem) = is , ps , len , λ {i} → mk⇔ (λ m → to (before-same sq) (to mem m)) (λ b → from mem (from (before-same sq) b))

  ----------------------------------------------------------------------
  -- The instant left

  left-down : ∀ {q x} → S q (out x) → Left valuesOf X (shift q) → Left valuesOf S q
  left-down {q} sq lf {k} sk qk ik with val-up sk
  ... | _ , xk , eq = trans (sym eq) (lf xk (HR.down sq sk qk) (trans (inst-ext k _) (trans ik (sym (inst-ext q _)))))

  left-up : ∀ {q x} → S q (out x) → Left valuesOf S q → Left valuesOf X (shift q)
  left-up {q} sq lf {y} {instEmit (mark _) _}  xy qy iy = refl
  left-up {q} sq lf {y} {instEmit (value _) _} xy qy iy with val-down xy refl
  ... | k , _ , refl , sk , fx = trans (sym fx) (lf sk (HR.reflect sq sk qy) (trans (sym (inst-ext k _)) (trans iy (inst-ext q _))))

  ----------------------------------------------------------------------
  -- The instant exited

  private
    program : Obs Timeline [] (IE A)
    program = map proj₂ (scan restamp stamp₀ (wrapped s))

    listX : Listing X
    listX = listed program

    module PX = Past {t = X} (at-func program) listX

    -- The end's exit.
    end-exits : ∀ {q x c} → S q (out x) → S c end → Exits X (shift q)
    end-exits {q} {c = c} sq sc =
      inj₁ (endAt c , end , ((end-up sc , live) , subst (Few X) (sym (mark-ext c last)) (few-by place sc (few-vis sc tt) _))
           , past-end sq sc (proper-vis sc sq tt) , inj₂ refl)
      where
        live : ∀ {y} → X y end → endAt c ≼ y
        live xy with end-down xy
        ... | c′ , sc′ , refl with one-end sc sc′
        ...   | refl = ≼-refl {endAt c}

    end-exitsˢ : ∀ {q x c} → S q (out x) → S c end → Exits S q
    end-exitsˢ {c = c} sq sc = inj₁ (c , end , ((sc , λ sc′ → proper-vis sc′ sc tt) , few-vis sc tt) , value-before sq sc , inj₂ refl)

  exits-up : ∀ {q x} → S q (out x) → Exits S q → Exits X (shift q)
  exits-up sq (inj₁ (c , _ , ((sc , _) , _) , _ , inj₂ refl)) = end-exits sq sc
  exits-up {q} sq (inj₁ (k , _ , ((sk , lk) , fk) , qk , inj₁ ne)) with cover-up sk fk lk
  ... | e , xk = inj₁ (k ⊕ [ ix 0 ] , e , ((xk , live) , few-by place sk fk [ ix 0 ])
                      , ≺-trans {shift q} {k} {k ⊕ [ ix 0 ]} (HR.past [ sub CC.sb ] sq sk qk) (≺-ext k [])
                      , inj₁ λ i → ne (trans (sym (inst-ext k _)) (trans i (inst-ext q _))))
    where
      live : ∀ {y} → X y end → (k ⊕ [ ix 0 ]) ≼ y
      live xy with end-down xy
      ... | c , sc , refl with ≼-split {k} {c} (lk sc)
      ...   | inj₁ kc   = ≺→≼ {k ⊕ [ ix 0 ]} {endAt c} (≺-trans {k ⊕ [ ix 0 ]} {c} {endAt c} (HR.past [ ix 0 ] sk sc kc)
                            (≺-trans {c} {markAt c} {endAt c} (c≺mark c) (mark≺end c)))
      ...   | inj₂ refl = ≺→≼ {k ⊕ [ ix 0 ]} {endAt k} (subst ((k ⊕ [ ix 0 ]) ≺_) (sym (mark-ext k last)) (≺-part k [] (ix 1 ∷ ix 0 ∷ last ∷ []) refl))
  exits-up {q} sq (inj₂ (ks , after)) = decide (PX.ends? L₀ (few-shift sq) cov)
    where
      L₀ : List Pos
      L₀ = bases ++ nears (q ∷ ks)

      cov : ∀ {y e} → X y e → shift q ≺ y → y ∈ L₀
      cov xy lt with place xy
      ... | based m = ∈-++⁺ˡ m
      ... | near {k} sk m refl with ≼-split {q} {k} (above sq sk lt)
      ...   | inj₂ refl = ∈-++⁺ʳ bases (in-nears {ks = q ∷ ks} (here refl) m)
      ...   | inj₁ qk   = ∈-++⁺ʳ bases (in-nears {ks = q ∷ ks} (there (proj₁ (after sk qk))) m)

      decide : (Σ Pos λ c → X c end) ⊎ (∀ {c} → X c end → shift q ≺ c → ⊥) → Exits X (shift q)
      decide (inj₁ (_ , xc)) = end-exits sq (proj₁ (proj₂ (end-down xc)))
      decide (inj₂ none) = inj₂ (L₀ , λ xy lt → cov xy lt , xy , λ xc → ⊥-elim (gone xc))
        where
          gone : ∀ {c} → X c end → ⊥
          gone xc with end-down xc
          ... | c , sc , refl = none xc (past-end sq sc (proper-vis sc sq tt))

  -- Where few of the top's rows lie before a position nothing has
  -- completed by, few of the core's do.
  few-down : ∀ {w} → Few X w → ¬ K.Failed w → Few R w
  few-down (ks , h) nF = B.few-CR (ks , λ y lt → h (proj₂ (up-any (K.below nF y lt))) lt)

  few-core : ∀ {w} → Few X w → ¬ K.Failed w → Few S w
  few-core {w} Fw nF = CR.conn-few FR late
    where
      FR : Few R w
      FR = few-down Fw nF

      late : ∀ {c} → CC.C c end → w ≼ c
      late y with CC.end-row y
      ... | CC.src _ ne = ⊥-elim (ne refl)
      ... | CC.fin z with cat-end z
      ...   | c , sc , refl with ≼-or-≻ w (markAt c)
      ...     | inj₁ le = ≺→≼ {w} {CC.fpos (shift c)} (≼-≺-≺ {w} {markAt c} {CC.fpos (shift c)} le (CC.m≺f (shift c)))
      ...     | inj₂ lt = ⊥-elim (nF (comp-fails sc FR lt))

  -- By a row of the top, the core has ended, or nothing has completed.
  settled : ∀ {y e} → X y e → Few X y → (Σ Pos λ c → S c end) ⊎ ¬ K.Failed y
  settled {y} xy (ks , few) = at₁ (proj₁ L) (proj₁ (proj₂ L)) (any-done (proj₁ L) λ m → cut-row (proj₂ (proj₂ (proj₂ L) m)))
    where
      w : Pos
      w = y ⊕ [ ix 0 ]

      Fw : Few X w
      Fw = y ∷ ks , λ {k} xk lt → pick k xk lt
        where
          pick : ∀ k {e} → X k e → k ≺ w → k ∈ (y ∷ ks)
          pick k xk lt with ≼-or-≻ k y
          ... | inj₂ yk = ⊥-elim (subst T (<ᵖ-step y k (to T-≡ yk)) lt)
          ... | inj₁ ky with ≼-split {k} {y} ky
          ...   | inj₁ ky′  = there (few xk ky′)
          ...   | inj₂ refl = here refl

      L : Listed X w
      L = listX Fw

      -- A row of the top is one of the cut's.
      cut-row : ∀ {k} → Σ (Ev (IE A)) (X k) → Σ (Ev (IE A)) (K.Tk k)
      cut-row (_ , xk) with N.Mr.unmap xk
      ... | _ , (Scan.sval ac , _) , refl = _ , proj₁ (proj₂ (proj₂ (N.Sr.accv ac)))
      ... | _ , (Scan.sstep z , _) , refl = _ , z
      ... | _ , (Scan.spin z , _) , refl  = _ , z
      ... | _ , (Scan.send z , _) , refl  = _ , z

      ended : ∀ {k n} → Tops k (instEmit (mark completed) n) → Σ Pos λ c → S c end
      ended (kept _ () _)
      ended (cut t na _ _) with completion (B.liftR t (λ ())) na
      ... | c , sc , _ = c , sc

      -- A first completion before the row would show by it.
      clear : ∀ {ls} → (∀ {k e} → X k e → k ≺ w → k ∈ ls)
            → (∀ {k n} → k ∈ ls → K.Tk k (out (instEmit (mark completed) n)) → ⊥) → ¬ K.Failed y
      clear cover′ none (f , _ , z , na , fy) = late (failing na) z na
        where
          late : ∀ {a} → (Σ Pos λ n → a ≡ instEmit (mark completed) n) → C f (out a) → T (not (unfinished a)) → ⊥
          late (n , refl) z na = none (cover′ (proj₂ (up-any kf)) fw) kf
            where
              z′ : R f (out (instEmit (mark completed) n))
              z′ = fails-main z na
              first′ : ¬ K.Failed f
              first′ (f′ , _ , z₁ , na₁ , lt) = ≺-irrefl {f} (subst (_≺ f) (one-done (fails-main z₁ na₁) z′ na₁ na) lt)
              kf : K.Tk (f ⊕ [ ix 0 ]) (out (instEmit (mark completed) n))
              kf = K.up (K.fail z na first′ tt)
              fw : (f ⊕ [ ix 0 ]) ≺ w
              fw with <ᵖ-split (f ⊕ [ ix 0 ]) y (<ᵖ-step f y (to T-≡ fy))
              ... | inj₁ lt = ≺-trans {f ⊕ [ ix 0 ]} {y} {w} (from T-≡ lt) (≺-ext y {ix 0} [])
              ... | inj₂ eq = subst (_≺ w) (sym eq) (≺-ext y {ix 0} [])

      at₁ : ∀ ls → (∀ {k e} → X k e → k ≺ w → k ∈ ls)
          → (Σ Pos λ k → k ∈ ls × Σ Pos λ n → K.Tk k (out (instEmit (mark completed) n)))
            ⊎ (∀ {k n} → k ∈ ls → K.Tk k (out (instEmit (mark completed) n)) → ⊥)
          → (Σ Pos λ c → S c end) ⊎ ¬ K.Failed y
      at₁ ls cover′ (inj₁ (_ , _ , _ , z)) = inj₁ (ended (taken z))
      at₁ ls cover′ (inj₂ none)            = inj₂ (clear cover′ none)

  exits-down : ∀ {q x} → S q (out x) → Exits X (shift q) → Exits S q
  exits-down sq (inj₁ (_ , _ , ((xc , _) , _) , _ , inj₂ refl)) = end-exitsˢ sq (proj₁ (proj₂ (end-down xc)))
  exits-down {q} sq (inj₁ (y , _ , ((xy , _) , fy) , qy , inj₁ ne)) with place xy
  ... | based m = ⊥-elim (≺-absurd {shift q} {y} qy (frame-first {y} {shift q} fr λ e → ne (trans fr (sym e))))
    where
      fr = lookup bases-frame m
  ... | near {k} {e} sk {zs} m refl with settled xy fy
  ...   | inj₁ (_ , sc) = end-exitsˢ sq sc
  ...   | inj₂ nF = inj₁ (k , e , ((sk , live) , (proj₁ FS , λ {j} sj jk → proj₂ FS sj (≺-trans {j} {k} {k ⊕ zs} jk (under k m)))) , qk , inj₁ ne′)
    where
      FS : Few S (k ⊕ zs)
      FS = few-core fy nF

      ne′ : instantOf k ≢ instantOf q
      ne′ i = ne (trans (inst-ext k zs) (trans i (sym (inst-ext q _))))

      qk : q ≺ k
      qk with ≼-split {q} {k} (above sq sk qy)
      ... | inj₁ lt   = lt
      ... | inj₂ refl = ⊥-elim (ne′ refl)

      live : Live S k
      live {c} sc ck = nF (comp-fails sc (few-down fy nF) (≺-trans {markAt c} {k} {k ⊕ zs}
        (subst (_≺ k) (sym (mark-pos c)) (HR.past (sub CC.sb ∷ ix 1 ∷ ix 0 ∷ []) sc sk ck)) (under k m)))
  exits-down {q} sq (inj₂ (ks , after)) = decide (PX.ends? ks (few-shift sq) λ xy lt → proj₁ (after xy lt))
    where
      decide : (Σ Pos λ c → X c end) ⊎ (∀ {c} → X c end → shift q ≺ c → ⊥) → Exits S q
      decide (inj₁ (_ , xc)) = end-exitsˢ sq (proj₁ (proj₂ (end-down xc)))
      decide (inj₂ none) = inj₂ (L.map parent ks , λ {k} sk qk → listed′ sk qk , sk , λ sc → ⊥-elim (gone sc))
        where
          gone : ∀ {c} → S c end → ⊥
          gone sc = none (end-up sc) (past-end sq sc (proper-vis sc sq tt))

          -- Finitely many rows in all.
          FX : ∀ w → Few X w
          FX w = proj₁ (few-shift sq) ++ shift q ∷ ks , λ {y} xy _ → pick y xy
            where
              pick : ∀ y {e} → X y e → y ∈ (proj₁ (few-shift sq) ++ shift q ∷ ks)
              pick y xy with ≼-or-≻ y (shift q)
              ... | inj₂ lt = ∈-++⁺ʳ (proj₁ (few-shift sq)) (there (proj₁ (after xy lt)))
              ... | inj₁ le with ≼-split {y} {shift q} le
              ...   | inj₁ lt   = ∈-++⁺ˡ (proj₂ (few-shift sq) xy lt)
              ...   | inj₂ refl = ∈-++⁺ʳ (proj₁ (few-shift sq)) (here refl)

          nF : ∀ w → ¬ K.Failed w
          nF w F = gone (proj₁ (proj₂ (failed-end F)))

          listed′ : ∀ {k e} → S k e → q ≺ k → k ∈ L.map parent ks
          listed′ {k} sk qk with cover {w = (k ⊕ [ ix 0 ]) ⊕ [ ix 0 ]} (few-down (FX _) (nF _)) (nF _) sk (≺-ext (k ⊕ [ ix 0 ]) [])
          ... | _ , xk = subst (_∈ L.map parent ks) (parent-snoc k (ix 0))
                           (∈-map⁺ parent (proj₁ (after xk (≺-trans {shift q} {k} {k ⊕ [ ix 0 ]} (HR.past [ sub CC.sb ] sq sk qk) (≺-ext k [])))))

  over-same : ∀ {q x} → S q (out x) → Over valuesOf X (just (shift q)) ⇔ Over valuesOf S (just q)
  over-same sq = mk⇔ (λ (lf , ex) → left-down sq lf , exits-down sq ex) (λ (lf , ex) → left-up sq lf , exits-up sq ex)

  -- One ends exactly when the other does.
  end-same : (Σ Pos λ c → X c end × Live X c) ⇔ (Σ Pos λ c → S c end × Live S c)
  end-same = mk⇔ down′ up′
    where
      down′ : (Σ Pos λ c → X c end × Live X c) → Σ Pos λ c → S c end × Live S c
      down′ (_ , xc , _) with end-down xc
      ... | c , sc , _ = c , sc , λ sc′ → proper-vis sc′ sc tt
      up′ : (Σ Pos λ c → S c end × Live S c) → Σ Pos λ c → X c end × Live X c
      up′ (c , sc , _) = endAt c , end-up sc , live
        where
          live : ∀ {y} → X y end → endAt c ≼ y
          live xy with end-down xy
          ... | c′ , sc′ , refl with one-end sc sc′
          ...   | refl = ≼-refl {endAt c}
