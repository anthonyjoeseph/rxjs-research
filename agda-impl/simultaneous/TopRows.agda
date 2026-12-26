{-# OPTIONS --guardedness #-}

-- THE ELABORATED RUN'S ROWS, READ DOWN TO THE CORE'S.  The top wraps the
-- elaborated core in a completion mark at its end, a subscribe mark
-- beside it, a cut past the completion, and a restamp.  So every row of
-- the top is a row of the core one join down, the completion under the
-- core's end, or the subscribe mark at its one position `m₁`; and a row
-- the merge shows with no completion before it is the top's.
--
-- Generic in the core `s`: all that is asked of it is that it sends
-- neither of the top's own marks (`no-wrap`), and that it begins no
-- instant in its subscribe frame (`no-begin`).
module simultaneous.TopRows where

open import Data.Bool using (Bool; true; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using () renaming (here to hd; there to tl)
open import Data.List.Relation.Unary.All using () renaming ([] to []ᵉ; _∷_ to _∷ᵉ_)
open import Data.Maybe using (nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)

open import Tree using (Obs; scan; map)
open import denotation.Position using (Pos; root; frame; _≟ᵖ_; _≟ⁱ_; instant; _∙_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Ev; out; skip; end; pin; Few; Reach; enter; ⟦_⟧; hot; _≺_; at-out; at-skip; on-out; on-skip; module Op;
  module Merge; module Connecting; module Scan)
open import denotation.Read using (Run; _∷_; Visible) renaming ([] to []ʳ)
open import denotation.Laws using (inv-⟦⟧; good-cons)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-ext; ≼-or-≻; ≼-≺-≺)
open import denotation.Laws.Shows using (k-shows)
open import denotation.Laws.ShowsEv using (sk-⟦⟧)
open import denotation.Laws.Worlds using (Hots; InvAt; InvD; Lawful; W; W⁼; here; inW; step; timer; join; _∪ʰ_; _⊑_; ok-step; ⊑-refl; ⊑-trans; ⊕-identityʳ)
open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; stop; over; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed)
open import simultaneous.SObs using (SObs; plain; lone; module Elaborate)
open import simultaneous.Relations using (stamp₀)
open import simultaneous.Sends using (Wrap; w-sub; w-done; plain-sort)
open import simultaneous.Instants using (_≺ⁱ_; triⁱ; instant-≺; frame-least; frame-below)
open import simultaneous.Layers using (at; at-func; seen-at; run-row; run-past-end; scanRows; beside-lone; module ScanLayer; module LoneLayer)
open import simultaneous.Listing using (listed)
open import simultaneous.Relabel using (Same; same-mark; same-value)
open import simultaneous.Held using (same-restamp; no-binders; held-⟦⟧)
open import simultaneous.HeldFirst using (IH)
open import simultaneous.HeldScan using (module ScanBack)
open import simultaneous.HeldTake using (module TakeBack)
open import simultaneous.HeldBeside using (sb₀; besideˢ; beside; module Beside)
open import simultaneous.HeldTrigger using (≺-part; module Two)
open import simultaneous.HeldWrap using (completing-closed; closing; closerˢ; module Closing)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; marked; unfinished; completing; wrapped; restamp; elab)

------------------------------------------------------------------------
-- The frame

-- Steps keep the instant.
inst-ext : ∀ p zs → instant (p ⊕ zs) ≡ instant p
inst-ext (_ ∙ _) _ = refl

-- A FRAME ROW OF A WORLD UNDER NO HOT ROW lies under the subscription:
-- timers leave the frame, and a join lies under the row it joins.
mutual
  frame-under : ∀ {p y} → W (λ _ → ⊥) p y → instant y ≡ frame → p ⊑ y
  frame-under {p} (step {x} {l} w _) fr = ⊑-trans (frame-under⁼ w (trans (sym (inst-ext x [ l ])) fr)) ([ l ] , refl)
  frame-under (timer _ _ _ _) ()
  frame-under (join (inj₁ ()) _ _) _
  frame-under (join {h} {e} (inj₂ w) _ _) fr = ⊑-trans (frame-under w (trans (sym (inst-ext h [ sub e ])) fr)) ([ sub e ] , refl)

  frame-under⁼ : ∀ {p y} → W⁼ (λ _ → ⊥) p y → instant y ≡ frame → p ⊑ y
  frame-under⁼ {p} here    _  = [] , sym (⊕-identityʳ p)
  frame-under⁼     (inW w) fr = frame-under w fr

-- A frame row lies before every row of another instant.
frame-first : ∀ {k q} → instant k ≡ frame → instant q ≢ frame → k ≺ q
frame-first {k} {q} fk nq with triⁱ (instant k) (instant q)
... | inj₁ kq        = instant-≺ k q kq
... | inj₂ (inj₁ e)  = ⊥-elim (nq (trans (sym e) fk))
... | inj₂ (inj₂ qk) = ⊥-elim (frame-least (subst (instant q ≺ⁱ_) fk qk))

------------------------------------------------------------------------
-- The cut

-- Only the completion fails the cut.
failing : ∀ {A} {x : IE A} → T (not (unfinished x)) → Σ Pos λ n → x ≡ instEmit (mark completed) n
failing {x = instEmit (mark completed) n}    _ = n , refl
failing {x = instEmit (value _) _}         ()
failing {x = instEmit (mark begin) _}      ()
failing {x = instEmit (mark stop) _}       ()
failing {x = instEmit (mark over) _}       ()
failing {x = instEmit (mark outerOpen) _}  ()
failing {x = instEmit (mark outerClose) _} ()
failing {x = instEmit (mark laneStart) _}  ()
failing {x = instEmit (mark (laneDone _)) _} ()
failing {x = instEmit (mark burstEnd) _}   ()
failing {x = instEmit (mark outerDone) _}  ()
failing {x = instEmit (mark subscribed) _} ()

-- A completion, or not.
done? : ∀ {A} (e : Ev (IE A)) → (Σ Pos λ n → e ≡ out (instEmit (mark completed) n)) ⊎ (∀ {n} → e ≢ out (instEmit (mark completed) n))
done? (out (instEmit (mark completed) n))    = inj₁ (n , refl)
done? (out (instEmit (value _) _))         = inj₂ λ ()
done? (out (instEmit (mark begin) _))      = inj₂ λ ()
done? (out (instEmit (mark stop) _))       = inj₂ λ ()
done? (out (instEmit (mark over) _))       = inj₂ λ ()
done? (out (instEmit (mark outerOpen) _))  = inj₂ λ ()
done? (out (instEmit (mark outerClose) _)) = inj₂ λ ()
done? (out (instEmit (mark laneStart) _))  = inj₂ λ ()
done? (out (instEmit (mark (laneDone _)) _)) = inj₂ λ ()
done? (out (instEmit (mark burstEnd) _))   = inj₂ λ ()
done? (out (instEmit (mark outerDone) _))  = inj₂ λ ()
done? (out (instEmit (mark subscribed) _)) = inj₂ λ ()
done? skip                                 = inj₂ λ ()
done? end                                  = inj₂ λ ()
done? (pin _)                              = inj₂ λ ()

------------------------------------------------------------------------
-- A scan's row over its source's

-- Each value a run meets, the fold meets stepped.
scanned : ∀ {A B : Set} (f : B → A → B) {t : EmissionSet A} {c rx q a} b → Run t c rx → (q , out a) ∈ rx
        → Σ B λ b′ → (q , out (f b′ a)) ∈ scanRows f b rx
scanned f b (_ ∷ _) (hd refl) = b , hd refl
scanned f b (_∷_ {e = out a₁} _ run) (tl m) with scanned f (f b a₁) run m
... | b′ , m′ = b′ , tl m′
scanned f b (_∷_ {e = end} (((x , _) , _) , _) run) (tl m) with run-past-end x run
scanned f b (_∷_ {e = end} (((x , _) , _) , _) run) (tl ()) | refl
scanned f b (_∷_ {e = skip}  (_ , () , _) _) (tl _)
scanned f b (_∷_ {e = pin _} (_ , () , _) _) (tl _)

scan-row : ∀ {A B : Set} (f : B → A → B) z (s : Obs Timeline [] A) {q a} → at s q (out a) → Σ B λ b → at (scan f z s) q (out (f b a))
scan-row f z s x with reach s (simulated s) []ʳ (seen-at s x tt) tt tt
... | rs , m with ScanLayer.in-go f z (⟦ s ⟧ []ᵉ) root (at-func s) ScanLayer.none m
...   | sc , run , _ , _ , refl with scanned f z m (∈-++⁺ʳ rs (hd refl))
...     | b , i = b , proj₁ (run-row run i)

------------------------------------------------------------------------
-- The top over a core

module Top {A : Set} (s : Obs Timeline [] (IE A))
           (no-wrap  : ∀ {y m n} → enter (⟦ s ⟧ []ᵉ) (sb₀ ⊕ [ ix 1 ]) y (out (instEmit (mark m) n)) → ¬ Wrap m)
           (no-begin : ∀ {y n} → enter (⟦ s ⟧ []ᵉ) (sb₀ ⊕ [ ix 1 ]) y (out (instEmit (mark begin) n)) → (sb₀ ⊕ [ ix 1 ]) ⊑ y → ⊥) where

  D = ⟦ s ⟧ []ᵉ
  r = sb₀ ⊕ [ ix 1 ]

  Is : InvD (Hots []ᵉ) D
  Is = inv-⟦⟧ s []ᵉ (λ ())

  open Closing D sb₀ Is (tt , λ ()) (k-shows λ n → sk-⟦⟧ n s []ᵉ (λ ()) r (ok-step sb₀ (tt , λ ()))) using (S; IS; few-vis; proper-vis; module HR; module CC) public
  module B = Beside s (λ {w} {c} → completing-closed s sb₀ (tt , λ ()) {w} {c})
  open B using (C; R; m₁; m₂; base) public
  open LoneLayer (completing s) (marked subscribed) using (F)
  open Two root using (O; o₁)
  open Merge F O using (lane)

  -- The cut, and the restamp over it.
  module K = TakeBack true unfinished (beside s) root (inv-⟦⟧ (besideˢ s) []ᵉ (λ ()) root (tt , λ ()))
  module N = ScanBack restamp same-restamp stamp₀ (⟦ wrapped s ⟧ []ᵉ) root

  X : EmissionSet (IE A)
  X = N.Mr.M

  ----------------------------------------------------------------------
  -- The core's rows

  -- A row the completed core shows: the core's, one join down, or the
  -- completion past its end.
  data Core (k : Pos) (x : IE A) : Set where
    src  : ∀ {q} → S q (out x) → k ≡ q ⊕ [ sub CC.sb ] → Core k x
    done : ∀ {c} → CC.R c end → k ≡ CC.mpos c → x ≡ marked completed → Core k x

  core : ∀ {k x} → R k (out x) → Core k x
  core (Connecting.body y , _) with CC.row y
  ... | CC.mk c = done c refl refl
  ... | CC.src z _ with HR.src-vis (proj₁ z) tt
  ...   | q , eq , (y′ , _) = src y′ eq

  -- One completion.
  one-done : ∀ {k k′ x x′} → R k (out x) → R k′ (out x′) → T (not (unfinished x)) → T (not (unfinished x′)) → k ≡ k′
  one-done y y′ nx nx′ with failing nx | failing nx′
  ... | _ , refl | _ , refl with core y | core y′
  ...   | src z _     | _            = ⊥-elim (no-wrap z w-done)
  ...   | done _ _ _  | src z _      = ⊥-elim (no-wrap z w-done)
  ...   | done c refl _ | done c′ refl _ = cong CC.mpos (CC.uniq c c′)

  -- The completed core's frame rows lie under it, before the subscribe
  -- mark, with whatever lies under them.
  under-sb : ∀ {k e} → R k e → instant k ≡ frame → sb₀ ⊑ k
  under-sb y = frame-under (InvAt.world B.IS y)

  sb-m₁ : ∀ {k} → sb₀ ⊑ k → k ≺ m₁
  sb-m₁ (zs , refl) = ≺-part root {ix 0} {ix 1} (ix 1 ∷ zs) (ix 1 ∷ ix 0 ∷ []) refl

  -- The core begins no instant in the frame.
  begin-async : ∀ {k n} → R k (out (instEmit (mark begin) n)) → instant k ≢ frame
  begin-async y fr with core y
  ... | done _ _ ()
  ... | src {q} z refl = no-begin z (frame-under (InvAt.world (Is r (ok-step sb₀ (tt , λ ()))) z) (trans (sym (inst-ext q _)) fr))

  ----------------------------------------------------------------------
  -- The merge's rows

  data Side (k : Pos) (x : IE A) : Set where
    main : R k (out x) → Side k x
    told : k ≡ m₁ → x ≡ marked subscribed → Side k x

  side : ∀ {k x} → C k (out x) → Side k x
  side (j , _) with B.classify j
  ... | B.src y _ = main y
  ... | B.mk eq   = told eq refl

  fails-main : ∀ {k x} → C k (out x) → T (not (unfinished x)) → R k (out x)
  fails-main y nx with side y
  ... | main z      = z
  ... | told _ refl = ⊥-elim nx

  -- THE SUBSCRIBE MARK SHOWS where few rows lie before it.
  mark-row : Few C m₁ → C m₁ (out B.mkS)
  mark-row (ks , few) = lane o₁ tt ((at-out , [] , λ { at-out () _ ; (on-out at-skip) () _ ; (on-out (on-skip ())) _ _ }) , ≺-ext B.s₁ {ix 0} []) (λ ()) tt , ks ++ (base ++ m₁ ∷ m₂ ∷ []) , λ j lt _ → pick (B.classify j) lt
    where
      pick : ∀ {k e} → B.Row k e → k ≺ m₁ → k ∈ (ks ++ (base ++ m₁ ∷ m₂ ∷ []))
      pick (B.outer mb)    _  = ∈-++⁺ʳ ks (∈-++⁺ˡ mb)
      pick (B.src y ne)    lt = ∈-++⁺ˡ (few (B.liftR y ne) lt)
      pick (B.fin y)       lt = ∈-++⁺ˡ (few (B.liftE y) lt)
      pick (B.mk refl)     _  = ∈-++⁺ʳ ks (∈-++⁺ʳ base (hd refl))
      pick (B.sk refl)     _  = ∈-++⁺ʳ ks (∈-++⁺ʳ base (tl (hd refl)))

  ----------------------------------------------------------------------
  -- The top's rows

  -- A row of the top: a row of the merge kept, no completion before it,
  -- or the first completion, one step down.
  data Tops (k : Pos) (x : IE A) : Set where
    kept : C k (out x) → T (unfinished x) → ¬ K.Failed k → Tops k x
    cut  : ∀ {q} → R q (out x) → T (not (unfinished x)) → ¬ K.Failed q → k ≡ q ⊕ [ ix 0 ] → Tops k x

  taken : ∀ {k x} → K.Tk k (out x) → Tops k x
  taken (K.pass y t nF , _)   = kept y t nF
  taken (K.fail y t nF _ , _) = cut (fails-main y t) t nF refl

  top : ∀ {k x} → X k (out x) → Σ (IE A) λ x₀ → Tops k x₀ × Same x x₀
  top y with N.row y
  ... | x₀ , z , sm = x₀ , taken z , sm

  -- Every row of the cut is the top's.
  up : ∀ {k x} → K.Tk k (out x) → Σ (IE A) λ x′ → X k (out x′) × Same x′ x
  up {k} {x} y with scan-row restamp stamp₀ (wrapped s) y
  ... | c , z = _ , N.Mr.lift z , same-restamp c x

  up-any : ∀ {k e} → K.Tk k e → Σ (Ev (IE A)) (X k)
  up-any {e = out _} y = _ , proj₁ (proj₂ (up y))
  up-any {e = skip}  y = _ , N.Mr.lift (N.Sr.toSc (Scan.sstep y))
  up-any {e = pin _} y = _ , N.Mr.lift (N.Sr.toSc (Scan.spin y))
  up-any {e = end}   y = _ , N.Mr.lift (N.Sr.toSc (Scan.send y))

  -- The subscribe mark is met at `m₁`.
  sub-at : ∀ {k n} → X k (out (instEmit (mark subscribed) n)) → k ≡ m₁
  sub-at y with top y
  ... | _ , t , same-mark _ = go t
    where
      go : ∀ {k n} → Tops k (instEmit (mark subscribed) n) → k ≡ m₁
      go (cut _ () _ _)
      go (kept z _ _) with side z
      ... | told eq _ = eq
      ... | main w with core w
      ...   | src v _    = ⊥-elim (no-wrap v w-sub)
      ...   | done _ _ ()

  -- Every row but the completion lies before it.
  before-done : ∀ {k x kc n} → X k (out x) → (∀ {m} → x ≢ instEmit (mark completed) m) → X kc (out (instEmit (mark completed) n)) → k ≺ kc
  before-done {k} {x} {kc} y nx yc with top y | top yc
  ... | x₀ , t , sm | _ , tc , same-mark _ = go t tc
    where
      go : ∀ {n} → Tops k x₀ → Tops kc (instEmit (mark completed) n) → k ≺ kc
      go _ (kept _ () _)
      go (cut _ nk _ _) (cut _ _ _ _) with failing nk
      ... | _ , refl = ⊥-elim (no sm nx)
        where
          no : ∀ {x : IE A} {n} → Same {A} {A} x (instEmit (mark completed) n) → (∀ {m} → x ≢ instEmit (mark completed) m) → ⊥
          no (same-mark _) f = f refl
      go (kept _ _ nF) (cut {q} z nk _ refl) with ≼-or-≻ k q
      ... | inj₂ qk = ⊥-elim (nF (q , _ , B.liftR z (λ ()) , nk , qk))
      ... | inj₁ kq = ≼-≺-≺ {k} {q} {q ⊕ [ ix 0 ]} kq (≺-ext q [])

  -- A frame row but the subscribe mark lies before it.
  frame-m₁ : ∀ {k x} → X k (out x) → (∀ {m} → x ≢ instEmit (mark subscribed) m) → instant k ≡ frame → k ≺ m₁
  frame-m₁ {k} {x} y nx fr with top y
  ... | x₀ , cut {q} z _ _ refl , _ = sb-m₁ (⊑-trans (under-sb z (trans (sym (inst-ext q [ ix 0 ])) fr)) ([ ix 0 ] , refl))
  ... | x₀ , kept z _ _ , sm with side z
  ...   | main w      = sb-m₁ (under-sb w fr)
  ...   | told _ refl = ⊥-elim (no sm nx)
    where
      no : ∀ {x : IE A} {n} → Same {A} {A} x (instEmit (mark subscribed) n) → (∀ {m} → x ≢ instEmit (mark subscribed) m) → ⊥
      no (same-mark _) f = f refl

  -- A begin is no frame row.
  begin-late : ∀ {k n} → X k (out (instEmit (mark begin) n)) → instant k ≢ frame
  begin-late y with top y
  ... | _ , t , same-mark _ = go t
    where
      go : ∀ {k n} → Tops k (instEmit (mark begin) n) → instant k ≢ frame
      go (cut _ () _ _)
      go (kept z _ _) with side z
      ... | main w = begin-async w
      ... | told _ ()

  ----------------------------------------------------------------------
  -- The subscribe mark, or a completion before it

  -- A completion among the cut's listed rows, or none.
  any-done : ∀ ks → (∀ {k} → k ∈ ks → Σ (Ev (IE A)) (K.Tk k))
           → (Σ Pos λ k → k ∈ ks × Σ Pos λ n → K.Tk k (out (instEmit (mark completed) n)))
             ⊎ (∀ {k n} → k ∈ ks → K.Tk k (out (instEmit (mark completed) n)) → ⊥)
  any-done []       _ = inj₂ λ ()
  any-done (k ∷ ks) h with h (hd refl)
  ... | e , y with done? e
  ...   | inj₁ (n , refl) = inj₁ (k , hd refl , n , y)
  ...   | inj₂ nd with any-done ks (λ m → h (tl m))
  ...     | inj₁ (k′ , m , n , y′) = inj₁ (k′ , tl m , n , y′)
  ...     | inj₂ none = inj₂ λ { (hd refl) y′ → nd (at-func (wrapped s) y y′) ; (tl m) y′ → none m y′ }

  -- The mark, shown; and the run completed before it.
  Marked Finished : Set
  Marked   = Σ Pos λ n → X m₁ (out (instEmit (mark subscribed) n))
  Finished = Σ Pos λ k → Σ Pos λ n → X k (out (instEmit (mark completed) n)) × k ≺ m₁

  -- WHERE FEW ROWS LIE BEFORE A ROW PAST THE SUBSCRIBE MARK'S PLACE, the
  -- mark shows, or the run completed before it.
  sub-or-done : ∀ {b} → m₁ ≺ b → Few X b → Marked ⊎ Finished
  sub-or-done {b} mb (ks , few) = at₁ (proj₁ L) (proj₁ (proj₂ L)) (proj₂ (proj₂ L)) (any-done (proj₁ L) λ m → proj₂ (proj₂ (proj₂ L) m))
    where
      fK : Few K.Tk m₁
      fK = ks , λ {k} y lt → few (proj₂ (up-any y)) (≺-trans {k} {m₁} {b} lt mb)

      L : Σ (List Pos) λ ls → (∀ {k e} → K.Tk k e → k ≺ m₁ → k ∈ ls) × (∀ {k} → k ∈ ls → k ≺ m₁ × Σ (Ev (IE A)) (K.Tk k))
      L = listed (wrapped s) fK

      shown : (Σ (IE A) λ x′ → X m₁ (out x′) × Same x′ (marked subscribed)) → Marked
      shown (_ , x , same-mark _) = _ , x

      ended : ∀ {k n} → k ≺ m₁ → (Σ (IE A) λ x′ → X k (out x′) × Same {A} {A} x′ (instEmit (mark completed) n)) → Finished
      ended lt (_ , x , same-mark _) = _ , _ , x , lt

      -- None listed is none before: a first one would show a step down.
      clear : ∀ {ls} → (∀ {k e} → K.Tk k e → k ≺ m₁ → k ∈ ls)
            → (∀ {k n} → k ∈ ls → K.Tk k (out (instEmit (mark completed) n)) → ⊥) → ¬ K.Failed m₁
      clear cover none (f , a , y , na , fm) = late (failing na) y na
        where
          late : ∀ {a} → (Σ Pos λ n → a ≡ instEmit (mark completed) n) → C f (out a) → T (not (unfinished a)) → ⊥
          late (n , refl) y na = none (cover kf (sb-m₁ sf)) kf
            where
              z : R f (out (instEmit (mark completed) n))
              z = fails-main y na
              first : ¬ K.Failed f
              first (f′ , _ , y′ , na′ , lt) = ≺-irrefl {f} (subst (_≺ f) (one-done (fails-main y′ na′) z na′ na) lt)
              kf : K.Tk (f ⊕ [ ix 0 ]) (out (instEmit (mark completed) n))
              kf = K.up (K.fail y na first tt)
              sf : sb₀ ⊑ (f ⊕ [ ix 0 ])
              sf = ⊑-trans (under-sb z (frame-below {f} {m₁} fm refl)) ([ ix 0 ] , refl)

      at₁ : ∀ ls → (∀ {k e} → K.Tk k e → k ≺ m₁ → k ∈ ls) → (∀ {k} → k ∈ ls → k ≺ m₁ × Σ (Ev (IE A)) (K.Tk k))
          → (Σ Pos λ k → k ∈ ls × Σ Pos λ n → K.Tk k (out (instEmit (mark completed) n)))
            ⊎ (∀ {k n} → k ∈ ls → K.Tk k (out (instEmit (mark completed) n)) → ⊥)
          → Marked ⊎ Finished
      at₁ ls cover back (inj₁ (k , m , n , y)) = inj₂ (ended (proj₁ (back m)) (up y))
      at₁ ls cover back (inj₂ none)            = inj₁ (shown (up (K.up (K.pass (mark-row fC) tt nF))))
        where
          nF : ¬ K.Failed m₁
          nF = clear cover none
          fC : Few C m₁
          fC = proj₁ fK , λ y lt → proj₂ fK (K.below nF y lt) lt

  -- THE RUN ENDS ONLY PAST ITS COMPLETION.
  end-done : ∀ {k} → X k end → Σ Pos λ c → Σ Pos λ n → X c (out (instEmit (mark completed) n)) × c ≺ k
  end-done y with N.end-row y
  ... | K.tend z _ , _    = ⊥-elim (beside-lone (completing s) (marked subscribed) z)
  ... | K.stop z na nF , _ = past z na nF
    where
      shown : ∀ {q n} → (Σ (IE A) λ x′ → X (q ⊕ [ ix 0 ]) (out x′) × Same {A} {A} x′ (instEmit (mark completed) n))
            → Σ Pos λ c → Σ Pos λ n → X c (out (instEmit (mark completed) n)) × c ≺ (q ⊕ [ last ])
      shown {q} (_ , x , same-mark _) = q ⊕ [ ix 0 ] , _ , x , ≺-part q {ix 0} {last} [] [] refl

      past : ∀ {q a} → C q (out a) → T (not (unfinished a)) → ¬ K.Failed q
           → Σ Pos λ c → Σ Pos λ n → X c (out (instEmit (mark completed) n)) × c ≺ (q ⊕ [ last ])
      past {q} z na nF with failing na
      ... | n , refl = shown {q} (up (K.up (K.fail z na nF tt)))

------------------------------------------------------------------------
-- An elaborated core

-- The core: the elaborated program, unwrapped.
core-of : ∀ {A} → SObs [] A → Obs Timeline [] (IE A)
core-of o = elab (λ i → i) (plain o)

opaque
  core-held : ∀ {A} (o : SObs [] A) → IH nothing (λ i → i) (plain o)
  core-held o = held-⟦⟧ (λ i → i) (plain o)

-- It sends neither of the top's marks, and begins nothing in its burst.
core-wrap : ∀ {A} (o : SObs [] A) {y m n} → enter (⟦ core-of o ⟧ []ᵉ) (sb₀ ⊕ [ ix 1 ]) y (out (instEmit (mark m) n)) → ¬ Wrap m
core-wrap o = IH.sends (core-held o) []ᵉ [] (λ ()) no-binders plain-sort (sb₀ ⊕ [ ix 1 ]) (tt , λ ()) (tt , (λ ()) , tt , (tt , tt)) (λ ())
  (λ ()) (λ _ nw _ → nw) (λ _ → tt)

core-begin : ∀ {A} (o : SObs [] A) {y n} → enter (⟦ core-of o ⟧ []ᵉ) (sb₀ ⊕ [ ix 1 ]) y (out (instEmit (mark begin) n)) → (sb₀ ⊕ [ ix 1 ]) ⊑ y → ⊥
core-begin o y = IH.unlisted (core-held o) []ᵉ [] (λ ()) no-binders (sb₀ ⊕ [ ix 1 ]) (tt , λ ()) (tt , (λ ()) , tt , (tt , tt)) (λ ())
  y (inj₂ (⊑-refl (sb₀ ⊕ [ ix 1 ]) , λ ()))
