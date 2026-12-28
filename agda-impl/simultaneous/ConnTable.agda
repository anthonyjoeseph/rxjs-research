{-# OPTIONS --safe --guardedness #-}

-- THE CONNECT'S RECORD: the body's rows, then the source's one label
-- down, its subscribe burst as pins (`Conn.ConnTab`); the body read in
-- the scope the source's hot extends (`Conn.env′`), subscribed under the
-- connect's first label.
module simultaneous.ConnTable where

open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (Bool; true; false; T; if_then_else_; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe)
open import Data.Fin using () renaming (suc to fsuc)
open import Data.Nat using (ℕ; _+_; s≤s; z≤n)
open import simultaneous.ConnPos using (src-past; cut-body; if-t; if-f; if-t→; if-t←; if-f→; if-f←; any-in; key-row)
open import simultaneous.ConnOld using (module ConnOld; lk-tail)
open import simultaneous.OldReads using (module OldReads)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.Unit using (tt)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst; sym)
open import Relation.Nullary using (¬_; does)

open import Tree using (Obs; connect; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; end; skip; out; EmissionSet; Unpinned; pin; _≺_; _≼_; module Connecting)
open import denotation.Laws.Modulus using (≺-ext; ≺-≼-≺; ≺-trans; ≼-or-≻; ≼-refl; ≼-trans; ≺→≼; ≼-split)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼; ⊑-trans; ⊑-snoc⁺; ⊑-inside; inside-⊑; InvAt)
open import simultaneous.Cut using (hot-ex)
open import denotation.Laws.Count using (under-guard)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf; anyᵇ)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.Listing using (UncutEnv; listC; connected-wk; read-wk)
open import simultaneous.TableCorr using (Side; Rel; module Rel; OkAt; same; Corr; keys; in-keys)
open import simultaneous.TableKit using (Rows; TR; ends; M)
open import simultaneous.PosUnder using (T-not)
open import simultaneous.CutParts using (conn-tr→; conn-tr←)
open import simultaneous.OwnRows using (Own)
open import simultaneous.OverStill using (read-still)
open import simultaneous.ConnApart using (conn-apart)
open import denotation.Up using (up; up-⊕)
open import simultaneous.TablePos using (Ren; ψ; π; Tab; Tab*; Run; Run*; shownᵇ; Alike; alike; cut; cut-put; _⊕ˡ_; ⊑-⊕ˡ; ⊑ˡ-up)
open import simultaneous.TableDen using (HotsLive; Aligned; aligned-⊕; alignedAt-⊕; AlignedAt; Admits; admits-step; admits-wk; tab-at; drow)
open import denotation.Laws.Ticks using (w-mono⁼)
open import simultaneous.TableFair using (seat-of; lv-of; Hid; LinkedOn; Fair; fair-wk)
open import simultaneous.TableEnv using (RestAt; Out; out-at; HotR; HotOffR; off-at; hot-off; EnvR; envR; maps; lw; lw*; hot; World; hot-at)
open import simultaneous.TableFlat using (any-≟; module TabRows)
open import quickcheck.Tabled.Exact.Base using (complete; sound)
open import simultaneous.TableSide using (tab-side)
open import simultaneous.TableHot using (reader*; annZs; endZs; end-false; module ConnEnv)
open import simultaneous.ConnReader using (conn-hot; conn-hot-off)
open import simultaneous.HotOff using (OffHot)
open import simultaneous.AnnRows using (module Ann)
open import simultaneous.TableKit using (m-end)
open TabRows using (endAt; endAt-I; endAt-E)
open import simultaneous.PosDown using (before-lane; ext⇔; lvl-sub*; pl-sub*)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; passes; joinStep)

------------------------------------------------------------------------
-- The connect

-- THE CONNECT: the body subscribed under the connect's first label, in
-- the environment the source's hot extends.
module Conn {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*) where
  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*

  -- An old hot's elaborated reader lists as it did.
  old-reads : ∀ {X} (j : X ∈ Γ) n′ q* → Tab* n′ (ext ρι) (connected (there j)) ρ*′ q* ≡ Tab* n′ ρι (connected j) ρ* q*
  old-reads {X} j n′ q* = read-wk (3 +_) n′ (ρι (∈-map⁺ AIE j)) _ ρ* (λ x → proj₁ (proj₂ x)) (λ x → proj₂ (proj₂ x)) (joinStep {X}) (true , ([] , [])) q*

  -- An old hot is read as before; its rows cut the new hot alike.
  opaque
    old : ∀ {Sp₀} (Rs : Src Sp₀) → LinkedOn (maps env) ρ Sp₀ p p* → ∀ {X} (j : X ∈ Γ) → HotR (there j) ρ′ (ext ρι) ρ*′ (Ψ′ Rs) D′ D*′
    old Rs lk₀ j _ u* n′ q q* ad ad* {Sp} al lk = out-at (connected-wk (3 +_) n′ j (λ N → hotOf (σ N)) ρ q) (old-reads j n′ q*) (Out.rel O) (λ x → x)
      (λ {N} x → ⊥-elim (read-still (3 + N) n′ (connected (there (ρι (∈-map⁺ AIE j)))) (ρ*′ N) q* (s≤s (s≤s (s≤s z≤n))) tt x)) (record
      { linked    = RestAt.linked (Out.rest O)
      ; cuts      = cuts′
      ; seen      = λ N ⦃ o ⦄ al′ → RestAt.seen (Out.rest O) N (λ i → al′ (there i))
      ; apart     = RestAt.apart (Out.rest O)
      ; put-apart = RestAt.put-apart (Out.rest O)
      ; put-past  = RestAt.put-past (Out.rest O)
      ; twin      = λ N ⦃ o ⦄ F → RestAt.twin (Out.rest O) N (fair-wk {Ψ = Ψ′ Rs} {t = λ N′ → hotOf (σ N′)} {ρ = ρ} F)
      ; put-twin  = RestAt.put-twin (Out.rest O)
      ; put-ahead = λ N ⦃ o ⦄ F → RestAt.put-ahead (Out.rest O) N (fair-wk {Ψ = Ψ′ Rs} {t = λ N′ → hotOf (σ N′)} {ρ = ρ} F)
      ; pin-fair  = λ N ⦃ o ⦄ fr → RestAt.pin-fair (Out.rest O) N (fair-wk {Ψ = Ψ′ Rs} {t = λ N′ → hotOf (σ N′)} {ρ = ρ} fr)
      ; pin-own   = RestAt.pin-own (Out.rest O)
      ; fair-below = λ N t un nl → OldPart.below N (off N) t un nl
      ; fair-apart = λ N G → OldPart.apart N (off N) G
      ; own-seat  = λ N t un nl → OldPart.seat N (off N) t un nl
      ; put-roots = λ N t un nl t′ pl → OldPart.put-roots N (off N) t un nl t′ pl
      }) (λ h → let (i , r) = Out.hears O h in fsuc i , r)
      where
        O : Out n′ (connected j) ρ uρ ρι ρ* uρ* (maps env) Sp (lw env) (lw* env) q q*
        O = hot env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk)

        off : ∀ N ⦃ _ : OkAt Sp N ⦄ → OffHot (maps env) ρ j N q q* (TR (Tab n′ (connected j) ρ q N)) (Rel.φ (Out.rel O) N) (Rel.Put (Out.rel O) N) (Rel.Late (Out.rel O) N)
        off N = hot-off env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk) N

        module OldPart = OldReads.Record n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀ j n′ q q* (admits-wk hD ad) ad al lk O
        module OldCut = ConnOld n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀

        cuts′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Tab n′ (connected j) ρ q N) k e → T (shownᵇ e)
              → AlignedAt (Ψ′ Rs) ρ′ N k (Rel.φ (Out.rel O) N k)
        cuts′ N x sh (here refl) = OldCut.old-cut j n′ q q* (admits-wk hD ad) ad al lk O N x sh
        cuts′ N x sh (there i)   = RestAt.cuts (Out.rest O) N x sh i

    -- Its reader reads its rows as it did.
    old-off : ∀ {Sp₀} (Rs : Src Sp₀) (lk₀ : LinkedOn (maps env) ρ Sp₀ p p*) → ∀ {X} (j : X ∈ Γ) → HotOffR (there j) (Ψ′ Rs) D′ D*′ (old Rs lk₀ j)
    old-off Rs lk₀ j _ u* n′ q q* ad ad* {Sp} al lk N ⦃ o ⦄ = off-at (connected-wk (3 +_) n′ j (λ N → hotOf (σ N)) ρ q) (old-reads j n′ q*)
      (ConnOld.old-off n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀ j n′ q q* (admits-wk hD ad) ad al lk O N
        (hot-off env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk) N))
      where
        O : Out n′ (connected j) ρ uρ ρι ρ* uρ* (maps env) Sp (lw env) (lw* env) q q*
        O = hot env j uρ uρ* n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk)

  env′ : ∀ {Sp₀} → Src Sp₀ → Aligned (maps env) ρ Sp₀ p p* → LinkedOn (maps env) ρ Sp₀ p p* → EnvR ρ′ (ext ρι) ρ*′
  env′ Rs al₀ lk₀ = envR (Ψ′ Rs) D′ D*′ hots hots-off unended′
    where
      hots : ∀ {X} (i : X ∈ A ∷ Γ) → HotR i ρ′ (ext ρι) ρ*′ (Ψ′ Rs) D′ D*′
      hots (here refl) = conn-hot n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al₀ lk₀
      hots (there j)   = old Rs lk₀ j

      hots-off : ∀ {X} (i : X ∈ A ∷ Γ) → HotOffR i (Ψ′ Rs) D′ D*′ (hots i)
      hots-off (here refl) = conn-hot-off n s ρ uρ ρι ρ* uρ* env p p* a a* Rs al₀ lk₀
      hots-off (there j)   = old-off Rs lk₀ j

  -- The body's subscriptions cut the source's hot alike: the source sees
  -- the body's pair, before it and cutting it alike, cutting its rows
  -- alike; its images lie past the source, so under the annotation's
  -- reader they stay cut alike.
  conn-cut : ∀ {Sp} (Rs : Src Sp) → Aligned (maps env) ρ Sp p p* → LinkedOn (maps env) ρ Sp p p*
           → ∀ N ⦃ _ : OkAt Sp N ⦄ → Alike (Ψ′ Rs (here refl) N) (Rows (hotOf (σ N))) (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  conn-cut Rs al lk N = alike
    (λ {k} x un nl → lvl-sub* (cut seen (src-row N x) un nl) (src-past {p*} {Rel.φ (Out.rel Rs) N k} (Rel.after-φ (Out.rel Rs) {N} (src-row N x) un nl)) (annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* k))
    (λ { x (l , (pt , e′ , y) , _ , refl) → pl-sub* (cut-put seen (src-row N x) (pt , e′ , y)) (src-past {p*} {l} (Rel.after* (Out.rel Rs) y)) (annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l) })
    (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p ⊕ [ ix 1 ]} {k = k} {v = v} {ys = ys} (under-guard p (⊑-refl (p ⊕ [ ix 0 ]))) (Rel.after (Out.rel Rs) (src-row N x)) eq))
    where
      seen = RestAt.seen (Out.rest Rs) N (alignedAt-⊕ {Ψ = maps env} {ρ = ρ} (λ i → al i N) (ix 0) (ix 0) (λ ())) (cut-body p p*) (under-guard p (⊑-refl (p ⊕ [ ix 0 ])))

  ----------------------------------------------------------------------
  -- The connect's record

  P Q : ℕ → _
  P = Tab n (connect s b) ρ p
  Q = Tab* n ρι (connect s b) ρ* p*

  -- The body's tables.
  Bp : ℕ → Maybe (Tb.Listed B)
  Bp = Tab n b ρ′ (p ⊕ [ ix 0 ])

  -- Opaque: unfolded, it runs the body's listing wherever a row's
  -- image, put or lateness is compared.
  opaque
    isBody : ℕ → Pos → Bool
    isBody N y = anyᵇ (λ k → does (k ≟ᵖ y)) (keys (Bp N))

  -- The test reads the body's table alone, whatever the environment maps.
  opaque
    unfolding isBody
    isBody-is : ∀ N y → isBody N y ≡ anyᵇ (λ k → does (k ≟ᵖ y)) (keys (Bp N))
    isBody-is N y = refl

  -- THE CONNECT'S ROWS: the body's, then the source's own past the
  -- body's subscription, one label down, its subscribe burst as pins of
  -- the connect and the rest unsubscribed while the body runs.  A body
  -- row is imaged along the body's map; a source row at its annotated
  -- image, one label down, as the elaborated connect shows it.
  module ConnTab {Sp} (Rs : Src Sp) (Ob : Out n b ρ′ uρ′ (ext ρι) ρ*′ uρ*′ (Ψ′ Rs) Sp D′ D*′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]))
    (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    Rb : Rel Sp Bp (Tab* n (ext ρι) b ρ*′ (p* ⊕ [ ix 0 ])) (Run n b ρ′ (p ⊕ [ ix 0 ])) (Run* n (ext ρι) b ρ*′ (p* ⊕ [ ix 0 ]))
             (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
    Rb = Out.rel Ob

    RS : Rel Sp (Tab n s ρ (p ⊕ [ ix 1 ])) (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]))
             (Run n s ρ (p ⊕ [ ix 1 ])) (Run* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
    RS = Out.rel Rs

    σc : ℕ → EmissionSet A
    σc N = TR (Tab n s ρ (p ⊕ [ ix 1 ]) N)

    βc : ℕ → EmissionSet B
    βc N = TR (Bp N)

    -- The elaborated source's rows, and the elaborated body's.
    σe : ℕ → EmissionSet (IE A)
    σe N = TR (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N)

    βc* : ℕ → EmissionSet (IE B)
    βc* N = TR (Tab* n (ext ρι) b ρ*′ (p* ⊕ [ ix 0 ]) N)

    -- A source row's image: the hot's, under the annotation's reader.
    φσ : ℕ → Pos → Pos
    φσ N = ψ (srcMap Rs N)

    -- Where a source row is put: at its image, imaged; a late skip
    -- where the hot puts it; and a pin one label under its elaborated
    -- pin, as the annotation's connect echoes it.
    --
    -- DEAD ROUTE: a pin put where the hot puts it.  The annotation's reader
    --   lists a pin as a skip, so the elaborated pin lies under no reader's
    --   lane, and the connect's pin there corresponds to none.
    Pσ : ℕ → Pos → Pos → Set
    Pσ N k l = (l ≡ φσ N k × Own (σc N) (Rel.Late RS N) k)
             ⊎ (σc N k skip × Rel.Late RS N k × π (srcMap Rs N) k l)
             ⊎ (Σ Pos λ r → σc N k (pin r) × Σ Pos λ l₀ → Σ Pos λ r* → Rel.Put RS N k l₀ × σe N l₀ (pin r*) × l ≡ l₀ ⊕ [ ix 0 ])

    φ′ : ℕ → Pos → Pos
    φ′ N y = if isBody N y then Rel.φ Rb N y else ψ (srcMap Rs N) (up y) ⊕ [ ix 0 ]

    -- A body row put where the body puts it, on the body's elaborated
    -- row; a source row's first child, past the body's subscription, one
    -- label under where the source row is put.
    Put′ : ℕ → Pos → Pos → Set
    Put′ N y l = if isBody N y then Rel.Put Rb N y l × Σ _ (TR (Tab* n (ext ρι) b ρ*′ (p* ⊕ [ ix 0 ]) N) l)
                 else (Σ _ λ e → TR (P N) y e) × Σ Pos λ l₀ → Pσ N (up y) l₀ × l ≡ l₀ ⊕ [ ix 0 ]

    -- A body row is late as the body says; a source row's skip where the
    -- source's row is, past the subscribe burst, whose rows are pins.
    Late′ : ℕ → Pos → Set
    Late′ N y = if isBody N y then Rel.Late Rb N y
                else (Rel.Late (Out.rel Rs) N (up y) × T (not (inside (p ⊕ [ ix 1 ]) (up y))))

    -- The annotated source's rows.
    σc* : ℕ → EmissionSet (AIE A)
    σc* N = TR (listC (3 + N) n (annotate (elab ρι s)) (ρ* N) (p* ⊕ [ ix 1 ]))

    ct-conn→  : ∀ {N y e} → TR (P N) y e → Connecting.ConnT p (σc N) (βc N) y e
    ct-conn→ {N} {y} {e} = conn-tr→ n s b uρ p {N} {y} {e}

    ct-conn←  : ∀ {N y e} → Connecting.ConnT p (σc N) (βc N) y e → TR (P N) y e
    ct-conn← {N} {y} {e} = conn-tr← n s b uρ p {N} {y} {e}

    ct-conn*→ : ∀ {N y e} → TR (Q N) y e → Connecting.ConnT p* (σc* N) (βc* N) y e
    ct-conn*→ {N} {y} {e} = conn-tr→ n (annotate (elab ρι s)) (elab (ext ρι) b) uρ* p* {N} {y} {e}

    ct-conn*← : ∀ {N y e} → Connecting.ConnT p* (σc* N) (βc* N) y e → TR (Q N) y e
    ct-conn*← {N} {y} {e} = conn-tr← n (annotate (elab ρι s)) (elab (ext ρι) b) uρ* p* {N} {y} {e}

    -- A BODY ROW AND A SOURCE ROW'S FIRST CHILD LIE APART, each side.
    ct-apart-bs : ∀ {N y e k e₀} → βc N y e → σc N k e₀ → ¬ y ⊑ (k ⊕ [ ix 0 ]) × ¬ (k ⊕ [ ix 0 ]) ⊑ y
    ct-apart-bs = conn-apart ρ uρ (lw env) n s b p a hD uρ′ body-ad hD-row

    -- A body row is a body key; a source row's first child is not.
    opaque
      unfolding isBody

      body-true : ∀ {N y e} → βc N y e → isBody N y ≡ true
      body-true x = any-in (in-keys x)

      echo-false : ∀ {N k e₀} → σc N k e₀ → isBody N (k ⊕ [ ix 0 ]) ≡ false
      echo-false {N} {k} x with isBody N (k ⊕ [ ix 0 ]) in eq
      ... | false = refl
      ... | true  = ⊥-elim (proj₂ (ct-apart-bs (proj₂ (key-row (any-≟ eq))) x) (⊑-refl (k ⊕ [ ix 0 ])))

    -- A body row late as the body says; a source row's first child late
    -- where the source's row is, past the burst.
    ct-late-body : ∀ {N k e} → βc N k e → Rel.Late Rb N k → Late′ N k
    ct-late-body x l = if-t← (body-true x) l

    ct-late-echo : ∀ {N k e} → σc N k e → T (not (inside (p ⊕ [ ix 1 ]) k)) → Rel.Late RS N k → Late′ N (k ⊕ [ ix 0 ])
    ct-late-echo {N} {k} x nin l = if-f← (echo-false x) (subst (λ z → Rel.Late RS N z × T (not (inside (p ⊕ [ ix 1 ]) z))) (sym (up-⊕ k (ix 0))) (l , nin))

    ct-late-echo→ : ∀ {N k e} → σc N k e → Late′ N (k ⊕ [ ix 0 ]) → Rel.Late RS N k × T (not (inside (p ⊕ [ ix 1 ]) k))
    ct-late-echo→ {N} {k} x l = subst (λ z → Rel.Late RS N z × T (not (inside (p ⊕ [ ix 1 ]) z))) (up-⊕ k (ix 0)) (if-f→ (echo-false x) l)

    -- The body's rows lie past the connect.
    ct-body-after : ∀ {N c} → βc N c end → p ≺ c
    ct-body-after {N} {c} x = ≺-≼-≺ {p} {p ⊕ [ ix 0 ]} {c} (≺-ext p []) (Rel.after Rb x)

    ct-body-after* : ∀ {N c} → βc* N c end → p* ≺ c
    ct-body-after* {N} {c} x = ≺-≼-≺ {p*} {p* ⊕ [ ix 0 ]} {c} (≺-ext p* []) (Rel.after* Rb x)

    -- One map, the parts': a body row imaged as the body images it, a source
    -- row's first child one label under its annotated image.
    ct-φc-body : ∀ {N k e} → βc N k e → φ′ N k ≡ Rel.φ Rb N k
    ct-φc-body x = if-t (body-true x)

    ct-φc-echo : ∀ {N k e} → σc N k e → φ′ N (k ⊕ [ ix 0 ]) ≡ φσ N k ⊕ [ ix 0 ]
    ct-φc-echo {N} {k} x = trans (if-f (echo-false x)) (cong (λ z → ψ (srcMap Rs N) z ⊕ [ ix 0 ]) (up-⊕ k (ix 0)))

    -- AN OWN CONNECT ROW'S IMAGE LIES PAST THE CONNECT: its part's image
    -- lies past the part's subscription.
    ct-after-φ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → Unpinned e → ¬ Late′ N k → p* ≼ φ′ N k
    ct-after-φ {N} {k} x un nl with ct-conn→ x
    ... | Connecting.body bx =
      subst (p* ≼_) (sym (ct-φc-body bx))
        (≺→≼ {p*} {Rel.φ Rb N k} (≺-≼-≺ {p*} {p* ⊕ [ ix 0 ]} {Rel.φ Rb N k} (≺-ext p* []) (Rel.after-φ Rb bx un (λ l → nl (ct-late-body bx l)))))
    ... | Connecting.burst _ _      = ⊥-elim un
    ... | Connecting.kept _ _ _ _   = ⊥-elim un
    ... | Connecting.echo {j} sx _ u₀ nin =
      subst (p* ≼_) (sym (ct-φc-echo sx))
        (≼-trans {p*} {Rel.φ RS N j} {φσ N j ⊕ [ ix 0 ]}
          (≼-trans {p*} {p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]} {Rel.φ RS N j}
            (⊑-≼ (⊑-trans (⊑-snoc⁺ p*) (⊑-snoc⁺ (p* ⊕ [ ix 1 ]))))
            (Rel.after-φ RS sx u₀ (λ l → nl (ct-late-echo sx nin l))))
          (⊑-≼ (⊑-trans (⊑-⊕ˡ (Rel.φ RS N j) (annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* j)) (⊑-snoc⁺ (φσ N j)))))

    -- A source row's first child put: at its image's first child, or
    -- under where the hot puts the row.
    echo-put : ∀ {N j e₀ l} → σc N j e₀ → Put′ N (j ⊕ [ ix 0 ]) l
             → Σ Pos λ j′ → Σ (Ev A) λ e′ → Σ Pos λ l₀ → σc N j′ e′ × j ⊕ [ ix 0 ] ≡ j′ ⊕ [ ix 0 ] × Pσ N j′ l₀ × l ≡ l₀ ⊕ [ ix 0 ]
    echo-put {N} {j} {e₀} x pu with proj₂ (if-f→ (echo-false x) pu)
    ... | l₀ , pl , eq = j , e₀ , l₀ , x , refl , subst (λ z → Pσ N z l₀) (up-⊕ j (ix 0)) pl , eq

    -- The connect's rows lie past it: the body's past its first label,
    -- the source's first children past its second.
    src-after : ∀ {N j e₀} → σc N j e₀ → p ≺ (j ⊕ [ ix 0 ])
    src-after {N} {j} x = ≺-trans {p} {j} {j ⊕ [ ix 0 ]} (≺-≼-≺ {p} {p ⊕ [ ix 1 ]} {j} (≺-ext p []) (Rel.after RS x)) (≺-ext j [])

    ct-rows-after  : ∀ {N k e} → Connecting.ConnT p (σc N) (βc N) k e → p ≺ k
    ct-rows-after {N} {k} (Connecting.body x) = ≺-≼-≺ {p} {p ⊕ [ ix 0 ]} {k} (≺-ext p []) (Rel.after Rb x)
    ct-rows-after (Connecting.burst x _)      = src-after x
    ct-rows-after (Connecting.echo x _ _ _)   = src-after x
    ct-rows-after (Connecting.kept x _ _ _)   = src-after x


    -- The body's ends are each other's images: an end is imaged at an end,
    -- and an elaborated end shown is one's image.
    ct-end→ : ∀ {N c} ⦃ _ : OkAt Sp N ⦄ → βc N c end → ¬ Rel.Late Rb N c × βc* N (Rel.φ Rb N c) end
    ct-end→ {N} x with Corr.row→ (Rel.corr Rb N) x tt
    ... | inj₁ ((e′ , y , m) , nl) = nl , subst (βc* N (Rel.φ Rb N _)) (proj₁ m tt) y
    ... | inj₂ (() , _)

    ct-end← : ∀ {N c*} ⦃ _ : OkAt Sp N ⦄ → βc* N c* end → Σ Pos λ c → βc N c end × ¬ Rel.Late Rb N c × c* ≡ Rel.φ Rb N c
    ct-end← {N} y with Corr.shown← (Rel.corr Rb N) y tt
    ... | k , e , eq , x , un , nl , m = k , subst (βc N k) (ends un m) x , nl , eq

    -- A CONNECT ROW'S PUT IS ITS PART'S: a body row's the body's, a source
    -- row's first child's one label under the source row's.
    ct-put-split : ∀ {N k e l} → Connecting.ConnT p (σc N) (βc N) k e → Put′ N k l
                 → (Σ (Ev B) λ e′ → βc N k e′ × Rel.Put Rb N k l)
                 ⊎ (Σ Pos λ j → Σ (Ev A) λ e′ → Σ Pos λ l₀ → σc N j e′ × k ≡ j ⊕ [ ix 0 ] × Pσ N j l₀ × l ≡ l₀ ⊕ [ ix 0 ])
    ct-put-split (Connecting.body x) pu         = inj₁ (_ , x , proj₁ (if-t→ (body-true x) pu))
    ct-put-split (Connecting.burst x _) pu      = inj₂ (echo-put x pu)
    ct-put-split (Connecting.echo x _ _ _) pu   = inj₂ (echo-put x pu)
    ct-put-split (Connecting.kept x _ _ _) pu   = inj₂ (echo-put x pu)

    -- AN UNPINNED SOURCE ROW IS THE HOT'S: only pins lie past the
    -- source's end (`InvAt.quiet`), and the hot lists the rest.
    ct-src-hot : ∀ {N k e} → σc N k e → Unpinned e → Rows (hotOf (σ N)) k e
    ct-src-hot {N} {k} {e} x un = complete (hot-ex n s uρ p N) (x , before)
      where
        before : ∀ {c} → σc N c end → k ≼ c
        before {c} xc with ≼-or-≻ k c
        ... | inj₁ le = le
        ... | inj₂ lt with InvAt.quiet (tab-at n s uρ (lw env) (admits-step (lw env) a) N) xc x lt
        ...   | _ , refl , _ = ⊥-elim un

    -- AN ELABORATED SOURCE ROW IS ANNOTATED: under the reader, its end at
    -- the annotation's; a pin past the end is not.
    AnnAt : ℕ → Pos → Set
    AnnAt N l = Σ (Ev (AIE A)) λ e → σc* N l e × Unpinned e

    ann-row : ∀ {N l e′} → σe N l e′ → (∀ {c} → σe N c end → l ≼ c)
            → AnnAt N (l ⊕ˡ annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l)
    ann-row {N} {l} {e′} y le = at e′ y
      where
        t* = Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N

        val : ∀ {e₀} → σe N l e₀ → ¬ e₀ ≡ end → AnnAt N (l ⊕ [ sub (reader* p*) ]) → AnnAt N (l ⊕ˡ annZs t* p* l)
        val y₀ ne = subst (λ c → AnnAt N (l ⊕ˡ (sub (reader* p*) ∷ endZs c))) (sym (end-false t* (λ yc → ne (Rel.func* RS y₀ yc))))

        at : ∀ e₀ → σe N l e₀ → AnnAt N (l ⊕ˡ annZs t* p* l)
        at (out _) y₀ = val y₀ (λ ()) (_ , proj₂ (Ann.ann-val n (elab ρι s) uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) N y₀) , tt)
        at skip    y₀ = val y₀ (λ ()) (_ , Ann.ann-skp n (elab ρι s) uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) N y₀ , tt)
        at (pin _) y₀ = val y₀ (λ ()) (_ , Ann.ann-pin n (elab ρι s) uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) N y₀ (λ {c} → le {c}) , tt)
        at end     y₀ = subst (λ c → AnnAt N (l ⊕ˡ (sub (reader* p*) ∷ endZs c))) (sym (endAt-I t* y₀))
                          (_ , Ann.ann-end n (elab ρι s) uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) N y₀ , tt)

    -- The source's ends are each other's images.
    σ-end← : ∀ {N c*} ⦃ _ : OkAt Sp N ⦄ → σe N c* end → Σ Pos λ c → σc N c end × ¬ Rel.Late RS N c × c* ≡ Rel.φ RS N c
    σ-end← {N} y with Corr.shown← (Rel.corr RS N) y tt
    ... | k , e , eq , x , un , nl , m = k , subst (σc N k) (ends un m) x , nl , eq

    -- An unpinned source row lies at or before its end.
    σ-before : ∀ {N k e c} → σc N k e → Unpinned e → σc N c end → k ≼ c
    σ-before x un xc = proj₂ (sound (hot-ex n s uρ p _) (ct-src-hot x un)) xc

    -- So its image, and its placement, at or before the elaborated end.
    σ-img-before : ∀ {N j e c*} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Unpinned e → ¬ Rel.Late RS N j → σe N c* end → Rel.φ RS N j ≼ c*
    σ-img-before {N} {j} x un nl yc with σ-end← yc
    ... | c , xc , nlc , refl with ≼-split {j} {c} (σ-before x un xc)
    ...   | inj₁ lt   = ≺→≼ {Rel.φ RS N j} {Rel.φ RS N c} (Corr.mono (Rel.corr RS N) x xc un tt nl nlc lt)
    ...   | inj₂ refl = ≼-refl {Rel.φ RS N j}

    σ-put-before : ∀ {N j l c*} ⦃ _ : OkAt Sp N ⦄ → σc N j skip → Rel.Put RS N j l → σe N c* end → l ≼ c*
    σ-put-before {N} {j} x pl yc with σ-end← yc
    ... | c , xc , nlc , refl with ≼-split {j} {c} (σ-before x tt xc)
    ...   | inj₁ lt   = Corr.put-before (Rel.corr RS N) x pl xc tt nlc lt
    ...   | inj₂ refl with Rel.func RS x xc
    ...     | ()

    -- An imaged row ends the source where its image ends the elaborated
    -- one, so both are annotated down one path.
    annZs-img : ∀ {N j e e′} → σc N j e → σe N (Rel.φ RS N j) e′ → Unpinned e → M e e′
              → annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* j ≡ annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* (Rel.φ RS N j)
    annZs-img {N} {j} {e} {e′} x y un m = cong (λ c → sub (reader* p*) ∷ endZs c) (at (endAt S* (Rel.φ RS N j)) refl)
      where
        S  = Tab n s ρ (p ⊕ [ ix 1 ]) N
        S* = Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N

        true≢false : ¬ true ≡ false
        true≢false ()

        at : ∀ c → endAt S* (Rel.φ RS N j) ≡ c → endAt S j ≡ c
        at true  eq = endAt-I S (subst (σc N j) (ends un (subst (M e) (Rel.func* RS y (endAt-E S* eq)) m)) x)
        at false eq = end-false S (λ xc → true≢false (trans (sym (endAt-I S* (subst (σe N (Rel.φ RS N j)) (m-end m (Rel.func RS x xc)) y))) eq))

    -- A SOURCE ROW'S IMAGE IS AN ANNOTATED ROW.
    φσ-row : ∀ {N j e} ⦃ _ : OkAt Sp N ⦄ → σc N j e → Unpinned e → ¬ Rel.Late RS N j → AnnAt N (φσ N j)
    φσ-row {N} {j} x un nl with Corr.row→ (Rel.corr RS N) x un
    ... | inj₂ (_ , lt , _) = ⊥-elim (nl lt)
    ... | inj₁ ((e′ , y , m) , _) = subst (λ zs → AnnAt N (Rel.φ RS N j ⊕ˡ zs)) (sym (annZs-img x y un m)) (ann-row y (λ yc → σ-img-before x un nl yc))

    -- An elaborated pin of the source is a pin of the annotated connect one
    -- label down: in its burst its own, past it the pin kept.
    pin-echo : ∀ {N l r*} → σe N l (pin r*) → Σ (Ev (AIE A)) (σc* N (l ⊕ [ ix 0 ]))
    pin-echo {N} {l} {r*} y = at (inside (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) l) refl
      where
        at : ∀ c → inside (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) l ≡ c → Σ (Ev (AIE A)) (σc* N (l ⊕ [ ix 0 ]))
        at true  eq = _ , Ann.ann-brs n (elab ρι s) uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) N y (subst T (sym eq) tt)
        at false eq = _ , Ann.ann-kep n (elab ρι s) uρ* (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) N y (subst (λ c → T (not c)) (sym eq) tt) (Rel.pin-in* RS y)

    -- Each side's own facts: its table's.
    ct-side : Side P p
    ct-side = tab-side n (connect s b) ρ uρ (lw env) p a

    ct-side* : Side Q p*
    ct-side* = tab-side n (elab ρι (connect s b)) ρ* uρ* (lw* env) p* a*

    ct-func* : ∀ {N y e e′} → TR (Q N) y e → TR (Q N) y e′ → e ≡ e′
    ct-func* = Side.func ct-side*

    ct-after* : ∀ {N l e} → TR (Q N) l e → p* ≼ l
    ct-after* = Side.after ct-side*

  -- The body's subscriptions cut every hot alike: the source's by
  -- `conn-cut`, the rest as the connect's did.
  al′ : ∀ {Sp} (Rs : Src Sp) → Aligned (maps env) ρ Sp p p* → LinkedOn (maps env) ρ Sp p p* → Aligned (Ψ′ Rs) ρ′ Sp (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  al′ Rs al lk (here refl) N = conn-cut Rs al lk N
  al′ Rs al lk (there j)   N = aligned-⊕ {Ψ = maps env} {ρ = ρ} al (ix 0) (ix 0) (λ ()) j N
