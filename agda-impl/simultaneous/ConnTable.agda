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
open import Data.Empty using (⊥-elim)
open import Data.Fin using () renaming (suc to fsuc)
open import Data.Nat using (_+_)
open import simultaneous.ConnPos using (src-past; cut-body; if-t; if-f; if-t←; if-f→; if-f←; any-in; key-row)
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
open import denotation.EmissionSet using (Ev; end; skip; out; EmissionSet; Unpinned; pin; _≼_; module Connecting)
open import denotation.Laws.Modulus using (≺-ext; ≺-≼-≺; ≼-or-≻; ≼-refl; ≼-trans; ≺→≼; ≼-split)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼; ⊑-trans; ⊑-snoc⁺; InvAt)
open import simultaneous.Cut using (hot-ex)
open import denotation.Laws.Count using (under-guard)
open import quickcheck.Tabled using (Table; proper; anyᵇ)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.Listing using (connected-wk; read-wk)
open import simultaneous.TableCorr using (Side; Rel; module Rel; Corr; keys; in-keys)
open import simultaneous.TableKit using (TR; ends; M)
open import simultaneous.CutParts using (conn-tr→; conn-tr←)
open import simultaneous.OwnRows using (Own)
open import simultaneous.OverStill using (read-still)
open import simultaneous.ConnApart using (conn-apart)
open import denotation.Up using (up; up-⊕)
open import simultaneous.TablePos using (Ren; ψ; π; Tab*; Run*; shownᵇ; Alike; alike; cut; cut-put; _⊕ˡ_; ⊑-⊕ˡ)
open import simultaneous.TableDen using (Aligned; aligned-⊕; Admits; admits-step; admits-wk; tab-at)
open import simultaneous.TableFair using (LinkedOn; fair-wk)
open import simultaneous.TableEnv using (RestAt; Out; out-at; HotR; HotOffR; off-at; hot-off; EnvR; envR; maps; lw; lw*; hot)
open import simultaneous.TableFlat using (any-≟; module TabRows)
open import quickcheck.Tabled.Exact.Base using (complete; sound)
open import simultaneous.TableSide using (tab-side)
open import simultaneous.TableHot using (reader*; annZs; endZs; end-false; module ConnEnv)
open import simultaneous.ConnReader using (conn-hot; conn-hot-off)
open import simultaneous.HotOff using (OffHot)
open import simultaneous.AnnRows using (module Ann)
open import simultaneous.TableKit using (m-end)
open TabRows using (endAt; endAt-I; endAt-E)
open import simultaneous.PosDown using (before-lane; lvl-sub*; pl-sub*)
open import simultaneous.Budget using (Run; Tab; defers; leaves)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; passes; joinStep)

------------------------------------------------------------------------
-- The connect

-- THE CONNECT: the body subscribed under the connect's first label, in
-- the environment the source's hot extends.
module Conn {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*) where
  open ConnEnv n s ρ ρι ρ* env p p* a a*

  -- An old hot's elaborated reader lists as it did.
  old-reads : ∀ {X} (j : X ∈ Γ) n′ q* → Tab* n′ (ext ρι) (connected (there j)) ρ*′ q* ≡ Tab* n′ ρι (connected j) ρ* q*
  old-reads {X} j n′ q* = read-wk (3 + leaves n′) (defers n′) (ρι (∈-map⁺ AIE j)) _ ρ* (λ x → proj₁ (proj₂ x)) (λ x → proj₂ (proj₂ x)) (joinStep {X}) (true , ([] , [])) q*

  -- An old hot is read as before; its rows cut the new hot alike.
  opaque
    old : ∀ (Rs : Src) → LinkedOn (maps env) ρ p p* → ∀ {X} (j : X ∈ Γ) → HotR (there j) ρ′ (ext ρι) ρ*′ (Ψ′ Rs) D′ D*′
    old Rs lk₀ j n′ q q* ad ad* al lk = out-at (connected-wk (3 + leaves n′) (defers n′) j (proper σ) ρ q) (old-reads j n′ q*) (Out.rel O) (λ x → x)
      (λ x → ⊥-elim (read-still (3 + leaves n′) (defers n′) (connected (there (ρι (∈-map⁺ AIE j)))) ρ*′ q* tt x)) (record
      { linked    = RestAt.linked (Out.rest O)
      ; cuts      = cuts′
      ; seen      = λ al′ → RestAt.seen (Out.rest O) (λ i → al′ (there i))
      ; apart     = RestAt.apart (Out.rest O)
      ; put-apart = RestAt.put-apart (Out.rest O)
      ; put-past  = RestAt.put-past (Out.rest O)
      ; twin      = λ F → RestAt.twin (Out.rest O) (fair-wk {Ψ = Ψ′ Rs} {t = proper σ} {ρ = ρ} F)
      ; put-twin  = RestAt.put-twin (Out.rest O)
      ; put-ahead = λ F → RestAt.put-ahead (Out.rest O) (fair-wk {Ψ = Ψ′ Rs} {t = proper σ} {ρ = ρ} F)
      ; pin-fair  = λ fr → RestAt.pin-fair (Out.rest O) (fair-wk {Ψ = Ψ′ Rs} {t = proper σ} {ρ = ρ} fr)
      ; pin-own   = RestAt.pin-own (Out.rest O)
      ; fair-below = λ t un nl → OldPart.below off t un nl
      ; fair-apart = λ G → OldPart.apart off G
      ; own-seat  = λ t un nl → OldPart.seat off t un nl
      ; put-roots = λ t un nl t′ pl → OldPart.put-roots off t un nl t′ pl
      }) (λ h → let (i , r) = Out.hears O h in fsuc i , r)
      where
        O : Out n′ (connected j) ρ ρι ρ* (maps env) (lw env) (lw* env) q q*
        O = hot env j n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk)

        off : OffHot (maps env) ρ j q q* (TR (Tab n′ (connected j) ρ q)) (Rel.φ (Out.rel O)) (Rel.Put (Out.rel O)) (Rel.Late (Out.rel O))
        off = hot-off env j n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk)

        module OldPart = OldReads.Record n s ρ ρι ρ* env p p* a a* Rs lk₀ j n′ q q* (admits-wk hD ad) ad al lk O
        module OldCut = ConnOld n s ρ ρι ρ* env p p* a a* Rs lk₀

        cuts′ : ∀ {k e} → TR (Tab n′ (connected j) ρ q) k e → T (shownᵇ e)
              → Aligned (Ψ′ Rs) ρ′ k (Rel.φ (Out.rel O) k)
        cuts′ x sh (here refl) = OldCut.old-cut j n′ q q* (admits-wk hD ad) ad al lk O x sh
        cuts′ x sh (there i)   = RestAt.cuts (Out.rest O) x sh i

    -- Its reader reads its rows as it did.
    old-off : ∀ (Rs : Src) (lk₀ : LinkedOn (maps env) ρ p p*) → ∀ {X} (j : X ∈ Γ) → HotOffR (there j) (Ψ′ Rs) D′ D*′ (old Rs lk₀ j)
    old-off Rs lk₀ j n′ q q* ad ad* al lk = off-at (connected-wk (3 + leaves n′) (defers n′) j (proper σ) ρ q) (old-reads j n′ q*)
      (ConnOld.old-off n s ρ ρι ρ* env p p* a a* Rs lk₀ j n′ q q* (admits-wk hD ad) ad al lk O
        (hot-off env j n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk)))
      where
        O : Out n′ (connected j) ρ ρι ρ* (maps env) (lw env) (lw* env) q q*
        O = hot env j n′ q q* (admits-wk hD ad) (admits-wk hD* ad*) (λ i → al (there i)) (lk-tail {Ψ = Ψ′ Rs} {q = q} {q* = q*} lk)

  env′ : Src → Aligned (maps env) ρ p p* → LinkedOn (maps env) ρ p p* → EnvR ρ′ (ext ρι) ρ*′
  env′ Rs al₀ lk₀ = envR (Ψ′ Rs) D′ D*′ hots hots-off unended′
    where
      hots : ∀ {X} (i : X ∈ A ∷ Γ) → HotR i ρ′ (ext ρι) ρ*′ (Ψ′ Rs) D′ D*′
      hots (here refl) = conn-hot n s ρ ρι ρ* env p p* a a* Rs al₀ lk₀
      hots (there j)   = old Rs lk₀ j

      hots-off : ∀ {X} (i : X ∈ A ∷ Γ) → HotOffR i (Ψ′ Rs) D′ D*′ (hots i)
      hots-off (here refl) = conn-hot-off n s ρ ρι ρ* env p p* a a* Rs al₀ lk₀
      hots-off (there j)   = old-off Rs lk₀ j

  -- The body's subscriptions cut the source's hot alike: the source sees
  -- the body's pair, before it and cutting it alike, cutting its rows
  -- alike; its images lie past the source, so under the annotation's
  -- reader they stay cut alike.
  conn-cut : ∀ (Rs : Src) → Aligned (maps env) ρ p p* → LinkedOn (maps env) ρ p p*
           → Alike (Ψ′ Rs (here refl)) (TR (proper σ)) (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  conn-cut Rs al lk = alike
    (λ {k} x un nl → lvl-sub* (cut seen (src-row x) un nl) (src-past {p*} {Rel.φ (Out.rel Rs) k} (Rel.after-φ (Out.rel Rs) (src-row x) un nl)) (annZs (Tab n s ρ (p ⊕ [ ix 1 ])) p* k))
    (λ { x (l , (pt , e′ , y) , _ , refl) → pl-sub* (cut-put seen (src-row x) (pt , e′ , y)) (src-past {p*} {l} (Rel.after* (Out.rel Rs) y)) (annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) p* l) })
    (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p ⊕ [ ix 1 ]} {k = k} {v = v} {ys = ys} (under-guard p (⊑-refl (p ⊕ [ ix 0 ]))) (Rel.after (Out.rel Rs) (src-row x)) eq))
    where
      seen = RestAt.seen (Out.rest Rs) (aligned-⊕ {Ψ = maps env} {ρ = ρ} (λ i → al i) (ix 0) (ix 0) (λ ())) (cut-body p p*) (under-guard p (⊑-refl (p ⊕ [ ix 0 ])))

  ----------------------------------------------------------------------
  -- The connect's record

  P Q : _
  P = Tab n (connect s b) ρ p
  Q = Tab* n ρι (connect s b) ρ* p*

  -- The body's tables.
  Bp : Table B
  Bp = Tab n b ρ′ (p ⊕ [ ix 0 ])

  -- Opaque: unfolded, it runs the body's listing wherever a row's
  -- image, put or lateness is compared.
  opaque
    isBody : Pos → Bool
    isBody y = anyᵇ (λ k → does (k ≟ᵖ y)) (keys Bp)

  -- THE CONNECT'S ROWS: the body's, then the source's own past the
  -- body's subscription, one label down, its subscribe burst as pins of
  -- the connect and the rest unsubscribed while the body runs.  A body
  -- row is imaged along the body's map; a source row at its annotated
  -- image, one label down, as the elaborated connect shows it.
  module ConnTab (Rs : Src) (Ob : Out n b ρ′ (ext ρι) ρ*′ (Ψ′ Rs) D′ D*′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]))
    (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    Rb : Rel Bp (Tab* n (ext ρι) b ρ*′ (p* ⊕ [ ix 0 ])) (Run n b ρ′ (p ⊕ [ ix 0 ])) (Run* n (ext ρι) b ρ*′ (p* ⊕ [ ix 0 ]))
             (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
    Rb = Out.rel Ob

    RS : Rel (Tab n s ρ (p ⊕ [ ix 1 ])) (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]))
             (Run n s ρ (p ⊕ [ ix 1 ])) (Run* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
    RS = Out.rel Rs

    σc : EmissionSet A
    σc = TR (Tab n s ρ (p ⊕ [ ix 1 ]))

    βc : EmissionSet B
    βc = TR Bp

    -- The elaborated source's rows, and the elaborated body's.
    σe : EmissionSet (IE A)
    σe = TR (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]))

    βc* : EmissionSet (IE B)
    βc* = TR (Tab* n (ext ρι) b ρ*′ (p* ⊕ [ ix 0 ]))

    -- A source row's image: the hot's, under the annotation's reader.
    φσ : Pos → Pos
    φσ = ψ (srcMap Rs)

    -- Where a source row is put: at its image, imaged; a late skip
    -- where the hot puts it; and a pin one label under its elaborated
    -- pin, as the annotation's connect echoes it.
    --
    -- DEAD ROUTE: a pin put where the hot puts it.  The annotation's reader
    --   lists a pin as a skip, so the elaborated pin lies under no reader's
    --   lane, and the connect's pin there corresponds to none.
    Pσ : Pos → Pos → Set
    Pσ k l = (l ≡ φσ k × Own σc (Rel.Late RS) k)
             ⊎ (σc k skip × Rel.Late RS k × π (srcMap Rs) k l)
             ⊎ (Σ Pos λ r → σc k (pin r) × Σ Pos λ l₀ → Σ Pos λ r* → Rel.Put RS k l₀ × σe l₀ (pin r*) × l ≡ l₀ ⊕ [ ix 0 ])

    φ′ : Pos → Pos
    φ′ y = if isBody y then Rel.φ Rb y else ψ (srcMap Rs) (up y) ⊕ [ ix 0 ]

    -- A body row put where the body puts it, on the body's elaborated
    -- row; a source row's first child, past the body's subscription, one
    -- label under where the source row is put.
    Put′ : Pos → Pos → Set
    Put′ y l = if isBody y then Rel.Put Rb y l × Σ _ (TR (Tab* n (ext ρι) b ρ*′ (p* ⊕ [ ix 0 ])) l)
                 else (Σ _ λ e → TR P y e) × Σ Pos λ l₀ → Pσ (up y) l₀ × l ≡ l₀ ⊕ [ ix 0 ]

    -- A body row is late as the body says; a source row's skip where the
    -- source's row is, past the subscribe burst, whose rows are pins.
    Late′ : Pos → Set
    Late′ y = if isBody y then Rel.Late Rb y
                else (Rel.Late (Out.rel Rs) (up y) × T (not (inside (p ⊕ [ ix 1 ]) (up y))))

    -- The annotated source's rows.
    σc* : EmissionSet (AIE A)
    σc* = TR (Tab n (annotate (elab ρι s)) ρ* (p* ⊕ [ ix 1 ]))

    ct-conn→  : ∀ {y e} → TR P y e → Connecting.ConnT p σc βc y e
    ct-conn→ {y} {e} = conn-tr→ n s b {ρ} p {y} {e}

    ct-conn←  : ∀ {y e} → Connecting.ConnT p σc βc y e → TR P y e
    ct-conn← {y} {e} = conn-tr← n s b {ρ} p {y} {e}

    ct-conn*→ : ∀ {y e} → TR Q y e → Connecting.ConnT p* σc* βc* y e
    ct-conn*→ {y} {e} = conn-tr→ n (annotate (elab ρι s)) (elab (ext ρι) b) {ρ*} p* {y} {e}

    ct-conn*← : ∀ {y e} → Connecting.ConnT p* σc* βc* y e → TR Q y e
    ct-conn*← {y} {e} = conn-tr← n (annotate (elab ρι s)) (elab (ext ρι) b) {ρ*} p* {y} {e}

    -- A BODY ROW AND A SOURCE ROW'S FIRST CHILD LIE APART, each side.
    ct-apart-bs : ∀ {y e k e₀} → βc y e → σc k e₀ → ¬ y ⊑ (k ⊕ [ ix 0 ]) × ¬ (k ⊕ [ ix 0 ]) ⊑ y
    ct-apart-bs = conn-apart ρ (lw env) n s b p a hD body-ad hD-row

    -- A body row is a body key; a source row's first child is not.
    opaque
      unfolding isBody

      body-true : ∀ {y e} → βc y e → isBody y ≡ true
      body-true x = any-in (in-keys x)

      echo-false : ∀ {k e₀} → σc k e₀ → isBody (k ⊕ [ ix 0 ]) ≡ false
      echo-false {k} x with isBody (k ⊕ [ ix 0 ]) in eq
      ... | false = refl
      ... | true  = ⊥-elim (proj₂ (ct-apart-bs (proj₂ (key-row (any-≟ eq))) x) (⊑-refl (k ⊕ [ ix 0 ])))

    -- A body row late as the body says; a source row's first child late
    -- where the source's row is, past the burst.
    ct-late-body : ∀ {k e} → βc k e → Rel.Late Rb k → Late′ k
    ct-late-body x l = if-t← (body-true x) l

    ct-late-echo : ∀ {k e} → σc k e → T (not (inside (p ⊕ [ ix 1 ]) k)) → Rel.Late RS k → Late′ (k ⊕ [ ix 0 ])
    ct-late-echo {k} x nin l = if-f← (echo-false x) (subst (λ z → Rel.Late RS z × T (not (inside (p ⊕ [ ix 1 ]) z))) (sym (up-⊕ k (ix 0))) (l , nin))

    ct-late-echo→ : ∀ {k e} → σc k e → Late′ (k ⊕ [ ix 0 ]) → Rel.Late RS k × T (not (inside (p ⊕ [ ix 1 ]) k))
    ct-late-echo→ {k} x l = subst (λ z → Rel.Late RS z × T (not (inside (p ⊕ [ ix 1 ]) z))) (up-⊕ k (ix 0)) (if-f→ (echo-false x) l)

    -- One map, the parts': a body row imaged as the body images it, a source
    -- row's first child one label under its annotated image.
    ct-φc-body : ∀ {k e} → βc k e → φ′ k ≡ Rel.φ Rb k
    ct-φc-body x = if-t (body-true x)

    ct-φc-echo : ∀ {k e} → σc k e → φ′ (k ⊕ [ ix 0 ]) ≡ φσ k ⊕ [ ix 0 ]
    ct-φc-echo {k} x = trans (if-f (echo-false x)) (cong (λ z → ψ (srcMap Rs) z ⊕ [ ix 0 ]) (up-⊕ k (ix 0)))

    -- AN OWN CONNECT ROW'S IMAGE LIES PAST THE CONNECT: its part's image
    -- lies past the part's subscription.
    ct-after-φ : ∀ {k e} → TR P k e → Unpinned e → ¬ Late′ k → p* ≼ φ′ k
    ct-after-φ {k} x un nl with ct-conn→ x
    ... | Connecting.body bx =
      subst (p* ≼_) (sym (ct-φc-body bx))
        (≺→≼ {p*} {Rel.φ Rb k} (≺-≼-≺ {p*} {p* ⊕ [ ix 0 ]} {Rel.φ Rb k} (≺-ext p* []) (Rel.after-φ Rb bx un (λ l → nl (ct-late-body bx l)))))
    ... | Connecting.burst _ _      = ⊥-elim un
    ... | Connecting.kept _ _ _ _   = ⊥-elim un
    ... | Connecting.echo {j} sx _ u₀ nin =
      subst (p* ≼_) (sym (ct-φc-echo sx))
        (≼-trans {p*} {Rel.φ RS j} {φσ j ⊕ [ ix 0 ]}
          (≼-trans {p*} {p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]} {Rel.φ RS j}
            (⊑-≼ (⊑-trans (⊑-snoc⁺ p*) (⊑-snoc⁺ (p* ⊕ [ ix 1 ]))))
            (Rel.after-φ RS sx u₀ (λ l → nl (ct-late-echo sx nin l))))
          (⊑-≼ (⊑-trans (⊑-⊕ˡ (Rel.φ RS j) (annZs (Tab n s ρ (p ⊕ [ ix 1 ])) p* j)) (⊑-snoc⁺ (φσ j)))))


    -- The body's ends are each other's images: an end is imaged at an end,
    -- and an elaborated end shown is one's image.
    ct-end→ : ∀ {c} → βc c end → ¬ Rel.Late Rb c × βc* (Rel.φ Rb c) end
    ct-end→ x with Corr.row→ (Rel.corr Rb) x tt
    ... | inj₁ ((e′ , y , m) , nl) = nl , subst (βc* (Rel.φ Rb _)) (proj₁ m tt) y
    ... | inj₂ (() , _)

    ct-end← : ∀ {c*} → βc* c* end → Σ Pos λ c → βc c end × ¬ Rel.Late Rb c × c* ≡ Rel.φ Rb c
    ct-end← y with Corr.shown← (Rel.corr Rb) y tt
    ... | k , e , eq , x , un , nl , m = k , subst (βc k) (ends un m) x , nl , eq

    -- AN UNPINNED SOURCE ROW IS THE HOT'S: only pins lie past the
    -- source's end (`InvAt.quiet`), and the hot lists the rest.
    ct-src-hot : ∀ {k e} → σc k e → Unpinned e → TR (proper σ) k e
    ct-src-hot {k} {e} x un = complete (hot-ex n s ρ p) (x , before)
      where
        before : ∀ {c} → σc c end → k ≼ c
        before {c} xc with ≼-or-≻ k c
        ... | inj₁ le = le
        ... | inj₂ lt with InvAt.quiet (tab-at n s (lw env) (admits-step (lw env) a)) xc x lt
        ...   | _ , refl , _ = ⊥-elim un

    -- AN ELABORATED SOURCE ROW IS ANNOTATED: under the reader, its end at
    -- the annotation's; a pin past the end is not.
    AnnAt : Pos → Set
    AnnAt l = Σ (Ev (AIE A)) λ e → σc* l e × Unpinned e

    ann-row : ∀ {l e′} → σe l e′ → (∀ {c} → σe c end → l ≼ c)
            → AnnAt (l ⊕ˡ annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) p* l)
    ann-row {l} {e′} y le = at e′ y
      where
        t* = Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])

        val : ∀ {e₀} → σe l e₀ → ¬ e₀ ≡ end → AnnAt (l ⊕ [ sub (reader* p*) ]) → AnnAt (l ⊕ˡ annZs t* p* l)
        val y₀ ne = subst (λ c → AnnAt (l ⊕ˡ (sub (reader* p*) ∷ endZs c))) (sym (end-false t* (λ yc → ne (Rel.func* RS y₀ yc))))

        at : ∀ e₀ → σe l e₀ → AnnAt (l ⊕ˡ annZs t* p* l)
        at (out _) y₀ = val y₀ (λ ()) (_ , proj₂ (Ann.ann-val n (elab ρι s) (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) y₀) , tt)
        at skip    y₀ = val y₀ (λ ()) (_ , Ann.ann-skp n (elab ρι s) (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) y₀ , tt)
        at (pin _) y₀ = val y₀ (λ ()) (_ , Ann.ann-pin n (elab ρι s) (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) y₀ (λ {c} → le {c}) , tt)
        at end     y₀ = subst (λ c → AnnAt (l ⊕ˡ (sub (reader* p*) ∷ endZs c))) (sym (endAt-I t* y₀))
                          (_ , Ann.ann-end n (elab ρι s) (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) y₀ , tt)

    -- The source's ends are each other's images.
    σ-end← : ∀ {c*} → σe c* end → Σ Pos λ c → σc c end × ¬ Rel.Late RS c × c* ≡ Rel.φ RS c
    σ-end← y with Corr.shown← (Rel.corr RS) y tt
    ... | k , e , eq , x , un , nl , m = k , subst (σc k) (ends un m) x , nl , eq

    -- An unpinned source row lies at or before its end.
    σ-before : ∀ {k e c} → σc k e → Unpinned e → σc c end → k ≼ c
    σ-before x un xc = proj₂ (sound (hot-ex n s ρ p) (ct-src-hot x un)) xc

    -- So its image, and its placement, at or before the elaborated end.
    σ-img-before : ∀ {j e c*} → σc j e → Unpinned e → ¬ Rel.Late RS j → σe c* end → Rel.φ RS j ≼ c*
    σ-img-before {j} x un nl yc with σ-end← yc
    ... | c , xc , nlc , refl with ≼-split {j} {c} (σ-before x un xc)
    ...   | inj₁ lt   = ≺→≼ {Rel.φ RS j} {Rel.φ RS c} (Corr.mono (Rel.corr RS) x xc un tt nl nlc lt)
    ...   | inj₂ refl = ≼-refl {Rel.φ RS j}

    σ-put-before : ∀ {j l c*} → σc j skip → Rel.Put RS j l → σe c* end → l ≼ c*
    σ-put-before {j} x pl yc with σ-end← yc
    ... | c , xc , nlc , refl with ≼-split {j} {c} (σ-before x tt xc)
    ...   | inj₁ lt   = Corr.put-before (Rel.corr RS) x pl xc tt nlc lt
    ...   | inj₂ refl with Rel.func RS x xc
    ...     | ()

    -- An imaged row ends the source where its image ends the elaborated
    -- one, so both are annotated down one path.
    annZs-img : ∀ {j e e′} → σc j e → σe (Rel.φ RS j) e′ → Unpinned e → M e e′
              → annZs (Tab n s ρ (p ⊕ [ ix 1 ])) p* j ≡ annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) p* (Rel.φ RS j)
    annZs-img {j} {e} {e′} x y un m = cong (λ c → sub (reader* p*) ∷ endZs c) (at (endAt S* (Rel.φ RS j)) refl)
      where
        S  = Tab n s ρ (p ⊕ [ ix 1 ])
        S* = Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])

        true≢false : ¬ true ≡ false
        true≢false ()

        at : ∀ c → endAt S* (Rel.φ RS j) ≡ c → endAt S j ≡ c
        at true  eq = endAt-I S (subst (σc j) (ends un (subst (M e) (Rel.func* RS y (endAt-E S* eq)) m)) x)
        at false eq = end-false S (λ xc → true≢false (trans (sym (endAt-I S* (subst (σe (Rel.φ RS j)) (m-end m (Rel.func RS x xc)) y))) eq))

    -- A SOURCE ROW'S IMAGE IS AN ANNOTATED ROW.
    φσ-row : ∀ {j e} → σc j e → Unpinned e → ¬ Rel.Late RS j → AnnAt (φσ j)
    φσ-row {j} x un nl with Corr.row→ (Rel.corr RS) x un
    ... | inj₂ (_ , lt , _) = ⊥-elim (nl lt)
    ... | inj₁ ((e′ , y , m) , _) = subst (λ zs → AnnAt (Rel.φ RS j ⊕ˡ zs)) (sym (annZs-img x y un m)) (ann-row y (λ yc → σ-img-before x un nl yc))

    -- An elaborated pin of the source is a pin of the annotated connect one
    -- label down: in its burst its own, past it the pin kept.
    pin-echo : ∀ {l r*} → σe l (pin r*) → Σ (Ev (AIE A)) (σc* (l ⊕ [ ix 0 ]))
    pin-echo {l} {r*} y = at (inside (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) l) refl
      where
        at : ∀ c → inside (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) l ≡ c → Σ (Ev (AIE A)) (σc* (l ⊕ [ ix 0 ]))
        at true  eq = _ , Ann.ann-brs n (elab ρι s) (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) y (subst T (sym eq) tt)
        at false eq = _ , Ann.ann-kep n (elab ρι s) (lw* env) (p* ⊕ [ ix 1 ]) (admits-step (lw* env) a*) y (subst (λ c → T (not c)) (sym eq) tt) (Rel.pin-in* RS y)

    -- Each side's own facts: its table's.
    ct-side : Side P p
    ct-side = tab-side n (connect s b) ρ (lw env) p a

    ct-side* : Side Q p*
    ct-side* = tab-side n (elab ρι (connect s b)) ρ* (lw* env) p* a*

    ct-func* : ∀ {y e e′} → TR Q y e → TR Q y e′ → e ≡ e′
    ct-func* = Side.func ct-side*

  -- The body's subscriptions cut every hot alike: the source's by
  -- `conn-cut`, the rest as the connect's did.
  al′ : ∀ (Rs : Src) → Aligned (maps env) ρ p p* → LinkedOn (maps env) ρ p p* → Aligned (Ψ′ Rs) ρ′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  al′ Rs al lk (here refl) = conn-cut Rs al lk
  al′ Rs al lk (there j) = aligned-⊕ {Ψ = maps env} {ρ = ρ} al (ix 0) (ix 0) (λ ()) j
