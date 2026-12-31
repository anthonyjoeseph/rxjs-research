{-# OPTIONS --safe --guardedness #-}

-- A READER OF THE CONNECT'S HOT CORRESPONDS TO THE ELABORATED READER
-- (`rd-corr`): each reader row is a hot row past the subscription, one
-- label down, so the source's correspondence gives its image or its
-- placement, which `ElabRead` reads in the elaborated reader; the order
-- facts are `ReaderSeat`'s.
--
-- A row the source homes at its own subscription's instant is homed at
-- the reader's: a reader of the hot is in the body's world
-- (`body-first`), so it lies between the connect and the row.
module simultaneous.ReaderCorr where

open import library.Instants using (_≺ⁱ_; ≺-instant; instant-≺)
open import Data.Bool using (true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List using (_∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; _≺_; _≼_; shown; heard; ended; late)
open import denotation.Events using (Timeline; ending)
open import denotation.Laws.Modulus using (≺→≼; ≺-irrefl; ≼-or-≻; ≼-split)
open import denotation.Laws.Worlds using (module InvAt; world-after⁼)
open import denotation.Position using (Pos; _≟ᵖ_; _≟ⁱ_; ix; sub; last; _⊕_)
open import denotation.Up using (up; up-⊕)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import quickcheck.Tabled.Exact.Base using (sound; complete)
open import library.HotRows using (cd-tr)
open import library.Attribution using (Shown; One)
open import simultaneous.ElabRead using (module ElabRead)
open import library.HotOff using (gone; laned)
open import simultaneous.HotReader using (headOr; false≢true; module ReaderTab)
open import library.HotRows using (hot-ex)
open import simultaneous.InstEmit using (valuesOf)
open import library.Listing using (UncutEnv)
open import simultaneous.ReaderSeat using (module ReaderSeat)
open import library.Readings using (instantOf)
open import simultaneous.SObs using (ext; module Elaborate)
open import simultaneous.TableCorr using (Corr; Muted)
open import library.OkAt using (OkAt)
open import simultaneous.RelRecord using (module Rel)
open import library.TableDen using (Admits; Aligned; admits-ix; inside-at; tab-at)
open import simultaneous.TableEnv using (EnvR; Heard; lw; lw*; maps; rel-pre)
open import library.TableFair using (LinkedOn)
open import simultaneous.TableFlat using (module TabRows)
open import simultaneous.TableHot using (module ConnEnv)
open import library.TableKit using (Rows; TR)
open import simultaneous.Matched using (M; ends; m-ee; m-ss)
open import library.Readings using (inst-⊕)
open import library.TablePos using (Lvl; cut; cut-put; inst-ˡ; ord-ext; ψ)
open import simultaneous.ElabTab using (Ren)
open import library.TableRows using (RjRow; unpin)

open Elaborate {C = Timeline} ending using (IE)
open TabRows using (endAt; endAt-I; endAt-E; endsOf)

-- A row between two of one instant is of it.
between-inst : ∀ {y q z} → y ≺ q → q ≼ z → instantOf z ≡ instantOf y → instantOf y ≡ instantOf q
between-inst {y} {q} {z} yq qz zy with instantOf y ≟ⁱ instantOf q
... | yes e = e
... | no ne = ⊥-elim (qz (instant-≺ z q (subst (_≺ⁱ instantOf q) (sym zy) (≺-instant y q yq ne))))

module ReaderCorr {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp₀) (lk₀ : LinkedOn (maps env) ρ Sp₀ p p*) n′ (q q* : Pos) where
  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open ReaderTab n s ρ uρ ρι ρ* uρ* env p p* a a* Rs n′ q q*
  open ReaderSeat n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀ n′ q q* using (module Cut)
  open ElabRead n s ρ uρ ρι ρ* uρ* env p p* a a* Rs n′ q q* using (module Elab)

  opaque
    unfolding hD
    -- A reader of the hot is subscribed no sooner than the body.
    body-first : Admits D′ q → (p ⊕ [ ix 0 ]) ≼ q
    body-first ad = world-after⁼ (inside-at D′ (proj₂ ad) (here refl)) (proj₁ (proj₁ ad))

  module AtCut {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*) (N : ℕ) ⦃ okN : OkAt Sp N ⦄ where

    private
      module C  = Cut ad ad* al lk N ⦃ okN ⦄
      module E  = Elab ad* N
      module S  = Corr (Rel.corr R₀ N)
      module IS = InvAt (tab-at n s uρ (lw env) (admits-ix (lw env) 1 a) N)

      H = Rows (hotOf (σ N))
      φ₀ = Rel.φ R₀ N
      Late₀ = Rel.Late R₀ N

    ----------------------------------------------------------------------
    -- Hot rows and reader rows

    hot-by : ∀ {h e} → TR (S N) h e → (∀ {c} → TR (S N) c end → h ≼ c) → H h e
    hot-by x bf = complete (hot-ex n s uρ p N) (x , bf)

    -- An unpinned source row lies before its end, so in the hot.
    hot-in : ∀ {h e} → TR (S N) h e → Unpinned e → H h e
    hot-in {h} x un = hot-by x before
      where
        before : ∀ {c} → TR (S N) c end → h ≼ c
        before {c} xc with ≼-or-≻ h c
        ... | inj₁ le = le
        ... | inj₂ lt with IS.quiet xc x lt
        ...   | _ , refl , _ = ⊥-elim un

    hot-le : ∀ {h e} → H h e → ∀ {c} → TR (S N) c end → h ≼ c
    hot-le m = proj₂ (sound (hot-ex n s uρ p N) m)

    -- A hot row past the subscription is read, one label down.
    read-any : ∀ {h e} → H h e → q ≺ h → TR (P N) (h ⊕ [ sub q ]) (unpin e)
    read-any {e = out _} m lt = Equivalence.from (cd-tr (3 + N) n′ (here refl) (uρ′ N) q) (shown m tt lt)
    read-any {e = skip}  m lt = Equivalence.from (cd-tr (3 + N) n′ (here refl) (uρ′ N) q) (shown m tt lt)
    read-any {e = end}   m lt = Equivalence.from (cd-tr (3 + N) n′ (here refl) (uρ′ N) q) (ended m lt)
    read-any {e = pin _} m lt = Equivalence.from (cd-tr (3 + N) n′ (here refl) (uρ′ N) q) (heard m lt)

    read : ∀ {h e} → H h e → Unpinned e → q ≺ h → TR (P N) (h ⊕ [ sub q ]) e
    read {e = out _} m _ = read-any m
    read {e = skip}  m _ = read-any m
    read {e = end}   m _ = read-any m

    up-sub : ∀ h → up (h ⊕ [ sub q ]) ≡ h
    up-sub h = up-⊕ h (sub q)

    end-off : ∀ {k e} → TR (P N) k e → ¬ e ≡ end → endAt (P N) k ≡ false
    end-off {k} x ne = go (endAt (P N) k) refl
      where
        go : ∀ b → endAt (P N) k ≡ b → b ≡ false
        go false _  = refl
        go true  eq = ⊥-elim (ne (Gen.rd-func ad ad* x (endAt-E (P N) eq)))

    -- a row that is no end, on its hot row's image
    φ-at : ∀ {h} → endAt (P N) (h ⊕ [ sub q ]) ≡ false → φᵣ N (h ⊕ [ sub q ]) ≡ φ₀ h ⊕ [ sub q* ]
    φ-at {h} ef = trans (cong (λ b → if b then headOr (q* ⊕ [ last ]) (endsOf (Q N)) else φ₀ (up (h ⊕ [ sub q ])) ⊕ [ sub q* ]) ef) (cong (λ z → φ₀ z ⊕ [ sub q* ]) (up-sub h))

    -- an end, on the elaborated reader's
    φ-end : ∀ {k} → TR (P N) k end → φᵣ N k ≡ headOr (q* ⊕ [ last ]) (endsOf (Q N))
    φ-end {k} x = cong (λ b → if b then headOr (q* ⊕ [ last ]) (endsOf (Q N)) else φ₀ (up k) ⊕ [ sub q* ]) (endAt-I (P N) x)

    end-img : ∀ {k} → TR (P N) k end → TR (Q N) (φᵣ N k) end
    end-img x = subst (λ z → TR (Q N) z end) (sym (φ-end x)) (E.rd-ends* x)

    end-nl : ∀ {k} → TR (P N) k end → ¬ Lateᵣ N k
    end-nl x (ef , _) = false≢true (trans (sym ef) (endAt-I (P N) x))

    -- not late for the source, unpinned: not late for the reader
    nl-read : ∀ {h e} → TR (S N) h e → Unpinned e → ¬ Late₀ h → ¬ Lateᵣ N (h ⊕ [ sub q ])
    nl-read {h} x un nl (_ , inj₂ lt)      = nl (subst Late₀ (up-sub h) lt)
    nl-read {h} x un nl (_ , inj₁ (_ , y)) = subst Unpinned (Rel.func R₀ x (subst (λ z → TR (S N) z _) (up-sub h) y)) un

    ----------------------------------------------------------------------
    -- Images

    lvl : ∀ {h e} → H h e → Unpinned e → ¬ Late₀ h → Lvl q q* h (ψ (srcMap Rs N) h)
    lvl m un nl = cut (al (here refl) N) m un nl

    -- An image lies no later than the elaborated source's end.
    img-le : ∀ {h e} → TR (S N) h e → Unpinned e → ¬ Late₀ h → ∀ {c} → TR (S* N) c end → φ₀ h ≼ c
    img-le {h} x un nl yc with S.shown← yc tt
    ... | kc , e , refl , xc , unc , nlc , mc with ≼-split {h} {kc} (hot-le (hot-in x un) (subst (TR (S N) kc) (ends unc mc) xc))
    ...   | inj₁ lt   = ≺→≼ {φ₀ h} {φ₀ kc} (S.mono x xc un unc nl nlc lt)
    ...   | inj₂ refl = λ lt → ≺-irrefl {φ₀ h} lt

    -- A placement too.
    put-le : ∀ {h e l} → H h e → Muted e → Rel.Put R₀ N h l → ∀ {c} → TR (S* N) c end → l ≼ c
    put-le {h} {e} {l} m mu pu yc with S.shown← yc tt
    ... | kc , e₁ , refl , xc , unc , nlc , mc = by mu
      where
        xe : TR (S N) kc end
        xe = subst (TR (S N) kc) (ends unc mc) xc
        lt : ∀ {e₂} → e ≡ e₂ → ¬ e₂ ≡ end → h ≺ kc
        lt refl ne with ≼-split {h} {kc} (hot-le m xe)
        ... | inj₁ h≺   = h≺
        ... | inj₂ refl = ⊥-elim (ne (Rel.func R₀ (src-row N m) xe))
        by : Muted e → l ≼ φ₀ kc
        by (inj₁ refl)       = S.put-before (src-row N m) pu xe tt (λ L → nlc L) (lt refl (λ ()))
        by (inj₂ (_ , refl)) = S.pin-before (src-row N m) pu xe tt (λ L → nlc L) (lt refl (λ ()))

    -- A row of the hot not late, no end, is read at its image.
    val-img : ∀ {h e} → TR (S N) h e → Unpinned e → ¬ Late₀ h → ¬ e ≡ end → q ≺ h → Σ (Ev (IE A)) λ e′ → TR (Q N) (φ₀ h ⊕ [ sub q* ]) e′ × M e e′
    val-img {h} {e} x un nl ne qh with S.row→ x un
    ... | inj₂ (_ , lt , _)       = ⊥-elim (nl lt)
    ... | inj₁ ((e′ , y , mm) , _) = go (E.at-image y (λ { refl → ne (ends un mm) }) (img-le x un nl) q*l)
      where
        q*l : q* ≺ φ₀ h
        q*l = proj₁ (lvl (hot-in x un) un nl) qh

        still : ∀ e₀ → Unpinned e₀ → ¬ e₀ ≡ end → M e₀ e′ → Muted e′ → M e₀ skip
        still skip    _ _  _ _ = m-ss {A}
        still end     _ n₀ _ _ = ⊥-elim (n₀ refl)
        still (out _) _ _ m₀ mu with proj₁ m₀ tt
        still (out _) _ _ m₀ (inj₁ ())       | _ , refl , _
        still (out _) _ _ m₀ (inj₂ (_ , ())) | _ , refl , _

        go : _ → Σ (Ev (IE A)) λ e″ → TR (Q N) (φ₀ h ⊕ [ sub q* ]) e″ × M e e″
        go (inj₁ (_ , refl , z)) = _ , z , mm
        go (inj₂ (mu , z))       = skip , z , still e un ne mm mu

    Imaged : Pos → Ev A → Set
    Imaged k e = Σ (Ev (IE A)) λ e′ → TR (Q N) (φᵣ N k) e′ × M e e′

    -- So the reader's row is imaged.
    own : ∀ {h e} → TR (S N) h e → (un : Unpinned e) → ¬ Late₀ h → q ≺ h
        → TR (P N) (h ⊕ [ sub q ]) e × ¬ Lateᵣ N (h ⊕ [ sub q ]) × Imaged (h ⊕ [ sub q ]) e
    own {h} {e} x un nl qh = r , nl-read x un nl , im e refl
      where
        r = read (hot-in x un) un qh

        shw : ¬ e ≡ end → Imaged (h ⊕ [ sub q ]) e
        shw ne = let (e′ , z , mm) = val-img x un nl ne qh in e′ , subst (λ m → TR (Q N) m e′) (sym (φ-at (end-off r ne))) z , mm

        im : ∀ e₀ → e ≡ e₀ → Imaged (h ⊕ [ sub q ]) e
        im end     refl = end , end-img r , m-ee
        im skip    refl = shw (λ ())
        im (out _) refl = shw (λ ())
        im (pin _) refl = ⊥-elim un

    ----------------------------------------------------------------------
    -- Placements

    Homed PutOn : Pos → Set
    Homed k = instantOf k ≡ instantOf q ⊎ Σ Pos λ k₀ → Σ (Ev A) λ e₀ → TR (P N) k₀ e₀ × Unpinned e₀ × ¬ Lateᵣ N k₀ × Imaged k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k
    PutOn k = (Σ Pos λ l → Σ (Ev (IE A)) λ e′ → TR (Q N) l e′ × Putᵣ N k l) × Homed k

    -- A HOT ROW HOMED BY ITS SOURCE IS HOMED FOR THE READER: at a row past
    -- the subscription, or, the row's instant begun before it, in the
    -- subscription's.
    homed : ∀ {h e} → TR (S N) h e → q ≺ h → S.Homed h → Homed (h ⊕ [ sub q ])
    homed {h} _ qh (inj₁ eq) = inj₁ (trans (inst-⊕ h [ sub q ]) (sym (mid (≼-split {p ⊕ [ ix 0 ]} {q} (body-first ad)))))
      where
        ih : instantOf h ≡ instantOf (p ⊕ [ ix 0 ])
        ih = trans eq (trans (inst-⊕ p [ ix 1 ]) (sym (inst-⊕ p [ ix 0 ])))
        mid : (p ⊕ [ ix 0 ]) ≺ q ⊎ (p ⊕ [ ix 0 ]) ≡ q → instantOf q ≡ instantOf h
        mid (inj₁ lt)   = trans (sym (between-inst {p ⊕ [ ix 0 ]} {q} {h} lt (≺→≼ {q} {h} qh) ih)) (sym ih)
        mid (inj₂ refl) = sym ih
    homed {h} xh qh (inj₂ (k₀ , e₀ , x₀ , un , nl , _ , lt , eq)) with ≼-or-≻ k₀ q
    ... | inj₂ q≺ = let (r , nlr , im) = own x₀ un nl q≺ in
      inj₂ (k₀ ⊕ [ sub q ] , e₀ , r , un , nlr , im , ord-ext {k₀} {h} [ sub q ] [ sub q ] (rel-pre R₀ x₀ xh λ { refl → ≺-irrefl {k₀} lt }) lt , trans (inst-⊕ k₀ [ sub q ]) (trans eq (sym (inst-⊕ h [ sub q ]))))
    ... | inj₁ k₀q = inj₁ (trans (inst-⊕ h [ sub q ]) (sym (mid (≼-split {k₀} {q} k₀q))))
      where
        mid : k₀ ≺ q ⊎ k₀ ≡ q → instantOf q ≡ instantOf h
        mid (inj₁ lt₀)  = trans (sym (between-inst {k₀} {q} {h} lt₀ (≺→≼ {q} {h} qh) (sym eq))) eq
        mid (inj₂ refl) = eq

    -- A hot row placed by its source is placed for the reader.
    put-on : ∀ {h e l e′} → H h e → Muted e → q ≺ h → (∀ {e₁} → TR (S N) h e₁ → Unpinned e₁ → Late₀ h) → TR (S* N) l e′ → Muted e′ → Rel.Put R₀ N h l
           → ∀ {e₁} → TR (P N) (h ⊕ [ sub q ]) e₁ → ¬ e₁ ≡ end → S.Homed h → PutOn (h ⊕ [ sub q ])
    put-on {h} {l = l} m mu qh hid y mu* pu r ne hm =
      let z = E.at-put y mu* (put-le m mu pu) (proj₁ (cut-put (al (here refl) N) m ((pu , _ , y) , (λ x un → hid x un))) qh)
      in (l ⊕ [ sub q* ] , skip , z , (_ , r) , l , subst (λ z₀ → Rel.Put R₀ N z₀ l) (sym (up-sub h)) pu , (_ , y , mu*) , refl , end-off r ne
          , λ x un → subst Late₀ (sym (up-sub h)) (hid (subst (λ z₀ → TR (S N) z₀ _) (up-sub h) x) un)) , homed (src-row N m) qh hm

    -- A late hot row, and a pin.
    late-on : ∀ {h e} → H h e → q ≺ h → Late₀ h → TR (P N) (h ⊕ [ sub q ]) (unpin e) → e ≡ skip × PutOn (h ⊕ [ sub q ])
    late-on m qh lt r with S.late-put lt (src-row N m)
    ... | refl , ((_ , _ , _ , pu) , hm) =
      let (_ , y , mu) = S.put-mute (src-row N m) pu in refl , put-on m (inj₁ refl) qh (λ _ _ → lt) y mu pu r (λ ()) hm

    pin-on : ∀ {h r} → H h (pin r) → q ≺ h → TR (P N) (h ⊕ [ sub q ]) skip → PutOn (h ⊕ [ sub q ])
    pin-on m qh r with S.pin→ (src-row N m)
    ... | (l , p′ , y , pu , _) , hm = put-on m (inj₂ (_ , refl)) qh (λ x un → ⊥-elim (subst Unpinned (Rel.func R₀ x (src-row N m)) un)) y (inj₂ (_ , refl)) pu r (λ ()) hm

    ----------------------------------------------------------------------
    -- The fields

    row→ : ∀ {k e} → TR (P N) k e → Unpinned e → (Imaged k e × ¬ Lateᵣ N k) ⊎ (e ≡ skip × Lateᵣ N k × PutOn k)
    row→ x un = go x (rd-row x)
      where
        go : ∀ {k e} → TR (P N) k e → RjRow q (hotOf (σ N)) k e → (Imaged k e × ¬ Lateᵣ N k) ⊎ (e ≡ skip × Lateᵣ N k × PutOn k)
        go r (inj₂ (_ , _ , _ , _ , refl)) = inj₁ ((end , end-img r , m-ee) , end-nl r)
        go r (inj₁ (h , pin r₀ , m , qh , refl , refl)) =
          inj₂ (refl , (end-off r (λ ()) , inj₁ (r₀ , subst (λ z → TR (S N) z (pin r₀)) (sym (up-sub h)) (src-row N m))) , pin-on m qh r)
        go r (inj₁ (h , end , m , qh , refl , refl))   = inj₁ ((end , end-img r , m-ee) , end-nl r)
        go r (inj₁ (h , out _ , m , qh , refl , refl)) with S.row→ (src-row N m) tt
        ... | inj₂ (() , _)
        ... | inj₁ (_ , nl) = let (_ , nlr , im) = own (src-row N m) tt nl qh in inj₁ (im , nlr)
        go r (inj₁ (h , skip , m , qh , refl , refl)) with S.row→ (src-row N m) tt
        ... | inj₁ (_ , nl)     = let (_ , nlr , im) = own (src-row N m) tt nl qh in inj₁ (im , nlr)
        ... | inj₂ (_ , lt , _) = inj₂ (refl , (end-off r (λ ()) , inj₂ (subst Late₀ (sym (up-sub h)) lt)) , proj₂ (late-on m qh lt r))

    late-put : ∀ {k e} → Lateᵣ N k → TR (P N) k e → e ≡ skip × PutOn k
    late-put lt x with row→ x (unp x)
      where
        unp : ∀ {k e} → TR (P N) k e → Unpinned e
        unp {e = out _} _ = tt
        unp {e = skip}  _ = tt
        unp {e = end}   _ = tt
        unp {e = pin _} x = ⊥-elim (rd-no-pin x)
    ... | inj₁ (_ , nl)      = ⊥-elim (nl lt)
    ... | inj₂ (eq , _ , pa) = eq , pa

    -- A shown elaborated reader row is a reader row's image.
    shown← : ∀ {l e′} → TR (Q N) l e′ → Shown (One valuesOf) e′ → Σ Pos λ k → Σ (Ev A) λ e → l ≡ φᵣ N k × TR (P N) k e × Unpinned e × ¬ Lateᵣ N k × M e e′
    shown← y sh with E.q-shown y sh
    ... | inj₁ (l₀ , x , y₀ , lt , refl , refl) with S.shown← y₀ sh
    ...   | (h , e , refl , xh , un , nl , mm) =
      let ne = λ ee → out-end mm ee
          qh = proj₁ (proj₂ (lvl (hot-in xh un) un nl)) lt
          r  = read (hot-in xh un) un qh
      in h ⊕ [ sub q ] , e , sym (φ-at (end-off r ne)) , r , un , nl-read xh un nl , mm
      where
        out-end : ∀ {e₀ x₀} → M {A} e₀ (out x₀) → ¬ e₀ ≡ end
        out-end m₀ refl with proj₁ m₀ tt
        ... | ()
    shown← y sh | inj₂ refl = let (k , r) = plain-end (E.src-end y) in
      k , end , E.one-q y (end-img r) , r , tt , end-nl r , m-ee
      where
        plain-end : (Σ Pos λ w → TR (S* N) w end) → Σ Pos λ k → TR (P N) k end
        plain-end (_ , yw) with S.shown← yw tt
        ... | h , e , _ , xh , un , _ , mm with ends un mm
        ...   | refl with ≼-or-≻ h q
        ...     | inj₂ qh = h ⊕ [ sub q ] , read (hot-in xh tt) tt qh
        ...     | inj₁ hq = q ⊕ [ last ] , Equivalence.from (cd-tr (3 + N) n′ (here refl) (uρ′ N) q) (late (hot-in xh tt) hq)

    mono : ∀ {k k′ e e′} → TR (P N) k e → TR (P N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Lateᵣ N k → ¬ Lateᵣ N k′ → k ≺ k′ → φᵣ N k ≺ φᵣ N k′
    mono {k} x x′ un un′ nl nl′ lt = Equivalence.to (proj₁ (C.pair (_ , x , un , nl) (_ , x′ , un′ , nl′) (λ { refl → ≺-irrefl {k} lt }))) lt

    inst : ∀ {k k′ e e′} → TR (P N) k e → TR (P N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Lateᵣ N k → ¬ Lateᵣ N k′
         → (instantOf (φᵣ N k) ≡ instantOf (φᵣ N k′) ⇔ instantOf k ≡ instantOf k′)
    inst {k} {k′} x x′ un un′ nl nl′ with k ≟ᵖ k′
    ... | yes refl = mk⇔ (λ _ → refl) (λ _ → refl)
    ... | no ne    = let i = proj₁ (proj₂ (C.pair (_ , x , un , nl) (_ , x′ , un′ , nl′) ne)) in mk⇔ (Equivalence.from i) (Equivalence.to i)

    home : ∀ {k e} → TR (P N) k e → Unpinned e → ¬ Lateᵣ N k → (instantOf (φᵣ N k) ≡ instantOf q* ⇔ instantOf k ≡ instantOf q)
    home x un nl with C.row x un nl
    ... | gone ws _ refl eq = mk⇔ (λ _ → inst-⊕ q [ last ]) (λ _ → trans (cong instantOf eq) (inst-ˡ q* ws))
    ... | laned {h} ws ((_ , m , unh , nlh) , refl) refl eq _ =
      let i = proj₁ (proj₂ (proj₂ (lvl m unh nlh)))
          l = trans (cong instantOf eq) (inst-ˡ (ψ (srcMap Rs N) h) (sub q* ∷ ws))
      in mk⇔ (λ e → trans (inst-⊕ h [ sub q ]) (Equivalence.from i (trans (sym l) e))) (λ e → trans l (Equivalence.to i (trans (sym (inst-⊕ h [ sub q ])) e)))

    -- A placed row is on a mute one, read as a skip.
    put-mute : ∀ {k l} → TR (P N) k skip → Putᵣ N k l → Σ (Ev (IE A)) λ e* → TR (Q N) l e* × Muted e*
    put-mute x (_ , l₀ , pu , (_ , y , mu*) , refl , ef , hid) = skip , go (rd-row x) , inj₁ refl
      where
        go : RjRow q (hotOf (σ N)) _ skip → TR (Q N) (l₀ ⊕ [ sub q* ]) skip
        go (inj₂ (_ , _ , _ , _ , ()))
        go (inj₁ (h , e₀ , m , qh , refl , ee)) =
          E.at-put y mu* (put-le m (muted e₀ ee) pu₀) (proj₁ (cut-put (al (here refl) N) m ((pu₀ , _ , y) , hid₀)) qh)
          where
            pu₀ : Rel.Put R₀ N h l₀
            pu₀ = subst (λ z → Rel.Put R₀ N z l₀) (up-sub h) pu
            hid₀ : ∀ {e₁} → TR (S N) h e₁ → Unpinned e₁ → Late₀ h
            hid₀ x₁ un = subst Late₀ (up-sub h) (hid (subst (λ z → TR (S N) z _) (sym (up-sub h)) x₁) un)
            muted : ∀ e₁ → skip ≡ unpin e₁ → Muted e₁
            muted skip    _ = inj₁ refl
            muted (pin r) _ = inj₂ (r , refl)

    rd-corr : Corr q q* (φᵣ N) (Putᵣ N) (Lateᵣ N) (Heard (ext ρι) ρ*′ N) (TR (P N)) (TR (Q N))
    rd-corr = record
      { row→ = row→ ; late-put = late-put ; pin→ = λ x → ⊥-elim (rd-no-pin x) ; put-mute = put-mute
      ; put-before = λ {k} {l} {k′} x pl x′ un nl lt → ≺→≼ {l} {φᵣ N k′} (Equivalence.to (proj₁ (C.put-pair x pl (_ , x′ , un , nl))) lt)
      ; pin-before = λ x → ⊥-elim (rd-no-pin x) ; shown← = shown←
      ; place = λ {m} y _ → place {m} (E.q-inst y) ; mono = mono ; inst = inst ; home = home }
      where
        place : ∀ {m} {X : Set} → instantOf m ≡ instantOf q* ⊎ Heard (ext ρι) ρ*′ N m → (instantOf m ≡ instantOf q* ⊎ X) ⊎ Heard (ext ρι) ρ*′ N m
        place (inj₁ eq) = inj₁ (inj₁ eq)
        place (inj₂ hd) = inj₂ hd
