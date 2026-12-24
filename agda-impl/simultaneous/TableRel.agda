{-# OPTIONS --guardedness #-}

-- THE POSITION MAP, PER SUBTERM.  A subterm's plain cuts and its
-- elaborated cuts, subscribed at `s` and `s*`, correspond along a map of
-- positions per cut (`Rel`), read off the cuts' tables and never
-- asserted: the map, the late placement, the correspondence of the two
-- tables at each cut, and the lifting facts that carry agreement between
-- cuts across it.  `rel` builds the record by recursion over the tree,
-- each former's case from its children's, in any environment whose hots
-- are related as the record relates them (`simultaneous.TableEnv`): a
-- `connected` meets its hot through the environment, and a `connect`
-- relates the plain hot to its annotated, read one for its body.
--
-- Each case touches only its own operator: a one-to-one former carries
-- its child's record through its operator's table (`map-tab`,
-- `scan-tab`, `take-tab`, `defer-tab`) and its child's order facts
-- through the rows it keeps; `flatMap` and `connect` take their
-- children's records for every environment, so their cases never unfold
-- a child's elaboration.  The cuts are at least three rows deep, past
-- the elaboration's own leaves.
module simultaneous.TableRel where

open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst; sym)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; Later; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; From; fixed; fresh)
open import denotation.EmissionSet using (EmissionSet)
open import denotation.Laws.Worlds using (Ok)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (bind; scanRows; mapRows)
open import Data.Maybe using (Maybe; just)
open import simultaneous.SObs using (SObs; fixedˢ; plain; plainˡ; lone; ext; module Elaborate)
open import simultaneous.Listing using (UncutEnv; listC; listC-ok; listC-at)
open import simultaneous.TableCorr using (Rel; module Rel; Same; same; φ≡; nl→; put→)
open import simultaneous.TableKit using (TR)
open import simultaneous.Horizon using (Tag; module ConnBd; module TakeBd)
open import simultaneous.HorizonTree using (bd; bdP; BdEnv)
open import denotation.Up using (up)
open import simultaneous.TablePos using (Ren; Tab; Tab*; alike-l; alike-r; linked-l; linked-r; ns-ix; _⊕ˡ_)
open import simultaneous.TableDen using (Maps; Aligned; aligned-⊕; Admits; DenOf; admits-step; admits-wk)
open import simultaneous.TableFair using (LinkedOn; linked-on)
open import simultaneous.TableEnv using (out-at; same-at; Rest; Out; out; SameBd; sameBd; same-bd; EnvR; EnvEq; CohAt; maps; lw; lw*; hot; Full; Coh)
open import simultaneous.TableMap using (map-tab)
open import simultaneous.TableTake using (take-tab; take-bd; take-bd*; take-cong)
open import simultaneous.TableScan using (scan-tab)
open import simultaneous.TableDefer using (defer-tab; defer-cong)
open import simultaneous.TableSpin using (spin-tab)
open import simultaneous.TableOf using (of-tab)
open import simultaneous.TableCold using (cold-tab)
open import simultaneous.LayerRest using (flat-rel)
open import simultaneous.LayerCoh using (flat-coh)
open import simultaneous.TableFlat using (if-≡)
open import simultaneous.TableHot using (annZs; module ConnEnv; conn-hot-coh)
open import simultaneous.ConnTable using (module Conn; rel-same-trans; lk-tail)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.ConnCx using (ConnCx)
open import simultaneous.ConnRecord using (module ConnRec)
open import simultaneous.ConnOrder using (module ConnOrd)
open import simultaneous.InstEmit using (instEmit; value; begin)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; passes; mapIE; scanIE; marked)

------------------------------------------------------------------------
-- The order facts each one-to-one former keeps

postulate
  -- A LEAF FORMER'S ROWS: a cold's, an `of`'s and a spin's rows lie at its
  -- subscription's instant or at steps of timers it created there, each
  -- imaged at the alike step of the elaborated subscription; so each row
  -- inherits its subscription's link and its cuts of the hots in scope.
  cold-order : ∀ {Γ A} (m : From A 0) n {Δ} {ρ : ℕ → All Tb.Listed Γ} (ρ* : ℕ → All Tb.Listed Δ) uρ* (D* : DenOf ρ*) (Ψ : Maps Γ) p p* (a* : Admits D* p*) {H} (ok : Ok H p)
            → ∀ {Sp} → Aligned Ψ ρ Sp p p* → LinkedOn Ψ ρ Sp p p* → Rest Ψ ρ (cold-tab m n ρ* uρ* D* p p* a* ok {Sp})
  of-order   : ∀ {Γ A} (xs : List A) v vals (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) p p*
            → ∀ {Sp} → Aligned Ψ ρ Sp p p* → LinkedOn Ψ ρ Sp p p* → Rest Ψ ρ (of-tab xs v vals p p* {Sp})
  spin-order : ∀ {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) p p*
            → ∀ {Sp} → Aligned Ψ ρ Sp p p* → LinkedOn Ψ ρ Sp p p* → Rest Ψ ρ (spin-tab {A} p p* {Sp})

  -- A ONE-TO-ONE FORMER'S ROWS: map's and take's rows are the child's
  -- rows at the child's positions, along the child's map; scan's are the
  -- child's renamed in place.  Each order fact is the child's, read
  -- through the inversion of the former's rows.
  map-order  : ∀ {Γ A B} (f : A → B) {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {P Q s s* Sp} (R : Rel Sp P Q s s*)
            → Rest Ψ ρ R → Rest Ψ ρ (map-tab f R)
  scan-order : ∀ {Γ A B} (f : B → A → B) z {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {P Q s s* Sp} (R : Rel Sp P Q s s*) uP uQ
            → Rest Ψ ρ R → Rest Ψ ρ (scan-tab f z R uP uQ)
  take-order : ∀ {Γ A} i (q : A → Bool) {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {P Q s s* Sp} (R : Rel Sp P Q s s*)
            → Rest Ψ ρ R → Rest Ψ ρ (take-tab i q R)

  -- THE DEFER'S ROWS: its marker under its first label, then the body's,
  -- subscribed one label down.  A pair before the defer is before the
  -- body, and cuts it alike: the body's subscription is in the defer's
  -- instant, past it, and under neither of the pair.
  defer-order : ∀ {Γ A} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} p p* {P Q Sp} (R : Rel {A} Sp P Q (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ]))
             → Rest Ψ ρ R → Aligned Ψ ρ Sp p p* → LinkedOn Ψ ρ Sp p p* → Rest Ψ ρ (defer-tab p p* R)

------------------------------------------------------------------------
-- Boundaries moved along their parts' pins

-- A take keeps a boundary by its rows alone, whichever names it.
keep-map : ∀ {A i q} {c : ℕ → EmissionSet A} {Bd Bd′ Bd₀ : ℕ → Pos → Tag → Set}
         → Bd₀ ≡ TakeBd.Bd′ i q c Bd → SameBd Bd Bd′ → SameBd Bd₀ (TakeBd.Bd′ i q c Bd′)
keep-map refl sb = sameBd (λ { (x , k) → SameBd.to sb x , k }) (λ { (x , k) → SameBd.from sb x , k })

-- A connect's boundaries are its parts', each kept by the rows alone.
cbd-map : ∀ {A B p} {σ : ℕ → EmissionSet A} {β : ℕ → EmissionSet B} {Bdσ Bdσ′ Bdβ Bdβ′ : ℕ → Pos → Tag → Set}
        → SameBd Bdσ Bdσ′ → SameBd Bdβ Bdβ′ → SameBd (ConnBd.CBd p σ β Bdσ Bdβ) (ConnBd.CBd p σ β Bdσ′ Bdβ′)
cbd-map {p = p} {σ} {β} sσ sβ = sameBd (go (SameBd.to sσ) (SameBd.to sβ)) (go (SameBd.from sσ) (SameBd.from sβ))
  where
    go : ∀ {X X′ Y Y′ : ℕ → Pos → Tag → Set} → (∀ {N b g} → X N b g → X′ N b g) → (∀ {N b g} → Y N b g → Y′ N b g)
       → ∀ {N b g} → ConnBd.CBd p σ β X Y N b g → ConnBd.CBd p σ β X′ Y′ N b g
    go f h (ConnBd.bodyB x)      = ConnBd.bodyB (h x)
    go f h (ConnBd.burstB x i)   = ConnBd.burstB (f x) i
    go f h (ConnBd.echoB x i a)  = ConnBd.echoB (f x) i a
    go f h (ConnBd.keptB x i a)  = ConnBd.keptB (f x) i a

------------------------------------------------------------------------
-- The connect

-- THE CONNECT'S CHILDREN: the source's record, two labels down, and the
-- body's, in the scope the source's hot extends.
module ConnRel {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) (Fs : Full n s) (Fb : Full n b)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*) {Sp} (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
  module CE = ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  module C  = Conn n s b ρ uρ ρι ρ* uρ* env p p* a a*

  -- The source's and the body's alignments and links, named so two
  -- environments' relations compare argument by argument.
  alS : Aligned (maps env) ρ Sp (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
  alS i N = alike-r (alike-r (alike-l (al i N) (ix 1) (λ _ _ ())) (ix 1)) (ix 1)

  lkS : LinkedOn (maps env) ρ Sp (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
  lkS = linked-on {Ψ = maps env} {y = p} {y* = p*} (ix 1 ∷ []) (ix 1 ∷ ix 1 ∷ []) ns-ix (λ l → linked-r (linked-r (linked-l l (ix 1)) (ix 1)) (ix 1)) lk

  Rs : CE.Src Sp
  Rs = Fs ρ uρ ρι ρ* uρ* env (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
         (admits-step (lw env) a) (admits-step (lw* env) (admits-step (lw* env) a*)) alS lkS

  lkB : LinkedOn (CE.Ψ′ Rs) CE.ρ′ Sp (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  lkB = ConnFair.body-lk n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk

  Ob : Out n b CE.ρ′ CE.uρ′ (ext ρι) CE.ρ*′ CE.uρ*′ (CE.Ψ′ Rs) Sp CE.D′ CE.D*′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  Ob = Fb CE.ρ′ CE.uρ′ (ext ρι) CE.ρ*′ CE.uρ*′ (C.env′ Rs) (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
         CE.body-ad CE.body-ad* (C.al′ Rs al lk) lkB

  -- What the connect is proven from, as one record.
  cx : ConnCx Γ A B
  cx = record { n = n ; s = s ; b = b ; ρ = ρ ; uρ = uρ ; ρι = ρι ; ρ* = ρ* ; uρ* = uρ* ; env = env ; p = p ; p* = p*
              ; a = a ; a* = a* ; Rs = Rs ; Ob = Ob ; al = al ; lk = lk }

conn-rel : ∀ {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) → Full n s → Full n b → Full n (connect s b)
conn-rel {Γ} {A} n s b Fs Fb ρ uρ {Δ} ρι ρ* uρ* env p p* a a* {Sp} al lk =
  out (ConnRec.ct-rel cx) (ConnOrd.conn-order cx) (cbd-map (Out.bd-pin Rs) (subst (λ (β : BdEnv (A ∷ Γ)) → SameBd (Rel.Bd (Out.rel Ob)) (bdP n b CE.ρ′ CE.uρ′ β (p ⊕ [ ix 0 ]))) CE.D′-bd (Out.bd-pin Ob)))
      (cbd-map same-bd (subst (λ (β : BdEnv (AIE A ∷ Δ)) → SameBd (Rel.Bd* (Out.rel Ob)) (bd n (elab (ext ρι) b) CE.ρ*′ CE.uρ*′ β (p* ⊕ [ ix 0 ]))) CE.D*′-bd (Out.bd-pin* Ob)))
  where open ConnRel n s b Fs Fb ρ uρ ρι ρ* uρ* env p p* a a* {Sp} al lk

-- Rows late alike on each branch of a test are late alike under it.
put-if : ∀ (c : Bool) {c′} {A A′ B B′ : Set} → c ≡ c′ → (c ≡ true → A → A′) → (c ≡ false → B → B′) → (if c then A else B) → (if c′ then A′ else B′)
put-if true  refl t _ = t refl
put-if false refl _ f = f refl

late-if : ∀ (c : Bool) {c′} {A A′ B B′ : Set} → c ≡ c′ → (c ≡ true → ¬ A → ¬ A′) → (c ≡ false → ¬ B → ¬ B′)
        → ¬ (if c then A else B) → ¬ (if c′ then A′ else B′)
late-if true  refl t _ = t refl
late-if false refl _ f = f refl

-- A connect's two environments: its children's coherence at each.
module ConnCoh {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) (Fs : Full n s) (Fb : Full n b) (cs : Coh n s Fs) (cb : Coh n b Fb)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (E E′ : EnvR ρ ρι ρ*) (ee : EnvEq E E′) (p p* : Pos)
  (a : Admits (lw E) p) (a′ : Admits (lw E′) p) (a* : Admits (lw* E) p*) (a*′ : Admits (lw* E′) p*)
  {Sp Sp′} (al : Aligned (maps E) ρ Sp p p*) (al′ : Aligned (maps E′) ρ Sp′ p p*) (lk : LinkedOn (maps E) ρ Sp p p*) (lk′ : LinkedOn (maps E′) ρ Sp′ p p*) where

  sφ : ∀ N y → Same (Out.rel (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)) (Out.rel (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) N y
  sφ = cs ρ uρ ρι ρ* uρ* E E′ ee (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
         (admits-step (lw E) a) (admits-step (lw E′) a′)
         (admits-step (lw* E) (admits-step (lw* E) a*)) (admits-step (lw* E′) (admits-step (lw* E′) a*′)) (ConnRel.alS n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.alS n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.lkS n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.lkS n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)

  -- The two bodies' hot maps.
  Ψ₁ Ψ₁′ : Maps (A ∷ Γ)
  Ψ₁  = ConnRel.CE.Ψ′ n s b Fs Fb ρ uρ ρι ρ* uρ* E  p p* a  a*  al  lk  (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E  p p* a  a*  al  lk)
  Ψ₁′ = ConnRel.CE.Ψ′ n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′ (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)

  ee′ : EnvEq ((ConnRel.C.env′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)) ((ConnRel.C.env′ n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′))
  ee′ (here refl) = conn-hot-coh n s ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) sφ
  ee′ (there j) u u* n′ q q* ad ad′ ad* ad*′ al₁ al₁′ lk₁ lk₁′ N′ y′ =
    rel-same-trans (Conn.old-hot n s b ρ uρ ρι ρ* uρ* E p p* a a* (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) j u u* n′ q q* ad ad* al₁ lk₁ N′ y′)
      (rel-same-trans (ee j uρ uρ* n′ q q* (admits-wk (ConnRel.CE.hD n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) ad) (admits-wk (ConnRel.CE.hD n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) ad′)
               (admits-wk (ConnRel.CE.hD* n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) ad*) (admits-wk (ConnRel.CE.hD* n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) ad*′) (λ i → al₁ (there i)) (λ i → al₁′ (there i)) (lk-tail {Ψ = Ψ₁} {q = q} {q* = q*} lk₁) (lk-tail {Ψ = Ψ₁′} {q = q} {q* = q*} lk₁′) N′ y′)
        (Conn.hot-old n s b ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) j u u* n′ q q* ad′ ad*′ al₁′ lk₁′ N′ y′))

  bφ : ∀ N y → Same (Out.rel (ConnRel.Ob n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)) (Out.rel (ConnRel.Ob n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) N y
  bφ = cb (ConnRel.CE.ρ′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.CE.uρ′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ext ρι) (ConnRel.CE.ρ*′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.CE.uρ*′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) ((ConnRel.C.env′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)) ((ConnRel.C.env′ n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) ee′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
         (ConnRel.CE.body-ad n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.CE.body-ad n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.CE.body-ad* n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.CE.body-ad* n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) ((ConnRel.C.al′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) al lk) ((ConnRel.C.al′ n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) al′ lk′) (ConnRel.lkB n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.lkB n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)

  -- Both tell the body's rows by one test.
  body-eq : ∀ N y → ConnRel.C.isBody n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk N y ≡ ConnRel.C.isBody n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′ N y
  body-eq N y = trans (Conn.isBody-is n s b ρ uρ ρι ρ* uρ* E p p* a a* N y) (sym (Conn.isBody-is n s b ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ N y))

  -- The map: the body's on the body's rows, the source's one label down
  -- on the rest.
  conn-φ : ∀ N y → Rel.φ (Out.rel (conn-rel n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)) N y
                 ≡ Rel.φ (Out.rel (conn-rel n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) N y
  conn-φ N y = if-≡ (body-eq N y) (λ _ → φ≡ (bφ N y)) (λ _ → cong (λ u → (u ⊕ˡ annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* (up y)) ⊕ [ ix 0 ]) (φ≡ (sφ N (up y))))

  -- The late rows, alike on each branch.
  conn-nl : ∀ N y → ¬ Rel.Late (Out.rel (conn-rel n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)) N y
                  → ¬ Rel.Late (Out.rel (conn-rel n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) N y
  conn-nl N y = late-if ((ConnRel.C.isBody n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) N y) (body-eq N y) (λ _ → nl→ (bφ N y))
                  (λ _ nl → [ (λ lt → nl→ (sφ N (up y)) (λ lt₀ → nl (inj₁ lt₀)) lt) , (λ pn → nl (inj₂ pn)) ]′)

  -- The placements, alike on each branch: the body's by the body's, a
  -- source row's at its image or through the source's placements.
  conn-put : ∀ N y {l} → Rel.Put (Out.rel (conn-rel n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)) N y l
                       → Rel.Put (Out.rel (conn-rel n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) N y l
  conn-put N y {l} = put-if ((ConnRel.C.isBody n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) N y) (body-eq N y) (λ _ pr → put→ (bφ N y) (proj₁ pr) , proj₂ pr)
    (λ _ → λ { (r , l₀ , inj₁ (e , (e₀ , x , u , nl)) , eq) →
                 r , l₀ , inj₁ (trans e (cong (_⊕ˡ annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* (up y)) (φ≡ (sφ N (up y)))) , (e₀ , x , u , nl→ (sφ N (up y)) nl)) , eq
             ; (r , l₀ , inj₂ (inj₁ (x , l′ , (pu , y*) , e)) , eq) → r , l₀ , inj₂ (inj₁ (x , l′ , (put→ (sφ N (up y)) pu , y*) , e)) , eq
             ; (r , l₀ , inj₂ (inj₂ (q , x , l′ , r* , pu , y* , e)) , eq) → r , l₀ , inj₂ (inj₂ (q , x , l′ , r* , put→ (sφ N (up y)) pu , y* , e)) , eq })

  -- Both, in the spelling `Coh` checks against.
  conn-same : ∀ N y → CohAt n (connect s b) (conn-rel n s b Fs Fb) ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ al al′ lk lk′ N y
  conn-same N y = same (conn-φ N y) (conn-nl N y) (conn-put N y)

-- A connect's map and late rows are its body's on the body's rows and
-- its source's one label down on the rest: coherent where both children are, the body's
-- scopes related by the hot's coherence and the outer environments'.
conn-coh : ∀ {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) (Fs : Full n s) (Fb : Full n b)
         → Coh n s Fs → Coh n b Fb → Coh n (connect s b) (conn-rel n s b Fs Fb)
conn-coh n s b Fs Fb cs cb ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ {Sp} {Sp′} al al′ lk lk′ = CC.conn-same
  where module CC = ConnCoh n s b Fs Fb cs cb ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ {Sp} {Sp′} al al′ lk lk′

------------------------------------------------------------------------
-- The one-to-one formers and `defer`, over any child

-- An elaborated scan's listings: its state scanned, then read off.
scanned-at : ∀ {Δ A B} n (f : B → A → B) z (s : Obs Timeline Δ (IE A)) (ρ : ℕ → All Tb.Listed Δ) p
           → (λ N → listC (3 + N) n (map proj₂ (scan (scanIE f) (z , marked begin) s)) (ρ N) p)
             ≡ (λ N → bind (bind (listC (3 + N) n s (ρ N) p) λ l → just (scanRows (scanIE f) (z , marked begin) l)) λ l → just (mapRows proj₂ l))
scanned-at n f z s ρ p = trans (listC-at (3 +_) n (map proj₂ (scan (scanIE f) (z , marked begin) s)) ρ p)
  (cong (λ (L : ℕ → Maybe (Tb.Listed _)) N → bind (L N) λ l → just (mapRows proj₂ l)) (listC-at (3 +_) n (scan (scanIE f) (z , marked begin) s) ρ p))

opaque
  map-rel : ∀ {Γ A B} n (f : A → B) (s : Obs Timeline Γ A) → Full n s → Full n (map f s)
  map-rel n f s Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let O = Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk in out-at (listC-at (3 +_) n (map f s) ρ p) (listC-at (3 +_) n (map (mapIE f) (elab ρι s)) ρ* p*) (map-tab f (Out.rel O)) (map-order f (Out.rel O) (Out.rest O)) (Out.bd-pin O) (Out.bd-pin* O)

  map-coh : ∀ {Γ A B} n (f : A → B) (s : Obs Timeline Γ A) (Fs : Full n s) → Coh n s Fs → Coh n (map f s) (map-rel n f s Fs)
  map-coh n f s Fs cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y =
    let c = cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y in
    same-at (listC-at (3 +_) n (map f s) ρ p) (listC-at (3 +_) n (map (mapIE f) (elab ρι s)) ρ* p*) (same (φ≡ c) (nl→ c) (put→ c))

  scan-rel : ∀ {Γ A B} n (f : B → A → B) (z : B) (s : Obs Timeline Γ A) → Full n s → Full n (scan f z s)
  scan-rel n f z s Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let O = Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk
        uP = λ N → listC-ok (3 + N) n s (uρ N) p
        uQ = λ N → listC-ok (3 + N) n (elab ρι s) (uρ* N) p*
    in out-at (listC-at (3 +_) n (scan f z s) ρ p) (scanned-at n f z (elab ρι s) ρ* p*) (scan-tab f z (Out.rel O) uP uQ) (scan-order f z (Out.rel O) uP uQ (Out.rest O)) (Out.bd-pin O) (Out.bd-pin* O)

  scan-coh : ∀ {Γ A B} n (f : B → A → B) (z : B) (s : Obs Timeline Γ A) (Fs : Full n s) → Coh n s Fs → Coh n (scan f z s) (scan-rel n f z s Fs)
  scan-coh n f z s Fs cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y =
    let c = cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y in
    same-at (listC-at (3 +_) n (scan f z s) ρ p) (scanned-at n f z (elab ρι s) ρ* p*) (same (φ≡ c) (nl→ c) (put→ c))

  take-rel : ∀ {Γ A} n i (q : A → Bool) (s : Obs Timeline Γ A) → Full n s → Full n (takeWhile i q s)
  take-rel n i q s Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let O = Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk in out-at (listC-at (3 +_) n (takeWhile i q s) ρ p) (listC-at (3 +_) n (takeWhile i (passes q) (elab ρι s)) ρ* p*) (take-tab i q (Out.rel O)) (take-order i q (Out.rel O) (Out.rest O)) (keep-map {i = i} {q = q} {c = λ N → TR (Tab n s ρ p N)} {Bd = Rel.Bd (Out.rel O)} (take-bd i q (Out.rel O)) (Out.bd-pin O))
        (keep-map {i = i} {q = passes q} {c = λ N → TR (Tab* n ρι s ρ* p* N)} {Bd = Rel.Bd* (Out.rel O)} (take-bd* i q (Out.rel O)) (Out.bd-pin* O))

  take-coh : ∀ {Γ A} n i (q : A → Bool) (s : Obs Timeline Γ A) (Fs : Full n s) → Coh n s Fs → Coh n (takeWhile i q s) (take-rel n i q s Fs)
  take-coh n i q s Fs cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same-at (listC-at (3 +_) n (takeWhile i q s) ρ p) (listC-at (3 +_) n (takeWhile i (passes q) (elab ρι s)) ρ* p*)
    (take-cong i q (Out.rel (Fs ρ uρ ρι ρ* uρ* E p p* a a* al lk)) (Out.rel (Fs ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′))
      (cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′) N y)

  defer-rel : ∀ {Γ A} n (l : Later Timeline Γ A) → Full n (Later.force l) → Full (suc n) (defer l)
  defer-rel n l Fl ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let O = Fl ρ uρ ρι ρ* uρ* env (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ]) (admits-step (lw env) a) (admits-step (lw* env) a*) (aligned-⊕ {Ψ = maps env} {ρ = ρ} al (ix 1) (ix 1) (λ ())) (linked-on {Ψ = maps env} {y = p} {y* = p*} (ix 1 ∷ []) (ix 1 ∷ []) ns-ix (λ l → linked-r (linked-l l (ix 1)) (ix 1)) lk)
    in out-at (listC-at (3 +_) (suc n) (defer l) ρ p) (listC-at (3 +_) (suc n) (elab ρι (defer l)) ρ* p*) (defer-tab p p* (Out.rel O)) (defer-order p p* (Out.rel O) (Out.rest O) al lk) (Out.bd-pin O) (Out.bd-pin* O)

  defer-coh : ∀ {Γ A} n (l : Later Timeline Γ A) (Fl : Full n (Later.force l)) → Coh n (Later.force l) Fl → Coh (suc n) (defer l) (defer-rel n l Fl)
  defer-coh n l Fl cl ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y =
    let al₁  = aligned-⊕ {Ψ = maps E}  {ρ = ρ} al  (ix 1) (ix 1) (λ ())
        al₁′ = aligned-⊕ {Ψ = maps E′} {ρ = ρ} al′ (ix 1) (ix 1) (λ ())
        lk₁  = linked-on {Ψ = maps E} {y = p} {y* = p*} (ix 1 ∷ []) (ix 1 ∷ []) ns-ix (λ l → linked-r (linked-l l (ix 1)) (ix 1)) lk
        lk₁′ = linked-on {Ψ = maps E′} {y = p} {y* = p*} (ix 1 ∷ []) (ix 1 ∷ []) ns-ix (λ l → linked-r (linked-l l (ix 1)) (ix 1)) lk′
    in
    same-at (listC-at (3 +_) (suc n) (defer l) ρ p) (listC-at (3 +_) (suc n) (elab ρι (defer l)) ρ* p*) (defer-cong p p* (Out.rel (Fl ρ uρ ρι ρ* uρ* E (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ]) (admits-step (lw E) a) (admits-step (lw* E) a*) al₁ lk₁))
                    (Out.rel (Fl ρ uρ ρι ρ* uρ* E′ (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ]) (admits-step (lw E′) a′) (admits-step (lw* E′) a*′) al₁′ lk₁′))
      (cl ρ uρ ρι ρ* uρ* E E′ ee (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
        (admits-step (lw E) a) (admits-step (lw E′) a′) (admits-step (lw* E) a*) (admits-step (lw* E′) a*′) al₁ al₁′ lk₁ lk₁′) N y)

------------------------------------------------------------------------
-- The leaves, whose maps read no environment

opaque
  cold-rel : ∀ {Γ A} n (m : From A 0) → Full {Γ} n (plain (cold (fixedˢ m)))
  cold-rel n m ρ uρ ρι ρ* uρ* env p p* a a* al lk = out-at (listC-at (3 +_) n (cold (fixed m)) ρ p) refl (cold-tab m n ρ* uρ* (lw* env) p p* a* (proj₁ a)) (cold-order m n ρ* uρ* (lw* env) (maps env) p p* a* (proj₁ a) al lk) same-bd same-bd

  cold-coh : ∀ {Γ A} n (m : From A 0) → Coh {Γ} n (plain (cold (fixedˢ m))) (cold-rel n m)
  cold-coh n m ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same-at (listC-at (3 +_) n (cold (fixed m)) ρ p) refl (same refl (λ nl → nl) (λ pl → pl))

  of-rel : ∀ {Γ A} n (xs : List A) → Full {Γ} n (of xs)
  of-rel n xs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    out-at (listC-at (3 +_) n (of xs) ρ p) (listC-at (3 +_) n (elab ρι (of xs)) ρ* p*) (of-tab xs (λ x → instEmit (value x) root) (λ _ → refl) p p*) (of-order xs _ _ (maps env) ρ p p* al lk) same-bd same-bd

  of-coh : ∀ {Γ A} n (xs : List A) → Coh {Γ} n (of xs) (of-rel n xs)
  of-coh n xs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same-at (listC-at (3 +_) n (of xs) ρ p) (listC-at (3 +_) n (elab ρι (of xs)) ρ* p*) (same refl (λ nl → nl) (λ pl → pl))

  empty-rel : ∀ {Γ A} n → Full {Γ} {A} n empty
  empty-rel n ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    out-at (listC-at (3 +_) n empty ρ p) (listC-at (3 +_) n empty ρ* p*) (of-tab [] (λ x → instEmit (value x) root) (λ _ → refl) p p*) (of-order [] _ _ (maps env) ρ p p* al lk) same-bd same-bd

  empty-coh : ∀ {Γ A} n → Coh {Γ} {A} n empty (empty-rel n)
  empty-coh n ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same-at (listC-at (3 +_) n empty ρ p) (listC-at (3 +_) n empty ρ* p*) (same refl (λ nl → nl) (λ pl → pl))

  spin-rel : ∀ {Γ A} (l : Later Timeline Γ A) → Full zero (defer l)
  spin-rel l ρ uρ ρι ρ* uρ* env p p* a a* al lk = out-at (listC-at (3 +_) zero (defer l) ρ p) (listC-at (3 +_) zero (elab ρι (defer l)) ρ* p*) (spin-tab p p*) (spin-order (maps env) ρ p p* al lk) same-bd same-bd

  spin-coh : ∀ {Γ A} (l : Later Timeline Γ A) → Coh zero (defer l) (spin-rel l)
  spin-coh l ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same-at (listC-at (3 +_) zero (defer l) ρ p) (listC-at (3 +_) zero (elab ρι (defer l)) ρ* p*) (same refl (λ nl → nl) (λ pl → pl))

------------------------------------------------------------------------
-- Every author subterm

-- EVERY AUTHOR SUBTERM'S CUTS CORRESPOND.  An author's cold only: a
-- `fresh` cold emits the position it is subscribed at, and its
-- elaboration is subscribed deeper, so no map matches its value to the
-- plain one.
rel : ∀ {Γ A} n (o : SObs Γ A) → Full n (plain o)

-- EVERY AUTHOR SUBTERM'S MAP AND LATE ROWS ARE ITS SUBSCRIPTIONS' (`Coh`): a leaf's map
-- reads no environment, a one-to-one former's is its child's through its
-- table, a `connected`'s is its hot's, and a `flatMap`'s and a
-- `connect`'s are their children's.
rel-coh : ∀ {Γ A} n (o : SObs Γ A) → Coh n (plain o) (rel n o)

rel n (cold (fixedˢ m)) = cold-rel n m
rel n empty             = empty-rel n
rel n (of xs)           = of-rel n xs
rel n (map f s)         = map-rel n f (plain s) (rel n s)
rel n (scan f z s)      = scan-rel n f z (plain s) (rel n s)
rel n (takeWhile i q s) = take-rel n i q (plain s) (rel n s)
rel n (flatMap op f s)  = flat-rel n op (λ a → plain (f a)) (plain s) (rel n s) (λ a → rel n (f a)) (λ a → rel-coh n (f a))
rel n (connect s b)     = conn-rel n (plain s) (plain b) (rel n s) (rel n b)
rel n (connected i)     ρ uρ ρι ρ* uρ* env p p* a a* al lk = hot env i uρ uρ* n p p* a a* al lk
rel zero    (defer l)   = spin-rel (plainˡ l)
rel (suc n) (defer l)   = defer-rel n (plainˡ l) (rel n (Later.force l))

rel-coh n (cold (fixedˢ m)) = cold-coh n m
rel-coh n empty             = empty-coh n
rel-coh n (of xs)           = of-coh n xs
rel-coh n (map f s)         = map-coh n f (plain s) (rel n s) (rel-coh n s)
rel-coh n (scan f z s)      = scan-coh n f z (plain s) (rel n s) (rel-coh n s)
rel-coh n (takeWhile i q s) = take-coh n i q (plain s) (rel n s) (rel-coh n s)
rel-coh n (flatMap op f s)  =
  flat-coh n op (λ a → plain (f a)) (plain s) (rel n s) (λ a → rel n (f a)) (λ a → rel-coh n (f a)) (rel-coh n s)
rel-coh n (connect s b)     = conn-coh n (plain s) (plain b) (rel n s) (rel n b) (rel-coh n s) (rel-coh n b)
rel-coh n (connected i)     ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ = ee i uρ uρ* n p p* a a′ a* a*′ al al′ lk lk′
rel-coh zero    (defer l)   = spin-coh (plainˡ l)
rel-coh (suc n) (defer l)   = defer-coh n (plainˡ l) (rel n (Later.force l)) (rel-coh n (Later.force l))
