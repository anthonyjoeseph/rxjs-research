{-# OPTIONS --safe --guardedness #-}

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
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (bind; scanRows; mapRows)
open import Data.Maybe using (Maybe; just)
open import simultaneous.SObs using (SObs; fixedˢ; plain; plainˡ; lone; ext; module Elaborate)
open import simultaneous.Listing using (UncutEnv; listC; listC-ok; listC-at)
open import simultaneous.TableCorr using (same-trans; Side; Rel; module Rel; Same; same; φ≡; nl→; lt→; put→)
open import simultaneous.TableKit using (TR)
open import simultaneous.Horizon using (module ConnBd)
open import simultaneous.HorizonTree using (bd; bdP; BdEnv)
open import denotation.Up using (up)
open import simultaneous.TablePos using (Ren; Tab; Tab*; alike-l; alike-r; _⊕ˡ_)
open import simultaneous.TableDen using (Maps; dbd; Aligned; aligned-⊕; Admits; admits-step; admits-wk)
open import simultaneous.TableFair using (LinkedOn; linked-on)
open import simultaneous.TableEnv using (out-at; same-at; Out; EnvR; EnvEq; CohAt; maps; lw; lw*; hot;
  Full; Coh)
open import simultaneous.TableMap using (map-tab)
open import simultaneous.PlaceRest using (map-order; scan-order)
open import simultaneous.TakeRest using (take-order)
open import simultaneous.TableTake using (take-tab; take-hears; take-cong)
open import simultaneous.TableScan using (scan-tab)
open import simultaneous.TableDefer using (Guard; Deferred; defer-tab; defer-cong)
open import simultaneous.DeferRest using (defer-guard; defer-order)
open import simultaneous.TableSide using (tab-side; side-at)
open import simultaneous.TableSpin using (spin-tab; spin-order)
open import simultaneous.TableOf using (of-tab)
open import simultaneous.BurstRest using (of-order)
open import simultaneous.TableCold using (cold-tab; cold-order; linked-ticks)
open import simultaneous.LayerRest using (flat-rel)
open import simultaneous.LayerCoh using (flat-coh)
open import simultaneous.TableFlat using (if-≡)
open import simultaneous.TableHot using (annZs; module ConnEnv)
open import simultaneous.ConnOld using (lk-tail)
open import simultaneous.ConnReader using (conn-hot-coh)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.ConnCx using (ConnCx)
open import simultaneous.ConnRecord using (module ConnRec)
open import simultaneous.ConnOrder using (module ConnOrd)
open import simultaneous.InstEmit using (instEmit; value; begin)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; passes; mapIE; scanIE; marked)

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
  lkS = linked-on {Ψ = maps env} {y = p} {y* = p*} (ix 1 ∷ []) (ix 1 ∷ ix 1 ∷ []) lk

  Rs : CE.Src Sp
  Rs = Fs ρ uρ ρι ρ* uρ* env (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
         (admits-step (lw env) a) (admits-step (lw* env) (admits-step (lw* env) a*)) alS lkS

  lkB : LinkedOn (CE.Ψ′ Rs) CE.ρ′ Sp (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  lkB = ConnFair.body-lk n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk

  Ob : Out n b CE.ρ′ CE.uρ′ (ext ρι) CE.ρ*′ CE.uρ*′ (CE.Ψ′ Rs) Sp CE.D′ CE.D*′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  Ob = Fb CE.ρ′ CE.uρ′ (ext ρι) CE.ρ*′ CE.uρ*′ (C.env′ Rs al lk) (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
         CE.body-ad CE.body-ad* (C.al′ Rs al lk) lkB

  -- What the connect is proven from, as one record.
  cx : ConnCx Γ A B
  cx = record { n = n ; s = s ; b = b ; ρ = ρ ; uρ = uρ ; ρι = ρι ; ρ* = ρ* ; uρ* = uρ* ; env = env ; p = p ; p* = p*
              ; a = a ; a* = a* ; Rs = Rs ; Ob = Ob ; al = al ; lk = lk }

conn-rel : ∀ {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) → Full n s → Full n b → Full n (connect s b)
conn-rel {Γ} {A} n s b Fs Fb ρ uρ {Δ} ρι ρ* uρ* env p p* a a* {Sp} al lk =
  out-at refl refl (cong (λ (β : BdEnv (A ∷ Γ)) → ConnBd.CBd p (λ N → TR (Tab n s ρ (p ⊕ [ ix 1 ]) N)) (λ N → TR (Tab n b CE.ρ′ (p ⊕ [ ix 0 ]) N)) (bdP n s ρ uρ (dbd (lw env)) (p ⊕ [ ix 1 ])) (bdP n b CE.ρ′ CE.uρ′ β (p ⊕ [ ix 0 ]))) (sym CE.D′-bd))
      (cong (λ (β : BdEnv _) → ConnBd.CBd p* (λ N → TR (Tab n (annotate (elab ρι s)) ρ* (p* ⊕ [ ix 1 ]) N)) (λ N → TR (Tab n (elab (ext ρι) b) CE.ρ*′ (p* ⊕ [ ix 0 ]) N)) (bd n (annotate (elab ρι s)) ρ* uρ* (dbd (lw* env)) (p* ⊕ [ ix 1 ])) (bd n (elab (ext ρι) b) CE.ρ*′ CE.uρ*′ β (p* ⊕ [ ix 0 ]))) (sym CE.D*′-bd))
      (ConnRec.ct-rel cx) (ConnOrd.conn-order cx) (λ h → h)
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

  ee′ : EnvEq ((ConnRel.C.env′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) al lk) ((ConnRel.C.env′ n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) al′ lk′)
  ee′ (here refl) = conn-hot-coh n s ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) sφ al al′ lk lk′
  ee′ (there j) u u* n′ q q* ad ad′ ad* ad*′ al₁ al₁′ lk₁ lk₁′ N′ y′ =
    same-trans (Conn.old-hot n s b ρ uρ ρι ρ* uρ* E p p* a a* (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) lk j u u* n′ q q* ad ad* al₁ lk₁ N′ y′)
      (same-trans (ee j uρ uρ* n′ q q* (admits-wk (ConnRel.CE.hD n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) ad) (admits-wk (ConnRel.CE.hD n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) ad′)
               (admits-wk (ConnRel.CE.hD* n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) ad*) (admits-wk (ConnRel.CE.hD* n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) ad*′) (λ i → al₁ (there i)) (λ i → al₁′ (there i)) (lk-tail {Ψ = Ψ₁} {q = q} {q* = q*} lk₁) (lk-tail {Ψ = Ψ₁′} {q = q} {q* = q*} lk₁′) N′ y′)
        (Conn.hot-old n s b ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) lk′ j u u* n′ q q* ad′ ad*′ al₁′ lk₁′ N′ y′))

  -- The bodies' maps, alike.  No type is stated: `cb`'s own is this one
  -- up to the wrapping its hidden-argument parameters pick up, and the two
  -- would be compared by unfolding both bodies' records.
  bφ = cb (ConnRel.CE.ρ′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.CE.uρ′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ext ρι) (ConnRel.CE.ρ*′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.CE.uρ*′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) ((ConnRel.C.env′ n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) al lk) ((ConnRel.C.env′ n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) al′ lk′) ee′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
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
                  (λ _ nl (lt , ni) → nl→ (sφ N (up y)) (λ lt₀ → nl (lt₀ , ni)) lt)

  conn-lt : ∀ N y → Rel.Late (Out.rel (conn-rel n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)) N y
                  → Rel.Late (Out.rel (conn-rel n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) N y
  conn-lt N y = put-if ((ConnRel.C.isBody n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) N y) (body-eq N y) (λ _ → lt→ (bφ N y))
                  (λ _ (l , ni) → lt→ (sφ N (up y)) l , ni)

  -- The placements, alike on each branch: the body's by the body's, a
  -- source row's at its image or through the source's placements.
  conn-put : ∀ N y {l} → Rel.Put (Out.rel (conn-rel n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)) N y l
                       → Rel.Put (Out.rel (conn-rel n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) N y l
  conn-put N y {l} = put-if ((ConnRel.C.isBody n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) N y) (body-eq N y) (λ _ pr → put→ (bφ N y) (proj₁ pr) , proj₂ pr)
    (λ _ → λ { (r , l₀ , inj₁ (e , (e₀ , x , u , nl)) , eq) →
                 r , l₀ , inj₁ (trans e (cong (_⊕ˡ annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* (up y)) (φ≡ (sφ N (up y)))) , (e₀ , x , u , nl→ (sφ N (up y)) nl)) , eq
             ; (r , l₀ , inj₂ (inj₁ (x , lt , l′ , (pu , y*) , hid , e)) , eq) → r , l₀ , inj₂ (inj₁ (x , lt→ (sφ N (up y)) lt , l′ , (put→ (sφ N (up y)) pu , y*) , (λ z un → lt→ (sφ N (up y)) (hid z un)) , e)) , eq
             ; (r , l₀ , inj₂ (inj₂ (q , x , l′ , r* , pu , y* , e)) , eq) → r , l₀ , inj₂ (inj₂ (q , x , l′ , r* , put→ (sφ N (up y)) pu , y* , e)) , eq })

  -- Both, in the spelling `Coh` checks against.
  conn-same : ∀ N y → CohAt n (connect s b) (conn-rel n s b Fs Fb) ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ al al′ lk lk′ N y
  conn-same N y = same (conn-φ N y) (conn-nl N y) (conn-lt N y) (conn-put N y)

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
    let O  = Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk
        e  = listC-at (3 +_) n (map f s) ρ p
        e* = listC-at (3 +_) n (map (mapIE f) (elab ρι s)) ρ* p*
        S  = side-at e refl (tab-side true n (map f s) ρ uρ (lw env) p a)
        S* = side-at e* refl (tab-side false n (elab ρι (map f s)) ρ* uρ* (lw* env) p* a*)
    in out-at e e* refl refl (map-tab f (Out.rel O) S S*) (map-order f (Out.rel O) S S* (Out.rest O)) (Out.hears O)

  map-coh : ∀ {Γ A B} n (f : A → B) (s : Obs Timeline Γ A) (Fs : Full n s) → Coh n s Fs → Coh n (map f s) (map-rel n f s Fs)
  map-coh n f s Fs cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y =
    let c = cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y in
    same-at (listC-at (3 +_) n (map f s) ρ p) (listC-at (3 +_) n (map (mapIE f) (elab ρι s)) ρ* p*) refl refl refl refl (same (φ≡ c) (nl→ c) (lt→ c) (put→ c))

  scan-rel : ∀ {Γ A B} n (f : B → A → B) (z : B) (s : Obs Timeline Γ A) → Full n s → Full n (scan f z s)
  scan-rel n f z s Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let O  = Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk
        e  = listC-at (3 +_) n (scan f z s) ρ p
        e* = scanned-at n f z (elab ρι s) ρ* p*
        S  = side-at e refl (tab-side true n (scan f z s) ρ uρ (lw env) p a)
        S* = side-at e* refl (tab-side false n (elab ρι (scan f z s)) ρ* uρ* (lw* env) p* a*)
        uP = λ N → listC-ok (3 + N) n s (uρ N) p
        uQ = λ N → listC-ok (3 + N) n (elab ρι s) (uρ* N) p*
    in out-at e e* refl refl (scan-tab f z (Out.rel O) uP uQ S S*) (scan-order f z (Out.rel O) uP uQ S S* (Out.rest O)) (Out.hears O)

  scan-coh : ∀ {Γ A B} n (f : B → A → B) (z : B) (s : Obs Timeline Γ A) (Fs : Full n s) → Coh n s Fs → Coh n (scan f z s) (scan-rel n f z s Fs)
  scan-coh n f z s Fs cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y =
    let c = cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y in
    same-at (listC-at (3 +_) n (scan f z s) ρ p) (scanned-at n f z (elab ρι s) ρ* p*) refl refl refl refl (same (φ≡ c) (nl→ c) (lt→ c) (put→ c))

  take-rel : ∀ {Γ A} n i (q : A → Bool) (s : Obs Timeline Γ A) → Full n s → Full n (takeWhile i q s)
  take-rel n i q s Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let O  = Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk
        e  = listC-at (3 +_) n (takeWhile i q s) ρ p
        e* = listC-at (3 +_) n (takeWhile i (passes q) (elab ρι s)) ρ* p*
        S  = side-at e refl (tab-side true n (takeWhile i q s) ρ uρ (lw env) p a)
        S* = side-at e* refl (tab-side false n (elab ρι (takeWhile i q s)) ρ* uρ* (lw* env) p* a*)
    in out-at e e* refl refl (take-tab i q (Out.rel O) S S*) (take-order i q (Out.rel O) S S* (Out.rest O)) (λ h → Out.hears O (take-hears i q (Out.rel O) S S* h))

  take-coh : ∀ {Γ A} n i (q : A → Bool) (s : Obs Timeline Γ A) (Fs : Full n s) → Coh n s Fs → Coh n (takeWhile i q s) (take-rel n i q s Fs)
  take-coh n i q s Fs cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same-at (listC-at (3 +_) n (takeWhile i q s) ρ p) (listC-at (3 +_) n (takeWhile i (passes q) (elab ρι s)) ρ* p*) refl refl refl refl
    (take-cong i q (Out.rel (Fs ρ uρ ρι ρ* uρ* E p p* a a* al lk)) (Out.rel (Fs ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′))
      (cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′) N y)

-- THE DEFER'S BODY, one label down, and what it owes the marker: the
-- defer's own table holds the marker, and no row of a tree's table lies
-- over a boundary of the tree's.
module DeferRel {Γ A} n (l : Later Timeline Γ A) (Fl : Full n (Later.force l))
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*) {Sp} (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where

  al₁ : Aligned (maps env) ρ Sp (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
  al₁ = aligned-⊕ {Ψ = maps env} {ρ = ρ} al (ix 1) (ix 1) (λ ())

  lk₁ : LinkedOn (maps env) ρ Sp (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
  lk₁ = linked-on {Ψ = maps env} {y = p} {y* = p*} (ix 1 ∷ []) (ix 1 ∷ []) lk

  O : Out n (Later.force l) ρ uρ ρι ρ* uρ* (maps env) Sp (lw env) (lw* env) (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
  O = Fl ρ uρ ρι ρ* uρ* env (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ]) (admits-step (lw env) a) (admits-step (lw* env) a*) al₁ lk₁

  G : Guard p p* (Out.rel O)
  G = defer-guard p p* (Out.rel O) (Out.rest O) lk

  S : Side (Deferred p (Tab n (Later.force l) ρ (p ⊕ [ ix 1 ]))) (bdP n (Later.force l) ρ uρ (dbd (lw env)) (p ⊕ [ ix 1 ])) p
  S = side-at (listC-at (3 +_) (suc n) (defer l) ρ p) refl (tab-side true (suc n) (defer l) ρ uρ (lw env) p a)

  S* : Side (Deferred p* (Tab* n ρι (Later.force l) ρ* (p* ⊕ [ ix 1 ]))) (bd n (elab ρι (Later.force l)) ρ* uρ* (dbd (lw* env)) (p* ⊕ [ ix 1 ])) p*
  S* = side-at (listC-at (3 +_) (suc n) (elab ρι (defer l)) ρ* p*) refl (tab-side false (suc n) (elab ρι (defer l)) ρ* uρ* (lw* env) p* a*)

opaque
  defer-rel : ∀ {Γ A} n (l : Later Timeline Γ A) → Full n (Later.force l) → Full (suc n) (defer l)
  defer-rel n l Fl ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    out-at (listC-at (3 +_) (suc n) (defer l) ρ p) (listC-at (3 +_) (suc n) (elab ρι (defer l)) ρ* p*) refl refl (defer-tab p p* (Out.rel O) G S S*) (defer-order p p* (Out.rel O) G S S* (Out.rest O) lk) (Out.hears O)
    where open DeferRel n l Fl ρ uρ ρι ρ* uρ* env p p* a a* al lk

  defer-coh : ∀ {Γ A} n (l : Later Timeline Γ A) (Fl : Full n (Later.force l)) → Coh n (Later.force l) Fl → Coh (suc n) (defer l) (defer-rel n l Fl)
  defer-coh n l Fl cl ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y =
    let module D₁ = DeferRel n l Fl ρ uρ ρι ρ* uρ* E p p* a a* al lk
        module D₂ = DeferRel n l Fl ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′
        r = defer-cong p p* (Out.rel D₁.O) (Out.rel D₂.O) D₁.G D₂.G
              (cl ρ uρ ρι ρ* uρ* E E′ ee (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
                (admits-step (lw E) a) (admits-step (lw E′) a′) (admits-step (lw* E) a*) (admits-step (lw* E′) a*′) D₁.al₁ D₂.al₁ D₁.lk₁ D₂.lk₁) {D₁.S} {D₁.S*} {D₂.S} {D₂.S*} N y
    in same-at (listC-at (3 +_) (suc n) (defer l) ρ p) (listC-at (3 +_) (suc n) (elab ρι (defer l)) ρ* p*) refl refl refl refl (same (φ≡ r) (nl→ r) (lt→ r) (put→ r))

------------------------------------------------------------------------
-- The leaves, whose maps read no environment

opaque
  cold-rel : ∀ {Γ A} n (m : From A 0) → Full {Γ} n (plain (cold (fixedˢ m)))
  cold-rel n m ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let e  = listC-at (3 +_) n (cold (fixed m)) ρ p
        S  = side-at e refl (tab-side true n (cold (fixed m)) ρ uρ (lw env) p a)
        S* = tab-side false n (elab ρι (cold (fixed m))) ρ* uρ* (lw* env) p* a*
    in out-at e refl refl refl (cold-tab m n ρ* uρ* (lw* env) p p* a* (linked-ticks {Ψ = maps env} {ρ} lk) S S*) (cold-order m n ρ* uρ* (lw* env) (maps env) p p* a* al lk S S*) (λ ())

  cold-coh : ∀ {Γ A} n (m : From A 0) → Coh {Γ} n (plain (cold (fixedˢ m))) (cold-rel n m)
  cold-coh n m ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same-at (listC-at (3 +_) n (cold (fixed m)) ρ p) refl refl refl refl refl (same refl (λ nl → nl) (λ l → l) (λ pl → pl))

  of-rel : ∀ {Γ A} n (xs : List A) → Full {Γ} n (of xs)
  of-rel n xs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let e  = listC-at (3 +_) n (of xs) ρ p
        e* = listC-at (3 +_) n (elab ρι (of xs)) ρ* p*
        S  = side-at e refl (tab-side true n (of xs) ρ uρ (lw env) p a)
        S* = side-at e* refl (tab-side false n (elab ρι (of xs)) ρ* uρ* (lw* env) p* a*)
    in out-at e e* refl refl (of-tab xs (λ x → instEmit (value x) root) (λ _ → refl) p p* S S*) (of-order xs _ _ (maps env) ρ p p* S S* al lk) (λ ())

  of-coh : ∀ {Γ A} n (xs : List A) → Coh {Γ} n (of xs) (of-rel n xs)
  of-coh n xs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same-at (listC-at (3 +_) n (of xs) ρ p) (listC-at (3 +_) n (elab ρι (of xs)) ρ* p*) refl refl refl refl (same refl (λ nl → nl) (λ l → l) (λ pl → pl))

  empty-rel : ∀ {Γ A} n → Full {Γ} {A} n empty
  empty-rel n ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let e  = listC-at (3 +_) n empty ρ p
        e* = listC-at (3 +_) n empty ρ* p*
        S  = side-at e refl (tab-side true n empty ρ uρ (lw env) p a)
        S* = side-at e* refl (tab-side false n empty ρ* uρ* (lw* env) p* a*)
    in out-at e e* refl refl (of-tab [] (λ x → instEmit (value x) root) (λ _ → refl) p p* S S*) (of-order [] _ _ (maps env) ρ p p* S S* al lk) (λ ())

  empty-coh : ∀ {Γ A} n → Coh {Γ} {A} n empty (empty-rel n)
  empty-coh n ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same-at (listC-at (3 +_) n empty ρ p) (listC-at (3 +_) n empty ρ* p*) refl refl refl refl (same refl (λ nl → nl) (λ l → l) (λ pl → pl))

  spin-rel : ∀ {Γ A} (l : Later Timeline Γ A) → Full zero (defer l)
  spin-rel l ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let e  = listC-at (3 +_) zero (defer l) ρ p
        e* = listC-at (3 +_) zero (elab ρι (defer l)) ρ* p*
        S  = side-at e refl (tab-side true zero (defer l) ρ uρ (lw env) p a)
        S* = side-at e* refl (tab-side false zero (elab ρι (defer l)) ρ* uρ* (lw* env) p* a*)
    in out-at e e* refl refl (spin-tab p p* S S*) (spin-order (maps env) ρ p p* S S* al lk) (λ ())

  spin-coh : ∀ {Γ A} (l : Later Timeline Γ A) → Coh zero (defer l) (spin-rel l)
  spin-coh l ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same-at (listC-at (3 +_) zero (defer l) ρ p) (listC-at (3 +_) zero (elab ρι (defer l)) ρ* p*) refl refl refl refl (same refl (λ nl → nl) (λ l → l) (λ pl → pl))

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
