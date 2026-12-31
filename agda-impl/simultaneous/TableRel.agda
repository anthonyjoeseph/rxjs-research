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
-- relates the plain hot to the elaborated one for its body.
--
-- Each case touches only its own operator: a one-to-one former carries
-- its child's record through its operator's table (`map-tab`,
-- `scan-tab`, `take-tab`, `defer-tab`) and its child's order facts
-- through the rows it keeps; `flatMap` and `connect` take their
-- children's records for every environment, so their cases never unfold
-- a child's elaboration.
module simultaneous.TableRel where

open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_])
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; LaterOf; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Timeline; ending)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (Unbatched; fixedˢ; plain; timedˡ; ext; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (same-trans; Rel; module Rel; Same; same; φ≡; nl→; lt→; put→)
open import denotation.Up using (up)
open import simultaneous.TablePos using (Ren; alike-l; alike-r)
open import simultaneous.TableDen using (Maps; Aligned; Admits; admits-step; admits-wk)
open import simultaneous.TableFair using (LinkedOn; linked-on)
open import simultaneous.TableEnv using (out-at; same-at; Out; EnvR; EnvEq; CohAt; maps; lw; lw*; Full; Coh)
open import simultaneous.JoinedRead using (module JoinedRead; joined-coh)
open import simultaneous.TableFormers using (map-rel; map-coh; scan-rel; scan-coh; take-rel; take-coh; defer-rel; defer-coh; cold-rel; cold-coh; of-rel; of-coh; empty-rel; empty-coh; spin-rel; spin-coh)
open import simultaneous.LayerRest using (flat-rel)
open import simultaneous.LayerCoh using (flat-coh)
open import simultaneous.TableFlat using (if-≡)
open import simultaneous.TableHot using (module ConnEnv)
open import simultaneous.ConnOld using (lk-tail)
open import simultaneous.ConnReader using (conn-hot-coh)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.ConnCx using (ConnCx)
open import simultaneous.ConnRecord using (module ConnRec)
open import simultaneous.ConnOrder using (module ConnOrd)

open Elaborate {C = Timeline} ending using (IE; elab; passes; mapIE; scanIE)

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
  alS : Aligned (maps env) ρ Sp (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
  alS i N = alike-r (alike-l (al i N) (ix 1) (λ _ _ ())) (ix 1)

  lkS : LinkedOn (maps env) ρ Sp (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
  lkS = linked-on {Ψ = maps env} {y = p} {y* = p*} (ix 1 ∷ []) (ix 1 ∷ []) lk

  Rs : CE.Src Sp
  Rs = Fs ρ uρ ρι ρ* uρ* env (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
         (admits-step (lw env) a) (admits-step (lw* env) a*) alS lkS

  lkB : LinkedOn (CE.Ψ′ Rs) CE.ρ′ Sp (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  lkB = ConnFair.body-lk n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk

  Ob : Out n b (elab (ext ρι) b) CE.ρ′ CE.uρ′ (ext ρι) CE.ρ*′ CE.uρ*′ (CE.Ψ′ Rs) Sp CE.D′ CE.D*′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  Ob = Fb CE.ρ′ CE.uρ′ (ext ρι) CE.ρ*′ CE.uρ*′ (C.env′ Rs al lk) (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
         CE.body-ad CE.body-ad* (C.al′ Rs al lk) lkB

  -- What the connect is proven from, as one record.
  cx : ConnCx Γ A B
  cx = record { n = n ; s = s ; b = b ; ρ = ρ ; uρ = uρ ; ρι = ρι ; ρ* = ρ* ; uρ* = uρ* ; env = env ; p = p ; p* = p*
              ; a = a ; a* = a* ; Rs = Rs ; Ob = Ob ; al = al ; lk = lk }

conn-rel : ∀ {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) → Full n s → Full n b → Full n (connect s b)
conn-rel {Γ} {A} n s b Fs Fb ρ uρ {Δ} ρι ρ* uρ* env p p* a a* {Sp} al lk =
  out-at refl refl (C.ConnTab.ct-hangs Rs Ob al lk) (C.ConnTab.ct-hangs* Rs Ob al lk)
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
  sφ = cs ρ uρ ρι ρ* uρ* E E′ ee (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
         (admits-step (lw E) a) (admits-step (lw E′) a′)
         (admits-step (lw* E) a*) (admits-step (lw* E′) a*′) (ConnRel.alS n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.alS n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.lkS n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.lkS n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)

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

  -- The connect's record in each environment, before its hangs are
  -- spelled as its tree's.
  Rₑ  = ConnRec.ct-rel (ConnRel.cx n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)
  Rₑ′ = ConnRec.ct-rel (ConnRel.cx n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)

  -- The map: the body's on the body's rows, the source's one label down
  -- on the rest.
  conn-φ : ∀ N y → Rel.φ Rₑ N y
                 ≡ Rel.φ Rₑ′ N y
  conn-φ N y = if-≡ (body-eq N y) (λ _ → φ≡ (bφ N y)) (λ _ → cong (_⊕ [ ix 0 ]) (φ≡ (sφ N (up y))))

  -- The late rows, alike on each branch.
  conn-nl : ∀ N y → ¬ Rel.Late Rₑ N y
                  → ¬ Rel.Late Rₑ′ N y
  conn-nl N y = late-if ((ConnRel.C.isBody n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) N y) (body-eq N y) (λ _ → nl→ (bφ N y))
                  (λ _ nl (lt , ni) → nl→ (sφ N (up y)) (λ lt₀ → nl (lt₀ , ni)) lt)

  conn-lt : ∀ N y → Rel.Late Rₑ N y
                  → Rel.Late Rₑ′ N y
  conn-lt N y = put-if ((ConnRel.C.isBody n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) N y) (body-eq N y) (λ _ → lt→ (bφ N y))
                  (λ _ (l , ni) → lt→ (sφ N (up y)) l , ni)

  -- The placements, alike on each branch: the body's by the body's, a
  -- source row's at its image or through the source's placements.
  conn-put : ∀ N y {l} → Rel.Put Rₑ N y l
                       → Rel.Put Rₑ′ N y l
  conn-put N y {l} = put-if ((ConnRel.C.isBody n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) N y) (body-eq N y) (λ _ pr → put→ (bφ N y) (proj₁ pr) , proj₂ pr)
    (λ _ → λ { (r , l₀ , inj₁ (e , (e₀ , x , u , nl)) , eq) →
                 r , l₀ , inj₁ (trans e (φ≡ (sφ N (up y))) , (e₀ , x , u , nl→ (sφ N (up y)) nl)) , eq
             ; (r , l₀ , inj₂ (inj₁ (x , lt , (pu , y*) , hid)) , eq) → r , l₀ , inj₂ (inj₁ (x , lt→ (sφ N (up y)) lt , (put→ (sφ N (up y)) pu , y*) , (λ z un → lt→ (sφ N (up y)) (hid z un)))) , eq
             ; (r , l₀ , inj₂ (inj₂ (q , x , r* , pu , y*)) , eq) → r , l₀ , inj₂ (inj₂ (q , x , r* , put→ (sφ N (up y)) pu , y*)) , eq })

  -- Both, in the spelling `Coh` checks against.
  conn-same : ∀ N y → CohAt n (connect s b) (conn-rel n s b Fs Fb) ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ al al′ lk lk′ N y
  conn-same N y = same-at refl refl (H.ct-hangs R₁ O₁ al lk) (H′.ct-hangs R₂ O₂ al′ lk′) (H.ct-hangs* R₁ O₁ al lk) (H′.ct-hangs* R₂ O₂ al′ lk′)
    (same (conn-φ N y) (conn-nl N y) (conn-lt N y) (conn-put N y))
    where
      module H  = Conn.ConnTab n s b ρ uρ ρι ρ* uρ* E p p* a a*
      module H′ = Conn.ConnTab n s b ρ uρ ρι ρ* uρ* E′ p p* a′ a*′
      R₁ = ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk
      O₁ = ConnRel.Ob n s b Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk
      R₂ = ConnRel.Rs n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′
      O₂ = ConnRel.Ob n s b Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′

-- A connect's map and late rows are its body's on the body's rows and
-- its source's one label down on the rest: coherent where both children are, the body's
-- scopes related by the hot's coherence and the outer environments'.
conn-coh : ∀ {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) (Fs : Full n s) (Fb : Full n b)
         → Coh n s Fs → Coh n b Fb → Coh n (connect s b) (conn-rel n s b Fs Fb)
conn-coh n s b Fs Fb cs cb ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ {Sp} {Sp′} al al′ lk lk′ = CC.conn-same
  where module CC = ConnCoh n s b Fs Fb cs cb ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ {Sp} {Sp′} al al′ lk lk′

------------------------------------------------------------------------
-- Every author subterm

-- EVERY AUTHOR SUBTERM'S CUTS CORRESPOND.  An author's cold only: a
-- `fresh` cold emits the position it is subscribed at, and its
-- elaboration is subscribed deeper, so no map matches its value to the
-- plain one.
rel : ∀ {Γ A} n (o : Unbatched Γ A) → Full n (plain o)

-- EVERY AUTHOR SUBTERM'S MAP AND LATE ROWS ARE ITS SUBSCRIPTIONS' (`Coh`): a leaf's map
-- reads no environment, a one-to-one former's is its child's through its
-- table, a `connected`'s is its hot's, and a `flatMap`'s and a
-- `connect`'s are their children's.
rel-coh : ∀ {Γ A} n (o : Unbatched Γ A) → Coh n (plain o) (rel n o)

rel n (cold (fixedˢ m)) = cold-rel n m
rel n empty             = empty-rel n
rel n (of xs)           = of-rel n xs
rel n (map f s)         = map-rel n f (plain s) (rel n s)
rel n (scan f z s)      = scan-rel n f z (plain s) (rel n s)
rel n (takeWhile i q s) = take-rel n i q (plain s) (rel n s)
rel n (flatMap op f s)  = flat-rel n op (λ a → plain (f a)) (plain s) (rel n s) (λ a → rel n (f a)) (λ a → rel-coh n (f a))
rel n (connect s b)     = conn-rel n (plain s) (plain b) (rel n s) (rel n b)
rel n (connected i)     ρ uρ ρι ρ* uρ* env p p* a a* al lk = JoinedRead.joined-out n i ρ uρ ρι ρ* uρ* env p p* a a* al lk
rel zero    (defer l)   = spin-rel (timedˡ l)
rel (suc n) (defer l)   = defer-rel n (timedˡ l) (rel n (LaterOf.force l))

rel-coh n (cold (fixedˢ m)) = cold-coh n m
rel-coh n empty             = empty-coh n
rel-coh n (of xs)           = of-coh n xs
rel-coh n (map f s)         = map-coh n f (plain s) (rel n s) (rel-coh n s)
rel-coh n (scan f z s)      = scan-coh n f z (plain s) (rel n s) (rel-coh n s)
rel-coh n (takeWhile i q s) = take-coh n i q (plain s) (rel n s) (rel-coh n s)
rel-coh n (flatMap op f s)  =
  flat-coh n op (λ a → plain (f a)) (plain s) (rel n s) (λ a → rel n (f a)) (λ a → rel-coh n (f a)) (rel-coh n s)
rel-coh n (connect s b)     = conn-coh n (plain s) (plain b) (rel n s) (rel n b) (rel-coh n s) (rel-coh n b)
-- Rebuilt from its parts, or the two readers' whole records are compared.
rel-coh n (connected i)     ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same (φ≡ r) (nl→ r) (lt→ r) (put→ r)
  where r = joined-coh n i ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y
rel-coh zero    (defer l)   = spin-coh (timedˡ l)
rel-coh (suc n) (defer l)   = defer-coh n (timedˡ l) (rel n (LaterOf.force l)) (rel-coh n (LaterOf.force l))
