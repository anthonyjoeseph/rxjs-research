{-# OPTIONS --safe --guardedness #-}

-- A CONNECT'S CASE OF THE RECORD, over any two programs its children are
-- read as: from the source's record and the body's, in the scope the
-- source's hot extends, the connect's (`conn-rel`), and its coherence
-- from theirs (`conn-coh`).
module sobs.proof.connect.ConnRel where

open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_])
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; connect)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Timeline)
import quickcheck.Tabled as Tb
open import sobs.implementation.Operators using (ext)
open import library.Listing using (UncutEnv)
open import sobs.proof.common.RelRecord using (same-trans; Rel; module Rel; Same; same; φ≡; nl→; lt→; put→)
open import denotation.Up using (up)
open import library.TablePos using (alike-l; alike-r)
open import sobs.proof.common.ElabTab using (Ren; Elabs)
open import library.TableDen using (Maps; Aligned; Admits; admits-step; admits-wk)
open import library.TableFair using (LinkedOn; linked-on)
open import sobs.proof.common.TableEnv using (out-at; same-at; Out; EnvR; EnvEq; maps; lw; lw*)
open import sobs.proof.common.Full using (CohAt; Full; Coh)
open import sobs.proof.flatMap.TableFlat using (if-≡)
open import sobs.proof.connect.TableHot using (module ConnEnv)
open import sobs.proof.connect.ConnOld using (lk-tail)
open import sobs.proof.connect.ConnReader using (conn-hot-coh)
open import sobs.proof.connect.ConnTable using (module Conn)
open import sobs.proof.connect.ConnFair using (module ConnFair)
open import sobs.proof.connect.ConnCx using (ConnCx)
open import sobs.proof.connect.ConnRecord using (module ConnRec)
open import sobs.proof.connect.ConnOrder using (module ConnOrd)

-- THE CONNECT'S CHILDREN: the source's record, two labels down, and the
-- body's, in the scope the source's hot extends; and the connect's.
module ConnRel {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) (es : Elabs Γ A) (eb : Elabs (A ∷ Γ) B) (Fs : Full n s es) (Fb : Full n b eb)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*) {Sp} (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
  module CE = ConnEnv n s ρ uρ ρι (es ρι) ρ* uρ* env p p* a a*
  module C  = Conn n s b ρ uρ ρι (es ρι) (eb (ext ρι)) ρ* uρ* env p p* a a*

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
  lkB = ConnFair.body-lk n s ρ uρ ρι (es ρι) ρ* uρ* env p p* a a* Rs lk

  Ob : Out n b (eb (ext ρι)) CE.ρ′ CE.uρ′ (ext ρι) CE.ρ*′ CE.uρ*′ (CE.Ψ′ Rs) Sp CE.D′ CE.D*′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
  Ob = Fb CE.ρ′ CE.uρ′ (ext ρι) CE.ρ*′ CE.uρ*′ (C.env′ Rs al lk) (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
         CE.body-ad CE.body-ad* (C.al′ Rs al lk) lkB

  -- What the connect is proven from, as one record.
  cx : ConnCx Γ A B
  cx = record { n = n ; s = s ; b = b ; ρ = ρ ; uρ = uρ ; ρι = ρι ; sᵉ = es ρι ; bᵉ = eb (ext ρι) ; ρ* = ρ* ; uρ* = uρ* ; env = env ; p = p ; p* = p*
              ; a = a ; a* = a* ; Rs = Rs ; Ob = Ob ; al = al ; lk = lk }

  -- Each tree's hangs, spelled as the record's.
  hangs  = C.ConnTab.ct-hangs Rs Ob al lk
  hangs* = C.ConnTab.ct-hangs* Rs Ob al lk

  -- The connect's record.  Read through this module by name: an `open` of
  -- its application copies everything it holds.
  whole : Out n (connect s b) (connect (es ρι) (eb (ext ρι))) ρ uρ ρι ρ* uρ* (maps env) Sp (lw env) (lw* env) p p*
  whole = out-at refl refl hangs hangs* (ConnRec.ct-rel cx) (ConnOrd.conn-order cx) (λ h → h)

conn-rel : ∀ {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) {es : Elabs Γ A} {eb : Elabs (A ∷ Γ) B}
         → Full n s es → Full n b eb → Full n (connect s b) (λ ρι → connect (es ρι) (eb (ext ρι)))
conn-rel n s b {es} {eb} Fs Fb ρ uρ ρι ρ* uρ* env p p* a a* al lk = ConnRel.whole n s b es eb Fs Fb ρ uρ ρι ρ* uρ* env p p* a a* al lk

-- Rows late alike on each branch of a test are late alike under it.
put-if : ∀ (c : Bool) {c′} {A A′ B B′ : Set} → c ≡ c′ → (c ≡ true → A → A′) → (c ≡ false → B → B′) → (if c then A else B) → (if c′ then A′ else B′)
put-if true  refl t _ = t refl
put-if false refl _ f = f refl

late-if : ∀ (c : Bool) {c′} {A A′ B B′ : Set} → c ≡ c′ → (c ≡ true → ¬ A → ¬ A′) → (c ≡ false → ¬ B → ¬ B′)
        → ¬ (if c then A else B) → ¬ (if c′ then A′ else B′)
late-if true  refl t _ = t refl
late-if false refl _ f = f refl

-- A connect's two environments: its children's coherence at each.
module ConnCoh {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) (es : Elabs Γ A) (eb : Elabs (A ∷ Γ) B) (Fs : Full n s es) (Fb : Full n b eb)
  (cs : Coh n s Fs) (cb : Coh n b Fb)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (E E′ : EnvR ρ ρι ρ*) (ee : EnvEq E E′) (p p* : Pos)
  (a : Admits (lw E) p) (a′ : Admits (lw E′) p) (a* : Admits (lw* E) p*) (a*′ : Admits (lw* E′) p*)
  {Sp Sp′} (al : Aligned (maps E) ρ Sp p p*) (al′ : Aligned (maps E′) ρ Sp′ p p*) (lk : LinkedOn (maps E) ρ Sp p p*) (lk′ : LinkedOn (maps E′) ρ Sp′ p p*) where

  sφ : ∀ N y → Same (Out.rel (ConnRel.Rs n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)) (Out.rel (ConnRel.Rs n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) N y
  sφ = cs ρ uρ ρι ρ* uρ* E E′ ee (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
         (admits-step (lw E) a) (admits-step (lw E′) a′)
         (admits-step (lw* E) a*) (admits-step (lw* E′) a*′) (ConnRel.alS n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.alS n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.lkS n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.lkS n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)

  -- The two bodies' hot maps.
  Ψ₁ Ψ₁′ : Maps (A ∷ Γ)
  Ψ₁  = ConnRel.CE.Ψ′ n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E  p p* a  a*  al  lk  (ConnRel.Rs n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E  p p* a  a*  al  lk)
  Ψ₁′ = ConnRel.CE.Ψ′ n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′ (ConnRel.Rs n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)

  ee′ : EnvEq ((ConnRel.C.env′ n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.Rs n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) al lk) ((ConnRel.C.env′ n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.Rs n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) al′ lk′)
  ee′ (here refl) = conn-hot-coh n s ρ uρ ρι (es ρι) ρ* uρ* E E′ p p* a a′ a* a*′ (ConnRel.Rs n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.Rs n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) sφ al al′ lk lk′
  ee′ (there j) u u* n′ q q* ad ad′ ad* ad*′ al₁ al₁′ lk₁ lk₁′ N′ y′ =
    same-trans (Conn.old-hot n s b ρ uρ ρι (es ρι) (eb (ext ρι)) ρ* uρ* E p p* a a* (ConnRel.Rs n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) lk j u u* n′ q q* ad ad* al₁ lk₁ N′ y′)
      (same-trans (ee j uρ uρ* n′ q q* (admits-wk (ConnRel.CE.hD n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) ad) (admits-wk (ConnRel.CE.hD n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) ad′)
               (admits-wk (ConnRel.CE.hD* n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) ad*) (admits-wk (ConnRel.CE.hD* n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) ad*′) (λ i → al₁ (there i)) (λ i → al₁′ (there i)) (lk-tail {Ψ = Ψ₁} {q = q} {q* = q*} lk₁) (lk-tail {Ψ = Ψ₁′} {q = q} {q* = q*} lk₁′) N′ y′)
        (Conn.hot-old n s b ρ uρ ρι (es ρι) (eb (ext ρι)) ρ* uρ* E′ p p* a′ a*′ (ConnRel.Rs n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) lk′ j u u* n′ q q* ad′ ad*′ al₁′ lk₁′ N′ y′))

  -- The bodies' maps, alike.  No type is stated: `cb`'s own is this one
  -- up to the wrapping its hidden-argument parameters pick up, and the two
  -- would be compared by unfolding both bodies' records.
  bφ = cb (ConnRel.CE.ρ′ n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.CE.uρ′ n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ext ρι) (ConnRel.CE.ρ*′ n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.CE.uρ*′ n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) ((ConnRel.C.env′ n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.Rs n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) al lk) ((ConnRel.C.env′ n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.Rs n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) al′ lk′) ee′ (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ])
         (ConnRel.CE.body-ad n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.CE.body-ad n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.CE.body-ad* n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.CE.body-ad* n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) ((ConnRel.C.al′ n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.Rs n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) al lk) ((ConnRel.C.al′ n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) (ConnRel.Rs n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) al′ lk′) (ConnRel.lkB n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.lkB n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)

  -- Both tell the body's rows by one test.
  body-eq : ∀ N y → ConnRel.C.isBody n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk N y ≡ ConnRel.C.isBody n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′ N y
  body-eq N y = trans (Conn.isBody-is n s b ρ uρ ρι (es ρι) (eb (ext ρι)) ρ* uρ* E p p* a a* N y) (sym (Conn.isBody-is n s b ρ uρ ρι (es ρι) (eb (ext ρι)) ρ* uρ* E′ p p* a′ a*′ N y))

  -- The connect's record in each environment, before its hangs are
  -- spelled as its tree's.
  Rₑ  = ConnRec.ct-rel (ConnRel.cx n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk)
  Rₑ′ = ConnRec.ct-rel (ConnRel.cx n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)

  -- The map: the body's on the body's rows, the source's one label down
  -- on the rest.
  conn-φ : ∀ N y → Rel.φ Rₑ N y
                 ≡ Rel.φ Rₑ′ N y
  conn-φ N y = if-≡ (body-eq N y) (λ _ → φ≡ (bφ N y)) (λ _ → cong (_⊕ [ ix 0 ]) (φ≡ (sφ N (up y))))

  -- The late rows, alike on each branch.
  conn-nl : ∀ N y → ¬ Rel.Late Rₑ N y
                  → ¬ Rel.Late Rₑ′ N y
  conn-nl N y = late-if ((ConnRel.C.isBody n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) N y) (body-eq N y) (λ _ → nl→ (bφ N y))
                  (λ _ nl (lt , ni) → nl→ (sφ N (up y)) (λ lt₀ → nl (lt₀ , ni)) lt)

  conn-lt : ∀ N y → Rel.Late Rₑ N y
                  → Rel.Late Rₑ′ N y
  conn-lt N y = put-if ((ConnRel.C.isBody n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) N y) (body-eq N y) (λ _ → lt→ (bφ N y))
                  (λ _ (l , ni) → lt→ (sφ N (up y)) l , ni)

  -- The placements, alike on each branch: the body's by the body's, a
  -- source row's at its image or through the source's placements.
  conn-put : ∀ N y {l} → Rel.Put Rₑ N y l
                       → Rel.Put Rₑ′ N y l
  conn-put N y {l} = put-if ((ConnRel.C.isBody n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) N y) (body-eq N y) (λ _ pr → put→ (bφ N y) (proj₁ pr) , proj₂ pr)
    (λ _ → λ { (r , l₀ , inj₁ (e , (e₀ , x , u , nl)) , eq) →
                 r , l₀ , inj₁ (trans e (φ≡ (sφ N (up y))) , (e₀ , x , u , nl→ (sφ N (up y)) nl)) , eq
             ; (r , l₀ , inj₂ (inj₁ (x , lt , (pu , y*) , hid)) , eq) → r , l₀ , inj₂ (inj₁ (x , lt→ (sφ N (up y)) lt , (put→ (sφ N (up y)) pu , y*) , (λ z un → lt→ (sφ N (up y)) (hid z un)))) , eq
             ; (r , l₀ , inj₂ (inj₂ (q , x , r* , pu , y*)) , eq) → r , l₀ , inj₂ (inj₂ (q , x , r* , put→ (sφ N (up y)) pu , y*)) , eq })

  -- Both, in the spelling `Coh` checks against.
  conn-same : ∀ N y → CohAt n (connect s b) (conn-rel n s b Fs Fb) ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ al al′ lk lk′ N y
  conn-same N y = same-at refl refl (ConnRel.hangs n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.hangs n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)
    (ConnRel.hangs* n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E p p* a a* al lk) (ConnRel.hangs* n s b es eb Fs Fb ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)
    (same (conn-φ N y) (conn-nl N y) (conn-lt N y) (conn-put N y))

-- A connect's map and late rows are its body's on the body's rows and
-- its source's one label down on the rest: coherent where both children are, the body's
-- scopes related by the hot's coherence and the outer environments'.
conn-coh : ∀ {Γ A B} n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) {es : Elabs Γ A} {eb : Elabs (A ∷ Γ) B} (Fs : Full n s es) (Fb : Full n b eb)
         → Coh n s Fs → Coh n b Fb → Coh n (connect s b) (conn-rel n s b Fs Fb)
conn-coh n s b {es} {eb} Fs Fb cs cb ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ {Sp} {Sp′} al al′ lk lk′ = CC.conn-same
  where module CC = ConnCoh n s b es eb Fs Fb cs cb ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ {Sp} {Sp′} al al′ lk lk′

