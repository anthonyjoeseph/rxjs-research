{-# OPTIONS --guardedness #-}

-- AN OLD HOT'S READER AS ANOTHER PART, THE CONNECT'S HOT IN SCOPE: its
-- rows and puts keep clear of the new hot's lanes as they do of the old
-- hots', so what its record says of the scope before holds of the scope
-- after.  A source row is seen from the reader's subscription by its
-- plain children or as a placement (`ConnOld`), and a row of the reader
-- under a source row lies in the lane the subscription does.
module simultaneous.OldReads where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; connected)
open import denotation.EmissionSet using (Unpinned)
open import denotation.Events using (Timeline)
open import denotation.Laws.Modulus using (≼-split; ≼-trans)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-snoc; ⊑-snoc⁺; ⊑-≼; ⊑-inside; here; inW; plain-ix; module InvAt)
open import denotation.Position using (Pos; Label; ix; sub; cascade; _⊕_)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import simultaneous.CutAlike using (lvl-twin)
open import simultaneous.ConnFair using (module ConnFair)
open import simultaneous.ConnOld using (module ConnOld)
open import simultaneous.HorizonCorr using (Own)
open import simultaneous.HotOff using (Lone; OffHot)
open import simultaneous.HotReads using (InLane; fair-clears; module Reader; module Reading)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.PosDown using (Aside; as-ah; as-ext; as-sym; lane-dn; lane-or-over)
open import simultaneous.PosPinch using (pinch; pinch-put; pl-ahead; up-as; up-tw)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TableCorr using (OkAt; module Rel)
open import simultaneous.TableDen using (Admits; Aligned; Maps; dlist; drow; row-free; admits-step; tab-at; under-w; w-mono)
open import simultaneous.TableEnv using (RestAt; Out; EnvR; maps; lw; lw*)
open import simultaneous.TableFair using (Abroad; Clears; Fair; Fresh; Good; Hid; LinkedOn; Live; Parts; Seated; back; beyond; clear; clears; cued; fair-ord; fair-wk; free;
  good; hangs; held; leads; lv-of; makers; mkAbroad; mkClears; mkFresh; over; puts; readers; seat-of; there′)
open import simultaneous.TableHot using (module ConnEnv)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.TablePos using (Linked; Order; Ren; Tab; _⊕ˡ_; asPut; asRoot; asRow; cut-put; lane-snoc; twin-ext; π; ψ; ⊑-cmp; ⊑-⊕ˡ; ⊕ˡ-⊕)

-- What is abroad with a hot fewer.
abroad-wk : ∀ {Γ X} {Ψ : Maps (X ∷ Γ)} {t : ℕ → Tb.Listed X} {ρ : ℕ → All Tb.Listed Γ} {N w w*}
          → Abroad Ψ (λ N′ → t N′ ∷ ρ N′) N w w* → Abroad (λ i → Ψ (there i)) ρ N w w*
abroad-wk A = mkAbroad (λ i h → fair-wk (hangs A (there i) h)) (λ i c e e* → fair-wk (makers A (there i) c e e*))
  (λ i c j {h} {x} {ys} {x*} {ys*} l e e* → fair-wk (readers A (there i) c (there j) {h} {x} {ys} {x*} {ys*} l e e*))

module OldReads {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp₀) (lk₀ : LinkedOn (maps env) ρ Sp₀ p p*)
  {X} (j : X ∈ Γ) n′ q q* (ad : Admits (lw env) q) (ad′ : Admits (ConnEnv.D′ n s ρ uρ ρι ρ* uρ* env p p* a a*) q) {Sp}
  (al : Aligned (ConnEnv.Ψ′ n s ρ uρ ρι ρ* uρ* env p p* a a* Rs) (ConnEnv.ρ′ n s ρ uρ ρι ρ* uρ* env p p* a a*) Sp q q*)
  (lk : LinkedOn (ConnEnv.Ψ′ n s ρ uρ ρι ρ* uρ* env p p* a a* Rs) (ConnEnv.ρ′ n s ρ uρ ρι ρ* uρ* env p p* a a*) Sp q q*)
  (O : Out n′ (connected j) ρ uρ ρι ρ* uρ* (maps env) Sp (lw env) (lw* env) q q*) (N : ℕ) ⦃ okN : OkAt Sp N ⦄ where

  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*
  open ConnFair n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀ using (LiveS; ψσ)
  open ConnOld n s ρ uρ ρι ρ* uρ* env p p* a a* Rs lk₀ using (SrcRows; kid-seen; sub-kids; put-seen; row-kids; lane-live; old-off)

  private
    R  = Out.rel O
    RO = Out.rest O
    T₁ = TR (Tab n′ (connected j) ρ q N)

    S : Seated (Ψ′ Rs) ρ′ N q q*
    S = seat-of lk N

    lkq : Linked q q*
    lkq = proj₁ (lk N)

    instance
      ok₀ : OkAt Sp₀ N
      ok₀ = lv-of lk N (here refl)

    Hidden : Pos → Pos → Set
    Hidden = Hid (hotOf (σ N)) (Ψ′ Rs (here refl) N)

    Own₁ : Pos → Set
    Own₁ = Own T₁ (Rel.Late R N)

  ----------------------------------------------------------------------
  -- Under a source row

  -- A source row over a reader's row is over the reader's subscription,
  -- or under it.
  src-under : ∀ {y e k e′} → T₁ y e → SrcRows N k e′ → k ⊑ y → (k ⊑ q × Σ (List Label) λ zs → y ≡ q ⊕ˡ zs) ⊎ q ⊑ k
  src-under {y} {k = k} x r le with under-w (inW (InvAt.world (tab-at n′ (connected j) uρ (lw env) ad N) x)) le
  ... | inj₂ (inj₂ (_ , _ , hh , le′ , _)) = let (_ , i , _ , r′) = dlist (lw env) {N} hh in ⊥-elim (row-free n s uρ (lw env) (admits-step (lw env) a) N (src-row N r) i r′ le′)
  ... | inj₂ (inj₁ here)                   = inj₂ (⊑-refl k)
  ... | inj₂ (inj₁ (inW w))                = ⊥-elim (proj₂ (proj₁ ad′) (N , drow D′ (here refl) r) (w-mono (λ hh → N , inj₂ hh) w) (⊑-inside (⊑-refl k)))
  ... | inj₁ (zs , e) with ⊑-cmp {k} {q} {y} le (zs , e)
  ...   | inj₁ kq = inj₁ (kq , zs , trans e (sym (⊕ˡ-⊕ q zs)))
  ...   | inj₂ qk = inj₂ qk

  -- A live one, so in one of its lanes; and no put one.
  live-in : ∀ {y e k} → T₁ y e → LiveS N k → k ⊑ y → InLane k y
  live-in x lv@(_ , r , _) le with src-under x r le
  ... | inj₂ qk              = ⊥-elim (leads (free S) (here refl) lv qk)
  ... | inj₁ (kq , zs , refl) with over S (here refl) lv kq
  ...   | v , ys , e = v , ys L.++ zs , lane-dn {q} {_} {v} {ys} zs e

  hid-off : ∀ {y e k m} → T₁ y e → Hidden k m → ¬ k ⊑ y
  hid-off x hd@((_ , r) , _) le with puts (clears S) refl (here refl) hd | src-under x r le
  ... | _ , nkq , _ , _ | inj₁ (kq , _) = nkq kq
  ... | _ , _ , nqk , _ | inj₂ qk       = nqk qk

  ----------------------------------------------------------------------
  -- Against the source's rows

  live-ord : ∀ {y k} → Own₁ y → LiveS N k → ¬ InLane k y → ∀ zs zs* x x* → Order asRow (y ⊕ˡ zs) (Rel.φ R N y ⊕ˡ zs*) (k ⊕ [ sub x ]) (ψσ N k ⊕ [ sub x* ])
  live-ord {y} {k} (_ , t , un , nl) lv nin zs zs* x x* =
    twin-ext {y} {Rel.φ R N y} {k} {ψσ N k} zs zs* [ sub x ] [ sub x* ]
      (lvl-twin {y} {Rel.φ R N y} {k} {ψσ N k} (pinch {k} {ψσ N k} {y} {Rel.φ R N y} (row-kids j n′ q q* ad ad′ al lk O N t un nl lv)) (λ le → nin (live-in t lv le)))

  hid-ord : ∀ {y k m} → Own₁ y → Hidden k m → Aside k m y (Rel.φ R N y)
  hid-ord {y} {k} {m} (_ , t , un , nl) hd@((_ , r) , _ , pi) =
    let (o , c , d , b) = RestAt.twin RO N (put-seen N S r pi (as-ah {k} {m} {q} {q*} (puts (clears S) refl (here refl) hd))) t un nl
    in o , hid-off t hd , b , c , d

  put-ord : ∀ {y e l k} → T₁ y e → Rel.Put R N y l → LiveS N k → ¬ InLane k y → Aside y l k (ψσ N k)
  put-ord {y} {_} {l} {k} t pt lv nin =
    pinch-put {k} {ψσ N k} {y} {l} (λ {c} pl → RestAt.put-ahead RO N (kid-seen N S lv pl (sub-kids N S (al (here refl) N) lv pl)) t pt) (λ le → nin (live-in t lv le))

  ----------------------------------------------------------------------
  -- Clear of the lanes

  -- A row clear of the old hots' lanes is of the new one's,
  big-row : ∀ {y} → Own₁ y → ∀ zs zs* → Clears (maps env) ρ N asRow (y ⊕ˡ zs) (Rel.φ R N y ⊕ˡ zs*) → Clears (Ψ′ Rs) ρ′ N asRow (y ⊕ˡ zs) (Rel.φ R N y ⊕ˡ zs*)
  big-row {y} o zs zs* c = mkClears pt cl
    where
      pt : asRow ≡ asRow → ∀ {Y} (i : Y ∈ A ∷ Γ) {k m} → Hid (lookup (ρ′ N) i) (Ψ′ Rs i N) k m → Aside k m (y ⊕ˡ zs) (Rel.φ R N y ⊕ˡ zs*)
      pt _ (here refl) {k} {m} hd = as-ext {k} {m} {y} {Rel.φ R N y} [] [] zs zs* (hid-ord o hd)
      pt e (there i)              = puts c e i
      cl : ∀ {Y} (i : Y ∈ A ∷ Γ) {k} → Live (Ψ′ Rs) ρ′ N i k → (∀ x ys → ¬ y ⊕ˡ zs ≡ k ⊕ˡ (sub x ∷ ys))
         → ∀ x x* → Order asRow (y ⊕ˡ zs) (Rel.φ R N y ⊕ˡ zs*) (k ⊕ [ sub x ]) (ψ (Ψ′ Rs i N) k ⊕ [ sub x* ])
      cl (here refl) {k} lv nl x x* = live-ord o lv (λ (v , ys , e) → nl v (ys L.++ zs) (lane-dn {y} {k} {v} {ys} zs e)) zs zs* x x*
      cl (there i)                  = clear c i

  -- and a put.
  big-put : ∀ {y e l} → T₁ y e → Rel.Put R N y l → ∀ zs zs* → Clears (maps env) ρ N asPut (y ⊕ˡ zs) (l ⊕ˡ zs*) → Clears (Ψ′ Rs) ρ′ N asPut (y ⊕ˡ zs) (l ⊕ˡ zs*)
  big-put {y} {_} {l} t pt zs zs* c = mkClears (λ ()) cl
    where
      cl : ∀ {Y} (i : Y ∈ A ∷ Γ) {k} → Live (Ψ′ Rs) ρ′ N i k → (∀ x ys → ¬ y ⊕ˡ zs ≡ k ⊕ˡ (sub x ∷ ys))
         → ∀ x x* → Order asPut (y ⊕ˡ zs) (l ⊕ˡ zs*) (k ⊕ [ sub x ]) (ψ (Ψ′ Rs i N) k ⊕ [ sub x* ])
      cl (here refl) {k} lv nl x x* = as-ah (as-ext {y} {l} {k} {ψσ N k} zs zs* [ sub x ] [ sub x* ]
        (put-ord t pt lv (λ (v , ys , e) → nl v (ys L.++ zs) (lane-dn {y} {k} {v} {ys} zs e))))
      cl (there i)                  = clear c i

  put-fresh : ∀ {y e l} → T₁ y e → Rel.Put R N y l → Fresh (Ψ′ Rs) ρ′ N y
  put-fresh {y} t pt = mkFresh fr
    where
      fr : ∀ {Y} (i : Y ∈ A ∷ Γ) {k} → Live (Ψ′ Rs) ρ′ N i k → ¬ y ⊑ k
      fr (there i)   (_ , r , _) = row-free n′ (connected j) uρ (lw env) ad N t i r
      fr (here refl) {k} lv le =
        proj₁ (proj₂ (RestAt.put-ahead RO N (kid-seen N S lv (plain-ix {0}) (sub-kids N S (al (here refl) N) lv (plain-ix {0}))) t pt)) (⊑-trans le (⊑-snoc⁺ k))

  ----------------------------------------------------------------------
  -- One row's own place

  module _ {y e} (t : T₁ y e) (un : Unpinned e) (nl : ¬ Rel.Late R N y) where

    private
      own₁ : Own₁ y
      own₁ = e , t , un , nl

      OS : ∀ l l* → Seated (maps env) ρ N (y ⊕ [ l ]) (Rel.φ R N y ⊕ [ l* ])
      OS l l* = RestAt.own-seat RO N t un nl l [] l* []

      off-old : ∀ {Y} (i : Y ∈ Γ) {k e′} → Rows (lookup (ρ N) i) k e′ → ¬ y ⊑ k
      off-old i = row-free n′ (connected j) uρ (lw env) ad N t i

      -- What its children lie in a lane of, it does.
      kid-in : ∀ {Y} (i : Y ∈ Γ) {k e′} l → Rows (lookup (ρ N) i) k e′ → ∀ {x ys} → y ⊕ [ l ] ≡ k ⊕ˡ (sub x ∷ ys) → InLane k y
      kid-in i {k} l r {x} {ys} e₁ with lane-snoc y l {k} {x} {ys} e₁
      ... | inj₁ (refl , _) = ⊥-elim (off-old i r (⊑-refl y))
      ... | inj₂ (ys′ , e₂) = x , ys′ , e₂

    -- Clear of the old hots' lanes, as its children are.
    old-clear : Clears (maps env) ρ N asRow y (Rel.φ R N y)
    old-clear = mkClears
      (λ e₁ i {k} {m} hd → as-sym {y} {Rel.φ R N y} {k} {m} (up-as {y} {Rel.φ R N y} {k} {m}
        (λ c c* → as-sym {k} {m} {y ⊕ [ c ]} {Rel.φ R N y ⊕ [ c* ]} (puts (clears (OS c c*)) e₁ i hd)) (off-old i (proj₂ (proj₁ hd)))))
      (λ i {k} lv nin x x* → up-tw {y} {Rel.φ R N y} {k ⊕ [ sub x ]} {ψ (maps env i N) k ⊕ [ sub x* ]}
        (λ c c* → clear (clears (OS c c*)) i lv (λ v ys e₁ → let (v′ , ys′ , e₂) = kid-in i c (proj₁ (proj₂ lv)) {v} {ys} e₁ in nin v′ ys′ e₂) x x*)
        (off i lv nin x))
      where
        off : ∀ {Y} (i : Y ∈ Γ) {k} → Live (maps env) ρ N i k → (∀ x ys → ¬ y ≡ k ⊕ˡ (sub x ∷ ys)) → ∀ x → ¬ y ⊑ (k ⊕ [ sub x ])
        off i {k} (_ , r , _) nin x le with ⊑-snoc k le
        ... | inj₁ yk = off-old i r yk
        ... | inj₂ e₁ = nin x [] e₁

    -- A source row it leads is one it does not: live or put.
    private
      src-off : ∀ {k e′} → SrcRows N k e′ → y ⊑ k → LiveS N k ⊎ q ≡ k
      src-off {k} r le with cued S (here refl) r
      ... | _ , inj₁ (lv , _) = inj₁ lv
      ... | m , inj₂ (r′ , pi) with ≼-split {q} {k} (≼-trans {q} {y} {k} (Rel.after R t) (⊑-≼ le))
      ...   | inj₂ e₁ = inj₂ e₁
      ...   | inj₁ qk = ⊥-elim (proj₂ (proj₂ (proj₂ (RestAt.twin RO N (put-seen N S (proj₂ r′) pi
                          (pl-ahead {q} {q*} {k} {m} (cut-put (al (here refl) N) r pi) qk)) t un nl))) le)

    open Reading (Ψ′ Rs) ρ′ N (there j) S lkq (Lone T₁ q) using (Set-in)

    own-set : Set-in y
    own-set = record { above = ab ; alive = av }
      where
        ab : ∀ {Y} (i : Y ∈ A ∷ Γ) {k} → Live (Ψ′ Rs) ρ′ N i k → k ⊑ y → InLane k y
        ab (here refl) lv le = live-in t lv le
        ab (there i) {k} lv le =
          let (x , ys , e₁) = over (OS (ix 0) (ix 0)) i lv (⊑-trans le (⊑-snoc⁺ y)) in kid-in i (ix 0) (proj₁ (proj₂ lv)) {x} {ys} e₁

        av : ∀ {Y} (i : Y ∈ A ∷ Γ) {k e′ v ys} zs → Rows (lookup (ρ′ N) i) k e′ → y ⊕ˡ zs ≡ k ⊕ˡ (sub v ∷ ys) → Live (Ψ′ Rs) ρ′ N i k
        av (there i) {k} {_} {v} {ys} []       r e₁ = held (OS (ix 0) (ix 0)) i {k} {_} {v} {ys L.++ [ ix 0 ]} [] r (lane-dn {y} {k} {v} {ys} [ ix 0 ] e₁)
        av (there i) {k} {_} {v} {ys} (z ∷ zs) r e₁ = held (OS z (ix 0)) i {k} {_} {v} {ys} zs r e₁
        av (here refl) {k} {_} {v} {ys} zs r e₁ with lane-or-over y zs {k} {v} {ys} e₁
        ... | inj₁ (ys′ , e₂) = lane-live j n′ q q* ad ad′ al lk O N t {v = v} {ys′} r e₂
        ... | inj₂ le with src-off r le
        ...   | inj₁ lv   = lv
        ...   | inj₂ refl = held S (here refl) {k} {_} {v} {ys} (sub v ∷ ys) r refl

  ----------------------------------------------------------------------
  -- The reader's record

  module Record (off : OffHot (maps env) ρ j N q q* T₁ (Rel.φ R N) (Rel.Put R N) (Rel.Late R N)) where

    private
      module RD = Reader (Ψ′ Rs) ρ′ N (there j) S lkq T₁ (Rel.φ R N) (Rel.Put R N) (Rel.Late R N) (old-off j n′ q q* ad ad′ al lk O N off)

      -- Another part before, another part after.
      kept : ∀ {w w* Keep} → Parts (maps env) ρ R N w w* Keep → RD.Cleared Keep
      kept (rw , pt) = record
        { rows = λ zs zs* o@(_ , t , un , nl) kp → big-row o zs zs* (fair-clears (rw zs zs* t un nl kp))
        ; puts = λ zs zs* t pl kp → big-put t pl zs zs* (fair-clears (pt zs zs* t pl kp)) , put-fresh t pl }

    below : ∀ {y e} → T₁ y e → Unpinned e → ¬ Rel.Late R N y → ∀ l ls l* ls* → Parts (Ψ′ Rs) ρ′ R N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    below t un nl l ls l* ls* =
      let PB = RestAt.fair-below RO N t un nl l ls l* ls* in
      RD.read-below (_ , t , un , nl) l ls l* ls* (λ (_ , t′ , un′ , nl′) ne → fair-ord (proj₁ PB [] [] t′ un′ nl′ ne)) (λ zs zs* t′ pl ne → fair-ord (proj₂ PB zs zs* t′ pl ne)) (kept PB)

    apart : ∀ {w w*} → Good (Ψ′ Rs) ρ′ N q q* w w* → Parts (Ψ′ Rs) ρ′ R N w w* (λ _ → ⊤)
    apart G = RD.read-apart G (kept (RestAt.fair-apart RO N (good (fair-wk (there′ G)) (fair-wk (back G)) (abroad-wk (beyond G)))))

    seat : ∀ {y e} → T₁ y e → Unpinned e → ¬ Rel.Late R N y → ∀ l ls l* ls* → Seated (Ψ′ Rs) ρ′ N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*))
    seat t un nl = RD.read-seat (_ , t , un , nl) (big-row (_ , t , un , nl) [] [] (old-clear t un nl)) (own-set t un nl)

    put-roots : ∀ {y e e′ m} → T₁ y e → Unpinned e → ¬ Rel.Late R N y → T₁ y e′ → Rel.Put R N y m → ∀ l ls l* ls*
              → ∀ {t c r r*} → instantOf y ≡ cascade t r c → instantOf m ≡ cascade t r* c → Fair (Ψ′ Rs) ρ′ N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*)) asRoot r r*
    put-roots t un nl t′ pl = RD.read-roots (_ , t , un , nl) t′ pl
