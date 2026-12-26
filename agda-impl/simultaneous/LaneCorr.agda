{-# OPTIONS --safe --guardedness #-}

-- A LANE THROUGH `laneˢ`: a flatMap's lane, related to its elaborated
-- lane at the record's subscriptions, corresponds to the lane `laneˢ`
-- shows there.  Its rows are its record's (`Rel.corr`), read by `laneˢ`'s
-- reader under the reader's subscription and taken by the take; its end
-- at its `laneDone`'s (`simultaneous.LaneEnd`).  Every joiner's lanes
-- are these, so the merge, the switch, the exhaust and the concat each
-- read their lanes' correspondence here.
--
-- The order the record keeps carries through unchanged: each image lies
-- under the record's, so two images apart stay apart in order
-- (`ord-ext`), and a put landing on a later row's image lands before what
-- `laneˢ` shows under it (`before-at`).  What `laneˢ` shows of the
-- elaborated lane, and what it shows nothing else of, are its leaves.
module simultaneous.LaneCorr where

open import Data.Bool using (true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Tree using (Obs)
open import denotation.Events using (Timeline; fresh)
open import denotation.Position using (Pos; Label; ix; sub; last; root; _≟ᵖ_; _≟ⁱ_; _<ᵖ_; _⊕_)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; _≺_; _≼_)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼; InvAt; ⊕-injʳ)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-trans; ≺→≼; ≼-split; ≼-or-≻; ≺-ext)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Attribution using (Shown; One; Live)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.TableCorr using (OkAt; Rel; Corr)
open import simultaneous.TableKit using (TR; ends; m-ss; m-end) renaming (M to Matches)
open import simultaneous.TablePos using (Ren; Tab; asRow; _⊕ˡ_; ⊑-⊕ˡ; inst-ˡ; ord-ext)
open import simultaneous.TableDen using (HotsLive; Admits; tab-at; den)
open import simultaneous.TableFair using (Fair)
open import simultaneous.TableEnv using (EnvR; Heard; heard-in; lw; lw*; Out; RestAt; maps; unended)
open import simultaneous.TableRows using (part-≺)
open import simultaneous.LaneEndSched using (laneX; laneXt; readerR)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeHeld using (if-t; if-f; false-if)
open import simultaneous.LaneShow using (module Show)
open import simultaneous.LanePlace using () renaming (module Place to PL)
open import simultaneous.CorrPlace using (module PlaceBy; endedP?)
open import simultaneous.Instants using (_≺ⁱ_; ≺-instant; instant-≺)
open import Relation.Nullary.Decidable.Core using (T?)
open import simultaneous.ElabUndone using (Undone; elab-undone)
open import denotation.Laws.Cut using (capprox)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc; elab)

-- A put on a row at or before an image, landing under it or where a
-- connect shows it, lands at or before what is shown under the image.
before-at : ∀ {y l l′} zs r → l′ ≼ y → (¬ l′ ⊑ y ⊎ l′ ≡ y) → (l ≡ l′ ⊕ [ sub r ] ⊎ l ≡ l′ ⊕ [ ix 0 ]) → l ≼ (y ⊕ˡ (sub r ∷ zs))
before-at {y} {l′ = l′} zs r h (inj₁ na) e with ≼-split {l′} {y} h
... | inj₂ eq = ⊥-elim (na (subst (l′ ⊑_) eq (⊑-refl l′)))
before-at {y} {l′ = l′} zs r h (inj₁ na) (inj₁ refl) | inj₁ lt =
  ≺→≼ {l′ ⊕ [ sub r ]} {y ⊕ˡ (sub r ∷ zs)} (ord-ext (sub r ∷ []) (sub r ∷ zs) na lt)
before-at {y} {l′ = l′} zs r h (inj₁ na) (inj₂ refl) | inj₁ lt =
  ≺→≼ {l′ ⊕ [ ix 0 ]} {y ⊕ˡ (sub r ∷ zs)} (ord-ext (ix 0 ∷ []) (sub r ∷ zs) na lt)
before-at {y} zs r h (inj₂ refl) (inj₁ refl) = ⊑-≼ (⊑-⊕ˡ (y ⊕ [ sub r ]) zs)
before-at {y} zs r h (inj₂ refl) (inj₂ refl) = ≺→≼ {y ⊕ [ ix 0 ]} {y ⊕ˡ (sub r ∷ zs)} (part-≺ y [] zs refl)

-- Between an end and a row past it, a row not past the end's image lies
-- in the end's instant only if the row past the end does.
inst-sand : ∀ c z m E → c ≺ z → m ≼ E → instantOf E ≡ instantOf c → instantOf z ≡ instantOf m → instantOf c ≡ instantOf z
inst-sand c z m E cz mE Ec zm with instantOf c ≟ⁱ instantOf z
... | yes eq = eq
... | no ne = ⊥-elim (mE (instant-≺ E m (subst₂ _≺ⁱ_ (sym Ec) zm (≺-instant c z cz ne))))

pin-m : ∀ {X : Set} {e : Ev X} {p′} → Unpinned e → Matches e (pin p′) → e ≡ skip
pin-m {e = out _} _ (c , _) with c tt
... | _ , () , _
pin-m {e = skip} _ _ = refl
pin-m {e = end} _ (c , _) with c tt
... | ()

module LaneCorr {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module Over {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (lv : ∀ N ⦃ _ : OkAt Sp N ⦄ → HotsLive (maps env) N) where
    open Parts Os Ls Lc lv

    -- The table `laneˢ` shows a lane's record in.
    LT : ∀ {N} → LaneRec N → Maybe (Tb.Listed (IE B))
    LT {N} R = Tab n (laneˢ (λ k c′ → laneSrc ρι⁴ (f (LaneRec.a R)) k c′)) ρ*c (LaneRec.stE R) N

    -- The lane's record's map.
    iφ : ∀ {N} → LaneRec N → Pos → Pos
    iφ {N} R = Rel.φ (Out.rel (LaneRec.lane R)) N

    -- Where the lanes' flatMap shows a lane's row, as labels under the
    -- lane's image.
    lZs : ∀ {N} → LaneRec N → Pos → List Label
    lZs R y = if endAt (LaneRec.tab R) y then sub (readerR (LaneRec.stE R)) ∷ ix 1 ∷ ix 0 ∷ last ∷ [] else sub (readerR (LaneRec.stE R)) ∷ []

    lφ-ˡ : ∀ {N} (R : LaneRec N) y → lφ R y ≡ iφ R y ⊕ˡ lZs R y
    lφ-ˡ R y = go (endAt (LaneRec.tab R) y)
      where
        go : ∀ b → (if b then LaneRec.endImage R y else LaneRec.outImage R y)
                   ≡ iφ R y ⊕ˡ (if b then sub (readerR (LaneRec.stE R)) ∷ ix 1 ∷ ix 0 ∷ last ∷ [] else sub (readerR (LaneRec.stE R)) ∷ [])
        go true  = refl
        go false = refl

    lzs-sub : ∀ {N} (R : LaneRec N) y → Σ (List Label) λ zs → lZs R y ≡ sub (readerR (LaneRec.stE R)) ∷ zs
    lzs-sub R y = go (endAt (LaneRec.tab R) y)
      where
        go : ∀ b → Σ (List Label) λ zs → (if b then sub (readerR (LaneRec.stE R)) ∷ ix 1 ∷ ix 0 ∷ last ∷ [] else sub (readerR (LaneRec.stE R)) ∷ [])
                                          ≡ sub (readerR (LaneRec.stE R)) ∷ zs
        go true  = _ , refl
        go false = _ , refl

    -- A lane's row no end is shown under the reader.
    endAt-F : ∀ {N} (R : LaneRec N) {k e} → TR (LaneRec.tab R) k e → ¬ e ≡ end → endAt (LaneRec.tab R) k ≡ false
    endAt-F R x ne = false-if (λ h → ne (Rel.func (Out.rel (LaneRec.lane R)) x (endAt-E (LaneRec.tab R) h)))

    out-F : ∀ {N} (R : LaneRec N) {k} → endAt (LaneRec.tab R) k ≡ false → lφ R k ≡ LaneRec.outImage R k
    out-F R h = if-f h

    -- The lane's image and its puts, spelled as `Corr` spells them.
    LImaged : ∀ {N} → LaneRec N → Pos → Ev B → Set
    LImaged R k e = Σ (Ev (IE B)) λ e′ → TR (LT R) (lφ R k) e′ × Matches e e′

    LHomed : ∀ {N} → LaneRec N → Pos → Set
    LHomed {N} R k = instantOf k ≡ instantOf (LaneRec.st R)
                   ⊎ Σ Pos λ k₀ → Σ (Ev B) λ e₀ → TR (LaneRec.tab R) k₀ e₀ × Unpinned e₀ × ¬ Rel.Late (Out.rel (LaneRec.lane R)) N k₀
                     × LImaged R k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

    LPutAt : ∀ {N} → LaneRec N → Pos → Set
    LPutAt R k = (Σ Pos λ l → Σ (Ev (IE B)) λ e′ → TR (LT R) l e′ × lPut R k l) × LHomed R k

    -- The elaborated lane ends no lane.
    lux : ∀ {N} (R : LaneRec N) h → Undone (capprox (3 + N) n (elab ρι⁴ (f (LaneRec.a R))) (h ∷ den Dc N))
    lux {N} R h = elab-undone (3 + N) n ρι⁴ (f (LaneRec.a R)) (h ∷ den Dc N) (λ i → unended env N i)

    -- The reader reads the elaborated lane under its subscription, a pin
    -- as a skip (a hot shows no pin) while the pin is not past the lane's
    -- end.
    lane-show : ∀ {N} (R : LaneRec N) {z e′} → TR (LaneRec.tab* R) z e′ → Unpinned e′ → ¬ e′ ≡ end
              → TR (LT R) (z ⊕ [ sub (readerR (LaneRec.stE R)) ]) e′
    lane-show {N} R {z} y un ne =
      Show.lane-row n ρι⁴ (f (LaneRec.a R)) uρ*c Dc (LaneRec.stE R) (LaneRec.adm* R) N (lux R)
        {t = trig (LaneRec.stE R) N} {o′ = laneˢ (λ k c′ → laneSrc ρι⁴ (f (LaneRec.a R)) k c′)} {q = z ⊕ [ sub (readerR (LaneRec.stE R)) ]}
        refl refl refl y un ne

    lane-show-pin : ∀ {N} (R : LaneRec N) {z p′} → TR (LaneRec.tab* R) z (pin p′) → Live (TR (LaneRec.tab* R)) z
                  → TR (LT R) (z ⊕ [ sub (readerR (LaneRec.stE R)) ]) skip
    lane-show-pin {N} R {z} y lv =
      Show.lane-heard n ρι⁴ (f (LaneRec.a R)) uρ*c Dc (LaneRec.stE R) (LaneRec.adm* R) N (lux R)
        {t = trig (LaneRec.stE R) N} {o′ = laneˢ (λ k c′ → laneSrc ρι⁴ (f (LaneRec.a R)) k c′)} {q = z ⊕ [ sub (readerR (LaneRec.stE R)) ]}
        refl refl refl y lv

    -- The share's connect keeps the lane's pin one label down.
    lane-pin-row : ∀ {N} (R : LaneRec N) {l′ p′} → TR (LaneRec.tab* R) l′ (pin p′) → TR (LT R) (l′ ⊕ [ ix 0 ]) (pin p′)
    lane-pin-row {N} R y =
      Show.lane-pin n ρι⁴ (f (LaneRec.a R)) uρ*c Dc (LaneRec.stE R) (LaneRec.adm* R) N (lux R)
        {t = trig (LaneRec.stE R) N} {o′ = laneˢ (λ k c′ → laneSrc ρι⁴ (f (LaneRec.a R)) k c′)} refl refl y

    -- The elaborated lane's end, one label down: echoed, or the share's
    -- burst pin.
    lane-end-row : ∀ {N} (R : LaneRec N) {l′} → TR (LaneRec.tab* R) l′ end → Σ (Ev (IE B)) λ e″ → TR (LT R) (l′ ⊕ [ ix 0 ]) e″
    lane-end-row {N} R y =
      Show.lane-end-row n ρι⁴ (f (LaneRec.a R)) uρ*c Dc (LaneRec.stE R) (LaneRec.adm* R) N (lux R)
        {t = trig (LaneRec.stE R) N} {o′ = laneˢ (λ k c′ → laneSrc ρι⁴ (f (LaneRec.a R)) k c′)} refl refl y

    -- What `laneˢ` shows is the reader's row or its `laneDone`'s end.
    lane-shown : ∀ {N} (R : LaneRec N) {l e′} → TR (LT R) l e′ → Shown (One valuesOf) e′
               → (Σ Pos λ z → l ≡ z ⊕ [ sub (readerR (LaneRec.stE R)) ] × TR (LaneRec.tab* R) z e′ × ¬ e′ ≡ end)
               ⊎ (Σ Pos λ z → l ≡ (z ⊕ˡ (sub (readerR (LaneRec.stE R)) ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ last ] × TR (LaneRec.tab* R) z end × e′ ≡ end)
    lane-shown {N} R y sh =
      Show.lane-back n ρι⁴ (f (LaneRec.a R)) uρ*c Dc (LaneRec.stE R) (LaneRec.adm* R) N (lux R)
        {t = trig (LaneRec.stE R) N} {o′ = laneˢ (λ k c′ → laneSrc ρι⁴ (f (LaneRec.a R)) k c′)} refl refl y sh

    -- A skip or a pin of the lane.
    SkipPin : ∀ {X : Set} → Ev X → Set
    SkipPin e = e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r

    skippin-end : ∀ {X : Set} {e : Ev X} → SkipPin e → ¬ e ≡ end
    skippin-end (inj₁ refl) ()
    skippin-end (inj₂ (_ , refl)) ()

    -- The lane's end has its image past every row's that is no pin.
    end-past : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {k e kₑ} → TR (LaneRec.tab R) k e → Unpinned e → ¬ Rel.Late (Out.rel (LaneRec.lane R)) N k
             → TR (LaneRec.tab R) kₑ end → ¬ Rel.Late (Out.rel (LaneRec.lane R)) N kₑ → iφ R kₑ ≺ iφ R k → ⊥
    end-past {N} R {k} {e} {kₑ} x un nl xₑ nlₑ ck = by (≼-or-≻ k kₑ)
      where
        under : k ≺ kₑ ⊎ k ≡ kₑ → ⊥
        under (inj₂ eq) = ≺-irrefl {iφ R k} (subst (λ z → iφ R z ≺ iφ R k) (sym eq) ck)
        under (inj₁ lt) = ≺-irrefl {iφ R k} (≺-trans {iφ R k} {iφ R kₑ} {iφ R k}
                            (Corr.mono (Rel.corr (Out.rel (LaneRec.lane R)) N) x xₑ un tt nl nlₑ lt) ck)

        by : k ≼ kₑ ⊎ kₑ ≺ k → ⊥
        by (inj₁ ke) = under (≼-split {k} {kₑ} ke)
        by (inj₂ ek) = let _ , eq , _ = InvAt.quiet (tab-at n (f (LaneRec.a R)) uρ (lw env) (LaneRec.adm R) N) xₑ x ek in subst Unpinned eq un

    -- An image of the lane, at or before the elaborated end: the end's
    -- row is the lane's end, at or past any row not a pin.
    img-live : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {k e} → TR (LaneRec.tab R) k e → Unpinned e → ¬ Rel.Late (Out.rel (LaneRec.lane R)) N k
             → Live (TR (LaneRec.tab* R)) (iφ R k)
    img-live {N} R {k} x un nl yc ck = let kₑ , eₑ , eq , xₑ , unₑ , nlₑ , mₑ = Corr.shown← (Rel.corr (Out.rel (LaneRec.lane R)) N) yc tt in
      end-past R x un nl (subst (TR (LaneRec.tab R) kₑ) (ends unₑ mₑ) xₑ) nlₑ (subst (_≺ iφ R k) eq ck)

    -- A row's image under the record, shown by `laneˢ`.
    img-at : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {k e} → TR (LaneRec.tab R) k e → Unpinned e → ¬ Rel.Late (Out.rel (LaneRec.lane R)) N k
           → ∀ e′ → TR (LaneRec.tab* R) (iφ R k) e′ → Matches e e′ → LImaged R k e
    img-at R {k} x un nl end y m = end , subst (λ z → TR (LT R) z end) (sym (if-t (endAt-I (LaneRec.tab R) x′))) (lane-end-image R x′) , m
      where x′ = subst (TR (LaneRec.tab R) k) (ends un m) x
    img-at R {k} x un nl (pin p′) y m = skip , subst (λ z → TR (LT R) z skip) (sym (out-F R (endAt-F R x (skippin-end (inj₁ sk))))) (lane-show-pin R y (img-live R x un nl))
                                         , subst (λ w → Matches w skip) (sym sk) (m-ss {B})
      where sk = pin-m un m
    img-at R {k} x un nl (out v) y m = out v , subst (λ z → TR (LT R) z (out v)) (sym (out-F R (endAt-F R x (λ eq → ne′ (m-end m eq))))) (lane-show R y tt ne′) , m
      where
        ne′ : ¬ out v ≡ end
        ne′ ()
    img-at R {k} x un nl skip y m = skip , subst (λ z → TR (LT R) z skip) (sym (out-F R (endAt-F R x (λ eq → ne′ (m-end m eq))))) (lane-show R y tt ne′) , m
      where
        ne′ : ¬ skip ≡ end
        ne′ ()

    img : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {k e} → TR (LaneRec.tab R) k e → Unpinned e → ¬ Rel.Late (Out.rel (LaneRec.lane R)) N k
        → Corr.Imaged (Rel.corr (Out.rel (LaneRec.lane R)) N) k e → LImaged R k e
    img R x un nl (e′ , y , m) = img-at R x un nl e′ y m

    home→ : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {k} → Corr.Homed (Rel.corr (Out.rel (LaneRec.lane R)) N) k → LHomed R k
    home→ R (inj₁ eq) = inj₁ eq
    home→ R (inj₂ (k₀ , e₀ , x₀ , u₀ , nl₀ , im₀ , lt , eq)) = inj₂ (k₀ , e₀ , x₀ , u₀ , nl₀ , img R x₀ u₀ nl₀ im₀ , lt , eq)

    -- A put of the record, through `laneˢ`.
    lput : ∀ {N} (R : LaneRec N) {k e l′ e* x} → TR (LaneRec.tab R) k e → SkipPin e → Rel.Put (Out.rel (LaneRec.lane R)) N k l′
         → TR (LaneRec.tab* R) l′ e* → ((x ≡ sub (readerR (LaneRec.stE R)) × ¬ e* ≡ end) ⊎ x ≡ ix 0)
         → (∀ {r} → TR (LaneRec.tab R) k (pin r) → Σ Pos λ p′ → e* ≡ pin p′ × x ≡ ix 0) → lPut R k (l′ ⊕ [ x ])
    lput R {k} {l′ = l′} {e*} x hd pu y ex pn =
      (l′ , pu , Rel.after* (Out.rel (LaneRec.lane R)) y , at ex
        , (_ , y , nd ex , λ x′ → proj₁ (pn x′) , proj₁ (proj₂ (pn x′)) , cong (λ z → l′ ⊕ [ z ]) (proj₂ (proj₂ (pn x′)))))
      , endAt-F R x (skippin-end hd)
      , (λ x₁ → subst (SkipPin {B}) (Rel.func (Out.rel (LaneRec.lane R)) x x₁) hd)
      where
        at : ∀ {x′} → ((x′ ≡ sub (readerR (LaneRec.stE R)) × ¬ e* ≡ end) ⊎ x′ ≡ ix 0)
           → (l′ ⊕ [ x′ ] ≡ l′ ⊕ [ sub (readerR (LaneRec.stE R)) ] ⊎ l′ ⊕ [ x′ ] ≡ l′ ⊕ [ ix 0 ])
        at (inj₁ (refl , _)) = inj₁ refl
        at (inj₂ refl) = inj₂ refl

        nd : ∀ {x′} → ((x′ ≡ sub (readerR (LaneRec.stE R)) × ¬ e* ≡ end) ⊎ x′ ≡ ix 0)
           → l′ ⊕ [ x′ ] ≡ l′ ⊕ [ sub (readerR (LaneRec.stE R)) ] → ¬ e* ≡ end
        nd (inj₁ (_ , ne)) _ = ne
        nd (inj₂ refl) q with ⊕-injʳ l′ l′ q
        ... | ()

    put-row : ∀ {N} (R : LaneRec N) {k l′} → Rel.Put (Out.rel (LaneRec.lane R)) N k l′ → ∀ e* → TR (LaneRec.tab* R) l′ e*
            → Σ Label λ x → ((x ≡ sub (readerR (LaneRec.stE R)) × ¬ e* ≡ end) ⊎ x ≡ ix 0) × Σ (Ev (IE B)) λ e″ → TR (LT R) (l′ ⊕ [ x ]) e″
    put-row R pu (out v) y = _ , inj₁ (refl , λ ()) , out v , lane-show R y tt (λ ())
    put-row R pu skip y    = _ , inj₁ (refl , λ ()) , skip , lane-show R y tt (λ ())
    put-row R pu end y     = _ , inj₂ refl , lane-end-row R y
    put-row R pu (pin _) y = _ , inj₂ refl , pin _ , lane-pin-row R y

    put-at : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {k e} → TR (LaneRec.tab R) k e → e ≡ skip → Corr.PutAt (Rel.corr (Out.rel (LaneRec.lane R)) N) k → LPutAt R k
    put-at R x eq ((l′ , e* , y , pu) , hm) =
      (l′ ⊕ [ proj₁ pr ] , proj₁ (proj₂ (proj₂ pr)) , proj₂ (proj₂ (proj₂ pr))
        , lput R x (inj₁ eq) pu y (proj₁ (proj₂ pr)) (λ x′ → ⊥-elim (sp (trans (sym eq) (Rel.func (Out.rel (LaneRec.lane R)) x x′)))))
      , home→ R hm
      where
        pr = put-row R pu e* y
        sp : ∀ {r} → _≡_ {A = Ev B} skip (pin r) → ⊥
        sp ()

    -- THE LANE'S CORRESPONDENCE, field by field.
    row-at : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {k e} → TR (LaneRec.tab R) k e → Unpinned e
           → (Corr.Imaged (Rel.corr (Out.rel (LaneRec.lane R)) N) k e × ¬ Rel.Late (Out.rel (LaneRec.lane R)) N k)
             ⊎ (e ≡ skip × Rel.Late (Out.rel (LaneRec.lane R)) N k × Corr.PutAt (Rel.corr (Out.rel (LaneRec.lane R)) N) k)
           → (LImaged R k e × ¬ Rel.Late (Out.rel (LaneRec.lane R)) N k) ⊎ (e ≡ skip × Rel.Late (Out.rel (LaneRec.lane R)) N k × LPutAt R k)
    row-at R x un (inj₁ (im , nl)) = inj₁ (img R x un nl im , nl)
    row-at R x un (inj₂ (eq , lt , pa)) = inj₂ (eq , lt , put-at R x eq pa)

    pin-back : ∀ {N} (R : LaneRec N) {r p′} → (∀ {k₀ a} → TR (LaneRec.tab R) k₀ (out a) → iφ R k₀ ≺ p′ → k₀ ≺ r)
             → ∀ {k₀ a} → TR (LaneRec.tab R) k₀ (out a) → lφ R k₀ ≺ p′ → k₀ ≺ r
    pin-back R {p′ = p′} cd {k₀} x₀ h =
      cd x₀ (≺-trans {iφ R k₀} {iφ R k₀ ⊕ [ sub (readerR (LaneRec.stE R)) ]} {p′} (≺-ext (iφ R k₀) [])
        (subst (_≺ p′) (out-F R (endAt-F R x₀ (λ ()))) h))

    lane-row→ : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {k e} → TR (LaneRec.tab R) k e → Unpinned e
              → (LImaged R k e × ¬ Rel.Late (Out.rel (LaneRec.lane R)) N k) ⊎ (e ≡ skip × Rel.Late (Out.rel (LaneRec.lane R)) N k × LPutAt R k)
    lane-row→ {N} R x un = row-at R x un (Corr.row→ (Rel.corr (Out.rel (LaneRec.lane R)) N) x un)

    lane-late-put : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {k e} → Rel.Late (Out.rel (LaneRec.lane R)) N k → TR (LaneRec.tab R) k e → e ≡ skip × LPutAt R k
    lane-late-put {N} R lt x = let (eq , pa) = Corr.late-put (Rel.corr (Out.rel (LaneRec.lane R)) N) lt x in eq , put-at R x eq pa

    pin-at : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {k r} → TR (LaneRec.tab R) k (pin r)
           → (Σ Pos λ l′ → Σ Pos λ p′ → TR (LaneRec.tab* R) l′ (pin p′) × Rel.Put (Out.rel (LaneRec.lane R)) N k l′
                × (∀ {k₀ a} → TR (LaneRec.tab R) k₀ (out a) → iφ R k₀ ≺ p′ → k₀ ≺ r))
             × Corr.Homed (Rel.corr (Out.rel (LaneRec.lane R)) N) k
           → (Σ Pos λ l → Σ Pos λ p″ → TR (LT R) l (pin p″) × lPut R k l
                × (∀ {k₀ a} → TR (LaneRec.tab R) k₀ (out a) → lφ R k₀ ≺ p″ → k₀ ≺ r))
             × LHomed R k
    pin-at R {r = r} x ((l′ , p′ , y , pu , cd) , hm) =
      (l′ ⊕ [ ix 0 ] , p′ , lane-pin-row R y , lput R x (inj₂ (r , refl)) pu y (inj₂ refl) (λ _ → p′ , refl , refl) , pin-back R cd) , home→ R hm

    lane-pin→ : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {k r} → TR (LaneRec.tab R) k (pin r)
              → (Σ Pos λ l → Σ Pos λ p″ → TR (LT R) l (pin p″) × lPut R k l
                   × (∀ {k₀ a} → TR (LaneRec.tab R) k₀ (out a) → lφ R k₀ ≺ p″ → k₀ ≺ r))
              × LHomed R k
    lane-pin→ {N} R x = pin-at R x (Corr.pin→ (Rel.corr (Out.rel (LaneRec.lane R)) N) x)

    lane-before : ∀ {N} (R : LaneRec N) k′ {l l′} → l′ ≼ iφ R k′ → (¬ l′ ⊑ iφ R k′ ⊎ l′ ≡ iφ R k′)
                → (l ≡ l′ ⊕ [ sub (readerR (LaneRec.stE R)) ] ⊎ l ≡ l′ ⊕ [ ix 0 ]) → l ≼ lφ R k′
    lane-before R k′ {l} h ap ex =
      subst (l ≼_) (sym (trans (lφ-ˡ R k′) (cong (iφ R k′ ⊕ˡ_) (proj₂ (lzs-sub R k′)))))
        (before-at (proj₁ (lzs-sub R k′)) (readerR (LaneRec.stE R)) h ap ex)

    lane-put-before : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {k l k′ e′} → TR (LaneRec.tab R) k skip → lPut R k l → TR (LaneRec.tab R) k′ e′ → Unpinned e′
                    → ¬ Rel.Late (Out.rel (LaneRec.lane R)) N k′ → k ≺ k′ → l ≼ lφ R k′
    lane-put-before {N} R {k′ = k′} x ((_ , pu , _ , ex , _) , _) x′ un′ nl′ lt =
      lane-before R k′ (Corr.put-before (Rel.corr (Out.rel (LaneRec.lane R)) N) x pu x′ un′ nl′ lt)
        (RestAt.put-apart (Out.rest (LaneRec.lane R)) N x pu x′ un′ nl′ lt) ex

    lane-pin-before : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {k r l k′ e′} → TR (LaneRec.tab R) k (pin r) → lPut R k l → TR (LaneRec.tab R) k′ e′ → Unpinned e′
                    → ¬ Rel.Late (Out.rel (LaneRec.lane R)) N k′ → k ≺ k′ → l ≼ lφ R k′
    lane-pin-before {N} R {k′ = k′} x ((_ , pu , _ , ex , _) , _) x′ un′ nl′ lt =
      lane-before R k′ (Corr.pin-before (Rel.corr (Out.rel (LaneRec.lane R)) N) x pu x′ un′ nl′ lt)
        (RestAt.put-apart (Out.rest (LaneRec.lane R)) N x pu x′ un′ nl′ lt) ex

    lane-shown← : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {l e′} → TR (LT R) l e′ → Shown (One valuesOf) e′
                → Σ Pos λ k → Σ (Ev B) λ e → l ≡ lφ R k × TR (LaneRec.tab R) k e × Unpinned e × ¬ Rel.Late (Out.rel (LaneRec.lane R)) N k × Matches e e′
    lane-shown← {N} R y sh = back sh (lane-shown R y sh)
      where
        Back : Pos → Ev (IE B) → Set
        Back l e′ = Σ Pos λ k → Σ (Ev B) λ e → l ≡ lφ R k × TR (LaneRec.tab R) k e × Unpinned e × ¬ Rel.Late (Out.rel (LaneRec.lane R)) N k × Matches e e′

        back-row : ∀ {z e′} → TR (LaneRec.tab* R) z e′ → Shown (One valuesOf) e′ → ¬ e′ ≡ end → Back (z ⊕ [ sub (readerR (LaneRec.stE R)) ]) e′
        back-row yz sh′ ne with Corr.shown← (Rel.corr (Out.rel (LaneRec.lane R)) N) yz sh′
        ... | k , e , eq , x , un , nl , m =
          k , e , trans (cong (_⊕ [ sub (readerR (LaneRec.stE R)) ]) eq) (sym (out-F R (endAt-F R x (λ q → ne (m-end m q))))) , x , un , nl , m

        back-end : ∀ {z} → TR (LaneRec.tab* R) z end → Back ((z ⊕ˡ (sub (readerR (LaneRec.stE R)) ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ last ]) end
        back-end yz with Corr.shown← (Rel.corr (Out.rel (LaneRec.lane R)) N) yz tt
        ... | k , e , eq , x , un , nl , m =
          k , e , trans (cong (λ w → (w ⊕ˡ (sub (readerR (LaneRec.stE R)) ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ last ]) eq)
                    (sym (if-t (endAt-I (LaneRec.tab R) (subst (TR (LaneRec.tab R) k) (ends un m) x))))
          , x , un , nl , m

        back : ∀ {l e′} → Shown (One valuesOf) e′ → (Σ Pos λ z → l ≡ z ⊕ [ sub (readerR (LaneRec.stE R)) ] × TR (LaneRec.tab* R) z e′ × ¬ e′ ≡ end)
                        ⊎ (Σ Pos λ z → l ≡ (z ⊕ˡ (sub (readerR (LaneRec.stE R)) ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ last ] × TR (LaneRec.tab* R) z end × e′ ≡ end)
             → Back l e′
        back sh′ (inj₁ (z , refl , yz , ne))   = back-row yz sh′ ne
        back _   (inj₂ (z , refl , yz , refl)) = back-end yz

    lane-mono : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {k k′ e e′} → TR (LaneRec.tab R) k e → TR (LaneRec.tab R) k′ e′ → Unpinned e → Unpinned e′
              → ¬ Rel.Late (Out.rel (LaneRec.lane R)) N k → ¬ Rel.Late (Out.rel (LaneRec.lane R)) N k′ → k ≺ k′ → lφ R k ≺ lφ R k′
    lane-mono {N} R {k} {k′} x x′ un un′ nl nl′ lt =
      subst₂ _≺_ (sym (lφ-ˡ R k)) (sym (lφ-ˡ R k′))
        (ord-ext (lZs R k) (lZs R k′) (RestAt.apart (Out.rest (LaneRec.lane R)) N x x′ un un′ nl nl′ ne)
          (Corr.mono (Rel.corr (Out.rel (LaneRec.lane R)) N) x x′ un un′ nl nl′ lt))
      where
        ne : ¬ k ≡ k′
        ne refl = ≺-irrefl {k} lt

    -- An image's instant, the record's.
    i-lφ : ∀ {N} (R : LaneRec N) k → instantOf (lφ R k) ≡ instantOf (iφ R k)
    i-lφ R k = trans (cong instantOf (lφ-ˡ R k)) (inst-ˡ (iφ R k) (lZs R k))

    i-X : ∀ st → instantOf (laneX st) ≡ instantOf st
    i-X st = trans (inst-ˡ (st ⊕ˡ (ix 0 ∷ ix 1 ∷ [])) (laneXt st)) (inst-ˡ st (ix 0 ∷ ix 1 ∷ []))

    lane-inst : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {k k′ e e′} → TR (LaneRec.tab R) k e → TR (LaneRec.tab R) k′ e′ → Unpinned e → Unpinned e′
              → ¬ Rel.Late (Out.rel (LaneRec.lane R)) N k → ¬ Rel.Late (Out.rel (LaneRec.lane R)) N k′
              → (instantOf (lφ R k) ≡ instantOf (lφ R k′) ⇔ instantOf k ≡ instantOf k′)
    lane-inst {N} R {k} {k′} x x′ un un′ nl nl′ =
      mk⇔ (λ h → Equivalence.to i (trans (sym (i-lφ R k)) (trans h (i-lφ R k′))))
          (λ h → trans (i-lφ R k) (trans (Equivalence.from i h) (sym (i-lφ R k′))))
      where i = Corr.inst (Rel.corr (Out.rel (LaneRec.lane R)) N) x x′ un un′ nl nl′

    lane-home : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {k e} → TR (LaneRec.tab R) k e → Unpinned e → ¬ Rel.Late (Out.rel (LaneRec.lane R)) N k
              → (instantOf (lφ R k) ≡ instantOf (LaneRec.stE R) ⇔ instantOf k ≡ instantOf (LaneRec.st R))
    lane-home {N} R {k} x un nl =
      mk⇔ (λ h → Equivalence.to i (trans (sym (i-lφ R k)) (trans h (sym (i-X (LaneRec.stE R))))))
          (λ h → trans (i-lφ R k) (trans (Equivalence.from i h) (i-X (LaneRec.stE R))))
      where i = Corr.home (Rel.corr (Out.rel (LaneRec.lane R)) N) x un nl

    -- WHERE A ROW OF `laneˢ` LIES: in the lane's subscription's instant,
    -- or a live elaborated row's, placed by the record or heard as it is;
    -- a row past the elaborated end lies in the end's instant, the shown
    -- end not being before it.
    LPlace : ∀ {N} → LaneRec N → Pos → Set
    LPlace {N} R m = PlaceBy.Place (LaneRec.st R) (LaneRec.stE R) (lφ R) (lPut R) (Rel.Late (Out.rel (LaneRec.lane R)) N) (LaneRec.tab R) (TR (LT R)) m ⊎ Heard ρι ρ* N m

    lane-from : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {m z e} → TR (LaneRec.tab* R) z e → Live (TR (LaneRec.tab* R)) z → instantOf z ≡ instantOf m → LPlace R m
    lane-from {N} R {m} {z} yz lz iz with Corr.place (Rel.corr (Out.rel (LaneRec.lane R)) N) yz lz
    ... | inj₂ h = inj₂ (heard-in ρι ρ* z m iz (Out.hears (LaneRec.lane R) h))
    ... | inj₁ (inj₁ i) = inj₁ (inj₁ (trans (sym iz) (trans i (i-X (LaneRec.stE R)))))
    ... | inj₁ (inj₂ (k , _ , x , un , nl , _ , _ , ik)) = inj₁ (
          PlaceBy.place-by (LaneRec.st R) (LaneRec.stE R) (lφ R) (lPut R) (Rel.Late (Out.rel (LaneRec.lane R)) N) (LaneRec.tab R) (TR (LT R))
            (lane-row→ R) (lane-inst R) (lane-home R) {m = m} x un nl (trans (i-lφ R k) (trans ik iz)))

    -- The elaborated end: nothing ends before it.
    end-live : ∀ {N} (R : LaneRec N) {c} → TR (LaneRec.tab* R) c end → Live (TR (LaneRec.tab* R)) c
    end-live {N} R yc yc′ cc with PL.x-quiet n ρι⁴ (f (LaneRec.a R)) uρ*c Dc (LaneRec.stE R) (LaneRec.adm* R) N (lux R) refl yc′ yc cc
    ... | _ , () , _

    -- A row past the elaborated end lies in the end's instant.
    end-inst : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {c z m} → TR (LaneRec.tab* R) c end → c ≺ z → Live (TR (LT R)) m → instantOf z ≡ instantOf m
             → instantOf c ≡ instantOf m
    end-inst {N} R {c} {z} {m} yc cz lv iz with Corr.shown← (Rel.corr (Out.rel (LaneRec.lane R)) N) yc tt
    ... | k , _ , refl , x , un , _ , mt = trans (inst-sand (iφ R k) z m (lφ R k) cz (lv {lφ R k} (yE (subst (TR (LaneRec.tab R) k) (ends un mt) x))) (i-lφ R k) iz) iz
      where
        yE : TR (LaneRec.tab R) k end → TR (LT R) (lφ R k) end
        yE x′ = subst (λ w → TR (LT R) w end) (sym (if-t (endAt-I (LaneRec.tab R) x′))) (lane-end-image R x′)

    lane-place : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {m e′} → TR (LT R) m e′ → Live (TR (LT R)) m → LPlace R m
    lane-place {N} R {m} y lv =
      at (PL.lane-at n ρι⁴ (f (LaneRec.a R)) uρ*c Dc (LaneRec.stE R) (LaneRec.adm* R) N (lux R)
            {t = trig (LaneRec.stE R) N} {o′ = laneˢ (λ k c′ → laneSrc ρι⁴ (f (LaneRec.a R)) k c′)} refl refl y)
      where
        past : ∀ {z e} → TR (LaneRec.tab* R) z e → instantOf z ≡ instantOf m
             → Dec (Σ Pos λ c → (TR (LaneRec.tab* R) c end × c ≺ z) × c ≼ z) → LPlace R m
        past {z} yz iz (yes (c , (yc , cz) , _)) = lane-from R {m} yc (end-live R yc) (end-inst R {c} {z} {m} yc cz lv iz)
        past {z} yz iz (no ne)                   = lane-from R {m} yz (λ {c} yc cz → ne (c , (yc , cz) , ≺→≼ {c} {z} cz)) iz

        at : instantOf m ≡ instantOf (LaneRec.stE R) ⊎ Σ Pos (λ z → Σ (Ev (IE B)) λ e → TR (LaneRec.tab* R) z e × instantOf z ≡ instantOf m) → LPlace R m
        at (inj₁ i)                = inj₁ (inj₁ i)
        at (inj₂ (z , _ , yz , iz)) = past yz iz (endedP? (LaneRec.tab* R) (_≺ z) (λ k → T? (k <ᵖ z)) z)

    lane-corr : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄
              → Corr {B} (LaneRec.st R) (LaneRec.stE R) (lφ R) (lPut R) (Rel.Late (Out.rel (LaneRec.lane R)) N) (Heard ρι ρ* N) (TR (LaneRec.tab R)) (TR (LT R))
    lane-corr R = record
      { row→ = lane-row→ R ; late-put = lane-late-put R ; pin→ = lane-pin→ R
      ; put-before = lane-put-before R ; pin-before = lane-pin-before R
      ; shown← = lane-shown← R ; place = lane-place R
      ; mono = lane-mono R ; inst = lane-inst R ; home = lane-home R }

    -- A LANE'S PIN BOUNDS WHAT IS FAIR TO THE LANE: `laneˢ` keeps the
    -- elaborated lane's pin, whose connect the record bounds as it bounds
    -- the plain pin's.
    lane-pin-fair : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {k r} (x : TR (LaneRec.tab R) k (pin r)) {u u*}
                  → Fair (maps env) ρ N (LaneRec.st R) (laneX (LaneRec.stE R)) asRow u u*
                  → u* ≺ proj₁ (proj₂ (proj₁ (lane-pin→ R x))) → u ≺ r
    lane-pin-fair {N} R x F lt = RestAt.pin-fair (Out.rest (LaneRec.lane R)) N F x (proj₁ (proj₂ (proj₂ (proj₂ pl)))) (proj₁ (proj₂ (proj₂ pl))) lt
      where pl = proj₁ (Corr.pin→ (Rel.corr (Out.rel (LaneRec.lane R)) N) x)
