{-# OPTIONS --safe --guardedness #-}

-- WHAT THE PUSHED LOOP'S INVARIANT SAYS OF EACH TAPE, by where it is.  A
-- run with other leaves, read as the pure one (`operation.Leaves`), knows
-- its own only by their places; so what each call keeps is given here leaf
-- by leaf (`begun`, `told`), with which leaf a loop of pushes takes from
-- next (`must-open`, `hit-local`).
module adequacy.Pushed.Tapes where

open import Data.Bool using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_) renaming (map to all-map)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (just; nothing) renaming (map to mapᴹ)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import Tree using (cold)
open import denotation.Events using (Timeline)
open import denotation.Position using (instant)
open import operation.Key using (Key; after; _<ᴷ_; clash; ≮ᴷ-trans)
open import operation.driver.Pure using (PureObs; Tape; due; module Machine)
open Machine using (Conf; ⟨_,_,_,_⟩; subscribing; rising; St; Ctx; plug; dirs; top; load; found; leafM;
                    pend; coldS; ofS; doneS; mapS; scanS; cutS; lnS; takeS; flatS; connS; joinS)
open import operation.Places Timeline Tape using (places; placesL; around; hole; hole-of)
open import adequacy.Found using (found-mark; found-least; found-plug; leafK; conK)
open import adequacy.Floor.Keys using (plug-in)
open import adequacy.Least using (KeyIn; k-own; seek-none)
open import adequacy.Path using (Path)
open import adequacy.Stamped using (pend-focus)
open import adequacy.Pushed.Nest using (Local; inside; held; nest-in; nest-below; mine; beneath-trans)
open import adequacy.Pushed.Owed using (Owed; OwedL; owed-plug⁻)
open import adequacy.Pushed.Search using (Sinceᵀ; own-owed)
open import adequacy.Pushed.Stack using (module Stack)
open import adequacy.Pushed.Turn using (Inv; busy; loop)
open import adequacy.Pushed.Under using (Below; past-down)

------------------------------------------------------------------------
-- Of every tape, of each where it is

module _ {M : Key → Set} {T : ∀ {A} → Tape A → Set} where
  mutual
    owed-places : ∀ {Γ A} π (s : St Γ A) → Owed M T s → All (λ (_ , _ , l) → T l) (places π s)
    owed-places π (coldS b l)               h         = h ∷ []
    owed-places π (mapS f s)                h         = owed-places _ s h
    owed-places π (scanS f z s)             h         = owed-places _ s h
    owed-places π (cutS l a s)              (_ , h)   = owed-places _ s h
    owed-places π (lnS b s)                 h         = owed-places _ s h
    owed-places π (takeS i q w s)           (_ , h)   = owed-places _ s h
    owed-places π (flatS op f ω d n q o ls) (h , hl)  = ++⁺ (owed-places _ o h) (owedL-places π 1 ls hl)
    owed-places π (connS k o b)             (_ , h , h′) = ++⁺ (owed-places _ o h) (owed-places _ b h′)
    owed-places π (pend o q)                h         = []
    owed-places π (ofS i p xs)              h         = []
    owed-places π doneS                     h         = []
    owed-places π (joinS j g x ib)          h         = []

    owedL-places : ∀ {Γ A} π i (ls : List (St Γ A)) → OwedL M T ls → All (λ (_ , _ , l) → T l) (placesL π i ls)
    owedL-places π i []       h        = []
    owedL-places π i (s ∷ ls) (h , hl) = ++⁺ (owed-places _ s h) (owedL-places π _ ls hl)

-- A run's, from the root.
at-all : ∀ {R} → Conf R → (∀ {A} → Tape A → Set) → Set₁
at-all k T = All (λ (_ , _ , l) → T l) (places [] (plug (Conf.ctx k) (Conf.foc k)))

-- The tape a hole has.
hole-in : ∀ {R Γ A} (c : Ctx R Γ A) b l → (dirs c , A , l) ∈ places [] (plug c (coldS b l))
hole-in c b l = subst (_ ∈_) (sym (around c (coldS b l))) (∈-++⁺ʳ _ (here refl))

------------------------------------------------------------------------
-- A tape's key, and the tape of a key found

key-at : ∀ {R π A} {t : St [] R} {l : Tape A} {κ} → (π , A , l) ∈ places [] t → due l ≡ just κ → KeyIn t κ
key-at {t = t} {l} mem d with hole-of {t = t} mem
... | hole {Γ} c b refl _ = plug-in c (k-own {m = leafM} (owns d))
  where
    owns : ∀ {κ} → due l ≡ just κ → (leafM , κ) ∈ Machine.own (coldS {Γ = Γ} b l)
    owns d with due l
    owns refl | just _ = here refl

-- The leaf found is keyed as its tape is due.
found-tape : ∀ {R Γ A} (c : Ctx R Γ A) s {Γ′ A′} {c′ : Ctx R Γ′ A′} {s′ κ} → Machine.search top (plug c s) ≡ just (found (_ , _ , c′ , s′) leafM κ)
           → Σ (Tape A′) λ l → (dirs c′ , A′ , l) ∈ places [] (plug c s) × due l ≡ just κ
found-tape c s {Γ′} {c′ = c′} fd with found-mark c s fd | found-plug c s fd | proj₁ (found-least {t = plug c s} fd)
... | conK _ _ _ _ (inj₁ ())        | _  | _
... | conK _ _ _ _ (inj₂ (inj₁ ())) | _  | _
... | conK _ _ _ _ (inj₂ (inj₂ ())) | _  | _
... | leafK b l | pl | mi = l , subst (λ t → _ ∈ places [] t) pl (hole-in c′ b l) , own-leaf {Γ′} mi
  where
    own-leaf : ∀ {Γ m κ} → (m , κ) ∈ Machine.own (coldS {Γ = Γ} b l) → due l ≡ just κ
    own-leaf mi with due l
    own-leaf (here refl) | just _ = refl

-- What the clock would push next is there.
ready-tape : ∀ {R} (k : Conf R) {π κ} → Machine.ready k ≡ just (π , κ) → Σ Set λ A → Σ (Tape A) λ l → (π , A , l) ∈ places [] (plug (Conf.ctx k) (Conf.foc k)) × due l ≡ just κ
ready-tape ⟨ c , s , m , p ⟩ e with Machine.search top (plug c s) in fd
ready-tape ⟨ c , s , m , p ⟩ refl | just (found (_ , _ , c′ , s′) leafM κ) = _ , found-tape c s {c′ = c′} fd

module _ {R : Set} (o : PureObs [] R) where
  open Stack R

  -- A cold about to begin: in the instant, below every loop it is in, and
  -- every tape past the whole of it.
  begun : ∀ {I b fs rs Γ A} {c : Ctx R Γ A} {x p r} → Path (load o) rs ⟨ c , pend (cold x) p , subscribing , r ⟩ → Inv o I (settle b ∷ fs) ⟨ c , pend (cold x) p , subscribing , r ⟩
        → p ≡ r × instant p ≡ I × (∀ {q} → burst (just q) ∈ fs → Below q p) × at-all ⟨ c , pend (cold x) p , subscribing , r ⟩ (Sinceᵀ (after p))
  begun pth (busy {q} {c = c} {s} N (held bn _) u h) with pend-focus o pth
  ... | _ , refl = refl , nest-in N bn′ , nest-below N bn′ , all-map (λ (x , _) {κ} d → past-down κ u (x d)) (owed-places [] (plug c s) h)
    where bn′ = beneath-trans q bn u

  -- A value told: every tape past the whole of it.
  told : ∀ {I b fs Γ A} {c : Ctx R Γ A} {s ev p} → Inv o I (settle b ∷ fs) ⟨ c , s , rising ev , p ⟩ → at-all ⟨ c , s , rising ev , p ⟩ (Sinceᵀ (after p))
  told (busy {c = c} {s} N _ u h) = all-map (λ (x , _) {κ} d → past-down κ u (x d)) (owed-places [] (plug c s) h)

  -- A tape due before a first frame's loop is done is its own cold's.
  own-cold : ∀ {I p fs k} → Inv o I (burst (just p) ∷ fs) k → at-all k λ l → ∀ {κ} → due l ≡ just κ → κ <ᴷ after p ≡ true → Local p l
  own-cold (loop {c = c} {s} (inside N hd u) h) = all-map (λ x {κ} d lt → mine N hd u x d lt) (owed-places [] (plug c s) h)

  -- While one is there, the loop takes another step.
  must-open : ∀ {I p fs k π A κ₀} {l : Tape A} → Inv o I (burst (just p) ∷ fs) k → (π , A , l) ∈ places [] (plug (Conf.ctx k) (Conf.foc k)) → due l ≡ just κ₀ → κ₀ <ᴷ after p ≡ true
            → Σ (List ℕ) λ π′ → Σ Key λ κ → Machine.ready k ≡ just (π′ , κ) × κ <ᴷ after p ≡ true
  must-open {p = p₀} {κ₀ = κ₀} {l = l} (loop {c = c} {s} {p} N h) mem d₀ lt₀ with Machine.search top (plug c s) in fd
  ... | nothing = ⊥-elim (empty (Machine.seek top (plug c s)) refl fd)
    where
      here-key = key-at {t = plug c s} mem d₀
      empty : ∀ x → Machine.seek top (plug c s) ≡ x → mapᴹ proj₁ (Machine.seek top (plug c s)) ≡ nothing → ⊥
      empty nothing  e _ = seek-none top (plug c s) e here-key
      empty (just _) e f rewrite e with f
      ... | ()
  ... | just (found (_ , _ , c′ , s′) m κ) with κ <ᴷ after p₀ in lt
  ...   | false = ⊥-elim (clash lt₀ (≮ᴷ-trans κ₀ κ (after p₀) (proj₂ (found-least {t = plug c s} fd) (key-at {t = plug c s} mem d₀)) lt))
  ...   | true with own-owed (found-mark c s fd) (proj₁ (found-least {t = plug c s} fd)) (proj₂ (owed-plug⁻ _ _ c′ (subst (Owed _ _) (sym (found-plug c s fd)) h)))
  ...     | inj₁ (x , _)      = ⊥-elim (clash lt x)
  ...     | inj₂ (refl , _)   = dirs c′ , κ , refl , lt
