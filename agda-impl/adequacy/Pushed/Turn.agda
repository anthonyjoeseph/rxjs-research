{-# OPTIONS --safe --guardedness #-}

-- ONE TURN OF THE PUSHED LOOP IS ONE STEP IN KEY ORDER, or a call
-- returned.  Between turns the machine's marks and tapes keep the word of
-- every push not yet settled (`adequacy.Pushed.Nest`), and that is what
-- makes the two orders one: under a delivery, each mark the loop runs is
-- fresh there, so it is before every tape's next step.
module adequacy.Pushed.Turn where

open import Data.Bool using (true; false; if_then_else_; _∧_; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_) renaming (map to all-map)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (Maybe; just; nothing) renaming (map to mapᴹ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Tree using (cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Time; Pos; Instant; instant; root)
open import denotation.Events using (Timeline; emit; stall; close; From∞)
open import operation.Key using (Key; after; _<ᴷ_; clash; ≮ᴷ-trans; <ᴷ-irrefl) renaming (at to atᴷ)
open import operation.driver.Pure using (PureObs; Tape; play; ending; over; due; module Machine; module World)
open Machine using (Ctx; top; St; coldS; pend; Conf; ⟨_,_,_,_⟩; Mode; subscribing; absorbed; rising; Ev; nx; cp; plug; dirs; downs; load; closed; calm; poke;
                    Poke; leaf; Found; found; Mark; leafM; ofM; attM; bodyM; srcAttM; owedM; cpM; cutM; joinM; Shown; Stepped; moved; turn; run; begin; rise)
open import adequacy.KeyOrder using (module Driver)
open import adequacy.Apart.Floor using (floor; apart-path)
open import adequacy.Apart.Items using (items)
open import adequacy.Apart.Region using (Sep; cl; bk; cn; tl; pt)
open import adequacy.Found using (Marked; leafK; conK; found-mark; found-least; found-plug)
open import adequacy.Least using (Lo; seek-none)
open import adequacy.Path using (Path; []; tau; _▸_)
open import adequacy.Stamped using (StOK; stamped; plug-ok; pend-focus)
open import adequacy.Pushed.Keeps using (At; One; Kept; Warm; begin-keeps; rise-keeps; run-keeps)
open import adequacy.Pushed.Nest using (unlocal; bnd; Beneath; Held; held; Nest; clock; inside; MN; MR; TN; TR; mn-fresh; tn-over;
  tn-new; play-on; ending-on)
open import adequacy.Pushed.Owed using (Owed; OwedC; owed-plug; owed-plug⁻; both; Early)
open import adequacy.Pushed.Search using (module P; Past; Sinceᵀ; below-up; next-owed; found-in; agree; lo-owed; own-owed)
open import operation.Places Timeline Tape using (at-leaf; poke-leaf)
open import adequacy.Pushed.Stack using (module Stack)
open import adequacy.Pushed.Under using (Under; Fresh; under-refl; fresh-<)

private
  -- A leaf's one mark is its tape's.
  own-leaf : ∀ {Γ A u} b (l : Tape A) {m κ} → (m , κ) ∈ Machine.own (coldS {Γ = Γ} {u = u} b l) → due l ≡ just κ
  own-leaf b l mi with due l
  own-leaf b l (here refl) | just _ = refl

  -- … and no other node has it.
  data Started {Γ A} : St Γ A → Set₁ where
    tape-of : ∀ {ν} b l → Started (coldS {u = ν} b l)

  started : ∀ {Γ A} {s : St Γ A} → Marked s leafM → Started s
  started (leafK b l)                     = tape-of b l
  started (conK _ _ _ _ (inj₁ ()))
  started (conK _ _ _ _ (inj₂ (inj₁ ())))
  started (conK _ _ _ _ (inj₂ (inj₂ ())))

  -- A tape's key is a step's.
  due-at : ∀ {A} (l : Tape A) {κ} → due l ≡ just κ → Σ Pos λ y → κ ≡ atᴷ y
  due-at (play τ u i t fr) refl = _ , refl
  due-at (ending y)        refl = _ , refl

  leaf? : ∀ m → m ≡ leafM ⊎ (m ≡ leafM → ⊥)
  leaf? leafM   = inj₁ refl
  leaf? ofM     = inj₂ λ ()
  leaf? attM    = inj₂ λ ()
  leaf? bodyM   = inj₂ λ ()
  leaf? srcAttM = inj₂ λ ()
  leaf? owedM   = inj₂ λ ()
  leaf? cpM     = inj₂ λ ()
  leaf? cutM    = inj₂ λ ()
  leaf? joinM   = inj₂ λ ()

  warm? : ∀ {Γ A} (o : PureObs Γ A) → Warm o ⊎ Σ (Timeline A) λ x → o ≡ cold x
  warm? (cold x)          = inj₂ (x , refl)
  warm? empty             = inj₁ tt
  warm? (of xs)           = inj₁ tt
  warm? (map f s)         = inj₁ tt
  warm? (scan f z s)      = inj₁ tt
  warm? (takeWhile i q s) = inj₁ tt
  warm? (flatMap op f s)  = inj₁ tt
  warm? (connect s b)     = inj₁ tt
  warm? (connected x)     = inj₁ tt
  warm? (defer l)         = inj₁ tt

module _ {R : Set} (o : PureObs [] R) where
  open World R using (Sim; sim; deliver; module Loop)
  open Loop using (below; next)
  open Stack R
  open Driver R using (outcome; took)

  ----------------------------------------------------------------------
  -- The invariant

  -- Every mark past `b`, each keeping every level's word; and with a
  -- delivery at `e` settling, each past `b` or fresh there.
  Quiet : ∀ {I q fs} → Nest {R} I q fs → Maybe Key → St [] R → Set
  Quiet N b = Owed (λ κ → Past b κ × MN N κ) (TN N)

  Settling : ∀ {I q fs} → Nest {R} I q fs → Pos → Maybe Key → St [] R → Set
  Settling N e b = Owed (MR N e b) (TR N e)

  -- A push from the clock begins its own instant; all below it is in it.
  data Inv (I : Instant) : List Frame → Conf R → Set₁ where
    busy : ∀ {q fs e b Γ A} {c : Ctx R Γ A} {s m p} (N : Nest I q fs) → Held I q e b → At e m p → Settling N e b (plug c s)
         → Inv I (settle b ∷ burst q ∷ fs) ⟨ c , s , m , p ⟩
    idle : ∀ {q fs b Γ A} {c : Ctx R Γ A} {s p} (N : Nest I q fs) → (∀ {κ} → Past b κ → Past (bnd q) κ) → Quiet N b (plug c s)
         → Inv I (settle b ∷ burst q ∷ fs) ⟨ c , s , absorbed , p ⟩
    loop : ∀ {q fs Γ A} {c : Ctx R Γ A} {s p} (N : Nest I q fs) → Quiet N (bnd q) (plug c s) → Inv I (burst q ∷ fs) ⟨ c , s , absorbed , p ⟩
    hit  : ∀ {q fs Γ A} {c : Ctx R Γ A} {s p Γ′ A′} {c′ : Ctx R Γ′ A′} {s′ κ} (N : Nest I q fs) → Quiet N (bnd q) (plug c s)
         → Machine.search top (plug c s) ≡ just (found (_ , _ , c′ , s′) leafM κ) → takes? q κ ≡ true → (∀ {y} → κ ≡ atᴷ y → q ≡ nothing → instant y ≡ I)
         → Inv I (push (dirs c′) ∷ burst q ∷ fs) ⟨ c , s , absorbed , p ⟩
    stop : ∀ {Γ A} {c : Ctx R Γ A} {s p} → Machine.search top (plug c s) ≡ nothing → Inv I [] ⟨ c , s , absorbed , p ⟩

  -- The root pending, settled under none.
  starts : Inv (instant root) (settle nothing ∷ burst nothing ∷ []) (load o)
  starts = busy {e = root} clock (held refl λ ()) (under-refl root) tt

  -- A turn that is a step in key order, whatever the clock and the fuel: a
  -- settling's or a push's, with more to run.
  record Stepping (I : Instant) (f : Frame) (fs : List Frame) (k : Conf R) : Set₁ where
    field
      {g}   : Frame
      {gs}  : List Frame
      {k′}  : Conf R
      {rs}  : Shown R
      {t}   : Time
      turns : ∀ c r n → Σ Time λ c′ → turned f (sim k c r n) ≡ (g ∷ gs , sim k′ c′ (r ++ rs) n)
      runs  : ∀ {q} → f ≡ burst q → ⊥
      hush  : (∀ {b} → f ≡ settle b → ⊥) → calm k′ ≡ true → proj₁ (turned g (sim k′ 0 [] 0)) ≡ []
      key   : Driver.step R k ≡ outcome rs t k′
      one   : One rs
      inv   : Inv I (g ∷ gs ++ fs) k′

  -- A turn: a call returned, a push made, a step in key order, or none
  -- left to take.
  data Turn (I : Instant) : List Frame → Conf R → Set₁ where
    pops  : ∀ {f fs k} → (∀ c r n → turned f (sim k c r n) ≡ ([] , sim k c r n)) → Inv I fs k → Turn I (f ∷ fs) k
    opens : ∀ {J q fs k π} → J ≡ I ⊎ q ≡ nothing → (∀ c r n → turned (burst q) (sim k c r n) ≡ (push π ∷ burst q ∷ [] , sim k c r n)) → Inv J (push π ∷ burst q ∷ fs) k → Turn I (burst q ∷ fs) k
    steps : ∀ {f fs k} → Stepping I f fs k → Turn I (f ∷ fs) k
    ends  : ∀ {k} → Driver.step R k ≡ Driver.drained → Turn I [] k

  -- What is stamped, along a run.
  ok-at : ∀ {rs Γ A} {c : Ctx R Γ A} {s m p} → Path (load o) rs ⟨ c , s , m , p ⟩ → StOK (plug c s)
  ok-at {c = c} pth with stamped o pth
  ... | hc , hs , _ = plug-ok c hc hs

  private
    ----------------------------------------------------------------------
    -- The loop's step, read off what it searched

    next-is : ∀ {Γ A} (c : Ctx R Γ A) s {m p} → next ⟨ c , s , m , p ⟩ ≡ mapᴹ Found.key (P.search top (plug c s))
    next-is c s with P.search top (plug c s)
    ... | just _  = refl
    ... | nothing = refl

    loop-runs : ∀ {Γ A} (c : Ctx R Γ A) s {p Γ′ A′} {c′ : Ctx R Γ′ A′} {s′ m κ}
              → P.search top (plug c s) ≡ just (found (_ , _ , c′ , s′) m κ) → Loop.step ⟨ c , s , absorbed , p ⟩ ≡ run c′ s′ m p
    loop-runs c s fd rewrite fd = refl

    key-runs : ∀ {Γ A} (c : Ctx R Γ A) s {p Γ′ A′} {c′ : Ctx R Γ′ A′} {s′ m κ}
             → Machine.search top (plug c s) ≡ just (found (_ , _ , c′ , s′) m κ) → Machine.step ⟨ c , s , absorbed , p ⟩ ≡ run c′ s′ m p
    key-runs c s fd rewrite fd = refl

    drains : ∀ {Γ A} (c : Ctx R Γ A) s {p} → Machine.search top (plug c s) ≡ nothing → Driver.step R ⟨ c , s , absorbed , p ⟩ ≡ Driver.drained
    drains c s fd rewrite fd = refl

    queue-none : ∀ {Γ A} (c : Ctx R Γ A) s {m p} → Machine.search top (plug c s) ≡ nothing → Machine.ready ⟨ c , s , m , p ⟩ ≡ nothing
    queue-none c s fd rewrite fd = refl

    queue-hit : ∀ {Γ A} (c : Ctx R Γ A) s {m p Γ′ A′} {c′ : Ctx R Γ′ A′} {s′ κ}
              → Machine.search top (plug c s) ≡ just (found (_ , _ , c′ , s′) leafM κ) → Machine.ready ⟨ c , s , m , p ⟩ ≡ just (dirs c′ , κ)
    queue-hit c s fd rewrite fd = refl

    queue-miss : ∀ {Γ A} (c : Ctx R Γ A) s {n p f κ} m → (m ≡ leafM → ⊥)
               → Machine.search top (plug c s) ≡ just (found f m κ) → Machine.ready ⟨ c , s , n , p ⟩ ≡ nothing
    queue-miss c s leafM   nl fd = ⊥-elim (nl refl)
    queue-miss c s ofM     nl fd rewrite fd = refl
    queue-miss c s attM    nl fd rewrite fd = refl
    queue-miss c s bodyM   nl fd rewrite fd = refl
    queue-miss c s srcAttM nl fd rewrite fd = refl
    queue-miss c s owedM   nl fd rewrite fd = refl
    queue-miss c s cpM     nl fd rewrite fd = refl
    queue-miss c s cutM    nl fd rewrite fd = refl
    queue-miss c s joinM   nl fd rewrite fd = refl

    ----------------------------------------------------------------------
    -- Bounds

    -- Past the least mark, where that is past `β`.
    lower : ∀ x {β κ} → (∀ {fo} → x ≡ just fo → Past β (Found.key {R} fo)) → Past (mapᴹ Found.key x) κ → Past β κ
    lower (just fo) {β} h b = below-up β (h refl) b

    settled-by : ∀ b x → (∀ {fo} → x ≡ just fo → Past b (Found.key {R} fo)) → below b (mapᴹ Found.key x) ≡ false
    settled-by b        nothing   h = refl
    settled-by nothing  (just fo) h = ⊥-elim (h refl)
    settled-by (just b) (just fo) h = h refl

    unsettled : ∀ b κ → below b (just κ) ≡ true → Past b κ → ⊥
    unsettled nothing  κ lt ()
    unsettled (just b) κ lt h = clash lt h

    past-of : ∀ b κ → below b (just κ) ≡ false → Past b κ
    past-of (just b) κ h = h

    ----------------------------------------------------------------------
    -- A settling's turn

    -- It returns where no mark is earlier than its bound.
    returns : ∀ {I q fs b Γ A} {c : Ctx R Γ A} {s p} (N : Nest I q fs) → (∀ {κ} → Past b κ → Past (bnd q) κ) → Quiet N b (plug c s)
            → below b (mapᴹ Found.key (P.search top (plug c s))) ≡ false → Turn I (settle b ∷ burst q ∷ fs) ⟨ c , s , absorbed , p ⟩
    returns {b = b} {c = c} {s} {p} N lw h e =
      pops (λ ck r n → cong (λ x → settled b x (Loop.step k) (sim k ck r n)) fin)
           (loop N (both (λ (x , y) _ → lw x , y) (λ x _ → x) (plug c s) h h))
      where
        k : Conf R
        k = ⟨ c , s , absorbed , p ⟩
        fin : not (below b (next k)) ≡ true
        fin = cong not (trans (cong (below b) (next-is c s {absorbed} {p})) e)

    -- With every mark past its bound, it returns.
    idle-by : ∀ {I q fs b Γ A} {c : Ctx R Γ A} {s} (N : Nest I q fs) → Quiet N b (plug c s) → below b (mapᴹ Found.key (P.search top (plug c s))) ≡ false
    idle-by {b = b} {c = c} {s} N h = settled-by b (P.search top (plug c s)) (λ fd → proj₁ (found-in (plug c s) (both (λ x _ → x) (λ _ _ → tt) (plug c s) h h) fd))

    rests-idle : ∀ {I q fs b Γ A} {c : Ctx R Γ A} {s p} (N : Nest I q fs) → Quiet N b (plug c s) → proj₁ (turned (settle b) (sim ⟨ c , s , absorbed , p ⟩ 0 [] 0)) ≡ []
    rests-idle {b = b} {c = c} {s} {p} N h =
      cong (λ x → proj₁ (settled b (not x) (Loop.step ⟨ c , s , absorbed , p ⟩) (sim ⟨ c , s , absorbed , p ⟩ 0 [] 0))) (trans (cong (below b) (next-is c s {absorbed} {p})) (idle-by {c = c} N h))

    -- What is fresh under a delivery keeps every level's word.
    new : ∀ {I q fs e b} (N : Nest {R} I q fs) → Held I q e b → ∀ κ → Fresh e κ → MR N e b κ
    new N (held bn _) κ f = inj₁ f , mn-fresh N κ bn f

    -- It steps, the runtime no part of it.
    moves : ∀ {I q fs e b k} (N : Nest I q fs) (hd : Held I q e b) → calm k ∧ not (below b (next k)) ≡ false → ∀ st → Loop.step k ≡ st → Machine.step k ≡ st
          → Kept (MR N e b) (TR N e) e (new N hd) st → Stepping I (settle b) (burst q ∷ fs) k
    moves {b = b} {k} N hd fin (moved ⟨ c , s , m , p ⟩ rs t) lp ky (lift ((hc , hs) , at′ , one)) = record
      { runs  = λ ()
      ; hush  = λ ne _ → ⊥-elim (ne refl)
      ; turns = λ ck r n → _ , cong₂ (λ x y → settled b x y (sim k ck r n)) fin lp
      ; key   = cong took ky
      ; one   = one
      ; inv   = busy N hd at′ (owed-plug _ _ c hc hs)
      }

    -- Settling, at rest: the mark the loop finds is fresh under the
    -- delivery, so no tape is due before it.
    rests : ∀ {I rs q fs e b Γ A} {c : Ctx R Γ A} {s p} → Path (load o) rs ⟨ c , s , absorbed , p ⟩ → (N : Nest I q fs) → Held I q e b → Settling N e b (plug c s)
          → Turn I (settle b ∷ burst q ∷ fs) ⟨ c , s , absorbed , p ⟩
    rests {e = e} {b} {c = c} {s} {p} pth N hd h with P.search top (plug c s) in fd
    ... | nothing = returns N (Held.lower hd) (both (λ _ pa → ⊥-elim (subst (λ x → Past (mapᴹ Found.key x) _) fd pa)) (λ (_ , x) _ → x) (plug c s)
                      h (next-owed (plug c s) (ok-at pth))) (cong (λ x → below b (mapᴹ Found.key x)) fd)
    ... | just (found (_ , _ , c′ , s′) m κ) with below b (just κ) in lt
    ...   | false = returns N (Held.lower hd)
              (both (λ { (_ , mn) pa → below-up b (past-of b κ lt) (subst (λ x → Past (mapᴹ Found.key x) _) fd pa) , mn }) (λ (_ , x) _ → x) (plug c s)
                h (next-owed (plug c s) (ok-at pth)))
              (trans (cong (λ x → below b (mapᴹ Found.key x)) fd) lt)
    ...   | true  = steps (moves N hd (cong not (trans (cong (below b) (trans (next-is c s {absorbed} {p}) (cong (mapᴹ Found.key) fd))) lt)) _ (loop-runs c s fd) (key-runs c s fd′)
              (run-keeps (MR N e b) (TR N e) e (new N hd) c′ (found-mark c s fd′) (proj₁ (found-least {t = plug c s} fd′)) live fr p (proj₁ at-c) (proj₂ at-c)))
      where
        t = plug c s
        fr : Fresh e κ
        fr with found-in t {M = MR N e b} (both (λ x _ → x) (λ _ _ → tt) t h h) fd
        ... | inj₁ f , _ = f
        ... | inj₂ x , _ = ⊥-elim (unsettled b κ lt x)
        -- a tape's key past the delivery is past a mark fresh under it
        late : ∀ {A} (l : Tape A) {κ′} → TR N e l → due l ≡ just κ′ → κ <ᴷ κ′ ≡ true
        late l (x , _) d with due-at l d
        ... | y , refl = fresh-< κ y fr (x d)
        fd′ : Machine.search top t ≡ just (found (_ , _ , c′ , s′) m κ)
        fd′ = agree t (both (λ _ _ → tt) (λ {A} {l} x _ {κ′} d → late l x d) t h h) fd
        at-c : OwedC (MR N e b) (TR N e) c′ × Owed (MR N e b) (TR N e) s′
        at-c = owed-plug⁻ _ _ c′ (subst (Settling N e b) (sym (found-plug c s fd′)) h)
        dead : ∀ {Γ A} {s : St Γ A} → Started s → (leafM , κ) ∈ Machine.own s → Owed (MR N e b) (TR N e) s → ⊥
        dead {Γ} (tape-of {ν} b₀ l) mi x = clash (late l x (own-leaf {Γ} {u = ν} b₀ l mi)) (<ᴷ-irrefl κ)
        live : m ≡ leafM → ⊥
        live refl = dead (started (found-mark c s fd′)) (proj₁ (found-least {t = t} fd′)) (proj₂ at-c)

    -- Every live joiner joined before the rising run.
    early : ∀ {M : Key → Set} {T : ∀ {A} → Tape A → Set} {rs Γ A} {c : Ctx R Γ A} {s ev p} → Path (load o) rs ⟨ c , s , rising ev , p ⟩ → All (Early M T p) (items (plug c s))
    early {M} {T} {p = p} pth with apart-path o [] ([] ∷ []) pth
    ... | hd ∷ _ = all-map (λ {r} → one r) hd
      where
        one : ∀ r → Sep (cl p) r → Early M T p r
        one (bk j) x = proj₁ x
        one (cn _) _ = tt
        one (tl _ _) _ = tt
        one (pt _) _ = tt
        one (cl _) _ = tt

    -- A cold begun, its first frame to push.
    colds : ∀ {I rs q fs e b Γ A} {c : Ctx R Γ A} {x p} → Path (load o) rs ⟨ c , pend (cold x) p , subscribing , p ⟩ → (N : Nest I q fs) → Held I q e b → Under e p
          → Settling N e b (plug c (pend (cold x) p)) → Stepping I (settle b) (burst q ∷ fs) ⟨ c , pend (cold x) p , subscribing , p ⟩
    colds {c = c} {x} {p} pth N hd u h = record
      { runs  = λ ()
      ; hush  = λ ne _ → ⊥-elim (ne refl)
      ; turns = λ ck r n → _ , cong (λ z → _ , sim _ _ z n) (sym (++-identityʳ r))
      ; key   = refl
      ; one   = tt
      ; inv   = loop (inside N hd u) (owed-plug _ _ c (proj₁ (owed-plug⁻ _ _ c q)) (tn-new N hd u x))
      }
      where
        t = plug c (pend (cold x) p)
        q : Quiet (inside N hd u) (just (after p)) t
        q = both (λ x y → y , x) (λ x _ → inj₂ x) t h (lo-owed t (ok-at pth) (floor o pth tt))

    settle-turn : ∀ {I rs b fs k} → Path (load o) rs k → Inv I (settle b ∷ fs) k → Turn I (settle b ∷ fs) k
    settle-turn pth (idle {c = c} {s} N lw h) =
      returns N lw h (idle-by {c = c} N h)
    settle-turn pth (busy {m = absorbed} N hd _ h) = rests pth N hd h
    settle-turn pth (busy {e = e} {b} {c = c} {s} {rising ev} {p} N hd u h) =
      steps (moves N hd refl _ refl refl (rise-keeps (MR N e b) (TR N e) e (new N hd) c s ev p u (early {MR N e b} {TR N e} pth) (proj₁ hs) (proj₂ hs)))
      where hs = owed-plug⁻ _ _ c h
    settle-turn pth (busy {m = subscribing} N hd u h) with pend-focus o pth
    ... | o′ , refl with warm? o′
    settle-turn pth (busy {m = subscribing} N hd u h) | _ , refl | inj₂ (x , refl) = steps (colds pth N hd u h)
    settle-turn pth (busy {e = e} {b} {c = c} {p = p} N hd u h) | o′ , refl | inj₁ w =
      steps (moves N hd refl _ refl refl (begin-keeps (MR N e b) (TR N e) e (new N hd) c o′ p w u (proj₁ (owed-plug⁻ _ _ c h))))

    ----------------------------------------------------------------------
    -- A loop's turn

    -- Nothing keyed earlier than `h`, where nothing is keyed or the least
    -- is no earlier.
    empty-lo : ∀ (t : St [] R) {h} → Machine.search top t ≡ nothing → Lo t h
    empty-lo t fd ki with Machine.seek top t in sk
    empty-lo t fd ki | nothing = ⊥-elim (seek-none top t sk ki)

    least-lo : ∀ {t : St [] R} {f m κ h} → Machine.search top t ≡ just (found f m κ) → κ <ᴷ h ≡ false → Lo t h
    least-lo {t} {κ = κ} {h} fd ge {κ′} ki = ≮ᴷ-trans κ′ κ h (proj₂ (found-least {t = t} fd) ki) ge

    -- The first frame done, every tape is past it.
    leaves : ∀ {I q fs e b p₀ Γ A} {c : Ctx R Γ A} {s p} (N : Nest I q fs) (hd : Held I q e b) (u : Under e p₀) → Quiet (inside N hd u) (just (after p₀)) (plug c s)
           → StOK (plug c s) → Lo (plug c s) (after p₀) → Inv I (settle b ∷ burst q ∷ fs) ⟨ c , s , absorbed , p ⟩
    leaves {p₀ = p₀} {c = c} {s} N hd u h ok lo =
      busy N hd tt (both (λ (_ , x) _ → x) (λ {A} {l} → back {A} l) (plug c s) h (lo-owed (plug c s) ok lo))
      where
        back : ∀ {A} (l : Tape A) → TN (inside N hd u) l → Sinceᵀ (after p₀) l → TR N _ l
        back l (inj₁ lc) y = ⊥-elim (unlocal p₀ l lc y)
        back l (inj₂ x)  _ = x

    -- A loop takes what is queued as its bound allows.
    pushed-by : ∀ {p₀ π κ x k v} → κ <ᴷ after p₀ ≡ v → x ≡ just (π , κ) → ∀ ck r n
              → looped (just p₀) x (sim k ck r n) ≡ ((if v then push π ∷ burst (just p₀) ∷ [] else []) , sim k ck r n)
    pushed-by refl refl ck r n = refl

    loop-turn : ∀ {I rs q fs k} → Path (load o) rs k → Inv I (burst q ∷ fs) k → Turn I (burst q ∷ fs) k
    loop-turn {I} pth (loop {c = c} {s} {p} clock h) with Machine.search top (plug c s) in fd
    ... | nothing = pops (λ ck r n → cong (λ x → looped nothing x (sim ⟨ c , s , absorbed , p ⟩ ck r n)) (queue-none c s {absorbed} {p} fd)) (stop fd)
    ... | just (found (_ , _ , c′ , s′) m κ)
          with own-owed (found-mark c s fd) (proj₁ (found-least {t = plug c s} fd)) (proj₂ (owed-plug⁻ _ _ c′ (subst (Quiet (clock {I = I}) nothing) (sym (found-plug c s fd)) h)))
    ...   | inj₁ (() , _)
    ...   | inj₂ (refl , _ , l , _ , d) with due-at l d
    ...     | y , refl = opens {J = instant y} (inj₂ refl) (λ ck r n → cong (λ x → looped nothing x (sim ⟨ c , s , absorbed , p ⟩ ck r n)) (queue-hit c s {absorbed} {p} fd)) (hit clock h fd refl λ { refl _ → refl })
    loop-turn pth (loop {c = c} {s} {p} N@(inside {p = p₀} N₀ hd u) h) with Machine.search top (plug c s) in fd
    ... | nothing = pops (λ ck r n → cong (λ x → looped (just p₀) x (sim ⟨ c , s , absorbed , p ⟩ ck r n)) (queue-none c s {absorbed} {p} fd)) (leaves N₀ hd u h (ok-at pth) (empty-lo (plug c s) fd))
    ... | just (found (_ , _ , c′ , s′) m κ) with leaf? m
    ...   | inj₂ nl = pops (λ ck r n → cong (λ x → looped (just p₀) x (sim ⟨ c , s , absorbed , p ⟩ ck r n)) (queue-miss c s {absorbed} {p} m nl fd)) (leaves N₀ hd u h (ok-at pth) (least-lo fd due′))
      where
        due′ : κ <ᴷ after p₀ ≡ false
        due′ with own-owed (found-mark c s fd) (proj₁ (found-least {t = plug c s} fd)) (proj₂ (owed-plug⁻ _ _ c′ (subst (Quiet N (just (after p₀))) (sym (found-plug c s fd)) h)))
        ... | inj₁ (x , _)    = x
        ... | inj₂ (e , _)    = ⊥-elim (nl e)
    ...   | inj₁ refl with κ <ᴷ after p₀ in e
    ...     | true  = opens (inj₁ refl) (λ ck r n → pushed-by e (queue-hit c s {absorbed} {p} fd) ck r n) (hit N h fd e λ { _ () })
    ...     | false = pops (λ ck r n → pushed-by e (queue-hit c s {absorbed} {p} fd) ck r n) (leaves N₀ hd u h (ok-at pth) (least-lo fd e))

    ----------------------------------------------------------------------
    -- A push's turn

    -- Taken from, it stands by or tells its next, its tape keeping every
    -- level's word.
    data Landed {I q fs Γ A} (N : Nest {R} I q fs) (c : Ctx R Γ A) : Maybe (Time × Conf R) → Set₁ where
      hush : ∀ {ν} {t b l p} → TN N l → Landed N c (just (t , ⟨ c , coldS {u = ν} b l , absorbed , p ⟩))
      tell : ∀ {ν} {t b l ev y} → TN N l → Beneath I q y → Landed N c (just (t , ⟨ c , coldS {u = ν} b l , rising ev , y ⟩))

    lands : ∀ {ν I q fs Γ A} (N : Nest I q fs) (c : Ctx R Γ A) b l x r {κ} → TN N l → due l ≡ just κ → takes? q κ ≡ true → (∀ {y} → κ ≡ atᴷ y → q ≡ nothing → instant y ≡ I) → Landed N c (deliver (at-leaf {ν} c b l x r))
    lands {ν} N c b     over                        x     r h ()   tk at
    lands {ν} N c true  (ending y)                  true  r h refl tk at = hush {ν = ν} (tn-over N)
    lands {ν} N c true  (ending y)                  false r h refl tk at = tell {ν = ν} (tn-over N) (ending-on N y h tk (at refl))
    lands {ν} N c false (ending y)                  x     r h refl tk at = hush {ν = ν} (tn-over N)
    lands {ν} N c false (play τ u i t fr)           x     r h refl tk at = hush {ν = ν} (tn-over N)
    lands {ν} N c true  (play τ u i t fr)           true  r h refl tk at = hush {ν = ν} (tn-over N)
    lands {ν} N c true  (play τ u i t (emit a fr))  false r h refl tk at with play-on N τ u i t (emit a fr) h tk
    ... | bn , on , _ = tell {ν = ν} (on _ _ _) (bn (at refl))
    lands {ν} N c true  (play τ u i t (stall fr))   false r h refl tk at with play-on N τ u i t (stall fr) h tk
    ... | _ , on , _ = hush {ν = ν} (on _ _ _)
    lands {ν} N c true  (play τ u i t (close m))    false r h refl tk at with play-on N τ u i t (close m) h tk
    ... | _ , _ , on = hush {ν = ν} (on (From∞.force m))

  push-turn : ∀ {I rs π fs k} → Path (load o) rs k → Inv I (push π ∷ fs) k → Stepping I (push π) fs k
  push-turn {I} pth (hit {q} {c = c} {s} {p} {Γ′ = Γ′} {c′ = c′} {κ = κ} N h fd tk at)
    with started (found-mark c s fd) | found-plug c s fd | proj₁ (found-least {t = plug c s} fd)
  ... | tape-of {ν} b₀ l | pl | mi = after-push (deliver pk) refl (lands {ν} N c′ b₀ l (closed c′) p (proj₂ holed) (own-leaf {Γ′} {u = ν} b₀ l mi) tk at)
    where
      k : Conf R
      k = ⟨ c , s , absorbed , p ⟩
      t = plug c s
      b = next k
      pk = at-leaf {ν} c′ b₀ l (closed c′) p

      past : Quiet N b t
      past = both (λ (x , y) z → subst (λ v → Past v _) (sym (next-is c s {absorbed} {p})) z , y)
                  (λ x _ → x) t h (next-owed t (ok-at pth))

      holed : OwedC (λ κ → Past b κ × MN N κ) (TN N) c′ × TN N l
      holed = owed-plug⁻ _ _ c′ (subst (Quiet N b) (sym pl) past)

      low : ∀ {κ} → Past b κ → Past (bnd q) κ
      low x = lower (P.search top t) (λ e → proj₁ (found-in t (both (λ m _ → m) (λ _ _ → tt) t h h) e)) (subst (λ v → Past v _) (next-is c s {absorbed} {p}) x)

      turns′ : ∀ {τ k′} → deliver pk ≡ just (τ , k′) → ∀ ck r n → Σ Time λ c″ → turned (push (dirs c′)) (sim k ck r n) ≡ (settle b ∷ [] , sim k′ c″ (r ++ []) n)
      turns′ e ck r n = _ , trans (cong (λ x → pushed b true x (sim k ck r n)) (trans (cong deliver (poke-leaf c s {absorbed} {p} c′ b₀ l pl)) e))
                                  (cong (λ z → _ , sim _ _ z n) (sym (++-identityʳ r)))

      key′ : ∀ {τ k′} → deliver pk ≡ just (τ , k′) → Driver.step R k ≡ outcome [] τ k′
      key′ e = trans (cong took (key-runs c s fd)) (plays e)
        where
          plays : ∀ {τ k′} → deliver pk ≡ just (τ , k′) → Driver.played R pk ≡ Driver.silent τ k′
          plays e rewrite e = refl

      after-push : ∀ m → deliver pk ≡ m → Landed N c′ m → Stepping I (push (dirs c′)) (burst q ∷ _) k
      after-push _ e (hush tn) = record { runs = λ () ; hush = λ _ _ → rests-idle {c = c′} N (owed-plug _ _ c′ (proj₁ holed) tn) ; turns = turns′ e ; key = key′ e ; one = tt ; inv = idle N low (owed-plug _ _ c′ (proj₁ holed) tn) }
      after-push _ e (tell {ν₁} {l = l₁} {y = y} tn bn) = record
        { runs  = λ ()
        ; hush  = λ _ ()
        ; turns = turns′ e
        ; key   = key′ e
        ; one   = tt
        ; inv   = busy N (held bn low) (under-refl y) (both (λ (x , mn) _ → inj₂ x , mn) (λ {A} {l} → word {A} l) (plug c′ (coldS {u = ν₁} _ l₁)) (owed-plug _ _ c′ {coldS {u = ν₁} _ l₁} (proj₁ holed) tn)
                    (lo-owed (plug c′ (coldS {u = ν₁} _ l₁)) (ok-at pth′) (floor o pth′ tt)))
        }
        where
          pth′ = pth ▸ tau (key′ e) []
          word : ∀ {A} (l : Tape A) → TN N l → Sinceᵀ (after y) l → TR N y l
          word l x s = s , x

  turn-of : ∀ {I rs} fs {k} → Path (load o) rs k → Inv I fs k → Turn I fs k
  turn-of []              pth (stop {c = c} {s} fd)   = ends (drains c s fd)
  turn-of (settle b ∷ fs) pth i                       = settle-turn pth i
  turn-of (push π ∷ fs)   pth i                       = steps (push-turn pth i)
  turn-of (burst q ∷ fs)  pth i                       = loop-turn pth i
