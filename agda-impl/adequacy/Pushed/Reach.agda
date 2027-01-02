{-# OPTIONS --safe --guardedness #-}

-- THE PUSHED LOOP AS ANOTHER RUN REACHES IT.  A run with other leaves,
-- read as the pure one, is at a state the key-ordered chain is at too, or
-- at the same tree with its focus elsewhere (`_≈_`): at rest, the machine
-- looks only at the tree.  A turn of the pushed loop from there is, as its
-- frame says, a call returned, a push made, or the chain's next step.
module adequacy.Pushed.Reach where

open import Data.Bool using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import denotation.Position using (Time; Instant; instant; root)
open import operation.Key using (Key)
open import operation.driver.Pure using (PureObs; module Machine; module World)
open Machine using (Conf; ⟨_,_,_,_⟩; absorbed; Ctx; St; plug; load; Shown; nx; cp; Stepped; moved; starting; turn; quiet; calm; poke)
open import adequacy.KeyOrder using (module Driver)
open import adequacy.Path using (Path; []; tau; val; _▸_)
open import adequacy.Pushed.Keeps using (One)
open import adequacy.Pushed.Stack using (module Stack)
open import adequacy.Pushed.Turn using (Inv; Quiet; Settling; busy; idle; loop; hit; stop; starts; Stepping; Turn; pops; opens; steps; ends; turn-of)

-- The same state, or at rest over the same tree.
data _≈_ {R : Set} : Conf R → Conf R → Set₁ where
  same : ∀ {k} → k ≈ k
  rest : ∀ {Γ A Γ′ A′} {c : Ctx R Γ A} {s} {c′ : Ctx R Γ′ A′} {s′ p} → plug c s ≡ plug c′ s′ → ⟨ c , s , absorbed , p ⟩ ≈ ⟨ c′ , s′ , absorbed , p ⟩

≈-trans : ∀ {R} {a b c : Conf R} → a ≈ b → b ≈ c → a ≈ c
≈-trans same      y        = y
≈-trans (rest e)  same     = rest e
≈-trans (rest e)  (rest f) = rest (trans e f)

≈-sym : ∀ {R} {a b : Conf R} → a ≈ b → b ≈ a
≈-sym same     = same
≈-sym (rest e) = rest (sym e)

≈-tree : ∀ {R} {a b : Conf R} → a ≈ b → plug (Conf.ctx a) (Conf.foc a) ≡ plug (Conf.ctx b) (Conf.foc b)
≈-tree same     = refl
≈-tree (rest e) = e

module _ {R : Set} (o : PureObs [] R) where
  open World R using (sim; module Loop)
  open Stack R
  open Driver R using (outcome; drained)

  private
    -- The invariant reads the tree.
    inv-≈ : ∀ {I fs} {a b : Conf R} → a ≈ b → Inv o I fs a → Inv o I fs b
    inv-≈ same     i                     = i
    inv-≈ (rest e) (busy N hd u h)       = busy N hd _ (subst (Settling o N _ _) e h)
    inv-≈ (rest e) (idle N lw h)         = idle N lw (subst (Quiet o N _) e h)
    inv-≈ (rest e) (loop N h)            = loop N (subst (Quiet o N _) e h)
    inv-≈ (rest e) (hit N h fd tk at)    = hit N (subst (Quiet o N _) e h) (trans (cong (Machine.search Machine.top) (sym e)) fd) tk at
    inv-≈ (rest e) (stop fd)             = stop (trans (cong (Machine.search Machine.top) (sym e)) fd)

    -- A turn with more to run leaves the focus where it says.
    settled-any : ∀ b fin st {a k : Conf R} {g gs s} → settled b fin st (sim k 0 [] 0) ≡ (g ∷ gs , s) → settled b fin st (sim a 0 [] 0) ≡ (g ∷ gs , s)
    settled-any b false (moved _ _ _)    e = e
    settled-any b false (starting _ _ _) e = e

    pushed-any : ∀ b fin m {a k : Conf R} {g gs s} → pushed b fin m (sim k 0 [] 0) ≡ (g ∷ gs , s) → pushed b fin m (sim a 0 [] 0) ≡ (g ∷ gs , s)
    pushed-any b true (just _) e = e

    Runs : Frame → Set
    Runs f = ∀ {q} → f ≡ burst q → ⊥

    turned-≈ : ∀ f {a k : Conf R} {g gs s} → Runs f → a ≈ k → turned f (sim k 0 [] 0) ≡ (g ∷ gs , s) → turned f (sim a 0 [] 0) ≡ (g ∷ gs , s)
    turned-≈ f r same e = e
    turned-≈ (settle b) {a} {k} r (rest {p = p} q) e = settled-any b _ _ {a} {k} (trans (cong (λ t → settled b (not (Loop.below b (Loop.next (at t)))) (Loop.step (at t)) (sim k 0 [] 0)) q) e)
      where at = λ t → ⟨ Machine.top , t , absorbed , p ⟩
    turned-≈ (push π)   {a} {k} r (rest {p = p} q) e = pushed-any _ _ _ {a} {k} (trans (cong (λ t → pushed (Loop.next (at t)) true (World.deliver R (poke π (at t))) (sim k 0 [] 0)) q) e)
      where at = λ t → ⟨ Machine.top , t , absorbed , p ⟩
    turned-≈ (burst q)      r (rest _) e = ⊥-elim (r refl)

  ----------------------------------------------------------------------
  -- Where a run may be

  record Reached (I : Instant) (rs : Shown R) (fs : List Frame) (k₀ k : Conf R) : Set₁ where
    constructor reached
    field
      path : Path (load o) rs k₀
      near : k₀ ≈ k
      inv  : Inv o I fs k

  -- Reached at a state is reached wherever that rests.
  onto : ∀ {I rs fs k₀ k k′} → Reached I rs fs k₀ k → k ≈ k′ → Reached I rs fs k₀ k′
  onto (reached pth nr i) e = reached pth (≈-trans nr e) (inv-≈ e i)

  begins : Reached (instant root) [] (settle nothing ∷ burst nothing ∷ []) (load o) (load o)
  begins = reached [] same (starts o)

  -- The chain's next step, and the turns left; or its last.
  data Onward (I : Instant) (rs : Shown R) (fs : List Frame) (k₀ k′ : Conf R) : Shown R → Set₁ where
    goes : ∀ {r t} → Driver.step R k₀ ≡ outcome r t k′ → One r → Reached I (rs ++ r) fs k′ k′ → Onward I rs fs k₀ k′ r
    last : ∀ {p} → Driver.step R k₀ ≡ Driver.complete p → Onward I rs fs k₀ k′ ((p , cp) ∷ [])

  private
    taken : ∀ {I rs f fs k₀ k} → Reached I rs (f ∷ fs) k₀ k → Turn o I (f ∷ fs) k₀
    taken (reached pth nr i) = turn-of o _ pth (inv-≈ (≈-sym nr) i)

    onward : ∀ {I rs fs k₀ k′ r t} → Path (load o) rs k₀ → Driver.step R k₀ ≡ outcome r t k′ → One r → Inv o I fs k′ → Onward I rs fs k₀ k′ r
    onward {r = []}              pth e one i = goes e one (reached (pth ▸ tau e []) same i)
    onward {r = (_ , nx _) ∷ []} pth e one i = goes e one (reached (pth ▸ val e []) same i)
    onward {r = (_ , cp) ∷ []}   pth e one i = last e

  private
    frames : List Frame × World.Sim R → List Frame
    frames = proj₁

    settled-calls : ∀ b fin st {a k : Conf R} → frames (settled b fin st (sim a 0 [] 0)) ≡ frames (settled b fin st (sim k 0 [] 0))
    settled-calls b true  st               = refl
    settled-calls b false (moved _ _ _)    = refl
    settled-calls b false (starting _ _ _) = refl
    settled-calls b false (turn _)         = refl
    settled-calls b false quiet            = refl

    pushed-calls : ∀ b fin m {a k : Conf R} → frames (pushed b fin m (sim a 0 [] 0)) ≡ frames (pushed b fin m (sim k 0 [] 0))
    pushed-calls b false m        = refl
    pushed-calls b true  nothing  = refl
    pushed-calls b true  (just _) = refl

    looped-calls : ∀ q m {a k : Conf R} → frames (looped q m (sim a 0 [] 0)) ≡ frames (looped q m (sim k 0 [] 0))
    looped-calls q nothing  = refl
    looped-calls q (just _) = refl

    -- The calls a turn makes are the tree's.
    calls-≈ : ∀ f {a k : Conf R} → a ≈ k → frames (turned f (sim a 0 [] 0)) ≡ frames (turned f (sim k 0 [] 0))
    calls-≈ f same = refl
    calls-≈ (settle b) {a} {k} (rest {p = p} q) =
      trans (settled-calls b (not (Loop.below b (Loop.next a))) (Loop.step a) {a} {k}) (cong (λ t → frames (settled b (not (Loop.below b (Loop.next (at t)))) (Loop.step (at t)) (sim k 0 [] 0))) q)
      where at = λ t → ⟨ Machine.top , t , absorbed , p ⟩
    calls-≈ (push π) {a} {k} (rest {p = p} q) =
      trans (pushed-calls (Loop.next a) true (World.deliver R (poke π a)) {a} {k}) (cong (λ t → frames (pushed (Loop.next (at t)) true (World.deliver R (poke π (at t))) (sim k 0 [] 0))) q)
      where at = λ t → ⟨ Machine.top , t , absorbed , p ⟩
    calls-≈ (burst x) {a} {k} (rest {p = p} q) =
      trans (looped-calls x (Machine.ready a) {a} {k}) (cong (λ t → frames (looped x (Machine.ready (at t)) (sim k 0 [] 0))) q)
      where at = λ t → ⟨ Machine.top , t , absorbed , p ⟩

    some : ∀ {g gs} {x y : List Frame} → x ≡ y → x ≡ g ∷ gs → y ≡ [] → ⊥
    some refl refl ()

  ----------------------------------------------------------------------
  -- One turn, by what it left

  pop-by : ∀ {I rs f fs k₀ k} → Reached I rs (f ∷ fs) k₀ k → proj₁ (turned f (sim k 0 [] 0)) ≡ [] → Reached I rs fs k₀ k
  pop-by {f = f} h@(reached pth nr _) e with taken h
  ... | pops _ i    = reached pth nr (inv-≈ nr i)
  ... | opens _ t _ = ⊥-elim (some (calls-≈ f nr) (cong proj₁ (t 0 [] 0)) e)
  ... | steps s     = ⊥-elim (some (calls-≈ f nr) (cong proj₁ (proj₂ (Stepping.turns s 0 [] 0))) e)

  open-by : ∀ {I rs q fs k₀ k π gs} → Reached I rs (burst q ∷ fs) k₀ k → proj₁ (turned (burst q) (sim k 0 [] 0)) ≡ push π ∷ gs
          → Σ Instant λ J → (J ≡ I ⊎ q ≡ nothing) × Reached J rs (push π ∷ burst q ∷ fs) k₀ k
  open-by {q = q} h@(reached pth nr _) e with taken h
  ... | pops t _    = ⊥-elim (some (sym (calls-≈ (burst q) nr)) e (cong proj₁ (t 0 [] 0)))
  ... | steps s     = ⊥-elim (Stepping.runs s refl)
  ... | opens j t i with trans (sym (cong proj₁ (t 0 [] 0))) (trans (calls-≈ (burst q) nr) e)
  ...   | refl = _ , j , reached pth nr (inv-≈ nr i)

  step-by : ∀ {I rs f fs k₀ k g gs k′ c r} → Reached I rs (f ∷ fs) k₀ k → Runs f → turned f (sim k 0 [] 0) ≡ (g ∷ gs , sim k′ c r 0) → Onward I rs (g ∷ gs ++ fs) k₀ k′ r
  step-by {f = f} h@(reached pth nr _) nb e with taken h
  ... | pops t _    = ⊥-elim (some refl (cong proj₁ (turned-≈ f nb nr e)) (cong proj₁ (t 0 [] 0)))
  ... | opens _ _ _ = ⊥-elim (nb refl)
  ... | steps record { turns = ts ; key = ke ; one = one ; inv = i } with ts 0 [] 0
  ...   | _ , t with trans (sym t) (turned-≈ f nb nr e)
  ...     | refl = onward pth ke one i

  -- A push that left the machine at rest has nothing to settle.
  hush-by : ∀ {I rs π fs k₀ k g gs k′ c r} → Reached I rs (push π ∷ fs) k₀ k → turned (push π) (sim k 0 [] 0) ≡ (g ∷ gs , sim k′ c r 0) → calm k′ ≡ true → proj₁ (turned g (sim k′ 0 [] 0)) ≡ []
  hush-by {π = π} h@(reached pth nr _) e cm with taken h
  ... | pops t _    = ⊥-elim (some refl (cong proj₁ (turned-≈ (push π) (λ ()) nr e)) (cong proj₁ (t 0 [] 0)))
  ... | steps record { turns = ts ; hush = hu } with ts 0 [] 0
  ...   | _ , t with trans (sym t) (turned-≈ (push π) (λ ()) nr e)
  ...     | refl = hu (λ ()) cm

  -- With no call left, no step is.
  none-left : ∀ {I rs k₀ k} → Reached I rs [] k₀ k → Driver.step R k₀ ≡ drained
  none-left (reached pth nr i) with turn-of o [] pth (inv-≈ (≈-sym nr) i)
  ... | ends e = e
