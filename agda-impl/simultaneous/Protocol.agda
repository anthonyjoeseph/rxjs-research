{-# OPTIONS --safe --guardedness #-}

-- THE RUN'S PROTOCOL, READ OFF ITS POSITIONS: what the batcher needs of
-- the elaborated run, one emit at a time, from where the emits sit.
-- An instant is an interval of positions (`between`), each emit is named
-- for its instant, the subscribe mark sits at most once, at the end of
-- the subscribe frame, an instant's values come before its overs and every
-- value before the completion.  The run meets the visible rows in
-- position order, so each of these is a fact of the run.
module simultaneous.Protocol where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Properties using (foldl-++; ∷-injectiveʳ; ∷-injectiveˡ)
open import Data.Nat using (suc; _∸_)
open import Relation.Nullary using (Dec; yes; no)
open import Tree using (scan; takeWhile)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻; ∈-++⁺ʳ; ∈-++⁺ˡ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.Maybe using (nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)

open import denotation.Position using (Pos; root; frame; cascade; ix; sub; last; _∙_; _≟ᵖ_; _≟ⁱ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Few; ⟦_⟧; _≺_)
open import denotation.Laws.Worlds using (here)
open import denotation.Read using (Run; _∷_)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-absurd; ≺-≼-≺)
open import simultaneous.InstEmit using (InstEmit; instEmit; value; mark)
import simultaneous.InstEmit as Marks
open import simultaneous.SObs using (SObs; plain; lone; module Elaborate)
open import simultaneous.Routed using (Held; Valued; opos; nm; nameOf; Carried; c-value; c-stop; c-over; c-done; r-begin; r-stop; r-over; r-subscribed; r-completed; Ex)
open import simultaneous.Shut using (r₀)
open import simultaneous.Instants using (frame-below)
open import simultaneous.Reaching using (reach-row)
open import simultaneous.HeldTop using (held; core-few; core-wrap; core-begin)
open import simultaneous.Overrun using (FiniteInstants)
open import simultaneous.EnterFew using (enter-few)
open import simultaneous.TopRows using (core-of; frame-first; module Top)
open import simultaneous.HeldConnect using (⊑-≼)
open import simultaneous.Readings using (instantOf; stamped)
open import denotation.Simultaneity using (between)
open import simultaneous.Relations using (Met; values; values-++; elaborated; stamp₀; sourced)
open import simultaneous.Layers using (at-func; run-tail; run-after; run-row; run-has; from≺; scans; scan-out; map-back)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elaborate; Routes; count; restamp; marked; unfinished)

------------------------------------------------------------------------
-- The run as the batcher reads it

nameStep : ∀ {A : Set} → Pos → IE A → Pos
nameStep a (instEmit (mark Marks.begin) n) = n
nameStep a (instEmit _ _)                  = a

-- The name of the last begin, `a` if none.
lastBegin : ∀ {A : Set} → Pos → List (IE A) → Pos
lastBegin a xs = L.foldl nameStep a xs

subStep : ∀ {A : Set} → Bool → IE A → Bool
subStep b (instEmit (mark Marks.subscribed) _) = true
subStep b (instEmit _ _)                       = b

-- The subscribe burst is over.
seenSub : ∀ {A : Set} → List (IE A) → Bool
seenSub xs = L.foldl subStep false xs

-- The next value, if any, is of another instant.
Fresh : ∀ {A : Set} → Pos → List (Pos × A) → Set
Fresh i []            = ⊤
Fresh i ((j , _) ∷ _) = i ≢ j

lb-snoc : ∀ {A : Set} (xs : List (IE A)) w → lastBegin root (xs ++ [ w ]) ≡ nameStep (lastBegin root xs) w
lb-snoc xs w = foldl-++ nameStep root xs [ w ]

ss-snoc : ∀ {A : Set} (xs : List (IE A)) w → seenSub (xs ++ [ w ]) ≡ subStep (seenSub xs) w
ss-snoc xs w = foldl-++ subStep false xs [ w ]

------------------------------------------------------------------------
-- The protocol, stream by stream

NameOk : ∀ {A : Set} → Pos → IE A → Set
NameOk a (instEmit (mark Marks.begin) _) = ⊤
NameOk a (instEmit _ n)                  = n ≡ a

-- Every emit but a begin carries the name of the last begin before it.
Stamps : ∀ {A : Set} → Pos → List (IE A) → Set
Stamps a []       = ⊤
Stamps a (w ∷ ws) = NameOk a w × Stamps (nameStep a w) ws

restamp-ok : ∀ {A : Set} a (e : IE A) k → NameOk a (proj₂ (restamp (a , e) k)) × proj₁ (restamp (a , e) k) ≡ nameStep a (proj₂ (restamp (a , e) k))
restamp-ok a e (instEmit (value _) _)             = refl , refl
restamp-ok a e (instEmit (mark Marks.begin) _)      = tt , refl
restamp-ok a e (instEmit (mark Marks.over) _)       = refl , refl
restamp-ok a e (instEmit (mark Marks.stop) _)       = refl , refl
restamp-ok a e (instEmit (mark Marks.outerOpen) _)  = refl , refl
restamp-ok a e (instEmit (mark Marks.outerClose) _) = refl , refl
restamp-ok a e (instEmit (mark Marks.laneStart) _)  = refl , refl
restamp-ok a e (instEmit (mark (Marks.laneDone _)) _)   = refl , refl
restamp-ok a e (instEmit (mark Marks.burstEnd) _)   = refl , refl
restamp-ok a e (instEmit (mark Marks.outerDone) _)  = refl , refl
restamp-ok a e (instEmit (mark Marks.subscribed) _) = refl , refl
restamp-ok a e (instEmit (mark Marks.completed) _)        = refl , refl

stamps-restamp : ∀ {A : Set} a (e : IE A) ks → Stamps a (L.map proj₂ (scans restamp (a , e) ks))
stamps-restamp a e []       = tt
stamps-restamp a e (k ∷ ks) =
  proj₁ (restamp-ok a e k) ,
  subst (λ b → Stamps b (L.map proj₂ (scans restamp (restamp (a , e) k) ks))) (proj₂ (restamp-ok a e k))
        (stamps-restamp (proj₁ (restamp (a , e) k)) (proj₂ (restamp (a , e) k)) ks)

-- An elaborated run's values are named by its begins.
stamps-of : ∀ {A : Set} (o : SObs [] A) {rx} → Met (elaborated o) rx → Stamps root (values rx)
stamps-of o {rx} mx with map-back proj₂ (scan restamp stamp₀ (takeWhile true unfinished (sourced o))) mx
... | sc , msc , eqm , _ with scan-out restamp stamp₀ (takeWhile true unfinished (sourced o)) msc
...   | kx , _ , eqs , _ =
  subst (Stamps root) (sym (trans eqm (cong (L.map proj₂) eqs))) (stamps-restamp root (marked Marks.begin) (values kx))

-- Past a prefix, an emit carries the prefix's last begin.
stamps-at : ∀ {A : Set} a (xs : List (IE A)) {w ys} → Stamps a (xs ++ w ∷ ys) → NameOk (L.foldl nameStep a xs) w
stamps-at a []       (ok , _) = ok
stamps-at a (x ∷ xs) (_ , st) = stamps-at (nameStep a x) xs st

-- The count's instant is the last begin's.
count-name : ∀ {A : Set} (r : Routes) (xs : List (IE A)) → L.foldl nameStep (proj₁ r) xs ≡ proj₁ (L.foldl count r xs)
count-name r       []                                     = refl
count-name (m , k) (instEmit (mark Marks.begin) n ∷ xs) with n ≟ᵖ m
... | yes refl = count-name (n , suc k) xs
... | no _     = count-name (n , 1) xs
count-name (m , k) (instEmit (mark Marks.stop) _ ∷ xs)  = count-name (m , k ∸ 1) xs
count-name (m , k) (instEmit (mark Marks.over) _ ∷ xs)  = count-name (m , 0) xs
count-name r       (instEmit (value _) _ ∷ xs)            = count-name r xs
count-name r       (instEmit (mark Marks.subscribed) _ ∷ xs) = count-name r xs
count-name r       (instEmit (mark Marks.completed) _ ∷ xs)        = count-name r xs
count-name r       (instEmit (mark Marks.outerOpen) _ ∷ xs)  = count-name r xs
count-name r       (instEmit (mark Marks.outerClose) _ ∷ xs) = count-name r xs
count-name r       (instEmit (mark Marks.laneStart) _ ∷ xs)  = count-name r xs
count-name r       (instEmit (mark (Marks.laneDone _)) _ ∷ xs)   = count-name r xs
count-name r       (instEmit (mark Marks.burstEnd) _ ∷ xs)   = count-name r xs
count-name r       (instEmit (mark Marks.outerDone) _ ∷ xs)  = count-name r xs

------------------------------------------------------------------------
-- Emits, one kind at a time

-- An emit is a subscribe mark, or leaves the burst flag alone.
sub-view : ∀ {A : Set} (x : IE A) → (Σ Pos λ m → x ≡ instEmit (mark Marks.subscribed) m) ⊎ (∀ b → subStep b x ≡ b)
sub-view (instEmit (value _) _)             = inj₂ λ _ → refl
sub-view (instEmit (mark Marks.subscribed) m) = inj₁ (m , refl)
sub-view (instEmit (mark Marks.begin) _)      = inj₂ λ _ → refl
sub-view (instEmit (mark Marks.over) _)       = inj₂ λ _ → refl
sub-view (instEmit (mark Marks.stop) _)       = inj₂ λ _ → refl
sub-view (instEmit (mark Marks.outerOpen) _)  = inj₂ λ _ → refl
sub-view (instEmit (mark Marks.outerClose) _) = inj₂ λ _ → refl
sub-view (instEmit (mark Marks.laneStart) _)  = inj₂ λ _ → refl
sub-view (instEmit (mark (Marks.laneDone _)) _)   = inj₂ λ _ → refl
sub-view (instEmit (mark Marks.burstEnd) _)   = inj₂ λ _ → refl
sub-view (instEmit (mark Marks.outerDone) _)  = inj₂ λ _ → refl
sub-view (instEmit (mark Marks.completed) _)  = inj₂ λ _ → refl

-- An emit is a begin, or leaves the name alone.
begin-view : ∀ {A : Set} (x : IE A) → (Σ Pos λ n → x ≡ instEmit (mark Marks.begin) n) ⊎ (∀ a → nameStep a x ≡ a)
begin-view (instEmit (value _) _)             = inj₂ λ _ → refl
begin-view (instEmit (mark Marks.begin) n)      = inj₁ (n , refl)
begin-view (instEmit (mark Marks.subscribed) _) = inj₂ λ _ → refl
begin-view (instEmit (mark Marks.over) _)       = inj₂ λ _ → refl
begin-view (instEmit (mark Marks.stop) _)       = inj₂ λ _ → refl
begin-view (instEmit (mark Marks.outerOpen) _)  = inj₂ λ _ → refl
begin-view (instEmit (mark Marks.outerClose) _) = inj₂ λ _ → refl
begin-view (instEmit (mark Marks.laneStart) _)  = inj₂ λ _ → refl
begin-view (instEmit (mark (Marks.laneDone _)) _)   = inj₂ λ _ → refl
begin-view (instEmit (mark Marks.burstEnd) _)   = inj₂ λ _ → refl
begin-view (instEmit (mark Marks.outerDone) _)  = inj₂ λ _ → refl
begin-view (instEmit (mark Marks.completed) _)  = inj₂ λ _ → refl

stays-seen : ∀ {A : Set} (xs : List (IE A)) → L.foldl subStep true xs ≡ true
stays-seen []       = refl
stays-seen (x ∷ xs) with sub-view x
... | inj₁ (_ , refl) = stays-seen xs
... | inj₂ k          = trans (cong (λ b → L.foldl subStep b xs) (k true)) (stays-seen xs)

-- A subscribe mark met, the burst is over.
sub-seen : ∀ {A : Set} b {m} (xs : List (IE A)) → instEmit (mark Marks.subscribed) m ∈ xs → L.foldl subStep b xs ≡ true
sub-seen b (_ ∷ xs) (here refl) = stays-seen xs
sub-seen b (x ∷ xs) (there h)   = sub-seen (subStep b x) xs h

-- The burst is over only past a subscribe mark.
seen-sub : ∀ {A : Set} b (xs : List (IE A)) → L.foldl subStep b xs ≡ true → b ≡ true ⊎ Σ Pos λ m → instEmit (mark Marks.subscribed) m ∈ xs
seen-sub b []       e = inj₁ e
seen-sub b (x ∷ xs) e with seen-sub (subStep b x) xs e
... | inj₂ (m , h) = inj₂ (m , there h)
... | inj₁ e′ with sub-view x
...   | inj₁ (m , refl) = inj₂ (m , here refl)
...   | inj₂ k          = inj₁ (trans (sym (k b)) e′)

-- The last begin's name, or the start.
lb-view : ∀ {A : Set} a (xs : List (IE A)) → L.foldl nameStep a xs ≡ a ⊎ instEmit (mark Marks.begin) (L.foldl nameStep a xs) ∈ xs
lb-view a []       = inj₁ refl
lb-view a (x ∷ xs) with lb-view (nameStep a x) xs
... | inj₂ h = inj₂ (there h)
... | inj₁ e with begin-view x
...   | inj₁ (n , refl) = inj₂ (subst (λ m → instEmit (mark Marks.begin) m ∈ (instEmit (mark Marks.begin) n ∷ xs)) (sym e) (here refl))
...   | inj₂ k          = inj₁ (trans e (k a))

-- No value of instant `i` next.
fresh-all : ∀ {A : Set} i (ys : List (IE A)) → (∀ {a j} → instEmit (value a) j ∈ ys → i ≢ j) → Fresh i (stamped ys)
fresh-all i []                          h = tt
fresh-all i (instEmit (value a) j ∷ ys) h = h (here refl)
fresh-all i (instEmit (mark _) _ ∷ ys)  h = fresh-all i ys (λ m → h (there m))

-- No value at all.
none-stamped : ∀ {A : Set} (ys : List (IE A)) → (∀ {a j} → instEmit (value a) j ∈ ys → ⊥) → stamped ys ≡ []
none-stamped []                          h = refl
none-stamped (instEmit (value a) j ∷ ys) h = ⊥-elim (h (here refl))
none-stamped (instEmit (mark _) _ ∷ ys)  h = none-stamped ys (λ m → h (there m))

------------------------------------------------------------------------
-- A run, split at an emit

-- An async position: past the subscribe frame.
Async : Pos → Set
Async k = instantOf k ≢ frame

module Split {A : Set} where

  -- A value met, at its row.
  val-in : ∀ {x} (rs : List (Pos × Ev A)) → x ∈ values rs → Σ Pos λ k → (k , out x) ∈ rs
  val-in ((k , out a) ∷ rs) (here refl) = k , here refl
  val-in ((k , out a) ∷ rs) (there h)   with val-in rs h
  ... | q , m = q , there m
  val-in ((k , skip) ∷ rs)  h with val-in rs h
  ... | q , m = q , there m
  val-in ((k , end) ∷ rs)   h with val-in rs h
  ... | q , m = q , there m
  val-in ((k , pin _) ∷ rs) h with val-in rs h
  ... | q , m = q , there m

  -- A row met, as a value.
  in-val : ∀ {k x} (rs : List (Pos × Ev A)) → (k , out x) ∈ rs → x ∈ values rs
  in-val ((k , out a) ∷ rs) (here refl) = here refl
  in-val ((k , out a) ∷ rs) (there h)   = there (in-val rs h)
  in-val ((k , skip) ∷ rs)  (there h)   = in-val rs h
  in-val ((k , end) ∷ rs)   (there h)   = in-val rs h
  in-val ((k , pin _) ∷ rs) (there h)   = in-val rs h

  nonempty : ∀ {X : Set} (xs : List X) {w : X} {ys} → [] ≡ xs ++ w ∷ ys → ⊥
  nonempty []      ()
  nonempty (_ ∷ _) ()

  -- The run around one of its values.
  split : ∀ (rs : List (Pos × Ev A)) xs w ys → values rs ≡ xs ++ w ∷ ys
        → Σ _ λ r₁ → Σ _ λ r₂ → Σ Pos λ k → rs ≡ r₁ ++ (k , out w) ∷ r₂ × values r₁ ≡ xs × values r₂ ≡ ys
  split [] xs w ys e = ⊥-elim (nonempty xs e)
  split ((k , out a) ∷ rs) [] w ys refl = [] , rs , k , refl , refl , refl
  split ((k , out a) ∷ rs) (x ∷ xs) w ys e with split rs xs w ys (∷-injectiveʳ e)
  ... | r₁ , r₂ , q , refl , e₁ , e₂ = (k , out a) ∷ r₁ , r₂ , q , refl , cong₂ _∷_ (∷-injectiveˡ e) e₁ , e₂
  split ((k , skip) ∷ rs) xs w ys e with split rs xs w ys e
  ... | r₁ , r₂ , q , refl , e₁ , e₂ = (k , skip) ∷ r₁ , r₂ , q , refl , e₁ , e₂
  split ((k , end) ∷ rs) xs w ys e with split rs xs w ys e
  ... | r₁ , r₂ , q , refl , e₁ , e₂ = (k , end) ∷ r₁ , r₂ , q , refl , e₁ , e₂
  split ((k , pin p) ∷ rs) xs w ys e with split rs xs w ys e
  ... | r₁ , r₂ , q , refl , e₁ , e₂ = (k , pin p) ∷ r₁ , r₂ , q , refl , e₁ , e₂

  module _ {t : Pos → Ev A → Set} where

    -- What a run meets before a row lies before it.
    run-before : ∀ {c} r₁ {k e r₂ q e′} → Run t c (r₁ ++ (k , e) ∷ r₂) → (q , e′) ∈ r₁ → q ≺ k
    run-before ((q , _) ∷ r₁) {k} (_ ∷ run) (here refl) = run-after run (∈-++⁺ʳ r₁ (here refl))
    run-before (_ ∷ r₁)           (_ ∷ run) (there h)   = run-before r₁ run h

    -- What a run meets after a row lies after it.
    run-past : ∀ {c} r₁ {k e r₂ q e′} → Run t c (r₁ ++ (k , e) ∷ r₂) → (q , e′) ∈ r₂ → k ≺ q
    run-past r₁ run h with run-tail r₁ run
    ... | _ ∷ rest = run-after rest h

    -- A row met before `k` was met before it.
    locate : ∀ {c} r₁ {k e r₂ q e′} → Run t c (r₁ ++ (k , e) ∷ r₂) → (q , e′) ∈ (r₁ ++ (k , e) ∷ r₂) → q ≺ k → (q , e′) ∈ r₁
    locate r₁ {k} {q = q} run h qk with ∈-++⁻ r₁ h
    ... | inj₁ h₁         = h₁
    ... | inj₂ (here refl) = ⊥-elim (≺-irrefl {k} qk)
    ... | inj₂ (there h₂)  = ⊥-elim (≺-absurd {q} {k} qk (run-past r₁ run h₂))

------------------------------------------------------------------------
-- The positions of an elaborated program's emits

-- A root's name lies in its instant.
name-instant : ∀ k → instantOf (nameOf k) ≡ instantOf k
name-instant (frame ∙ _)                = refl
name-instant (cascade t e last ∙ _)     = refl
name-instant (cascade t e (ix _) ∙ _)   = refl
name-instant (cascade t e (sub _) ∙ _)  = refl

-- THE INSTANT STRUCTURE, read off the top's rows (`Top`): the subscribe
-- mark sits in the frame, at most once, before every row of a later
-- instant but the completion, and every value precedes the completion.
module _ {A} (o : SObs [] A) (fin : FiniteInstants (plain o)) where
  open Top (core-of o) (core-few o fin) (core-wrap o fin) (core-begin o fin) using (sub-at; sub-or-done; before-done; frame-m₁; begin-late; end-done; module B)

  sub-frame : ∀ {k n} → elaborated o k (out (instEmit (mark Marks.subscribed) n)) → instantOf k ≡ frame
  sub-frame y = cong instantOf (sub-at y)

  sub-one : ∀ {k k′ m m′} → elaborated o k (out (instEmit (mark Marks.subscribed) m))
          → elaborated o k′ (out (instEmit (mark Marks.subscribed) m′)) → k ≡ k′
  sub-one y y′ = trans (sub-at y) (sym (sub-at y′))

  sub-async : ∀ {ks m k a j} → elaborated o ks (out (instEmit (mark Marks.subscribed) m))
            → elaborated o k (out (instEmit (value a) j)) → ks ≺ k → Async k
  sub-async {k = k} y v lt fr = ≺-absurd {k} {B.m₁} (frame-m₁ v (λ ()) fr) (subst (_≺ k) (sub-at y) lt)

  done-last : ∀ {kv a n kc m} → elaborated o kv (out (instEmit (value a) n))
            → elaborated o kc (out (instEmit (mark Marks.completed) m)) → kv ≺ kc
  done-last v c = before-done v (λ ()) c

  sub-before : ∀ {k x} → elaborated o k (out x) → (∀ {m} → x ≢ instEmit (mark Marks.completed) m) → Async k
             → Σ Pos λ ks → Σ Pos λ m → elaborated o ks (out (instEmit (mark Marks.subscribed) m)) × ks ≺ k
  sub-before {k} {x} y nd as = at (sub-or-done mk (enter-few (⟦ elaborate (plain o) ⟧ []ᴬ) root {k} {out x} y tt))
    where
      mk : B.m₁ ≺ k
      mk = frame-first {B.m₁} {k} refl as

      at : (Σ Pos λ n → elaborated o B.m₁ (out (instEmit (mark Marks.subscribed) n)))
           ⊎ (Σ Pos λ c → Σ Pos λ n → elaborated o c (out (instEmit (mark Marks.completed) n)) × c ≺ B.m₁)
         → Σ Pos λ ks → Σ Pos λ m → elaborated o ks (out (instEmit (mark Marks.subscribed) m)) × ks ≺ k
      at (inj₁ (n , z))          = B.m₁ , n , z , mk
      at (inj₂ (c , n , z , cm)) = ⊥-elim (≺-absurd {B.m₁} {k} mk (≺-trans {k} {c} {B.m₁} (before-done y nd z) cm))

  sub-first : ∀ {k n} → elaborated o k (out (instEmit (mark Marks.begin) n))
            → Σ Pos λ ks → Σ Pos λ m → elaborated o ks (out (instEmit (mark Marks.subscribed) m)) × ks ≺ k
  sub-first y = sub-before y (λ ()) (begin-late y)

  -- The completion precedes the end.
  done-before-end : ∀ {k} → elaborated o k end → Σ Pos λ c → Σ Pos λ n → elaborated o c (out (instEmit (mark Marks.completed) n)) × c ≺ k
  done-before-end = end-done

  -- A FRAME A READER LEAVES IS CLOSED past its values, by the subscribe
  -- mark or the completion.
  -- The later row is needed: a `defer` looping in its own subscribe sends
  -- frame values with no end, and no mark after them.
  frame-closes : ∀ {q a j b} → elaborated o q (out (instEmit (value a) j)) → instantOf q ≡ frame → Async b → Few (elaborated o) b
               → Σ Pos λ s → Σ Marks.Mark λ m → Σ Pos λ n → elaborated o s (out (instEmit (mark m) n))
                 × (m ≡ Marks.subscribed ⊎ m ≡ Marks.completed) × q ≺ s × instantOf s ≡ frame
  frame-closes {b = b} v fr as F with sub-or-done (frame-first {B.m₁} {b} refl as) F
  ... | inj₁ (n , z)          = B.m₁ , _ , n , z , inj₁ refl , frame-m₁ v (λ ()) fr , refl
  ... | inj₂ (c , n , z , cm) = c , _ , n , z , inj₂ refl , before-done v (λ ()) z , frame-below {c} {B.m₁} cm refl

-- Every emit met is stamped with the last begin before it.
stamp-at : ∀ {A} (o : SObs [] A) {k x} → elaborated o k (out x)
         → Σ _ λ rs → Met (elaborated o) (rs ++ [ (k , out x) ]) × NameOk (lastBegin root (values rs)) x
stamp-at o {k} {x} xk = at (reach-row o xk tt)
  where
    at : (Σ _ λ rs → Met (elaborated o) (rs ++ [ (k , out x) ]))
       → Σ _ λ rs → Met (elaborated o) (rs ++ [ (k , out x) ]) × NameOk (lastBegin root (values rs)) x
    at (rs , m) = rs , m , stamps-at root (values rs) (subst (Stamps root) (values-++ rs [ (k , out x) ]) (stamps-of o m))

-- Before a frame row every begin is the frame's: the last names the root.
frame-prefix : ∀ {A} (o : SObs [] A) (fin : FiniteInstants (plain o)) {k e} rs → Met (elaborated o) (rs ++ [ (k , e) ]) → instantOf k ≡ frame
             → lastBegin root (values rs) ≡ root
frame-prefix o fin {k} rs m fr with lb-view root (values rs)
... | inj₁ e = e
... | inj₂ h with Split.val-in rs h
...   | kb , mem = trans (Held.named (held o fin) (proj₁ (run-row m (∈-++⁺ˡ mem))))
                         (cong (λ i → nm (i ∙ [])) (frame-below {kb} {k} (Split.run-before rs m mem) fr))

-- An exempt row lies in the frame.
exempt-frame : ∀ {k} → Ex (root ∷ []) k → instantOf k ≡ frame
exempt-frame (here (_ , e)) = cong instantOf e
exempt-frame (there ())

-- A carried emit carries what it is stamped with.
carried-ok : ∀ {A : Set} {a} {x : IE A} → Carried (out x) → NameOk a x → InstEmit.instant x ≡ a
carried-ok c-value e = e
carried-ok c-stop  e = e
carried-ok c-over  e = e
carried-ok c-done  e = e

-- A carried emit is named for its row's instant: the frame's by its
-- begins, any other by the route the count holds open.
carried-name : ∀ {A} (o : SObs [] A) (fin : FiniteInstants (plain o)) {k x} → elaborated o k (out x) → Carried (out x) → InstEmit.instant x ≡ nameOf k
carried-name o fin {k} {x} xk c = at (stamp-at o xk) (instantOf k ≟ⁱ frame)
  where
    at : (Σ _ λ rs → Met (elaborated o) (rs ++ [ (k , out x) ]) × NameOk (lastBegin root (values rs)) x)
       → Dec (instantOf k ≡ frame) → InstEmit.instant x ≡ nameOf k
    at (rs , m , ok) (yes fr) = trans (carried-ok c ok) (trans (frame-prefix o fin rs m fr) (sym (cong (λ i → nm (i ∙ [])) fr)))
    at (rs , m , ok) (no nf)  =
      trans (carried-ok c ok) (trans (count-name r₀ (values rs)) (cong proj₁ (proj₂ (Held.covered (held o fin) m rs [] refl c (λ ex → nf (exempt-frame ex))))))

carried-named : ∀ {A} (o : SObs [] A) (fin : FiniteInstants (plain o)) {k x} → elaborated o k (out x) → Carried (out x) → instantOf (InstEmit.instant x) ≡ instantOf k
carried-named o fin {k} xk c = trans (cong instantOf (carried-name o fin xk c)) (name-instant k)

-- The subscribe mark is the frame's, named for the root.
sub-named : ∀ {A} (o : SObs [] A) (fin : FiniteInstants (plain o)) {k n} → elaborated o k (out (instEmit (mark Marks.subscribed) n)) → instantOf n ≡ instantOf k
sub-named {A} o fin {k} {n} xk = at (stamp-at o xk)
  where
    at : (Σ _ λ rs → Met (elaborated o) (rs ++ [ (k , out (instEmit (mark Marks.subscribed) n)) ])
                     × NameOk (lastBegin root (values rs)) (instEmit {A = A} (mark Marks.subscribed) n))
       → instantOf n ≡ instantOf k
    at (rs , m , ok) = trans (cong instantOf (trans ok (frame-prefix o fin rs m (sub-frame o fin xk)))) (sym (sub-frame o fin xk))

-- Every emit is named for its instant.
named : ∀ {A} (o : SObs [] A) (fin : FiniteInstants (plain o)) {k x} → elaborated o k (out x) → instantOf (InstEmit.instant x) ≡ instantOf k
named o fin {x = instEmit (value _) _} xk = carried-named o fin xk c-value
named o fin {k} {instEmit (mark m) n} xk with Held.routing (held o fin) xk
... | r-begin      = trans (cong instantOf (Held.named (held o fin) xk)) (name-instant k)
... | r-stop       = carried-named o fin xk c-stop
... | r-over       = carried-named o fin xk c-over
... | r-subscribed = sub-named o fin xk
... | r-completed  = carried-named o fin xk c-done

-- The begins of one instant name it alike: each is named for its root.
one-name : ∀ {A} (o : SObs [] A) (fin : FiniteInstants (plain o)) {k k′ n n′} → elaborated o k (out (instEmit (mark Marks.begin) n))
         → elaborated o k′ (out (instEmit (mark Marks.begin) n′)) → instantOf k ≡ instantOf k′ → n ≡ n′
one-name o fin xk xk′ same = trans (Held.named (held o fin) xk) (trans (cong (λ i → nm (i ∙ [])) same) (sym (Held.named (held o fin) xk′)))

-- An instant's values precede its overs: the value lies before where
-- the over is sent from, the over at or under it.
over-last : ∀ {A} (o : SObs [] A) (fin : FiniteInstants (plain o)) {kv a n ko m} → elaborated o kv (out (instEmit (value a) n))
          → elaborated o ko (out (instEmit (mark Marks.over) m)) → instantOf kv ≡ instantOf ko → kv ≺ ko
over-last o fin {kv} xv xo eq =
  ≺-≼-≺ {kv} (subst (λ I → kv ≺ opos I) em (proj₁ (Held.early (held o fin) xv (subst Valued (sym em) (proj₁ lt))))) (⊑-≼ (proj₂ lt))
  where
    em = cong (_∙ []) eq
    lt = Held.late (held o fin) xo

------------------------------------------------------------------------
-- The protocol, one mark at a time

module Leaves {A : Set} (o : SObs [] A) (fin : FiniteInstants (plain o)) {rx} (mx : Met (elaborated o) rx) where
  open Split {IE A}

  X = elaborated o
  fu = at-func (elaborate (plain o))

  -- The run around the emit `w`, past `xs`, before `ys`.
  record Around (xs : List (IE A)) (w : IE A) (ys : List (IE A)) : Set where
    field
      r₁ r₂ : List (Pos × Ev (IE A))
      k     : Pos
      run   : Run X nothing (r₁ ++ (k , out w) ∷ r₂)
      vs₁   : values r₁ ≡ xs
      vs₂   : values r₂ ≡ ys

    row : X k (out w)
    row = proj₁ (run-row run (∈-++⁺ʳ r₁ (here refl)))

    -- A value next lies past `k`, at a row of its own.
    next : ∀ {a j} → instEmit (value a) j ∈ ys → Σ Pos λ q → X q (out (instEmit (value a) j)) × k ≺ q
    next h with val-in r₂ (subst (λ zs → _ ∈ zs) (sym vs₂) h)
    ... | q , m = q , proj₁ (run-row run (∈-++⁺ʳ r₁ (there m))) , run-past r₁ run m

    -- An emit past `xs`, at a row before `k`.
    prev : ∀ {x} → x ∈ xs → Σ Pos λ q → X q (out x) × q ≺ k
    prev h with val-in r₁ (subst (λ zs → _ ∈ zs) (sym vs₁) h)
    ... | q , m = q , proj₁ (run-row run (∈-++⁺ˡ m)) , run-before r₁ run m

    -- A visible row before `k` was met past `xs`.
    met : ∀ {q x} → X q (out x) → q ≺ k → x ∈ xs
    met {q} {x} y qk = subst (λ zs → x ∈ zs) vs₁
      (in-val r₁ (locate r₁ run (run-has fu run y tt tt (λ kq → ≺-absurd {q} {k} qk kq) (∈-++⁺ʳ r₁ (here refl))) qk))

  around : ∀ xs w ys → values rx ≡ xs ++ w ∷ ys → Around xs w ys
  around xs w ys e with split rx xs w ys e
  ... | r₁ , r₂ , k , eq , e₁ , e₂ = record { r₁ = r₁ ; r₂ = r₂ ; k = k ; run = subst (Run X nothing) eq mx ; vs₁ = e₁ ; vs₂ = e₂ }

  -- An async value is named for no frame.
  async-name : ∀ {q a j} → X q (out (instEmit (value a) j)) → Async q → j ≢ root
  async-name y as refl = as (sym (named o fin y))

  -- Past the subscribe mark, a value is named for no frame.
  past-sub : ∀ xs {w ys} → (h : Around xs w ys) → seenSub xs ≡ true → ∀ {a j} → instEmit (value a) j ∈ ys → j ≢ root
  past-sub xs h s v with seen-sub false xs s
  ... | inj₁ ()
  ... | inj₂ (m , hm) with Around.prev h hm | Around.next h v
  ...   | ks , yk , ksk | q , y , kq = async-name y (sub-async o fin yk y (≺-trans {ks} {Around.k h} {q} ksk kq))

  -- Begins only past the subscribe burst.
  begin-late : ∀ xs n ys → values rx ≡ xs ++ instEmit (mark Marks.begin) n ∷ ys → seenSub xs ≡ true
  begin-late xs n ys e with around xs _ ys e
  ... | h with sub-first o fin (Around.row h)
  ...   | ks , m , y , kk = sub-seen false xs (Around.met h y kk)

  -- The subscribe burst ends once.
  sub-once : ∀ xs n ys → values rx ≡ xs ++ instEmit (mark Marks.subscribed) n ∷ ys → seenSub xs ≡ false
  sub-once xs n ys e with around xs _ ys e
  ... | h with seenSub xs in s
  ...   | false = refl
  ...   | true with seen-sub false xs s
  ...     | inj₁ ()
  ...     | inj₂ (m , hm) with Around.prev h hm
  ...       | q , y , qk with sub-one o fin y (Around.row h)
  ...         | refl = ⊥-elim (≺-irrefl {q} qk)

  -- Past the subscribe mark, the next value is of no frame.
  sub-fresh : ∀ xs n ys → values rx ≡ xs ++ instEmit (mark Marks.subscribed) n ∷ ys → Fresh root (stamped ys)
  sub-fresh xs n ys e with around xs _ ys e
  ... | h = fresh-all root ys λ v eq → case v eq
    where
      case : ∀ {a j} → instEmit (value a) j ∈ ys → root ≡ j → ⊥
      case v refl with Around.next h v
      ... | q , y , kq = async-name y (sub-async o fin (Around.row h) y kq) refl

  -- A value past `k` is of an instant other than one met before `k`.
  apart : ∀ {ka k q} → ka ≺ k → k ≺ q → instantOf q ≡ instantOf ka → (instantOf k ≡ instantOf ka → ⊥) → ⊥
  apart {ka} {k} {q} ak kq e ne = ne (between {ka} {k} {q} (from≺ ka k ak) (from≺ k q kq) (sym e))

  -- Past a begin of a new name, the next value is of another instant.
  begin-fresh : ∀ xs n ys → values rx ≡ xs ++ instEmit (mark Marks.begin) n ∷ ys → n ≢ lastBegin root xs → Fresh (lastBegin root xs) (stamped ys)
  begin-fresh xs n ys e ne with around xs _ ys e
  ... | h = fresh-all (lastBegin root xs) ys λ v eq → case v eq
    where
      kb = Around.k h
      case : ∀ {a j} → instEmit (value a) j ∈ ys → lastBegin root xs ≡ j → ⊥
      case {a} {j} v eq with Around.next h v | lb-view root xs
      ... | q , y , kq | inj₁ e₀ =
        past-sub xs h (begin-late xs n ys e) v (trans (sym eq) e₀)
      ... | q , y , kq | inj₂ hb with Around.prev h hb
      ...   | ka , yb , ak =
        apart {ka} {kb} {q} ak kq (trans (sym (named o fin y)) (trans (cong instantOf (sym eq)) (named o fin yb)))
          (λ eb → ne (one-name o fin (Around.row h) yb eb))

  -- Past an over, the next value is of another instant.
  over-fresh : ∀ xs n ys → values rx ≡ xs ++ instEmit (mark Marks.over) n ∷ ys → seenSub xs ≡ true → Fresh (lastBegin root xs) (stamped ys)
  over-fresh xs n ys e s with around xs _ ys e
  ... | h = fresh-all (lastBegin root xs) ys λ v eq → case v eq
    where
      ko = Around.k h
      case : ∀ {a j} → instEmit (value a) j ∈ ys → lastBegin root xs ≡ j → ⊥
      case {a} {j} v eq with Around.next h v | lb-view root xs
      ... | q , y , kq | inj₁ e₀ = past-sub xs h s v (trans (sym eq) e₀)
      ... | q , y , kq | inj₂ hb with Around.prev h hb
      ...   | ka , yb , ak =
        let eA = trans (sym (named o fin y)) (trans (cong instantOf (sym eq)) (named o fin yb)) in
        apart {ka} {ko} {q} ak kq eA (λ eo → ≺-absurd {ko} {q} kq (over-last o fin y (Around.row h) (trans eA (sym eo))))

  -- Nothing past the completion.
  completed-end : ∀ xs n ys → values rx ≡ xs ++ instEmit (mark Marks.completed) n ∷ ys → stamped ys ≡ []
  completed-end xs n ys e with around xs _ ys e
  ... | h = none-stamped ys λ v → case v
    where
      case : ∀ {a j} → instEmit (value a) j ∈ ys → ⊥
      case v with Around.next h v
      ... | q , y , kq = ≺-absurd {Around.k h} {q} kq (done-last o fin y (Around.row h))
