{-# OPTIONS --safe --guardedness #-}

-- EVERY KEY A TREE OWES, AND EVERY TAPE IT KEEPS, SATISFYING WHAT IS
-- ASKED OF EACH: `M` of a mark's key, an inbox's waiting entries counted,
-- `T` of a tape.  Unsubscribing only forgets marks; a feed adds entries.
module adequacy.Pushed.Owed where

open import Data.Bool using (true; false)
open import Data.List using (List; []; _∷_; [_]; _ʳ++_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (there)
open import Data.List.Relation.Unary.All using (All; universal) renaming ([] to []ᴬ; _∷_ to _∷ᴬ_)
open import Data.List.Relation.Unary.All.Properties using () renaming (++⁻ˡ to all-++ˡ; ++⁻ʳ to all-++ʳ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import denotation.Position using (Pos; ix; last; _<ᵖ_; _⊕_) renaming (sub to sub′)
open import operation.Key using (Key; at; after)
open import operation.driver.Pure using (module Machine; Tape)
open import denotation.Events using (Timeline)
open import operation.Places Timeline Tape using (Place; places; placesL)
open Machine using (St; Ctx; CS; Att; attached; attAt; Owe; free; cpAt; cutAt; overAt; Ev; nx; cp; plug; unsub; cut; killAll; unsubIf; off; offL; offIf;
                    inbox; queued; feed; feedL; same?; ended; Conf; ⟨_,_,_,_⟩;
                    pend; coldS; ofS; doneS; mapS; scanS; cutS; lnS; takeS; flatS; connS; joinS;
                    top; inMap; inScan; inCut; inLn; inTake; inOuter; inLanes; inSrc; inBody)
open import adequacy.Apart.Region using (Rg; bk)
open import adequacy.Apart.Items using (items; itemsL; ibI; attI; oweI; csI)

------------------------------------------------------------------------
-- The predicate

module _ (M : Key → Set) (T : ∀ {A} → Tape A → Set) where
  ofO : ∀ {A : Set} → ℕ → Pos → List A → Set
  ofO i p []      = M (at (p ⊕ [ last ]))
  ofO i p (_ ∷ _) = M (at (p ⊕ [ ix i ]))

  attO : Att → Set
  attO attached  = ⊤
  attO (attAt p) = M (after p)

  oweO : Owe → Set
  oweO free       = ⊤
  oweO (cpAt p)   = M (at (p ⊕ [ last ]))
  oweO (cutAt p)  = M (after p)
  oweO (overAt p) = ⊤

  mayO : (Pos → Key) → Maybe Pos → Set
  mayO f (just p) = M (f p)
  mayO f nothing  = ⊤

  bodyK : Pos → Key
  bodyK p = at (p ⊕ [ ix 1 ])

  csO : ∀ {Γ X} → CS Γ X → Set
  csO k = mayO bodyK (CS.bodyAt k) × mayO after (CS.attSrc k) × mayO after (CS.owedAt k)

  ibO : ∀ {A} → List (Pos × Ev A) → Set
  ibO []             = ⊤
  ibO ((q , _) ∷ ib) = M (at q) × ibO ib

  mutual
    Owed : ∀ {Γ A} → St Γ A → Set
    Owed (pend o q)              = ⊤
    Owed (coldS b l)             = T l
    Owed (ofS i p xs)            = ofO i p xs
    Owed doneS                   = ⊤
    Owed (mapS f s)              = Owed s
    Owed (scanS f z s)           = Owed s
    Owed (cutS l a s)            = attO a × Owed s
    Owed (lnS b s)               = Owed s
    Owed (takeS i q w s)         = oweO w × Owed s
    Owed (flatS op f ω d n q o ls) = Owed o × OwedL ls
    Owed (connS k o b)           = csO k × Owed o × Owed b
    Owed (joinS j g x ib)        = ibO ib

    OwedL : ∀ {Γ A} → List (St Γ A) → Set
    OwedL []       = ⊤
    OwedL (s ∷ ls) = Owed s × OwedL ls

  OwedC : ∀ {R Γ A} → Ctx R Γ A → Set
  OwedC top                               = ⊤
  OwedC (inMap f c)                       = OwedC c
  OwedC (inScan f z c)                    = OwedC c
  OwedC (inCut l a c)                     = attO a × OwedC c
  OwedC (inLn b c)                        = OwedC c
  OwedC (inTake i q w c)                  = oweO w × OwedC c
  OwedC (inOuter op f ω d n q ls c)         = OwedL ls × OwedC c
  OwedC (inLanes op f ω d n q o pre post c) = Owed o × OwedL pre × OwedL post × OwedC c
  OwedC (inSrc k b c)                     = csO k × Owed b × OwedC c
  OwedC (inBody k o c)                    = csO k × Owed o × OwedC c

  OwedK : ∀ {R} → Conf R → Set
  OwedK ⟨ c , s , m , p ⟩ = OwedC c × Owed s

  ----------------------------------------------------------------------
  -- Around a hole

  owed-ʳ++ : ∀ {Γ A} (pre : List (St Γ A)) {post} → OwedL pre → OwedL post → OwedL (pre ʳ++ post)
  owed-ʳ++ []        _        hp = hp
  owed-ʳ++ (s ∷ pre) (h , hs) hp = owed-ʳ++ pre hs (h , hp)

  owed-ʳ++⁻ : ∀ {Γ A} (pre : List (St Γ A)) {post} → OwedL (pre ʳ++ post) → OwedL pre × OwedL post
  owed-ʳ++⁻ []        h = tt , h
  owed-ʳ++⁻ (s ∷ pre) h with owed-ʳ++⁻ pre h
  ... | hs , (h₁ , hp) = (h₁ , hs) , hp

  owed-plug : ∀ {R Γ A} (c : Ctx R Γ A) {s} → OwedC c → Owed s → Owed (plug c s)
  owed-plug top                               hc                    hs = hs
  owed-plug (inMap f c)                       hc                    hs = owed-plug c hc hs
  owed-plug (inScan f z c)                    hc                    hs = owed-plug c hc hs
  owed-plug (inCut l a c)                     (ha , hc)             hs = owed-plug c hc (ha , hs)
  owed-plug (inLn b c)                        hc                    hs = owed-plug c hc hs
  owed-plug (inTake i p w c)                  (hw , hc)             hs = owed-plug c hc (hw , hs)
  owed-plug (inOuter op f ω d n q ls c)         (hl , hc)             hs = owed-plug c hc (hs , hl)
  owed-plug (inLanes op f ω d n q o pre post c) (ho , hpr , hpo , hc) hs = owed-plug c hc (ho , owed-ʳ++ pre hpr (hs , hpo))
  owed-plug (inSrc k b c)                     (hk , hb , hc)        hs = owed-plug c hc (hk , hs , hb)
  owed-plug (inBody k o c)                    (hk , ho , hc)        hs = owed-plug c hc (hk , ho , hs)

  owed-plug⁻ : ∀ {R Γ A} (c : Ctx R Γ A) {s} → Owed (plug c s) → OwedC c × Owed s
  owed-plug⁻ top                               h = tt , h
  owed-plug⁻ (inMap f c)                       h = owed-plug⁻ c h
  owed-plug⁻ (inScan f z c)                    h = owed-plug⁻ c h
  owed-plug⁻ (inCut l a c)                     h with owed-plug⁻ c h
  ... | hc , ha , hs = (ha , hc) , hs
  owed-plug⁻ (inLn b c)                        h = owed-plug⁻ c h
  owed-plug⁻ (inTake i p w c)                  h with owed-plug⁻ c h
  ... | hc , hw , hs = (hw , hc) , hs
  owed-plug⁻ (inOuter op f ω d n q ls c)         h with owed-plug⁻ c h
  ... | hc , hs , hl = (hl , hc) , hs
  owed-plug⁻ (inLanes op f ω d n q o pre post c) h with owed-plug⁻ c h
  ... | hc , ho , hl with owed-ʳ++⁻ pre hl
  ...   | hpr , hs , hpo = (ho , hpr , hpo , hc) , hs
  owed-plug⁻ (inSrc k b c)                     h with owed-plug⁻ c h
  ... | hc , hk , hs , hb = (hk , hb , hc) , hs
  owed-plug⁻ (inBody k o c)                    h with owed-plug⁻ c h
  ... | hc , hk , ho , hs = (hk , ho , hc) , hs

  ----------------------------------------------------------------------
  -- Unsubscribing forgets

  mutual
    owed-unsub : ∀ {Γ A} (s : St Γ A) → Owed s → Owed (proj₁ (unsub s))
    owed-unsub (coldS true l)          h              = h
    owed-unsub (coldS false l)         h              = h
    owed-unsub (mapS f s)              h              = owed-unsub s h
    owed-unsub (scanS f z s)           h              = owed-unsub s h
    owed-unsub (takeS i p w s)         (hw , hs)      = hw , owed-cut s hs
    owed-unsub (flatS op f ω d n q o ls) (ho , hl)    = owed-cut o ho , owed-killAll ls hl
    owed-unsub (connS k o b)           (hk , ho , hb) = hk , owed-unsubIf (CS.srcAtt k) o ho , owed-unsub b hb
    owed-unsub (joinS j g x ib)        _              = tt
    owed-unsub (pend o q)              h              = h
    owed-unsub (ofS i p xs)            h              = h
    owed-unsub doneS                   h              = h
    owed-unsub (cutS l a s)            h              = h
    owed-unsub (lnS b s)               h              = h

    owed-cut : ∀ {Γ A} (s : St Γ A) → Owed s → Owed (proj₁ (cut s))
    owed-cut (cutS l attached s)  (ha , hs) = ha , owed-unsub s hs
    owed-cut (cutS l (attAt p) s) (ha , hs) = ha , owed-off s hs
    owed-cut (pend o q)              h = h
    owed-cut (coldS b l)             h = h
    owed-cut (ofS i p xs)            h = h
    owed-cut doneS                   h = h
    owed-cut (mapS f s)              h = h
    owed-cut (scanS f z s)           h = h
    owed-cut (lnS b s)               h = h
    owed-cut (takeS i q w s)         h = h
    owed-cut (flatS op f ω d n q o ls) h = h
    owed-cut (connS k o b)           h = h
    owed-cut (joinS j g x ib)        h = h

    owed-killAll : ∀ {Γ B} (ls : List (St Γ B)) → OwedL ls → OwedL (proj₁ (killAll ls))
    owed-killAll []                          _        = tt
    owed-killAll (lnS true s ∷ ls)           (h , hs) = owed-cut s h , owed-killAll ls hs
    owed-killAll (lnS false s ∷ ls)          (h , hs) = h , owed-killAll ls hs
    owed-killAll (pend o q ∷ ls)             (h , hs) = h , owed-killAll ls hs
    owed-killAll (coldS b l ∷ ls)            (h , hs) = h , owed-killAll ls hs
    owed-killAll (ofS i p xs ∷ ls)           (h , hs) = h , owed-killAll ls hs
    owed-killAll (doneS ∷ ls)                (h , hs) = h , owed-killAll ls hs
    owed-killAll (mapS f s ∷ ls)             (h , hs) = h , owed-killAll ls hs
    owed-killAll (scanS f z s ∷ ls)          (h , hs) = h , owed-killAll ls hs
    owed-killAll (cutS l a s ∷ ls)           (h , hs) = h , owed-killAll ls hs
    owed-killAll (takeS i q w s ∷ ls)        (h , hs) = h , owed-killAll ls hs
    owed-killAll (flatS op f ω d n q o l ∷ ls) (h , hs) = h , owed-killAll ls hs
    owed-killAll (connS k o b ∷ ls)          (h , hs) = h , owed-killAll ls hs
    owed-killAll (joinS j g x ib ∷ ls)       (h , hs) = h , owed-killAll ls hs

    owed-unsubIf : ∀ {Γ A} b (s : St Γ A) → Owed s → Owed (proj₁ (unsubIf b s))
    owed-unsubIf true  s h = owed-unsub s h
    owed-unsubIf false s h = h

    owed-off : ∀ {Γ A} (s : St Γ A) → Owed s → Owed (off s)
    owed-off (mapS f s)              h              = owed-off s h
    owed-off (scanS f z s)           h              = owed-off s h
    owed-off (cutS l a s)            (ha , hs)      = ha , owed-off s hs
    owed-off (lnS b s)               h              = owed-off s h
    owed-off (takeS i p w s)         (hw , hs)      = hw , owed-off s hs
    owed-off (flatS op f ω d n q o ls) (ho , hl)    = owed-off o ho , owed-offL ls hl
    owed-off (connS k o b)           (hk , ho , hb) = hk , owed-offIf (CS.srcAtt k) o ho , owed-off b hb
    owed-off (joinS j g x ib)        _              = tt
    owed-off (pend o q)              h              = h
    owed-off (coldS b l)             h              = h
    owed-off (ofS i p xs)            h              = h
    owed-off doneS                   h              = h

    owed-offL : ∀ {Γ A} (ls : List (St Γ A)) → OwedL ls → OwedL (offL ls)
    owed-offL []       _        = tt
    owed-offL (s ∷ ls) (h , hs) = owed-off s h , owed-offL ls hs

    owed-offIf : ∀ {Γ A} b (s : St Γ A) → Owed s → Owed (offIf b s)
    owed-offIf true  s h = owed-off s h
    owed-offIf false s h = h

  owed-ended : ∀ {Γ B} (s : St Γ B) → Owed s → Owed (ended s)
  owed-ended (lnS b (cutS l a s))    h = h
  owed-ended (lnS b (pend o q))      h = h
  owed-ended (lnS b (coldS x l))     h = h
  owed-ended (lnS b (ofS i p xs))    h = h
  owed-ended (lnS b doneS)           h = h
  owed-ended (lnS b (mapS f s))      h = h
  owed-ended (lnS b (scanS f z s))   h = h
  owed-ended (lnS b (lnS x s))       h = h
  owed-ended (lnS b (takeS i q w s)) h = h
  owed-ended (lnS b (flatS op f ω d n q o ls)) h = h
  owed-ended (lnS b (connS k o x))   h = h
  owed-ended (lnS b (joinS j g x ib)) h = h
  owed-ended (pend o q)              h = h
  owed-ended (coldS b l)             h = h
  owed-ended (ofS i p xs)            h = h
  owed-ended doneS                   h = h
  owed-ended (mapS f s)              h = h
  owed-ended (scanS f z s)           h = h
  owed-ended (cutS l a s)            h = h
  owed-ended (takeS i q w s)         h = h
  owed-ended (flatS op f ω d n q o ls) h = h
  owed-ended (connS k o b)           h = h
  owed-ended (joinS j g x ib)        h = h

  ----------------------------------------------------------------------
  -- A feed at `p` adds its steps under it

  -- Every live joiner of a list of regions joined before `p`.
  Early : Pos → Rg → Set
  Early p (bk j) = j <ᵖ p ≡ true
  Early p _      = ⊤

  module _ (p : Pos) (new : ∀ j → M (at (p ⊕ [ sub′ j ]))) where
    private
      owed-inbox : ∀ {A} q (e : Ev A) ib → M (at q) → ibO ib → ibO (inbox (q , e) ib)
      owed-inbox q e []              h _        = h , tt
      owed-inbox q e ((r , e′) ∷ ib) h (hr , hs) with r <ᵖ q
      ... | true  = hr , owed-inbox q e ib h hs
      ... | false = h , hr , hs

      owed-queued : ∀ {A} j (e : Ev A) ib → j <ᵖ p ≡ true → ibO ib → ibO (queued j p e ib)
      owed-queued j (nx a) ib lt h rewrite lt = owed-inbox _ (nx a) ib (new j) h
      owed-queued j cp     ib lt h rewrite lt = owed-inbox _ cp ib (new j) h

    mutual
      owed-feed : ∀ {Γ X A} (i : X ∈ Γ) (e : Ev X) (s : St Γ A) → All (Early p) (items s) → Owed s → Owed (feed i p e s)
      owed-feed i e (joinS j true x ib) hj h with same? i x
      ... | just refl with all-++ʳ (ibI ib) hj
      ...   | lt ∷ᴬ []ᴬ = owed-queued j e ib lt h
      owed-feed i e (joinS j true x ib) hj h | nothing = h
      owed-feed i e (joinS j false x ib)    hj h         = h
      owed-feed i e (mapS f s)              hj h         = owed-feed i e s hj h
      owed-feed i e (scanS f z s)           hj h         = owed-feed i e s hj h
      owed-feed i e (cutS l a s)            hj (ha , hs) = ha , owed-feed i e s (all-++ʳ (attI a) hj) hs
      owed-feed i e (lnS b s)               hj h         = owed-feed i e s hj h
      owed-feed i e (takeS v q w s)         hj (hw , hs) = hw , owed-feed i e s (all-++ʳ (oweI w) hj) hs
      owed-feed i e (flatS op f ω d n q o ls) hj (ho , hl) = owed-feed i e o (all-++ˡ (items o) hj) ho , owed-feedL i e ls (all-++ʳ (items o) hj) hl
      owed-feed i e (connS k o b)           hj (hk , ho , hb) =
        hk , owed-feed i e o (all-++ˡ (items o) hs) ho , owed-feed (there i) e b (all-++ʳ (items o) hs) hb
        where hs = all-++ʳ (csI k) hj
      owed-feed i e (pend o q)              hj h         = h
      owed-feed i e (coldS b l)             hj h         = h
      owed-feed i e (ofS j q xs)            hj h         = h
      owed-feed i e doneS                   hj h         = h

      owed-feedL : ∀ {Γ X A} (i : X ∈ Γ) (e : Ev X) (ls : List (St Γ A)) → All (Early p) (itemsL ls) → OwedL ls → OwedL (feedL i p e ls)
      owed-feedL i e []       hj _        = tt
      owed-feedL i e (s ∷ ls) hj (h , hs) = owed-feed i e s (all-++ˡ (items s) hj) h , owed-feedL i e ls (all-++ʳ (items s) hj) hs

------------------------------------------------------------------------
-- Two facts of every key and tape give a third

module _ {M M′ M″ : Key → Set} {T T′ T″ : ∀ {A} → Tape A → Set}
         (m : ∀ {κ} → M κ → M′ κ → M″ κ) (t : ∀ {A} {l : Tape A} → T l → T′ l → T″ l) where
  private
    may : ∀ f mp → mayO M T f mp → mayO M′ T′ f mp → mayO M″ T″ f mp
    may f (just p) h h′ = m h h′
    may f nothing  _ _  = tt

    both-att : ∀ a → attO M T a → attO M′ T′ a → attO M″ T″ a
    both-att attached  _ _  = tt
    both-att (attAt p) h h′ = m h h′

    both-owe : ∀ w → oweO M T w → oweO M′ T′ w → oweO M″ T″ w
    both-owe free       _ _  = tt
    both-owe (cpAt p)   h h′ = m h h′
    both-owe (cutAt p)  h h′ = m h h′
    both-owe (overAt p) _ _  = tt

    both-cs : ∀ {Γ X} (k : CS Γ X) → csO M T k → csO M′ T′ k → csO M″ T″ k
    both-cs k (b , a , o) (b′ , a′ , o′) =
      may (bodyK M T) (CS.bodyAt k) b b′ , may after (CS.attSrc k) a a′ , may after (CS.owedAt k) o o′

    both-ib : ∀ {A} (ib : List (Pos × Ev A)) → ibO M T ib → ibO M′ T′ ib → ibO M″ T″ ib
    both-ib []       _        _          = tt
    both-ib (_ ∷ ib) (h , hs) (h′ , hs′) = m h h′ , both-ib ib hs hs′

  mutual
    both : ∀ {Γ A} (s : St Γ A) → Owed M T s → Owed M′ T′ s → Owed M″ T″ s
    both (pend o q)              _              _                 = tt
    both (coldS b l)             h              h′                = t h h′
    both (ofS i p [])            h              h′                = m h h′
    both (ofS i p (_ ∷ _))       h              h′                = m h h′
    both doneS                   _              _                 = tt
    both (mapS f s)              h              h′                = both s h h′
    both (scanS f z s)           h              h′                = both s h h′
    both (cutS l a s)            (a₁ , h)       (a₂ , h′)         = both-att a a₁ a₂ , both s h h′
    both (lnS b s)               h              h′                = both s h h′
    both (takeS i q w s)         (w₁ , h)       (w₂ , h′)         = both-owe w w₁ w₂ , both s h h′
    both (flatS op f ω d n q o ls) (h , hs)     (h′ , hs′)        = both o h h′ , bothL ls hs hs′
    both (connS k o b)           (c₁ , h , g)   (c₂ , h′ , g′)    = both-cs k c₁ c₂ , both o h h′ , both b g g′
    both (joinS j g x ib)        h              h′                = both-ib ib h h′

    bothL : ∀ {Γ A} (ls : List (St Γ A)) → OwedL M T ls → OwedL M′ T′ ls → OwedL M″ T″ ls
    bothL []       _        _          = tt
    bothL (s ∷ ls) (h , hs) (h′ , hs′) = both s h h′ , bothL ls hs hs′

-- Of the tapes alone: what holds of each where it is.
module _ {T : ∀ {A} → Tape A → Set} where
  private
    M = λ (_ : Key) → ⊤

    Holds : Place → Set
    Holds (_ , _ , l) = T l

    any-ib : ∀ {A} (ib : List (Pos × Ev A)) → ibO M T ib
    any-ib []       = tt
    any-ib (_ ∷ ib) = tt , any-ib ib

    any-may : ∀ f mp → mayO M T f mp
    any-may f (just _) = tt
    any-may f nothing  = tt

  mutual
    each-owed : ∀ {Γ A} π (s : St Γ A) → All Holds (places π s) → Owed M T s
    each-owed π (pend o q)                h         = tt
    each-owed π (coldS b l)               (h ∷ᴬ _)  = h
    each-owed π (ofS i p [])              h         = tt
    each-owed π (ofS i p (_ ∷ _))         h         = tt
    each-owed π doneS                     h         = tt
    each-owed π (mapS f s)                h         = each-owed _ s h
    each-owed π (scanS f z s)             h         = each-owed _ s h
    each-owed π (cutS l attached s)       h         = tt , each-owed _ s h
    each-owed π (cutS l (attAt p) s)      h         = tt , each-owed _ s h
    each-owed π (lnS b s)                 h         = each-owed _ s h
    each-owed π (takeS i q free s)        h         = tt , each-owed _ s h
    each-owed π (takeS i q (cpAt _) s)    h         = tt , each-owed _ s h
    each-owed π (takeS i q (cutAt _) s)   h         = tt , each-owed _ s h
    each-owed π (takeS i q (overAt _) s)  h         = tt , each-owed _ s h
    each-owed π (flatS op f ω d n q o ls) h         = each-owed _ o (all-++ˡ (places (π ++ [ 0 ]) o) h) , each-owedL π 1 ls (all-++ʳ (places (π ++ [ 0 ]) o) h)
    each-owed π (connS k o b)             h         =
      (any-may (bodyK M T) (CS.bodyAt k) , any-may after (CS.attSrc k) , any-may after (CS.owedAt k))
        , each-owed _ o (all-++ˡ (places (π ++ [ 0 ]) o) h) , each-owed _ b (all-++ʳ (places (π ++ [ 0 ]) o) h)
    each-owed π (joinS j g x ib)          h         = any-ib ib

    each-owedL : ∀ {Γ A} π i (ls : List (St Γ A)) → All Holds (placesL π i ls) → OwedL M T ls
    each-owedL π i []       h = tt
    each-owedL π i (s ∷ ls) h = each-owed _ s (all-++ˡ (places (π ++ [ i ]) s) h) , each-owedL π _ ls (all-++ʳ (places (π ++ [ i ]) s) h)

  -- Nothing asked.
  anything : (∀ {A} (l : Tape A) → T l) → ∀ {Γ A} (s : St Γ A) → Owed M T s
  anything t s = each-owed [] s (universal (λ (_ , _ , l) → t l) (places [] s))
