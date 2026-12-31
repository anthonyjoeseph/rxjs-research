{-# OPTIONS --safe --guardedness #-}

-- A SHARED RUN'S READER, ELABORATED (`joined-view`): a merge of one `begin`
-- and the reader.  The reader's rows are the merge's where they are, and
-- whatever else the merge shows is hidden, in its subscription's instant.
--
-- A RUN ALREADY OVER is the one exception.  Its reader is an end alone, at
-- once, before the merge's outer has ended; so the merge ends at its
-- outer's end instead (`Over`).
module simultaneous.JoinedRows where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻)
open import Data.List.Relation.Unary.All using (All; lookup)
open import Data.List.Relation.Unary.Any using (any?)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable using (map′)

open import Tree using (Obs; of; connected)
open import denotation.Position using (Pos; Label; ix; sub; last; _⊕_; _≟ᵖ_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Ev; Work; Rejoin; shown; heard; ended; late; out; skip; end; pin; EmissionSet; _≺_; _≼_; module Joining)
import denotation.EmissionSet as ES
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-≼-≺; ≼-≺-≺; ≼-refl; ≺→≼; ≺-ext)
open import denotation.Laws.Worlds using (_⊑_; InvAt; ⊑-trans; ⊕-injʳ)
import quickcheck.Tabled as Tb
open import simultaneous.Attribution using (One; Shown)
open import simultaneous.CutParts using (merge-tr→; merge-tr←)
open import simultaneous.Horizon using (Tag; held; past-sub; module Cuts)
open import simultaneous.HorizonJoin using (module MergeJ; module JoinBd)
open import simultaneous.HorizonTree using (Cut)
open import simultaneous.HotRows using (cd-tr)
open import simultaneous.InstEmit using (begin; valuesOf)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.ListTR using (of1; Of1; of2; Of2; o₀; o₁; oₑ)
open import simultaneous.Readings using (instantOf)
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.TableCorr using (keys; in-keys)
open import simultaneous.TableDen using (DenOf; Admits; admits-step; dbd; dfree; dlead; dsettles; inside-at; tab-at; tab-func)
open import simultaneous.TableKit using (TR; Rows)
open import simultaneous.TablePos using (TabE; _⊕ˡ_; inst-ˡ; ⊑-⊕ˡ; ≺-ˡ)
open import simultaneous.TableLayers using (tbd)
open import simultaneous.TableRows using (part-≺)

open Elaborate {C = Timeline} ending using (IE; joined)

-- What a listed table holds at a position, if anything.
key? : ∀ {X : Set} (m : Maybe (Tb.Listed X)) k → Dec (Σ (Ev X) (TR m k))
key? nothing  k = no λ { (_ , _ , () , _) }
key? (just L) k = map′ (λ i → let ((_ , e) , r , q) = ∈-map⁻ proj₁ i in e , L , refl , subst (λ x → (x , e) ∈ _) (sym q) r) (λ (_ , r) → in-keys {m = just L} r) (any? (k ≟ᵖ_) (keys (just L)))

module JoinedRows {Δ A} n (j : IE A ∈ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N)) (D* : DenOf ρ*) (p* : Pos) (ad* : Admits D* p*) where

  -- The reader's subscription, and the listings of the two.
  q : Pos
  q = p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]

  adq : Admits D* q
  adq = admits-step D* (admits-step D* ad*)

  RawQ JQ : ℕ → Maybe (Tb.Listed (IE A))
  RawQ = TabE n (connected j) ρ* q
  JQ   = TabE n (joined j) ρ* p*

  jbd : ℕ → Pos → Tag → Set
  jbd = tbd n (joined j) uρ* D* p*

  private
    H : ℕ → EmissionSet (IE A)
    H N = Rows (lookup (ρ* N) j)

    rd : ∀ {N y e} → TR (RawQ N) y e → Rejoin q (H N) y e
    rd {N} = Equivalence.to (cd-tr (3 + N) n j (uρ* N) q)

    -- Below a position under the merge, and not under it: past all of it.
    past-all : ∀ zs {z} → ¬ p* ⊑ z → p* ≼ z → (p* ⊕ˡ zs) ≺ z
    past-all zs {z} np le = past-sub {p*} {p* ⊕ˡ zs} {z} (⊑-⊕ˡ p* zs) le np

    q-past : p* ≺ q
    q-past = ≺-ˡ p* (ix 1) (ix 1 ∷ [])

    free-row : ∀ {N h e} → H N h e → ¬ p* ⊑ h
    free-row r = dfree D* j r (inside-at D* (proj₂ ad*) j)

    sub-last : ∀ {h s x} → ¬ h ⊕ [ sub s ] ≡ x ⊕ [ last ]
    sub-last {h} {x = x} e with ⊕-injʳ h x e
    ... | ()

    -- A run's row the reader shows, past all of the merge's.
    sub-past : ∀ zs {N h e} → H N h e → q ≺ h → (p* ⊕ˡ zs) ≺ (h ⊕ [ sub q ])
    sub-past zs {N} {h} r lt = ≺-trans {p* ⊕ˡ zs} {h} {h ⊕ [ sub q ]} (past-all zs (free-row {N} r) (≺→≼ {p*} {h} (≺-trans {p*} {q} {h} q-past lt))) (≺-ext h [])

  -- A boundary, or the connect one waits on, lies on one side of all the
  -- merge subscribes.
  Aloof : Pos → Set
  Aloof z = ¬ p* ⊑ z

  bd-aloof : ∀ {N b g} → dbd D* j N b g → Aloof b
  bd-aloof bd = dlead D* j bd (inside-at D* (proj₂ ad*) j)

  held-aloof : ∀ {N b r} → dbd D* j N b (held r) → Aloof r
  held-aloof bd pr = bd-aloof bd (⊑-trans pr (Cuts.Settles.held-under (dsettles D* j) bd))

  aloof→ : ∀ {z} → Aloof z → (q ⊕ [ last ]) ≺ z → (p* ⊕ [ last ]) ≺ z
  aloof→ {z} al lt = past-all (last ∷ []) al (≺→≼ {p*} {z} (≺-trans {p*} {q ⊕ [ last ]} {z} (≺-ˡ p* (ix 1) (ix 1 ∷ last ∷ [])) lt))

  aloof← : ∀ {z} → Aloof z → (p* ⊕ [ last ]) ≺ z → (q ⊕ [ last ]) ≺ z
  aloof← {z} al lt = past-all (ix 1 ∷ ix 1 ∷ last ∷ []) al (≺→≼ {p*} {z} (≺-trans {p*} {p* ⊕ [ last ]} {z} (≺-ext p* []) lt))

  ----------------------------------------------------------------------
  -- THE RUN IS OVER as the reader comes

  Over : ℕ → Set
  Over N = Σ (Ev (IE A)) (TR (RawQ N) (q ⊕ [ last ]))

  over? : ∀ N → Dec (Over N)
  over? N = key? (RawQ N) (q ⊕ [ last ])

  no-pin : ∀ {N y r} → ¬ TR (RawQ N) y (pin r)
  no-pin x with rd x
  ... | shown _ () _

  raw-func : ∀ {N y e e′} → TR (RawQ N) y e → TR (RawQ N) y e′ → e ≡ e′
  raw-func {N} = tab-func n (connected j) uρ* D* adq {N}

  -- Nothing the reader shows follows its end.
  raw-live : ∀ {N y e c} → TR (RawQ N) y e → TR (RawQ N) c end → ¬ c ≺ y
  raw-live {N} y c lt with InvAt.quiet (tab-at n (connected j) uρ* D* adq N) c y lt
  ... | (_ , refl , _) = no-pin {N} y

  -- Then its end is all it shows.
  over-row : ∀ {N} → Over N → ∀ {y e} → TR (RawQ N) y e → y ≡ q ⊕ [ last ] × e ≡ end
  over-row {N} (e₀ , o) {y} x with raw-end o | rd x
    where
      raw-end : ∀ {e} → TR (RawQ N) (q ⊕ [ last ]) e → TR (RawQ N) (q ⊕ [ last ]) end
      raw-end z = go refl (rd z) z
        where
          go : ∀ {k e} → k ≡ q ⊕ [ last ] → Rejoin q (H N) k e → TR (RawQ N) (q ⊕ [ last ]) e → TR (RawQ N) (q ⊕ [ last ]) end
          go eq (shown {h} _ _ _) _ = ⊥-elim (sub-last {h} eq)
          go eq (heard {h} _ _)   _ = ⊥-elim (sub-last {h} eq)
          go eq (ended {h} _ _)   _ = ⊥-elim (sub-last {h} eq)
          go eq (late _ _)        z = z
  ... | en | late _ _        = refl , refl
  ... | en | shown {h} r _ lt = ⊥-elim (raw-live {N} x en (sub-past (ix 1 ∷ ix 1 ∷ last ∷ []) r lt))
  ... | en | heard {h} r lt = ⊥-elim (raw-live {N} x en (sub-past (ix 1 ∷ ix 1 ∷ last ∷ []) r lt))
  ... | en | ended {h} r lt = ⊥-elim (raw-live {N} x en (sub-past (ix 1 ∷ ix 1 ∷ last ∷ []) r lt))

  -- Otherwise every row is past all the merge shows of its own.
  open-past : ∀ {N} → ¬ Over N → ∀ {y e} → TR (RawQ N) y e → ∀ zs → (p* ⊕ˡ zs) ≺ y
  open-past {N} no′ {y} x zs = go refl (rd x)
    where
      go : ∀ {k e} → k ≡ y → Rejoin q (H N) k e → (p* ⊕ˡ zs) ≺ k
      go _    (shown r _ lt) = sub-past zs r lt
      go _    (heard r lt)   = sub-past zs r lt
      go _    (ended r lt)   = sub-past zs r lt
      go refl (late _ _)     = ⊥-elim (no′ (_ , x))

  ----------------------------------------------------------------------
  -- THE MERGE

  private
    Lane : Bool → Obs Timeline Δ (IE A)
    Lane b = if b then of (begin ∷ []) else connected j

    O : ℕ → EmissionSet Bool
    O = Cut n (of (true ∷ false ∷ [])) ρ* p*

    open Joining using (val; step; opin; oend; opass; lane; lend; lpass; hand; left; run; rend; rpass; rhand)

    Mg : ℕ → EmissionSet (IE A)
    Mg = MergeJ.Jc O (λ a s → Cut n (Lane a) ρ* s)

    j→ : ∀ {N y e} → TR (JQ N) y e → Mg N y e
    j→ {N} = merge-tr→ n Lane (of (true ∷ false ∷ [])) uρ* p* {N}

    j← : ∀ {N y e} → Mg N y e → TR (JQ N) y e
    j← {N} {y} {e} = merge-tr← n Lane (of (true ∷ false ∷ [])) uρ* p* {N} {y} {e}

    two : ∀ N {k e} → O N k e → Of2 p* true false k e
    two N = Equivalence.to (of2 (3 + N) n true false p*)

    mk2 : ∀ N {k e} → Of2 p* true false k e → O N k e
    mk2 N = Equivalence.from (of2 (3 + N) n true false p*)

    b : Pos
    b = p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]

    one : ∀ N {k e} → TR (TabE n (of (begin ∷ [])) ρ* b N) k e → Of1 b (begin {A}) k e
    one N = Equivalence.to (of1 (3 + N) n begin b)

    mk1 : ∀ N {k e} → Of1 b (begin {A}) k e → TR (TabE n (of (begin ∷ [])) ρ* b N) k e
    mk1 N = Equivalence.from (of1 (3 + N) n begin b)

    raw-after : ∀ {N y e} → TR (RawQ N) y e → q ≺ y
    raw-after {N} {y} x = go (rd x)
      where
        go : ∀ {k e} → Rejoin q (H N) k e → q ≺ k
        go (shown {h} _ _ lt) = ≺-trans {q} {h} {h ⊕ [ sub q ]} lt (≺-ext h [])
        go (heard {h} _ lt)   = ≺-trans {q} {h} {h ⊕ [ sub q ]} lt (≺-ext h [])
        go (ended {h} _ lt)   = ≺-trans {q} {h} {h ⊕ [ sub q ]} lt (≺-ext h [])
        go (late _ _)         = ≺-ext q []

    -- The begin's lane ends before the outer does.
    beg-last : (b ⊕ [ last ]) ≺ (p* ⊕ [ last ])
    beg-last = part-≺ p* {ix 0} {last} (ix 1 ∷ last ∷ []) [] refl

    q-last : (q ⊕ [ last ]) ≺ (p* ⊕ [ last ])
    q-last = part-≺ p* {ix 1} {last} (ix 1 ∷ last ∷ []) [] refl

    LaneEnd : ℕ → Pos → Set
    LaneEnd N k = ∀ {s a} → O N s (out a) → ⊤ → s ≺ k → ¬ ⊥ → ES.Ended (λ l e → Cut n (Lane a) ρ* (s ⊕ [ ix 1 ]) N l e × (s ⊕ [ ix 1 ]) ≺ l) k

    -- So every part has ended by an end of the reader's no earlier than
    -- the outer's.
    done : ∀ N {k c} → TR (RawQ N) c end → c ≼ k → (p* ⊕ [ last ]) ≼ k → ES.Ended (O N) k × LaneEnd N k
    done N {k} {c} y ck pk = (p* ⊕ [ last ] , mk2 N oₑ , pk) , λ x _ _ _ → lanes (two N x)
      where
        lanes : ∀ {s a} → Of2 p* true false s (out a) → ES.Ended (λ l e → Cut n (Lane a) ρ* (s ⊕ [ ix 1 ]) N l e × (s ⊕ [ ix 1 ]) ≺ l) k
        lanes o₁ = c , (y , raw-after {N} y) , ck
        lanes o₀ = b ⊕ [ last ] , (mk1 N oₑ , ≺-ext b []) , ≺→≼ {b ⊕ [ last ]} {k} (≺-≼-≺ {b ⊕ [ last ]} {p* ⊕ [ last ]} {k} beg-last pk)

    -- Nothing ends the merge before the reader has.
    needs : ∀ N {k} → (p* ⊕ [ ix 1 ]) ≺ k → LaneEnd N k → Σ Pos λ c → TR (RawQ N) c end × c ≼ k
    needs N pk d with d (mk2 N o₁) tt pk (λ ())
    ... | (c , (z , _) , le) = c , z , le

    -- A lane's row lies past its value's.
    lane-past : ∀ {N y e} → TR (RawQ N) y e → (p* ⊕ [ ix 1 ]) ≺ y
    lane-past {N} {y} x = ≺-trans {p* ⊕ [ ix 1 ]} {q} {y} (≺-ext (p* ⊕ [ ix 1 ]) []) (raw-after {N} x)

  Hid : Ev (IE A) → Set
  Hid e = ¬ Shown (One valuesOf) e

  -- The reader's rows, but an end that comes at once.
  raw-joined : ∀ {N} → ¬ Over N → ∀ {k e} → TR (RawQ N) k e → TR (JQ N) k e
  raw-joined {N} no′ {k} {out _} y = j← (lane (mk2 N o₁) tt (y , raw-after {N} y) (λ ()) tt)
  raw-joined {N} no′ {k} {skip}  y = j← (lane (mk2 N o₁) tt (y , raw-after {N} y) (λ ()) tt)
  raw-joined {N} no′ {k} {pin r} y = ⊥-elim (no-pin {N} y)
  raw-joined {N} no′ {k} {end}   y = j← (lend (mk2 N o₁) tt (y , raw-after {N} y) (λ ()) (λ ())
    (done N y (≼-refl {k}) (≺→≼ {p* ⊕ [ last ]} {k} (open-past no′ y (last ∷ [])))))

  -- Which the merge gives at its outer's.
  over-joined : ∀ {N} → Over N → TR (JQ N) (p* ⊕ [ last ]) end
  over-joined {N} o = j← (oend (mk2 N oₑ) (done N en (≺→≼ {q ⊕ [ last ]} {p* ⊕ [ last ]} q-last) (≼-refl {p* ⊕ [ last ]})))
    where
      en : TR (RawQ N) (q ⊕ [ last ]) end
      en = subst (TR (RawQ N) (q ⊕ [ last ])) (proj₂ (over-row o (proj₂ o))) (proj₂ o)

  -- THE MERGE'S ROWS: the reader's, or its end where the run was over; or
  -- hidden, where the merge was subscribed.
  joined-view : ∀ {N m e} → TR (JQ N) m e
              → (¬ Over N × TR (RawQ N) m e) ⊎ (Over N × m ≡ p* ⊕ [ last ] × e ≡ end) ⊎ (Hid e × instantOf m ≡ instantOf p*)
  joined-view {N} y = go (j→ y)
    where
      -- a row of the reader's that is no end at once
      own : ∀ {m e} → TR (RawQ N) m e → Work e ⊎ (p* ⊕ [ last ]) ≼ m → (¬ Over N × TR (RawQ N) m e)
      own {m} {e} l w = (λ o → at-once w (over-row o l)) , l
        where
          at-once : Work e ⊎ (p* ⊕ [ last ]) ≼ m → ¬ (m ≡ q ⊕ [ last ] × e ≡ end)
          at-once (inj₁ ()) (refl , refl)
          at-once (inj₂ le) (refl , refl) = ≺-irrefl {p* ⊕ [ last ]} (≼-≺-≺ {p* ⊕ [ last ]} {q ⊕ [ last ]} {p* ⊕ [ last ]} le q-last)

      go : ∀ {m e} → Mg N m e → (¬ Over N × TR (RawQ N) m e) ⊎ (Over N × m ≡ p* ⊕ [ last ] × e ≡ end) ⊎ (Hid e × instantOf m ≡ instantOf p*)
      go (val x) with two N x
      ... | o₀ = inj₂ (inj₂ ((λ ()) , inst-ˡ p* (ix 0 ∷ ix 0 ∷ [])))
      ... | o₁ = inj₂ (inj₂ ((λ ()) , inst-ˡ p* (ix 1 ∷ ix 0 ∷ [])))
      go (step x) with two N x
      ... | ()
      go (opin x) with two N x
      ... | ()
      go (oend x (_ , d)) with two N x
      ... | oₑ with over? N | needs N (part-≺ p* {ix 1} {last} [] [] refl) d
      ...   | yes o  | _            = inj₂ (inj₁ (o , refl , refl))
      ...   | no no′ | (c , z , le) = ⊥-elim (≺-irrefl {p* ⊕ [ last ]} (≺-≼-≺ {p* ⊕ [ last ]} {c} {p* ⊕ [ last ]} (open-past no′ z (last ∷ [])) le))
      go (opass x _) with two N x
      ... | oₑ = inj₂ (inj₂ ((λ ()) , inst-ˡ p* (last ∷ [])))
      go (lane x _ (l , _) _ w) with two N x
      ... | o₁ = inj₁ (own l (inj₁ w))
      ... | o₀ with one N l
      ...   | o₀ = inj₂ (inj₂ ((λ { (_ , ()) }) , inst-ˡ p* (ix 0 ∷ ix 1 ∷ ix 0 ∷ [])))
      go (lend x _ (l , _) _ _ ((_ , ox , le) , d)) with two N x
      ... | o₁ with two N ox
      ...   | oₑ = inj₁ (own l (inj₂ le))
      go (lend x _ (l , _) _ _ ((_ , ox , le) , d)) | o₀ with one N l | two N ox
      ...   | oₑ | oₑ = ⊥-elim (≺-irrefl {p* ⊕ [ last ]} (≼-≺-≺′ le))
        where
          open import denotation.Laws.Modulus using (≼-≺-≺)
          ≼-≺-≺′ : (p* ⊕ [ last ]) ≼ (b ⊕ [ last ]) → (p* ⊕ [ last ]) ≺ (p* ⊕ [ last ])
          ≼-≺-≺′ h = ≼-≺-≺ {p* ⊕ [ last ]} {b ⊕ [ last ]} {p* ⊕ [ last ]} h beg-last
      go (lpass {c = c} x _ (l , _) _ _ nd) with two N x
      ... | o₀ with one N l
      ...   | oₑ = inj₂ (inj₂ ((λ ()) , inst-ˡ p* (ix 0 ∷ ix 1 ∷ last ∷ [])))
      go (lpass {c = c} x _ (l , _) _ _ nd) | o₁ with over? N
      ...   | no no′ = ⊥-elim (nd (done N l (≼-refl {c}) (≺→≼ {p* ⊕ [ last ]} {c} (open-past no′ l (last ∷ [])))))
      ...   | yes o with over-row o l
      ...     | (refl , _) = inj₂ (inj₂ ((λ ()) , inst-ˡ p* (ix 1 ∷ ix 1 ∷ last ∷ [])))
      go (hand _ _ _ _ ())
      go (left x _ (l , _) _ _) with two N x
      ... | o₁ = ⊥-elim (no-pin {N} l)
      ... | o₀ with one N l
      ...   | ()
      go (run () _)
      go (rend () _ _)
      go (rpass () _ _)
      go (rhand () _)

  ----------------------------------------------------------------------
  -- WHERE THE MERGE HANGS: where the run does.

  joined-keeps : ∀ {N b g} → dbd D* j N b g → jbd N b g
  joined-keeps {N} {g = Tag.free}   y = JoinBd.laneB (mk2 N o₁) tt y (λ ())
  joined-keeps {N} {g = held _}     y = JoinBd.laneH (mk2 N o₁) tt y (λ ())

  joined-only : ∀ {N b g} → jbd N b g → dbd D* j N b g
  joined-only (JoinBd.outerB ())
  joined-only {N} (JoinBd.laneB x _ y _) with two N x
  ... | o₁ = y
  joined-only {N} (JoinBd.laneH x _ y _) with two N x
  ... | o₁ = y
