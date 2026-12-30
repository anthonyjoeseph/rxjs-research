{-# OPTIONS --safe --guardedness #-}

-- A ROW READ OFF A HOT ROW, IN ITS SCOPE: a reader's live row or put,
-- one label under its hot row on both sides (`ReadAt`), so ordered,
-- linked and among the lanes as the hot row and the subscription are.
-- Everything here is read off the subscription's own seat.
module simultaneous.HotReads where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; lookup)
open import Data.Bool using (T?)
open import Data.Bool.Properties using (T-≡)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤)
open import Function using (Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import denotation.EmissionSet using (EmissionSet; Unpinned; _≺_)
open import denotation.Events using (<ᵖ-part)
open import denotation.Laws.Modulus using (≺-absurd; ≺-ext; ≺-irrefl; ≺-trans; ≼-or-≻; ≼-split; ≼-≺-≺)
open import denotation.Laws.Worlds using (_⊑_; ⊑-inside; ⊑-snoc; ⊑-snoc⁺; inside-⊑; ⊑-refl; ⊑-≼; ⊕-cancelˡ)
open import denotation.Position using (Pos; Label; ix; sub; last; shut; cascade; inside; _⊕_)
import quickcheck.Tabled as Tb
open import simultaneous.HotOff using (Lone; OffHot; ReadAt; Shown; gone; itself; laned; within)
open import simultaneous.MadeOrd using (tw→)
open import simultaneous.PosDown using (Aside; as-ah; as-ext; as-sym; bh-btw; lane-dn; past-dn; tw-as; two-off)
open import simultaneous.Readings using (instantOf)
open import simultaneous.HorizonCorr using (Own)
open import simultaneous.TableDen using (Maps)
open import simultaneous.TableEnv using (EnvFrom; EnvTo; from-put; to-put)
open import simultaneous.TableKit using (Rows)
open import simultaneous.TableFair using (Abroad; Clears; Cue; Fair; Fresh; Good; Hid; Lanes; Live; PartsOf; Prior; Reads; Seated;
  abroad-dn; back; beyond; cued; clear; clears; clears-ext; clears-lead; held; leads; over;
  fair; fair-dn; fair-lanes; fair-ord; fair-rd; fair-read; fair-root; fair-to; free; hangs;
  hots; in-lane; lane-back; lane-same; lanes; lanes-ext; makers; mkAbroad; mkClears; mkLanes;
  puts; readers; roots; seat-as; seat-dn; seat-lanes; seated; there′; under; watch; wcut)
open import simultaneous.TablePos using (Linked; Order; Twin; _⊕ˡ_; ⊑-⊕ˡ; asPut; asRead; asRoot; asRow; inst-ˡ; lane-inj; lane-snoc;
  linked-l*; linked-r*; ord-down; twin-ext; twin-sym; ψ; ⊕ˡ-⊕; ⊕ˡ-++)
open import simultaneous.TakeCut using (inst-⊕)

------------------------------------------------------------------------
-- Two lanes under one row

InLane : Pos → Pos → Set
InLane h u = Σ Pos λ v → Σ (List Label) λ ys → u ≡ h ⊕ˡ (sub v ∷ ys)

lane? : ∀ h u → Dec (InLane h u)
lane? h u with T? (inside h u)
... | no ni = no λ (v , ys , e) → ni (⊑-inside (sub v ∷ ys , trans e (⊕ˡ-⊕ h (sub v ∷ ys))))
... | yes i with inside-⊑ h u i
...   | [] , refl         = no λ (v , ys , e) → nil (⊕-cancelˡ h [] (sub v ∷ ys) (trans e (⊕ˡ-⊕ h (sub v ∷ ys))))
  where
    nil : ∀ {v ys} → ¬ [] ≡ sub v ∷ ys
    nil ()
...   | sub v ∷ ys , refl = yes (v , ys , sym (⊕ˡ-⊕ h (sub v ∷ ys)))
...   | ix n ∷ ys , refl  = no λ (v , ys′ , e) → off (⊕-cancelˡ h (ix n ∷ ys) (sub v ∷ ys′) (trans e (⊕ˡ-⊕ h (sub v ∷ ys′))))
  where
    off : ∀ {v ys′} → ¬ ix n ∷ ys ≡ sub v ∷ ys′
    off ()
...   | last ∷ ys , refl  = no λ (v , ys′ , e) → off (⊕-cancelˡ h (last ∷ ys) (sub v ∷ ys′) (trans e (⊕ˡ-⊕ h (sub v ∷ ys′))))
  where
    off : ∀ {v ys′} → ¬ last ∷ ys ≡ sub v ∷ ys′
    off ()
...   | shut k r ∷ ys , refl = no λ (v , ys′ , e) → off (⊕-cancelˡ h (shut k r ∷ ys) (sub v ∷ ys′) (trans e (⊕ˡ-⊕ h (sub v ∷ ys′))))
  where
    off : ∀ {v ys′} → ¬ shut k r ∷ ys ≡ sub v ∷ ys′
    off ()

-- Two readers' lanes under one row are ordered as the readers are.
sub-lt : ∀ h {x q} → x ≺ q → (h ⊕ [ sub x ]) ≺ (h ⊕ [ sub q ])
sub-lt h lt = Equivalence.from T-≡ (<ᵖ-part h [] [] (Equivalence.to T-≡ lt))

sub-gt : ∀ h {x q} → (h ⊕ [ sub x ]) ≺ (h ⊕ [ sub q ]) → x ≺ q
sub-gt h {x} {q} lt with ≼-or-≻ q x
... | inj₂ h′ = h′
... | inj₁ le with ≼-split {q} {x} le
...   | inj₁ qx   = ⊥-elim (≺-absurd {h ⊕ [ sub x ]} {h ⊕ [ sub q ]} lt (sub-lt h qx))
...   | inj₂ refl = ⊥-elim (≺-irrefl {h ⊕ [ sub x ]} lt)

sub-twin : ∀ h h* {x x* q q*} ys ys* zs zs* → Twin x x* q q*
         → Twin (h ⊕ˡ (sub x ∷ ys)) (h* ⊕ˡ (sub x* ∷ ys*)) (h ⊕ˡ (sub q ∷ zs)) (h* ⊕ˡ (sub q* ∷ zs*))
sub-twin h h* {x} {x*} {q} {q*} ys ys* zs zs* (o , _ , a , b , c , d) = twin-ext ys ys* zs zs*
  ( mk⇔ (λ lt → sub-lt h* (Equivalence.to o (sub-gt h lt))) (λ lt → sub-lt h (Equivalence.from o (sub-gt h* lt)))
  , mk⇔ (λ _ → trans (inst-⊕ h* _) (sym (inst-⊕ h* _))) (λ _ → trans (inst-⊕ h _) (sym (inst-⊕ h _)))
  , off h a , off h b , off h* c , off h* d )
  where
    off : ∀ g {y z} → ¬ y ⊑ z → ¬ (g ⊕ [ sub y ]) ⊑ (g ⊕ [ sub z ])
    off g {y} ne = two-off g (λ { refl → ne (⊑-refl y) })

------------------------------------------------------------------------
-- A reader's rows

fair-clears : ∀ {Γ} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {N p p* b u u*} → Fair Ψ ρ N p p* b u u* → Clears Ψ ρ N b u u*
fair-clears (fair _ _ cl _ _ _) = cl

module Reading {Γ X} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) N (i : X ∈ Γ) {q q*} (S : Seated Ψ ρ N q q*) (lkq : Linked q q*) (Sole : Set) where

  Hidden : Pos → Pos → Set
  Hidden = Hid (lookup (ρ N) i) (Ψ i N)

  Row Put : Pos → Pos → Set₁
  Row = ReadAt Ψ ρ N (Shown Ψ ρ N i) Sole q q*
  Put = ReadAt Ψ ρ N Hidden Sole q q*

  Makers : Pos → Pos → Pos → Pos → Set₁
  Makers w w* y m = ∀ {t l r r*} → instantOf y ≡ cascade t r l → instantOf m ≡ cascade t r* l → Fair Ψ ρ N w w* asRoot r r*

  shown : ∀ {h m} → Shown Ψ ρ N i h m → Cue Ψ ρ N i h m
  shown = inj₁

  hidden : ∀ {h m} → Hidden h m → Cue Ψ ρ N i h m
  hidden (r , _ , p) = inj₂ (r , p)

  -- A pair against the subscription's lane of a live hot row: in another
  -- of its lanes, as the two readers; or in none, as it is ordered
  -- against each.
  lane-ord : ∀ b {u u* h} ws → ((∀ x ys → ¬ u ≡ h ⊕ˡ (sub x ∷ ys)) → Order b u u* (h ⊕ [ sub q ]) (ψ (Ψ i N) h ⊕ [ sub q* ]))
           → (∀ {x ys} → u ≡ h ⊕ˡ (sub x ∷ ys) → Σ Pos λ x* → Σ (List Label) λ ys* → u* ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ys*) × Twin x x* q q*)
           → Order b u u* (h ⊕ [ sub q ]) (ψ (Ψ i N) h ⊕ˡ (sub q* ∷ ws))
  lane-ord b {u} {u*} {h} ws out inn = go (lane? h u)
    where
      go : Dec (InLane h u) → Order b u u* (h ⊕ [ sub q ]) (ψ (Ψ i N) h ⊕ˡ (sub q* ∷ ws))
      go (no nl)           = ord-down {b} {u} {u*} {h ⊕ [ sub q ]} {ψ (Ψ i N) h ⊕ [ sub q* ]} [] ws (out (λ x ys e → nl (x , ys , e)))
      go (yes (x , ys , e)) with inn {x} {ys} e
      ... | x* , ys* , e* , tw = subst₂ (λ a c → Order b a c (h ⊕ [ sub q ]) (ψ (Ψ i N) h ⊕ˡ (sub q* ∷ ws))) (sym e) (sym e*)
                                   (tw→ b (sub-twin h (ψ (Ψ i N) h) ys ys* [] ws tw))

  -- What is fair to the subscription is ordered against each row,
  read-twin : ∀ {b u u*} → Fair Ψ ρ N q q* b u u* → ∀ {y m} → Row y m → Order b u u* y m
  read-twin {b} {u} {u*} F (gone ws _ refl refl) = ord-down {b} {u} {u*} {q} {q*} [ last ] ws (fair-ord F)
  read-twin {b} {u} {u*} F (laned {h} ws (lv , refl) refl refl _) =
    lane-ord b ws (λ nl → clear (fair-clears F) i lv nl q q*) (λ {x} {ys} → inn {x} {ys})
    where
      inn : ∀ {x ys} → u ≡ h ⊕ˡ (sub x ∷ ys) → Σ Pos λ x* → Σ (List Label) λ ys* → u* ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ys*) × Twin x x* q q*
      inn {x} {ys} e with under (fair-lanes F) i {h} {x} {ys} lv e
      ... | x* , ys* , e* = x* , ys* , e* , fair-ord (fair-read F i {h} {x} {ys} {x*} {ys*} lv e e*)

  -- and each put as a row is.
  read-put : ∀ {u u*} → Fair Ψ ρ N q q* asRow u u* → ∀ {y m} → Put y m → Aside y m u u*
  read-put {u} {u*} F (gone ws _ refl refl) = as-sym {u} {u*} {q ⊕ [ last ]} {q* ⊕ˡ ws} (tw-as (ord-down {asRow} {u} {u*} {q} {q*} [ last ] ws (fair-ord F)))
  read-put {u} {u*} F (laned {h} {m} ws hd refl refl _) = as-ext {h} {m} {u} {u*} [ sub q ] (sub q* ∷ ws) [] [] (puts (fair-clears F) refl i hd)

  -- The subscription, against a row under a hot row.
  read-self : ∀ {h} ws → Live Ψ ρ N i h → Twin q q* (h ⊕ [ sub q ]) (ψ (Ψ i N) h ⊕ˡ (sub q* ∷ ws))
  read-self {h} ws lv = lane-ord asRow ws (λ nl → clear (clears S) i lv nl q q*) (λ {x} {ys} → inn {x} {ys})
    where
      inn : ∀ {x ys} → q ≡ h ⊕ˡ (sub x ∷ ys) → Σ Pos λ x* → Σ (List Label) λ ys* → q* ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ys*) × Twin x x* q q*
      inn {x} {ys} e with in-lane S i {h} {x} {ys} lv e
      ... | x* , ys* , e* , F = x* , ys* , e* , fair-ord F

  -- LINKED, AND AMONG THE LANES, as the hot row and the subscription.
  module _ {C : Pos → Pos → Set} (cue : ∀ {h m} → C h m → Cue Ψ ρ N i h m) {y m} where

    read-linked : ReadAt Ψ ρ N C Sole q q* y m → Linked y m
    read-linked (gone ws _ refl refl)               = linked-l* (linked-r* lkq ws) [ last ]
    read-linked (laned ws c refl refl _) = linked-l* (linked-r* (proj₁ (hots S i (cue c))) (sub q* ∷ ws)) [ sub q ]

    read-lanes : ReadAt Ψ ρ N C Sole q q* y m → Lanes Ψ ρ N y m
    read-lanes (gone ws _ refl refl) = lanes-ext {u = q} {q*} [ last ] ws (free S) (seat-lanes S)
    read-lanes (laned {h} {h*} ws c refl refl li) = mkLanes go
      where
        go : ∀ {Y} (j : Y ∈ Γ) {k x ys} → Live Ψ ρ N j k → h ⊕ [ sub q ] ≡ k ⊕ˡ (sub x ∷ ys) → Σ Pos λ x* → Σ (List Label) λ ys* → h* ⊕ˡ (sub q* ∷ ws) ≡ ψ (Ψ j N) k ⊕ˡ (sub x* ∷ ys*)
        go j {k} {x} {ys} lv e with lane-snoc h (sub q) {k} {x} {ys} e
        ... | inj₁ (refl , refl) = q* , ws , subst (λ z → h* ⊕ˡ (sub q* ∷ ws) ≡ z ⊕ˡ (sub q* ∷ ws)) (itself li j lv) refl
        ... | inj₂ (ys₁ , e₁) with under (within li) j {k} {x} {ys₁} lv e₁
        ...   | x* , ys* , e* = x* , ys* L.++ (sub q* ∷ ws) , lane-dn {h*} {ψ (Ψ j N) k} {x*} {ys*} (sub q* ∷ ws) e*

    -- Its lanes' readers, and what made it, seen from wherever the
    -- subscription and the hot row's are.
    module _ {w w*} (Fq : Fair Ψ ρ N w w* asRead q q*) (Ab : Abroad Ψ ρ N w w*) where

      read-reads : ReadAt Ψ ρ N C Sole q q* y m → Reads Ψ ρ N w w* y m
      read-reads (gone ws _ refl refl) j {k} {x} {ys} {x*} {ys*} lv e e* with lane-back [ last ] (free S) j {k} {x} {ys} lv e
      ... | ys′ , e′ with lane-same {u = q} {q*} ws (fair-lanes Fq) j {k} {x} {ys′} {x*} {ys*} lv e′ e*
      ...   | ws′ , ew = fair-read Fq j {k} {x} {ys′} {x*} {ws′} lv e′ ew
      read-reads (laned {h} {h*} ws c refl refl li) j {k} {x} {ys} {x*} {ys*} lv e e* with lane-snoc h (sub q) {k} {x} {ys} e
      ... | inj₁ (refl , refl) =
        subst (Fair Ψ ρ N w w* asRead q) (lane-inj h* {q*} {x*} {ws} {ys*} (subst (λ z → h* ⊕ˡ (sub q* ∷ ws) ≡ z ⊕ˡ (sub x* ∷ ys*)) (sym (itself li j lv)) e*)) Fq
      ... | inj₂ (ys₁ , e₁) with lane-same {u = h} {h*} (sub q* ∷ ws) (within li) j {k} {x} {ys₁} {x*} {ys*} lv e₁ e*
      ...   | ws′ , ew = readers Ab i (cue c) j {k} {x} {ys₁} {x*} {ws′} lv e₁ ew

      read-makers : ReadAt Ψ ρ N C Sole q q* y m → Makers w w* y m
      read-makers (gone ws _ refl refl) e e* = fair-root Fq (trans (sym (inst-⊕ q _)) e) (trans (sym (inst-ˡ q* ws)) e*)
      read-makers (laned {h} {h*} ws c refl refl _) e e* = makers Ab i (cue c) (trans (sym (inst-⊕ h _)) e) (trans (sym (inst-ˡ h* (sub q* ∷ ws))) e*)

      -- ANOTHER PART'S FROM THERE, and so down any walk.
      read-fair : ReadAt Ψ ρ N C Sole q q* y m → Fresh Ψ ρ N y → ∀ {b} zs zs* → Order b (y ⊕ˡ zs) (m ⊕ˡ zs*) w w* → Clears Ψ ρ N b (y ⊕ˡ zs) (m ⊕ˡ zs*)
                → Fair Ψ ρ N w w* b (y ⊕ˡ zs) (m ⊕ˡ zs*)
      read-fair r fr zs zs* o cl = fair o (linked-l* (linked-r* (read-linked r) zs*) zs) cl (lanes-ext {u = y} {m} zs zs* fr la) rd
        (λ e e* → read-makers r (trans (sym (inst-ˡ y zs)) e) (trans (sym (inst-ˡ m zs*)) e*))
        where
          la : Lanes Ψ ρ N y m
          la = read-lanes r
          rd : Reads Ψ ρ N w w* (y ⊕ˡ zs) (m ⊕ˡ zs*)
          rd j {k} {x} {ys} {x*} {ys*} lv e e* with lane-back zs fr j {k} {x} {ys} lv e
          ... | ys′ , e′ with lane-same {u = y} {m} zs* la j {k} {x} {ys′} {x*} {ys*} lv e′ e*
          ...   | ws′ , ew = read-reads r j {k} {x} {ys′} {x*} {ws′} lv e′ ew

  -- THE SUBSCRIPTION SEEN FROM A ROW IT READS, in the row's own lane.
  self-fair : ∀ {h} ws → (r : Row (h ⊕ [ sub q ]) (ψ (Ψ i N) h ⊕ˡ (sub q* ∷ ws))) → Live Ψ ρ N i h
            → Fair Ψ ρ N (h ⊕ [ sub q ]) (ψ (Ψ i N) h ⊕ˡ (sub q* ∷ ws)) asRead q q*
  self-fair ws r lv = seat-as S lkq (mkClears (λ ()) (clear (clears S))) (read-self ws lv) (λ F → read-twin F r)

  -- WHAT A ROW'S SUBSCRIPTIONS SEE OF THE HOTS, as this one does.
  row-to : ∀ {y m} → Row y m → ∀ {b x x*} → Fair Ψ ρ N q q* b x x* → Fair Ψ ρ N y m b x x*
  row-to r F = fair-to (λ G → read-twin G r) (read-twin F r) F

  row-abroad : ∀ {y m} → Row y m → Abroad Ψ ρ N y m
  row-abroad r = mkAbroad (λ j h → row-to r (watch S j h)) (λ j c e e* → row-to r (proj₂ (hots S j c) e e*))
    (λ j c j′ {k} {x} {ys} {x*} {ys*} lv e e* → row-to r (lanes S j c j′ {k} {x} {ys} {x*} {ys*} lv e e*))

  -- A row's place among the hots' rows, both ways.
  record Set-in (y : Pos) : Set₁ where
    field
      above : ∀ {Y} (j : Y ∈ Γ) {k} → Live Ψ ρ N j k → k ⊑ y → InLane k y
      alive : ∀ {Y} (j : Y ∈ Γ) {k e v ys} zs → Rows (lookup (ρ N) j) k e → y ⊕ˡ zs ≡ k ⊕ˡ (sub v ∷ ys) → Live Ψ ρ N j k

  -- The reader's own end: as the subscription.
  gone-set : Set-in (q ⊕ [ last ])
  gone-set = record { above = ab ; alive = λ j {k} {e} {v} {ys} zs → held S j {k} {e} {v} {ys} (last ∷ zs) }
    where
      ab : ∀ {Y} (j : Y ∈ Γ) {k} → Live Ψ ρ N j k → k ⊑ (q ⊕ [ last ]) → InLane k (q ⊕ [ last ])
      ab j {k} lv le with ⊑-snoc q le
      ... | inj₂ refl = ⊥-elim (leads (free S) j lv (⊑-snoc⁺ q))
      ... | inj₁ kq   = let (v , ys , e) = over S j lv kq in v , ys L.++ [ last ] , lane-dn {q} {k} {v} {ys} [ last ] e

  gone-row : ∀ ws zs zs* → Clears Ψ ρ N asRow ((q ⊕ [ last ]) ⊕ˡ zs) ((q* ⊕ˡ ws) ⊕ˡ zs*)
  gone-row ws zs zs* = subst (Clears Ψ ρ N asRow (q ⊕ˡ (last ∷ zs))) (⊕ˡ-++ q* ws zs*) (clears-ext (last ∷ zs) (ws L.++ zs*) (clears S))

  gone-put : ∀ ws zs zs* → Clears Ψ ρ N asPut ((q ⊕ [ last ]) ⊕ˡ zs) ((q* ⊕ˡ ws) ⊕ˡ zs*)
  gone-put ws zs zs* = mkClears (λ ()) λ j lv nl x x* → tw→ asPut (clear (gone-row ws zs zs*) j lv nl x x*)

  -- WHATEVER SUBSCRIBES UNDER A ROW IS SEATED: under a hot row's lane,
  -- the subscription's own; under the reader's end, as the subscription.
  row-seat : ∀ {y m} → Row y m → Clears Ψ ρ N asRow y m → Set-in y → Seated Ψ ρ N y m
  row-seat (gone ws _ refl refl) _ _ = seat-dn [ last ] ws S
  row-seat {y} {m} r@(laned {h} ws (lv , refl) refl refl _) cl si = seated cl il (read-makers shown Fq Ab r)
    (λ j c → proj₁ (hots S j c) , makers Ab j c) (readers Ab) (λ j {k} → Set-in.above si j {k}) (cued S)
    (λ j {k} {e} {v} {ys} → Set-in.alive si j {k} {e} {v} {ys}) (hangs Ab) (wcut S)
    where
      Ab : Abroad Ψ ρ N y m
      Ab = row-abroad r
      Fq : Fair Ψ ρ N y m asRead q q*
      Fq = self-fair ws r lv
      il : ∀ {Y} (j : Y ∈ Γ) {k v ys} → Live Ψ ρ N j k → y ≡ k ⊕ˡ (sub v ∷ ys)
         → Σ Pos λ v* → Σ (List Label) λ ys* → (m ≡ ψ (Ψ j N) k ⊕ˡ (sub v* ∷ ys*)) × Fair Ψ ρ N y m asRead v v*
      il j {k} {v} {ys} l e with under (read-lanes shown r) j {k} {v} {ys} l e
      ... | v* , ys* , e* = v* , ys* , e* , read-reads shown Fq Ab r j {k} {v} {ys} {v*} {ys*} l e e*

  -- What made a row's put, seen from under the row.
  row-made : ∀ {y m l} → Row y m → Put y l → Makers y m y l
  row-made r (gone ws _ refl refl) e e* = row-to r (roots S (trans (sym (inst-⊕ q _)) e) (trans (sym (inst-ˡ q* ws)) e*))
  row-made r (laned {h} {h*} ws c refl refl _) e e* =
    makers (row-abroad r) i (hidden c) (trans (sym (inst-⊕ h _)) e) (trans (sym (inst-ˡ h* (sub q* ∷ ws))) e*)

  -- A HOT CUT ALIKE CUTS ITS READER'S PUTS SO, each way.
  put-to : ∀ {z z*} → EnvTo Ψ ρ N z z* → Fair Ψ ρ N q q* asRoot z z* → ∀ {y l} → Put y l → y ≺ z → Prior l z*
  put-to {z} {z*} ec F (gone ws _ refl refl) lt =
    past-dn {q*} {z*} ws (proj₁ (bh-btw {z} {z*} {q} {q*} (fair-ord F)) (≺-trans {q} {q ⊕ [ last ]} {z} (≺-ext q []) lt) , proj₂ (proj₂ (proj₂ (fair-ord F))))
  put-to {z} {z*} ec F (laned {h} {h*} ws c refl refl _) lt =
    past-dn {h*} {z*} (sub q* ∷ ws) (to-put Ψ ρ N ec i c (≺-trans {h} {h ⊕ [ sub q ]} {z} (≺-ext h []) lt))

  put-from : ∀ {W z z*} → EnvFrom W Ψ ρ N z z* → Fair Ψ ρ N q q* asRoot z z* → ∀ {y l} → Put y l → l ≺ z* → Prior y z ⊎ W
  put-from {W} {z} {z*} ec F (gone ws _ refl refl) lt =
    inj₁ (past-dn {q} {z} [ last ] (proj₂ (bh-btw {z} {z*} {q} {q*} (fair-ord F)) (≼-≺-≺ {q*} {q* ⊕ˡ ws} {z*} (⊑-≼ (⊑-⊕ˡ q* ws)) lt) , proj₁ (proj₂ (proj₂ (fair-ord F)))))
  put-from {W} {z} {z*} ec F (laned {h} {h*} ws c refl refl _) lt =
    [ (λ pr → inj₁ (past-dn {h} {z} [ sub q ] pr)) , inj₂ ]′ (from-put Ψ ρ N ec i c (≼-≺-≺ {h*} {h* ⊕ˡ (sub q* ∷ ws)} {z*} (⊑-≼ (⊑-⊕ˡ h* (sub q* ∷ ws))) lt))

------------------------------------------------------------------------
-- A reader's record

-- THE READER AS ANOTHER PART: its rows and puts seen from under one of
-- its rows, or from a subscription it is another part of, given how its
-- rows clear the scope's lanes and lie against each other.
module Reader {Γ X A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) N (i : X ∈ Γ) {q q*} (S : Seated Ψ ρ N q q*) (lkq : Linked q q*)
  (t : EmissionSet A) (φ : Pos → Pos) (Puts : Pos → Pos → Set) (Late : Pos → Set) (off : OffHot Ψ ρ i N q q* t φ Puts Late) where
  open Reading Ψ ρ N i S lkq (Lone t q)

  private
    Own′ : Pos → Set
    Own′ = Own t Late

    row : ∀ {y} → Own′ y → Row y (φ y)
    row (_ , x , un , nl) = OffHot.rows off x un nl

  -- Every live row and put, down any walk, clear of the scope's lanes.
  record Cleared (Keep : Pos → Set) : Set₁ where
    field
      rows : ∀ {k} zs zs* → Own′ k → Keep k → Clears Ψ ρ N asRow (k ⊕ˡ zs) (φ k ⊕ˡ zs*)
      puts : ∀ {k e l} zs zs* → t k e → Puts k l → Keep k → Clears Ψ ρ N asPut (k ⊕ˡ zs) (l ⊕ˡ zs*) × Fresh Ψ ρ N k

  private
    -- Seen from where the subscription and the hots are, and each row and
    -- put ordered against.
    parts : ∀ {w w*} {Keep : Pos → Set} → Fair Ψ ρ N w w* asRead q q* → Abroad Ψ ρ N w w*
          → (∀ {k} → Own′ k → Keep k → Twin k (φ k) w w*) → (∀ {k e l} zs zs* → t k e → Puts k l → Keep k → Order asPut (k ⊕ˡ zs) (l ⊕ˡ zs*) w w*)
          → Cleared Keep → PartsOf Ψ ρ N t φ Puts Late w w* Keep
    parts {w} {w*} {Keep} Fq Ab tw as cl = rw , pt
      where
        rw : ∀ {k e} zs zs* → t k e → Unpinned e → ¬ Late k → Keep k → Fair Ψ ρ N w w* asRow (k ⊕ˡ zs) (φ k ⊕ˡ zs*)
        rw {k} zs zs* x un nl kp = read-fair shown Fq Ab (OffHot.rows off x un nl) (clears-lead (Cleared.rows cl [] [] (_ , x , un , nl) kp)) {asRow} zs zs*
          (twin-ext zs zs* [] [] (tw (_ , x , un , nl) kp)) (Cleared.rows cl zs zs* (_ , x , un , nl) kp)
        pt : ∀ {k e l} zs zs* → t k e → Puts k l → Keep k → Fair Ψ ρ N w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*)
        pt {k} {_} {l} zs zs* x pl kp = read-fair hidden Fq Ab (OffHot.puts off x pl) (proj₂ (Cleared.puts cl zs zs* x pl kp)) {asPut} zs zs*
          (as zs zs* x pl kp) (proj₁ (Cleared.puts cl zs zs* x pl kp))

  -- From a subscription it is another part of.
  read-apart : ∀ {w w*} → Good Ψ ρ N q q* w w* → Cleared (λ _ → ⊤) → PartsOf Ψ ρ N t φ Puts Late w w* (λ _ → ⊤)
  read-apart {w} {w*} G = parts (fair-rd (back G)) (beyond G)
    (λ {k} o _ → twin-sym {w} {w*} {k} {φ k} (read-twin (there′ G) (row o)))
    (λ {k} {_} {l} zs zs* x pl _ → as-ah (as-ext {k} {l} {w} {w*} zs zs* [] [] (read-put (there′ G) (OffHot.puts off x pl))))

  -- From under one of its rows.
  read-below : ∀ {y} → Own′ y → ∀ l ls l* ls* → (∀ {k} → Own′ k → ¬ k ≡ y → Twin k (φ k) (y ⊕ˡ (l ∷ ls)) (φ y ⊕ˡ (l* ∷ ls*)))
             → (∀ {k e l′} zs zs* → t k e → Puts k l′ → ¬ k ≡ y → Order asPut (k ⊕ˡ zs) (l′ ⊕ˡ zs*) (y ⊕ˡ (l ∷ ls)) (φ y ⊕ˡ (l* ∷ ls*)))
             → Cleared (λ k → ¬ k ≡ y) → PartsOf Ψ ρ N t φ Puts Late (y ⊕ˡ (l ∷ ls)) (φ y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
  read-below {y} oy l ls l* ls* tw as cl = go (row oy) refl
    where
      go : ∀ {m} → Row y m → φ y ≡ m → PartsOf Ψ ρ N t φ Puts Late (y ⊕ˡ (l ∷ ls)) (φ y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
      go (gone _ so ey _) _ = (λ _ _ x _ _ ne → ⊥-elim (ne (trans (so x) (sym ey)))) , (λ _ _ x _ ne → ⊥-elim (ne (trans (so x) (sym ey))))
      go r@(laned ws (lv , refl) refl refl _) em =
        parts (subst (λ z → Fair Ψ ρ N _ (z ⊕ˡ (l* ∷ ls*)) asRead q q*) (sym em) (fair-dn (l ∷ ls) (l* ∷ ls*) (self-fair ws r lv)))
          (subst (λ z → Abroad Ψ ρ N _ (z ⊕ˡ (l* ∷ ls*))) (sym em) (abroad-dn (l ∷ ls) (l* ∷ ls*) (row-abroad r)))
          tw as cl

  -- Whatever subscribes under one, seated, and seeing what made its puts.
  read-seat : ∀ {y} → Own′ y → Clears Ψ ρ N asRow y (φ y) → Set-in y → ∀ l ls l* ls* → Seated Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ y ⊕ˡ (l* ∷ ls*))
  read-seat o cl si l ls l* ls* = seat-dn (l ∷ ls) (l* ∷ ls*) (row-seat (row o) cl si)

  read-roots : ∀ {y e m} → Own′ y → t y e → Puts y m → ∀ l ls l* ls*
             → ∀ {t c r r*} → instantOf y ≡ cascade t r c → instantOf m ≡ cascade t r* c → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ y ⊕ˡ (l* ∷ ls*)) asRoot r r*
  read-roots o x pl l ls l* ls* e e* = fair-dn (l ∷ ls) (l* ∷ ls*) (row-made (row o) (OffHot.puts off x pl) e e*)
