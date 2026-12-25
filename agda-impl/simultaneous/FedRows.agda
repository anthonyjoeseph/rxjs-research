{-# OPTIONS --guardedness #-}

-- WHAT THE COMBINED SCAN READS (`Fed.src-to`), listed at any cut: the
-- watch's rows, and each branch's, a hot's row read one `sub` down, until
-- every branch has ended; then the hand-off and the end, under the last
-- branch's end.  A row before that is read whatever lies around it
-- (`Fed.src-fr`).
--
-- The three hots' rows all lie past every position of the scan's own
-- subscription (`stat`), so no branch is subscribed past its hot's end.
module simultaneous.FedRows where

open import Data.Bool using (T; not; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.List using (List; []; _∷_; [_]; length; lookup)
open import Data.List.Relation.Unary.All using (All) renaming (lookup to lookupA)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; mergeᶠ; flatMap; of; map; takeWhile)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Work; Rejoin; shown; heard; ended; late;
  MapT; map-out; map-skip; map-pin; map-end; _≺_; _≼_; module TakeWhile)
open import denotation.Laws.Modulus using (≺→≼; ≺-trans; ≺-irrefl; ≺-ext; ≺-≼-≺; ≼-≺-≺; ≼-trans; ≼-antisym; ≼-refl; ≼-or-≻)
open import denotation.Laws.Worlds using (InvAt; world-after)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; Branch; outerB; laneB; closeB; module Elaborate)
open import simultaneous.InstEmit using (InstEmit)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableKit using (TR; Rows)
open import simultaneous.TablePos using (_⊕ˡ_)
open import simultaneous.TableRows using (unpin; part-≺)
open import simultaneous.TableDen using (DenOf; Admits; admits-row; tab-at)
open import simultaneous.ListTR using (map-tr)
open import simultaneous.AnnRows using (cd-tr)
open import simultaneous.LateCat using (module CatRows)
open import simultaneous.OfRows using (take-tr; of-rows; oi; module MergeOf)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; Routes; Input; branch; opening; own; fed; going)

------------------------------------------------------------------------
-- A hot read past its every row's subscription

mapEv : ∀ {X Y : Set} → (X → Y) → Ev X → Ev Y
mapEv g (out x) = out (g x)
mapEv g skip    = skip
mapEv g (pin r) = pin r
mapEv g end     = end

mp-to : ∀ {X Y : Set} {g : X → Y} {t : EmissionSet X} {k e} → MapT g t k e → Σ (Ev X) λ e₀ → t k e₀ × e ≡ mapEv g e₀
mp-to (map-out y)  = _ , y , refl
mp-to (map-skip y) = _ , y , refl
mp-to (map-pin y)  = _ , y , refl
mp-to (map-end y)  = _ , y , refl

mp-fr : ∀ {X Y : Set} {g : X → Y} {t : EmissionSet X} {k} e₀ → t k e₀ → MapT g t k (mapEv g e₀)
mp-fr (out _) y = map-out y
mp-fr skip    y = map-skip y
mp-fr (pin _) y = map-pin y
mp-fr end     y = map-end y

unpin-map : ∀ {X Y : Set} (g : X → Y) e → unpin (mapEv g e) ≡ mapEv g (unpin e)
unpin-map g (out _) = refl
unpin-map g skip    = refl
unpin-map g (pin _) = refl
unpin-map g end     = refl

-- A row of `H`, read by a reader at `s`: one `sub` down, a pin a skip.
Rd : ∀ {X : Set} → EmissionSet X → Pos → EmissionSet X
Rd {X} H s k e = Σ Pos λ l → Σ (Ev X) λ e₀ → H l e₀ × k ≡ l ⊕ [ sub s ] × e ≡ unpin e₀

rj-to : ∀ {X : Set} {H : EmissionSet X} {s} → (∀ {k e} → H k e → s ≺ k) → ∀ {k e} → Rejoin s H k e → Rd H s k e
rj-to         sp (shown {e = out _} h _ _) = _ , _ , h , refl , refl
rj-to         sp (shown {e = skip} h _ _)  = _ , _ , h , refl , refl
rj-to         sp (heard h _)    = _ , _ , h , refl , refl
rj-to         sp (ended h _)    = _ , _ , h , refl , refl
rj-to {s = s} sp (late {c} h le) = ⊥-elim (≺-irrefl {s} (≺-≼-≺ {s} {c} {s} (sp h) le))

rj-fr : ∀ {X : Set} {H : EmissionSet X} {s} → (∀ {k e} → H k e → s ≺ k) → ∀ {l} e₀ → H l e₀ → Rejoin s H (l ⊕ [ sub s ]) (unpin e₀)
rj-fr sp (out _) h = shown h tt (sp h)
rj-fr sp skip    h = shown h tt (sp h)
rj-fr sp (pin _) h = heard h (sp h)
rj-fr sp end     h = ended h (sp h)

------------------------------------------------------------------------
-- The scan's three hots, as its branches read them

Scope : Set → Set → List Set → List Set
Scope A B Θ = IE B ∷ IE B ∷ IE A ∷ Θ

hb : ∀ {A B Θ} → All Tb.Listed (Scope A B Θ) → Branch → EmissionSet (IE B)
hb ρ outerB = MapT opening (Rows (lookupA ρ (there (there (here refl)))))
hb ρ laneB  = Rows (lookupA ρ (here refl))
hb ρ closeB = Rows (lookupA ρ (there (here refl)))

tag : ∀ {B : Set} → Branch → IE B → Maybe (Input B)
tag b e = just (inj₁ (b , e))

-- A branch's row as the scan's source shows it.
tagged : ∀ {B : Set} → Branch → Ev (IE B) → Ev (Maybe (Input B))
tagged b e = mapEv (tag b) (unpin e)

-- A branch, tagged.
fedB : ∀ {A B Θ} → Branch → Obs Timeline (Scope A B Θ) (Maybe (Input B))
fedB b = map (λ e → just (inj₁ (b , e))) (branch b)

LnRow : ∀ {A B Θ} → All Tb.Listed (Scope A B Θ) → Branch → Pos → EmissionSet (Maybe (Input B))
LnRow {B = B} ρ b s k e = Σ Pos λ l → Σ (Ev (IE B)) λ e₀ → hb ρ b l e₀ × k ≡ l ⊕ [ sub s ] × e ≡ tagged b e₀

module _ {A B Θ} K n {ρ : All Tb.Listed (Scope A B Θ)} (uρ : UncutEnv ρ) (s : Pos) (sp : ∀ b {k e} → hb ρ b k e → s ≺ k) where
  private
    past-o : ∀ {k e} → Rows (lookupA ρ (there (there (here refl)))) k e → s ≺ k
    past-o y = sp outerB (mp-fr _ y)

    tag-to : ∀ {b} {t : EmissionSet (IE B)} → (∀ {k e} → t k e → Rd (hb ρ b) s k e) → ∀ {k e} → MapT (tag b) t k e → LnRow ρ b s k e
    tag-to f x with mp-to x
    ... | (_ , y , refl) with f y
    ...   | (l , e₀ , h , eq , refl) = l , e₀ , h , eq , refl

  ln-to : ∀ b {k e} → TR (listC K n (fedB b) ρ s) k e → LnRow ρ b s k e
  ln-to laneB  x = tag-to {laneB} (λ y → rj-to (sp laneB) (Equivalence.to (cd-tr K n (here refl) uρ s) y))
                     (Equivalence.to (map-tr K n (tag laneB) (branch laneB) uρ s) x)
  ln-to closeB x = tag-to {closeB} (λ y → rj-to (sp closeB) (Equivalence.to (cd-tr K n (there (here refl)) uρ s) y))
                     (Equivalence.to (map-tr K n (tag closeB) (branch closeB) uρ s) x)
  ln-to outerB x = tag-to {outerB} go (Equivalence.to (map-tr K n (tag outerB) (branch outerB) uρ s) x)
    where
      go : ∀ {k e} → TR (listC K n (branch outerB) ρ s) k e → Rd (hb ρ outerB) s k e
      go y with mp-to (Equivalence.to (map-tr K n opening _ uρ s) y)
      ... | (_ , y′ , refl) with rj-to past-o (Equivalence.to (cd-tr K n (there (there (here refl))) uρ s) y′)
      ...   | (l , e₀ , h , eq , refl) = l , mapEv opening e₀ , mp-fr e₀ h , eq , sym (unpin-map opening e₀)

  ln-fr : ∀ b {l} e₀ → hb ρ b l e₀ → TR (listC K n (fedB b) ρ s) (l ⊕ [ sub s ]) (tagged b e₀)
  ln-fr laneB  e₀ h = Equivalence.from (map-tr K n (tag laneB) (branch laneB) uρ s)
                        (mp-fr (unpin e₀) (Equivalence.from (cd-tr K n (here refl) uρ s) (rj-fr (sp laneB) e₀ h)))
  ln-fr closeB e₀ h = Equivalence.from (map-tr K n (tag closeB) (branch closeB) uρ s)
                        (mp-fr (unpin e₀) (Equivalence.from (cd-tr K n (there (here refl)) uρ s) (rj-fr (sp closeB) e₀ h)))
  ln-fr outerB e₀ h with mp-to h
  ... | (e₁ , h₁ , refl) =
    Equivalence.from (map-tr K n (tag outerB) (branch outerB) uρ s) (mp-fr (unpin (mapEv opening e₁))
      (subst (TR (listC K n (branch outerB) ρ s) _) (sym (unpin-map opening e₁))
        (Equivalence.from (map-tr K n opening _ uρ s) (mp-fr (unpin e₁) (Equivalence.from (cd-tr K n (there (there (here refl))) uρ s) (rj-fr past-o e₁ h₁))))))

------------------------------------------------------------------------
-- The scan's source

tagged-end : ∀ {B : Set} {b} {e₀ : Ev (IE B)} → end ≡ tagged b e₀ → e₀ ≡ end
tagged-end {e₀ = end} _ = refl

tagged-pin : ∀ {B : Set} {b r} {e₀ : Ev (IE B)} → ¬ pin r ≡ tagged b e₀
tagged-pin {e₀ = out _} ()
tagged-pin {e₀ = skip}  ()
tagged-pin {e₀ = pin _} ()
tagged-pin {e₀ = end}   ()

tagged-work : ∀ {B : Set} {b} (e₀ : Ev (IE B)) → Work e₀ → Work (tagged b e₀)
tagged-work (out _) _ = tt
tagged-work skip    _ = tt
tagged-work (pin _) _ = tt

work-tagged : ∀ {B : Set} {b} {e₀ : Ev (IE B)} {e} → e ≡ tagged b e₀ → Work e → Work e₀
work-tagged {e₀ = out _} _    _ = tt
work-tagged {e₀ = skip}  _    _ = tt
work-tagged {e₀ = pin _} _    _ = tt
work-tagged {e₀ = end}   refl ()

module Fed {A B Θ} n (tk : Obs Timeline (Scope A B Θ) (ℕ × Routes))
  {ρ : ℕ → All Tb.Listed (Scope A B Θ)} (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) (q : Pos) (ad : Admits D q) (N : ℕ)
  (stat : ∀ b {k e} → hb (ρ N) b k e → ∀ zs → (q ⊕ˡ zs) ≺ k)
  (one : ∀ b {c c′} → hb (ρ N) b c end → hb (ρ N) b c′ end → c ≡ c′)
  (ord : ∀ b {l c e} → hb (ρ N) b l e → hb (ρ N) b c end → ∀ y → (l ⊕ [ y ]) ≼ (c ⊕ [ y ])) where

  private
    K : ℕ
    K = 3 + N

    H : Branch → EmissionSet (IE B)
    H = hb (ρ N)

    M : Set
    M = Maybe (Input B)

    Oᵒ : Set₁
    Oᵒ = Obs Timeline (Scope A B Θ) M

  -- The watch's lane, the flatMap's own, its branches' merge, and each
  -- branch's reader.
  watchAt ownAt mergeAt : Pos
  watchAt = q ⊕ [ ix 0 ] ⊕ [ ix 1 ]
  ownAt   = q ⊕ [ ix 1 ] ⊕ [ ix 1 ]
  mergeAt = ownAt ⊕ [ ix 0 ] ⊕ [ ix 1 ]

  rb : Branch → Pos
  rb outerB = mergeAt ⊕ [ ix 0 ] ⊕ [ ix 1 ]
  rb laneB  = mergeAt ⊕ [ ix 1 ] ⊕ [ ix 1 ]
  rb closeB = mergeAt ⊕ [ ix 2 ] ⊕ [ ix 1 ]

  private
    bs : List Branch
    bs = outerB ∷ laneB ∷ closeB ∷ []

    three : Oᵒ
    three = flatMap (mergeᶠ nothing) fedB (of bs)

    -- A reader's row lies past every position of the subscription.
    dyn : ∀ b {l e} → H b l e → ∀ zs y → (q ⊕ˡ zs) ≺ (l ⊕ [ y ])
    dyn b {l} h zs y = ≺-trans {q ⊕ˡ zs} {l} {l ⊕ [ y ]} (stat b h zs) (≺-ext l [])

    dyn-ln : ∀ {b s} zs {k e} → LnRow (ρ N) b s k e → (q ⊕ˡ zs) ≺ k
    dyn-ln {b} {s} zs (l , _ , h , refl , _) = dyn b h zs (sub s)

    pathOf : Branch → List Label
    pathOf outerB = ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ []
    pathOf laneB  = ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 1 ∷ ix 1 ∷ []
    pathOf closeB = ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 2 ∷ ix 1 ∷ []

    rb-path : ∀ b → rb b ≡ q ⊕ˡ pathOf b
    rb-path outerB = refl
    rb-path laneB  = refl
    rb-path closeB = refl

    rb-past : ∀ c b {k e} → H b k e → rb c ≺ k
    rb-past c b {k} h = subst (_≺ k) (sym (rb-path c)) (stat b h (pathOf c))

    b-to : ∀ b {k e} → TR (listC K n (fedB b) (ρ N) (rb b)) k e → LnRow (ρ N) b (rb b) k e
    b-to b = ln-to K n (uρ N) (rb b) (λ c → rb-past b c) b

    b-fr : ∀ b {l} e₀ → H b l e₀ → TR (listC K n (fedB b) (ρ N) (rb b)) (l ⊕ [ sub (rb b) ]) (tagged b e₀)
    b-fr b = ln-fr K n (uρ N) (rb b) (λ c → rb-past b c) b

    ln-past : ∀ b {k e} → TR (listC K n (fedB b) (ρ N) (rb b)) k e → ∀ zs → (q ⊕ˡ zs) ≺ k
    ln-past b y zs = dyn-ln {b} {rb b} zs (b-to b y)

    module Br = MergeOf K n (fedB {A} {B} {Θ}) bs (uρ N) mergeAt
      (λ { fz y → ln-past outerB y (pathOf outerB) ; (fs fz) y → ln-past laneB y (pathOf laneB) ; (fs (fs fz)) y → ln-past closeB y (pathOf closeB) })
      (fz , λ y → ln-past outerB y (ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ last ∷ []))

    at : Branch → Fin 3
    at outerB = fz
    at laneB  = fs fz
    at closeB = fs (fs fz)

    br : ∀ i → Σ Branch λ b → i ≡ at b
    br fz           = outerB , refl
    br (fs fz)      = laneB , refl
    br (fs (fs fz)) = closeB , refl

    l-to : ∀ b {k e} → Br.L (at b) k e → LnRow (ρ N) b (rb b) k e
    l-to outerB = b-to outerB
    l-to laneB  = b-to laneB
    l-to closeB = b-to closeB

    l-fr : ∀ b {l} e₀ → H b l e₀ → Br.L (at b) (l ⊕ [ sub (rb b) ]) (tagged b e₀)
    l-fr outerB = b-fr outerB
    l-fr laneB  = b-fr laneB
    l-fr closeB = b-fr closeB

  -- THE BRANCHES' END: some branch's end as its reader shows it, every
  -- branch's at or before it.
  record Bend (c : Pos) : Set where
    constructor mkBend
    field
      isEnd  : Σ Branch λ b → Σ Pos λ l → H b l end × c ≡ l ⊕ [ sub (rb b) ]
      allEnd : ∀ b → Σ Pos λ l → H b l end × (l ⊕ [ sub (rb b) ]) ≼ c

  private
    end-ln : ∀ {b c} → LnRow (ρ N) b (rb b) c end → Σ Pos λ l → H b l end × c ≡ l ⊕ [ sub (rb b) ]
    end-ln {b} (l , e₀ , h , eq , ee) = l , subst (H b l) (tagged-end {b = b} ee) h , eq

    T₃ : EmissionSet M
    T₃ = TR (listC K n three (ρ N) mergeAt)

    all : ∀ b c → (Σ Pos λ c′ → Br.L (at b) c′ end × c′ ≼ c) → Σ Pos λ l → H b l end × (l ⊕ [ sub (rb b) ]) ≼ c
    all b c (c′ , y , le) with end-ln {b} (l-to b y)
    ... | (l , h , eq) = l , h , subst (_≼ c) eq le

    bend-to : ∀ {c} → T₃ c end → Bend c
    bend-to {c} x with Br.mo-to x
    ... | Br.m-row _ _ ()
    ... | Br.m-end i y ab with br i
    ...   | (b , refl) = record
      { isEnd  = b , end-ln {b} (l-to b y)
      ; allEnd = λ b′ → all b′ c (ab (at b′)) }

    bend-fr : ∀ {c} → Bend c → T₃ c end
    bend-fr (mkBend (b , l , h , refl) al) = Br.mo-fr (Br.m-end (at b) (l-fr b end h) (λ i → ends i (br i)))
      where
        ends : ∀ i → (Σ Branch λ b′ → i ≡ at b′) → Σ Pos λ c′ → Br.L i c′ end × c′ ≼ (l ⊕ [ sub (rb b) ])
        ends _ (b′ , refl) = let (l′ , h′ , le) = al b′ in _ , l-fr b′ end h′ , le

    bend-le : ∀ {c c′} → Bend c → Bend c′ → c ≼ c′
    bend-le {c} {c′} (mkBend (b , l , h , refl) _) (mkBend _ al′) with al′ b
    ... | (l′ , h′ , le) = subst (λ z → (z ⊕ [ sub (rb b) ]) ≼ c′) (one b h′ h) le

  bend-one : ∀ {c c′} → Bend c → Bend c′ → c ≡ c′
  bend-one {c} {c′} x y = ≼-antisym {c} {c′} (bend-le x y) (bend-le y x)

  -- The branches' end lies past every position of the subscription.
  bend-past : ∀ {c} → Bend c → ∀ zs → (q ⊕ˡ zs) ≺ c
  bend-past (mkBend (b , l , h , refl) _) zs = dyn b h zs (sub (rb b))

  private
    -- Everything the merge shows lies past where it is subscribed.
    three-past : ∀ {k e} → T₃ k e → mergeAt ≺ k
    three-past x with Br.mo-to x
    ... | Br.m-val i      = ≺-trans {mergeAt} {mergeAt ⊕ [ ix (toℕ i) ]} {mergeAt ⊕ [ ix (toℕ i) ] ⊕ [ ix 0 ]} (≺-ext mergeAt []) (≺-ext (mergeAt ⊕ [ ix (toℕ i) ]) [])
    ... | Br.m-cl         = ≺-ext mergeAt []
    ... | Br.m-row i y _  = lane i y
      where
        lane : ∀ i {k e} → Br.L i k e → mergeAt ≺ k
        lane i y with br i
        ... | (b , refl) = dyn-ln {b} {rb b} (ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ []) (l-to b y)
    ... | Br.m-end i y _  = bend-past (bend-to x) (ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])
    ... | Br.m-pass i y _ with br i
    ...   | (b , refl) = dyn-ln {b} {rb b} (ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ []) (l-to b y)

    three-nopin : ∀ {k r} → T₃ k (pin r) → ⊥
    three-nopin x with Br.mo-to x
    ... | Br.m-row i y _ with br i
    ...   | (b , refl) with l-to b y
    ...     | (_ , e₀ , _ , _ , ee) = tagged-pin {b = b} {e₀ = e₀} ee

    module Ow = CatRows K n (ρ N) (uρ N) three nothing ownAt three-past
      (λ x → bend-past (bend-to x) (ix 1 ∷ ix 1 ∷ last ∷ [])) (λ x y → bend-one (bend-to x) (bend-to y)) three-nopin

    watchO : Oᵒ
    watchO = fed tk true

    -- The watch's lane, subscribed past its item.
    adW : Admits D watchAt
    adW = admits-row n (of (true ∷ false ∷ [])) uρ D ad {N} {q ⊕ [ ix 0 ]} (Equivalence.from (of-rows K n (true ∷ false ∷ []) q) (oi fz))

  -- The watch's rows.
  Wt : EmissionSet M
  Wt = TR (listC K n (fed tk true) (ρ N) watchAt)

  private
    wt-past : ∀ {k e} → Wt k e → watchAt ≺ k
    wt-past y = world-after (InvAt.world I y) (InvAt.real I y)
      where I = tab-at n watchO uρ D adW N

    own-past : ∀ {k e} → Ow.CatRow k e → ownAt ≺ k
    own-past Ow.k-v₀ = ≺-trans {ownAt} {ownAt ⊕ [ ix 0 ]} {ownAt ⊕ [ ix 0 ] ⊕ [ ix 0 ]} (≺-ext ownAt []) (≺-ext (ownAt ⊕ [ ix 0 ]) [])
    own-past Ow.k-v₁ = ≺-trans {ownAt} {ownAt ⊕ [ ix 1 ]} {ownAt ⊕ [ ix 1 ] ⊕ [ ix 0 ]} (≺-ext ownAt []) (≺-ext (ownAt ⊕ [ ix 1 ]) [])
    own-past Ow.k-cl = ≺-ext ownAt []
    own-past (Ow.k-lane {k} y _) = ≺-trans {ownAt} {mergeAt} {k}
      (≺-trans {ownAt} {ownAt ⊕ [ ix 0 ]} {mergeAt} (≺-ext ownAt []) (≺-ext (ownAt ⊕ [ ix 0 ]) [])) (three-past y)
    own-past (Ow.k-hand {c} y) = ≺-trans {ownAt} {c} {c ⊕ [ ix 0 ]} (bend-past (bend-to y) (ix 1 ∷ ix 1 ∷ [])) (≺-ext c [])
    own-past (Ow.k-out {c} y)  = ≺-trans {ownAt} {c} {c ⊕ [ ix 1 ] ⊕ [ ix 0 ]} (bend-past (bend-to y) (ix 1 ∷ ix 1 ∷ []))
                                   (≺-trans {c} {c ⊕ [ ix 1 ]} {c ⊕ [ ix 1 ] ⊕ [ ix 0 ]} (≺-ext c []) (≺-ext (c ⊕ [ ix 1 ]) []))
    own-past (Ow.k-end {c} y)  = ≺-trans {ownAt} {c} {c ⊕ [ ix 1 ] ⊕ [ last ]} (bend-past (bend-to y) (ix 1 ∷ ix 1 ∷ []))
                                   (≺-trans {c} {c ⊕ [ ix 1 ]} {c ⊕ [ ix 1 ] ⊕ [ last ]} (≺-ext c []) (≺-ext (c ⊕ [ ix 1 ]) []))

    ownO : Oᵒ
    ownO = own

    own-end : ∀ {k} → Ow.CatRow k end → Σ Pos λ c → Bend c × k ≡ c ⊕ [ ix 1 ] ⊕ [ last ]
    own-end (Ow.k-lane _ ())
    own-end (Ow.k-end {c} y) = c , bend-to y , refl

    long : ∀ {k} → (Σ Pos λ c → Bend c × k ≡ c ⊕ [ ix 1 ] ⊕ [ last ]) → (q ⊕ [ last ]) ≺ k
    long (c , be , refl) = ≺-trans {q ⊕ [ last ]} {c} {c ⊕ [ ix 1 ] ⊕ [ last ]} (bend-past be (last ∷ []))
      (≺-trans {c} {c ⊕ [ ix 1 ]} {c ⊕ [ ix 1 ] ⊕ [ last ]} (≺-ext c []) (≺-ext (c ⊕ [ ix 1 ]) []))

    module Fd = MergeOf K n (fed tk) (true ∷ false ∷ []) (uρ N) q
      (λ { fz y → wt-past y ; (fs fz) y → own-past (Ow.cat-to y) })
      (fs fz , λ y → long (own-end (Ow.cat-to y)))

  fedO : Oᵒ
  fedO = flatMap (mergeᶠ nothing) (fed tk) (of (true ∷ false ∷ []))

  F₀ : EmissionSet M
  F₀ = TR (listC K n fedO (ρ N) q)

  -- The `nothing` sent past the branches' end, and nowhere else.
  stop-to : ∀ {k} → F₀ k (out nothing) → Σ Pos λ c → Bend c × k ≡ c ⊕ [ ix 1 ] ⊕ [ ix 0 ]
  stop-to x with Fd.mo-to x
  ... | Fd.m-row fz y _ with mp-to (Equivalence.to (map-tr K n (λ z → just (inj₂ z)) tk (uρ N) watchAt) y)
  ...   | (out _ , _ , ())
  ...   | (skip , _ , ())
  ...   | (pin _ , _ , ())
  ...   | (end , _ , ())
  stop-to x | Fd.m-row (fs fz) y _ with Ow.cat-to y
  ... | Ow.k-out {c} y′ = c , bend-to y′ , refl
  ... | Ow.k-lane y′ _ with Br.mo-to y′
  ...   | Br.m-row i z _ with br i
  ...     | (b , refl) with l-to b z
  ...       | (_ , out _ , _ , _ , ())
  ...       | (_ , skip , _ , _ , ())
  ...       | (_ , pin _ , _ , _ , ())
  ...       | (_ , end , _ , _ , ())

  stop-fr : ∀ {c} → Bend c → F₀ (c ⊕ [ ix 1 ] ⊕ [ ix 0 ]) (out nothing)
  stop-fr be = Fd.mo-fr (Fd.m-row (fs fz) (Ow.cat-fr (Ow.k-out (bend-fr be))) tt)

  -- The scan has stopped by `z`: the `nothing` lies before it.
  Stopped : Pos → Set
  Stopped = TakeWhile.Failed false going F₀

  stopped-to : ∀ {z} → Stopped z → Σ Pos λ c → Bend c × (c ⊕ [ ix 1 ] ⊕ [ ix 0 ]) ≺ z
  stopped-to (k , nothing , x , _ , lt) with stop-to x
  ... | (c , be , refl) = c , be , lt

  stopped-fr : ∀ {c z} → Bend c → (c ⊕ [ ix 1 ] ⊕ [ ix 0 ]) ≺ z → Stopped z
  stopped-fr {c} be lt = c ⊕ [ ix 1 ] ⊕ [ ix 0 ] , nothing , stop-fr be , tt , lt

  -- A branch's row as its reader shows it, never past the stop.
  live : ∀ b {l e} → H b l e → ¬ Stopped (l ⊕ [ sub (rb b) ])
  live b {l} h st with stopped-to st
  ... | (c , be , lt) with Bend.allEnd be b
  ...   | (l′ , h′ , le) = ≼-trans {l ⊕ [ sub (rb b) ]} {l′ ⊕ [ sub (rb b) ]} {c} (ord b h h′ (sub (rb b))) le
            (≺-trans {c} {c ⊕ [ ix 1 ] ⊕ [ ix 0 ]} {l ⊕ [ sub (rb b) ]} (≺-trans {c} {c ⊕ [ ix 1 ]} {c ⊕ [ ix 1 ] ⊕ [ ix 0 ]} (≺-ext c []) (≺-ext (c ⊕ [ ix 1 ]) [])) lt)

  takenO : Oᵒ
  takenO = takeWhile false going fedO

  -- WHAT THE SCAN READS.
  Src : EmissionSet M
  Src = TR (listC K n takenO (ρ N) q)

  data SrcRow : Pos → Ev M → Set where
    s-st  : ∀ zs → SrcRow (q ⊕ˡ zs) skip
    s-wt  : ∀ {k e} → Wt k e → Work e → SrcRow k e
    s-we  : ∀ {k} → Wt k end → SrcRow k skip
    s-br  : ∀ b {l e₀ e} → H b l e₀ → Work e₀ → e ≡ tagged b e₀ → SrcRow (l ⊕ [ sub (rb b) ]) e
    s-be  : ∀ b {l} → H b l end → SrcRow (l ⊕ [ sub (rb b) ]) skip
    s-hd  : ∀ {c} → Bend c → SrcRow (c ⊕ [ ix 0 ]) skip
    s-end : ∀ {c} → Bend c → SrcRow (c ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ last ]) end

  private
    three-to : ∀ {k e} → T₃ k e → Work e → SrcRow k e
    three-to x w with Br.mo-to x
    ... | Br.m-val i  = s-st (ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ix (toℕ i) ∷ ix 0 ∷ [])
    ... | Br.m-cl     = s-st (ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ last ∷ [])
    ... | Br.m-row i y w′ with br i
    ...   | (b , refl) with l-to b y
    ...     | (l , e₀ , h , refl , ee) = s-br b h (work-tagged {b = b} {e₀ = e₀} ee w′) ee
    three-to x w | Br.m-pass i y _ with br i
    ...   | (b , refl) with end-ln {b} (l-to b y)
    ...     | (l , h , refl) = s-be b h

    own-to : ∀ {k e} → Ow.CatRow k e → Work e → ¬ e ≡ out nothing → SrcRow k e
    own-to Ow.k-v₀         _ _  = s-st (ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ [])
    own-to Ow.k-v₁         _ _  = s-st (ix 1 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ [])
    own-to Ow.k-cl         _ _  = s-st (ix 1 ∷ ix 1 ∷ last ∷ [])
    own-to (Ow.k-lane y w) _ _  = three-to y w
    own-to (Ow.k-hand y)   _ _  = s-hd (bend-to y)
    own-to (Ow.k-out _)    _ nn = ⊥-elim (nn refl)

    -- The flatMap's own end lies past its stop.
    own-over : ∀ {k} → Ow.CatRow k end → Stopped k
    own-over y with own-end y
    ... | (c , be , refl) = stopped-fr {c} be (part-≺ (c ⊕ [ ix 1 ]) {ix 0} {last} [] [] refl)

    over-≼ : ∀ {k k′} → Stopped k → k ≼ k′ → Stopped k′
    over-≼ {k} {k′} (z , a , x , na , lt) le = z , a , x , na , ≺-≼-≺ {z} {k} {k′} lt le

    -- A row of the source the scan has not stopped before.
    fed-to : ∀ {k e} → F₀ k e → Work e → ¬ e ≡ out nothing → ¬ Stopped k → SrcRow k e
    fed-to x w nn ns with Fd.mo-to x
    ... | Fd.m-val i          = s-st (ix (toℕ i) ∷ ix 0 ∷ [])
    ... | Fd.m-cl             = s-st (last ∷ [])
    ... | Fd.m-row fz y _     = s-wt y w
    ... | Fd.m-row (fs fz) y _ = own-to (Ow.cat-to y) w nn
    ... | Fd.m-pass fz y _    = s-we y
    ... | Fd.m-pass (fs fz) y _ = ⊥-elim (ns (own-over (Ow.cat-to y)))

    fed-end : ∀ {k} → F₀ k end → Stopped k
    fed-end x with Fd.mo-to x
    ... | Fd.m-row _ _ ()
    ... | Fd.m-end _ _ ab with ab (fs fz)
    ...   | (k′ , y , le) = over-≼ (own-over (Ow.cat-to y)) le

    not-nothing : ∀ {k v} → F₀ k (out v) → T (going v) → ¬ _≡_ {A = Ev M} (out v) (out nothing)
    not-nothing _ g refl = g

  src-to : ∀ {k e} → Src k e → (∀ {r} → ¬ Wt k (pin r)) → SrcRow k e
  src-to x np with Equivalence.to (take-tr K n false going fedO (uρ N) q) x
  ... | TakeWhile.pass y g ns   = fed-to y tt (not-nothing y g) ns
  ... | TakeWhile.fail _ _ _ ()
  ... | TakeWhile.stop {a = just _} _ () _
  ... | TakeWhile.stop {a = nothing} y _ _ with stop-to y
  ...   | (c , be , refl) = s-end be
  src-to x np | TakeWhile.step y ns = fed-to y tt (λ ()) ns
  src-to x np | TakeWhile.tend y ns = ⊥-elim (ns (fed-end y))
  src-to x np | TakeWhile.left {q = k} y _ _ with Fd.mo-to y
  ... | Fd.m-row fz z _      = ⊥-elim (np z)
  ... | Fd.m-row (fs fz) z _ with Ow.cat-to z
  ...   | Ow.k-lane z′ _ = ⊥-elim (three-nopin z′)

  private
    taken : ∀ {k e} → TakeWhile.TakeT false going F₀ k e → Src k e
    taken = Equivalence.from (take-tr K n false going fedO (uρ N) q)

    b-in : ∀ b {l} e₀ → H b l e₀ → Work e₀ → F₀ (l ⊕ [ sub (rb b) ]) (tagged b e₀)
    b-in b e₀ h w = Fd.mo-fr (Fd.m-row (fs fz) (Ow.cat-fr (Ow.k-lane (Br.mo-fr (Br.m-row (at b) (l-fr b e₀ h) wt)) wt)) wt)
      where wt = tagged-work {b = b} e₀ w

  -- A branch's row is read as the source shows it; the stop ends it.
  val-fr : ∀ b {l x} → H b l (out x) → Src (l ⊕ [ sub (rb b) ]) (out (tag b x))
  val-fr b h = taken (TakeWhile.pass (b-in b (out _) h tt) tt (live b h))

  skip-fr : ∀ b {l e₀} → H b l e₀ → unpin e₀ ≡ skip → Src (l ⊕ [ sub (rb b) ]) skip
  skip-fr b {e₀ = skip}  h _ = taken (TakeWhile.step (b-in b skip h tt) (live b h))
  skip-fr b {e₀ = pin r} h _ = taken (TakeWhile.step (b-in b (pin r) h tt) (live b h))
  skip-fr b {e₀ = out _} h ()
  skip-fr b {e₀ = end}   h ()

  end-fr : ∀ {c} → Bend c → Src (c ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ last ]) end
  end-fr {c} be = taken (TakeWhile.stop (stop-fr be) tt λ st → let (c′ , be′ , lt) = stopped-to st in
    ≺-irrefl {c ⊕ [ ix 1 ] ⊕ [ ix 0 ]} (subst (λ z → (z ⊕ [ ix 1 ] ⊕ [ ix 0 ]) ≺ (c ⊕ [ ix 1 ] ⊕ [ ix 0 ])) (bend-one be′ be) lt))

  -- The three hots' ends give the branches' end, the last of them.
  bend-in : (∀ b → Σ Pos λ l → H b l end) → Σ Pos λ c → Bend c
  bend-in es = pick (≼-or-≻ (r outerB) (r laneB))
    where
      r : Branch → Pos
      r b = proj₁ (es b) ⊕ [ sub (rb b) ]

      by : ∀ b → r outerB ≼ r b → r laneB ≼ r b → r closeB ≼ r b → Bend (r b)
      by b x y z = record { isEnd = b , proj₁ (es b) , proj₂ (es b) , refl
        ; allEnd = λ { outerB → proj₁ (es outerB) , proj₂ (es outerB) , x ; laneB → proj₁ (es laneB) , proj₂ (es laneB) , y ; closeB → proj₁ (es closeB) , proj₂ (es closeB) , z } }

      pick : _ → Σ Pos λ c → Bend c
      pick (inj₁ le) with ≼-or-≻ (r laneB) (r closeB)
      ... | inj₁ le′ = _ , by closeB (≼-trans {r outerB} {r laneB} {r closeB} le le′) le′ (≼-refl {r closeB})
      ... | inj₂ gt  = _ , by laneB le (≼-refl {r laneB}) (≺→≼ {r closeB} {r laneB} gt)
      pick (inj₂ gt) with ≼-or-≻ (r outerB) (r closeB)
      ... | inj₁ le′ = _ , by closeB le′ (≼-trans {r laneB} {r outerB} {r closeB} (≺→≼ {r laneB} {r outerB} gt) le′) (≼-refl {r closeB})
      ... | inj₂ gt′ = _ , by outerB (≼-refl {r outerB}) (≺→≼ {r laneB} {r outerB} gt) (≺→≼ {r closeB} {r outerB} gt′)
