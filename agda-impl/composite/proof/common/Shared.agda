{-# OPTIONS --safe --guardedness #-}

-- A SOURCE SHARED BY ITS OWN READERS: `connect s b`, subscribed at the
-- root.  The body's rows are the connect's; each reader the body holds
-- hears every row of the source past where it joined, one step under it.
-- So a body showing each of its source's rows once, under that row, is
-- its source.
module composite.proof.common.Shared where

open import Data.List using (List; []; _∷_; _++_; [_]; concatMap)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁺; ∈-concatMap⁺)
import Data.List.Relation.Unary.Any as Any
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

open import Tree using (connect)
open import denotation.Position using (Pos; Path; ix; sub; last; _⊕_; root; tick)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Den; DenEnv; hot; Proper; Few; shown; heard; ended;
  late; _≺_; _≼_; enter; ⟦_⟧; module Connect; module Connecting)
open import denotation.Laws using (inv-⟦⟧; good-cons)
open import denotation.Laws.Connect using (lawful; ok₀)
open import denotation.Laws.Modulus using (≼-or-≻; ≼-split; ≺-≼-≺; ≼-refl; ≺-irrefl; ≺-absurd)
open import denotation.Laws.Rejoined using (row-reach)
open import denotation.Laws.Worlds using (InvAt; Ok; Hots; GoodEnv; Lawful; _⊑_; ⊑-≼; ok-step; world-after)
open import denotation.Read using (Visible)
open import sobs.proof.common.Layers using (module EachLayer)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.proof.common.Merged using (reached)
open import composite.proof.common.Reading using (closed-at; seen; at-root; carries; module Total; module Elsewhere; ⊑-tick)
open import composite.proof.Runs using (_≈_)
open import composite.proof.common.Shifted using (Moved; delayed; under)
open import composite.proof.common.Strewn using (Strewn)
open import composite.proof.common.Transfer using (module Shift)

------------------------------------------------------------------------
-- A reader joined at `p`

module Ear {A : Set} {H : EmissionSet A} (law : Lawful H) (few-src : ∀ {q e} → H q e → Visible e → Few H q) (p : Pos) where
  Hears : EmissionSet A
  Hears = enter (hot H) p

  hears : ∀ {q e} → H q e → Visible e → p ≺ q → Hears (q ⊕ [ sub p ]) e
  hears {e = out a} x vi lt = shown x tt lt , row-reach law x (few-src x vi) lt {out a}
  hears {e = end}   x vi lt = ended x lt , row-reach law x (few-src x vi) lt {end}
  hears {e = skip}  _ () _
  hears {e = pin _} _ () _

  hears-strewn : ∀ {Base : Pos → Set} → (∀ {q e} → H q e → Base q) → ∀ {k e} → Hears k e → Strewn Base [ p ⊕ [ last ] ] [ [ sub p ] ] k
  hears-strewn b (shown x _ _ , _) = inj₂ (_ , b x , _ , here refl , refl)
  hears-strewn b (heard x _ , _)   = inj₂ (_ , b x , _ , here refl , refl)
  hears-strewn b (ended x _ , _)   = inj₂ (_ , b x , _ , here refl , refl)
  hears-strewn _ (late _ _ , _)          = inj₁ (here refl)

  heard-of : ∀ {k a} → Hears k (out a) → Σ Pos λ q → H q (out a) × p ≺ q × k ≡ q ⊕ [ sub p ]
  heard-of (shown x _ lt , _) = _ , x , lt , refl

  end-of : ∀ {k} → Hears k end → Σ Pos λ c → H c end × (p ≺ c × k ≡ c ⊕ [ sub p ] ⊎ c ≼ p × k ≡ p ⊕ [ last ])
  end-of (shown _ () _ , _)
  end-of (ended x lt , _) = _ , x , inj₁ (lt , refl)
  end-of (late x le , _)  = _ , x , inj₂ (le , refl)

module Shared {A B : Set} (s : Unbatched [] A) (b : Unbatched (A ∷ []) B) where
  -- Where the body is read, and the source.
  P R : Pos
  P = root ⊕ [ ix 0 ]
  R = root ⊕ [ ix 1 ]

  private
    D : Den A
    D = ⟦ plain s ⟧ []

    G : Den A → Den B
    G h = ⟦ plain b ⟧ (h ∷ [])

    Is = inv-⟦⟧ (plain s) [] (λ ())
    IG : ∀ {t} → Lawful t → _
    IG L = inv-⟦⟧ (plain b) (hot _ ∷ []) (good-cons L (λ ()))

  open Connect D G root public using (σ; β; ConnT; body; burst; echo; kept)

  -- The source as its readers have it.
  H : EmissionSet A
  H = Proper σ

  ρ : DenEnv (A ∷ [])
  ρ = hot H ∷ []

  law : Lawful H
  law = lawful {s = D} {F = G} Is IG root at-root

  good : GoodEnv ρ
  good = good-cons law (λ ())

  okP : Ok (Hots ρ) P
  okP = ok₀ {s = D} {F = G} Is IG root at-root

  okR : Ok (λ _ → ⊥) R
  okR = ok-step root at-root

  iσ : InvAt (λ _ → ⊥) R σ
  iσ = Is R okR

  open EachLayer {Y = A} [_] D R iσ public using (past-under; val-end)

  proper : ∀ {q e} → σ q e → Visible e → H q e
  proper x vi = proj₁ (seen (closed-at s okR) x vi)

  -- What lies before a row lies past everything the body does at once.
  from-R : ∀ {q e} → H q e → R ≺ q
  from-R (x , _) = world-after (InvAt.world iσ x) (InvAt.real iσ x)

  -- What a subscriber sees is the body's.
  of-body : ∀ {k e} → ConnT k e → Visible e → β k e
  of-body (Connecting.body x)       _ = x
  of-body (Connecting.burst _ _)    ()
  of-body (Connecting.echo _ _ _ _) ()
  of-body (Connecting.kept _ _ _ _) ()

  few-body : ∀ {v} → Few ConnT v → Few β v
  few-body (ks , h) = ks , λ x lt → h (Connecting.body x) lt

  fewσ : ∀ {q e} → H q e → Visible e → Few σ q
  fewσ (x , _) vi = proj₂ (seen (closed-at s okR) x vi)

  few-src : ∀ {q e} → H q e → Visible e → Few H q
  few-src x vi = let (ks , h) = fewσ x vi in ks , λ y lt → h (proj₁ y) lt

  -- One source row, or in the order of what lies under them.
  apart : ∀ {q e q′ e′} → H q e → H q′ e′ → ∀ {k k′} → q ⊑ k → q′ ⊑ k′ → k ≺ k′ → q ≺ q′ ⊎ q ≡ q′
  apart {q} {q′ = q′} (x , _) (x′ , _) {k} {k′} (ys , refl) (_ , refl) lt = go (≼-or-≻ q q′)
    where
      go : q ≼ q′ ⊎ q′ ≺ q → q ≺ q′ ⊎ q ≡ q′
      go (inj₁ le)  = ≼-split {q} {q′} le
      go (inj₂ gt) = ⊥-elim (≺-absurd {k} {k′} lt (≺-≼-≺ {k′} {q} {k} (past-under x′ x gt _) (⊑-≼ {q} {k} (ys , refl))))

  -- Where the source has a row.
  Sources : Pos → Set
  Sources y = Σ (Ev A) (σ y)

  -- The connect's rows are the body's, and one under each source row.
  strewn-conn : ∀ {fs ps} → (∀ {k e} → β k e → Strewn Sources fs ps k) → ∀ {k e} → ConnT k e → Strewn Sources fs ([ ix 0 ] ∷ ps) k
  strewn-conn sb (Connecting.body x) = sink (sb x)
    where
      sink : ∀ {fs ps k} → Strewn Sources fs ps k → Strewn Sources fs ([ ix 0 ] ∷ ps) k
      sink (inj₁ i)                     = inj₁ i
      sink (inj₂ (y , b , zs , i , eq)) = inj₂ (y , b , zs , there i , eq)
  strewn-conn sb (Connecting.burst x _)    = inj₂ (_ , (_ , x) , _ , here refl , refl)
  strewn-conn sb (Connecting.echo x _ _ _) = inj₂ (_ , (_ , x) , _ , here refl , refl)
  strewn-conn sb (Connecting.kept x _ _ _) = inj₂ (_ , (_ , x) , _ , here refl , refl)

  -- Whatever else a source row causes, few rows lie before it.
  few-near : ∀ {X : Set} {t : EmissionSet X} (fixed : List Pos) (paths : List Path)
           → (∀ {k e} → t k e → Strewn Sources fixed paths k)
           → ∀ {q e} → H q e → Visible e → ∀ ys → Few t (q ⊕ ys)
  few-near fixed paths lay {q} h@(x , _) vi ys = fixed ++ concatMap (λ y → L.map (y ⊕_) paths) (q ∷ ks) , λ y lt → place lt (lay y)
    where
      ks = proj₁ (fewσ h vi)

      place : ∀ {k} → k ≺ (q ⊕ ys) → Strewn Sources fixed paths k
            → k ∈ fixed ++ concatMap (λ y → L.map (y ⊕_) paths) (q ∷ ks)
      place _ (inj₁ i)                            = ∈-++⁺ˡ i
      place lt (inj₂ (y , (_ , x′) , zs , i , refl)) = ∈-++⁺ʳ fixed (∈-concatMap⁺ (λ y → L.map (y ⊕_) paths) (Any.map (λ { refl → ∈-map⁺ (y ⊕_) i }) (near (≼-or-≻ y q))))
        where
          near : y ≼ q ⊎ q ≺ y → y ∈ q ∷ ks
          near (inj₁ le) = side (≼-split {y} {q} le)
            where
              side : y ≺ q ⊎ y ≡ q → y ∈ q ∷ ks
              side (inj₁ yq) = there (proj₂ (fewσ h vi) x′ yq)
              side (inj₂ eq) = here eq
          near (inj₂ qy) = ⊥-elim (≺-absurd {y ⊕ zs} {q ⊕ ys} lt (≺-≼-≺ {q ⊕ ys} {y} {y ⊕ zs} (past-under x x′ qy ys) (⊑-≼ {y} {y ⊕ zs} (zs , refl))))

-- A BODY SHOWING EACH ROW OF ITS SOURCE ONCE, under that row, is it.
module Follow {A : Set} (s : Unbatched [] A) (b : Unbatched (A ∷ []) A) (open Shared s b)
              (spot : Pos → Ev A → Pos) (below : ∀ q e → q ⊑ spot q e)
              (from : ∀ {k e} → ConnT k e → Visible e → Σ Pos λ q → H q e × k ≡ spot q e)
              (to : ∀ {q e} → H q e → Visible e → ConnT (spot q e) e)
              (few : ∀ {q e} → H q e → Visible e → ∀ ys → Few ConnT (q ⊕ ys)) where
  private
    X = events (connect s b)

    At : Pos → Pos → Set
    At k k′ = Σ (Ev A) λ e → Σ Pos λ q → H q e × Moved root R k′ q × k ≡ spot q e

    fwd : ∀ {k e} → X k e → Visible e → Σ Pos λ k′ → At k k′ × events s k′ e
    fwd {e = e} (x , _) vi = go (from x vi)
      where
        go : (Σ Pos λ q → H q e × _ ≡ spot q e) → Σ Pos λ k′ → At _ k′ × events s k′ e
        go (q , h , eq) = let (k′ , m , y) = Elsewhere.from-there s at-root okR (proj₁ h) vi in k′ , (e , q , h , m , eq) , y

    bwd : ∀ {k′ e} → events s k′ e → Visible e → Σ Pos λ k → At k k′ × X k e
    bwd {k′} {e} y vi = go (Elsewhere.to-there s at-root okR y vi)
      where
        go : (Σ Pos λ q → Moved root R k′ q × σ q e) → Σ Pos λ k → At k k′ × X k e
        go (q , m , x) = spot q e , (e , q , proper x vi , m , refl) , reached near (≼-refl {spot q e}) (to (proper x vi) vi)
          where
            near : Few ConnT (spot q e)
            near = let (ys , eq) = below q e in subst (Few ConnT) (sym eq) (few (proper x vi) vi ys)

    ord : ∀ {k k′ l l′} → At k k′ → At l l′ → (k ≺ l → k′ ≺ l′) × (k′ ≺ l′ → k ≺ l)
    ord {k} {k′} {l} {l′} (e , q , h , m , refl) (e′ , q′ , h′ , m′ , refl) = (λ lt → up {k′} {l′} (proj₂ cmp) lt (apart h h′ (below q e) (below q′ e′) lt)) , λ lt → down (proj₁ cmp lt) (below q e)
      where
        cmp = Shift.cmp (under root R) m m′

        same : ∀ {q′ e′} → H q e → H q′ e′ → spot q e ≺ spot q′ e′ → q ≡ q′ → ⊥
        same x x′ lt refl with Lawful.func law x x′
        ... | refl = ≺-irrefl {spot q e} lt

        up : ∀ {k′ l′} → (q ≺ q′ → k′ ≺ l′) → spot q e ≺ spot q′ e′ → q ≺ q′ ⊎ q ≡ q′ → k′ ≺ l′
        up f _ (inj₁ lt)  = f lt
        up _ lt (inj₂ eq) = ⊥-elim (same h h′ lt eq)

        down : q ≺ q′ → q ⊑ spot q e → spot q e ≺ spot q′ e′
        down lt (ys , eq) = subst (_≺ spot q′ e′) (sym eq) (≺-≼-≺ {q ⊕ ys} {q′} {spot q′ e′} (past-under (proj₁ h) (proj₁ h′) lt ys) (⊑-≼ {q′} {spot q′ e′} (below q′ e′)))

    on-time : ∀ {k k′} → At k k′ → tick k ≡ tick k′
    on-time (e , q , _ , m , refl) = let (_ , a , b) = delayed m in trans (⊑-tick (below q e)) (trans b (sym a))

    module T = Total fwd bwd ord

  follows : connect s b ≈ s
  follows = carries (connect s b) s on-time T.there-on , carries s (connect s b) (λ m → sym (on-time m)) T.back-on
