# Loops and deloopings of groups

The delooping of a group is the object type of the Rezk completion of its one-object category. We use path concatenation for multiplication in the loop group.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.OneTypes.Delooping where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Foundations.Path using (Square≃doubleComp)
open import Cubical.Foundations.Univalence using (ua; ua-gluePath)
open import Cubical.Functions.Surjection
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.HITs.PropositionalTruncation as PT using (map)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂; ∣_∣₂; squash₂; PathIdTrunc₀Iso)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.GroupPath using (uaGroup)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Isomorphism using (F-Iso; ⋆Iso)
open import Cubical.Categories.RezkCompletion.Construction using (module RezkByHIT)
open import Bicategories.OneTypes.Components using (ConnectedOneType)

open Category hiding (_∘_)
open Functor

PointedConnectedOneType : (ℓ : Level) → Type (ℓ-suc ℓ)
PointedConnectedOneType ℓ = Σ[ X ∈ ConnectedOneType ℓ ] X .fst .fst

PointedMap : ∀ {ℓ} → PointedConnectedOneType ℓ → PointedConnectedOneType ℓ → Type ℓ
PointedMap (X , x) (Y , y) = Σ[ f ∈ (X .fst .fst → Y .fst .fst) ] f x ≡ y

loopGroup : ∀ {ℓ} → PointedConnectedOneType ℓ → Group ℓ
loopGroup ((X , _) , x) =
  makeGroup refl _∙_ sym (X .snd x x) assoc
    (λ p → sym (rUnit p)) (λ p → sym (lUnit p)) rCancel lCancel

oneObject : ∀ {ℓ} → Group ℓ → Category ℓ ℓ
oneObject {ℓ} G .ob = Unit* {ℓ}
oneObject G .Hom[_,_] _ _ = G .fst
oneObject G .id = GroupStr.1g (G .snd)
oneObject G ._⋆_ = GroupStr._·_ (G .snd)
oneObject G .⋆IdL f = GroupStr.·IdL (G .snd) f
oneObject G .⋆IdR f = GroupStr.·IdR (G .snd) f
oneObject G .⋆Assoc f g h = sym (GroupStr.·Assoc (G .snd) f g h)
oneObject G .isSetHom = GroupStr.is-set (G .snd)

module _ {ℓ} (G : Group ℓ) where
  private module R = RezkByHIT (oneObject G)

  delooping : PointedConnectedOneType ℓ
  delooping = ((R.RezkOb , R.squash) , connected) , R.inc tt*
    where
    connected : isContr ∥ R.RezkOb ∥₂
    connected .fst = ∣ R.inc tt* ∣₂
    connected .snd = ST.elim (λ _ → isProp→isSet (squash₂ _ _))
      (R.elimProp (λ _ → squash₂ _ _) λ _ → refl)

  private
    arrow : {x y : Unit* {ℓ}} → G .fst → CatIso (oneObject G) x y
    arrow a = a , isiso (GroupStr.inv (G .snd) a)
      (GroupStr.·InvL (G .snd) a) (GroupStr.·InvR (G .snd) a)

  loopDeloopingEquiv : GroupEquiv G (loopGroup delooping)
  loopDeloopingEquiv = carrier , makeIsGroupHom λ a b →
    cong R.inc-ua (CatIso≡ {C = oneObject G} _ _ refl) ∙ R.inc-⋆ (arrow a) (arrow b)
    where
    rezkArrow : G .fst → CatIso R.Rezk (R.inc tt*) (R.inc tt*)
    rezkArrow = F-Iso {F = R.→Rezk} ∘ arrow

    carrier : G .fst ≃ (R.inc tt* ≡ R.inc tt*)
    carrier = R.inc-ua ∘ arrow , subst isEquiv (funExt agrees) (snd e)
      where
      e = compEquiv
        (isoToEquiv (iso rezkArrow fst
          (λ f → CatIso≡ {C = R.Rezk} _ f refl) (λ _ → refl)))
        (isoToEquiv (iso (R.RezkIsoToPath _ _) pathToIso
          (R.RezkIsoToPathη _ _) (R.RezkIsoToPathβ _ _)))

      agrees : (a : G .fst) → e .fst a ≡ R.inc-ua (arrow a)
      agrees a = cong R.inc-ua (CatIso≡ {C = oneObject G} _ _ refl)

  module _ (Y : PointedConnectedOneType ℓ) (h : GroupHom G (loopGroup Y)) where
    private
      y = Y .snd

    deloopMap : PointedMap delooping Y
    deloopMap = R.rec (Y .fst .fst .snd) (λ _ → y) (λ f → h .fst (fst f))
      (λ f g → invEq (Square≃doubleComp (h .fst (fst f))
        (h .fst (fst (⋆Iso f g))) refl (h .fst (fst g)))
        (sym (IsGroupHom.pres· (h .snd) (fst f) (fst g)))) , refl

    deloopMapβ : (a : G .fst) →
      cong (fst deloopMap) (fst (fst loopDeloopingEquiv) a) ≡ h .fst a
    deloopMapβ _ = refl

```

For a pointed connected 1-type $X$, the identity homomorphism on its loop group induces a pointed map $B\Omega X \to X$. It is an embedding because it induces an equivalence on loops and the groupoid quotient lets us test this on the generator. It is surjective by connectedness of $X$.

```agda
deloopingLoopPath : ∀ {ℓ} (Y : PointedConnectedOneType ℓ) → delooping (loopGroup Y) ≡ Y
deloopingLoopPath Y i = connectedPath i , basepointPath i
  where
  G = loopGroup Y
  module R = RezkByHIT (oneObject G)
  d = deloopMap G Y (idGroupHom {G = G}) .fst
  y = Y .snd

  embedding : isEmbedding d
  embedding = R.elimProp₂ (λ _ _ → isPropIsEquiv _) λ _ _ →
    second-in-isEquiv-comp→isEquiv (loopDeloopingEquiv G .fst .fst) (cong d)
      (λ a → a) (loopDeloopingEquiv G .fst .snd) (idIsEquiv _)
      (funExt λ a → deloopMapβ G Y idGroupHom a)

  surjection : isSurjection d
  surjection z = PT.map (λ p → R.inc tt* , p)
    (Iso.fun ST.PathIdTrunc₀Iso (sym (Y .fst .snd .snd ∣ y ∣₂) ∙ Y .fst .snd .snd ∣ z ∣₂))

  e : R.RezkOb ≃ Y .fst .fst .fst
  e = d , isEmbedding×isSurjection→isEquiv (embedding , surjection)

  connectedPath : (delooping G .fst) ≡ Y .fst
  connectedPath = Σ≡Prop (λ _ → isPropIsContr)
    (Σ≡Prop (λ _ → isPropIsOfHLevel 3) (ua e))

  basepointPath : PathP (λ i → connectedPath i .fst .fst) (delooping G .snd) y
  basepointPath = ua-gluePath e refl

groups≃pointedConnectedOneTypes : ∀ {ℓ} → Group ℓ ≃ PointedConnectedOneType ℓ
groups≃pointedConnectedOneTypes = isoToEquiv
  (iso delooping loopGroup deloopingLoopPath (λ G → sym (uaGroup (loopDeloopingEquiv G))))
```
