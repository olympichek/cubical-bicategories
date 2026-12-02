# Classifying types of skeletal presentations

The classifying type of a skeletal groupoid is the object 1-type of its small ordinary Rezk completion. A weak presentation of a path groupoid identifies that completion with the path groupoid. Conversely, an equivalence of object types identifies the two univalent groupoids and lets the completion unit serve as the weak presentation.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Groupoids.Decomposition.ClassifyingType where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence using (ua; pathToEquiv)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; squash₁; map)
open import Cubical.Categories.Category
open import Cubical.Categories.Equivalence.WeakEquivalence
open import Bicategories.Base using (Bicategory)
open import Bicategories.Categories.RezkCompletion
open import Bicategories.Categories.Instances.RezkByHIT
open import Bicategories.Instances.Groupoids
open import Bicategories.Categories.Presentation using (presentationPath)
open import Bicategories.Groupoids.OneTypes using (pathGroupoidOnObjects)
open import Bicategories.Principles.Splitting using (HasSplit)
open import Bicategories.Groupoids.Completion.Maps using (preservesGroupoids)
open import Bicategories.Groupoids.Skeletal.Base using (SkeletalStrictGpd)
open import Bicategories.Groupoids.Decomposition

private
  underlying : ∀ {ℓ} → SkeletalStrictGpd ℓ → Category ℓ ℓ
  underlying K = K .fst .fst .fst

  completedGroupoid : ∀ {ℓ} → SkeletalStrictGpd ℓ → Bicategory.Ob (UNIVGPD ℓ)
  completedGroupoid K =
    (completion r , univalent r) ,
    preservesGroupoids (unit r) (isWeakEquivalenceUnit (underlying K)) (univalent r) (K .fst .snd)
    where r = smallCompletion (underlying K)

classifyingType : ∀ {ℓ} → SkeletalStrictGpd ℓ → hGroupoid ℓ
classifyingType K = Category.ob (completion r) , isUnivalent.isGroupoid-ob (univalent r)
  where r = smallCompletion (underlying K)

module _ {ℓ} (X : hGroupoid ℓ) where
  private
    C = pathGroupoid X .fst .fst

    fromWeak : (K : SkeletalStrictGpd ℓ) → WeakEquivalence (underlying K) C
      → classifyingType K .fst ≃ X .fst
    fromWeak K w = pathToEquiv (cong Category.ob
      (presentationPath (underlying K) (smallCompletion (underlying K)) (pathGroupoid X .fst .snd)
        (WeakEquivalence.func w) (WeakEquivalence.isWeakEquiv w)))

    toWeak : (K : SkeletalStrictGpd ℓ) → classifyingType K .fst ≃ X .fst
      → WeakEquivalence (underlying K) C
    toWeak K e = subst (WeakEquivalence (underlying K)) target unitWeak
      where
      r = smallCompletion (underlying K)

      unitWeak : WeakEquivalence (underlying K) (completion r)
      unitWeak = weakEquivalence (unit r) (isWeakEquivalenceUnit (underlying K))

      target : completion r ≡ C
      target = cong (λ U → U .fst .fst)
        (sym (pathGroupoidOnObjects (completedGroupoid K))
        ∙ cong pathGroupoid (Σ≡Prop (λ _ → isPropIsGroupoid) (ua e)))

  classifyingPresentation≃weakPresentation :
    ∥ Σ[ K ∈ SkeletalStrictGpd ℓ ] (classifyingType K .fst ≃ X .fst) ∥₁
      ≃ HasSkeletalPresentation (pathGroupoid X)
  classifyingPresentation≃weakPresentation = propBiimpl→Equiv squash₁ squash₁
    (PT.map (λ (K , e) → K , toWeak K e))
    (PT.map (λ (K , w) → K , fromWeak K w))

  classifyingPresentation≃hasSplit :
    ∥ Σ[ K ∈ SkeletalStrictGpd ℓ ] (classifyingType K .fst ≃ X .fst) ∥₁
      ≃ HasSplit (X .fst)
  classifyingPresentation≃hasSplit = compEquiv classifyingPresentation≃weakPresentation
    (hasSkeletalPresentation≃hasSplit (pathGroupoid X))
```
