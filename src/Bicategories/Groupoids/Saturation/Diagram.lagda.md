# The skeletal and strict completion diagrams

The two factorizations use the same completed homs. The upper square compares the inclusion of skeletal objects before and after the homs have been replaced. The next square compares the two interpretations of those homs in univalent groupoids. Its object actions agree because representability is a proposition.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Groupoids.Saturation.Diagram where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.PropositionalTruncation using (squash₁)
open import Cubical.Categories.Category
open import Cubical.Categories.Equivalence.WeakEquivalence
open import Bicategories.Pseudofunctor.Base
open import Bicategories.Pseudofunctor.Composition
open import Bicategories.Pseudofunctor.Path
open import Bicategories.WeakBiequivalence.Descent.Pullback
open import Bicategories.Categories.RezkCompletion using (RezkCompletion; unit)
open import Bicategories.Groupoids.Families.Base using (skeletalInclusion)
open import Bicategories.Groupoids.Completion.Maps
  using (module Computation; representableInclusion)
open import Bicategories.Groupoids.Saturation

open Pseudofunctor

imageInclusionTriangle : ∀ {ℓ}
  → representableInclusion ℓ ∘P splitToRepresentable ≡ splitInclusion
imageInclusionTriangle = compIdLeft splitInclusion

module Comparison {ℓ} (R : (C : Category ℓ ℓ) → RezkCompletion C ℓ ℓ)
  (weak : (C : Category ℓ ℓ) → isWeakEquivalence (unit (R C))) where
  open FamilyMaps R weak
  open SaturatedMaps R weak
  private module Strict = Computation R weak

  saturationSquare : saturatedToStrictFractions ∘P saturation
    ≡ Strict.fractionInclusion ∘P skeletalInclusion
  saturationSquare =
    compIdLeft (pull fst Strict.fractionInclusion) ∙
      sym (compositionPull fst Strict.fractionInclusion)

  private
    splitToRepresentableDirect = pull (saturatedToStrictFractions .F₀)
      Strict.fractionToRepresentable

    splitSide = splitToRepresentable ∘P saturatedToSplit

    splitObjectLine : splitSide .F₀ ≡ splitToRepresentableDirect .F₀
    splitObjectLine = funExt λ a → Σ≡Prop (λ _ → squash₁) refl

  interpretationSquare : splitToRepresentable ∘P saturatedToSplit
    ≡ Strict.fractionToRepresentable ∘P saturatedToStrictFractions
  interpretationSquare =
    pseudofunctorPath {F = splitSide} {G = splitToRepresentableDirect}
      splitObjectLine
      (λ i → compIdLeft splitToRepresentableDirect i .Fₕ)
      (λ i → compIdLeft splitToRepresentableDirect i .unit)
      (λ i {x} {y} {z} → compIdLeft splitToRepresentableDirect i .compositor {x} {y} {z})
    ∙ sym (compositionPull (saturatedToStrictFractions .F₀) Strict.fractionToRepresentable)

  splitTriangle : splitInclusion ∘P saturatedToSplit ≡ saturatedToUnivalent
  splitTriangle = compIdLeft saturatedToUnivalent

  representableTriangle : representableInclusion ℓ ∘P Strict.fractionToRepresentable
    ≡ Strict.strictFractionToUnivalent
  representableTriangle = compIdLeft Strict.strictFractionToUnivalent

  familyCompletionTriangle : familyCompletion ≡ Strict.canonical ∘P skeletalInclusion
  familyCompletionTriangle =
    cong (_∘P saturation)
      (sym (compositionPull (saturatedToStrictFractions .F₀) Strict.strictFractionToUnivalent))
    ∙ sym (compAssoc Strict.strictFractionToUnivalent saturatedToStrictFractions saturation)
    ∙ cong (Strict.strictFractionToUnivalent ∘P_) saturationSquare
    ∙ compAssoc Strict.strictFractionToUnivalent Strict.fractionInclusion skeletalInclusion

  splitFamilyCompletionTriangle : splitInclusion ∘P familyToSplit ≡ familyCompletion
  splitFamilyCompletionTriangle =
    compAssoc splitInclusion saturatedToSplit saturation
    ∙ cong (_∘P saturation) splitTriangle
```
