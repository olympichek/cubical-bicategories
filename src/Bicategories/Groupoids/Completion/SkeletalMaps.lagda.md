# The canonical comparison from families of groups

For the completion pseudofunctor from skeletal strict groupoids, a weak biequivalence requires two choices. Every univalent groupoid must merely have a skeletal presentation, and every functor between two completions must merely lift. The object condition gives splitting and the hom condition gives torsor choice.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Groupoids.Completion.SkeletalMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Equivalence.WeakEquivalence using (isWeakEquivalence)
open import Bicategories.Principles.Relationships using
  (Split₁; TorsorChoice; SetChoice; SetsCover1Types; OneTypeChoice;
   choice×covers≃torsorChoice×split; oneTypeChoice≃choice×covers)
open import Bicategories.Groupoids.MorphismLifting using (module Lifting)
open import Bicategories.Groupoids.Saturation
open import Bicategories.Categories.RezkCompletion using (RezkCompletion; unit)
open import Bicategories.WeakBiequivalence.Base

module SkeletalComparison {ℓ} (R : (C : Category ℓ ℓ) → RezkCompletion C ℓ ℓ)
  (weak : (C : Category ℓ ℓ) → isWeakEquivalence (unit (R C))) where
  private module M = FamilyMaps R weak
  private module S = SaturatedMaps R weak
  private module L = Lifting R weak

  isWeakBiequivalenceFamilyCompletion≃Split×TorsorChoice :
    isWeakBiequivalence M.familyCompletion ≃ (Split₁ ℓ × TorsorChoice ℓ)
  isWeakBiequivalenceFamilyCompletion≃Split×TorsorChoice =
    ≃-× L.localFamilyCompletion≃torsorChoice S.isBiessentiallySurjectiveFamilyCompletion≃Split
    ∙ₑ Σ-swap-≃

  isWeakBiequivalenceFamilyCompletion≃SetChoice×SetsCover1Types :
    isWeakBiequivalence M.familyCompletion ≃ (SetChoice ℓ × SetsCover1Types ℓ)
  isWeakBiequivalenceFamilyCompletion≃SetChoice×SetsCover1Types =
    isWeakBiequivalenceFamilyCompletion≃Split×TorsorChoice ∙ₑ Σ-swap-≃
    ∙ₑ invEquiv choice×covers≃torsorChoice×split

  isWeakBiequivalenceFamilyCompletion≃OneTypeChoice :
    isWeakBiequivalence M.familyCompletion ≃ OneTypeChoice ℓ
  isWeakBiequivalenceFamilyCompletion≃OneTypeChoice =
    isWeakBiequivalenceFamilyCompletion≃SetChoice×SetsCover1Types
    ∙ₑ invEquiv oneTypeChoice≃choice×covers
```
