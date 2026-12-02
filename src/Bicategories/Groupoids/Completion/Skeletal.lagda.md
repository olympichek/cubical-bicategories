# Computing the Rezk completion of families of groups

Saturating the homs gives all functors between the completed families. Its bicategorical completion therefore consists of precisely the split univalent groupoids. For families with their original functors, torsor choice supplies the lifts needed for the same computation.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Groupoids.Completion.Skeletal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Equivalence.WeakEquivalence using (isWeakEquivalence)
open import Bicategories.Pseudofunctor.Base using (Pseudofunctor)
open import Bicategories.Pseudofunctor.Composition using (_∘P_)
open import Bicategories.Instances.Groupoids
open import Bicategories.Groupoids.Families.Base
open import Bicategories.Groupoids.Saturation
open import Bicategories.Groupoids.SkeletalInclusion
  using (isWeakBiequivalenceSkeletalInclusion≃SetChoice)
open import Bicategories.Groupoids.Completion.SkeletalMaps public
open import Bicategories.Principles.Splitting using (Split₁; split→setsCover1Types)
open import Bicategories.Principles.SetChoice using (SetChoice)
open import Bicategories.Principles.SetCovers using (SetsCover1Types)
open import Bicategories.Principles.TorsorChoice using (TorsorChoice; torsorChoice→setChoice)
open import Bicategories.Categories.RezkCompletion using (RezkCompletion; unit)
open import Bicategories.WeakBiequivalence.Base
import Bicategories.RezkCompletion.Base as RC₂
open import Bicategories.RezkCompletion.Comparison using (criterionPath; criterionUnitPath)
import Bicategories.RezkCompletion.Construction.Properties as RC

module SkeletalPaths {ℓ} (R : (C : Category ℓ ℓ) → RezkCompletion C ℓ ℓ)
  (weak : (C : Category ℓ ℓ) → isWeakEquivalence (unit (R C))) where
  private
    module M = FamilyMaps R weak
    module S = SaturatedMaps R weak
    module C = SkeletalComparison R weak
    Fam = FAMGRP ℓ
    U = UNIVGPD ℓ
    Split = SPLITUNIVGPD ℓ

  module FromSaturation (T : RC₂.RezkCompletion M.SatFamGrp (ℓ-suc ℓ) ℓ ℓ) where
    rezkSaturatedFamily≡SplitUnivalent : RC₂.RezkCompletion.completion T ≡ Split
    rezkSaturatedFamily≡SplitUnivalent = criterionPath T S.saturatedToSplit
      (isUnivalentSplit ℓ) S.isWeakBiequivalenceSaturatedToSplit

    saturatedFamilyUnitPath : PathP (λ i → Pseudofunctor M.SatFamGrp
      (rezkSaturatedFamily≡SplitUnivalent i)) (RC₂.RezkCompletion.unit T) S.saturatedToSplit
    saturatedFamilyUnitPath = criterionUnitPath T S.saturatedToSplit (isUnivalentSplit ℓ)
      S.isWeakBiequivalenceSaturatedToSplit

    module _ (split : Split₁ ℓ) where
      private w = S.split→isWeakBiequivalenceSaturatedToUnivalent split

      rezkSaturatedFamily≡UnivalentUnderSplit : RC₂.RezkCompletion.completion T ≡ U
      rezkSaturatedFamily≡UnivalentUnderSplit =
        criterionPath T M.saturatedToUnivalent isUnivalentUNIVGPD w

      saturatedFamilyUnitPathUnderSplit : PathP (λ i → Pseudofunctor M.SatFamGrp
        (rezkSaturatedFamily≡UnivalentUnderSplit i)) (RC₂.RezkCompletion.unit T) M.saturatedToUnivalent
      saturatedFamilyUnitPathUnderSplit =
        criterionUnitPath T M.saturatedToUnivalent isUnivalentUNIVGPD w

  module FromFamilies (T : RC₂.RezkCompletion Fam (ℓ-suc ℓ) ℓ ℓ) where
    module _ (tc : TorsorChoice ℓ) where
      private w = S.torsorChoice→isWeakBiequivalenceFamilyToSplit tc

      rezkFamily≡SplitUnivalentUnderChoice : RC₂.RezkCompletion.completion T ≡ Split
      rezkFamily≡SplitUnivalentUnderChoice =
        criterionPath T S.familyToSplit (isUnivalentSplit ℓ) w

      familyToSplitUnitPath : PathP (λ i → Pseudofunctor Fam
        (rezkFamily≡SplitUnivalentUnderChoice i)) (RC₂.RezkCompletion.unit T) S.familyToSplit
      familyToSplitUnitPath = criterionUnitPath T S.familyToSplit (isUnivalentSplit ℓ) w

    module _ (ac : SetChoice ℓ) (cover : SetsCover1Types ℓ) where
      private w = invEq C.isWeakBiequivalenceFamilyCompletion≃SetChoice×SetsCover1Types (ac , cover)

      rezkFamily≡Univalent : RC₂.RezkCompletion.completion T ≡ U
      rezkFamily≡Univalent = criterionPath T M.familyCompletion isUnivalentUNIVGPD w

      familyUnitPath : PathP (λ i → Pseudofunctor Fam (rezkFamily≡Univalent i))
        (RC₂.RezkCompletion.unit T) M.familyCompletion
      familyUnitPath = criterionUnitPath T M.familyCompletion isUnivalentUNIVGPD w

    module _ (split : Split₁ ℓ) (tc : TorsorChoice ℓ) where
      rezkFamily≡UnivalentUnderSplitAndTorsorChoice : RC₂.RezkCompletion.completion T ≡ U
      rezkFamily≡UnivalentUnderSplitAndTorsorChoice =
        rezkFamily≡Univalent (torsorChoice→setChoice tc) (split→setsCover1Types split)

      familyUnitPathUnderSplitAndTorsorChoice : PathP (λ i → Pseudofunctor Fam
        (rezkFamily≡UnivalentUnderSplitAndTorsorChoice i)) (RC₂.RezkCompletion.unit T) M.familyCompletion
      familyUnitPathUnderSplitAndTorsorChoice =
        familyUnitPath (torsorChoice→setChoice tc) (split→setsCover1Types split)
```

The converse uses compatibility with the unit. Transporting the weak biequivalence of the completion unit along a path of targets and units makes the canonical comparison a weak biequivalence. The object and hom criteria then recover splitting and torsor choice.

```agda
    CompatibleFamilyCompletion : Type _
    CompatibleFamilyCompletion = ∥ Σ[ p ∈ RC₂.RezkCompletion.completion T ≡ U ]
      PathP (λ i → Pseudofunctor Fam (p i)) (RC₂.RezkCompletion.unit T) M.familyCompletion ∥₁

    compatibleFamilyCompletion≃Split×TorsorChoice :
      CompatibleFamilyCompletion ≃ (Split₁ ℓ × TorsorChoice ℓ)
    compatibleFamilyCompletion≃Split×TorsorChoice =
      propBiimpl→Equiv squash₁ (isPropIsWeakBiequivalence M.familyCompletion)
        (PT.rec (isPropIsWeakBiequivalence M.familyCompletion) (λ (p , q) →
          transport (λ i → isWeakBiequivalence {D = p i} (q i)) (RC.isWeakBiequivalenceUnit T)))
        (λ w → ∣ criterionPath T M.familyCompletion isUnivalentUNIVGPD w ,
                   criterionUnitPath T M.familyCompletion isUnivalentUNIVGPD w ∣₁)
      ∙ₑ C.isWeakBiequivalenceFamilyCompletion≃Split×TorsorChoice
```

Set choice also compares the two strict sources directly. The resulting equality takes the family completion unit to the strict groupoid completion unit composed with the skeletal inclusion, at any common output profile.

```agda
module _ {ℓ o h c} (ac : SetChoice ℓ) (T : RC₂.RezkCompletion (FAMGRP ℓ) o h c)
  (V : RC₂.RezkCompletion (STRICTGPD ℓ) o h c) where
  private w = invEq isWeakBiequivalenceSkeletalInclusion≃SetChoice ac

  rezkFamily≡RezkStrict : RC₂.RezkCompletion.completion T ≡ RC₂.RezkCompletion.completion V
  rezkFamily≡RezkStrict = RC.invariance skeletalInclusion w T V

  familyInclusionUnitPath : PathP (λ i → Pseudofunctor (FAMGRP ℓ) (rezkFamily≡RezkStrict i))
    (RC₂.RezkCompletion.unit T) (RC₂.RezkCompletion.unit V ∘P skeletalInclusion)
  familyInclusionUnitPath = RC.invarianceUnitPath skeletalInclusion w T V
```
