# Small completions of groupoids

Full faithfulness reflects invertible arrows, and a weak equivalence into a univalent category transports the groupoid property to its target. Thus ordinary completion restricts to groupoids. The computations below use univalent groupoids as the unrestricted target and strictly representable univalent groupoids as the strict fraction target.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Groupoids.Completion.Small where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Bicategories.Base using (Bicategory)
open import Bicategories.WeakBiequivalence.Base using (isWeakBiequivalence)
open import Bicategories.Localization.Base using (isLocalization)
open import Bicategories.Pseudofunctor.Base using (Pseudofunctor)
import Bicategories.Categories.Instances.RezkByHIT as HIT
import Bicategories.RezkCompletion.Construction.Small as Small
open import Bicategories.Principles.SetChoice using (SetChoice)
open import Bicategories.Principles.SetCovers using (SetsCover1Types)
open import Bicategories.Localization.Fractions.SmallLocalization using (module FractionsAt)
open import Bicategories.Localization.Fractions.Instances using (groupoids; strictGroupoids)
open import Bicategories.Instances.Groupoids using (UNIVGPD; STRICTGPD)
import Bicategories.Groupoids.Completion as G

module Groupoids (ℓ : Level) where
  open G.Computation {ℓ} HIT.smallCompletion HIT.isWeakEquivalenceUnit public
    using (canonical; fractionInclusion; fractionToRepresentable; strictFractions
          ; isWeakBiequivalenceInclusion≃SetChoice
          ; isWeakBiequivalenceCompletion≃SetChoice×SetsCover1Types)
  open G.Unrestricted {ℓ} HIT.smallCompletion HIT.isWeakEquivalenceUnit public
    using (ordinaryCompletion; fractions)

  isBiessentiallySurjectiveRepresentableInclusion≃SetsCover1Types =
    G.isBiessentiallySurjectiveRepresentableInclusion≃SetsCover1Types ℓ

  private
    module All = G.Unrestricted {ℓ} HIT.smallCompletion HIT.isWeakEquivalenceUnit
    module Strict = G.Computation {ℓ} HIT.smallCompletion HIT.isWeakEquivalenceUnit
    module Path = G.Paths {ℓ} HIT.smallCompletion HIT.isWeakEquivalenceUnit

  rezkFraction≡Univalent : Small.Rezk All.fractions ≡ UNIVGPD ℓ
  rezkFraction≡Univalent = Path.rezkFraction≡Univalent (Small.package All.fractions)

  rezkStrictFraction≡Representable : Small.Rezk Strict.strictFractions ≡ G.REPRUNIVGPD ℓ
  rezkStrictFraction≡Representable = Path.rezkStrictFraction≡Representable (Small.package Strict.strictFractions)

  setsCover1Types→rezkStrictFraction≡Univalent : SetsCover1Types ℓ
    → Small.Rezk Strict.strictFractions ≡ UNIVGPD ℓ
  setsCover1Types→rezkStrictFraction≡Univalent = Path.setsCover1Types→rezkStrictFraction≡Univalent
    (Small.package Strict.strictFractions)

  rezkStrict≡Univalent : SetChoice ℓ → SetsCover1Types ℓ → Small.Rezk (STRICTGPD ℓ) ≡ UNIVGPD ℓ
  rezkStrict≡Univalent = Path.rezkStrict≡Univalent (Small.package (STRICTGPD ℓ))

  fractionUnitPath : PathP (λ i → Pseudofunctor All.fractions (rezkFraction≡Univalent i))
    (Small.→Rezk All.fractions) All.fractionToUnivalent
  fractionUnitPath = Path.fractionUnitPath (Small.package All.fractions)

  strictFractionUnitPath : PathP (λ i → Pseudofunctor Strict.strictFractions (rezkStrictFraction≡Representable i))
    (Small.→Rezk Strict.strictFractions) Strict.fractionToRepresentable
  strictFractionUnitPath = Path.strictFractionUnitPath (Small.package Strict.strictFractions)

  strictFractionUnitPathUnderCovers : (cover : SetsCover1Types ℓ)
    → PathP (λ i → Pseudofunctor Strict.strictFractions (setsCover1Types→rezkStrictFraction≡Univalent cover i))
        (Small.→Rezk Strict.strictFractions) Strict.strictFractionToUnivalent
  strictFractionUnitPathUnderCovers = Path.strictFractionUnitPathUnderCovers (Small.package Strict.strictFractions)

  strictUnitPath : (choice : SetChoice ℓ) (cover : SetsCover1Types ℓ)
    → PathP (λ i → Pseudofunctor (STRICTGPD ℓ) (rezkStrict≡Univalent choice cover i))
        (Small.→Rezk (STRICTGPD ℓ)) Strict.canonical
  strictUnitPath = Path.strictUnitPath (Small.package (STRICTGPD ℓ))

  module FractionComparison = Path.FractionComparison (Small.package All.fractions)
  module StrictFractionComparison = Path.StrictFractionComparison (Small.package Strict.strictFractions)
  module StrictFractionComparisonUnderCovers =
    Path.StrictFractionComparisonUnderCovers (Small.package Strict.strictFractions)
  module StrictComparison = Path.StrictComparison (Small.package (STRICTGPD ℓ))

  private
    module A = FractionsAt (groupoids ℓ)
    module S = FractionsAt (strictGroupoids ℓ)

```

The same distinction applies to diagrams of groupoids. Localization classifies the diagrams that invert marked arrows, whereas the final theorem tests when the localization map from strict groupoids is itself a weak biequivalence. Its converse uses projections between strict groupoids to recover set choice.

```agda
  open G.Classification {ℓ} HIT.smallCompletion HIT.isWeakEquivalenceUnit
    A.smallLocalLocalization public
    using (restrictionToInverting; isWeakBiequivalenceRestriction; restrictionOnObjects;
           computedImagePath; computedImageUnitPath; module AnyPresentation)
  open G.StrictClassification {ℓ} HIT.smallCompletion HIT.isWeakEquivalenceUnit
    S.smallLocalLocalization public

  isWeakBiequivalenceLocalization≃SetChoice : ∀ {a b c} {L : Bicategory a b c}
    (J : Pseudofunctor (STRICTGPD ℓ) L) → isLocalization Strict.marked J
    → isWeakBiequivalence J ≃ SetChoice ℓ
  isWeakBiequivalenceLocalization≃SetChoice =
    G.isWeakBiequivalenceLocalization≃SetChoice {ℓ}
      HIT.smallCompletion HIT.isWeakEquivalenceUnit S.smallLocalization
```

## Families of groups

Using the small ordinary and bicategorical completions gives the four unit-compatible computations for families of groups and their saturation at the original universe profile.

```agda
open import Bicategories.Groupoids.Families.Base using (FAMGRP; skeletalInclusion)
open import Bicategories.Pseudofunctor.Composition using (_∘P_)
open import Bicategories.Groupoids.Saturation using (module FamilyMaps; module SaturatedMaps)

module Families (ℓ : Level) where
  open FamilyMaps {ℓ} HIT.smallCompletion HIT.isWeakEquivalenceUnit public
  open SaturatedMaps {ℓ} HIT.smallCompletion HIT.isWeakEquivalenceUnit public
  open G.SkeletalComparison {ℓ} HIT.smallCompletion HIT.isWeakEquivalenceUnit public

  private module Paths = G.SkeletalPaths {ℓ} HIT.smallCompletion HIT.isWeakEquivalenceUnit
  open Paths.FromFamilies (Small.package (FAMGRP ℓ)) public
  open Paths.FromSaturation (Small.package SatFamGrp) public

  module _ (ac : SetChoice ℓ) where
    private
      T = Small.package (FAMGRP ℓ)
      V = Small.package (STRICTGPD ℓ)

    rezkFamily≡RezkStrict : Small.Rezk (FAMGRP ℓ) ≡ Small.Rezk (STRICTGPD ℓ)
    rezkFamily≡RezkStrict = G.rezkFamily≡RezkStrict ac T V

    familyInclusionUnitPath : PathP (λ i → Pseudofunctor (FAMGRP ℓ) (rezkFamily≡RezkStrict i))
      (Small.→Rezk (FAMGRP ℓ)) (Small.→Rezk (STRICTGPD ℓ) ∘P skeletalInclusion)
    familyInclusionUnitPath = G.familyInclusionUnitPath ac T V
```
