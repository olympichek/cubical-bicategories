# Small completions of categories

On unrestricted fractions, ordinary completion reaches every univalent category. For strict fractions its image consists of the univalent categories that merely admit a weak equivalence from a category with a set of objects. The two paths below with names beginning `rezkFraction` and `rezkStrictFraction` identify the corresponding bicategorical completions.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Categories.Completion.Small where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq)
open import Bicategories.Base using (Bicategory)
open import Bicategories.WeakBiequivalence.Base using (isWeakBiequivalence)
open import Bicategories.Localization.Base using (isLocalization)
open import Bicategories.Pseudofunctor.Base using (Pseudofunctor)
import Bicategories.Categories.Instances.RezkByHIT as HIT
import Bicategories.RezkCompletion.Construction.Small as Small
open import Bicategories.Principles.SetChoice using (SetChoice)
open import Bicategories.Principles.SetCovers using (SetsCover1Types)
open import Bicategories.Localization.Fractions.SmallLocalization using (module FractionsAt)
open import Bicategories.Localization.Fractions.Source using (module Source)
open import Bicategories.Localization.Fractions.Base using (allCategories; strictCategories)
open import Bicategories.Principles.OneTypeChoice using
  (OneTypeChoice; setChoice×setsCover1Types≃oneTypeChoice)
open import Bicategories.Instances.Categories using (UNIVCAT; STRICTCAT; isUnivalentUNIVCAT)
open import Bicategories.Categories.Reflection using (module Biadjunction)
import Bicategories.Categories.Completion as C
import Bicategories.RezkCompletion.Base as RC₂
open import Bicategories.RezkCompletion.Criterion using (makeIsRezkCompletion)
open import Bicategories.RezkCompletion.Construction.Properties using (isWeakBiequivalenceUnit)

module OrdinaryBiadjunction (ℓ : Level) = Biadjunction {ℓ} HIT.smallCompletion

module Categories (ℓ : Level) where
  open C.Computation {ℓ} HIT.smallCompletion HIT.isWeakEquivalenceUnit public
    using (canonical; fractionInclusion; fractionToRepresentable; strictFractions
          ; isWeakBiequivalenceInclusion≃SetChoice
          ; isWeakBiequivalenceCompletion≃SetChoice×SetsCover1Types)
  open C.Unrestricted {ℓ} HIT.smallCompletion public using (ordinaryCompletion; fractions)

  isBiessentiallySurjectiveRepresentableInclusion≃SetsCover1Types =
    C.isBiessentiallySurjectiveRepresentableInclusion≃SetsCover1Types ℓ

  private
    module All = C.Unrestricted {ℓ} HIT.smallCompletion
    module Strict = C.Computation {ℓ} HIT.smallCompletion HIT.isWeakEquivalenceUnit
    module Path = C.Paths {ℓ} HIT.smallCompletion HIT.isWeakEquivalenceUnit

  rezkFraction≡Univalent : Small.Rezk All.fractions ≡ UNIVCAT ℓ
  rezkFraction≡Univalent = Path.rezkFraction≡Univalent (Small.package All.fractions)

  rezkStrictFraction≡Representable : Small.Rezk Strict.strictFractions ≡ C.REPRUNIVCAT ℓ
  rezkStrictFraction≡Representable = Path.rezkStrictFraction≡Representable (Small.package Strict.strictFractions)

```

A surjection from a set onto the object 1-type supplies a strict presentation. If sets cover 1-types, the strict fraction result therefore reaches all univalent categories. Completing strict categories directly also calls for set choice, which supplies lifts of functors.

```agda
  setsCover1Types→rezkStrictFraction≡Univalent : SetsCover1Types ℓ
    → Small.Rezk Strict.strictFractions ≡ UNIVCAT ℓ
  setsCover1Types→rezkStrictFraction≡Univalent = Path.setsCover1Types→rezkStrictFraction≡Univalent
    (Small.package Strict.strictFractions)

  rezkStrict≡Univalent : SetChoice ℓ → SetsCover1Types ℓ → Small.Rezk (STRICTCAT ℓ) ≡ UNIVCAT ℓ
  rezkStrict≡Univalent = Path.rezkStrict≡Univalent (Small.package (STRICTCAT ℓ))

```

The equalities also identify maps. For example, `fractionUnitPath` transports the universal map into the small Rezk completion to the pseudofunctor interpreting fractions in univalent categories. Its type is a dependent path because the codomain varies along the computed equality.

```agda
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
    → PathP (λ i → Pseudofunctor (STRICTCAT ℓ) (rezkStrict≡Univalent choice cover i))
        (Small.→Rezk (STRICTCAT ℓ)) Strict.canonical
  strictUnitPath = Path.strictUnitPath (Small.package (STRICTCAT ℓ))

  module FractionComparison = Path.FractionComparison (Small.package All.fractions)
  module StrictFractionComparison = Path.StrictFractionComparison (Small.package Strict.strictFractions)
  module StrictFractionComparisonUnderCovers =
    Path.StrictFractionComparisonUnderCovers (Small.package Strict.strictFractions)
  module StrictComparison = Path.StrictComparison (Small.package (STRICTCAT ℓ))

  private
    module A = FractionsAt (allCategories ℓ)
    module S = FractionsAt (strictCategories ℓ)

```

Restrict diagrams on the computed target along ordinary completion. Localization identifies the resulting diagrams as those sending the marked weak equivalences to adjoint equivalences. For a localization $J$ of strict categories, weakness of $J$ itself is equivalent to set choice.

```agda
  allLocalization : isLocalization All.marked All.allFractionInclusion
  allLocalization i j k = All.arbitraryFractionInclusion (A.smallLocalization i j k)

  open C.Classification {ℓ} HIT.smallCompletion HIT.isWeakEquivalenceUnit
    A.smallLocalLocalization public
    using (restrictionToInverting; isWeakBiequivalenceRestriction; restrictionOnObjects;
           computedImagePath; computedImageUnitPath; module AnyPresentation)
  open C.StrictClassification {ℓ} HIT.smallCompletion HIT.isWeakEquivalenceUnit
    S.smallLocalLocalization public

  isWeakBiequivalenceLocalization≃SetChoice : ∀ {a b c} {L : Bicategory a b c}
    (J : Pseudofunctor (STRICTCAT ℓ) L) → isLocalization (Source.marked (strictCategories ℓ)) J
    → isWeakBiequivalence J ≃ SetChoice ℓ
  isWeakBiequivalenceLocalization≃SetChoice =
    C.isWeakBiequivalenceLocalization≃SetChoice {ℓ}
      HIT.smallCompletion HIT.isWeakEquivalenceUnit S.smallLocalization

```

### When ordinary completion is the bicategorical Rezk completion

The canonical pseudofunctor from strict categories to univalent categories exhibits its target as their Rezk completion exactly when $\mathrm{AC}_1$ holds at level $\ell$. In the forward direction every Rezk completion unit is a weak biequivalence. In the reverse direction the weak-unit criterion gives the universal property for univalent test bicategories at all universe levels.

```agda
  isWeakBiequivalenceCompletion≃OneTypeChoice :
    isWeakBiequivalence canonical ≃ OneTypeChoice ℓ
  isWeakBiequivalenceCompletion≃OneTypeChoice =
    isWeakBiequivalenceCompletion≃SetChoice×SetsCover1Types ∙ₑ setChoice×setsCover1Types≃oneTypeChoice

  isRezkCompletion→oneTypeChoice : RC₂.isRezkCompletion canonical → OneTypeChoice ℓ
  isRezkCompletion→oneTypeChoice universal = isWeakBiequivalenceCompletion≃OneTypeChoice .fst
    (isWeakBiequivalenceUnit {B = STRICTCAT ℓ}
      (record { completion = UNIVCAT ℓ ; unit = canonical ; isCompletion = universal }))

  oneTypeChoice→isRezkCompletion : OneTypeChoice ℓ → RC₂.isRezkCompletion canonical
  oneTypeChoice→isRezkCompletion ac = makeIsRezkCompletion canonical isUnivalentUNIVCAT
    (invEq isWeakBiequivalenceCompletion≃OneTypeChoice ac)
```
