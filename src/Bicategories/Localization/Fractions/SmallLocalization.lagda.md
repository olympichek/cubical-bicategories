# Localization for the small ordinary Rezk completion

Cubical’s construction supplies a weak equivalence $C\to RC$ at the original universe level. Apply the universal property of fractions to this family of units. It gives localization both for arbitrary test targets and for locally univalent test targets.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Localization.Fractions.SmallLocalization where

open import Cubical.Foundations.Prelude using (Level; fst)
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Equivalence.WeakEquivalence using (isWeakEquivalence)
open import Bicategories.Categories.RezkCompletion using (RezkCompletion; unit)
import Bicategories.Categories.Instances.RezkByHIT as HIT
open import Bicategories.Localization.Fractions.Base using (CategoryClass)
open import Bicategories.Localization.Fractions.Classification using
  (SmallLocalization; SmallArbitraryLocalization)
open import Bicategories.Localization.Fractions.UniversalProperty using (module UniversalProperty)

module FractionsAt {ℓ p : Level} (P : CategoryClass ℓ p) where
  private
    complete : (A : Category ℓ ℓ) → RezkCompletion A ℓ ℓ
    complete = HIT.smallCompletion

    weak : (A : Category ℓ ℓ) → isWeakEquivalence (unit (complete A))
    weak = HIT.isWeakEquivalenceUnit

    module U = UniversalProperty P (λ x → complete (x .fst)) (λ x → weak (x .fst))

  opaque
    smallLocalization : SmallArbitraryLocalization P complete
    smallLocalization = U.smallLocalization

    smallLocalLocalization : SmallLocalization P complete
    smallLocalLocalization = U.smallLocalLocalization
```
