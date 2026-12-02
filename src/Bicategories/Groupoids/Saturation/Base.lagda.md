# Saturating the homs of families of groups

Reindex the strict fraction bicategory along the inclusion of skeletal objects. The resulting hom from a family presented by $A$ to one presented by $B$ is the category of functors $RA\to RB$ and natural transformations. Ordinary Rezk completion sends functors $A\to B$ into this hom.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Groupoids.Saturation.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
open import Cubical.Categories.Category
open import Cubical.Categories.Equivalence.WeakEquivalence
open import Bicategories.Base using (Bicategory)
open import Bicategories.Pseudofunctor.Base using (Pseudofunctor)
open import Bicategories.Pseudofunctor.Properties using (compPseudofunctor)
open import Bicategories.WeakBiequivalence.Base
open import Bicategories.Equivalence using (idAdjointEquivalence)
open import Bicategories.FullSubbicategory using (reindex; inclusion)
open import Bicategories.Instances.Groupoids
open import Bicategories.Categories.RezkCompletion using (RezkCompletion; unit)
open import Bicategories.Groupoids.Families.Base using (FAMGRP)
open import Bicategories.Groupoids.Completion.Maps using (module Computation)
open import Bicategories.WeakBiequivalence.Descent.Pullback using (pull)

module FamilyMaps {ℓ} (R : (C : Category ℓ ℓ) → RezkCompletion C ℓ ℓ)
  (weak : (C : Category ℓ ℓ) → isWeakEquivalence (unit (R C))) where
  private
    module Strict = Computation R weak
    F = Strict.fractionInclusion
    index : Bicategory.Ob (FAMGRP ℓ) → Bicategory.Ob Strict.strictFractions
    index a = Pseudofunctor.F₀ Strict.fractionInclusion (a .fst)

  SATFAMGRP : Bicategory (ℓ-suc ℓ) ℓ ℓ
  SATFAMGRP = reindex Strict.strictFractions index

  saturation : Pseudofunctor (FAMGRP ℓ) SATFAMGRP
  saturation .Pseudofunctor.F₀ a = a
  saturation .Pseudofunctor.Fₕ x y = F .Pseudofunctor.Fₕ (x .fst) (y .fst)
  saturation .Pseudofunctor.unit x = F .Pseudofunctor.unit (x .fst)
  saturation .Pseudofunctor.compositor {x} {y} {z} =
    F .Pseudofunctor.compositor {x .fst} {y .fst} {z .fst}
  saturation .Pseudofunctor.compositor-natural {x} {y} {z} =
    F .Pseudofunctor.compositor-natural {x .fst} {y .fst} {z .fst}
  saturation .Pseudofunctor.leftUnitor-law {x} {y} =
    F .Pseudofunctor.leftUnitor-law {x .fst} {y .fst}
  saturation .Pseudofunctor.rightUnitor-law {x} {y} =
    F .Pseudofunctor.rightUnitor-law {x .fst} {y .fst}
  saturation .Pseudofunctor.associator-law {v} {x} {y} {z} =
    F .Pseudofunctor.associator-law {v .fst} {x .fst} {y .fst} {z .fst}

  saturatedToStrictFractions : Pseudofunctor SATFAMGRP Strict.strictFractions
  saturatedToStrictFractions = inclusion Strict.strictFractions index

  saturatedToUnivalent : Pseudofunctor SATFAMGRP (UNIVGPD ℓ)
  saturatedToUnivalent = pull index Strict.strictFractionToUnivalent

  familyCompletion : Pseudofunctor (FAMGRP ℓ) (UNIVGPD ℓ)
  familyCompletion = compPseudofunctor saturatedToUnivalent saturation

  localSaturatedToUnivalent : isLocallyWeakEquivalence saturatedToUnivalent
  localSaturatedToUnivalent x y .isWeakEquivalence.fullfaith _ _ = idIsEquiv _
  localSaturatedToUnivalent x y .isWeakEquivalence.esssurj f = ∣ f , idCatIso ∣₁

  localFamilyCompletion≃localSaturation :
    isLocallyWeakEquivalence familyCompletion ≃ isLocallyWeakEquivalence saturation
  localFamilyCompletion≃localSaturation =
    propBiimpl→Equiv (isPropΠ2 λ _ _ → isPropIsWeakEquivalence)
      (isPropΠ2 λ _ _ → isPropIsWeakEquivalence)
      (λ w x y → record { fullfaith = isWeakEquivalence.fullfaith (w x y)
                        ; esssurj = isWeakEquivalence.esssurj (w x y) })
      (λ w x y → record { fullfaith = isWeakEquivalence.fullfaith (w x y)
                        ; esssurj = isWeakEquivalence.esssurj (w x y) })

  saturationBiessentiallySurjective : isBiessentiallySurjective saturation
  saturationBiessentiallySurjective a = ∣ a , idAdjointEquivalence SATFAMGRP a ∣₁
```
