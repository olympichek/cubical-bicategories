# The bicategory of skeletal groupoids

The full subbicategory of strict groupoids on skeletal objects inherits ordinary functors and natural transformations as its arrows and 2-cells.

```agda
module Bicategories.Groupoids.Families.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Algebra.Group.Base using (Group)
open import Bicategories.Base using (Bicategory)
open import Bicategories.FullSubbicategory using (FullSubbicategory; inclusion)
open import Bicategories.Instances.Groupoids using (STRICTGPD)
open import Bicategories.Pseudofunctor.Base using (Pseudofunctor)
open import Bicategories.Groupoids.Skeletal.Base

FamGrp : (ℓ : Level) → Type (ℓ-suc ℓ)
FamGrp ℓ = Σ[ S ∈ hSet ℓ ] (S .fst → Group ℓ)

FAMGRP : (ℓ : Level) → Bicategory (ℓ-suc ℓ) ℓ ℓ
FAMGRP ℓ = FullSubbicategory (STRICTGPD ℓ) (λ K → isSkeletal (K .fst .fst))

skeletalInclusion : ∀ {ℓ} → Pseudofunctor (FAMGRP ℓ) (STRICTGPD ℓ)
skeletalInclusion {ℓ} = inclusion (STRICTGPD ℓ) fst
```
