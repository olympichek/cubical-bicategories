# Skeletal strict groupoids

A groupoid is skeletal when every arrow identifies its endpoints. This condition is a proposition when its objects form a set. The hom-set at a single object can still contain many automorphisms.

```agda
module Bicategories.Groupoids.Skeletal.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Categories.Category
open import Bicategories.Base using (Bicategory)
open import Bicategories.Instances.Groupoids using (STRICTGPD)

isSkeletal : ∀ {o h} (C : Category o h) → Type (ℓ-max o h)
isSkeletal C = (x y : Category.ob C) → C [ x , y ] → x ≡ y

isPropIsSkeletal : ∀ {o h} {C : Category o h} → isSet (Category.ob C)
  → isProp (isSkeletal C)
isPropIsSkeletal s = isPropΠ3 λ x y _ → s x y

SkeletalStrictGpd : (ℓ : Level) → Type (ℓ-suc ℓ)
SkeletalStrictGpd ℓ = Σ (Bicategory.Ob (STRICTGPD ℓ)) λ G → isSkeletal (G .fst .fst)
```
