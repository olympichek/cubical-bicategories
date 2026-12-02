# Splitting the set-truncation map

A 1-type splits if it merely admits a section of its set-truncation map. The splitting principle asserts that every 1-type splits.

```agda
module Bicategories.Principles.Splitting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; ∣_∣₁; squash₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂; ∣_∣₂; squash₂)
open import Bicategories.OneTypes.Components using
  (ComponentSection; ConnectedFamilies; componentsOf; totalOneType;
   componentsOfTotalFamily; componentSectionSurjection)
open import Bicategories.Principles.SetChoice using (SetChoice; isPropSetChoice)
open import Bicategories.Principles.SetCovers using (HasSetCover; SetsCover1Types)
open import Bicategories.Principles.OneTypeChoice
  using (OneTypeChoice; setChoice×setsCover1Types≃oneTypeChoice)

private
  variable
    ℓ : Level

HasSplit : Type ℓ → Type ℓ
HasSplit X = ∥ ComponentSection X ∥₁

Split₁ : (ℓ : Level) → Type (ℓ-suc ℓ)
Split₁ ℓ = (X : Type ℓ) → isGroupoid X → HasSplit X

isPropSplit₁ : isProp (Split₁ ℓ)
isPropSplit₁ = isPropΠ2 λ _ _ → squash₁
```

## Splitting, covers and choice

Connected choice supplies representatives in the component family of any 1-type. Conversely, splitting applied to the total space of a connected family supplies a section of that family through the decomposition equivalence.

```agda
private
  FamilySection : ConnectedFamilies ℓ → Type ℓ
  FamilySection (S , Y) = (s : S .fst) → Y s .fst .fst

ConnectedChoice : (ℓ : Level) → Type (ℓ-suc ℓ)
ConnectedChoice ℓ = (Y : ConnectedFamilies ℓ) → ∥ FamilySection Y ∥₁

split≃connectedChoice : Split₁ ℓ ≃ ConnectedChoice ℓ
split≃connectedChoice = propBiimpl→Equiv isPropSplit₁ (isPropΠ λ _ → squash₁)
  (λ split Y → subst (λ F → ∥ FamilySection F ∥₁) (componentsOfTotalFamily Y)
    (split (totalOneType Y .fst) (totalOneType Y .snd)))
  (λ choose X g → choose (componentsOf (X , g)))

hasSplit→hasSetCover : {X : Type ℓ} → HasSplit X → HasSetCover X
hasSplit→hasSetCover = PT.map λ r →
  (_ , squash₂) , (λ c → r c .fst) , componentSectionSurjection r

split→setsCover1Types : Split₁ ℓ → SetsCover1Types ℓ
split→setsCover1Types split X g = hasSplit→hasSetCover (split X g)

oneTypeChoice→split : OneTypeChoice ℓ → Split₁ ℓ
oneTypeChoice→split ac X g =
  ac (∥ X ∥₂ , squash₂) (λ c → componentsOf (X , g) .snd c .fst)
    (ST.elim (λ _ → isProp→isSet squash₁) (λ x → ∣ x , refl ∣₁))

oneTypeChoice≃choice×covers : OneTypeChoice ℓ ≃ (SetChoice ℓ × SetsCover1Types ℓ)
oneTypeChoice≃choice×covers = invEquiv setChoice×setsCover1Types≃oneTypeChoice

choice×covers≃choice×split : (SetChoice ℓ × SetsCover1Types ℓ) ≃ (SetChoice ℓ × Split₁ ℓ)
choice×covers≃choice×split = propBiimpl→Equiv
  (isProp× isPropSetChoice (isPropΠ2 λ _ _ → squash₁))
  (isProp× isPropSetChoice isPropSplit₁)
  (λ p → p .fst , oneTypeChoice→split (setChoice×setsCover1Types≃oneTypeChoice .fst p))
  (λ (ac , split) → ac , split→setsCover1Types split)

oneTypeChoice≃choice×split : OneTypeChoice ℓ ≃ (SetChoice ℓ × Split₁ ℓ)
oneTypeChoice≃choice×split = compEquiv oneTypeChoice≃choice×covers choice×covers≃choice×split
```
