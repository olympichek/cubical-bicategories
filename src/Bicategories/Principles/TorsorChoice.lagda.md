# Torsor choice and set choice

Set choice applies directly to the underlying sets of torsors. In the other direction, torsor choice first gives excluded middle by applying it to the fibers of a Boolean quotient. Excluded middle then allows us to recover an element of each merely inhabited set from a point of the corresponding free-group torsor.

```agda
module Bicategories.Principles.TorsorChoice where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Axiom.ExcludedMiddle using (LEM)
open import Bicategories.Principles.SetChoice using (SetChoice; isPropSetChoice)
open import Bicategories.Principles.TorsorChoice.Base public
open import Bicategories.Principles.TorsorChoice.ExcludedMiddle public
  using (torsorChoice→ExcludedMiddle)
open import Bicategories.Principles.TorsorChoice.FreeGroup
  using (torsorChoiceWithLEM→setChoice)

torsorChoice→setChoice : ∀ {ℓ} → TorsorChoice ℓ → SetChoice ℓ
torsorChoice→setChoice tc =
  torsorChoiceWithLEM→setChoice (torsorChoice→ExcludedMiddle tc) tc

SetChoice≃TorsorChoice : ∀ {ℓ} → SetChoice ℓ ≃ TorsorChoice ℓ
SetChoice≃TorsorChoice = propBiimpl→Equiv isPropSetChoice isPropTorsorChoice
  setChoice→torsorChoice torsorChoice→setChoice

setChoice→ExcludedMiddle : ∀ {ℓ} → SetChoice ℓ → LEM ℓ
setChoice→ExcludedMiddle ac = torsorChoice→ExcludedMiddle (setChoice→torsorChoice ac)
```
