# Choice, covers and splitting

Choice for set-indexed families of 1-types has two decompositions. It is equivalent to set choice together with set covers of 1-types, and to torsor choice together with splitting of connected components. The [presheaf countermodels](Countermodels.lagda.md) separate splitting from set choice and set covers from splitting.

```agda
module Bicategories.Principles.Relationships where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; idEquiv)
open import Cubical.Data.Sigma using (_×_; ≃-×)
open import Bicategories.Principles.SetChoice public using (SetChoice)
open import Bicategories.Principles.SetCovers public using (HasSetCover; SetsCover1Types)
open import Bicategories.Principles.OneTypeChoice public
  using (OneTypeChoice; setChoice×setsCover1Types≃oneTypeChoice)
open import Bicategories.Principles.Splitting public
  using (HasSplit; Split₁; ConnectedChoice; split≃connectedChoice;
         hasSplit→hasSetCover; split→setsCover1Types; oneTypeChoice→split;
         oneTypeChoice≃choice×covers; choice×covers≃choice×split;
         oneTypeChoice≃choice×split)
open import Bicategories.Principles.TorsorChoice public
  using (TorsorChoice; SetChoice≃TorsorChoice; setChoice→torsorChoice;
         torsorChoice→setChoice; torsorChoice→ExcludedMiddle; setChoice→ExcludedMiddle)

choice×covers≃torsorChoice×split : ∀ {ℓ}
  → (SetChoice ℓ × SetsCover1Types ℓ) ≃ (TorsorChoice ℓ × Split₁ ℓ)
choice×covers≃torsorChoice×split =
  choice×covers≃choice×split ∙ₑ ≃-× SetChoice≃TorsorChoice (idEquiv _)

oneTypeChoice≃torsorChoice×split : ∀ {ℓ} → OneTypeChoice ℓ ≃ (TorsorChoice ℓ × Split₁ ℓ)
oneTypeChoice≃torsorChoice×split = oneTypeChoice≃choice×covers ∙ₑ choice×covers≃torsorChoice×split
```
