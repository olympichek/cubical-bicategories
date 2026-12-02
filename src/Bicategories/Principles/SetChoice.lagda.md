# Set choice

For a family of sets $Y(s)$ indexed by a set $S$, the principle $\mathrm{AC}_0$ used here has the form

$$
\left(\prod_{s:S}\lVert Y(s)\rVert\right)\;\longrightarrow\;\left\lVert\prod_{s:S}Y(s)\right\rVert.
$$

The outer truncation means that the conclusion is the mere existence of a simultaneous choice.

```agda
module Bicategories.Principles.SetChoice where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; squash₁)

SetChoice : (ℓ : Level) → Type (ℓ-suc ℓ)
SetChoice ℓ = (S : hSet ℓ) (Y : fst S → hSet ℓ)
  → ((s : fst S) → ∥ fst (Y s) ∥₁) → ∥ ((s : fst S) → fst (Y s)) ∥₁

isPropSetChoice : ∀ {ℓ} → isProp (SetChoice ℓ)
isPropSetChoice = isPropΠ3 λ _ _ _ → squash₁
```
