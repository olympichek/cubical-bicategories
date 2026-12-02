# Small set covers

A small set cover of a type is a surjection from a set in the same universe. `HasSetCover` asserts its mere existence, and `SetsCover1Types` asks for such a cover for every 1-type in that universe.

```agda
module Bicategories.Principles.SetCovers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)

private
  variable
    ℓ : Level

HasSetCover : Type ℓ → Type (ℓ-suc ℓ)
HasSetCover {ℓ = ℓ} A = ∥ Σ[ S ∈ hSet ℓ ] Σ[ p ∈ (S .fst → A) ] isSurjection p ∥₁

SetsCover1Types : (ℓ : Level) → Type (ℓ-suc ℓ)
SetsCover1Types ℓ = (A : Type ℓ) → isGroupoid A → HasSetCover A
```
