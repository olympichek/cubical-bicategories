# Set-indexed choice for 1-types

Write $\mathrm{AC}_1$ for the assertion that a set-indexed family of merely inhabited small 1-types merely has a section. It implies set choice by restriction to set fibers. Applied to the fibers of $X\to\pi_0 X$, it gives a representative of each component under truncation. Those representatives cover $X$ because equality in $\pi_0 X$ is mere equality in $X$.

```agda
module Bicategories.Principles.OneTypeChoice where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Functions.Surjection using (_↠_; compSurjection)
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂; ∣_∣₂; squash₂)
open import Bicategories.Principles.SetChoice using (SetChoice; isPropSetChoice)
open import Bicategories.Principles.SetCovers using (SetsCover1Types)

OneTypeChoice : (ℓ : Level) → Type (ℓ-suc ℓ)
OneTypeChoice ℓ = (S : hSet ℓ) (Y : fst S → hGroupoid ℓ)
  → ((s : fst S) → ∥ fst (Y s) ∥₁) → ∥ ((s : fst S) → fst (Y s)) ∥₁

private
  choiceForComponents : ∀ {ℓ} → OneTypeChoice ℓ → SetsCover1Types ℓ
  choiceForComponents ac X groupoidX = PT.map cover
    (ac components (λ c → component c , groupoidComponent c)
      (ST.elim (λ _ → isProp→isSet squash₁) (λ x → ∣ x , refl ∣₁)))
    where
    components = ∥ X ∥₂ , squash₂
    component = fiber (∣_∣₂ {A = X})

    groupoidComponent : (c : ∥ X ∥₂) → isGroupoid (component c)
    groupoidComponent c = isGroupoidΣ groupoidX
      (λ x → isSet→isGroupoid (isProp→isSet (squash₂ ∣ x ∣₂ c)))

    cover : ((c : ∥ X ∥₂) → component c) → Σ[ S ∈ hSet _ ] (fst S ↠ X)
    cover r = components , (λ c → r c .fst) , λ x →
      PT.map (λ p → ∣ x ∣₂ , p) (Iso.fun ST.PathIdTrunc₀Iso (r ∣ x ∣₂ .snd))
```

Conversely, for a family $Y$ over a set $S$, its total space is a 1-type. Cover it by a set $T$. The composite $T\to\sum_s Y(s)\to S$ is a surjection between sets, so set choice gives a mere section. Composing with the cover gives the required dependent section of $Y$.

```agda
private
  choiceFromCover : ∀ {ℓ} → SetChoice ℓ × SetsCover1Types ℓ → OneTypeChoice ℓ
  choiceFromCover (ac , covers) S Y inhabited =
    PT.rec squash₁ choose (covers Total (isGroupoidΣ (isSet→isGroupoid (snd S))
      (λ s → Y s .snd)))
    where
    Total = Σ[ s ∈ fst S ] fst (Y s)

    project : Total ↠ fst S
    project = fst , λ s → PT.map (λ y → (s , y) , refl) (inhabited s)

    choose : Σ[ T ∈ hSet _ ] (fst T ↠ Total) → ∥ ((s : fst S) → fst (Y s)) ∥₁
    choose (T , p) = PT.map descend
      (ac S (λ s → fiber q s , isSetΣSndProp (snd T) (λ t → snd S (q t) s)) surj)
      where
      q = compSurjection p project .fst
      surj = compSurjection p project .snd

      descend : ((s : fst S) → fiber q s) → (s : fst S) → fst (Y s)
      descend r s = subst (λ t → fst (Y t)) (r s .snd) (p .fst (r s .fst) .snd)

setChoice×setsCover1Types≃oneTypeChoice : ∀ {ℓ}
  → (SetChoice ℓ × SetsCover1Types ℓ) ≃ OneTypeChoice ℓ
setChoice×setsCover1Types≃oneTypeChoice = propBiimpl→Equiv
  (isProp× isPropSetChoice (isPropΠ2 λ _ _ → squash₁)) (isPropΠ3 λ _ _ _ → squash₁)
  choiceFromCover λ ac →
    (λ S Y → ac S (λ s → Y s .fst , isSet→isGroupoid (Y s .snd))) , choiceForComponents ac
```
