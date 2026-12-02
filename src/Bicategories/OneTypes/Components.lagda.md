# Connected components of 1-types

The set-truncation map presents a type as a family over its set of connected components. A section chooses a point in each component.

```agda
module Bicategories.OneTypes.Components where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua; ua→)
open import Cubical.Data.Sigma
open import Cubical.Functions.Fibration using (totalEquiv; fiberEquiv)
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.HITs.PropositionalTruncation as PT using ()
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂; ∣_∣₂; squash₂)

private
  variable
    ℓ : Level

Component : (X : Type ℓ) → ∥ X ∥₂ → Type ℓ
Component X = fiber (∣_∣₂ {A = X})

ComponentSection : Type ℓ → Type ℓ
ComponentSection X = (c : ∥ X ∥₂) → Component X c
```

## Decomposition into connected 1-types

The fiber over the component of a point $x$ is connected. For any $(y,p)$ in that fiber, effectiveness of set truncation turns $p$ into a mere path from $y$ to $x$. A path of the first coordinates determines a path in the fiber because the component equation is a proposition.

```agda
ConnectedOneType : (ℓ : Level) → Type (ℓ-suc ℓ)
ConnectedOneType ℓ = Σ[ X ∈ hGroupoid ℓ ] isContr ∥ X .fst ∥₂

ConnectedFamilies : (ℓ : Level) → Type (ℓ-suc ℓ)
ConnectedFamilies ℓ = Σ[ S ∈ hSet ℓ ] (S .fst → ConnectedOneType ℓ)

isConnectedComponent : (X : Type ℓ) (c : ∥ X ∥₂) → isContr ∥ Component X c ∥₂
isConnectedComponent X = ST.elim (λ _ → isProp→isSet isPropIsContr) λ x →
  ∣ x , refl ∣₂ , ST.elim (λ _ → isProp→isSet (squash₂ _ _)) λ (y , p) →
    PT.rec (squash₂ _ _) (λ q → cong ∣_∣₂ (Σ≡Prop (λ _ → squash₂ _ _) q))
      (Iso.fun ST.PathIdTrunc₀Iso (sym p))

componentsOf : hGroupoid ℓ → ConnectedFamilies ℓ
componentsOf (X , Xg) = (∥ X ∥₂ , squash₂) , λ c →
  (Component X c , isGroupoidΣ Xg (λ _ → isSet→isGroupoid (isProp→isSet (squash₂ _ _))))
  , isConnectedComponent X c

totalOneType : ConnectedFamilies ℓ → hGroupoid ℓ
totalOneType (S , Y) = (Σ[ s ∈ S .fst ] Y s .fst .fst)
  , isGroupoidΣ (isSet→isGroupoid (S .snd)) (λ s → Y s .fst .snd)

componentDecomposition : (X : Type ℓ) → X ≃ Σ ∥ X ∥₂ (Component X)
componentDecomposition X = totalEquiv ∣_∣₂
```

For a family of connected 1-types over a set $S$, the projection of the total space induces an equivalence from its set truncation to $S$. Its inverse sends $s$ to the center of the set truncation of the $s$-fiber, mapped into the components of the total space. Over this equivalence the component family recovers the original fibers.

```agda
module _ {ℓ} (Y : ConnectedFamilies ℓ) where
  private
    S = Y .fst
    A : S .fst → Type ℓ
    A s = Y .snd s .fst .fst
    T = totalOneType Y .fst
    project = ST.rec (S .snd) (fst {B = A})

    insert : (s : S .fst) → ∥ A s ∥₂ → ∥ T ∥₂
    insert s = ST.map (s ,_)

    back : S .fst → ∥ T ∥₂
    back s = insert s (Y .snd s .snd .fst)

  componentsOfTotal : ∥ T ∥₂ ≃ S .fst
  componentsOfTotal = isoToEquiv (iso project back section retract)
    where
    section : (s : S .fst) → project (back s) ≡ s
    section s = ST.elim {B = λ a → project (insert s a) ≡ s}
      (λ _ → isProp→isSet (S .snd _ _)) (λ _ → refl) (Y .snd s .snd .fst)

    retract : (c : ∥ T ∥₂) → back (project c) ≡ c
    retract = ST.elim (λ _ → isProp→isSet (squash₂ _ _))
      λ (s , a) → cong (insert s) (Y .snd s .snd .snd ∣ a ∣₂)

  private
    recoverFiber : (c : ∥ T ∥₂) → Component T c ≃ A (project c)
    recoverFiber c = compEquiv
      (Σ-cong-equiv-snd (λ t → congEquiv {x = ∣ t ∣₂} {y = c} componentsOfTotal))
      (fiberEquiv A (project c))

  componentsOfTotalFamily : componentsOf (totalOneType Y) ≡ Y
  componentsOfTotalFamily = ΣPathP
    (ΣPathPProp {B = λ _ → isSet} (λ _ → isPropIsSet) (ua componentsOfTotal)
     , ua→ {e = componentsOfTotal} λ c →
       Σ≡Prop (λ _ → isPropIsContr)
         (Σ≡Prop (λ _ → isPropIsGroupoid) (ua (recoverFiber c))))

oneTypes≃FamiliesOfConnectedOneTypes : hGroupoid ℓ ≃ ConnectedFamilies ℓ
oneTypes≃FamiliesOfConnectedOneTypes = isoToEquiv
  (iso componentsOf totalOneType componentsOfTotalFamily λ X →
    Σ≡Prop (λ _ → isPropIsGroupoid) (sym (ua (componentDecomposition (X .fst)))))
```

The chosen representatives give a surjection from the set of connected components.

```agda
componentSectionSurjection : {X : Type ℓ} (r : ComponentSection X)
  → isSurjection (λ c → r c .fst)
componentSectionSurjection r x = PT.map (λ p → ∣ x ∣₂ , p)
  (Iso.fun ST.PathIdTrunc₀Iso (r ∣ x ∣₂ .snd))
```
