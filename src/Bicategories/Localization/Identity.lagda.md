# Localization at arrows with inverses

If every marked arrow comes with inverse data, the identity pseudofunctor is a localization. An inverting diagram extends by itself. On transformations and modifications, restriction along the identity agrees with the identity functor over the unit laws for pseudofunctor composition.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Localization.Identity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.HITs.PropositionalTruncation.Base
open import Cubical.Categories.Functor
open import Cubical.Categories.Equivalence.Base
open import Cubical.Categories.NaturalTransformation using (pathToNatIso)
open import Bicategories.Base
open import Bicategories.Equivalence
open import Bicategories.Pseudofunctor.Base
open import Bicategories.Pseudofunctor.Properties
open import Bicategories.Pseudofunctor.Composition
open import Bicategories.PseudonaturalTransformation.Base
open import Bicategories.PseudonaturalTransformation.Identity
open import Bicategories.PseudonaturalTransformation.Restriction
open import Bicategories.Modification.Base
open import Bicategories.Localization.Base

private
  module _ {a b c d e f} {B : Bicategory a b c} {D : Bicategory d e f}
    (F G : Pseudofunctor B D) where
    open Functor
    open Modification
    open PseudonaturalTransformation

    PF = compIdRight F
    PG = compIdRight G
    restrict = restrictionFunctor (idPseudofunctor B) {F} {G}

    transLine : (α : PseudonaturalTransformation F G)
      → PathP (λ i → PseudonaturalTransformation (PF i) (PG i)) (restrict ⟅ α ⟆) α
    transLine α i .component = α .component
    transLine α i .naturality = α .naturality
    transLine α i .laws = isProp→PathP
      (λ j → isPropTransformationLaws (PF j) (PG j) (α .component) (α .naturality))
      ((restrict ⟅ α ⟆) .laws) (α .laws) i

    modLine : ∀ {α β} (m : Modification {F = F} {G} α β)
      → PathP (λ i → Modification (transLine α i) (transLine β i)) (restrict ⟪ m ⟫) m
    modLine m i .at x = m .at x
    modLine m i .square f = m .square f

    line : PathP (λ i → Functor (transformationCategory F G)
      (transformationCategory (PF i) (PG i))) restrict Id
    line i .F-ob α = transLine α i
    line i .F-hom m = modLine m i
    line i .F-id {x = α} = isProp→PathP (λ j → isSetModification _ _
      (modLine (identityModification α) j) (identityModification (transLine α j)))
      (restrict .F-id {α}) refl i
    line i .F-seq m n = isProp→PathP (λ j → isSetModification _ _
      (modLine (composeModification m n) j) (composeModification (modLine m j) (modLine n j)))
      (restrict .F-seq m n) refl i

    opaque
      restrictionEquivalence : isEquivalence restrict
      restrictionEquivalence = transport (λ i → isEquivalence (line (~ i)))
        ∣ record { invFunc = Id ; η = pathToNatIso (sym F-rUnit)
                 ; ε = pathToNatIso F-rUnit } ∣₁

module _ {a b c w} {B : Bicategory a b c} (W : Marking B w) where
  identityLocalization : Inverts W (idPseudofunctor B) → isLocalization W (idPseudofunctor B)
  identityLocalization inverse _ _ _ .isLocalizationAt.inverts = inverse
  identityLocalization inverse _ _ _ .isLocalizationAt.extends D F _ = ∣ F ,
    subst (λ G → Σ[ α ∈ PseudonaturalTransformation G F ] PointwiseInverse α)
      (sym (compIdRight F)) (identityTransformation F , λ x →
        AdjointStructure.dataOfInverse (idAdjointEquivalence D (Pseudofunctor.F₀ F x) .snd)) ∣₁
  identityLocalization inverse _ _ _ .isLocalizationAt.transformations D F G =
    restrictionEquivalence F G
```
