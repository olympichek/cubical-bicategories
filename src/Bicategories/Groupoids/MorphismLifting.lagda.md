# Lifting morphisms between completed skeletal groupoids

Ordinary completion is locally fully faithful. Torsor choice lifts functors by choosing paths from the images of their skeletal representatives to the given image objects. Conversely, testing local essential surjectivity on a discrete source and the skeletal presentation of a family of torsors gives a simultaneous choice of torsor points.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Groupoids.MorphismLifting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Data.Bool using (true; false)
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Equivalence.WeakEquivalence
open import Cubical.Categories.Instances.Functors
open import Bicategories.Base using (Bicategory)
open import Bicategories.Pseudofunctor.Base using (Pseudofunctor)
open import Bicategories.WeakBiequivalence.Base
open import Bicategories.Categories.RezkCompletion
open import Bicategories.Categories.WeakEquivalence using (weakComposite)
open import Bicategories.Principles.SetChoice using (SetChoice)
open import Bicategories.Categories.Reflection.Base
open import Bicategories.Groupoids.Completion.Maps using (module Computation)
open import Bicategories.Groupoids.Families.Base
open import Bicategories.Groupoids.Saturation.Base
open import Bicategories.Groupoids.MorphismLifting.Sufficiency
open import Bicategories.Groupoids.MorphismLifting.Torsors
open import Bicategories.Principles.TorsorChoice

open Category
open Functor

module Lifting {ℓ} (R : (C : Category ℓ ℓ) → RezkCompletion C ℓ ℓ)
  (weak : (C : Category ℓ ℓ) → isWeakEquivalence (unit (R C))) where
  open FamilyMaps R weak using (familyCompletion) public

  private
    cat : Bicategory.Ob (FAMGRP ℓ) → Category ℓ ℓ
    cat a = a .fst .fst .fst

    module Strict = Computation R weak

  localFamilyCompletionFullyFaithful :
    (a b : Bicategory.Ob (FAMGRP ℓ))
    → isFullyFaithful (Pseudofunctor.Fₕ familyCompletion a b)
  localFamilyCompletionFullyFaithful a b =
    Strict.isFullyFaithfulFractionInclusion (fst a) (fst b)

  FamilyCompletionEssSurj : Type (ℓ-suc ℓ)
  FamilyCompletionEssSurj = (a b : Bicategory.Ob (FAMGRP ℓ))
    → isEssentiallySurj (Pseudofunctor.Fₕ familyCompletion a b)

  torsorChoice→familyCompletionEssSurj : TorsorChoice ℓ → FamilyCompletionEssSurj
  torsorChoice→familyCompletionEssSurj tc a b k =
    PT.map (λ (f , α) → f , NatIso→FUNCTORIso _ _ α)
      (torsorChoice→liftingCompletedSkeletal (R (cat a)) (R (cat b)) (weak (cat b))
        (a .fst .fst .snd) (b .fst .fst .snd) (b .snd) k tc)

  setChoice→familyCompletionEssSurj : SetChoice ℓ → FamilyCompletionEssSurj
  setChoice→familyCompletionEssSurj ac =
    torsorChoice→familyCompletionEssSurj (setChoice→torsorChoice ac)

  familyCompletionEssSurj→torsorChoice : FamilyCompletionEssSurj → TorsorChoice ℓ
  familyCompletionEssSurj→torsorChoice lifts S G T =
    PT.map extract (lifts (discreteSkeletal S) skeletalGroupoid K)
    where
    open TorsorFamily S G T

    rA = R (discrete S)
    rB = R skeletal
    rD = R total
    uB = univalent rB
    w = weakComposite {F = include} {G = unit rD} includeWeak (weak total)
    rJ = fromWeakUnit (unit rD ∘F include) (univalent rD) w
    back = extend rJ uB (unit rB)
    H = back ∘F (unit rD ∘F supplied)
    K = extend rA uB H

    forward = extend rB (univalent rD) (unit rD ∘F include)

    forwardBack : forward ∘F back ≡ Id
    forwardBack = sym (retEq e _) ∙ cong (invEq e)
      (sym F-assoc ∙ cong (forward ∘F_) (extendβ rJ uB (unit rB))
        ∙ extendβ rB (univalent rD) (unit rD ∘F include) ∙ sym F-rUnit)
      ∙ retEq e Id
      where
      e = restrictFunctors rJ (univalent rD)

    extract : Σ[ F ∈ Functor (discrete S) skeletal ]
      CatIso (FUNCTOR (completion rA) (completion rB)) (reflectFunctor rA rB F) K
      → (s : fst S) → fst (Torsor.carrier (T s))
    extract (F , α) s = point {s = F ⟅ s ⟆} {t = s}
      (invEq (_ , weak total .isWeakEquivalence.fullfaith (F ⟅ s ⟆ , false) (s , true))
        (pathToIso {C = completion rD} (cong (λ L → L ⟅ s ⟆) comparison) .fst))
      where
      atUnit : unit rB ∘F F ≡ H
      atUnit = sym (reflectFunctorβ rA rB F)
        ∙ cong (_∘F unit rA) (NatIsoToPath uB (FUNCTORIso→NatIso _ _ α))
        ∙ extendβ rA uB H

      comparison : unit rD ∘F (include ∘F F) ≡ unit rD ∘F supplied
      comparison = F-assoc
        ∙ cong (_∘F F) (sym (extendβ rB (univalent rD) (unit rD ∘F include)))
        ∙ sym F-assoc ∙ cong (forward ∘F_) atUnit ∙ F-assoc
        ∙ cong (_∘F (unit rD ∘F supplied)) forwardBack ∙ F-rUnit

  familyCompletionEssSurj≃torsorChoice : FamilyCompletionEssSurj ≃ TorsorChoice ℓ
  familyCompletionEssSurj≃torsorChoice = propBiimpl→Equiv
    (isPropΠ3 λ _ _ _ → squash₁) isPropTorsorChoice
    familyCompletionEssSurj→torsorChoice
    torsorChoice→familyCompletionEssSurj

  localFamilyCompletion≃torsorChoice :
    isLocallyWeakEquivalence familyCompletion ≃ TorsorChoice ℓ
  localFamilyCompletion≃torsorChoice = propBiimpl→Equiv
    (isPropΠ2 λ _ _ → isPropIsWeakEquivalence) isPropTorsorChoice
    (λ w → familyCompletionEssSurj→torsorChoice
      (λ a b → w a b .isWeakEquivalence.esssurj))
    (λ tc a b → record
      { fullfaith = localFamilyCompletionFullyFaithful a b
      ; esssurj = invEq familyCompletionEssSurj≃torsorChoice tc a b })
  localFamilyCompletion≃setChoice :
    isLocallyWeakEquivalence familyCompletion ≃ SetChoice ℓ
  localFamilyCompletion≃setChoice =
    localFamilyCompletion≃torsorChoice ∙ₑ invEquiv SetChoice≃TorsorChoice
```
