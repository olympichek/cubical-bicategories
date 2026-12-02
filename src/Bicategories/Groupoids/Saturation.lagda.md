# The saturated completion of families of groups

Splitting selects a full subbicategory of univalent groupoids. Its objects carry the mere existence of component representatives.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Groupoids.Saturation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Category
open import Cubical.Categories.Functor using (_∘F_)
open import Bicategories.Categories.WeakEquivalence using (weakComposite)
open import Cubical.Categories.Equivalence.WeakEquivalence
open import Bicategories.Base using (Bicategory)
open import Bicategories.Equivalence
import Bicategories.Univalence as Bi
open import Bicategories.FullSubbicategory
open import Bicategories.Instances.Groupoids
open import Bicategories.WeakBiequivalence.Properties using (isWeakBiequivalenceComp)
open import Bicategories.Principles.TorsorChoice.Base using (TorsorChoice)
open import Bicategories.Groupoids.MorphismLifting using (module Lifting)
open import Bicategories.Pseudofunctor.Base
open import Bicategories.Pseudofunctor.Properties using (compPseudofunctor)
open import Bicategories.WeakBiequivalence.Base
open import Bicategories.Categories.RezkCompletion using (RezkCompletion; unit; univalent; completion)
open import Bicategories.Categories.Presentation
  using (presentationPath; isRepresentable; hasSetCover→isRepresentable)
open import Bicategories.Categories.Completion.Comparison using (module ImageTest)
open import Bicategories.Principles.SetChoice using (SetChoice)
open import Bicategories.Principles.Splitting
open import Bicategories.Groupoids.Skeletal using (weakSkeletons≃SetChoice)
open import Bicategories.Instances.Categories using (CAT)
open import Bicategories.Groupoids.Families.Base using (FAMGRP)
open import Bicategories.Groupoids.Completion.Maps
  using (REPRUNIVGPD; reflectsGroupoids)
open import Bicategories.Groupoids.Decomposition
open import Bicategories.Groupoids.Saturation.Base public

private
  splitObject : ∀ {ℓ} → Bicategory.Ob (UNIVGPD ℓ) → Type ℓ
  splitObject U = HasSplit (Category.ob (U .fst .fst))

SPLITUNIVGPD : (ℓ : Level) → Bicategory (ℓ-suc ℓ) ℓ ℓ
SPLITUNIVGPD ℓ = FullSubbicategory (UNIVGPD ℓ) splitObject

isUnivalentSplit : (ℓ : Level) → Bi.isUnivalent (SPLITUNIVGPD ℓ)
isUnivalentSplit ℓ = isUnivalentFullSubbicategory (UNIVGPD ℓ) splitObject
  (λ _ → squash₁) isUnivalentUNIVGPD

splitInclusion : ∀ {ℓ} → Pseudofunctor (SPLITUNIVGPD ℓ) (UNIVGPD ℓ)
splitInclusion {ℓ} = inclusion (UNIVGPD ℓ) fst

isBiessentiallySurjectiveSplitInclusion≃Split : ∀ {ℓ} →
  isBiessentiallySurjective (splitInclusion {ℓ}) ≃ Split₁ ℓ
isBiessentiallySurjectiveSplitInclusion≃Split {ℓ} =
  propBiimpl→Equiv (isPropΠ λ _ → squash₁) isPropSplit₁ necessary sufficient
  where
  necessary : isBiessentiallySurjective splitInclusion → Split₁ ℓ
  necessary surj X g = PT.rec squash₁ (λ ((U , s) , e) →
    subst splitObject (invEq (Bi.objectPathEquiv (UNIVGPD ℓ) (isUnivalentUNIVGPD .snd)
      U (pathGroupoid (X , g))) e) s) (surj (pathGroupoid (X , g)))

  sufficient : Split₁ ℓ → isBiessentiallySurjective splitInclusion
  sufficient split U = ∣ (U , split _ (isUnivalent.isGroupoid-ob (U .fst .snd))) ,
    idAdjointEquivalence (UNIVGPD ℓ) U ∣₁

splitToRepresentable : ∀ {ℓ} → Pseudofunctor (SPLITUNIVGPD ℓ) (REPRUNIVGPD ℓ)
splitToRepresentable = restrictCodomain splitInclusion (λ U → isRepresentable (U .fst .fst))
  (λ (U , s) → hasSetCover→isRepresentable (U .fst .fst) (hasSplit→hasSetCover s))

isWeakBiequivalenceSplitInclusion≃Split : ∀ {ℓ} →
  isWeakBiequivalence (splitInclusion {ℓ}) ≃ Split₁ ℓ
isWeakBiequivalenceSplitInclusion≃Split =
  propBiimpl→Equiv (isPropIsWeakBiequivalence _) isPropSplit₁
    (λ w → isBiessentiallySurjectiveSplitInclusion≃Split .fst (w .snd))
    (λ split → (λ _ _ → record { fullfaith = λ _ _ → idIsEquiv _
                               ; esssurj = λ f → ∣ f , idCatIso ∣₁ }) ,
      invEq isBiessentiallySurjectiveSplitInclusion≃Split split)
```

A skeletal presentation of a split groupoid identifies its ordinary completion with that groupoid. The two conditions on the completed category, univalence and invertibility of arrows, are propositions, so the resulting path identifies the groupoids as well.

```agda
module SaturatedMaps {ℓ} (R : (C : Category ℓ ℓ) → RezkCompletion C ℓ ℓ)
  (weak : (C : Category ℓ ℓ) → isWeakEquivalence (unit (R C))) where

  open FamilyMaps R weak
  private
    U = UNIVGPD ℓ

    lands : (a : Bicategory.Ob SatFamGrp) →
      splitObject (saturatedToUnivalent .Pseudofunctor.F₀ a)
    lands a = hasSkeletalPresentation≃hasSplit (saturatedToUnivalent .Pseudofunctor.F₀ a) .fst
      ∣ a , weakEquivalence (unit (R _)) (weak _) ∣₁

    represents : (u : Bicategory.Ob U) → splitObject u →
      ∥ Σ[ a ∈ Bicategory.Ob SatFamGrp ] saturatedToUnivalent .Pseudofunctor.F₀ a ≡ u ∥₁
    represents u s = PT.map (λ (a , e) → a ,
      Σ≡Prop (λ x → isPropIsGroupoidCategory {C = x .fst})
        (Σ≡Prop (λ _ → isPropIsUnivalent)
          (presentationPath _ (R _) (u .fst .snd)
            (WeakEquivalence.func e) (WeakEquivalence.isWeakEquiv e))))
      (invEq (hasSkeletalPresentation≃hasSplit u) s)

    module SatImage = ImageTest U splitObject saturatedToUnivalent lands represents
    module FamImage = ImageTest U splitObject familyCompletion lands represents

  saturatedToSplit : Pseudofunctor SatFamGrp (SPLITUNIVGPD ℓ)
  saturatedToSplit = restrictCodomain saturatedToUnivalent splitObject lands

  familyToSplit : Pseudofunctor (FAMGRP ℓ) (SPLITUNIVGPD ℓ)
  familyToSplit = compPseudofunctor saturatedToSplit saturation

  isWeakBiequivalenceSaturatedToSplit : isWeakBiequivalence saturatedToSplit
  isWeakBiequivalenceSaturatedToSplit = SatImage.factorWeak localSaturatedToUnivalent

  split→isWeakBiequivalenceSaturatedToUnivalent : Split₁ ℓ →
    isWeakBiequivalence saturatedToUnivalent
  split→isWeakBiequivalenceSaturatedToUnivalent split = localSaturatedToUnivalent ,
    invEq SatImage.surjective≃inclusion
      (invEq isBiessentiallySurjectiveSplitInclusion≃Split split)

  isBiessentiallySurjectiveFamilyCompletion≃Split :
    isBiessentiallySurjective familyCompletion ≃ Split₁ ℓ
  isBiessentiallySurjectiveFamilyCompletion≃Split =
    FamImage.surjective≃inclusion ∙ₑ isBiessentiallySurjectiveSplitInclusion≃Split

  isWeakBiequivalenceSaturation≃TorsorChoice :
    isWeakBiequivalence saturation ≃ TorsorChoice ℓ
  isWeakBiequivalenceSaturation≃TorsorChoice =
    propBiimpl→Equiv (isPropIsWeakBiequivalence saturation)
      (isPropΠ2 λ _ _ → isPropIsWeakEquivalence) fst
      (λ l → l , saturationBiessentiallySurjective)
    ∙ₑ invEquiv localFamilyCompletion≃localSaturation
    ∙ₑ Lifting.localFamilyCompletion≃torsorChoice R weak

  torsorChoice→isWeakBiequivalenceFamilyToSplit : TorsorChoice ℓ →
    isWeakBiequivalence familyToSplit
  torsorChoice→isWeakBiequivalenceFamilyToSplit tc =
    isWeakBiequivalenceComp saturatedToSplit saturation isWeakBiequivalenceSaturatedToSplit
      (invEq isWeakBiequivalenceSaturation≃TorsorChoice tc)
```

With set choice, a strict groupoid has a weak skeletal presentation. The resulting equality of the completed categories gives an adjoint equivalence in the fraction bicategory, whose homs are the functor categories between those completions.

```agda
  setChoice→isWeakBiequivalenceSaturatedToStrictFractions : SetChoice ℓ →
    isWeakBiequivalence saturatedToStrictFractions
  setChoice→isWeakBiequivalenceSaturatedToStrictFractions ac .fst _ _
    .isWeakEquivalence.fullfaith _ _ = idIsEquiv _
  setChoice→isWeakBiequivalenceSaturatedToStrictFractions ac .fst _ _
    .isWeakEquivalence.esssurj f = ∣ f , idCatIso ∣₁
  setChoice→isWeakBiequivalenceSaturatedToStrictFractions ac .snd (D , s , g) =
    PT.map (λ (a , e) → a ,
      reindexAdjointEquiv (CAT ℓ) (λ x → completion (R (x .fst)))
        (saturatedToStrictFractions .Pseudofunctor.F₀ a) (D , s , g) .fst
        (pathToAdjointEquivalence (CAT ℓ)
          (presentationPath _ (R _) (univalent (R D))
            (unit (R D) ∘F WeakEquivalence.func e)
            (weakComposite {F = WeakEquivalence.func e} {G = unit (R D)}
              (WeakEquivalence.isWeakEquiv e) (weak D)))))
      (invEq weakSkeletons≃SetChoice ac ((D , s) , g))

```

Set choice also supplies skeletal presentations for representable univalent groupoids, by replacing the presenting strict groupoid by its skeleton.

```agda
setChoice→isWeakBiequivalenceSplitToRepresentable : ∀ {ℓ} → SetChoice ℓ →
  isWeakBiequivalence (splitToRepresentable {ℓ})
setChoice→isWeakBiequivalenceSplitToRepresentable ac .fst _ _ .isWeakEquivalence.fullfaith _ _ =
  idIsEquiv _
setChoice→isWeakBiequivalenceSplitToRepresentable ac .fst _ _ .isWeakEquivalence.esssurj f =
  ∣ f , idCatIso ∣₁
setChoice→isWeakBiequivalenceSplitToRepresentable {ℓ} ac .snd (U , repr) =
  ∣ a , reindexAdjointEquiv (UNIVGPD ℓ) {X = Bicategory.Ob (REPRUNIVGPD ℓ)} fst
    (splitToRepresentable .Pseudofunctor.F₀ a) (U , repr) .fst
    (idAdjointEquivalence (UNIVGPD ℓ) U) ∣₁
  where
  skeletal : HasSkeletalPresentation U
  skeletal = PT.rec squash₁ (λ (D , setD , e) →
    let F = WeakEquivalence.func e
        w = WeakEquivalence.isWeakEquiv e
    in PT.map (λ (K , d) →
         let G = WeakEquivalence.func d
         in K , weakEquivalence (F ∘F G)
                  (weakComposite {F = G} {G = F} (WeakEquivalence.isWeakEquiv d) w))
         (invEq weakSkeletons≃SetChoice ac ((D , setD) , reflectsGroupoids F w (U .snd))))
    repr

  a : Bicategory.Ob (SPLITUNIVGPD ℓ)
  a = U , hasSkeletalPresentation≃hasSplit U .fst skeletal
```
