# Skeletal presentations of univalent groupoids

A skeletal presentation picks out one representative in each connected component. Conversely, a section of the component projection gives a skeletal presentation by taking the full subgroupoid on the chosen objects.

```agda
module Bicategories.Groupoids.Decomposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; ∣_∣₁; squash₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂; ∣_∣₂; squash₂; PathIdTrunc₀Iso)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Equivalence.WeakEquivalence
open import Bicategories.Base using (Bicategory)
open import Bicategories.Instances.Groupoids
open import Bicategories.Categories.Presentation using (reindex; inclusion; reindexWeakEquivalence)
open import Bicategories.OneTypes.Components
open import Bicategories.Principles.Splitting using (HasSplit; Split₁; isPropSplit₁)
open import Bicategories.Groupoids.Skeletal.Base
open import Bicategories.Groupoids.Families.Base using (FamGrp)
open import Bicategories.OneTypes.Delooping
  using (PointedConnectedOneType; groups≃pointedConnectedOneTypes)

open Category
open Functor
open isWeakEquivalence

module _ {ℓ} (U : Bicategory.Ob (UNIVGPD ℓ)) where
  private
    C = U .fst .fst
    u = U .fst .snd
    X = C .ob

  HasSkeletalPresentation : Type (ℓ-suc ℓ)
  HasSkeletalPresentation =
    ∥ Σ[ K ∈ SkeletalStrictGpd ℓ ] WeakEquivalence (K .fst .fst .fst) C ∥₁

  private
    present : ComponentSection X → HasSkeletalPresentation
    present s = ∣ (((reindex C point , squash₂) , inverses) , skeletal) ,
      weakEquivalence (inclusion C point)
        (reindexWeakEquivalence C point (componentSectionSurjection s)) ∣₁
      where
      point : ∥ X ∥₂ → X
      point c = s c .fst

      inverses : isGroupoidCategory (reindex C point)
      inverses c d f =
        let i = U .snd (point c) (point d) f
        in isiso (isIso.inv i) (isIso.sec i) (isIso.ret i)

      skeletal : isSkeletal (reindex C point)
      skeletal c d f = sym (s c .snd)
        ∙∙ cong ∣_∣₂ (isUnivalent.CatIsoToPath u (f , U .snd _ _ f))
        ∙∙ s d .snd

    split : (K : SkeletalStrictGpd ℓ) → WeakEquivalence (K .fst .fst .fst) C
      → ComponentSection X
    split (((D , setD) , g) , skeletal) e c =
      let a , p = equiv-proof bijective c .fst in F ⟅ a ⟆ , p
      where
      F = WeakEquivalence.func e
      w = WeakEquivalence.isWeakEquiv e

      component : D .ob → ∥ X ∥₂
      component a = ∣ F ⟅ a ⟆ ∣₂

      injective : {a b : D .ob} → component a ≡ component b → a ≡ b
      injective {a} {b} p = PT.rec (setD a b)
        (λ q → skeletal a b (invIsEq (fullfaith w a b) (pathToIso {C = C} q .fst)))
        (Iso.fun PathIdTrunc₀Iso p)

      onto : isSurjection component
      onto = ST.elim (λ _ → isProp→isSet squash₁) λ x →
        PT.map (λ (a , p) → a , cong ∣_∣₂ p) (isSurj→isSurj-ob u {F = F} (esssurj w) x)

      bijective : isEquiv component
      bijective = isEmbedding×isSurjection→isEquiv (injEmbedding squash₂ injective , onto)

  hasSkeletalPresentation≃hasSplit : HasSkeletalPresentation ≃ HasSplit X
  hasSkeletalPresentation≃hasSplit = propBiimpl→Equiv squash₁ squash₁
    (PT.map (λ (K , e) → split K e)) (PT.rec squash₁ present)

HasSkeletalPresentations : (ℓ : Level) → Type (ℓ-suc ℓ)
HasSkeletalPresentations ℓ = (U : Bicategory.Ob (UNIVGPD ℓ)) → HasSkeletalPresentation U

skeletalPresentations≃split : ∀ {ℓ} → HasSkeletalPresentations ℓ ≃ Split₁ ℓ
skeletalPresentations≃split = propBiimpl→Equiv (isPropΠ λ _ → squash₁) isPropSplit₁
  (λ presentations X g →
    hasSkeletalPresentation≃hasSplit (pathGroupoid (X , g)) .fst
      (presentations (pathGroupoid (X , g))))
  (λ split U → invEq (hasSkeletalPresentation≃hasSplit U)
    (split (U .fst .fst .ob) (isUnivalent.isGroupoid-ob (U .fst .snd))))
```

## Pointed decomposition

A section of the component projection is a point in every fiber. The dependent sum of a connected family and a section can therefore be written as a single family of pointed connected 1-types.

```agda
SplitOneTypes : (ℓ : Level) → Type (ℓ-suc ℓ)
SplitOneTypes ℓ = Σ[ X ∈ hGroupoid ℓ ] ComponentSection (X .fst)

private
  PointedFamily : (ℓ : Level) → Type (ℓ-suc ℓ)
  PointedFamily ℓ = Σ[ S ∈ hSet ℓ ]
    (S .fst → PointedConnectedOneType ℓ)

splitOneTypes≃PointedFamilies : ∀ {ℓ} → SplitOneTypes ℓ ≃ PointedFamily ℓ
splitOneTypes≃PointedFamilies = compEquiv
  (Σ-cong-equiv-fst {B = λ (S , Y) → (s : S .fst) → Y s .fst .fst}
    oneTypes≃FamiliesOfConnectedOneTypes)
  (isoToEquiv (iso
    (λ ((S , Y) , point) → S , λ s → Y s , point s)
    (λ (S , Y) → (S , λ s → Y s .fst) , λ s → Y s .snd)
    (λ _ → refl) (λ _ → refl)))

familiesOfGroups≃SplitOneTypes : ∀ {ℓ} → FamGrp ℓ ≃ SplitOneTypes ℓ
familiesOfGroups≃SplitOneTypes = compEquiv
  (Σ-cong-equiv-snd (λ _ → equivΠCod λ _ → groups≃pointedConnectedOneTypes))
  (invEquiv splitOneTypes≃PointedFamilies)
```
