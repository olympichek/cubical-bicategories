# Univalent groupoids and 1-types

A univalent groupoid is determined by its object type. Its hom-sets
are the paths of that type, since every arrow is an isomorphism.
For path groupoids, functors are determined by their object functions,
and natural transformations by their pointwise paths.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Groupoids.OneTypes where

open import Cubical.Foundations.Prelude hiding (comp)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (EquivJ; ua-gluePath; ua-ungluePath)
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Instances.Discrete
open import Cubical.Categories.Instances.Functors
open import Bicategories.Base
open import Bicategories.Localization.Reindexing using (reindexIdentity)
open import Bicategories.Categories.CategoryPath
open import Bicategories.FullSubbicategory using (reindex)
open import Bicategories.Instances.Groupoids
open import Bicategories.Smallness.Comparison using (bundle)

open Functor
open NatTrans
open Bicategory

private
  module _ {ℓ} (G : UNIVGPD ℓ .Ob) where
    private
      C = G .fst .fst
      A : hGroupoid ℓ
      A = Category.ob C , isUnivalent.isGroupoid-ob (G .fst .snd)
      interpret = DiscFunc {A = A} {C = C} (λ x → x)

      arrowEquiv : (x y : A .fst) → (x ≡ y) ≃ C [ x , y ]
      arrowEquiv x y = compEquiv (isUnivalent.univEquiv (G .fst .snd) x y)
        (fst , isoToIsEquiv (iso fst (λ f → f , G .snd x y f)
          (λ _ → refl) (λ t → CatIso≡ {C = C} _ t refl)))

      agrees : {x y : A .fst} (p : x ≡ y) → interpret ⟪ p ⟫ ≡ arrowEquiv x y .fst p
      agrees {x} = J (λ y p → interpret ⟪ p ⟫ ≡ arrowEquiv x y .fst p)
        (interpret .F-id ∙ sym (cong fst (pathToIso-refl {C = C} {x = x})))

    objects = A

    recovers : pathGroupoid A ≡ G
    recovers = Σ≡Prop (λ X → isPropIsGroupoidCategory {C = X .fst})
      (Σ≡Prop (λ X → isPropIsUnivalent {C = X})
        (categoryPath interpret (idIsEquiv _) (λ x y →
          subst isEquiv (sym (funExt agrees)) (arrowEquiv x y .snd))))

  objectsEquiv : ∀ {ℓ} → hGroupoid ℓ ≃ UNIVGPD ℓ .Ob
  objectsEquiv = pathGroupoid , isoToIsEquiv (iso pathGroupoid objects recovers
    (λ A → Σ≡Prop (λ _ → isPropIsOfHLevel 3) refl))

  pathGroupoids : (ℓ : Level) → reindex (UNIVGPD ℓ) pathGroupoid ≡ UNIVGPD ℓ
  pathGroupoids ℓ = EquivJ (λ A e → reindex (UNIVGPD ℓ) (e .fst) ≡ UNIVGPD ℓ)
    (reindexIdentity (UNIVGPD ℓ)) objectsEquiv

  module Homs {ℓ} (A B : hGroupoid ℓ) where
    C = DiscreteCategory A
    D = DiscreteCategory B
    H = FUNCTOR C D
    functions = DiscreteCategory ((A .fst → B .fst) , isGroupoidΠ (λ _ → B .snd))

    underlying : Functor H functions
    underlying .F-ob = F-ob
    underlying .F-hom α = funExt (α .N-ob)
    underlying .F-id = refl
    underlying .F-seq α β = refl

    onObjects : isEquiv (underlying .F-ob)
    onObjects = isoToIsEquiv (iso F-ob (DiscFunc {A = A} {C = D})
      (λ _ → refl) (λ F → Functor≡ (λ _ → refl) (onPath F)))
      where
      onPath : (F : Functor C D) {x y : A .fst} (p : x ≡ y)
        → DiscFunc {A = A} {C = D} (F .F-ob) ⟪ p ⟫ ≡ F ⟪ p ⟫
      onPath F {x} = J (λ y p → DiscFunc {A = A} {C = D} (F .F-ob) ⟪ p ⟫ ≡ F ⟪ p ⟫)
        (DiscFunc {A = A} {C = D} (F .F-ob) .F-id ∙ sym (F .F-id))

    onArrows : isFullyFaithful underlying
    onArrows F G = isoToIsEquiv (iso (λ α → funExt (α .N-ob)) from
      (λ _ → refl) (λ _ → makeNatTransPath refl))
      where
      from : F .F-ob ≡ G .F-ob → NatTrans F G
      from p .N-ob = funExt⁻ p
      from p .N-hom {x} = J (λ y q → ((F ⟪ q ⟫) ∙ funExt⁻ p y) ≡ (funExt⁻ p x ∙ (G ⟪ q ⟫)))
        (cong (_∙ funExt⁻ p x) (F .F-id) ∙ Category.⋆IdL D _
          ∙ sym (Category.⋆IdR D _) ∙ cong (funExt⁻ p x ∙_) (sym (G .F-id)))

    path = categoryPath underlying onObjects onArrows
pathGroupoidOnObjects : ∀ {ℓ} (G : UNIVGPD ℓ .Ob) →
  pathGroupoid (Category.ob (G .fst .fst) , isUnivalent.isGroupoid-ob (G .fst .snd)) ≡ G
pathGroupoidOnObjects = recovers

```

Changing the hom-categories along the object-function functors transfers
horizontal composition and its coherence together. The resulting
hom-category has functions as objects and paths of functions as arrows.

```agda
module _ (ℓ : Level) where
  private
    P = reindex (UNIVGPD ℓ) pathGroupoid
    homPath : P .hom ≡ Homs.functions
    homPath i A B = Homs.path A B i

  OneTypes : Bicategory (ℓ-suc ℓ) ℓ ℓ
  OneTypes = bundle (subst (BicategoryStructure (hGroupoid ℓ)) homPath (P .structure))

  private
    line : (i : I) → BicategoryStructure (hGroupoid ℓ) (homPath i)
    line i = subst-filler (BicategoryStructure (hGroupoid ℓ)) homPath (P .structure) i

  identityFunction : (A : hGroupoid ℓ) → OneTypes .id₁ A ≡ (λ x → x)
  identityFunction A = sym (ua-ungluePath (_ , Homs.onObjects A A)
    (λ i → line i .BicategoryStructure.id₁ A))

  functionComposition : (A B C : hGroupoid ℓ) (f : A .fst → B .fst) (g : B .fst → C .fst)
    → (Bicategory._⋆₁_ OneTypes {A} {B} {C} f g) ≡ (λ x → g (f x))
  functionComposition A B C f g = sym (ua-ungluePath (_ , Homs.onObjects A C)
    (λ i → line i .BicategoryStructure.comp {A} {B} {C} ⟅ along A B f i , along B C g i ⟆))
    where
    along : (X Y : hGroupoid ℓ) (k : X .fst → Y .fst)
      → PathP (λ i → Category.ob (homPath i X Y)) (DiscFunc {A = X} {C = DiscreteCategory Y} k) k
    along X Y k = ua-gluePath (_ , Homs.onObjects X Y) refl

  univalentGroupoids≡OneTypes : UNIVGPD ℓ ≡ OneTypes
  univalentGroupoids≡OneTypes = sym (pathGroupoids ℓ) ∙ change
    where
    change : P ≡ OneTypes
    change i .Ob = hGroupoid ℓ
    change i .hom = homPath i
    change i .structure = line i
```
