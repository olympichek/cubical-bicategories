# Completing strict groupoid diagrams

An ordinary diagram of strict groupoids can first be viewed as a
diagram of strict categories. Each completion unit is a weak
equivalence, so every arrow in the completed category is invertible.
This factors diagram completion through univalent groupoids and hence
gives a diagram of classifying 1-types.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Applications.Groupoids.DiagramCompletion where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.FullSubcategory using (FullSubcategory; FullInclusion)
open import Bicategories.Pseudofunctor.Base
open import Bicategories.FullSubbicategory using (restrictCodomain)
open import Bicategories.Instances.Categories using (UNIVCAT)
open import Bicategories.Instances.Groupoids
open import Bicategories.Instances.LocallyDiscrete
open import Bicategories.Categories.RezkCompletion using (unit; univalent)
open import Bicategories.Categories.Instances.RezkByHIT
open import Bicategories.Applications.Categories.DiagramCompletion
open import Bicategories.Applications.Groupoids.Completion.Maps using (preservesGroupoids)
open import Bicategories.Applications.OneTypes

StrictGroupoids : (ℓ : Level) → Category (ℓ-suc ℓ) ℓ
StrictGroupoids ℓ = FullSubcategory (StrictCategories ℓ) (λ C → isGroupoidCategory (C .fst))

module _ {o h ℓ} {J : Category o h} (D : Functor J (StrictGroupoids ℓ)) where
  private
    forget : Functor (StrictGroupoids ℓ) (StrictCategories ℓ)
    forget = FullInclusion (StrictCategories ℓ) (λ C → isGroupoidCategory (C .fst))
    C : Pseudofunctor (locallyDiscrete J) (UNIVCAT ℓ)
    C = completeDiagram {J = J} (forget ∘F D)

  completeGroupoidDiagram : Pseudofunctor (locallyDiscrete J) (UNIVGPD ℓ)
  completeGroupoidDiagram = restrictCodomain C (λ U → isGroupoidCategory (U .fst)) groupoids
    where
    groupoids : (x : Category.ob J) → isGroupoidCategory (Pseudofunctor.F₀ C x .fst)
    groupoids x = preservesGroupoids {C = A} (unit (smallCompletion A)) (isWeakEquivalenceUnit A)
      (univalent (smallCompletion A)) ((D ⟅ x ⟆) .snd)
      where A = (D ⟅ x ⟆) .fst .fst

  completeOneTypeDiagram : Pseudofunctor (locallyDiscrete J) (OneTypes ℓ)
  completeOneTypeDiagram = subst (Pseudofunctor (locallyDiscrete J))
    (univalentGroupoids≡OneTypes ℓ) completeGroupoidDiagram
```
