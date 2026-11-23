# Ordinary categories as locally discrete bicategories

The only 2-cells are equalities of arrows. We use inductive equality
so that a reflexive comparison acts by the identity. A category with
definitionally associative and unital composition can supply reflexivity
directly for its three comparisons.

```agda
module Bicategories.Instances.LocallyDiscrete where

open import Cubical.Foundations.Prelude hiding (comp)
open import Cubical.Foundations.HLevels
import Cubical.Data.Equality as Eq
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Bicategories.Base

record EqualityLaws {o h} (C : Category o h) : Type (ℓ-max o h) where
  open Category C
  field
    left : ∀ {x y} (f : C [ x , y ]) → id ⋆ f Eq.≡ f
    right : ∀ {x y} (f : C [ x , y ]) → f ⋆ id Eq.≡ f
    assoc : ∀ {w x y z} (f : C [ w , x ]) (g : C [ x , y ]) (k : C [ y , z ])
      → (f ⋆ g) ⋆ k Eq.≡ f ⋆ (g ⋆ k)

ordinaryLaws : ∀ {o h} (C : Category o h) → EqualityLaws C
ordinaryLaws C .EqualityLaws.left f = Eq.pathToEq (Category.⋆IdL C f)
ordinaryLaws C .EqualityLaws.right f = Eq.pathToEq (Category.⋆IdR C f)
ordinaryLaws C .EqualityLaws.assoc f g k = Eq.pathToEq (Category.⋆Assoc C f g k)

module _ {o h} (C : Category o h) where
  private
    module C = Category C
    thin : ∀ {x y} {f g : C [ x , y ]} → isProp (f Eq.≡ g)
    thin {f = f} {g} = subst isProp Eq.PathPathEq (C.isSetHom f g)

    homs : C.ob → C.ob → Category h h
    homs x y .Category.ob = C [ x , y ]
    homs x y .Category.Hom[_,_] = Eq._≡_
    homs x y .Category.id = Eq.refl
    homs x y .Category._⋆_ = Eq._∙_
    homs x y .Category.⋆IdL _ = thin {x} {y} _ _
    homs x y .Category.⋆IdR _ = thin {x} {y} _ _
    homs x y .Category.⋆Assoc _ _ _ = thin {x} {y} _ _
    homs x y .Category.isSetHom = isProp→isSet (thin {x} {y})

  open Bicategory
  open BicategoryStructure

  locallyDiscreteWith : EqualityLaws C → Bicategory o h h
  locallyDiscreteWith L .Ob = C.ob
  locallyDiscreteWith L .hom = homs
  locallyDiscreteWith L .structure .id₁ _ = C.id
  locallyDiscreteWith L .structure .comp .Functor.F-ob (f , g) = f C.⋆ g
  locallyDiscreteWith L .structure .comp .Functor.F-hom (Eq.refl , Eq.refl) = Eq.refl
  locallyDiscreteWith L .structure .comp .Functor.F-id = refl
  locallyDiscreteWith L .structure .comp {x} {y} {z} .Functor.F-seq _ _ = thin {x} {z} _ _
  locallyDiscreteWith L .structure .leftUnitor {x} {y} f = eqToIso {C = homs x y} (EqualityLaws.left L f)
  locallyDiscreteWith L .structure .rightUnitor {x} {y} f = eqToIso {C = homs x y} (EqualityLaws.right L f)
  locallyDiscreteWith L .structure .associator {w} {z = z} f g k =
    eqToIso {C = homs w z} (EqualityLaws.assoc L f g k)
  locallyDiscreteWith L .structure .leftUnitor-natural {x} {y} _ = thin {x} {y} _ _
  locallyDiscreteWith L .structure .rightUnitor-natural {x} {y} _ = thin {x} {y} _ _
  locallyDiscreteWith L .structure .associator-natural {w} {z = z} _ _ _ = thin {w} {z} _ _
  locallyDiscreteWith L .structure .triangle {x} {z = z} _ _ = thin {x} {z} _ _
  locallyDiscreteWith L .structure .pentagon {v} {z = z} _ _ _ _ = thin {v} {z} _ _
  locallyDiscreteWith L .structure .unitors-id x = thin {x} {x} _ _

  locallyDiscrete = locallyDiscreteWith (ordinaryLaws C)
```
