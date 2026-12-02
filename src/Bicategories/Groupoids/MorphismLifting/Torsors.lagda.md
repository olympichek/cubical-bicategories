# A groupoid presenting a family of torsors

Use two objects over each index, the acting group's underlying set and the given torsor's underlying set. Arrows preserve the index and are bijections of the underlying sets. Translation from a torsor point gives a bijection from the group. In the other direction, evaluating any such bijection at the group identity gives a torsor point.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Groupoids.MorphismLifting.Torsors where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (lCancel; rCancel)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Isomorphism
open import Cubical.Categories.Equivalence.WeakEquivalence
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Instances.Discrete
open import Cubical.Categories.Instances.Sets
open import Bicategories.Categories.Presentation using (reindex; inclusion)
open import Bicategories.Principles.TorsorChoice.Base
open import Bicategories.Groupoids.Skeletal.Base
open import Bicategories.Instances.Groupoids

open Category
open Functor

private
  SetIsos : (ℓ : Level) → Category (ℓ-suc ℓ) ℓ
  SetIsos ℓ .ob = hSet ℓ
  SetIsos ℓ .Hom[_,_] = CatIso (SET ℓ)
  SetIsos ℓ .id = idCatIso
  SetIsos ℓ ._⋆_ = ⋆Iso
  SetIsos ℓ .⋆IdL = ⋆IsoIdL
  SetIsos ℓ .⋆IdR = ⋆IsoIdR
  SetIsos ℓ .⋆Assoc _ _ _ = CatIso≡ _ _ refl
  SetIsos ℓ .isSetHom = isSet-CatIso _ _

  setInverse : ∀ {ℓ} → isGroupoidCategory (SetIsos ℓ)
  setInverse _ _ f = isiso (invIso f) (CatIso≡ _ _ (isIso.sec (f .snd)))
    (CatIso≡ _ _ (isIso.ret (f .snd)))

module _ {ℓ} (S : hSet ℓ) where
  discrete : Category ℓ ℓ
  discrete = DiscreteCategory (fst S , isSet→isGroupoid (snd S))

  discreteGroupoid : isGroupoidCategory discrete
  discreteGroupoid _ _ p = isiso (sym p) (lCancel p) (rCancel p)

  discreteSkeletal : SkeletalStrictGpd ℓ
  discreteSkeletal = ((discrete , snd S) , discreteGroupoid) , λ _ _ p → p

  module TorsorFamily (G : fst S → Group ℓ) (T : (s : fst S) → Torsor (G s)) where
    private
      carrier : fst S × Bool → hSet ℓ
      carrier (s , false) = fst (G s) , GroupStr.is-set (snd (G s))
      carrier (s , true) = Torsor.carrier (T s)

      ambient = discrete ×C SetIsos ℓ

    total : Category ℓ ℓ
    total = reindex ambient λ x → x .fst , carrier x

    private
      totalGroupoid : isGroupoidCategory total
      totalGroupoid x y (p , f) = isiso (sym p , invIso f)
        (≡-× (lCancel p) (isIso.sec (setInverse _ _ f)))
        (≡-× (rCancel p) (isIso.ret (setInverse _ _ f)))

    skeletal : Category ℓ ℓ
    skeletal = reindex total λ s → s , false

    skeletalGroupoid : SkeletalStrictGpd ℓ
    skeletalGroupoid = ((skeletal , snd S) , allInvertible)
      , λ _ _ → fst
      where
      allInvertible : isGroupoidCategory skeletal
      allInvertible s t f = isiso (isIso.inv i) (isIso.sec i) (isIso.ret i)
        where i = totalGroupoid (s , false) (t , false) f

    include : Functor skeletal total
    include = inclusion total λ s → s , false

    includeWeak : isWeakEquivalence include
    includeWeak .isWeakEquivalence.fullfaith _ _ = idIsEquiv _
    includeWeak .isWeakEquivalence.esssurj (s , false) = ∣ s , idCatIso ∣₁
    includeWeak .isWeakEquivalence.esssurj (s , true) =
      PT.map (λ t → s , fromPoint s t) (Torsor.inhabited (T s))
      where
      fromPoint : (s : fst S) → fst (Torsor.carrier (T s))
        → CatIso total (s , false) (s , true)
      fromPoint s t = (refl , f) , totalGroupoid (s , false) (s , true) (refl , f)
        where
        f : CatIso (SET ℓ) (carrier (s , false)) (carrier (s , true))
        f = Iso→CatIso (equivToIso (_ , Torsor.regular (T s) t))

    supplied : Functor discrete total
    supplied = DiscFunc (λ s → s , true)

    point : ∀ {s t} → total [ (s , false) , (t , true) ]
      → fst (Torsor.carrier (T t))
    point {s} (_ , f) = fst f (GroupStr.1g (snd (G s)))
```
