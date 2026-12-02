# Lifting along the completion of a skeletal groupoid

Essential surjectivity gives a merely inhabited type of representatives for each image object. Skeletality makes the representing object unique, so it can be recovered before using choice. The paths from its image to the given object form a torsor under concatenation by loops at the representative.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Groupoids.MorphismLifting.Sufficiency where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Foundations.Path using (compPathr-isEquiv)
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group; makeGroup)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Isomorphism using (⋆Iso; invIso)
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Equivalence.WeakEquivalence
open import Bicategories.Categories.RezkCompletion
open import Bicategories.Categories.FunctorLifting using (module LiftFunctor)
open import Bicategories.Categories.Reflection.Base
open import Bicategories.Groupoids.Skeletal.Base using (isSkeletal)
open import Bicategories.Principles.TorsorChoice.Base

open Category
open Functor
open isWeakEquivalence

module _ {ℓ} {A B E : Category ℓ ℓ} (setA : isSet (A .ob))
  (setB : isSet (B .ob)) (skeletal : isSkeletal B) (u : isUnivalent E)
  (J : Functor B E) (w : isWeakEquivalence J) (K : Functor A E) where
  private
    module U = isUnivalent u

    Representative : E .ob → Type ℓ
    Representative x = Σ[ b ∈ B .ob ] ∥ CatIso E (J ⟅ b ⟆) x ∥₁

    unique : (x : E .ob) → isProp (Representative x)
    unique x (b , p) (b′ , q) = Σ≡Prop (λ _ → squash₁)
      (PT.rec2 (setB b b′)
        (λ i j → skeletal b b′
          (invIsEq (w .fullfaith b b′) (⋆Iso i (invIso j) .fst))) p q)

    representative : (a : A .ob) → Representative (K ⟅ a ⟆)
    representative a = PT.rec (unique (K ⟅ a ⟆))
      (λ (b , i) → b , ∣ i ∣₁) (w .esssurj (K ⟅ a ⟆))

    image : A .ob → E .ob
    image a = J ⟅ representative a .fst ⟆

    loops : (a : A .ob) → Group ℓ
    loops a = makeGroup (refl {x = image a}) _∙_ sym (U.isGroupoid-ob (image a) (image a))
      assoc (λ p → sym (rUnit p)) (λ p → sym (lUnit p)) rCancel lCancel

    paths : (a : A .ob) → Torsor (loops a)
    paths a .Torsor.carrier = (image a ≡ K ⟅ a ⟆) , U.isGroupoid-ob _ _
    paths a .Torsor.inhabited = PT.map (U.CatIsoToPath) (representative a .snd)
    paths a .Torsor.act = _∙_
    paths a .Torsor.unit p = sym (lUnit p)
    paths a .Torsor.assoc g h p = sym (assoc g h p)
    paths a .Torsor.regular p = compPathr-isEquiv p

  torsorChoice→liftingSkeletal : TorsorChoice ℓ →
    ∥ Σ[ F ∈ Functor A B ] NatIso (J ∘F F) K ∥₁
  torsorChoice→liftingSkeletal tc = PT.map chooseLift (tc (A .ob , setA) loops paths)
    where
    chooseLift : ((a : A .ob) → image a ≡ K ⟅ a ⟆) →
      Σ[ F ∈ Functor A B ] NatIso (J ∘F F) K
    chooseLift p = L.lift , L.comparison
      where module L = LiftFunctor J (w .fullfaith) K
              (λ a → representative a .fst , pathToIso {C = E} (p a))

module _ {ℓ} {A B : Category ℓ ℓ} (rA : RezkCompletion A ℓ ℓ)
  (rB : RezkCompletion B ℓ ℓ) (w : isWeakEquivalence (unit rB))
  (setA : isSet (A .ob)) (setB : isSet (B .ob)) (skeletal : isSkeletal B)
  (K : Functor (completion rA) (completion rB)) where

  torsorChoice→liftingCompletedSkeletal : TorsorChoice ℓ →
    ∥ Σ[ F ∈ Functor A B ] NatIso (reflectFunctor rA rB F) K ∥₁
  torsorChoice→liftingCompletedSkeletal tc = PT.map extendLift
    (torsorChoice→liftingSkeletal setA setB skeletal (univalent rB)
      (unit rB) w (K ∘F unit rA) tc)
    where
    e = restrictFunctors rA (univalent rB)

    extendLift : (Σ[ F ∈ Functor A B ] NatIso (unit rB ∘F F) (K ∘F unit rA))
      → Σ[ F ∈ Functor A B ] NatIso (reflectFunctor rA rB F) K
    extendLift (F , α) = F , pathToNatIso
      (sym (retEq e _) ∙ cong (invEq e)
        (reflectFunctorβ rA rB F ∙ NatIsoToPath (univalent rB) α) ∙ retEq e K)
```
