# Pointed maps out of deloopings

A pointed map out of a delooping is determined by its action on the generating loops. The group homomorphism condition is exactly the compatibility with the multiplication relation of the delooping.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.OneTypes.Groups.Restriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.Group.Base using (Group)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Categories.Category using (CatIso; CatIso≡)
open import Cubical.Categories.RezkCompletion.Construction using (module RezkByHIT)
open import Bicategories.OneTypes.Delooping

loopMapAt : ∀ {ℓ} {A B : Type ℓ} {x : A}
  → (f : A → B) → {y : B} → f x ≡ y → (x ≡ x) → y ≡ y
loopMapAt f p a = subst (λ z → z ≡ z) p (cong f a)

loopMapAtRefl : ∀ {ℓ} {A B : Type ℓ} {x : A}
  → (f : A → B) → (a : x ≡ x) → loopMapAt f refl a ≡ cong f a
loopMapAtRefl f a = substRefl {B = λ z → z ≡ z} (cong f a)

module _ {ℓ} {X Y : PointedConnectedOneType ℓ} where
  loopMap : PointedMap X Y → GroupHom (loopGroup X) (loopGroup Y)
  loopMap (f , p) = loopMapAt f p , makeIsGroupHom (J
    (λ y q → (a b : loopGroup X .fst) →
      loopMapAt f q (a ∙ b) ≡ loopMapAt f q a ∙ loopMapAt f q b)
    (λ a b → loopMapAtRefl f (a ∙ b) ∙ cong-∙ f a b
      ∙ sym (cong₂ _∙_ (loopMapAtRefl f a) (loopMapAtRefl f b))) p)

module _ {ℓ} (G : Group ℓ) (Y : PointedConnectedOneType ℓ) where
  private
    module R = RezkByHIT (oneObject G)

    restrict : PointedMap (delooping G) Y → GroupHom G (loopGroup Y)
    restrict f = compGroupHom (GroupEquiv→GroupHom (loopDeloopingEquiv G)) (loopMap f)

    section : (h : GroupHom G (loopGroup Y)) → restrict (deloopMap G Y h) ≡ h
    section h = GroupHom≡ (funExt λ a →
      loopMapAtRefl (deloopMap G Y h .fst) (loopDeloopingEquiv G .fst .fst a)
      ∙ deloopMapβ G Y h a)

    retract : (f : PointedMap (delooping G) Y) → deloopMap G Y (restrict f) ≡ f
    retract (f , p) =
      J (λ y p → deloopMap G (Y .fst , y)
         (compGroupHom (GroupEquiv→GroupHom (loopDeloopingEquiv G)) (loopMap (f , p)))
         ≡ (f , p)) atRefl p
      where
      y = f (delooping G .snd)
      Z = Y .fst , y
      h = compGroupHom (GroupEquiv→GroupHom (loopDeloopingEquiv G))
        (loopMap {Y = Z} (f , refl))
      d = deloopMap G Z h .fst

      agrees : (x : R.RezkOb) → d x ≡ f x
      agrees = R.elimSet (λ x → Y .fst .fst .snd (d x) (f x)) (λ _ → refl)
        λ e → λ i j → edge e j i
        where
        edge : ∀ {x x'} (e : CatIso (oneObject G) x x')
          → cong d (R.inc-ua e) ≡ cong f (R.inc-ua e)
        edge e = change d ∙ deloopMapβ G Z h a
          ∙ loopMapAtRefl f (loopDeloopingEquiv G .fst .fst a) ∙ sym (change f)
          where
          a = e .fst
          change : (k : R.RezkOb → Y .fst .fst .fst)
            → cong k (R.inc-ua e) ≡ cong k (loopDeloopingEquiv G .fst .fst a)
          change k = cong (λ e' → cong k (R.inc-ua e'))
            (CatIso≡ {C = oneObject G} _ _ refl)

      atRefl : deloopMap G Z h ≡ (f , refl)
      atRefl = ΣPathP (funExt agrees , refl)

  pointedDeloopingMaps≃GroupHom : PointedMap (delooping G) Y ≃ GroupHom G (loopGroup Y)
  pointedDeloopingMaps≃GroupHom = isoToEquiv (iso restrict (deloopMap G Y) section retract)
```
