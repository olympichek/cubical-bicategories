# The category of pointed connected 1-types

Pointed maps compose by composing their underlying functions and concatenating their basepoint paths. Looping sends this composition to composition of group homomorphisms. The resulting functor induces equivalences both on objects and on each hom-set.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.OneTypes.Groups where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.Group.Base using (Group)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Categories.Category
open import Cubical.Categories.Equivalence
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Groups
open import Bicategories.Categories.CategoryPath
open import Bicategories.OneTypes.Delooping public
open import Bicategories.OneTypes.Groups.Restriction public

open Category
open Functor

private
  pointedId : ∀ {ℓ} {X : PointedConnectedOneType ℓ} → PointedMap X X
  pointedId = (λ x → x) , refl

  pointedComp : ∀ {ℓ} {X Y Z : PointedConnectedOneType ℓ}
    → PointedMap X Y → PointedMap Y Z → PointedMap X Z
  pointedComp (f , p) (g , q) = (λ x → g (f x)) , cong g p ∙ q

  pointedAssoc : ∀ {ℓ} (X Y Z W : PointedConnectedOneType ℓ)
    (f : PointedMap X Y) (g : PointedMap Y Z) (h : PointedMap Z W)
    → pointedComp {X = X} {Y = Z} {Z = W} (pointedComp {X = X} {Y = Y} {Z = Z} f g) h
      ≡ pointedComp {X = X} {Y = Y} {Z = W} f (pointedComp {X = Y} {Y = Z} {Z = W} g h)
  pointedAssoc _ _ _ _ (f , p) (g , q) (h , r) i .fst x = h (g (f x))
  pointedAssoc _ _ _ _ (f , p) (g , q) (h , r) i .snd =
    (cong (_∙ r) (cong-∙ h (cong g p) q)
      ∙ sym (assoc (cong (λ x → h (g x)) p) (cong h q) r)) i

  precomposeGroupEquiv : ∀ {ℓ} {G H K : Group ℓ} → GroupEquiv G H
    → GroupHom H K ≃ GroupHom G K
  precomposeGroupEquiv e = isoToEquiv (iso
    (compGroupHom (GroupEquiv→GroupHom e))
    (compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)))
    (λ h → GroupHom≡ (funExt λ a → cong (fst h) (retEq (fst e) a)))
    (λ h → GroupHom≡ (funExt λ b → cong (fst h) (secEq (fst e) b))))

  isEquivLoopMap : ∀ {ℓ} (X Y : PointedConnectedOneType ℓ)
    → isEquiv (loopMap {X = X} {Y = Y})
  isEquivLoopMap X Y = subst (λ Z → isEquiv (loopMap {X = Z} {Y = Y}))
    (deloopingLoopPath X) atDelooping
    where
    G = loopGroup X
    restriction = pointedDeloopingMaps≃GroupHom G Y
    change = precomposeGroupEquiv {K = loopGroup Y} (loopDeloopingEquiv G)

    atDelooping : isEquiv (loopMap {X = delooping G} {Y = Y})
    atDelooping = subst isEquiv
      (funExt λ f → retEq change (loopMap {X = delooping G} {Y = Y} f))
      (compEquiv restriction (invEquiv change) .snd)

pointedMaps≃GroupHom : ∀ {ℓ} (X Y : PointedConnectedOneType ℓ)
  → PointedMap X Y ≃ GroupHom (loopGroup X) (loopGroup Y)
pointedMaps≃GroupHom X Y = loopMap , isEquivLoopMap X Y

groupHom≃pointedMaps : ∀ {ℓ} (G H : Group ℓ)
  → GroupHom G H ≃ PointedMap (delooping G) (delooping H)
groupHom≃pointedMaps G H = postcompose (loopDeloopingEquiv H)
  ∙ₑ invEquiv (pointedDeloopingMaps≃GroupHom G (delooping H))
  where
  postcompose : ∀ {B C : Group _} → GroupEquiv B C → GroupHom G B ≃ GroupHom G C
  postcompose e = isoToEquiv (iso
    (λ f → compGroupHom f (GroupEquiv→GroupHom e))
    (λ f → compGroupHom f (GroupEquiv→GroupHom (invGroupEquiv e)))
    (λ h → GroupHom≡ (funExt λ a → secEq (fst e) (fst h a)))
    (λ h → GroupHom≡ (funExt λ a → retEq (fst e) (fst h a))))

PointedConnectedOneTypeCategory : ∀ {ℓ} → Category (ℓ-suc ℓ) ℓ
PointedConnectedOneTypeCategory .ob = PointedConnectedOneType _
PointedConnectedOneTypeCategory .Hom[_,_] = PointedMap
PointedConnectedOneTypeCategory .id {x} = pointedId {X = x}
PointedConnectedOneTypeCategory ._⋆_ {x} {y} {z} = pointedComp {X = x} {Y = y} {Z = z}
PointedConnectedOneTypeCategory .⋆IdL (f , p) i = f , lUnit p (~ i)
PointedConnectedOneTypeCategory .⋆IdR (f , p) i = f , rUnit p (~ i)
PointedConnectedOneTypeCategory .⋆Assoc {x} {y} {z} {w} = pointedAssoc x y z w
PointedConnectedOneTypeCategory .isSetHom {x} {y} =
  isOfHLevelRespectEquiv 2 (invEquiv (pointedMaps≃GroupHom x y)) isSetGroupHom

private
  loopMapAtSeq : ∀ {ℓ} {A B C : Type ℓ} {x : A}
    (f : A → B) (g : B → C) {y : B} {z : C} (p : f x ≡ y) (q : g y ≡ z) (a : x ≡ x)
    → loopMapAt (λ x → g (f x)) (cong g p ∙ q) a ≡ loopMapAt g q (loopMapAt f p a)
  loopMapAtSeq {x = x} f g p q a = J
    (λ y p → ∀ {z} (q : g y ≡ z) →
      loopMapAt (λ x → g (f x)) (cong g p ∙ q) a ≡ loopMapAt g q (loopMapAt f p a))
    atRefl p q
    where
    atRefl : ∀ {z} (q : g (f x) ≡ z) →
      loopMapAt (λ x → g (f x)) (refl ∙ q) a ≡ loopMapAt g q (loopMapAt f refl a)
    atRefl q = cong (λ r → loopMapAt (λ x → g (f x)) r a) (sym (lUnit q))
      ∙ cong (loopMapAt g q) (sym (loopMapAtRefl f a))

loopFunctor : ∀ {ℓ} → Functor (PointedConnectedOneTypeCategory {ℓ}) GroupCategory
loopFunctor .F-ob = loopGroup
loopFunctor .F-hom {x} {y} = loopMap {X = x} {Y = y}
loopFunctor .F-id = GroupHom≡ (funExt (loopMapAtRefl (λ x → x)))
loopFunctor .F-seq (f , p) (g , q) = GroupHom≡ (funExt (loopMapAtSeq f g p q))

private
  isEquivLoopGroup : ∀ {ℓ} → isEquiv (loopGroup {ℓ})
  isEquivLoopGroup = invEquiv groups≃pointedConnectedOneTypes .snd

pointedConnectedOneTypes≃ᶜGroups : ∀ {ℓ}
  → PointedConnectedOneTypeCategory {ℓ} ≃ᶜ GroupCategory
pointedConnectedOneTypes≃ᶜGroups = equivᶜ loopFunctor
  (isFullyFaithful+isEquivF-ob→isEquiv isEquivLoopMap isEquivLoopGroup)

groups≡pointedConnectedOneTypeCategory : ∀ {ℓ}
  → GroupCategory {ℓ} ≡ PointedConnectedOneTypeCategory
groups≡pointedConnectedOneTypeCategory = sym
  (categoryPath loopFunctor isEquivLoopGroup isEquivLoopMap)

isUnivalentPointedConnectedOneTypeCategory : ∀ {ℓ}
  → isUnivalent (PointedConnectedOneTypeCategory {ℓ})
isUnivalentPointedConnectedOneTypeCategory =
  subst isUnivalent groups≡pointedConnectedOneTypeCategory isUnivalentGrp

groups≡pointedConnectedOneTypes : ∀ {ℓ}
  → Path (Σ (Category (ℓ-suc ℓ) ℓ) isUnivalent)
      (GroupCategory , isUnivalentGrp)
      (PointedConnectedOneTypeCategory , isUnivalentPointedConnectedOneTypeCategory)
groups≡pointedConnectedOneTypes = Σ≡Prop (λ _ → isPropIsUnivalent)
  groups≡pointedConnectedOneTypeCategory
```
