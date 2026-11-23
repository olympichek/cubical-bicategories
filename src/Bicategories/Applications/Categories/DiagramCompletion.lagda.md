# Completing an ordinary diagram of strict categories

Ordinary functors into the category of set-object categories preserve
identities and composites by equalities of functors. These equalities
supply the comparison isomorphisms before applying Rezk completion.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Applications.Categories.DiagramCompletion where

open import Cubical.Foundations.Prelude hiding (comp)
open import Cubical.Foundations.HLevels
import Cubical.Data.Equality as Eq
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Instances.Functors
open import Bicategories.Base
open import Bicategories.Instances.Categories
open import Bicategories.Instances.LocallyDiscrete
open import Bicategories.Pseudofunctor.Base
open import Bicategories.Pseudofunctor.Composition
open import Bicategories.Categories.Instances.RezkByHIT
open import Bicategories.Categories.RezkCompletion as RC using (completion)
open import Bicategories.Applications.Categories.Completion.Maps using (module Computation)
open import Bicategories.Applications.Categories.Reflection.Base using (reflectFunctorβ)

open Category
open Functor
open NatTrans
open Pseudofunctor

StrictCategories : (ℓ : Level) → Category (ℓ-suc ℓ) ℓ
StrictCategories ℓ .ob = Bicategory.Ob (STRICTCAT ℓ)
StrictCategories ℓ .Hom[_,_] C D = Functor (C .fst) (D .fst)
StrictCategories ℓ .id = Id
StrictCategories ℓ ._⋆_ F G = G ∘F F
StrictCategories ℓ .⋆IdL F = F-lUnit
StrictCategories ℓ .⋆IdR F = F-rUnit
StrictCategories ℓ .⋆Assoc F G H = F-assoc
StrictCategories ℓ .isSetHom {y = D} = isSetFunctor (D .snd)

private
  module _ {o h} (C : Category o h) where
    IdentityArrow : ∀ {x y} → C [ x , y ] → Type (ℓ-max o h)
    IdentityArrow {x} {y} f = Σ[ p ∈ (x Eq.≡ y) ] (eqToMorphism {C = C} p ≡ f)

    ident : {x : C .ob} → IdentityArrow (C .id {x})
    ident = Eq.refl , refl

    seq : ∀ {x y z} {f : C [ x , y ]} {g : C [ y , z ]}
      → IdentityArrow f → IdentityArrow g → IdentityArrow (f ⋆⟨ C ⟩ g)
    seq (Eq.refl , p) (Eq.refl , q) =
      Eq.refl , sym (C .⋆IdL _) ∙ cong₂ (C ._⋆_) p q

    unique : isSet (C .ob) → ∀ {x y} {f g : C [ x , y ]}
      → IdentityArrow f → IdentityArrow g → f ≡ g
    unique setC {x} {y} (p , a) (q , b) = sym a ∙ cong (eqToMorphism {C = C})
      (subst isProp Eq.PathPathEq (setC x y) p q) ∙ b

  mapped : ∀ {o h r s} {C : Category o h} {D : Category r s} (F : Functor C D)
    {x y} {f : C [ x , y ]} → IdentityArrow C f → IdentityArrow D (F ⟪ f ⟫)
  mapped F (Eq.refl , p) = Eq.refl , sym (F .F-id) ∙ cong (F .F-hom) p

  identityCell : ∀ {o h r s} {C : Category o h} {D : Category r s} {F G : Functor C D}
    (p : F Eq.≡ G) (a : C .ob)
    → IdentityArrow D (eqToIso {C = FUNCTOR C D} p .fst ⟦ a ⟧)
  identityCell {D = D} Eq.refl a = ident D
```

At each object, the two sides of a coherence law are composites of
identities transported along paths. The set of objects in the target
fibre makes any two such parallel arrows equal, even when the fibre
has nonidentity automorphisms.

```agda
module _ {o h ℓ} {J : Category o h} (L : EqualityLaws J)
  (D : Functor J (StrictCategories ℓ)) where
  private
    B = locallyDiscreteWith J L
    C : J .ob → Category ℓ ℓ
    C x = (D ⟅ x ⟆) .fst

    unitEq : (x : J .ob) → Id Eq.≡ D ⟪ J .id {x} ⟫
    unitEq x = Eq.pathToEq (sym (D .F-id))
    compEq : ∀ {x y z} (f : J [ x , y ]) (g : J [ y , z ])
      → ((D ⟪ g ⟫) ∘F (D ⟪ f ⟫)) Eq.≡ D ⟪ f ⋆⟨ J ⟩ g ⟫
    compEq f g = Eq.pathToEq (sym (D .F-seq f g))

    cell : ∀ {x y} {f g : J [ x , y ]} → f Eq.≡ g → NatTrans (D ⟪ f ⟫) (D ⟪ g ⟫)
    cell Eq.refl = idTrans _
    cellId : ∀ {x y} {f g : J [ x , y ]} (p : f Eq.≡ g) (a : C x .ob)
      → IdentityArrow (C y) (cell p ⟦ a ⟧)
    cellId {y = y} Eq.refl a = ident (C y)

  strictAsPseudo : Pseudofunctor B (STRICTCAT ℓ)
  strictAsPseudo .F₀ = D .F-ob
  strictAsPseudo .Fₕ x y .F-ob = D .F-hom
  strictAsPseudo .Fₕ x y .F-hom = cell
  strictAsPseudo .Fₕ x y .F-id = refl
  strictAsPseudo .Fₕ x y .F-seq Eq.refl Eq.refl =
    makeNatTransPath (funExt λ a → sym (C y .⋆IdL _))
  strictAsPseudo .unit x = eqToIso {C = FUNCTOR (C x) (C x)} (unitEq x)
  strictAsPseudo .compositor {x} {z = z} f g = eqToIso {C = FUNCTOR (C x) (C z)} (compEq f g)
  strictAsPseudo .compositor-natural {z = z} {f = f} {g = g} Eq.refl Eq.refl =
    makeNatTransPath (funExt λ a →
      let c = identityCell (compEq f g) a
      in unique (C z) ((D ⟅ z ⟆) .snd)
        (seq _ (seq _ (mapped (D ⟪ g ⟫) (ident _)) (ident _)) c) (seq _ c (ident _)))
  strictAsPseudo .leftUnitor-law {x} {y} f = makeNatTransPath (funExt λ a →
    unique (C y) ((D ⟅ y ⟆) .snd)
      (seq _ (seq _ (seq _ (mapped (D ⟪ f ⟫) (identityCell (unitEq x) a)) (ident _))
        (identityCell (compEq (J .id) f) a)) (cellId (Bicategory.leftUnitor B f .fst) a))
      (ident _))
  strictAsPseudo .rightUnitor-law {x} {y} f = makeNatTransPath (funExt λ a →
    unique (C y) ((D ⟅ y ⟆) .snd)
      (seq _ (seq _ (seq _ (ident _) (identityCell (unitEq y) ((D ⟪ f ⟫) ⟅ a ⟆)))
        (identityCell (compEq f (J .id)) a)) (cellId (Bicategory.rightUnitor B f .fst) a))
      (ident _))
  strictAsPseudo .associator-law {z = z} f g k = makeNatTransPath (funExt λ a →
    unique (C z) ((D ⟅ z ⟆) .snd)
      (seq _ (seq _ (seq _ (mapped (D ⟪ k ⟫) (identityCell (compEq f g) a)) (ident _))
        (identityCell (compEq (f ⋆⟨ J ⟩ g) k) a)) (cellId (Bicategory.associator B f g k .fst) a))
      (seq _ (seq _ (ident _) (seq _ (mapped ((D ⟪ k ⟫) ∘F (D ⟪ g ⟫)) (ident _))
        (identityCell (compEq g k) ((D ⟪ f ⟫) ⟅ a ⟆)))) (identityCell (compEq f (g ⋆⟨ J ⟩ k)) a)))

  private module Q = Computation {ℓ} smallCompletion isWeakEquivalenceUnit

  completeDiagramWith : Pseudofunctor B (UNIVCAT ℓ)
  completeDiagramWith = Q.canonical ∘P strictAsPseudo

  completionAt : (x : J .ob) → completeDiagramWith .F₀ x .fst ≡ completion (smallCompletion (C x))
  completionAt x = refl

  completionOnRestriction : ∀ {x y} (f : J [ x , y ])
    → F₁ completeDiagramWith f ∘F RC.unit (smallCompletion (C x))
    ≡ RC.unit (smallCompletion (C y)) ∘F (D ⟪ f ⟫)
  completionOnRestriction f = reflectFunctorβ _ _ (D ⟪ f ⟫)

completeDiagram : ∀ {o h ℓ} {J : Category o h} → Functor J (StrictCategories ℓ)
  → Pseudofunctor (locallyDiscrete J) (UNIVCAT ℓ)
completeDiagram {J = J} = completeDiagramWith (ordinaryLaws J)
```
