# Completing a family of groups

A family of groups over a set $S$ completes to the path groupoid of the sum of its deloopings. The presentation sends each index to its delooping's basepoint. Path concatenation follows the order of traversal, while the family category uses function-composition order. The arrow map therefore uses inversion before applying the loop equivalence.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Groupoids.Families.Completion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv; isoFunInjective)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; PathIdTrunc₀Iso)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Equivalence.WeakEquivalence as W
open import Cubical.Categories.Instances.Discrete
open import Bicategories.Categories.RezkCompletion
open import Bicategories.Categories.WeakEquivalence using (weakId)
open import Bicategories.Categories.Reflection.Base using (reflectFunctor; reflectFunctorβ)
open import Bicategories.Categories.CompletionFunctor using (module Construction)
open import Bicategories.Localization.Fractions.Inversion using (module Invert)
open import Bicategories.Groupoids.Completion.Maps using (preservesGroupoids)
open import Bicategories.OneTypes.Delooping
open import Bicategories.Groupoids.Families
open import Bicategories.Groupoids.Saturation.Base using (module FamilyMaps)
open import Bicategories.Instances.Groupoids
open import Bicategories.Base using (Bicategory)
open import Bicategories.Pseudofunctor.Base using (Pseudofunctor)

open Category
open Functor

module Presentation {ℓ} (S : hSet ℓ) (G : fst S → Group ℓ) where
  private module A = FamilyCategory S G

  objects : hGroupoid ℓ
  objects = (Σ[ s ∈ fst S ] fst (delooping (G s) .fst .fst)) ,
    isGroupoidΣ (isSet→isGroupoid (snd S)) λ s → delooping (G s) .fst .fst .snd

  points : fst S → fst objects
  points s = s , delooping (G s) .snd

  private
    module Gp s = GroupStr (G s .snd)
    module Th s = GroupTheory (G s)
    Ω : (s : fst S) → GroupEquiv (G s) (loopGroup (delooping (G s)))
    Ω s = loopDeloopingEquiv (G s)

    module ΩHom s = IsGroupHom (Ω s .snd)

  loop : (s : fst S) → fst (G s) → snd (points s) ≡ snd (points s)
  loop s a = Ω s .fst .fst (Gp.inv s a)

  private
    loopEquiv : (s : fst S) → isEquiv (loop s)
    loopEquiv s = (isoToEquiv (iso (Gp.inv s) (Gp.inv s) (Th.invInv s) (Th.invInv s))
      ∙ₑ Ω s .fst) .snd

  arrow : {s t : fst S} → A.Arrow s t → points s ≡ points t
  arrow {t = t} (p , a) = cong points p ∙ cong (t ,_) (loop t a)

  private
    arrowRefl : (s : fst S) (a : fst (G s))
      → arrow (refl , a) ≡ cong (s ,_) (loop s a)
    arrowRefl s a = sym (lUnit _)

    loopSeq : (s : fst S) (a b : fst (G s))
      → loop s (Gp._·_ s b a) ≡ loop s a ∙ loop s b
    loopSeq s a b = cong (Ω s .fst .fst) (Th.invDistr s b a)
      ∙ ΩHom.pres· s (Gp.inv s a) (Gp.inv s b)

    arrowSeq : {s t u : fst S} (f : A.Arrow s t) (g : A.Arrow t u)
      → arrow (A.compose f g) ≡ arrow f ∙ arrow g
    arrowSeq {s} (p , a) (q , b) =
      J (λ t p → (a : fst (G t)) → {u : fst S} (q : t ≡ u) (b : fst (G u))
        → arrow (A.compose (p , a) (q , b)) ≡ arrow (p , a) ∙ arrow (q , b))
        (λ a q → J (λ u q → (b : fst (G u))
          → arrow (A.compose (refl , a) (q , b)) ≡ arrow (refl , a) ∙ arrow (q , b))
          (atRefl a) q) p a q b
      where
      atRefl : (a b : fst (G s))
        → arrow (A.compose (refl , a) (refl , b)) ≡ arrow (refl , a) ∙ arrow (refl , b)
      atRefl a b =
        cong arrow (≡-× (sym compPathRefl)
          (cong (Gp._·_ s b) (substRefl {B = λ s → fst (G s)} a)))
        ∙ arrowRefl s _ ∙ cong (cong (s ,_)) (loopSeq s a b)
        ∙ cong-∙ (s ,_) (loop s a) (loop s b)
        ∙ sym (cong₂ _∙_ (arrowRefl s a) (arrowRefl s b))

  target : Category ℓ ℓ
  target = DiscreteCategory objects

  presentation : Functor A.category target
  presentation .F-ob = points
  presentation .F-hom = arrow
  presentation .F-id {s} = arrowRefl s _
    ∙ cong (cong (s ,_)) (cong (Ω s .fst .fst) (Th.inv1g s) ∙ ΩHom.pres1 s)
  presentation .F-seq = arrowSeq

  private
    fiberLoop : {s t : fst S} (p : s ≡ t)
      → fst (G t) ≃ PathP (λ i → fst (delooping (G (p i)) .fst .fst))
        (snd (points s)) (snd (points t))
    fiberLoop {s} = J (λ t p → fst (G t) ≃ PathP
      (λ i → fst (delooping (G (p i)) .fst .fst)) (snd (points s)) (snd (points t)))
      (loop s , loopEquiv s)

    fiberLoopRefl : (s : fst S) → fiberLoop (refl {x = s}) ≡ (loop s , loopEquiv s)
    fiberLoopRefl s = JRefl (λ t p → fst (G t) ≃ PathP
      (λ i → fst (delooping (G (p i)) .fst .fst)) (snd (points s)) (snd (points t)))
      (loop s , loopEquiv s)

    arrowEquiv : (s t : fst S) → isEquiv (arrow {s} {t})
    arrowEquiv s t = subst isEquiv (funExt λ (p , a) → agrees p a)
      ((Σ-cong-equiv-snd fiberLoop ∙ₑ ΣPath≃PathΣ) .snd)
      where
      agrees : {t : fst S} (p : s ≡ t) (a : fst (G t))
        → ΣPathP (p , fiberLoop p .fst a) ≡ arrow (p , a)
      agrees = J (λ t p → (a : fst (G t)) → ΣPathP (p , fiberLoop p .fst a) ≡ arrow (p , a))
        λ a → cong (λ e → cong (s ,_) (e .fst a)) (fiberLoopRefl s) ∙ sym (arrowRefl s a)

  presentationWeak : isWeakEquivalence presentation
  presentationWeak .isWeakEquivalence.fullfaith = arrowEquiv
  presentationWeak .isWeakEquivalence.esssurj (s , z) =
    PT.map (λ p → s , pathToIso {C = target} (cong (s ,_) p))
      (Iso.fun PathIdTrunc₀Iso (sym (connected .snd ∣ snd (points s) ∣₂)
        ∙ connected .snd ∣ z ∣₂))
    where
    connected = delooping (G s) .fst .snd

  canonicalCompletion : RezkCompletion A.category ℓ ℓ
  canonicalCompletion = fromWeakUnit presentation (isUnivalentPathGroupoid objects)
    presentationWeak

  module _ (R : RezkCompletion A.category ℓ ℓ) where
    private
      module I = Invert R canonicalCompletion Id (weakId A.category) presentationWeak

    comparison : Functor (completion R) target
    comparison = reflectFunctor R canonicalCompletion Id

    comparisonβ : comparison ∘F unit R ≡ presentation
    comparisonβ = reflectFunctorβ R canonicalCompletion Id ∙ F-lUnit

    comparisonWeak : isWeakEquivalence comparison
    comparisonWeak = isEquiv→isWeakEquiv ∣ I.reflectedInverse ∣₁

    completedObjects : ob (completion R) ≃ fst objects
    completedObjects = comparison .F-ob ,
      isEquivF-ob (univalent R) (isUnivalentPathGroupoid objects) comparisonWeak

    completedObjectsβ : (s : fst S) → fst completedObjects (unit R ⟅ s ⟆) ≡ points s
    completedObjectsβ s i = comparisonβ i ⟅ s ⟆

    completedGroupoid : isWeakEquivalence (unit R) → Bicategory.Ob (UNIVGPD ℓ)
    completedGroupoid weak = (completion R , univalent R) ,
      preservesGroupoids (unit R) weak (univalent R) A.groupoid

    completedGroupoidPath : (weak : isWeakEquivalence (unit R))
      → completedGroupoid weak ≡ pathGroupoid objects
    completedGroupoidPath weak = Σ≡Prop (λ _ → isPropIsGroupoidCategory)
      (Σ≡Prop (λ _ → isPropIsUnivalent)
        (WeakEquivalence≃Path (univalent R) (isUnivalentPathGroupoid objects) .fst
          (weakEquivalence comparison comparisonWeak)))
```

## Action on morphisms

A family homomorphism sends the fiber at $s$ to the fiber at $f(s)$ by the pointed map induced by its group homomorphism. The map on sums agrees with ordinary functor extension, as verified after restriction along the completion unit.

```agda
module _ {ℓ} (A B : FamGrp ℓ) (η : FamilyHom A B) where
  private
    module A = Presentation (A .fst) (A .snd)
    module B = Presentation (B .fst) (B .snd)
    f = η .fst
    φ = η .snd

    φLoops : (s : A .fst .fst) → GroupHom (A .snd s) (loopGroup (delooping (B .snd (f s))))
    φLoops s = compGroupHom (φ s) (e .fst .fst , e .snd)
      where e = loopDeloopingEquiv (B .snd (f s))

    pointed : (s : A .fst .fst) → PointedMap (delooping (A .snd s)) (delooping (B .snd (f s)))
    pointed s = deloopMap (A .snd s) (delooping (B .snd (f s))) (φLoops s)

  familyDeloopingMap : fst A.objects → fst B.objects
  familyDeloopingMap (s , x) = f s , pointed s .fst x

  familyDeloopingFunctor : Functor A.target B.target
  familyDeloopingFunctor .F-ob = familyDeloopingMap
  familyDeloopingFunctor .F-hom p = cong familyDeloopingMap p
  familyDeloopingFunctor .F-id = refl
  familyDeloopingFunctor .F-seq = cong-∙ familyDeloopingMap

  familyDeloopingFunctorβ :
    familyDeloopingFunctor ∘F A.presentation ≡ B.presentation ∘F familyFunctor A B η
  familyDeloopingFunctorβ = Functor≡ (λ _ → refl) (λ {x} {y} (p , a) →
    cong-∙ familyDeloopingMap (cong A.points p) (cong (y ,_) (A.loop y a))
      ∙ cong (cong B.points (cong f p) ∙_) (cong (cong (f y ,_)) (loopβ y a)))
    where
    loopβ : (s : A .fst .fst) (a : A .snd s .fst)
      → cong (pointed s .fst) (A.loop s a) ≡ B.loop (f s) (φ s .fst a)
    loopβ s a = deloopMapβ (A .snd s) (delooping (B .snd (f s))) (φLoops s)
      (GroupStr.inv (A .snd s .snd) a)
      ∙ cong (loopDeloopingEquiv (B .snd (f s)) .fst .fst) (φ s .snd .IsGroupHom.presinv a)

  module _ (R : (C : Category ℓ ℓ) → RezkCompletion C ℓ ℓ) where
    private
      rA = R ((familyGroupoid A) .fst .fst .fst)
      rB = R ((familyGroupoid B) .fst .fst .fst)
      cA = A.comparison rA
      cB = B.comparison rB
      RF = reflectFunctor rA rB (familyFunctor A B η)

    completionOnFamilyHom : cB ∘F RF ≡ familyDeloopingFunctor ∘F cA
    completionOnFamilyHom = isoFunInjective
      (equivToIso (restrictFunctors rA (isUnivalentPathGroupoid B.objects))) _ _
      (sym F-assoc ∙ cong (cB ∘F_) (reflectFunctorβ rA rB (familyFunctor A B η))
        ∙ F-assoc ∙ cong (_∘F familyFunctor A B η) (B.comparisonβ rB)
        ∙ sym familyDeloopingFunctorβ
        ∙ cong (familyDeloopingFunctor ∘F_) (sym (A.comparisonβ rA)) ∙ F-assoc)
```

## Conjugations as homotopies

A conjugation determines a natural transformation on the family categories. Its components become paths under the target presentation. Restriction along the source presentation is an equivalence on natural transformations, so the component paths extend to a homotopy on the deloopings.

```agda
module _ {ℓ} (A B : FamGrp ℓ) {F G : FamilyHom A B} (α : FamilyCell A B F G) where
  private
    module A = Presentation (A .fst) (A .snd)
    module B = Presentation (B .fst) (B .snd)
    FΣ = familyDeloopingFunctor A B F
    GΣ = familyDeloopingFunctor A B G
    α₀ = familyCellToNat A B F G α
    uB = isUnivalentPathGroupoid B.objects

    atPoints : NatTrans (FΣ ∘F A.presentation) (GΣ ∘F A.presentation)
    atPoints .NatTrans.N-ob x = B.presentation ⟪ α₀ ⟦ x ⟧ ⟫
    atPoints .NatTrans.N-hom {x} {y} a =
      cong (λ p → p ∙ (B.presentation ⟪ α₀ ⟦ y ⟧ ⟫))
        (λ i → familyDeloopingFunctorβ A B F i ⟪ a ⟫)
      ∙ sym (B.presentation .F-seq _ _)
      ∙ cong (F-hom B.presentation) (α₀ .NatTrans.N-hom a)
      ∙ B.presentation .F-seq _ _
      ∙ cong (λ p → (B.presentation ⟪ α₀ ⟦ x ⟧ ⟫) ∙ p)
        (λ i → familyDeloopingFunctorβ A B G (~ i) ⟪ a ⟫)

    extension : NatTrans FΣ GΣ
    extension = extendNatural A.canonicalCompletion uB atPoints

  familyCellHomotopy : (z : fst A.objects)
    → familyDeloopingMap A B F z ≡ familyDeloopingMap A B G z
  familyCellHomotopy z = extension ⟦ z ⟧

  familyCellHomotopyβ : (s : A .fst .fst) → familyCellHomotopy (A.points s)
    ≡ B.arrow ((λ i → α .fst .fst i s) , α .fst .snd s)
  familyCellHomotopyβ s = cong (_⟦ s ⟧)
    (extendNaturalβ A.canonicalCompletion uB atPoints)
```

## The family completion pseudofunctor

The object and morphism formulas apply to the family completion obtained from strict fractions. Its hom action on functors is ordinary extension.

```agda
module _ {ℓ} (R : (C : Category ℓ ℓ) → RezkCompletion C ℓ ℓ)
  (weak : (C : Category ℓ ℓ) → isWeakEquivalence (unit (R C))) where
  private
    module F = Pseudofunctor (FamilyMaps.familyCompletion R weak)

    comparisonFor : (A : FamGrp ℓ)
      → Functor (completion (R (FamilyCategory.category (A .fst) (A .snd))))
          (Presentation.target (A .fst) (A .snd))
    comparisonFor (S , G) = Presentation.comparison S G (R (FamilyCategory.category S G))

  familyCompletionOnObjects : (A : FamGrp ℓ)
    → F.F₀ (familyGroupoid A) ≡ pathGroupoid (Presentation.objects (A .fst) (A .snd))
  familyCompletionOnObjects (S , G) = P.completedGroupoidPath r (weak C)
    where
    module P = Presentation S G
    C = FamilyCategory.category S G
    r = R C

  familyCompletionOnMorphisms : (A B : FamGrp ℓ) (η : FamilyHom A B)
    → comparisonFor B ∘F (F.Fₕ (familyGroupoid A) (familyGroupoid B) ⟅ familyFunctor A B η ⟆)
      ≡ familyDeloopingFunctor A B η ∘F comparisonFor A
  familyCompletionOnMorphisms A B η = completionOnFamilyHom A B η R

  module _ (A B : FamGrp ℓ) {η θ : FamilyHom A B} (α : FamilyCell A B η θ) where
    private
      module A = Presentation (A .fst) (A .snd)
      module B = Presentation (B .fst) (B .snd)
      source = familyGroupoid A
      target = familyGroupoid B
      rA = R (FamilyCategory.category (A .fst) (A .snd))
      cA = comparisonFor A
      cB = comparisonFor B
      f = familyDeloopingFunctor A B η
      g = familyDeloopingFunctor A B θ

      αR = F.Fₕ source target ⟪ familyCellToNat A B η θ α ⟫
      atSource = seqTrans
        (seqTrans (pathToNatIso (sym (familyCompletionOnMorphisms A B η)) .NatIso.trans)
          (cB ∘ʳ αR))
        (pathToNatIso (familyCompletionOnMorphisms A B θ) .NatIso.trans)

      comparisonCompletion = fromWeakUnit cA (isUnivalentPathGroupoid A.objects)
        (A.comparisonWeak rA)
      restrict = restrictNatural comparisonCompletion (isUnivalentPathGroupoid B.objects) f g

    familyCompletionOnCells : (z : fst A.objects)
      → familyDeloopingMap A B η z ≡ familyDeloopingMap A B θ z
    familyCompletionOnCells z = invEq restrict atSource ⟦ z ⟧

    familyCompletionOnCellsβ : (z : ob (completion rA))
      → familyCompletionOnCells (cA ⟅ z ⟆) ≡ atSource ⟦ z ⟧
    familyCompletionOnCellsβ z = cong (_⟦ z ⟧) (secEq restrict atSource)

    private
      X = Σ[ C ∈ Category ℓ ℓ ] isSet (ob C) × isGroupoidCategory C
      module C = Construction {X = X} fst (λ x → R (fst x))
      src : X
      src = source .fst .fst .fst , source .fst .fst .snd , source .fst .snd
      dst : X
      dst = target .fst .fst .fst , target .fst .fst .snd , target .fst .snd
      ηAction = C.action {A = src} {B = dst} (familyFunctor A B η)
      θAction = C.action {A = src} {B = dst} (familyFunctor A B θ)
      rB = R (fst dst)
      ηUnit = C.comparison ηAction .NatIso.trans
      θUnit = C.comparison θAction .NatIso.trans

    familyCompletionOnCellsUnitSquare : (s : A .fst .fst)
      → ((unit rB ⟪ ((λ i → α .fst .fst i s) , α .fst .snd s) ⟫)
          ⋆⟨ completion rB ⟩ (θUnit ⟦ s ⟧))
      ≡ ((ηUnit ⟦ s ⟧) ⋆⟨ completion rB ⟩ (αR ⟦ unit rA ⟅ s ⟆ ⟧))
    familyCompletionOnCellsUnitSquare s = C.Cells.preserves ηAction θAction
      (familyCellToNat A B η θ α) {x = s} idCatIso
```
