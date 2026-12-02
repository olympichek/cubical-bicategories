# The skeletal inclusion and localization

The inclusion of skeletal strict groupoids preserves hom-categories.
It is biessentially surjective exactly when every strict groupoid
merely has a skeleton equivalent to it. This is equivalent to set
choice.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Groupoids.SkeletalInclusion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Category
open import Cubical.Categories.Equivalence
open import Cubical.Categories.Equivalence.WeakEquivalence
open import Cubical.Categories.Functor
open import Cubical.Categories.Isomorphism using (F-Iso; ⋆Iso; invIso)
open import Cubical.Categories.NaturalTransformation
  using (NatIso; NatIsoToPath; pathToNatIso; _∘ʳi_; _⟦_⟧)
open import Cubical.Categories.Instances.Functors
  using (FUNCTORIso→NatIso; NatIso→FUNCTORIso)
open import Bicategories.Base using (Bicategory)
open import Bicategories.Categories.WeakEquivalence using (weakComposite)
open import Bicategories.Equivalence
open import Bicategories.Equivalence.Adjointification using (adjointify)
open import Bicategories.Instances.Groupoids using (STRICTGPD)
open import Bicategories.Pseudofunctor.Base using (Pseudofunctor)
open import Bicategories.Pseudofunctor.Properties using (idPseudofunctor)
open import Bicategories.WeakBiequivalence.Base
open import Bicategories.WeakBiequivalence.Properties using (isWeakBiequivalenceId)
open import Bicategories.Localization.Base
open import Bicategories.Localization.Identity
open import Bicategories.Localization.Comparison
open import Bicategories.Principles.SetChoice using (SetChoice)
open import Bicategories.Groupoids.Families.Base
  using (FAMGRP; skeletalInclusion)
open import Bicategories.Groupoids.Skeletal

open Bicategory using (Ob; Cell)
open WeakInverse
open InverseData

private
  module _ {ℓ} {G H : Ob (STRICTGPD ℓ)} {f : Cell (STRICTGPD ℓ) G H} where
    categoricalInverse : InverseData (STRICTGPD ℓ) {G} {H} f → WeakInverse f
    categoricalInverse d .invFunc = d .inverse
    categoricalInverse d .η = FUNCTORIso→NatIso _ _ (d .unit)
    categoricalInverse d .ε = FUNCTORIso→NatIso _ _ (d .counit)

    bicategoricalInverse : WeakInverse f → InverseData (STRICTGPD ℓ) {G} {H} f
    bicategoricalInverse d .inverse = d .invFunc
    bicategoricalInverse d .unit = NatIso→FUNCTORIso _ _ (d .η)
    bicategoricalInverse d .counit = NatIso→FUNCTORIso _ _ (d .ε)

isWeakBiequivalenceSkeletalInclusion≃SetChoice : ∀ {ℓ} →
  isWeakBiequivalence (skeletalInclusion {ℓ}) ≃ SetChoice ℓ
isWeakBiequivalenceSkeletalInclusion≃SetChoice {ℓ} =
  propBiimpl→Equiv (isPropIsWeakBiequivalence skeletalInclusion)
    (isPropΠ λ _ → PT.squash₁) toSkeletons fromSkeletons
  ∙ₑ strictSkeletons≃SetChoice
  where
  toSkeletons : isWeakBiequivalence (skeletalInclusion {ℓ}) → StrictSkeletons ℓ
  toSkeletons w G = PT.map
    (λ (K , f , d) → K , equivᶜ f
      PT.∣ categoricalInverse {G = K .fst} {H = G} (d .AdjointStructure.dataOfInverse) ∣₁)
    (w .snd G)

  fromSkeletons : StrictSkeletons ℓ → isWeakBiequivalence (skeletalInclusion {ℓ})
  fromSkeletons sk .fst x y = isWeakBiequivalenceId (STRICTGPD ℓ) .fst (x .fst) (y .fst)
  fromSkeletons sk .snd G = PT.rec PT.squash₁
    (λ (K , equivᶜ f e) → PT.map (λ d → K , f ,
      adjointify (STRICTGPD ℓ) {a = K .fst} {b = G}
        (bicategoricalInverse {G = K .fst} {H = G} d)) e)
    (sk G)
```

A weak equivalence between skeletal strict groupoids has an inverse
functor. The identity therefore localizes the marking by weak
equivalences. Any other localization of that marking admits a mere
biequivalence from the skeletal bicategory over the source.

```agda
skeletalMarking : ∀ {ℓ} → Marking (FAMGRP ℓ) ℓ
skeletalMarking _ _ = isWeakEquivalence

skeletalIdentityLocalization : ∀ {ℓ} →
  isLocalization (skeletalMarking {ℓ}) (idPseudofunctor (FAMGRP ℓ))
skeletalIdentityLocalization {ℓ} =
  identityLocalization {B = FAMGRP ℓ} (skeletalMarking {ℓ}) inverts
  where
  inverts : Inverts (skeletalMarking {ℓ}) (idPseudofunctor (FAMGRP ℓ))
  inverts G H f w =
    let d = skeletalWeakInverse {F = f} (G .snd) (H .snd) (H .fst .fst .snd) w
    in record { inverse = d .invFunc
              ; unit = NatIso→FUNCTORIso _ _ (d .η)
              ; counit = NatIso→FUNCTORIso _ _ (d .ε) }

compareSkeletalLocalization : ∀ {ℓ a b c} {L : Bicategory a b c}
  (J : Pseudofunctor (FAMGRP ℓ) L) → isLocalization skeletalMarking J
  → PT.∥ BiequivalenceOver {J = idPseudofunctor (FAMGRP ℓ)} {K = J} ∥₁
compareSkeletalLocalization {ℓ} J =
  compareLocalizations skeletalMarking (idPseudofunctor (FAMGRP ℓ)) J
    skeletalIdentityLocalization
```

For arbitrary strict groupoids, use a skeleton of each endpoint.
The transported weak equivalence has an inverse between the
skeleta. Its counit, transported back to the original target,
gives representatives for the original functor.

```agda
strictWeakInverseFromSkeletons : ∀ {ℓ} → StrictSkeletons ℓ
  → {G H : Ob (STRICTGPD ℓ)} {f : Cell (STRICTGPD ℓ) G H}
  → isWeakEquivalence f → PT.∥ WeakInverse f ∥₁
strictWeakInverseFromSkeletons {ℓ} sk {G} {H} {f} w =
  PT.rec PT.squash₁ (λ (K , equivᶜ i e) →
    PT.rec PT.squash₁ (λ (L , equivᶜ j d) →
      PT.map2 (inverseFrom K L i j) e d) (sk H)) (sk G)
  where
  inverseFrom : (K L : SkeletalStrictGpd ℓ)
    (i : Functor (K .fst .fst .fst) (G .fst .fst))
    (j : Functor (L .fst .fst .fst) (H .fst .fst))
    → WeakInverse i → WeakInverse j → WeakInverse f
  inverseFrom K L i j e d =
    inverseWithRepresentatives f (w .isWeakEquivalence.fullfaith) λ y →
      let z = d .invFunc ⟅ y ⟆
          x = v .invFunc ⟅ z ⟆
      in i ⟅ x ⟆ ,
         ⋆Iso (invIso (at (d .ε) (f ⟅ i ⟅ x ⟆ ⟆)))
           (⋆Iso (F-Iso {F = j} (at (v .ε) z)) (at (d .ε) y))
    where
    at : ∀ {C D : Category ℓ ℓ} {P Q : Functor C D} (n : NatIso P Q)
      (x : C .Category.ob) → CatIso D (P ⟅ x ⟆) (Q ⟅ x ⟆)
    at n x = NatIso.trans n ⟦ x ⟧ , NatIso.nIso n x

    transported = d .invFunc ∘F (f ∘F i)
    transportedWeak : isWeakEquivalence transported
    transportedWeak = weakComposite {F = f ∘F i} {G = d .invFunc}
      (weakComposite {F = i} {G = f} (isEquiv→isWeakEquiv {F = i} PT.∣ e ∣₁) w)
      (isEquiv→isWeakEquiv {F = d .invFunc} PT.∣ symWeakInverse d ∣₁)
    v : WeakInverse transported
    v = skeletalWeakInverse {F = transported} (K .snd) (L .snd)
      (L .fst .fst .snd) transportedWeak

strictMarking : ∀ {ℓ} → Marking (STRICTGPD ℓ) ℓ
strictMarking _ _ = isWeakEquivalence

strictIdentityMerelyInverts : ∀ {ℓ} → SetChoice ℓ →
  MerelyInverts (strictMarking {ℓ}) (idPseudofunctor (STRICTGPD ℓ))
strictIdentityMerelyInverts {ℓ} ac G H f w =
  PT.map (bicategoricalInverse {G = G} {H = H} {f = f})
    (strictWeakInverseFromSkeletons (invEq strictSkeletons≃SetChoice ac)
      {G = G} {H = H} {f = f} w)
```

For a roof $G\xleftarrow{w}A\xrightarrow{n}H$, let $v$ be an
inverse of $w$ obtained from the skeleta. Ordinary Rezk completion
sends $n\circ v$ to the interpretation of the roof. The unit
$1_A\cong v\circ w$ gives the comparison after restriction to $A$.
Every functor between the completions has an iso-comma roof, so
this proves local essential surjectivity of the strict fraction
inclusion from set choice.

```agda
open import Bicategories.Categories.Reflection.Base
  using (reflectFunctor; reflectFunctorβ)
open import Bicategories.Groupoids.Completion.Maps using (module Computation)
open import Bicategories.Categories.Completion.Comparison using (module Homs)
open import Bicategories.Categories.RezkCompletion
  using (RezkCompletion; completion; unit; univalent)
open import Bicategories.Localization.Fractions.Base
  using (module CategoryClass; module Roofs)
open import Bicategories.Localization.Fractions.Instances using (strictGroupoids)
open import Bicategories.Localization.Fractions.SmallHoms using (module Presentation)

module StrictFractionsFromSkeletons {ℓ}
  (R : (C : Category ℓ ℓ) → RezkCompletion C ℓ ℓ)
  (weak : (C : Category ℓ ℓ) → isWeakEquivalence (unit (R C))) where
  private
    P = strictGroupoids ℓ
    Object = CategoryClass.Object P
    module Roof = Roofs P
    module Small = Presentation P (λ x → R (x .fst)) (λ x → weak (x .fst))
    module Homs' = Homs {X = Object} fst (λ x → R (x .fst)) (λ x → weak (x .fst))
    module Strict = Computation R weak

    nest : Object → Ob (STRICTGPD ℓ)
    nest (C , s , g) = (C , s) , g

    flatten : Ob (STRICTGPD ℓ) → Object
    flatten ((C , s) , g) = C , s , g

  roofAsFunctor : StrictSkeletons ℓ → {G H : Object} (r : Roof.Roof G H)
    → PT.∥ Σ[ f ∈ Functor (G .fst) (H .fst) ]
        reflectFunctor (R (G .fst)) (R (H .fst)) f ≡ Small.interpret r ∥₁
  roofAsFunctor sk {G} {H} r =
    PT.map (λ d → n ∘F d .invFunc , represents d)
      (strictWeakInverseFromSkeletons sk {G = nest A} {H = nest G} {f = w}
        (r .Roof.Roof.leftWeak))
    where
    A = r .Roof.Roof.middle
    w = r .Roof.Roof.left
    n = r .Roof.Roof.right
    rG = R (G .fst)
    rH = R (H .fst)

    represents : (d : WeakInverse w) →
      reflectFunctor rG rH (n ∘F d .invFunc) ≡ Small.interpret r
    represents d = sym (Small.identify r K
      ( K ∘F (unit rG ∘F w)                   ≡⟨ F-assoc ⟩
        (K ∘F unit rG) ∘F w                   ≡⟨ cong (_∘F w) (reflectFunctorβ rG rH f) ⟩
        (unit rH ∘F (n ∘F d .invFunc)) ∘F w  ≡⟨ cong (_∘F w) F-assoc ⟩
        ((unit rH ∘F n) ∘F d .invFunc) ∘F w  ≡⟨ sym F-assoc ⟩
        (unit rH ∘F n) ∘F (d .invFunc ∘F w)  ≡⟨ sym (NatIsoToPath (univalent rH)
                                                    ((unit rH ∘F n) ∘ʳi d .η)) ⟩
        (unit rH ∘F n) ∘F Id                 ≡⟨ F-lUnit ⟩
        unit rH ∘F n                         ∎ ))
      where
      f = n ∘F d .invFunc
      K = reflectFunctor rG rH f

  strictSkeletons→strictFractionInclusionWeak : StrictSkeletons ℓ
    → isWeakBiequivalence Strict.fractionInclusion
  strictSkeletons→strictFractionInclusionWeak sk .fst G H =
    Homs'.lifts→local lifts (flatten G) (flatten H)
    where
    lifts : Homs'.Lifts
    lifts G' H' K = PT.map
      (λ (f , p) → f , pathToNatIso (p ∙ Small.interpretPresent {G = G'} {H = H'} K))
      (roofAsFunctor sk (Small.present {G = G'} {H = H'} K))
  strictSkeletons→strictFractionInclusionWeak sk .snd G =
    PT.∣ nest G , idAdjointEquivalence Strict.strictFractions G ∣₁

  strictSkeletons≃strictFractionInclusionWeak : StrictSkeletons ℓ
    ≃ isWeakBiequivalence Strict.fractionInclusion
  strictSkeletons≃strictFractionInclusionWeak = propBiimpl→Equiv
    (isPropΠ λ _ → PT.squash₁) (isPropIsWeakBiequivalence Strict.fractionInclusion)
    strictSkeletons→strictFractionInclusionWeak
    (λ w → invEq strictSkeletons≃SetChoice
      (Strict.isWeakBiequivalenceInclusion≃SetChoice .fst w))
```
