# The skeletal and strict completion diagrams

The two factorizations use the same completed homs. The upper square compares the inclusion of skeletal objects before and after the homs have been replaced. The next square compares the two interpretations of those homs in univalent groupoids. Its object actions agree because representability is a proposition.

<figure class="result-map" id="groupoid-comparison" aria-labelledby="saturation-map-caption">
<figcaption id="saturation-map-caption">Completion of skeletal and strict groupoids</figcaption>

The horizontal arrows are inclusions. Each $\equiv$ links to the proof that the two composites agree.

<div class="result-map-grid">

[Families of groups](../Families/Base.lagda.md?plain=1#L20){.result-map-node}

[Skeletal inclusion](../Families/Base.lagda.md?plain=1#L23 "Skeletal inclusion"){.result-map-jump .result-map-across aria-label="Skeletal inclusion"}

[Strict groupoids](../../Instances/Groupoids.lagda.md?plain=1#L36){.result-map-node}

[Saturation](Base.lagda.md?plain=1#L38){.result-map-jump .result-map-down}

[[≡]{.map-equality} Saturation square](Diagram.lagda.md?plain=1#L85 "Saturation square"){.result-map-jump .result-map-proof aria-label="Saturation square"}

[Fraction inclusion](../Completion/Maps.lagda.md?plain=1#L167){.result-map-jump .result-map-down}

[Saturated families of groups](Base.lagda.md?plain=1#L35){.result-map-node}

[Inclusion](Base.lagda.md?plain=1#L53 "Include saturated families in strict fractions"){.result-map-jump .result-map-across aria-label="Include saturated families in strict fractions"}

[Fractions of strict groupoids](../Completion/Maps.lagda.md?plain=1#L160){.result-map-node}

[Split inter&shy;pretation](../Saturation.lagda.md?plain=1#L112){.result-map-jump .result-map-down aria-label="Split interpretation"}

[[≡]{.map-equality} Inter&shy;pretation square](Diagram.lagda.md?plain=1#L100 "Interpretation square"){.result-map-jump .result-map-proof aria-label="Interpretation square"}

[Repre&shy;sentable inter&shy;pretation](../Completion/Maps.lagda.md?plain=1#L255){.result-map-jump .result-map-down aria-label="Representable interpretation"}

[Split univalent groupoids](../Saturation.lagda.md?plain=1#L47){.result-map-node}

[Inclusion](../Saturation.lagda.md?plain=1#L71 "Include split groupoids in representable groupoids"){.result-map-jump .result-map-across aria-label="Include split groupoids in representable groupoids"}

[Univalent groupoids with a strict presen&shy;tation](../Completion/Maps.lagda.md?plain=1#L47){.result-map-node aria-label="Univalent groupoids with a strict presentation"}

[Split inclusion<svg class="result-map-diagonal-path" width="100%" height="100%" viewBox="0 0 100 100" preserveAspectRatio="none" aria-hidden="true" focusable="false"><path class="result-map-diagonal-hit" d="M10 0 V48 L72 86 V100" vector-effect="non-scaling-stroke" /><path d="M10 0 V48 L72 86 V100" vector-effect="non-scaling-stroke" /></svg>](../Saturation.lagda.md?plain=1#L54){.result-map-jump .result-map-down .result-map-diagonal .result-map-diagonal-left}

[[≡]{.map-equality} Image triangle](Diagram.lagda.md?plain=1#L75 "Image triangle"){.result-map-jump .result-map-proof .result-map-triangle-proof aria-label="Image triangle"}

[Repre&shy;sentable inclusion<svg class="result-map-diagonal-path" width="100%" height="100%" viewBox="0 0 100 100" preserveAspectRatio="none" aria-hidden="true" focusable="false"><path class="result-map-diagonal-hit" d="M90 0 V48 L28 86 V100" vector-effect="non-scaling-stroke" /><path d="M90 0 V48 L28 86 V100" vector-effect="non-scaling-stroke" /></svg>](../Completion/Maps.lagda.md?plain=1#L47){.result-map-jump .result-map-down .result-map-diagonal .result-map-diagonal-right aria-label="Representable inclusion"}

[Univalent groupoids](../../Instances/Groupoids.lagda.md?plain=1#L39){.result-map-node .result-map-target}

</div>

</figure>

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Groupoids.Saturation.Diagram where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.PropositionalTruncation using (squash₁)
open import Cubical.Categories.Category
open import Cubical.Categories.Equivalence.WeakEquivalence
open import Bicategories.Pseudofunctor.Base
open import Bicategories.Pseudofunctor.Composition
open import Bicategories.Pseudofunctor.Path
open import Bicategories.WeakBiequivalence.Descent.Pullback
open import Bicategories.Categories.RezkCompletion using (RezkCompletion; unit)
open import Bicategories.Groupoids.Families.Base using (skeletalInclusion)
open import Bicategories.Groupoids.Completion.Maps
  using (module Computation; representableInclusion)
open import Bicategories.Groupoids.Saturation

open Pseudofunctor

imageInclusionTriangle : ∀ {ℓ}
  → representableInclusion ℓ ∘P splitToRepresentable ≡ splitInclusion
imageInclusionTriangle = compIdLeft splitInclusion

module Comparison {ℓ} (R : (C : Category ℓ ℓ) → RezkCompletion C ℓ ℓ)
  (weak : (C : Category ℓ ℓ) → isWeakEquivalence (unit (R C))) where
  open FamilyMaps R weak
  open SaturatedMaps R weak
  private module Strict = Computation R weak

  saturationSquare : saturatedToStrictFractions ∘P saturation
    ≡ Strict.fractionInclusion ∘P skeletalInclusion
  saturationSquare =
    compIdLeft (pull fst Strict.fractionInclusion) ∙
      sym (compositionPull fst Strict.fractionInclusion)

  private
    splitToRepresentableDirect = pull (saturatedToStrictFractions .F₀)
      Strict.fractionToRepresentable

    splitSide = splitToRepresentable ∘P saturatedToSplit

    splitObjectLine : splitSide .F₀ ≡ splitToRepresentableDirect .F₀
    splitObjectLine = funExt λ a → Σ≡Prop (λ _ → squash₁) refl

  interpretationSquare : splitToRepresentable ∘P saturatedToSplit
    ≡ Strict.fractionToRepresentable ∘P saturatedToStrictFractions
  interpretationSquare =
    pseudofunctorPath {F = splitSide} {G = splitToRepresentableDirect}
      splitObjectLine
      (λ i → compIdLeft splitToRepresentableDirect i .Fₕ)
      (λ i → compIdLeft splitToRepresentableDirect i .unit)
      (λ i {x} {y} {z} → compIdLeft splitToRepresentableDirect i .compositor {x} {y} {z})
    ∙ sym (compositionPull (saturatedToStrictFractions .F₀) Strict.fractionToRepresentable)

  splitTriangle : splitInclusion ∘P saturatedToSplit ≡ saturatedToUnivalent
  splitTriangle = compIdLeft saturatedToUnivalent

  representableTriangle : representableInclusion ℓ ∘P Strict.fractionToRepresentable
    ≡ Strict.strictFractionToUnivalent
  representableTriangle = compIdLeft Strict.strictFractionToUnivalent

  familyCompletionTriangle : familyCompletion ≡ Strict.canonical ∘P skeletalInclusion
  familyCompletionTriangle =
    cong (_∘P saturation)
      (sym (compositionPull (saturatedToStrictFractions .F₀) Strict.strictFractionToUnivalent))
    ∙ sym (compAssoc Strict.strictFractionToUnivalent saturatedToStrictFractions saturation)
    ∙ cong (Strict.strictFractionToUnivalent ∘P_) saturationSquare
    ∙ compAssoc Strict.strictFractionToUnivalent Strict.fractionInclusion skeletalInclusion

  splitFamilyCompletionTriangle : splitInclusion ∘P familyToSplit ≡ familyCompletion
  splitFamilyCompletionTriangle =
    compAssoc splitInclusion saturatedToSplit saturation
    ∙ cong (_∘P saturation) splitTriangle
```
