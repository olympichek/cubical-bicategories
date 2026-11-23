# The largest locally univalent full subbicategory of precategories

Fernando Chu asked whether the univalent categories form the largest univalent full subbicategory of precategories. Local univalence alone forces every object of a full subbicategory to be a univalent category.

Fix an object $x$ of a precategory $C$ and write $K_x$ for the constant endofunctor at $x$. If the endofunctor category is univalent, the type of pairs $(F, \alpha : K_x \cong F)$ is contractible. Each pair $(y, f : x \cong y)$ determines such a pair by taking $F = K_y$ and giving $\alpha$ the component $f$ everywhere. Evaluating at $x$ recovers $(y,f)$. Thus $\sum_y (x \cong y)$ is a retract of a contractible type and is itself contractible. The fundamental theorem of identity types now gives univalence of $C$.

```agda
module Bicategories.Applications.Categories.Maximality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv.Fiberwise using (recognizeId)
open import Cubical.Data.Sigma using (Σ-cong-equiv-snd)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functors.Constant
open import Cubical.Categories.Instances.Functors
open import Cubical.Categories.NaturalTransformation.Base
open import Bicategories.FullSubbicategory using (FullSubbicategory)
open import Bicategories.Instances.Categories using (CATAt)
open import Bicategories.Univalence using (isLocallyUnivalent)

open Category

isUnivalentFromEndofunctors : ∀ {o h} (C : Category o h)
                            → isUnivalent (FUNCTOR C C) → isUnivalent C
isUnivalentFromEndofunctors C u .isUnivalent.univ x y =
  recognizeId (CatIso C x) idCatIso
    (isContrRetract toConstant evaluate evaluateConstant endIsoContr) y .snd
  where
  End = FUNCTOR C C
  K = Constant C C
  ObjectIso = Σ (C .ob) (CatIso C x)
  EndIso = Σ (End .ob) (CatIso End (K x))

  endIsoContr : isContr EndIso
  endIsoContr = isOfHLevelRespectEquiv 0
    (Σ-cong-equiv-snd (isUnivalent.univEquiv u (K x))) (isContrSingl (K x))

  toConstant : ObjectIso → EndIso
  toConstant (z , f) = K z , NatIso→FUNCTORIso C C record
    { trans = natTrans (λ _ → f .fst) (λ _ → C .⋆IdL _ ∙ sym (C .⋆IdR _))
    ; nIso = λ _ → f .snd
    }

  evaluate : EndIso → ObjectIso
  evaluate (F , α) = F ⟅ x ⟆ , α .fst ⟦ x ⟧ , FUNCTORIso' C C (α .fst) (α .snd) x

  evaluateConstant : (v : ObjectIso) → evaluate (toConstant v) ≡ v
  evaluateConstant v@(z , f) i =
    z , CatIso≡ {C = C} (evaluate (toConstant v) .snd) f refl i
```

A full subbicategory on a predicate $P$ inherits all functors and natural transformations between its objects. For each $C$ satisfying $P$, local univalence at $(C,C)$ therefore gives univalence of its endofunctor category. The lemma then gives $P(C) \to \mathrm{isUnivalent}(C)$, the desired inclusion of objects. Since $\mathrm{UNIVCAT}$ is itself univalent, it is the largest locally univalent full subbicategory. [Univalence of the bicategory of univalent categories](../../Instances/Categories.lagda.md?plain=1#L193)

```agda
largestLocallyUnivalentFullSubbicategory : ∀ {o h k} (P : Category o h → Type k)
  → isLocallyUnivalent (FullSubbicategory (CATAt o h) P)
  → (C : Category o h) → P C → isUnivalent C
largestLocallyUnivalentFullSubbicategory P local C p =
  isUnivalentFromEndofunctors C (local (C , p) (C , p))
```
