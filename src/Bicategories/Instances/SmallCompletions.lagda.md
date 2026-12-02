# Small completions of categories and groupoids

This module gives concrete computations of the small bicategorical Rezk completion. Start with an ordinary category $C$ and write $RC$ for its higher inductive Rezk completion. For objects $C,D$ in each fraction model, the hom-category is $\operatorname{Fun}(RC,RD)$.

The computations are developed for [categories](../Categories/Completion/Small.lagda.md) and [groupoids and families of groups](../Groupoids/Completion/Small.lagda.md).

```agda
module Bicategories.Instances.SmallCompletions where

open import Bicategories.Categories.Completion.Small public
  using (module OrdinaryBiadjunction; module Categories)
open import Bicategories.Groupoids.Completion.Small public
  using (module Groupoids; module Families)
```
