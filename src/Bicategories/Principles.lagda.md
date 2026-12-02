# Choice principles

<figure class="result-map" aria-labelledby="choice-equivalences">
<figcaption id="choice-equivalences">Three equivalent ways to state choice for 1-types</figcaption>

<ol class="choice-alternatives">
<li>

**[Choice for 1-types (AC₁)](Principles/OneTypeChoice.lagda.md?plain=1#L19)**

Every set-indexed family of merely inhabited 1-types merely has a section.

</li>
<li>

**[Both set choice and set covers](Principles/Splitting.lagda.md?plain=1#L66)**

- [Set choice (AC₀)](Principles/SetChoice.lagda.md?plain=1#L18) gives a mere section for set-indexed families of merely inhabited sets.
- Every 1-type merely admits a [set cover](Principles/SetCovers.lagda.md?plain=1#L21), a surjection from a set in the same universe.

</li>
<li>

**[Both torsor choice and splitting](Principles/Relationships.lagda.md?plain=1#L29)**

- [Torsor choice](Principles/TorsorChoice/Base.lagda.md?plain=1#L25) gives a mere section for set-indexed families of torsors.
- [Splitting](Principles/Splitting.lagda.md?plain=1#L29) gives a mere section of each 1-type's projection to its set of connected components.

</li>
</ol>

</figure>

## Individual implications and equivalences

- [Set choice and torsor choice are equivalent](Principles/TorsorChoice.lagda.md?plain=1#L22), and [set choice implies excluded middle](Principles/TorsorChoice.lagda.md?plain=1#L26).
- [Splitting is equivalent to choice for set-indexed families of connected 1-types](Principles/Splitting.lagda.md?plain=1#L48), and [splitting implies set covers](Principles/Splitting.lagda.md?plain=1#L58).

## Presheaf countermodels

- In [the arrow presheaf model](Principles/Countermodels.lagda.md#splitting-without-set-choice), splitting holds and set choice fails.
- In [the presheaf model with a $C_2$-action](Principles/Countermodels.lagda.md#set-covers-without-splitting), set covers hold and splitting fails.

```agda
module Bicategories.Principles where

open import Bicategories.Principles.Relationships public
```
