# Choice for families of torsors

A left torsor for a group $G$ is a merely inhabited set with a $G$-action such that translation from every point is an equivalence. Torsor choice selects a point in every member of a set-indexed family of torsors, under a single propositional truncation. The acting group may vary with the index.

```agda
module Bicategories.Principles.TorsorChoice.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Algebra.Group.Base
open import Cubical.HITs.PropositionalTruncation
open import Bicategories.Principles.SetChoice using (SetChoice)

record Torsor {ℓ} (G : Group ℓ) : Type (ℓ-suc ℓ) where
  private module G = GroupStr (snd G)
  field
    carrier : hSet ℓ
    inhabited : ∥ fst carrier ∥₁
    act : fst G → fst carrier → fst carrier
    unit : ∀ t → act G.1g t ≡ t
    assoc : ∀ g h t → act (g G.· h) t ≡ act g (act h t)
    regular : ∀ t → isEquiv (λ g → act g t)

TorsorChoice : (ℓ : Level) → Type (ℓ-suc ℓ)
TorsorChoice ℓ =
  (S : hSet ℓ) (G : fst S → Group ℓ) (T : (s : fst S) → Torsor (G s))
  → ∥ ((s : fst S) → fst (Torsor.carrier (T s))) ∥₁

isPropTorsorChoice : ∀ {ℓ} → isProp (TorsorChoice ℓ)
isPropTorsorChoice = isPropΠ3 λ _ _ _ → squash₁

setChoice→torsorChoice : ∀ {ℓ} → SetChoice ℓ → TorsorChoice ℓ
setChoice→torsorChoice ac S G T =
  ac S (λ s → Torsor.carrier (T s)) (λ s → Torsor.inhabited (T s))
```
