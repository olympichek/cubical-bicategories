# Set choice from augmentation torsors

The fiber over any element of a group homomorphism is a torsor
for the kernel when it is merely inhabited. The augmentation of a
free group sends every generator to $1$, so its fiber over $1$ is
merely inhabited whenever the set of generators is. With decidable
equality on the generators, each point of this fiber has a nonempty
reduced word. Its first letter gives an element of the original set.

```agda
module Bicategories.Principles.TorsorChoice.FreeGroup where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Data.Int using (pos; 0≢1-ℤ)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Axiom.ExcludedMiddle using (LEM)
open import Cubical.Algebra.Group using (Group; GroupStr; module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.Free as Free using ()
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Subgroup using (Subgroup; isSubgroup; Subgroup→Group)
open import Cubical.HITs.FreeGroup using (freeGroupGroup; η; windingHom)
open import Cubical.HITs.FreeGroup.NormalForm using (≟→normalForm)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; map)
open import Bicategories.Principles.SetChoice using (SetChoice)
open import Bicategories.Principles.TorsorChoice.Base using (Torsor; TorsorChoice)

private
  module _ {ℓ} {G : Group ℓ} {H : Group ℓ-zero} (φ : GroupHom G H) where
    private
      module G = GroupStr (snd G)
      module H = GroupStr (snd H)
      module φ = IsGroupHom (snd φ)
      f = fst φ

      -- Lift the kernel predicate to the universe of the source group.
      kernelProp : ∀ g → isProp (Lift ℓ (f g ≡ H.1g))
      kernelProp _ = isOfHLevelLift 1 (H.is-set _ _)

      kernel : Subgroup G
      fst kernel g = Lift ℓ (f g ≡ H.1g) , kernelProp g
      isSubgroup.id-closed (snd kernel) = lift φ.pres1
      isSubgroup.op-closed (snd kernel) {x} {y} p q =
        lift (φ.pres· x y ∙∙ cong₂ H._·_ (lower p) (lower q) ∙∙ H.·IdR _)
      isSubgroup.inv-closed (snd kernel) {x} p =
        lift (φ.presinv x ∙∙ cong H.inv (lower p) ∙∙ GroupTheory.inv1g H)

    KernelGroup : Group ℓ
    KernelGroup = Subgroup→Group G kernel

    fiberTorsor : (b : fst H) → ∥ fiber f b ∥₁ → Torsor KernelGroup
    fiberTorsor b inhab = record
      { carrier = fiber f b , isSetΣ G.is-set (λ _ → isProp→isSet fiberProp)
      ; inhabited = inhab
      ; act = act
      ; unit = λ t → Σ≡Prop (λ _ → fiberProp) (G.·IdL (fst t))
      ; assoc = λ g h t → Σ≡Prop (λ _ → fiberProp)
          (sym (G.·Assoc (fst g) (fst h) (fst t)))
      ; regular = λ t → isoToIsEquiv (translation t)
      }
      where
      fiberProp : ∀ {g} → isProp (f g ≡ b)
      fiberProp = H.is-set _ _

      act : fst KernelGroup → fiber f b → fiber f b
      act (g , p) (t , q) =
        g G.· t , φ.pres· g t ∙∙ cong₂ H._·_ (lower p) q ∙∙ H.·IdL b

      difference : fiber f b → fiber f b → fst KernelGroup
      difference (s , p) (t , q) = s G.· G.inv t ,
        lift (f (s G.· G.inv t)     ≡⟨ φ.pres· s (G.inv t) ⟩
              f s H.· f (G.inv t)   ≡⟨ cong₂ H._·_ p (φ.presinv t ∙ cong H.inv q) ⟩
              b H.· H.inv b          ≡⟨ H.·InvR b ⟩
              H.1g                   ∎)

      translation : (t : fiber f b) → Iso (fst KernelGroup) (fiber f b)
      Iso.fun (translation t) g = act g t
      Iso.inv (translation t) s = difference s t
      Iso.sec (translation (t , _)) (s , _) = Σ≡Prop (λ _ → fiberProp)
        (sym (G.·Assoc s (G.inv t) t) ∙∙ cong (s G.·_) (G.·InvL t) ∙∙ G.·IdR s)
      Iso.ret (translation (t , _)) (g , _) = Σ≡Prop kernelProp
        (sym (G.·Assoc g t (G.inv t)) ∙∙ cong (g G.·_) (G.·InvR t) ∙∙ G.·IdR g)

  module Augmentation {ℓ} (A : hSet ℓ) where
    private
      F = freeGroupGroup (fst A)
      ε : GroupHom F ℤGroup
      ε = windingHom

      module Word = Free.NF F η

    kernelGroup : Group ℓ
    kernelGroup = KernelGroup ε

    torsor : ∥ fst A ∥₁ → Torsor kernelGroup
    torsor inhab =
      fiberTorsor ε (pos 1) (PT.map (λ a → η a , refl) inhab)

    point→generator : LEM ℓ → fiber (fst ε) (pos 1) → fst A
    point→generator em (g , p) =
      head (≟→normalForm (λ a b → em (snd A a b)) g)
      where
      head : Word.NF g → fst A
      head ([] Word.nf q , _) = Empty.rec (0≢1-ℤ (cong (fst ε) q ∙ p))
      head (((_ , a) ∷ _) Word.nf _ , _) = a

torsorChoiceWithLEM→setChoice : ∀ {ℓ} → LEM ℓ → TorsorChoice ℓ → SetChoice ℓ
torsorChoiceWithLEM→setChoice em tc S A inhab =
  PT.map (λ choose s → Augmentation.point→generator (A s) em (choose s))
    (tc S (λ s → Augmentation.kernelGroup (A s))
      (λ s → Augmentation.torsor (A s) (inhab s)))
```
