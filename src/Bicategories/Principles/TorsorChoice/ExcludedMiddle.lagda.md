# Torsor choice implies excluded middle

For a proposition $P$, identify the two elements of the Boolean group precisely when $P$ holds. The fibers of the resulting quotient are torsors for the subgroup whose nonidentity element belongs to it precisely when $P$ holds. A simultaneous choice in the fibers embeds the quotient in the Boolean set, letting us decide equality of the two quotient classes and hence decide $P$.

```agda
module Bicategories.Principles.TorsorChoice.ExcludedMiddle where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool; true; false; isSetBool; _≟_)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)
open import Cubical.HITs.SetQuotients as SQ using (_/_; [_]; eq/; squash/)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.Relation.Binary using (module BinaryRelation)
open import Cubical.Relation.Nullary using (Dec; yes; no; isPropDec)
open import Cubical.Axiom.ExcludedMiddle using (LEM)
open import Cubical.Algebra.Group.Base using (Group; GroupStr; makeGroup-right)
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Bicategories.Principles.TorsorChoice.Base

private
  module _ {ℓ} (P : Type ℓ) (propP : isProp P) where
    open GroupStr (snd BoolGroup) using (_·_; ·Assoc; ·IdR; ·InvR)

    N : Bool → Type ℓ
    N true = Unit*
    N false = P

    propN : (b : Bool) → isProp (N b)
    propN true = isPropUnit*
    propN false = propP

    closed : (a b : Bool) → N a → N b → N (a · b)
    closed true b _ nb = nb
    closed false true na _ = na
    closed false false _ _ = tt*

    subgroup : Group ℓ
    subgroup = makeGroup-right (true , tt*)
      (λ (a , na) (b , nb) → (a · b) , closed a b na nb)
      (λ a → a) (isSetΣSndProp isSetBool propN)
      (λ a b c → Σ≡Prop propN (·Assoc (fst a) (fst b) (fst c)))
      (λ a → Σ≡Prop propN (·IdR (fst a)))
      (λ a → Σ≡Prop propN (·InvR (fst a)))

    undoRight : (a b : Bool) → (a · b) · b ≡ a
    undoRight true true = refl
    undoRight true false = refl
    undoRight false true = refl
    undoRight false false = refl

    R : Bool → Bool → Type ℓ
    R a b = N (a · b)

    relRefl : (a : Bool) → R a a
    relRefl a = subst N (sym (·InvR a)) tt*

    relSym : (a b : Bool) → R a b → R b a
    relSym true true p = p
    relSym true false p = p
    relSym false true p = p
    relSym false false p = p

    relTrans : (a b c : Bool) → R a b → R b c → R a c
    relTrans true true c _ q = q
    relTrans true false true _ _ = tt*
    relTrans true false false p _ = p
    relTrans false true true p _ = p
    relTrans false true false _ _ = tt*
    relTrans false false c _ q = q

    Q : Type ℓ
    Q = Bool / R

    decode : (a b : Bool) → Path Q [ a ] [ b ] → R a b
    decode = SQ.effective (λ a b → propN (a · b)) (BinaryRelation.equivRel relRefl relSym relTrans)

    Fiber : Q → Type ℓ
    Fiber = fiber ([_] {R = R})

    translate : (q : Q) → fst subgroup → Fiber q → Fiber q
    translate q (a , na) (b , p) =
      (a · b) , eq/ (a · b) b (subst N (sym (undoRight a b)) na) ∙ p

    translationIso : (q : Q) (t : Fiber q) → Iso (fst subgroup) (Fiber q)
    translationIso q (b , p) .Iso.fun a = translate q a (b , p)
    translationIso q (b , p) .Iso.inv (c , r) = (c · b) , decode c b (r ∙ sym p)
    translationIso q (b , p) .Iso.sec (c , r) =
      Σ≡Prop (λ c → squash/ [ c ] q) (undoRight c b)
    translationIso q (b , p) .Iso.ret (a , na) = Σ≡Prop propN (undoRight a b)

    torsor : (q : Q) → Torsor subgroup
    torsor q .Torsor.carrier = Fiber q , isSetΣSndProp isSetBool λ b → squash/ [ b ] q
    torsor q .Torsor.inhabited = SQ.[]surjective q
    torsor q .Torsor.act = translate q
    torsor q .Torsor.unit t = Σ≡Prop (λ b → squash/ [ b ] q) refl
    torsor q .Torsor.assoc a b t = Σ≡Prop (λ c → squash/ [ c ] q)
      (sym (·Assoc (fst a) (fst b) (fst t)))
    torsor q .Torsor.regular t = isoToIsEquiv (translationIso q t)

    decide : ((q : Q) → Fiber q) → Dec P
    decide section with fst (section [ true ]) ≟ fst (section [ false ])
    ... | yes e = yes (decode true false
      (sym (snd (section [ true ])) ∙∙ cong [_] e ∙∙ snd (section [ false ])))
    ... | no n = no (λ p → n (cong (λ q → fst (section q)) (eq/ true false p)))

torsorChoice→ExcludedMiddle : ∀ {ℓ} → TorsorChoice ℓ → LEM ℓ
torsorChoice→ExcludedMiddle tc {A = P} propP =
  PT.rec (isPropDec propP) (decide P propP)
    (tc (_ , squash/) (λ _ → subgroup P propP) (torsor P propP))
```
