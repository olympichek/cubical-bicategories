# Strict skeletons of groupoids

A weak equivalence between skeletal strict groupoids induces an equivalence on objects. Full faithfulness lifts the identity along any equality of image objects, and skeletality identifies the endpoints of the lifted arrow. Essential surjectivity gives surjectivity on objects by skeletality of the target.

```agda
module Bicategories.Groupoids.Skeletal where

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport using (transport-filler-ua)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.SetQuotients.Base renaming ([_] to classOf)
import Cubical.HITs.SetQuotients.Properties as SQ
open import Cubical.Relation.Binary using (module BinaryRelation)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Isomorphism
open import Cubical.Categories.Equivalence
open import Cubical.Categories.Equivalence.WeakEquivalence
open import Cubical.Categories.NaturalTransformation
open import Bicategories.Base using (Bicategory)
open import Bicategories.Categories.CategoryPath using (categoryPath)
open import Bicategories.Categories.WeakEquivalence using (weakComposite)
open import Bicategories.Instances.Groupoids
open import Bicategories.Principles.SetChoice using (SetChoice; isPropSetChoice)
open import Bicategories.Categories.FunctorLifting
open import Bicategories.Categories.Presentation using (reindex; inclusion)
open import Bicategories.Groupoids.Skeletal.Base public

open Bicategory using (Ob)
open Category
open Functor
open isWeakEquivalence
open WeakInverse
open NatIso
open NatTrans

skeletalObjectEquivalence : ∀ {o h o′ h′}
  {C : Category o h} {D : Category o′ h′} {F : Functor C D}
  → isSkeletal C → isSkeletal D → isSet (ob D) → isWeakEquivalence F
  → isEquiv (F .F-ob)
skeletalObjectEquivalence {D = D} {F = F} skC skD setD w =
  isEmbedding×isSurjection→isEquiv
    ( injEmbedding setD (λ {x} {y} p →
        skC x y (invIsEq (w .fullfaith x y) (pathToIso {C = D} p .fst)))
    , λ y → PT.map (λ (x , e) → x , skD (F ⟅ x ⟆) y (e .fst)) (w .esssurj y))
```

The object and hom equivalences give a path of categories whose transport
functor agrees with the given functor. Path induction supplies a strict
inverse for transport, so both inverse laws are paths of functors.

```agda
StrictInverse : ∀ {o h} {C D : Category o h} → Functor C D → Type (ℓ-max o h)
StrictInverse {C = C} {D = D} F = Σ[ G ∈ Functor D C ]
  ((G ∘F F ≡ Id) × (F ∘F G ≡ Id))

private
  module _ {o h} {C D : Category o h} (F : Functor C D)
    (e : isEquiv (F .F-ob)) (ff : isFullyFaithful F) where

    p : C ≡ D
    p = categoryPath F e ff

    transportFunctorβ : TransportFunctor p ≡ F
    transportFunctorβ = Functor≡ (λ x → transportRefl (F ⟅ x ⟆))
      (λ {x} {y} f → (λ j → transport
        (λ i → p i [ transport-filler-ua (F .F-ob , e) x j i
                   , transport-filler-ua (F .F-ob , e) y j i ]) f)
        ▷ transportRefl _)

  transportIdentity : ∀ {o h} (C : Category o h) → TransportFunctor (refl {x = C}) ≡ Id
  transportIdentity C = Functor≡ (λ x → transportRefl x)
    λ {x} {y} f j → transp (λ i →
      C [ transp (λ _ → ob C) (j ∨ ~ i) x
        , transp (λ _ → ob C) (j ∨ ~ i) y ]) j f

  transportInverse : ∀ {o h} {C D : Category o h} (p : C ≡ D)
    → StrictInverse (TransportFunctor p)
  transportInverse {C = C} = J (λ D p → StrictInverse (TransportFunctor p))
    (Id , cong (Id ∘F_) (transportIdentity C) ∙ Functor≡ (λ _ → refl) (λ _ → refl)
        , cong (_∘F Id) (transportIdentity C) ∙ Functor≡ (λ _ → refl) (λ _ → refl))

weakEquivalenceBetweenSkeletal→isomorphism : ∀ {o h}
  {C D : Category o h} {F : Functor C D}
  → isSkeletal C → isSkeletal D → isSet (ob D) → isWeakEquivalence F
  → StrictInverse F
weakEquivalenceBetweenSkeletal→isomorphism {F = F} skC skD setD w =
  subst StrictInverse (transportFunctorβ F e (w .fullfaith))
    (transportInverse (categoryPath F e (w .fullfaith)))
  where
  e = skeletalObjectEquivalence {F = F} skC skD setD w

skeletalWeakInverse : ∀ {o h} {C D : Category o h} {F : Functor C D}
  → isSkeletal C → isSkeletal D → isSet (ob D) → isWeakEquivalence F → WeakInverse F
skeletalWeakInverse {F = F} skC skD setD w =
  let (G , left , right) = weakEquivalenceBetweenSkeletal→isomorphism {F = F} skC skD setD w
  in record { invFunc = G ; η = pathToNatIso (sym left) ; ε = pathToNatIso right }
```

With representatives fixed, the lift of the target identity gives the inverse functor and counit. Full faithfulness lifts the inverse counit at each image object to the unit.

```agda
module _ {ℓ} {C D : Category ℓ ℓ} (F : Functor C D) (ff : isFullyFaithful F)
  (r : Representatives F ff (𝟙⟨ D ⟩)) where
  open LiftFunctor F ff (𝟙⟨ D ⟩) r

  private
    unitAt : (x : ob C) → CatIso C x (lift ⟅ F ⟅ x ⟆ ⟆)
    unitAt x = liftIso {F = F} ff
      (symNatIso comparison .trans ⟦ F ⟅ x ⟆ ⟧ , symNatIso comparison .nIso (F ⟅ x ⟆))

  inverseWithRepresentatives : WeakInverse F
  inverseWithRepresentatives .invFunc = lift
  inverseWithRepresentatives .ε = comparison
  inverseWithRepresentatives .η .trans .N-ob x = unitAt x .fst
  inverseWithRepresentatives .η .nIso x = unitAt x .snd
  inverseWithRepresentatives .η .trans .N-hom {x} {y} f =
    isFullyFaithful→Faithful {F = F} ff _ _ _ _
      ( F .F-seq _ _
      ∙ cong (λ k → (F ⟪ f ⟫) ⋆⟨ D ⟩ k) imageY
      ∙ symNatIso comparison .trans .N-hom (F ⟪ f ⟫)
      ∙ cong (λ k → k ⋆⟨ D ⟩ (F ⟪ lift ⟪ F ⟪ f ⟫ ⟫ ⟫)) (sym imageX)
      ∙ sym (F .F-seq _ _) )
    where
    imageX = secIsEq (ff x _) (symNatIso comparison .trans ⟦ F ⟅ x ⟆ ⟧)
    imageY = secIsEq (ff y _) (symNatIso comparison .trans ⟦ F ⟅ y ⟆ ⟧)

StrictSkeletons : (ℓ : Level) → Type (ℓ-suc ℓ)
StrictSkeletons ℓ = (G : Ob (STRICTGPD ℓ))
  → ∥ Σ[ K ∈ SkeletalStrictGpd ℓ ] (K .fst .fst .fst ≃ᶜ G .fst .fst) ∥₁

WeakSkeletons : (ℓ : Level) → Type (ℓ-suc ℓ)
WeakSkeletons ℓ = (G : Ob (STRICTGPD ℓ))
  → ∥ Σ[ K ∈ SkeletalStrictGpd ℓ ] WeakEquivalence (K .fst .fst .fst) (G .fst .fst) ∥₁

strictSkeletons→weakSkeletons : ∀ {ℓ} → StrictSkeletons ℓ → WeakSkeletons ℓ
strictSkeletons→weakSkeletons skeleton G = PT.map
  (λ (K , equivᶜ F e) → K , weakEquivalence F (isEquiv→isWeakEquiv {F = F} e))
  (skeleton G)
```

Quotient the object set by mere existence of an arrow. Choice selects a representative in each class. Reindexing the groupoid along these representatives produces a skeletal groupoid because every arrow between representatives identifies their classes. A second application of choice selects lifts for the inclusion, giving its inverse functor.

```agda
private
  reindexInverses : ∀ {ℓ} {C : Category ℓ ℓ} {S : Type ℓ} (p : S → ob C)
    → isGroupoidCategory C → isGroupoidCategory (reindex C p)
  reindexInverses p g x y f =
    let e = g (p x) (p y) f in
    isiso (e .isIso.inv) (e .isIso.sec) (e .isIso.ret)

  module Components {ℓ} (G : Ob (STRICTGPD ℓ)) where
    C : Category ℓ ℓ
    C = G .fst .fst

    connected : ob C → ob C → Type ℓ
    connected x y = ∥ C [ x , y ] ∥₁

    connection : BinaryRelation.isEquivRel connected
    connection .BinaryRelation.isEquivRel.reflexive x = ∣ C .id ∣₁
    connection .BinaryRelation.isEquivRel.symmetric x y =
      PT.map (λ f → G .snd x y f .isIso.inv)
    connection .BinaryRelation.isEquivRel.transitive x y z = PT.map2 (C ._⋆_)

    classes : Type ℓ
    classes = ob C / connected

    Reps : Type ℓ
    Reps = (c : classes) → fiber (classOf {R = connected}) c

    module _ (r : Reps) where
      s : classes → ob C
      s c = r c .fst

      K : Category ℓ ℓ
      K = reindex C s

      skeleton : SkeletalStrictGpd ℓ
      skeleton = ((K , squash/) , reindexInverses s (G .snd)) ,
        λ x y f → sym (r x .snd) ∙ eq/ (s x) (s y) ∣ f ∣₁ ∙ r y .snd

      F : Functor K C
      F = inclusion C s

      weak : isWeakEquivalence F
      weak .fullfaith _ _ = idIsEquiv _
      weak .esssurj x = PT.map (λ f → classOf x , f , G .snd _ _ f)
        (SQ.effective (λ _ _ → squash₁) connection (s (classOf x)) x (r (classOf x) .snd))

setChoice→strictSkeletons : ∀ {ℓ} → SetChoice ℓ → StrictSkeletons ℓ
setChoice→strictSkeletons ac G = PT.rec squash₁ present
  (ac (classes , squash/) (λ c → fiber (classOf {R = connected}) c ,
    isSetΣSndProp (G .fst .snd) (λ _ → squash/ _ _)) SQ.[]surjective)
  where
  open Components G

  present : Reps → ∥ Σ[ K ∈ SkeletalStrictGpd _ ] (K .fst .fst .fst ≃ᶜ C) ∥₁
  present r = PT.map
    (λ lifts → skeleton r , equivᶜ (F r)
      ∣ inverseWithRepresentatives (F r) (weak r .fullfaith) lifts ∣₁)
    (ac (ob C , G .fst .snd) (λ x → (Σ[ c ∈ classes ] CatIso C (s r c) x) ,
      isSetΣ squash/ (λ c → isSet-CatIso (s r c) x)) (weak r .esssurj))
```

For the converse, use the groupoid of a set family whose arrows record equality of the indices. Its projection to the discrete index set is a weak equivalence. After taking a skeletal presentation, the composite to the discrete set induces an equivalence on objects. Its inverse selects a point of the total space over each index.

```agda
weakSkeletons→setChoice : ∀ {ℓ} → WeakSkeletons ℓ → SetChoice ℓ
weakSkeletons→setChoice {ℓ} skeleton S Y inhabited = PT.map extract (skeleton G)
  where
  open Family S Y

  G : Ob (STRICTGPD ℓ)
  G = (domain , isSetΣ (S .snd) (λ s → Y s .snd)) ,
    reindexInverses fst (pathGroupoidInverses (S .fst , isSet→isGroupoid (S .snd)))

  extract : Σ[ K ∈ SkeletalStrictGpd ℓ ] WeakEquivalence (K .fst .fst .fst) domain
    → (s : S .fst) → Y s .fst
  extract (K , weakEquivalence F w) s =
    subst (λ t → Y t .fst) (secIsEq e s) ((F ⟅ invIsEq e s ⟆) .snd)
    where
    e = skeletalObjectEquivalence {F = projection ∘F F}
      (K .snd) (λ _ _ p → p) (S .snd)
      (weakComposite {F = F} {G = projection} w (projectionWeak inhabited))

weakSkeletons≃SetChoice : ∀ {ℓ} → WeakSkeletons ℓ ≃ SetChoice ℓ
weakSkeletons≃SetChoice = propBiimpl→Equiv (isPropΠ λ _ → squash₁) isPropSetChoice
  weakSkeletons→setChoice (λ ac → strictSkeletons→weakSkeletons (setChoice→strictSkeletons ac))

strictSkeletons≃SetChoice : ∀ {ℓ} → StrictSkeletons ℓ ≃ SetChoice ℓ
strictSkeletons≃SetChoice = propBiimpl→Equiv (isPropΠ λ _ → squash₁) isPropSetChoice
  (λ skeleton → weakSkeletons→setChoice (strictSkeletons→weakSkeletons skeleton))
  setChoice→strictSkeletons
```
