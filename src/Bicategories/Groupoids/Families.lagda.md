# Skeletal groupoids as families of groups

A skeletal groupoid assigns an automorphism group to every object. Conversely, a family of groups determines a groupoid whose arrows from $x$ to $y$ consist of an equality $x=y$ and an element of the group at $y$. Multiplication follows the usual function-composition order.

```agda
{-# OPTIONS --lossy-unification #-}
module Bicategories.Groupoids.Families where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv; isoToIsEquiv)
open import Cubical.Foundations.Transport using (substComposite; isSet-subst)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.GroupPath using (uaGroup)
import Cubical.Algebra.Group.Properties as GroupProperties
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties
  using (makeIsGroupHom; isPropIsGroupHom; isSetGroupHom; idGroupHom; compGroupHom)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Functors using (FUNCTORIso)
open import Cubical.Categories.NaturalTransformation
import Bicategories.Base as Bi
open import Bicategories.Categories.CategoryPath using (categoryPath)
open import Bicategories.Instances.Groupoids
open import Bicategories.Groupoids.Skeletal.Base
open import Bicategories.Groupoids.Families.Base public

open Category
open Functor

automorphismGroup : ∀ {o h} (C : Category o h) → isGroupoidCategory C
                  → C .ob → Group h
automorphismGroup C g x = makeGroup (C .id) (λ a b → C ._⋆_ b a) (λ f → isIso.inv (g x x f))
  (C .isSetHom) (λ a b c → C .⋆Assoc c b a) (C .⋆IdL) (C .⋆IdR)
  (λ a → isIso.sec (g x x a)) (λ a → isIso.ret (g x x a))

familyOfGroups : ∀ {ℓ} → SkeletalStrictGpd ℓ → FamGrp ℓ
familyOfGroups (((C , s) , g) , k) = (C .ob , s) , automorphismGroup C g

module FamilyCategory {ℓ} (S : hSet ℓ) (G : S .fst → Group ℓ) where
  module Gr x = GroupStr (G x .snd)

  private
    El : S .fst → Type ℓ
    El = λ x → G x .fst
    move : ∀ {x y} → x ≡ y → El x → El y
    move = subst El

  Arrow : S .fst → S .fst → Type ℓ
  Arrow x y = (x ≡ y) × El y

  arrowPath : ∀ {x y} {f g : Arrow x y} → f .snd ≡ g .snd → f ≡ g
  arrowPath {x} {y} {f} {g} p = ≡-× (S .snd x y _ _) p

  compose : ∀ {x y z} → Arrow x y → Arrow y z → Arrow x z
  compose (p , a) (q , b) = p ∙ q , Gr._·_ _ b (move q a)

  category : Category ℓ ℓ
  category .ob = S .fst
  category .Hom[_,_] = Arrow
  category .id = refl , Gr.1g _
  category ._⋆_ = compose
  category .⋆IdL {x = x} {y = y} (p , a) = arrowPath
    (cong (Gr._·_ y a) (fromPathP (λ i → Gr.1g (p i))) ∙ Gr.·IdR y a)
  category .⋆IdR {x = x} {y = y} (p , a) = arrowPath
    (Gr.·IdL y (move refl a) ∙ transportRefl a)
  category .⋆Assoc {x = x} {y = y} {z = z} {w = w} (p , a) (q , b) (r , c) = arrowPath
    (cong (Gr._·_ w c)
       (fromPathP (λ i → Gr._·_ (r i) (subst-filler El r b i)
                                       (subst-filler El r (move q a) i)))
    ∙ Gr.·Assoc w c (move r b) (move r (move q a))
    ∙ cong (Gr._·_ w (Gr._·_ w c (move r b))) (sym (substComposite El q r a)))
  category .isSetHom {x = x} {y = y} = isSet× (isProp→isSet (S .snd x y)) (Gr.is-set y)

  groupoid : isGroupoidCategory category
  groupoid x y (p , a) = J (λ y p → (a : El y) → isIso category (p , a))
    (λ b → isiso (refl , Gr.inv x b)
      (arrowPath (cong (Gr._·_ x b) (transportRefl _) ∙ Gr.·InvR x b))
      (arrowPath (cong (Gr._·_ x (Gr.inv x b)) (transportRefl _) ∙ Gr.·InvL x b)))
    p a

familyGroupoid : ∀ {ℓ} → FamGrp ℓ → SkeletalStrictGpd ℓ
familyGroupoid (S , G) = ((C.category , S .snd) , C.groupoid) , λ _ _ → fst
  where module C = FamilyCategory S G
```

The projection to the group element preserves multiplication on endomorphisms. For a skeletal groupoid, transporting the source of an endomorphism gives the inverse comparison on each hom-set.

```agda
private
  familyRoundTrip : ∀ {ℓ} (A : FamGrp ℓ) → familyOfGroups (familyGroupoid A) ≡ A
  familyRoundTrip (S , G) i = S , λ x → groupPath x i
    where
    module C = FamilyCategory S G

    groupPath : (x : S .fst) → automorphismGroup C.category C.groupoid x ≡ G x
    groupPath x = uaGroup
      (isoToEquiv (iso snd (λ a → refl , a) (λ _ → refl)
        (λ f → C.arrowPath {f = refl , f .snd} {g = f} refl))
      , makeIsGroupHom λ a b → cong (C.Gr._·_ x (a .snd))
          (isSet-subst {B = λ y → G y .fst} (S .snd) (a .fst) (b .snd)))

  module _ {ℓ} (K : SkeletalStrictGpd ℓ) where
    C : Category ℓ ℓ
    C = K .fst .fst .fst

    S : hSet ℓ
    S = familyOfGroups K .fst

    G : S .fst → Group ℓ
    G = familyOfGroups K .snd

    module A = FamilyCategory S G

    decode : ∀ {x y} → A.Arrow x y → C [ x , y ]
    decode {y = y} (p , a) = subst (λ u → C [ u , y ]) (sym p) a

    decode-refl : ∀ {x} (a : C [ x , x ]) → decode (refl , a) ≡ a
    decode-refl = transportRefl

    decode-comp : ∀ {x y z} (f : A.Arrow x y) (g : A.Arrow y z)
      → decode (A.compose f g) ≡ C ._⋆_ (decode f) (decode g)
    decode-comp {x = x} (p , a) = J
      (λ y p → ∀ a {z} (g : A.Arrow y z)
        → decode (A.compose (p , a) g) ≡ C ._⋆_ (decode (p , a)) (decode g))
      decode-comp-refl p a
      where
      decode-comp-refl : ∀ a {z} (g : A.Arrow x z)
        → decode (A.compose (refl , a) g) ≡ C ._⋆_ (decode (refl , a)) (decode g)
      decode-comp-refl a (q , b) = J
        (λ z q → ∀ b → decode (A.compose (refl , a) (q , b))
          ≡ C ._⋆_ (decode (refl , a)) (decode (q , b)))
        (λ b → cong decode (A.arrowPath {g = refl , C ._⋆_ a b}
                  (cong (λ u → C ._⋆_ u b) (transportRefl a)))
             ∙ decode-refl (C ._⋆_ a b)
             ∙ sym (cong₂ (C ._⋆_) (decode-refl a) (decode-refl b))) q b

    decodeFunctor : Functor A.category C
    decodeFunctor .F-ob x = x
    decodeFunctor .F-hom = decode
    decodeFunctor .F-id = decode-refl (C .id)
    decodeFunctor .F-seq = decode-comp

    decodeEquiv : (x y : C .ob) → isEquiv (decode {x} {y})
    decodeEquiv x y .isEquiv.equiv-proof f = J
      (λ y p → (f : C [ x , y ]) → isContr (fiber decode f))
      (λ f → isEquiv.equiv-proof (isoToIsEquiv
        (iso decode (λ a → refl , a) decode-refl
          (λ a → A.arrowPath (decode-loop a)))) f) (K .snd x y f) f
      where
      decode-loop : (a : A.Arrow x x) → decode a ≡ a .snd
      decode-loop (p , a) = cong (λ q → decode (q , a)) (S .snd x x p refl)
        ∙ decode-refl a

    skeletalRoundTrip : familyGroupoid (familyOfGroups K) ≡ K
    skeletalRoundTrip =
      Σ≡Prop (λ L → isPropIsSkeletal {C = L .fst .fst} (L .fst .snd)) strictPath
      where
      catPath : A.category ≡ C
      catPath = categoryPath decodeFunctor (idIsEquiv _) decodeEquiv

      setPath : (A.category , S .snd) ≡ K .fst .fst
      setPath = Σ≡Prop (λ D → isPropIsSet {A = D .ob}) catPath

      strictPath : (familyGroupoid (familyOfGroups K)) .fst ≡ K .fst
      strictPath = Σ≡Prop (λ L → isPropIsGroupoidCategory {C = L .fst}) setPath

skeletalGroupoids≃FamiliesOfGroups : ∀ {ℓ} → SkeletalStrictGpd ℓ ≃ FamGrp ℓ
skeletalGroupoids≃FamiliesOfGroups =
  isoToEquiv (iso familyOfGroups familyGroupoid familyRoundTrip skeletalRoundTrip)
```

## Functors between families

A functor sends the path part of an arrow along its object map and acts on the group element at the target. Its action on the group at a single object is recovered by restricting to loops with path part `refl`.

```agda
FamilyHom : ∀ {ℓ} → FamGrp ℓ → FamGrp ℓ → Type ℓ
FamilyHom (S , G) (T , H) =
  Σ[ f ∈ (S .fst → T .fst) ] ((s : S .fst) → GroupHom (G s) (H (f s)))

isSetFamilyHom : ∀ {ℓ} (A B : FamGrp ℓ) → isSet (FamilyHom A B)
isSetFamilyHom (S , G) (T , H) =
  isSetΣ (isSetΠ λ _ → T .snd) λ _ → isSetΠ λ _ → isSetGroupHom

module _ {ℓ} (A B : FamGrp ℓ) where
  private
    module C = FamilyCategory (A .fst) (A .snd)
    module D = FamilyCategory (B .fst) (B .snd)

    CEl : A .fst .fst → Type ℓ
    CEl x = A .snd x .fst

    DEl : B .fst .fst → Type ℓ
    DEl y = B .snd y .fst

  familyFunctor : FamilyHom A B → Functor C.category D.category
  familyFunctor (f , φ) .F-ob = f
  familyFunctor (f , φ) .F-hom {y = y} (p , a) = cong f p , φ y .fst a
  familyFunctor (f , φ) .F-id {x = x} = D.arrowPath (φ x .snd .IsGroupHom.pres1)
  familyFunctor (f , φ) .F-seq {y = y} {z = z} (p , a) (q , b) = D.arrowPath
    (φ z .snd .IsGroupHom.pres· b (subst CEl q a)
    ∙ cong (D.Gr._·_ (f z) (φ z .fst b)) (sym (fromPathP
        (λ i → φ (q i) .fst (subst-filler CEl q a i)))))

  functorFamilyHom : Functor C.category D.category → FamilyHom A B
  functorFamilyHom F = F .F-ob , λ x → loopMap x , makeIsGroupHom (loopMult x)
    where
    loopMap : (x : C.category .ob) → CEl x → DEl (F .F-ob x)
    loopMap x a = F .F-hom {x = x} {y = x} (refl , a) .snd

    loopMult : (x : C.category .ob) (a b : CEl x)
      → loopMap x (C.Gr._·_ x a b) ≡ D.Gr._·_ (F .F-ob x) (loopMap x a) (loopMap x b)
    loopMult x a b =
      cong (λ u → F .F-hom u .snd)
        (C.arrowPath {f = refl , C.Gr._·_ x a b}
          {g = C.compose (refl , b) (refl , a)}
          (cong (C.Gr._·_ x a) (sym (transportRefl b))))
      ∙ cong snd (F .F-seq (refl , b) (refl , a))
      ∙ cong (D.Gr._·_ (F .F-ob x) (loopMap x a))
          (isSet-subst {B = DEl} (B .fst .snd) (F .F-hom (refl , a) .fst) (loopMap x b))

  familyHom≃Functor : FamilyHom A B ≃ Functor C.category D.category
  familyHom≃Functor = isoToEquiv (iso familyFunctor functorFamilyHom section retract)
    where
    section : (F : Functor C.category D.category) → familyFunctor (functorFamilyHom F) ≡ F
    section F = Functor≡ {F = familyFunctor (functorFamilyHom F)} {G = F}
      (λ _ → refl) (λ {x} {y} (p , a) → J
        (λ y p → ∀ a → familyFunctor (functorFamilyHom F) .F-hom (p , a)
          ≡ F .F-hom {x = x} {y = y} (p , a))
        (λ a → D.arrowPath refl) p a)

    retract : (f : FamilyHom A B) → functorFamilyHom (familyFunctor f) ≡ f
    retract (f , φ) i = f , λ x →
      Σ≡Prop (λ _ → isPropIsGroupHom (A .snd x) (B .snd (f x)))
        {u = functorFamilyHom (familyFunctor (f , φ)) .snd x} {v = φ x} refl i
```

## Natural transformations between families

A natural transformation is determined by the equality of the object maps and its components in the target groups. Testing naturality on loops gives the conjugation relation. Path induction extends this test to all arrows.

```agda
open NatTrans

module _ {ℓ} (A B : FamGrp ℓ) where
  private
    module C = FamilyCategory (A .fst) (A .snd)
    module D = FamilyCategory (B .fst) (B .snd)

    DEl : B .fst .fst → Type ℓ
    DEl y = B .snd y .fst

  module _ (F G : FamilyHom A B) where
    private
      f g : C.category .ob → D.category .ob
      f = F .fst
      g = G .fst

      φ : (x : C.category .ob) → A .snd x .fst → DEl (f x)
      φ x = F .snd x .fst

      ψ : (x : C.category .ob) → A .snd x .fst → DEl (g x)
      ψ x = G .snd x .fst

      Components : Type ℓ
      Components = Σ[ p ∈ (f ≡ g) ] ((x : C.category .ob) → DEl (g x))

      conjugates : Components → Type ℓ
      conjugates (p , h) = (x : C.category .ob) (a : A .snd x .fst)
        → ψ x a ≡ D.Gr._·_ (g x)
            (D.Gr._·_ (g x) (h x) (subst DEl (λ i → p i x) (φ x a)))
            (D.Gr.inv (g x) (h x))

      conjugatesProp : (c : Components) → isProp (conjugates c)
      conjugatesProp c = isPropΠ2 λ x a → D.Gr.is-set (g x) _ _

    FamilyCell : Type ℓ
    FamilyCell = Σ Components conjugates

    private
      Nat : Type ℓ
      Nat = NatTrans (familyFunctor A B F) (familyFunctor A B G)

      toComponents : Nat → Components
      toComponents α = (λ i x → α .N-ob x .fst i) , λ x → α .N-ob x .snd

      commute : ∀ (c : Components) (x : C.category .ob) (a : A .snd x .fst) → Type ℓ
      commute (p , h) x a =
        D.Gr._·_ (g x) (h x) (subst DEl (λ i → p i x) (φ x a))
        ≡ D.Gr._·_ (g x) (ψ x a) (h x)

      rightProduct : ∀ (c : Components) (x : C.category .ob) (a : A .snd x .fst)
        → D.Gr._·_ (g x)
            (D.Gr._·_ (g x) (ψ x a) (c .snd x)) (D.Gr.inv (g x) (c .snd x))
          ≡ ψ x a
      rightProduct c x a = sym (D.Gr.·Assoc (g x) _ _ _)
        ∙ cong (D.Gr._·_ (g x) (ψ x a)) (D.Gr.·InvR (g x) (c .snd x))
        ∙ D.Gr.·IdR (g x) (ψ x a)

      commuteToConjugates : ∀ c → (∀ x a → commute c x a) → conjugates c
      commuteToConjugates c w x a = sym
        (cong (λ b → D.Gr._·_ (g x) b (D.Gr.inv (g x) (c .snd x))) (w x a)
        ∙ rightProduct c x a)

      conjugatesToCommute : ∀ c → conjugates c → ∀ x a → commute c x a
      conjugatesToCommute c w x a =
        GroupProperties.GroupTheory.·CancelR (B .snd (g x)) (D.Gr.inv (g x) (c .snd x))
          (sym (w x a) ∙ sym (rightProduct c x a))

    natToFamilyCell : Nat → FamilyCell
    natToFamilyCell α = toComponents α , commuteToConjugates (toComponents α)
      (λ x a → cong snd (α .N-hom (refl , a))
        ∙ cong (D.Gr._·_ (g x) (ψ x a)) (transportRefl (α .N-ob x .snd)))

    familyCellToNat : FamilyCell → Nat
    familyCellToNat ((p , h) , w) .N-ob x = (λ i → p i x) , h x
    familyCellToNat ((p , h) , w) .N-hom {x = x} (q , a) =
      J (λ y q → (a : A .snd y .fst) → natOnArrow q a)
        (λ a → D.arrowPath (conjugatesToCommute (p , h) w x a
          ∙ cong (D.Gr._·_ (g x) (ψ x a)) (sym (transportRefl (h x))))) q a
      where
      natOnArrow : ∀ {y} → x ≡ y → A .snd y .fst → Type ℓ
      natOnArrow {y} q a =
        D.compose (cong f q , φ y a) ((λ i → p i y) , h y)
        ≡ D.compose ((λ i → p i x) , h x) (cong g q , ψ y a)

    familyCell≃NatTrans : FamilyCell ≃ Nat
    familyCell≃NatTrans = isoToEquiv (iso familyCellToNat natToFamilyCell section retract)
      where
      section : (α : Nat) → familyCellToNat (natToFamilyCell α) ≡ α
      section α i .N-ob = α .N-ob
      section α i .N-hom a = D.category .isSetHom _ _
        (familyCellToNat (natToFamilyCell α) .N-hom a) (α .N-hom a) i

      retract : (c : FamilyCell) → natToFamilyCell (familyCellToNat c) ≡ c
      retract c = Σ≡Prop conjugatesProp
        {u = natToFamilyCell (familyCellToNat c)} {v = c} refl
```

## Composition and whiskering

The functor correspondence preserves identity maps and composition of group homomorphisms. For 2-cells, the formulas describe the components of the corresponding categorical operations. Naturality is a proposition, so these components determine the transformations.

```agda
idFamilyHom : ∀ {ℓ} (A : FamGrp ℓ) → FamilyHom A A
idFamilyHom A = (λ x → x) , λ _ → idGroupHom

composeFamilyHom : ∀ {ℓ} {A B C : FamGrp ℓ} → FamilyHom A B → FamilyHom B C
  → FamilyHom A C
composeFamilyHom F G =
  (λ x → G .fst (F .fst x)) , λ x → compGroupHom (F .snd x) (G .snd (F .fst x))

familyFunctorId : ∀ {ℓ} (A : FamGrp ℓ) → familyFunctor A A (idFamilyHom A) ≡ Id
familyFunctorId A = Functor≡ {F = familyFunctor A A (idFamilyHom A)} {G = Id}
  (λ _ → refl) (λ _ → refl)

familyFunctorCompose : ∀ {ℓ} {A B C : FamGrp ℓ} (F : FamilyHom A B) (G : FamilyHom B C)
  → familyFunctor A C (composeFamilyHom {A = A} {B = B} {C = C} F G)
    ≡ familyFunctor B C G ∘F familyFunctor A B F
familyFunctorCompose {A = A} {B = B} {C = C} F G =
  Functor≡
    {F = familyFunctor A C (composeFamilyHom {A = A} {B = B} {C = C} F G)}
    {G = familyFunctor B C G ∘F familyFunctor A B F}
    (λ _ → refl) (λ _ → refl)

module _ {ℓ} (A B : FamGrp ℓ) where
  private module D = FamilyCategory (B .fst) (B .snd)

  idFamilyCell : (F : FamilyHom A B) → FamilyCell A B F F
  idFamilyCell F = natToFamilyCell A B F F (idTrans (familyFunctor A B F))

  composeFamilyCell : {F G H : FamilyHom A B}
    → FamilyCell A B F G → FamilyCell A B G H → FamilyCell A B F H
  composeFamilyCell {F} {G} {H} α β = natToFamilyCell A B F H
    (seqTrans (familyCellToNat A B F G α) (familyCellToNat A B G H β))

  familyCellToNatId : (F : FamilyHom A B)
    → familyCellToNat A B F F (idFamilyCell F) ≡ idTrans (familyFunctor A B F)
  familyCellToNatId F = secEq (familyCell≃NatTrans A B F F) _

  familyCellToNatCompose : {F G H : FamilyHom A B}
    (α : FamilyCell A B F G) (β : FamilyCell A B G H)
    → familyCellToNat A B F H (composeFamilyCell {F} {G} {H} α β)
      ≡ seqTrans (familyCellToNat A B F G α) (familyCellToNat A B G H β)
  familyCellToNatCompose {F} {G} {H} α β = secEq (familyCell≃NatTrans A B F H) _

  idFamilyCellComponents : (F : FamilyHom A B) (x : A .fst .fst)
    → (idFamilyCell F .fst .snd x) ≡ D.Gr.1g (F .fst x)
  idFamilyCellComponents F x = refl

  composeFamilyCellComponents : {F G H : FamilyHom A B}
    (α : FamilyCell A B F G) (β : FamilyCell A B G H) (x : A .fst .fst)
    → composeFamilyCell {F} {G} {H} α β .fst .snd x
      ≡ D.Gr._·_ (H .fst x) (β .fst .snd x)
          (subst (λ y → B .snd y .fst) (λ i → β .fst .fst i x) (α .fst .snd x))
  composeFamilyCellComponents α β x = refl

  composeFamilyCellPath : {F G H : FamilyHom A B}
    (α : FamilyCell A B F G) (β : FamilyCell A B G H) (x : A .fst .fst)
    → (λ i → composeFamilyCell {F} {G} {H} α β .fst .fst i x)
      ≡ ((λ i → α .fst .fst i x) ∙ (λ i → β .fst .fst i x))
  composeFamilyCellPath α β x = refl

module _ {ℓ} (A B C : FamGrp ℓ) where
  private
    module X = FamilyCategory (A .fst) (A .snd)
    module Z = FamilyCategory (C .fst) (C .snd)

    compose : FamilyHom A B → FamilyHom B C → FamilyHom A C
    compose = composeFamilyHom {A = A} {B = B} {C = C}
    compPath : (F : FamilyHom A B) (G : FamilyHom B C)
      → familyFunctor A C (compose F G) ≡ familyFunctor B C G ∘F familyFunctor A B F
    compPath = familyFunctorCompose {A = A} {B = B} {C = C}

    reindexNat : ∀ {F F' G G' : Functor X.category Z.category}
      (p : F ≡ F') (q : G ≡ G') (α : NatTrans F' G')
      {a : N-ob-Type F G} (h : PathP (λ i → N-ob-Type (p i) (q i)) a (α .N-ob))
      → NatTrans F G
    reindexNat p q α h .N-ob = h i0
    reindexNat p q α h .N-hom = transport
      (λ i → N-hom-Type (p (~ i)) (q (~ i)) (h (~ i)))
      (λ {x} {y} a → α .N-hom {x} {y} a)


    compareNat : ∀ {F F' G G' : Functor X.category Z.category}
      (p : F ≡ F') (q : G ≡ G') (α : NatTrans F G) (β : NatTrans F' G')
      (h : PathP (λ i → N-ob-Type (p i) (q i)) (α .N-ob) (β .N-ob))
      → PathP (λ i → NatTrans (p i) (q i)) α β
    compareNat p q α β h i .N-ob = h i
    compareNat p q α β h i .N-hom a = isProp→PathP
      (λ j → Z.category .isSetHom
        (Z.compose (p j .F-hom a) (h j _))
        (Z.compose (h j _) (q j .F-hom a)))
      (α .N-hom a) (β .N-hom a) i

  prewhiskerFamilyCell : (K : FamilyHom A B) {F G : FamilyHom B C}
    → FamilyCell B C F G → FamilyCell A C (compose K F) (compose K G)
  prewhiskerFamilyCell K {F} {G} α = natToFamilyCell A C (compose K F) (compose K G)
    (reindexNat (compPath K F) (compPath K G)
      (familyCellToNat B C F G α ∘ˡ familyFunctor A B K) refl)

  postwhiskerFamilyCell : (K : FamilyHom B C) {F G : FamilyHom A B}
    → FamilyCell A B F G → FamilyCell A C (compose F K) (compose G K)
  postwhiskerFamilyCell K {F} {G} α = natToFamilyCell A C (compose F K) (compose G K)
    (reindexNat (compPath F K) (compPath G K)
      (familyFunctor B C K ∘ʳ familyCellToNat A B F G α) refl)

  prewhiskerFamilyCellComponent : (K : FamilyHom A B) {F G : FamilyHom B C}
    (α : FamilyCell B C F G) (x : A .fst .fst)
    → prewhiskerFamilyCell K {F} {G} α .fst .snd x ≡ α .fst .snd (K .fst x)
  prewhiskerFamilyCellComponent K α x = refl

  postwhiskerFamilyCellComponent : (K : FamilyHom B C) {F G : FamilyHom A B}
    (α : FamilyCell A B F G) (x : A .fst .fst)
    → postwhiskerFamilyCell K {F} {G} α .fst .snd x
      ≡ K .snd (G .fst x) .fst (α .fst .snd x)
  postwhiskerFamilyCellComponent K α x = refl

  familyCellToNatPrewhisker : (K : FamilyHom A B) {F G : FamilyHom B C}
    (α : FamilyCell B C F G)
    → PathP (λ i → NatTrans (compPath K F i) (compPath K G i))
        (familyCellToNat A C (compose K F) (compose K G) (prewhiskerFamilyCell K {F} {G} α))
        (familyCellToNat B C F G α ∘ˡ familyFunctor A B K)
  familyCellToNatPrewhisker K {F} {G} α = compareNat (compPath K F) (compPath K G)
    (familyCellToNat A C (compose K F) (compose K G) (prewhiskerFamilyCell K {F} {G} α))
    (familyCellToNat B C F G α ∘ˡ familyFunctor A B K) refl

  familyCellToNatPostwhisker : (K : FamilyHom B C) {F G : FamilyHom A B}
    (α : FamilyCell A B F G)
    → PathP (λ i → NatTrans (compPath F K i) (compPath G K i))
        (familyCellToNat A C (compose F K) (compose G K) (postwhiskerFamilyCell K {F} {G} α))
        (familyFunctor B C K ∘ʳ familyCellToNat A B F G α)
  familyCellToNatPostwhisker K {F} {G} α = compareNat (compPath F K) (compPath G K)
    (familyCellToNat A C (compose F K) (compose G K) (postwhiskerFamilyCell K {F} {G} α))
    (familyFunctor B C K ∘ʳ familyCellToNat A B F G α) refl
```

Every 2-cell is invertible because its components are arrows of a groupoid. The unitors and associator of `FAMGRP` have reflexivity as their path component and the group unit as their group component.

```agda
isGroupoidFamilyHom : ∀ {ℓ} (K L : SkeletalStrictGpd ℓ)
  → isGroupoidCategory (Bi.Bicategory.hom (FAMGRP ℓ) K L)
isGroupoidFamilyHom K L F G α = FUNCTORIso (K .fst .fst .fst) (L .fst .fst .fst) α
  (λ x → L .fst .snd _ _ (α .N-ob x))

module _ {ℓ} (A B : FamGrp ℓ) where
  private module D = FamilyCategory (B .fst) (B .snd)

  familyLeftUnitorComponent : (F : FamilyHom A B) (x : A .fst .fst)
    → Bi.Bicategory.leftUnitor (FAMGRP ℓ)
        {x = familyGroupoid A} {y = familyGroupoid B} (familyFunctor A B F) .fst .N-ob x
      ≡ (refl , D.Gr.1g (F .fst x))
  familyLeftUnitorComponent F x = refl

  familyRightUnitorComponent : (F : FamilyHom A B) (x : A .fst .fst)
    → Bi.Bicategory.rightUnitor (FAMGRP ℓ)
        {x = familyGroupoid A} {y = familyGroupoid B} (familyFunctor A B F) .fst .N-ob x
      ≡ (refl , D.Gr.1g (F .fst x))
  familyRightUnitorComponent F x = refl

familyAssociatorComponent : ∀ {ℓ} (A B C D : FamGrp ℓ)
  (F : FamilyHom A B) (G : FamilyHom B C) (H : FamilyHom C D) (x : A .fst .fst)
  → Bi.Bicategory.associator (FAMGRP ℓ)
      {w = familyGroupoid A} {x = familyGroupoid B}
      {y = familyGroupoid C} {z = familyGroupoid D}
      (familyFunctor A B F) (familyFunctor B C G) (familyFunctor C D H) .fst .N-ob x
    ≡ (refl , GroupStr.1g (D .snd (H .fst (G .fst (F .fst x))) .snd))
familyAssociatorComponent A B C D F G H x = refl
```
