module higher-categories.2,1-Cat where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws

open import Cubical.Functions.Embedding

open import Cubical.HITs.Truncation renaming (rec to trunc-rec ; elim to trunc-elim)

open import Cubical.Data.Sigma
open import Cubical.Data.Nat

open import Cubical.Reflection.StrictEquiv

open import Lemmas renaming (isUnivalent to isUnivalentRel ; isPropIsUnivalent to isPropIsUnivRel)

private
  variable
    ℓ ℓ' : Level
    
record 2,1-Cat ℓ ℓ' : Type (ℓ-suc (ℓ-max ℓ ℓ')) where
  field
    ob : Type ℓ
    Hom[_,_] : ob → ob → Type ℓ'
    id : ∀ {x} → Hom[ x , x ]
    _⋆_ : ∀ {x y z} → Hom[ x , y ] → Hom[ y , z ] → Hom[ x , z ]

    ⋆IdL : ∀ {x y} (f : Hom[ x , y ]) → id ⋆ f ≡ f
    ⋆IdR : ∀ {x y} (f : Hom[ x , y ]) → f ⋆ id ≡ f
    ⋆Assoc : ∀ {x y z w} (f : Hom[ x , y ]) (g : Hom[ y , z ]) (h : Hom[ z , w ])
           → (f ⋆ g) ⋆ h ≡ f ⋆ (g ⋆ h)

    --isGrpdHom : ∀ {x y} → isGroupoid (Hom[ x , y ])

    Triangle : ∀ {a b c} (f : Hom[ a , b ]) (g : Hom[ b , c ]) →
      ⋆Assoc f id g ∙ cong (f ⋆_) (⋆IdL g)
      ≡ cong (_⋆ g) (⋆IdR f)

    Pentagon : ∀ {x y z t u} (f : Hom[ x , y ]) (g : Hom[ y , z ]) (h : Hom[ z , t ]) (l : Hom[ t , u ]) →
      cong (_⋆ l) (⋆Assoc f g h) ∙ ⋆Assoc f (g ⋆ h) l ∙ cong (f ⋆_) (⋆Assoc g h l)
      ≡ ⋆Assoc (f ⋆ g) h l ∙ ⋆Assoc f g (h ⋆ l)

  -- composition: alternative to diagramatic order
  _∘_ : ∀ {x y z} (g : Hom[ y , z ]) (f : Hom[ x , y ]) → Hom[ x , z ]
  g ∘ f = f ⋆ g

  infixr 9 _⋆_
  infixr 9 _∘_

open 2,1-Cat

_[_,_] : (C : 2,1-Cat ℓ ℓ') → (x y : C .ob) → Type ℓ'
_[_,_] = Hom[_,_]


seq' : ∀ (C : 2,1-Cat ℓ ℓ') {x y z} (f : C [ x , y ]) (g : C [ y , z ]) → C [ x , z ]
seq' = _⋆_

infixl 15 seq'
syntax seq' C f g = f ⋆⟨ C ⟩ g

-- composition
comp' : ∀ (C : 2,1-Cat ℓ ℓ') {x y z} (g : C [ y , z ]) (f : C [ x , y ]) → C [ x , z ]
comp' = _∘_

infixr 16 comp'
syntax comp' C g f = g ∘⟨ C ⟩ f


{-^op : 2,1-Cat ℓ ℓ' → 2,1-Cat ℓ ℓ'
ob (^op C) = ob C
Hom[_,_] (^op C) x y = C [ y , x ]
id (^op C) = id C
_⋆_ (^op C) f g = g ⋆⟨ C ⟩ f
⋆IdL (^op C) = ⋆IdR C
⋆IdR (^op C) = ⋆IdL C
⋆Assoc (^op C) f g h = sym (⋆Assoc C h g f)
Triangle (^op C) f g = {!Triangle C g f!}
Pentagon (^op C) = {!!}-}



{-record isHAEquiv (C : 2,1-Cat ℓ ℓ') {x y : C .ob} (f : C [ x , y ]) : Type ℓ' where
  constructor isiso
  field
    inv : C [ y , x ]
    sec : inv ⋆⟨ C ⟩ f ≡ id C
    ret : f ⋆⟨ C ⟩ inv ≡ id C

  path1 : f ⋆⟨ C ⟩ inv ⋆⟨ C ⟩ f ≡ f
  path1 = cong (λ g → seq' C g f) ret ∙ ⋆IdL C f

  path2 : f ⋆⟨ C ⟩ inv ⋆⟨ C ⟩ f ≡ f
  path2 = ⋆Assoc C f inv f ∙ cong (seq' C f) sec ∙ ⋆IdR C f

  field
    com : path1 ≡ path2-}

{-record isIso (C : 2,1-Cat ℓ ℓ') {x y : C .ob} (f : C [ x , y ]) : Type ℓ' where
  constructor isiso
  field
    inv : C [ y , x ]
    sec : inv ⋆⟨ C ⟩ f ≡ C .id
    ret : f ⋆⟨ C ⟩ inv ≡ C .id-}


---------
-- Bi-invertible morphisms
--------

record isBiInv (C : 2,1-Cat ℓ ℓ') {x y : C .ob} (f : C [ x , y ]) : Type ℓ' where
  constructor isbiinv
  field
    invr : C [ y , x ]
    invl : C [ y , x ]
    invr-rightInv : f ⋆⟨ C ⟩ invr ≡ id C
    invl-leftInv : invl ⋆⟨ C ⟩ f ≡ id C
open isBiInv

isBiInvCharac : (C : 2,1-Cat ℓ ℓ') {x y : C .ob} (f : C [ x , y ])
  → isBiInv C f ≃ (Σ[ invr ∈ C [ y , x ] ] f ⋆⟨ C ⟩ invr ≡ id C) ×
                  (Σ[ invl ∈ C [ y , x ] ] invl ⋆⟨ C ⟩ f ≡ id C)
isBiInvCharac C f = strictEquiv
  _
  λ ((invr , rightInv) , (invl , leftInv)) → isbiinv invr invl rightInv leftInv

isBiInv→invl≡invr : (C : 2,1-Cat ℓ ℓ') {x y : C .ob} (f : C [ x , y ]) (biinv : isBiInv C f) → biinv .invl ≡ biinv .invr
isBiInv→invl≡invr C f biinv =
  g                     ≡⟨ sym (⋆IdR C g) ∙ cong (seq' C g) (sym (biinv .invr-rightInv)) ⟩
  g ⋆⟨ C ⟩ (f ⋆⟨ C ⟩ h) ≡⟨ sym (⋆Assoc C g f h) ∙ cong (comp' C h) (biinv .invl-leftInv) ∙ ⋆IdL C h ⟩
  h ∎ where
  g = biinv .invl
  h = biinv .invr

isBiInv→iso : (C : 2,1-Cat ℓ ℓ') {x y : C .ob} {f : C [ x , y ]} → isBiInv C f
  → Σ[ g ∈ C [ y , x ] ] (f ⋆⟨ C ⟩ g ≡ id C) × (g ⋆⟨ C ⟩ f ≡ id C)
isBiInv→iso C {f = f} biinv = biinv .invr , biinv .invr-rightInv , subst (λ g → seq' C g f ≡ id C) (isBiInv→invl≡invr C f biinv) (biinv .invl-leftInv)

isBiInv→preCompEquiv : (C : 2,1-Cat ℓ ℓ') {x y : C .ob} (f : C [ x , y ]) → isBiInv C f → {z : C .ob} → C [ y , z ] ≃ C [ x , z ]
isBiInv→preCompEquiv C {x} {y} f biinv = isoToEquiv (iso (seq' C f) (seq' C g) sec ret) where
  g = biinv .invl
  g' = biinv .invr

  sec : section (seq' C f) (seq' C g)
  sec h = cong (λ g → f ⋆⟨ C ⟩ (g ⋆⟨ C ⟩ h)) (isBiInv→invl≡invr C f biinv) ∙
    sym (⋆Assoc C f g' h) ∙ cong (comp' C h) (biinv .invr-rightInv) ∙ ⋆IdL C h

  ret : retract (seq' C f) (seq' C g)
  ret h = sym (⋆Assoc C g f h) ∙ cong (comp' C h) (biinv .invl-leftInv) ∙ ⋆IdL C h

isBiInv→postCompEquiv : (C : 2,1-Cat ℓ ℓ') {y z : C .ob} (f : C [ y , z ]) → isBiInv C f → {x : C .ob} → C [ x , y ] ≃ C [ x , z ]
isBiInv→postCompEquiv C {y} {z} f biinv = isoToEquiv (iso (comp' C f) (comp' C g) sec ret) where
  g = biinv .invl
  g' = biinv .invr

  sec : section (comp' C f) (comp' C g)
  sec h = ⋆Assoc C h g f ∙ cong (seq' C h) (biinv .invl-leftInv) ∙ ⋆IdR C h

  ret : retract (comp' C f) (comp' C g)
  ret h = cong (seq' C (h ⋆⟨ C ⟩ f)) (isBiInv→invl≡invr C f biinv) ∙
    ⋆Assoc C h f g' ∙ cong (seq' C h) (biinv .invr-rightInv) ∙ ⋆IdR C h

isPropIsBiInv : (C : 2,1-Cat ℓ ℓ') {x y : C .ob} (f : C [ x , y ]) →
  isProp (isBiInv C f)
isPropIsBiInv C {x} {y} f inv1 inv2 = isOfHLevelRespectEquiv 1 (invEquiv lemma1) lemma2 inv1 inv2 where
  g : C [ y , x ]
  g = inv1 .invr

  h : C [ y , x ]
  h = inv1 .invl

  lemma1 : isBiInv C f ≃ (Σ[ invr ∈ C [ y , x ] ] invr ≡ g) ×
                         (Σ[ invl ∈ C [ y , x ] ] invl ≡ h)
  lemma1 =
    isBiInv C f
      ≃⟨ isBiInvCharac C f ⟩
    (Σ[ invr ∈ _ ] _ ≡ id C) × (Σ[ invl ∈ _ ] _ ≡ id C)
      ≃⟨ Σ-cong-equiv (Σ-cong-equiv-snd sublemma1) (λ _ → Σ-cong-equiv-snd sublemma2) ⟩
    (Σ[ invr ∈ _ ] invr ≡ g) × (Σ[ invl ∈ _ ] invl ≡ h) ■ where
    sublemma1 : (invr : C [ y , x ]) → (f ⋆⟨ C ⟩ invr ≡ id C) ≃ (invr ≡ g)
    sublemma1 invr = invEquiv (congEquiv (isBiInv→preCompEquiv C f inv1) ∙ₑ
      pathToEquiv (cong ((f ⋆⟨ C ⟩ invr) ≡_) (inv1 .isBiInv.invr-rightInv)))

    sublemma2 : (invl : C [ y , x ]) → (invl ⋆⟨ C ⟩ f ≡ id C) ≃ (invl ≡ h)
    sublemma2 invl = invEquiv (congEquiv (isBiInv→postCompEquiv C f inv1) ∙ₑ
      pathToEquiv (cong ((invl ⋆⟨ C ⟩ f) ≡_) (inv1 .isBiInv.invl-leftInv)))

  lemma2 : isProp ((Σ[ invr ∈ C [ y , x ] ] invr ≡ g) ×
                   (Σ[ invl ∈ C [ y , x ] ] invl ≡ h))
  lemma2 = isContr→isProp (isContrΣ (isContrSingl' g) λ _ → isContrSingl' h)

BiInv : (C : 2,1-Cat ℓ ℓ') → ob C → ob C → Type ℓ'
BiInv C x y = Σ (C [ x , y ]) (isBiInv C)

idBiInv : (C : 2,1-Cat ℓ ℓ') (x : ob C) → BiInv C x x
idBiInv C x = (id C) , (isbiinv (id C) (id C) (⋆IdL C (id C)) (⋆IdR C (id C)))

Cat-pathToBiInv : (C : 2,1-Cat ℓ ℓ') {x y : ob C} → x ≡ y → BiInv C x y
Cat-pathToBiInv C {x = x} = J (λ y p → BiInv C x y) (idBiInv C x)

isUnivalent : 2,1-Cat ℓ ℓ' → Type (ℓ-max ℓ ℓ')
isUnivalent C = (x y : ob C) → isEquiv (Cat-pathToBiInv C {x = x} {y = y})

isPropIsUnivalent : (C : 2,1-Cat ℓ ℓ') → isProp (isUnivalent C)
isPropIsUnivalent C = isPropΠ2 λ x y → isPropIsEquiv _


------------
-- Products
------------

span : (C : 2,1-Cat ℓ ℓ') (A B : ob C) → Type (ℓ-max ℓ ℓ')
span C A B = Σ[ X ∈ ob C ] C [ X , A ] × C [ X , B ]

span-hom : (C : 2,1-Cat ℓ ℓ') {A B : ob C} → span C A B → span C A B → Type ℓ'
span-hom C (X , p₁ , p₂) (Y , q₁ , q₂) = Σ[ f ∈ C [ X , Y ] ] (f ⋆⟨ C ⟩ q₁ ≡ p₁) × (f ⋆⟨ C ⟩ q₂ ≡ p₂)

admit-product : (C : 2,1-Cat ℓ ℓ') (A B : ob C) → Type (ℓ-max ℓ ℓ')
admit-product C A B = Σ[ X ∈ span C A B ] ((Z : span C A B ) → isContr (span-hom C Z X))

isCartesian : (C : 2,1-Cat ℓ ℓ') → Type (ℓ-max ℓ ℓ')
isCartesian C = (A B : ob C) → admit-product C A B

------------
-- Exponentials
------------

module EXP (C : 2,1-Cat ℓ ℓ') (cartesian : isCartesian C) where
  _⊗_ : ob C → ob C → ob C
  _⊗_ X Y = cartesian X Y .fst .fst

  map⊗ : {A A' B B' : ob C} → C [ A , B ] → C [ A' , B' ] → C [ A ⊗ A' , B ⊗ B' ]
  map⊗ {A} {A'} {B} {B'} f g = cartesian B B' .snd (A ⊗ A' , p₁ ⋆⟨ C ⟩ f , p₂ ⋆⟨ C ⟩ g) .fst .fst where
    p₁ : C [ A ⊗ A' , A ]
    p₁ = cartesian A A' .fst .snd .fst
    p₂ : C [ A ⊗ A' , A' ]
    p₂ = cartesian A A' .fst .snd .snd

  exponent : ob C → ob C → Type (ℓ-max ℓ ℓ')
  exponent X Y = Σ[ Z ∈ ob C ] (C [ (Z ⊗ X) , Y ])

  exponent-hom : {X Y : ob C} → exponent X Y → exponent X Y → Type ℓ'
  exponent-hom {X = X} {Y = Y} (Z , ev) (Z' , ev') = Σ[ f ∈ C [ Z , Z' ] ] ev ≡ map⊗ f (id C) ⋆⟨ C ⟩ ev'

  admit-exponent : (X Y : ob C) → Type (ℓ-max ℓ ℓ')
  admit-exponent X Y = Σ[ B^A ∈ exponent X Y ] ((Z : exponent X Y ) → isContr (exponent-hom Z B^A))
