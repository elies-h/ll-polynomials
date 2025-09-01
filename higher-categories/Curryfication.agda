module higher-categories.Curryfication where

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
open import Cubical.Data.Nat hiding (_^_)

open import Cubical.Reflection.StrictEquiv

open import higher-categories.2,1-Cat

open import Lemmas renaming (isUnivalent to isUnivalentRel ; isPropIsUnivalent to isPropIsUnivRel)

private
  variable
    ℓ ℓ' : Level

open 2,1-Cat

module _ (C : 2,1-Cat ℓ ℓ') (cartesian : isCartesian C) where
  open EXP C cartesian

  isCartesianClosed : Type (ℓ-max ℓ ℓ')
  isCartesianClosed = Σ[ _^_ ∈ (ob C → ob C → ob C) ]
    Σ[ eq ∈ ((X Y Z : ob C) → C [ X ⊗ Y , Z ] ≃ C [ X , Z ^ Y ]) ]
    ((X Y Z : ob C) (f : C [ Z ⊗ X , Y ]) → seq' C (map⊗ (eq _ _ _ .fst f) (id C)) (invEq (eq _ _ _) (id C)) ≡ f)

  isCartesianClosed→admitExponent : isCartesianClosed
    → (X Y : ob C)
    → admit-exponent X Y
  isCartesianClosed→admitExponent (_^_ , equiv , naturality) X Y =
    (Y ^ X , uncurry (id C)) , univ-prop where
    curry : {X Y Z : ob C} → C [ X ⊗ Y , Z ] → C [ X , Z ^ Y ]
    curry = equiv _ _ _ .fst

    uncurry : {X Y Z : ob C} → C [ X , Z ^ Y ] → C [ X ⊗ Y , Z ]
    uncurry = invEq (equiv _ _ _)

    univ-prop : (Z : exponent X Y) →
      isContr (exponent-hom Z ((Y ^ X) , uncurry (id C)))
    univ-prop (Z , f) = isOfHLevelRespectEquiv 0 (invEquiv lem) (isContrSingl f) where
      lem : exponent-hom (Z , f) ((Y ^ X) , uncurry (id C)) ≃ (Σ[ h ∈ C [ Z ⊗ X , Y ] ] f ≡ h)
      lem =
        Σ[ g ∈ C [ Z , Y ^ X ] ] f ≡ seq' C (map⊗ g (id C)) (uncurry (id C))
          ≃⟨ Σ-cong-equiv (invEquiv (equiv _ _ _)) (λ g → pathToEquiv (cong (f ≡_) (cong (comp' C (uncurry (id C)))
            (cong (λ t → map⊗ t (id C)) (sym (secEq (equiv _ _ _) g)))))) ⟩
        (Σ[ h ∈ C [ Z ⊗ X , Y ] ] f ≡ seq' C (map⊗ (curry h) (id C)) (uncurry (id C)))
          ≃⟨ (Σ-cong-equiv-snd λ h → pathToEquiv (cong (f ≡_) (naturality X Y Z h))) ⟩
        (Σ[ h ∈ C [ Z ⊗ X , Y ] ] f ≡ h) ■
