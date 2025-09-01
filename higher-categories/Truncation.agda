module higher-categories.Truncation where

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

open import higher-categories.2,1-Cat

open 2,1-Cat

private
  variable
    ℓ ℓ' : Level

------------
-- (Groupoidal) Truncation of categories
------------

truncation : (C : 2,1-Cat ℓ ℓ') → 2,1-Cat ℓ ℓ'
ob (truncation C) = ob C
Hom[_,_] (truncation C) x y = ∥ C [ x , y ] ∥ 3
id (truncation C) = ∣ id C ∣ₕ
_⋆_ (truncation C) f g = trunc-rec (isOfHLevelTrunc 3) (λ f → trunc-rec (isOfHLevelTrunc 3) (λ g → ∣ f ⋆⟨ C ⟩ g ∣ₕ) g) f
⋆IdL (truncation C) = trunc-elim (λ _ → isSet→isGroupoid (isOfHLevelTrunc 3 _ _)) λ f → cong ∣_∣ₕ (⋆IdL C f)
⋆IdR (truncation C) = trunc-elim (λ _ → isSet→isGroupoid (isOfHLevelTrunc 3 _ _)) λ f → cong ∣_∣ₕ (⋆IdR C f)
⋆Assoc (truncation C) = trunc-elim3 (λ _ _ _ → isSet→isGroupoid (isOfHLevelTrunc 3 _ _)) λ f g h → cong ∣_∣ₕ (⋆Assoc C f g h)
Triangle (truncation C) = trunc-elim2 (λ _ _ → isSet→isGroupoid (isProp→isSet (isOfHLevelTrunc 3 _ _ _ _)))
  λ f g → sym (cong-∙ ∣_∣ₕ (⋆Assoc C f (id C) g) (cong (C ⋆ f) (⋆IdL C g))) ∙
          cong (cong ∣_∣ₕ) (Triangle C f g)
Pentagon (truncation C) = trunc-elim4 (λ _ _ _ _ → isSet→isGroupoid (isProp→isSet (isOfHLevelTrunc 3 _ _ _ _)))
  λ f g h l →
    sym (cong-∙₂ ∣_∣ₕ _ _ _) ∙
    cong (cong ∣_∣ₕ) (Pentagon C f g h l) ∙
    cong-∙ ∣_∣ₕ _ _

admit-product-truncation : (C : 2,1-Cat ℓ ℓ') {A B : ob C} → admit-product C A B → admit-product (truncation C) A B
admit-product-truncation C {A = A} {B} ((X , p₁ , p₂) , univ-prop) = (X , ∣ p₁ ∣ₕ , ∣ p₂ ∣ₕ) , λ (Z , q₁ , q₂) → univ-prop-trunc Z q₁ q₂ where
  univ-prop-trunc : (Z : ob C) (q₁ : ∥ C [ Z , A ] ∥ 3) (q₂ : ∥ C [ Z , B ] ∥ 3) → isContr (span-hom (truncation C) (Z , q₁ , q₂) (X , ∣ p₁ ∣ₕ , ∣ p₂ ∣ₕ))
  univ-prop-trunc Z = trunc-elim2 (λ _ _ → isOfHLevelPlus {n = 1} 2 isPropIsContr)
    λ q₁ q₂ → isOfHLevelRespectEquiv 0 (invEquiv (equiv Z X q₁ q₂ p₁ p₂)) (ΣConnectednessLemma 2 (univ-prop (Z , q₁ , q₂))) where
    module _ (X X' : ob C) (p₁ : C [ X , A ]) (p₂ : C [ X , B ]) (q₁ : C [ X' , A ]) (q₂ : C [ X' , B ]) where
      equiv : (span-hom (truncation C) (X , ∣ p₁ ∣ₕ , ∣ p₂ ∣ₕ) (X' , ∣ q₁ ∣ₕ , ∣ q₂ ∣ₕ)) ≃
        (∥ (Σ[ f ∈ C [ X , X' ] ] (∥ (f ⋆⟨ C ⟩ q₁ ≡ p₁) × (f ⋆⟨ C ⟩ q₂ ≡ p₂) ∥ 2)) ∥ 3)
      equiv =
        ΣTruncFst≃ (λ _ → isOfHLevel× 3 (isOfHLevelPath 3 (isOfHLevelTrunc 3) _ _) (isOfHLevelPath 3 (isOfHLevelTrunc 3) _ _)) ∙ₑ
        cong≃ (∥_∥ 3) (Σ-cong-equiv-snd λ f → ≃-× (isoToEquiv (PathIdTruncIso 2)) (isoToEquiv (PathIdTruncIso 2)) ∙ₑ
        ×∥)

isCartesian-truncation : (C : 2,1-Cat ℓ ℓ') → isCartesian C → isCartesian (truncation C)
isCartesian-truncation C cart A B = admit-product-truncation C (cart A B)

open EXP

admit-exponent-truncation : (C : 2,1-Cat ℓ ℓ') (cart : isCartesian C) {A B : ob C}
  → admit-exponent C cart A B
  → admit-exponent (truncation C) (isCartesian-truncation C cart) A B
admit-exponent-truncation C cart {A} {B} ((X , f) , univ-prop) = (X , ∣ f ∣) , λ (Z , g) → univ-prop-trunc Z g where
  univ-prop-trunc : (Z : ob C) (g : ∥ C [ _⊗_ C cart Z A , B ] ∥ 3) → isContr (exponent-hom (truncation C) (isCartesian-truncation C cart) (Z , g) (X , ∣ f ∣))
  univ-prop-trunc Z = trunc-elim (λ _ → isOfHLevelPlus {n = 1} 2 isPropIsContr) (λ g → isOfHLevelRespectEquiv 0
                  (invEquiv (equiv Z X g f))
                  (ΣConnectednessLemma 2 (univ-prop (Z , g)))) where
    module _ (X Y : ob C) (f : C [ _⊗_ C cart X A , B ]) (g : C [ _⊗_ C cart Y A , B ]) where
      equiv : exponent-hom (truncation C) (isCartesian-truncation C cart) (X , ∣ f ∣) (Y , ∣ g ∣) ≃
        (∥ (Σ[ h ∈ C [ X , Y ] ] (∥ f ≡ seq' C (map⊗ C cart h (id C)) g ∥ 2)) ∥ 3)
      equiv =
        ΣTruncFst≃ (λ _ → isOfHLevelPath 3 (isOfHLevelTrunc 3) _ _) ∙ₑ
        cong≃ (∥_∥ 3) (Σ-cong-equiv-snd λ h → isoToEquiv (PathIdTruncIso 2) ∙ₑ pathToEquiv (cong (∥_∥ 2) (cong (f ≡_) (cong (comp' C g)
          (transportRefl _ ∙ transportRefl _)))))
          -- I couldn't keep track of where those transportRefl might be eliminated
