open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function renaming (_∘_ to _⊚_)

open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty
open import Cubical.Data.Sum renaming (elim to ⊎-elim ; rec to ⊎-rec)

open import Cubical.Reflection.StrictEquiv

open import higher-categories.2,1-Cat
open import polynomials.category.Base

open import Lemmas

open 2,1-Cat
open Poly

module polynomials.category.Product where

----------------
-- Cartesian Products
----------------

π₁ : ∀ {ℓ} {X Y : Type ℓ} → Poly (X ⊎ Y) X
op π₁ x = Lift Unit
pm π₁ {y = x} _ = ⊎-elim (λ x' → x ≡ x') (λ y → Lift ⊥)

π₂ : ∀ {ℓ} {X Y : Type ℓ} → Poly (X ⊎ Y) Y
op π₂ y = Lift Unit
pm π₂ {y = y} _ = ⊎-elim (λ x → Lift ⊥) (λ y' → y ≡ y')

polyProduct : ∀ {ℓ} (X Y : ob (PolynomialCat ℓ)) → admit-product (PolynomialCat ℓ) X Y
polyProduct X Y = product , univ-prop where

  product : span (PolynomialCat _) X Y
  product = X ⊎ Y , π₁ , π₂

  univ-prop : (Z : span (PolynomialCat _) X Y) → isContr (span-hom (PolynomialCat _) Z product)
  univ-prop (Z , q₁ , q₂) = isOfHLevelRespectEquiv 0 (invEquiv lemma4) (isContrSingl' H) where
    -- The connecting morphism
    H : Poly Z (X ⊎ Y)
    op H = ⊎-elim (op q₁) (op q₂)
    pm H {y = t} = ⊎-elim {C = λ t → op H t → Z → Type _}(λ x o z → pm q₁ o z) (λ y o z → pm q₂ o z) t
    {-op H (inl x) = op q₁ x
    op H (inr y) = op q₂ y
    pm H {y = inl x} o z = pm q₁ o z
    pm H {y = inr y} o z = pm q₂ o z-}

    -- Proving the universal property (unicity of H)
    module _ (P : Poly Z (X ⊎ Y)) where
      lemma1 : PolyEq (polyComp P π₁) q₁ ≃ ((x : X) → Σ[ v ∈ (op P (inl x) ≃ op q₁ x) ] ((o : op P (inl x)) (z : Z) → pm P o z ≃ pm q₁ (v .fst o) z))
      lemma1 =
        PolyEq (polyComp P π₁) q₁
          ≃⟨ strictEquiv (λ (poly-eq a b) → (a , b)) (λ (a , b) → poly-eq a b) ⟩
        (Σ[ v ∈ ((x : X) → op (polyComp P π₁) x ≃ op q₁ x) ] ((x : X) (o : op (polyComp P π₁) x) (z : Z) → pm (polyComp P π₁) o z ≃ pm q₁ (v x .fst o) z))
          ≃⟨ idEquiv _ ⟩
        (Σ[ v ∈ ((x : X) → (Σ[ _ ∈ Lift Unit ] ((t : X ⊎ Y) → pm π₁ tt* t → op P t)) ≃ op q₁ x) ]
          ( (x : X)
            (o : Σ[ _ ∈ Lift Unit ] ((t : X ⊎ Y) → pm π₁ tt* t → op P t))
            (z : Z)
            → (Σ[ t ∈ X ⊎ Y ] Σ[ pQ ∈ pm π₁ tt* t ] pm P (snd o t pQ) z) ≃ pm q₁ (v x .fst o) z))
          ≃⟨ Σ-cong-equiv
              (equivΠCod λ x → equivComp (ΣUnit*≃ ∙ₑ Π⊎≃ ∙ₑ Σ-contractSnd λ _ → isContrΠ λ y → isContrΠ⊥*) (idEquiv _))
              (λ v → equivΠCod (λ x → equivΠ (ΣUnit*≃ ∙ₑ Π⊎≃ ∙ₑ Σ-contractSnd (λ _ → isContrΠ λ y → isContrΠ⊥*))
                λ o → equivΠCod (λ z → equivComp
                  (Σ⊎≃ ∙ₑ ⊎-emptyRight λ (_ , lift contrad , _) → contrad)
                  (pathToEquiv (cong (λ r → pm q₁ (v x .fst r) z) (ΣPathP (refl , funExt (⊎-elim (λ x' → refl) λ y → isContr→isProp isContrΠ⊥* _ _))))))))
          ⟩
        (Σ[ v ∈ ((x : X) → ((x' : X) → x ≡ x' → op P (inl x')) ≃ op q₁ x) ]
          ( (x : X)
            (o : (x' : X) → x ≡ x' → op P (inl x'))
            (z : Z)
            → (Σ[ x' ∈ X ] (Σ[ pQ ∈ x ≡ x' ] pm P (o x' pQ) z)) ≃ pm q₁ (v x .fst o) z))

          ≃⟨ Σ-cong-equiv
               (equivΠCod (λ x → equivComp (invEquiv (J>_ , isEquivJ)) (idEquiv _)))
               (λ v → equivΠCod (λ x → equivΠ (invEquiv (J>_ , isEquivJ)) (λ o → equivΠCod λ z →
                 equivComp (invEquiv Σ-assoc-≃ ∙ₑ Σ-contractFst (isContrSingl x))
                           (pathToEquiv (cong (λ o → pm q₁ (v x .fst o) z) (sym (secEq (J>_ , isEquivJ) o)))))))
          ⟩
        (Σ[ v ∈ ((x : X) → (op P (inl x) ≃ op q₁ x)) ]
          ( (x : X)
            (o : op P (inl x))
            (z : Z)
            → pm P o z ≃ pm q₁ (v x .fst o) z))
          ≃⟨ invEquiv Σ-Π-≃ ⟩
        ((x : X) → Σ[ v ∈ (op P (inl x) ≃ op q₁ x) ] ((o : op P (inl x)) (z : Z) → pm P o z ≃ pm q₁ (v .fst o) z)) ■

      -- The use of ×-contractFst instead of Σ-contractFst was crucial to avoid a lot of headaches here
      -- This issue doesn't appear in lemma1 since Σ-contractSnd doesn't use transport as Σ-contractFst does 
      lemma2 : PolyEq (polyComp P π₂) q₂ ≃ ((y : Y) → Σ[ v ∈ (op P (inr y) ≃ op q₂ y) ] ((o : op P (inr y)) (z : Z) → pm P o z ≃ pm q₂ (v .fst o) z))
      lemma2 = PolyEq (polyComp P π₂) q₂
          ≃⟨ strictEquiv (λ (poly-eq a b) → (a , b)) (λ (a , b) → poly-eq a b) ∙ₑ invEquiv Σ-Π-≃ ⟩

        ((y : Y) → Σ[ v ∈ (op (polyComp P π₂) y ≃ op q₂ y) ] ((o : op (polyComp P π₂) y) (z : Z) → pm (polyComp P π₂) o z ≃ pm q₂ (v .fst o) z))
          ≃⟨ equivΠCod (λ y → Σ-cong-equiv-snd (λ v → equivΠCod (λ o → equivΠCod λ z → equivComp
                    (Σ⊎≃ ∙ₑ ⊎-emptyLeft (λ (x , lift contrad , _) → contrad) ∙ₑ invEquiv (Σ-assoc-≃) ∙ₑ Σ-contractFst (isContrSingl y))
                    (idEquiv _)))) ⟩

        ((y : Y) → Σ[ v ∈ (op (polyComp P π₂) y ≃ op q₂ y) ] ((o : op (polyComp P π₂) y) (z : Z) → pm P (snd o (inr y) refl) z ≃ pm q₂ (v .fst o) z))
          ≃⟨ (equivΠCod λ y → Σ-cong-equiv
                (equivComp (ΣUnit*≃ ∙ₑ Π⊎≃ ∙ₑ ×-contractFst (isContrΠ λ x → isContrΠ⊥*)) (idEquiv _))
                (λ v → equivΠ
                  (ΣUnit*≃ ∙ₑ Π⊎≃ ∙ₑ ×-contractFst (isContrΠ λ x → isContrΠ⊥*))
                  λ o → equivΠCod λ z → equivComp
                    (idEquiv _)
                    (pathToEquiv (cong (λ o → pm q₂ (v .fst o) z) (ΣPathP (refl , funExt (⊎-elim (λ x → isContr→isProp isContrΠ⊥* _ _) (λ y' → refl)))))))) ⟩

        ((y : Y) → Σ[ v ∈ ((y' : Y) → y ≡ y' → op P (inr y')) ≃ op q₂ y ]
                     ((o : (y' : Y) → y ≡ y' → op P (inr y')) (z : Z) → pm P (o y refl) z ≃ pm q₂ (v .fst o) z))
          ≃⟨ (equivΠCod λ y → Σ-cong-equiv
               (equivComp (invEquiv equivJ) (idEquiv _))
               (λ v → equivΠ (invEquiv equivJ) (λ o → equivΠCod λ z → equivComp
                 (idEquiv _)
                 (pathToEquiv (cong (λ o → pm q₂ (v .fst o) z) (sym (secEq equivJ o))))))) ⟩

        _ ■

      lemma3 : PolyEq (polyComp P π₁) q₁ × PolyEq (polyComp P π₂) q₂ ≃ PolyEq P H
      lemma3 = _
          ≃⟨ ≃-× (lemma1 ∙ₑ Σ-Π-≃) (lemma2 ∙ₑ Σ-Π-≃) ∙ₑ strictEquiv (λ ((a , b) , (c , d)) → ((a , c) , (b , d))) _ ⟩
        (Σ[ v ∈ ((x : X) → op P (inl x) ≃ op q₁ x) × ((y : Y) → op P (inr y) ≃ op q₂ y) ]
          ((x : X) (o : op P (inl x)) (z : Z) → pm P o z ≃ pm q₁ (fst v x .fst o) z) ×
          ((y : Y) (o : op P (inr y)) (z : Z) → pm P o z ≃ pm q₂ (snd v y .fst o) z))

          ≃⟨ invEquiv (Σ-cong-equiv Π⊎≃ (λ v → Π⊎≃)) ⟩
        (Σ[ v ∈ ((t : X ⊎ Y) → op P t ≃ op H t) ] ((t : X ⊎ Y) (o : op P t) (z : Z) → pm P o z ≃ pm H {y = t} (v t .fst o) z))
          ≃⟨ strictEquiv (λ (opEq , pmEq) → poly-eq opEq pmEq) _ ⟩
        _ ■

    lemma4 : span-hom (PolynomialCat _) (Z , q₁ , q₂) product ≃ (Σ[ P ∈ Poly Z (X ⊎ Y) ] P ≡ H)
    lemma4 = Σ-cong-equiv-snd (λ P → ≃-× (invEquiv polyEqUnivEquiv) (invEquiv polyEqUnivEquiv) ∙ₑ lemma3 P ∙ₑ polyEqUnivEquiv)
