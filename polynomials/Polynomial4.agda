{-# OPTIONS --cubical #-}

---
-- Trying to generalize Polynomial 3 to the case of more general universes to see what universe axioms are needed
---
module polynomials.Polynomial4 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function hiding (curry ; uncurry)
open import Cubical.Functions.Embedding
open import Cubical.Functions.Fibration

open import Cubical.Reflection.StrictEquiv

open import Cubical.Data.Sigma
open import Cubical.Data.Sum renaming (rec to rec⊎)
open import Cubical.Data.Unit
open import Cubical.Data.Empty renaming (rec to rec⊥)
open import Cubical.Data.Bool

open import Lemmas

-- In the end, not used in isPropIsSmall
--lemma : ∀ {ℓ ℓ'} {a : Type ℓ} {x y : Type ℓ'} {p : x ≡ y} {t : a ≃ x} {u : a ≃ y} → compEquiv t (pathToEquiv p) ≡ u → PathP (λ i → a ≃ p i) t u
--lemma {p = p} = J (λ y p → {t : _ ≃ _} {u : _ ≃ y} → compEquiv t (pathToEquiv p) ≡ u → PathP (λ i → _ ≃ p i) t u)
--  (λ p → equivEq ((funExt λ x → sym (transportRefl _)) ∙ cong fst p))
--  p

module _ {ℓ : Level} (𝕌₀ : Type ℓ) (𝕋₀ : 𝕌₀ → Type ℓ) (emb₀ : isEmbedding 𝕋₀) where

  isSmall : ∀ {ℓ'} → Type ℓ' → Type (ℓ-max ℓ ℓ')
  isSmall X = Σ[ Y ∈ 𝕌₀ ] X ≃ 𝕋₀ Y

  -- This took way too much work... But I'm not sure how to do it more nicely
  -- If A : Type ℓ, then this juste becomes isEmbedding→hasPropFibers, up to univalence
  isPropIsSmall : ∀ {ℓ'} (X : Type ℓ') → isProp (isSmall X)
  isPropIsSmall A (X , eq) (Y , eq') = ΣPathP (isEmbedding→Inj emb₀ X Y p ,
    transport (sym lem2) (toPathP (equivEq (funExt λ a → transportRefl _ ∙ cong (eq' .fst) (retEq eq _ ∙ transportRefl _)))))
    where
    p : 𝕋₀ X ≡ 𝕋₀ Y
    p = ua (invEquiv eq ∙ₑ eq')

    lem1 : (i : I) → (A ≃ 𝕋₀ (isEmbedding→Inj emb₀ X Y p i)) ≡ (A ≃ p i)
    lem1 i = cong (A ≃_) (λ j → (secEq (_ , emb₀ X Y) p) j i)

    lem2 : PathP (λ i → A ≃ 𝕋₀ (isEmbedding→Inj emb₀ X Y p i)) eq eq' ≡ PathP (λ i → A ≃ p i) eq eq'
    lem2 j = PathP (λ i → lem1 i j) eq eq'

  module _ (𝕌 : Type ℓ) (𝕋 : 𝕌 → Type ℓ) (emb : isEmbedding 𝕋) where

    isSmall' : 𝕌 → Type ℓ
    isSmall' X = isSmall (𝕋 X)

    
    record Poly (I J : 𝕌) : Type ℓ where
      field
        -- operations
        Op : 𝕋 J → 𝕌
        -- parameters
        Pm : {j : 𝕋 J} → 𝕋 (Op j) → 𝕋 I → 𝕌
        Smallness : (j : 𝕋 J) (c : 𝕋 (Op j)) → isSmall (Σ[ i ∈ 𝕋 I ] 𝕋 (Pm c i))

      PmTot : {j : 𝕋 J} (c : 𝕋 (Op j)) → 𝕌₀
      PmTot c = (Smallness _ c .fst)

      In : {j : 𝕋 J} (c : 𝕋 (Op j)) → 𝕋₀ (PmTot c) → 𝕋 I
      In c p = invEq (Smallness _ c .snd) p .fst

      Localize : {j : 𝕋 J} (c : 𝕋 (Op j)) (p : 𝕋₀ (PmTot c)) → 𝕋 (Pm c (In c p))
      Localize c p = invEq (Smallness _ c .snd) p .snd

      Globalize : {j : 𝕋 J} (c : 𝕋 (Op j)) {i : 𝕋 I} (p : 𝕋 (Pm c i)) → 𝕋₀ (PmTot c)
      Globalize c {i} p = Smallness _ c .snd .fst (i , p)

