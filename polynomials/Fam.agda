{-# OPTIONS --cubical #-}

-- Equivalence between families and types over
-- Traditionally: Set/I ≃ Set^I

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Data.Sigma.Properties

module Fam where

module _ {ℓ} (I : Type ℓ) where

  Over : Type (ℓ-suc ℓ)
  Over = Σ (Type ℓ) (λ A → A → I)

  Fam : Type (ℓ-suc ℓ)
  Fam = I → Type ℓ

  El : Fam → Type ℓ
  El a = Σ I a

  El-proj : (a : Fam) → El a → I
  El-proj a (x , i) = x

  El-fib : (a : Fam) (i : I) → fiber (El-proj a) i ≡ a i
  El-fib a i = ua (isoToEquiv (iso f g s r))
    where
    f : fiber (El-proj a) i → a i
    f ((i' , x) , p) = subst a p x
    g : a i → fiber (El-proj a) i
    g x = (i , x) , refl
    -- s : (x : a i) → f (g x) ≡ x
    s : (x : a i) → subst a refl x ≡ x
    s x = substRefl {B = a} x
    r : (x : fiber (El-proj a) i) → g (f x) ≡ x
    r ((i' , x) , p) = ΣPathP ((ΣPathP (sym p , toPathP lem)) , {!!})
      where
      lem : transport (cong a (sym p)) (subst a p x) ≡ x
      lem = {!!}


  -- ua (qinv (λ { ((i , x) , refl) → x }) (λ x → (i , x) , refl) (λ { ((i , x) , refl) → refl }) (λ _ → refl))

  El-fib' : {A : Type ℓ} (f : A → I) → Σ I (fiber f) ≡ A
  El-fib' {A} f = ua (isoToEquiv (iso F G S R))
    where
    F : Σ I (fiber f) → A
    F (i , x , p) = x
    G : A → Σ I (fiber f)
    G x = f x , x , refl
    S : (x : A) → F (G x) ≡ x
    S x = refl
    R : (x : Σ I (fiber f)) → G (F x) ≡ x
    R (i , x , p) = ΣPathP (p , toPathP (ΣPathP (lem , toPathP {!!})))
      where
      lem : transport (λ _ → A) x ≡ x
      lem = {!!}

  El-fib'' : {A : Type ℓ} (f : A → I) → subst (λ A → A → I) (El-fib' f) (El-proj (fiber f)) ≡ f
  El-fib'' = {!!}

  -- El-fib'' f = begin
    -- transport (λ A → A → I) (El-fib' f) (El-proj (hfib f)) ≡⟨ transport-→ (λ A → A) (λ A → I) (El-fib' f) (El-proj (hfib f)) ⟩
    -- transport (λ A → I) (El-fib' f) ∘ El-proj (hfib f) ∘ transport (λ A → A) (! El-fib' f) ≡⟨ ap2 _∘_ (funext (transport-cst (El-fib' f))) refl ⟩
    -- El-proj (hfib f) ∘ coe (! El-fib' f) ≡⟨ ap2 _∘_ (lem f) refl ⟩
    -- f ∘ coe (El-fib' f) ∘ coe (! El-fib' f) ≡⟨ ! coe-∙ (! El-fib' f) (El-fib' f) |in-ctx (λ g → f ∘ g) ⟩
    -- f ∘ coe (! El-fib' f ∙ El-fib' f) ≡⟨ ∙-inv-l (El-fib' f) |in-ctx (λ p → f ∘ coe p) ⟩
    -- f ∘ coe refl ≡⟨⟩
    -- f ∎
    -- where
    -- lem : {A : Type ℓ} (f : A → I) → El-proj (hfib f) ≡ f ∘ coe (El-fib' f)
    -- lem f = funext λ { (.(f x) , x , refl) → ap f (! happly (coe-ua (El-fib'≃ f)) (f x , x , refl)) }
      -- -- begin
      -- -- El-proj (hfib f) (f x , x , refl) ≡⟨⟩
      -- -- f x ≡⟨⟩
      -- -- (f ∘ (λ { (i , x , p) → x })) (f x , x , refl) ≡⟨ ap f (! happly (coe-ua (El-fib'≃ f)) (f x , x , refl)) ⟩
      -- -- (f ∘ coe (El-fib' f)) (f x , x , refl) ∎ }

  Over-Fam : Over ≃ Fam
  Over-Fam = isoToEquiv (iso f g s r)
    where
    f : Over → Fam
    f (A , f) = fiber f
    g : Fam → Over
    g a = El a , El-proj a
    s : (a : Fam) → f (g a) ≡ a
    s a = funExt (El-fib a)
    r : (o : Over) → g (f o) ≡ o
    r (A , f) = ΣPathP (El-fib' f , toPathP (El-fib'' f))

  -- -- El-fib'-def : {A : Type ℓ} (f : A → I) → El-fib' f ≡ ap fst (≃η Over-Fam (A , f))
  -- -- El-fib'-def f = {!refl!}

-- -- making things explicit
-- Over-Fam' : ∀ {ℓ} (I : Type ℓ) → (Σ (Type ℓ) (λ A → A → I)) ≃ (I → Type ℓ)
-- Over-Fam' I = Over-Fam I

-- module _ {ℓ} {I : Type ℓ} where

  -- Over-to-Fam : Over I → Fam I
  -- Over-to-Fam = ≃→ (Over-Fam I)

  -- Fam-to-Over : Fam I → Over I
  -- Fam-to-Over = ≃← (Over-Fam I)

