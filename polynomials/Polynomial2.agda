{-# OPTIONS --cubical #-}

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function

open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Data.Unit
open import Cubical.Data.Empty
open import Cubical.Data.Bool

record Poly {ℓ} (I J : Type (ℓ-suc ℓ)) : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    -- operations
    Op : J → Type (ℓ-suc ℓ)
    -- parameters
    Pm : {j : J} → Op j → Type ℓ
    In : {j : J} {c : Op j} → Pm c → I

open Poly public

Poly≡ : ∀ {ℓ} {I J : Type (ℓ-suc ℓ)} {P Q : Poly I J}
  → (p-Op : Op P ≡ Op Q)
  → (p-Pm : PathP (λ i → {j : J} → (p-Op i j) → Type ℓ) (Pm P) (Pm Q))
  → (p-In : PathP (λ i → {j : J} {c : p-Op i j} → (p-Pm i c) → I) (In P) (In Q))
  → P ≡ Q
Op (Poly≡ p-Op p-Pm p-In i) = p-Op i
Pm (Poly≡ p-Op p-Pm p-In i) = p-Pm i
In (Poly≡ p-Op p-Pm p-In i) = p-In i

-- FPoly for "Fibered Polynomials"
-- Polynomials whose parameters are also fibered over the inputs I

isSmall : ∀ {ℓ} {I J : Type (ℓ-suc ℓ)}
  → (FOp : J → Type (ℓ-suc ℓ))
  → (FPm : {j : J} → FOp j → I → Type ℓ)
  → Type (ℓ-suc ℓ)
isSmall {ℓ} {I} {J} FOp FPm = (j : J) (c : FOp j) → Σ[ X ∈ Type ℓ ] ((Σ[ i ∈ I ] FPm c i) ≃ X)

record FPoly {ℓ} (I J : Type (ℓ-suc ℓ)) : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    -- operations
    FOp : J → Type (ℓ-suc ℓ)
    -- parameters
    FPm : {j : J} → FOp j → I → Type ℓ
    Smallness : isSmall FOp FPm
open FPoly public

isPropIsSmall : ∀ {ℓ} {I J : Type (ℓ-suc ℓ)}
  → (FOp : J → Type (ℓ-suc ℓ))
  → (FPm : {j : J} → FOp j → I → Type ℓ)
  → isProp (isSmall FOp FPm)
isPropIsSmall {ℓ} {I} {J} FOp FPm = isPropΠ2 lemma where
  lemma : (j : J) (c : FOp j) → isProp (Σ[ X ∈ Type ℓ ] ((Σ[ i ∈ I ] FPm c i) ≃ X))
  lemma j c (X , t) (Y , u) = ΣPathP (ua (compEquiv (invEquiv t) u) , toPathP (equivEq (funExt λ x → transportRefl _ ∙ cong (u .fst) (
    invEq t (fst t (transport refl x))
      ≡⟨ retEq t _ ⟩
    transport refl x
      ≡⟨ transportRefl x ⟩
    x ∎))))

FPoly≡ : ∀ {ℓ} {I J : Type (ℓ-suc ℓ)} {P Q : FPoly I J}
  → (p-Op : FOp P ≡ FOp Q)
  → (p-Pm : PathP (λ i → {j : J} → (p-Op i j) → I → Type ℓ) (FPm P) (FPm Q))
  → P ≡ Q
FOp (FPoly≡ p-Op p-Pm i) = p-Op i
FPm (FPoly≡ p-Op p-Pm i) = p-Pm i
Smallness (FPoly≡ {P = P} {Q = Q} p-Op p-Pm i) = lemma i where
  lemma : PathP (λ i → isSmall (p-Op i) (p-Pm i)) (Smallness P) (Smallness Q)
  lemma = toPathP (isPropIsSmall _ _ _ _)

{-
-- Probably not even true actully !
Poly→FPoly : ∀ {ℓ} {I J : Type (ℓ-suc ℓ)} → Poly I J → FPoly I J
FOp (Poly→FPoly P) = Op P
FPm (Poly→FPoly P) = λ c i → {!fiber (In P {c = c}) i!}
Smallness (Poly→FPoly P) = {!!}-}

{-
Poly≃to≡ : ∀ {ℓ} {I J : Type (ℓ-suc ℓ)} {P Q : Poly I J}
  → (eq-Op : (j : J) → Op P j ≃ Op Q j)
  → (eq-Pm : {j : J} (c : Op Q j) → Pm P (invEq (eq-Op j) c) ≃ Pm Q c)
  → (eq-In : {j : J} {c : Op P j} (p : Pm P c) → {!!}) --In P p ≡ In Q (eq-Pm c .fst p))
  → P ≡ Q
Poly≃to≡ {P = P} eq-Op eq-Pm eq-In = Poly≡
  (funExt λ j → ua (eq-Op j))
  (implicitFunExt λ {j} → toPathP (funExt λ c → cong (Pm P) (λ i → invEq (eq-Op j) (transportRefl c i)) ∙ ua (eq-Pm c)))
  (implicitFunExt λ {j} → toPathP (implicitFunExt λ {c} → toPathP (funExt λ p → transportRefl _ ∙ {!!})))
  --(implicitFunExt λ {j} → funExtDep λ c → ua (eq-Pm _) ∙ cong (Pm Q) (sym (transportRefl _) ∙ fromPathP c))
  --(implicitFunExt λ {j} → toPathP (implicitFunExt (λ {c} → toPathP (funExt λ p → toPathP (transportRefl _ ∙ transportRefl _ ∙ {!!})))))
-}

module _ {ℓ} {I J : Type (ℓ-suc ℓ)} where
  record Poly→ (P Q : Poly I J) : Type (ℓ-suc ℓ) where
    field
      Op→ : {j : J} → Op P j → Op Q j
      Pm≃ : {j : J} {c : Op P j} → Pm P c ≃ Pm Q (Op→ c)
      In≃ : {j : J} {c : Op P j} (p : Pm P c) → In P p ≡ In Q (Pm≃ .fst p)

_↝_ = Poly

⟦_⟧ : ∀ {ℓ ℓ'} → {I J : Type (ℓ-suc ℓ)} → Poly I J → (I → Type ℓ') → (J → Type (ℓ-max (ℓ-suc ℓ) ℓ'))
⟦_⟧ {I = I} P X j = Σ[ c ∈ Op P j ] ((p : Pm P c) → X (In P p))

_·_ : ∀ {ℓ} → {I J K : Type (ℓ-suc ℓ)} → Poly I J → Poly J K → Poly I K
Op (P · Q) = ⟦ Q ⟧ (Op P)
Pm (P · Q) (c , a) = Σ[ p ∈ Pm Q c ] (Pm P (a p))
In (P · Q) (p , p') = In P p'
{-
natPoly : Poly (Lift Unit) (Lift Unit)
Op natPoly _ = Lift Bool
Pm natPoly (lift false) = ⊥
Pm natPoly (lift true) = Unit
In natPoly = _

Exp : ∀ {ℓ} → Type (ℓ-suc ℓ) → Type (ℓ-suc ℓ)
Exp {ℓ} J = Σ[ E ∈ Type ℓ ] (E → J)

discriminate : {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'} → A ⊎ B → Bool
discriminate (inl _) = false
discriminate (inr _) = true

module _ {ℓ} {I J K : Type (ℓ-suc ℓ)} where

  curry : ((I ⊎ J) ↝ K) → (I ↝ (Exp J × K))
  Op (curry P) (expj , k) = Σ[ c ∈ Op P k ] ((j : J) → fiber (In P {c = c}) (inr j) ≃ fiber (snd expj) j)
  Pm (curry P) c = fiber f false where -- We want the parameters colored in I
    f : Pm P (fst c) → Bool
    f p = discriminate (In P p)
  In (curry P) (p , discr) with In P p
  ... | inl i = i
  ... | inr j = subst (λ {true → Lift Unit ; false → I}) discr tt* -- exfalso

  uncurry : (I ↝ (Exp J × K)) → ((I ⊎ J) ↝ K)
  Op (uncurry P) k = Σ[ expj ∈ Exp J ] Op P (expj , k)
  Pm (uncurry P) (expj , c) = Pm P c ⊎ fst expj
  In (uncurry P) (inl p) = inl (In P p)
  In (uncurry P) {c = (expj , _)} (inr e) = inr (snd expj e)

  _∘_ : ∀ {ℓ ℓ' ℓ''} {A : Type ℓ} {B : Type ℓ'} {C : Type ℓ''} → (B → C) → (A → B) → A → C
  (f ∘ g) x = f (g x)

  inr-inj : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} {x y : B} → inr {A = A} x ≡ inr y → x ≡ y
  inr-inj {A = A} {B = B} {x = x} p = cong lem p where
    lem : A ⊎ B → B
    lem (inl a) = x
    lem (inr b) = b

  ⊎-exfalso : ∀ {ℓ ℓ' ℓ''} {A : Type ℓ} {B : Type ℓ'} {C : Type ℓ''} {x : A} {y : B} → inl x ≡ inr y → C
  ⊎-exfalso {C = C} p = subst (λ {(inl x) → Lift Unit ; (inr y) → C}) p tt*
  

  curry-uncurry : section curry uncurry
  curry-uncurry P = {!!}

  {-uncurry-curry : retract curry uncurry
  uncurry-curry P = {!!} where
    lem1 : (k : _) → Op (uncurry (curry P)) k ≃ Op P k
    lem1 k = isoToEquiv (iso f g (λ _ → refl) {!!}) where
      f : Op (uncurry (curry P)) k → Op P k
      f ((E , π) , cₖ , fib-eq) = cₖ

      g : Op P k → Op (uncurry (curry P)) k
      g c = (fiber (discriminate ∘ (In P {c = c})) true , π) , c , λ j → isoToEquiv (fib-equiv j) where
        π : Σ (Pm P c) (λ x → discriminate (In P x) ≡ true) → J
        π (x , p) with (In P x)
        ... | inl i = subst (λ { false → Lift Unit ; true → J }) p tt*
        ... | inr j = j

        fib-equiv : (j : J) → Iso (fiber (In P {c = c}) (inr j)) (fiber π j)
        Iso.fun (fib-equiv j) (p , eq) = (p , cong discriminate eq) , sublem where
          sublem : π (p , cong discriminate eq) ≡ j
          sublem with (In P p)
          ... | inl i = ⊎-exfalso eq
          ... | inr j' = inr-inj eq
        Iso.inv (fib-equiv j) ((p , eq) , t) = p , {!!}
        Iso.rightInv (fib-equiv j) = {!!}
        Iso.leftInv (fib-equiv j) = {!!}-}
-}

module _ {ℓ} {I J K L : Type (ℓ-suc ℓ)} where

  ·-assoc : (P : I ↝ J) (Q : J ↝ K) (R : K ↝ L) → (P · Q) · R ≡ P · (Q · R)
  ·-assoc P Q R = {!!} {-Poly≡
    (funExt λ j → ua (isoToEquiv (lem1 j)))
    (implicitFunExt λ {j} → toPathP (funExt λ c → {!!}))
    {!!}-}
    where
    lem1 : (j : L) → Iso (Op ((P · Q) · R) j) (Op (P · (Q · R)) j)
    Iso.fun (lem1 j) (c , t) = (c , λ p → t p .fst) , λ p → t (fst p) .snd (p .snd)
    Iso.inv (lem1 j) ((x , y) , z) = x , λ p → (y p , λ p' → z (p , p'))
    Iso.rightInv (lem1 j) ((x , y) , z) = refl
    Iso.leftInv (lem1 j) (c , t) = refl

    lem2 : {j : L} (c : Op (P · (Q · R)) j) → Iso (Pm ((P · Q) · R) (Iso.inv (lem1 j) c )) (Pm (P · (Q · R)) c)
    Iso.fun (lem2 {j} c) (x , y , z)= (x , y) , z
    Iso.inv (lem2 {j} c) ((x , y) , z) = x , y , z
    Iso.rightInv (lem2 {j} c) _ = refl
    Iso.leftInv (lem2 {j} c) _ = refl

    lem3 : {j : L} {c : Op (P · (Q · R)) j} (p : Pm (P · (Q · R)) c) → In (P · (Q · R)) p ≡ In ((P · Q) · R) (lem2 c .Iso.inv p)
    lem3 {j} {c} p = refl

