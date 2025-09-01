{-# OPTIONS --cubical #-}
module polynomials.Polynomial3 where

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

{-isSmall : ∀ {ℓ} {I J : Type (ℓ-suc ℓ)}
  → (Op : J → Type (ℓ-suc ℓ))
  → (Pm : {j : J} → Op j → I → Type (ℓ-suc ℓ))
  → Type (ℓ-suc ℓ)
isSmall {ℓ} {I} {J} Op Pm = (j : J) (c : Op j) → Σ[ X ∈ Type ℓ ] ((Σ[ i ∈ I ] Pm c i) ≃ X)-}

isSmall : ∀ {ℓ} (ℓ' : Level) (X : Type ℓ) → Type (ℓ-max ℓ (ℓ-suc ℓ'))
isSmall ℓ' X = Σ[ X' ∈ Type ℓ' ] X ≃ X'

record Poly {ℓ} (I J : Type (ℓ-suc ℓ)) : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    -- operations
    Op : J → Type (ℓ-suc ℓ)
    -- parameters
    Pm : {j : J} → Op j → I → Type (ℓ-suc ℓ)
    Smallness : (j : J) (c : Op j) → isSmall ℓ (Σ[ i ∈ I ] Pm c i)

  PmTot : {j : J} (c : Op j) → Type ℓ
  PmTot c = Smallness _ c .fst

  In : {j : J} (c : Op j) → PmTot c → I
  In c p = invEq (Smallness _ c .snd) p .fst

  Localize : {j : J} (c : Op j) (p : PmTot c) → Pm c (In c p)
  Localize c p = invEq (Smallness _ c .snd) p .snd

  Globalize : {j : J} (c : Op j) {i : I} (p : Pm c i) → PmTot c
  Globalize c {i} p = Smallness _ c .snd .fst (i , p)

open Poly public

isPropIsSmall : ∀ {ℓ} (ℓ' : Level) (X : Type ℓ)
  → isProp (isSmall ℓ' X)
isPropIsSmall {ℓ} ℓ' A (X , t) (Y , u) = ΣPathP (ua (compEquiv (invEquiv t) u) , toPathP (equivEq (funExt λ x → transportRefl _ ∙ cong (u .fst) (
    invEq t (fst t (transport refl x))
      ≡⟨ retEq t _ ⟩
    transport refl x
      ≡⟨ transportRefl x ⟩
    x ∎))))

Poly≡ : ∀ {ℓ} {I J : Type (ℓ-suc ℓ)} {P Q : Poly I J}
  → (p-Op : Op P ≡ Op Q)
  → (p-Pm : PathP (λ i → {j : J} → (p-Op i j) → I → Type (ℓ-suc ℓ)) (Pm P) (Pm Q))
  → P ≡ Q
Op (Poly≡ p-Op p-Pm i) = p-Op i
Pm (Poly≡ p-Op p-Pm i) = p-Pm i
Smallness (Poly≡ {P = P} {Q = Q} p-Op p-Pm i) = lemma i  where
  lemma : PathP (λ i → (j : _) (c : p-Op i j) → isSmall _ (Σ _ (p-Pm i c))) (Smallness P) (Smallness Q)
  lemma = toPathP (isPropΠ2 (λ j c → isPropIsSmall _ _) _ _)

Poly≃to≡ : ∀ {ℓ} {I J : Type (ℓ-suc ℓ)} {P Q : Poly I J}
  → (p-Op : (j : J) → Op P j ≃ Op Q j)
  → (p-Pm : (j : J) (c : Op Q j) (i : I) → Pm P (invEq (p-Op j) c) i ≃ Pm Q c i)
  → P ≡ Q
Poly≃to≡ {I = I} {J = J} {P = P} {Q = Q} p-Op p-Pm = Poly≡ (λ i j → ua (p-Op j) i)
  (toPathP (implicitFunExt λ {j} → funExt λ c → funExt λ i → lem j c i ∙ ua (p-Pm j c i)))
  where -- Annoying transportRefl stuff
  lem : (j : J) (c : Op Q j) (i : I) →
      Pm P (invEq (p-Op (transport refl j)) (transp (λ 𝒾 → Op Q (transp (λ _ → J) (~ 𝒾) j)) i0 c)) (transport refl i)
      ≡ Pm P (invEq (p-Op j) c) i
  lem j c i 𝒾 = Pm P (invEq (p-Op (transp (λ _ → J) 𝒾 j)) (transp (λ 𝒾' → Op Q (transp (λ _ → J) (~ 𝒾' ∨ 𝒾) j)) 𝒾 c)) (transp (λ _ → I) 𝒾 i)
  


module _ {ℓ} {I J : Type (ℓ-suc ℓ)} where
  record Poly→ (P Q : Poly I J) : Type (ℓ-suc ℓ) where
    field
      Op→ : {j : J} → Op P j → Op Q j
      Pm≃ : {j : J} (c : Op P j) (i : I) → Pm P c i ≃ Pm Q (Op→ c) i

_↝_ = Poly

⟦_⟧ : ∀ {ℓ} → {I J : Type (ℓ-suc ℓ)} → Poly I J → {ℓ' : Level} → (I → Type ℓ') → (J → Type (ℓ-max (ℓ-suc ℓ) ℓ'))
⟦_⟧ {I = I} P X j = Σ[ c ∈ Op P j ] ((i : I) (p : Pm P c i) → X i)


---
-- Composition and associativity
---

_·_ : ∀ {ℓ} → {I J K : Type (ℓ-suc ℓ)} → Poly I J → Poly J K → Poly I K
Op (P · Q) = ⟦ Q ⟧ (Op P)
Pm (_·_ {I = I} {J = J} {K = K} P Q) (c , a) i = Σ[ j ∈ J ] Σ[ pQ ∈ Pm Q c j ] Pm P (a _ pQ) i
Smallness (_·_ {I = I} {J = J} P Q) j (c , a) = (Σ[ p ∈ PmTot Q c ] (PmTot P (a _ (Localize Q c p)))) , (
  Σ[ i ∈ I ] Σ[ j ∈ J ] Σ[ pQ ∈ Pm Q c j ] Pm P (a j pQ) i
    ≃⟨ strictEquiv (λ (i , j , pQ , pP) → ((j , pQ) , i , pP)) (λ ((j , pQ) , i , pP) → (i , j , pQ , pP)) ⟩
  (Σ[ pQ ∈ (Σ[ j ∈ J ] Pm Q c j) ] Σ[ i ∈ I ] Pm P (a (fst pQ) (snd pQ)) i)
    ≃⟨ Σ-cong-equiv (Smallness Q _ c .snd) (λ x → compEquiv (Smallness P _ (a (fst x) (snd x)) .snd)
      (pathToEquiv λ i → fst (Smallness P (fst (lem x i)) (a (fst (lem x i)) (snd (lem x i)))))) ⟩ -- Might need some cleaning up
  Σ[ p ∈ PmTot Q c ] (PmTot P (a _ (Localize Q c p))) ■)
  where
  lem : (x : Σ J (Pm Q c)) → x ≡ (In Q _ (Globalize Q _ (snd x)) , Localize Q _ (Globalize Q _ (snd x)))
  lem x = sym (retEq (Smallness Q j c .snd) x)

·-assoc : ∀ {ℓ} {I J K L : Type (ℓ-suc ℓ)} → (P : I ↝ J) (Q : J ↝ K) (R : K ↝ L) → (P · Q) · R ≡ P · (Q · R)
·-assoc {I = I} {J = J} {K = K} {L = L} P Q R = Poly≃to≡ (isoToEquiv ∘ lem1) lem2 where
  lem1 : (l : L) → Iso (Op ((P · Q) · R) l) (Op (P · (Q · R)) l)
  Iso.fun (lem1 l) (c , x) = ((c , λ k pR → fst (x k pR)) , λ j (k , pR , pQ) → x k pR .snd j pQ)
  Iso.inv (lem1 l) ((c , f) , t) = c , λ k pR → f k pR , λ j pQ → t j (k , pR , pQ)
  Iso.rightInv (lem1 l) _ = refl
  Iso.leftInv (lem1 l) _ = refl

  lem2 : (l : L) (c : Op (P · (Q · R)) l) (i : I) →
    (Pm ((P · Q) · R) (invEq (isoToEquiv (lem1 l)) c) i) ≃
    (Pm (P · (Q · R)) c i)
  lem2 l c i = strictEquiv (λ (k , pR , j , pQ , pP) → j , (k , pR , pQ) , pP)
                           (λ (j , (k , pR , pQ) , pP) → k , pR , j , pQ , pP)


---
-- Exponential, curryfication and hom ⊣ exp adjunction
---

Exp : ∀ {ℓ} → Type (ℓ-suc ℓ) → Type (ℓ-suc ℓ)
Exp {ℓ} J = Σ[ E ∈ Type ℓ ] (E → J)

module _ {ℓ} {I J K : Type (ℓ-suc ℓ)} where
  curry : ((I ⊎ J) ↝ K) → (I ↝ (Exp J × K))
  Op (curry P) ((E , π) , k) = Σ[ c ∈ Op P k ] ((j : J) → Pm P c (inr j) ≃ fiber π j)
  Pm (curry P) c i = Pm P (fst c) (inl i)
  Smallness (curry P) ((E , π) , k) c = fiber f false , eq where
    f : PmTot P (fst c) → Bool
    f = discriminate ∘ In P _

    eq : (Σ[ i ∈ I ] Pm P (fst c) (inl i)) ≃ fiber f false
    eq =
      Σ[ i ∈ I ] Pm P (fst c) (inl i)
        ≃⟨ isoToEquiv lem ⟩
      Σ[ x ∈ I ⊎ J ] (discriminate x ≡ false) × (Pm P (fst c) x)
        ≃⟨ isoToEquiv (iso (λ (a , b , c) → ((a , c) , b)) (λ ((a , c) , b) → (a , b , c)) (λ _ → refl) λ _ → refl) ⟩
      Σ[ p ∈ (Σ[ x ∈ I ⊎ J ] (Pm P (fst c) x)) ] discriminate (fst p) ≡ false
        ≃⟨ Σ-cong-equiv (Smallness P _ (fst c) .snd) (λ x → pathToEquiv (cong ((_≡ false) ∘ discriminate ∘ fst) (sym (retEq (Smallness P _ (fst c) .snd) x)))) ⟩
      Σ[ p ∈ PmTot P (fst c) ] discriminate (In P _ p) ≡ false ■
      where
      lem : Iso (Σ[ i ∈ I ] Pm P (fst c) (inl i))
                 (Σ[ x ∈ I ⊎ J ] (discriminate x ≡ false) × (Pm P (fst c) x))
      Iso.fun lem (i , p) = inl i , refl , p
      Iso.inv lem (inl i , eq , p) = i , p
      Iso.inv lem (inr j , eq , p) = rec⊥ (true≢false eq)
      Iso.rightInv lem (inl i , eq , p) = ΣPathP (refl , ΣPathP (isSetBool _ _ _ _ , refl))
      Iso.rightInv lem (inr j , eq , p) = rec⊥ (true≢false eq)
      Iso.leftInv lem (i , p) = refl

  uncurry : (I ↝ (Exp J × K)) → ((I ⊎ J) ↝ K)
  Op (uncurry P) k = Σ[ expj ∈ Exp J ] Op P (expj , k)
  Pm (uncurry P) ((E , π) , c) (inl i) = Pm P c i
  Pm (uncurry P) ((E , π) , c) (inr j) = fiber π j
  Smallness (uncurry P) j ((E , π) , c) = (PmTot P c ⊎ E) , (
    Σ (I ⊎ J) (Pm (uncurry P) ((E , π) , c))
      ≃⟨ Σ⊎≃ ⟩
    (Σ[ i ∈ I ] Pm P c i) ⊎ (Σ[ j ∈ J ] fiber π j)
      ≃⟨ ⊎-equiv (Smallness P _ c .snd) (invEquiv (totalEquiv π)) ⟩
    PmTot P c ⊎ E ■)

  curry-uncurry : section curry uncurry
  curry-uncurry P = Poly≃to≡ lem1 lem2 where
    lem1 : (j : Exp J × K) → Op (curry (uncurry P)) j ≃ Op P j
    lem1 ((E , π) , k) =
      Σ[ c ∈ (Σ[ expj ∈ Exp J ] Op P (expj , k)) ] ((j : J) → fiber (snd (fst c)) j ≃ fiber π j)
        ≃⟨ strictEquiv (λ ((expj , c) , p) → ((expj , p) , c)) (λ ((expj , p) , c) → ((expj , c) , p)) ⟩
      Σ[ x ∈ (Σ[ expj ∈ Exp J ] ((j : J) → fiber (snd expj) j ≃ fiber π j)) ] Op P (fst x , k)
        ≃⟨ Σ-cong-equiv-fst (Σ-cong-equiv-snd (λ _ → FibrationIP _ _)) ⟩ -- Very useful lemma ! The Fibration Identity Principle !
      Σ[ x ∈ (Σ[ expj ∈ Exp J ] expj ≡ (E , π)) ] Op P (fst x , k)
        ≃⟨ Σ-contractFst (isContrSingl' (E , π)) ⟩ -- isContrSingl but for opposite direction equality
      Op P ((E , π) , k) ■

    lem2 : (j : Exp J × K) (c : Op P j) (i : I) → Pm (curry (uncurry P)) (invEq (lem1 j) c) i ≃ Pm P c i
    lem2 j c i = Pm P (transport refl c) i ≃⟨ pathToEquiv (cong (λ x → Pm P x i) (transportRefl c)) ⟩
                 Pm P c i ■

  uncurry-curry : retract curry uncurry
  uncurry-curry Q = Poly≃to≡ lem1 lem2 where
    SmallJ : {k : K} → Op Q k → Type ℓ
    SmallJ c = fiber (discriminate ∘ In Q c) true

    SmallJ≃pullback : {k : K} (c : Op Q k) → pullback inr (In Q c) ≃ SmallJ c
    SmallJ≃pullback c =
      Σ[ j ∈ J ] Σ[ p ∈ PmTot Q c ] inr j ≡ In Q c p
         ≃⟨ strictEquiv (λ (j , p , eq) → (p , j , eq)) (λ (p , j , eq) → (j , p , eq)) ⟩
      Σ[ p ∈ PmTot Q c ] Σ[ j ∈ J ] inr j ≡ In Q c p
         ≃⟨ (Σ-cong-equiv-snd λ p → discr-right (In Q c p)) ⟩
      Σ[ p ∈ PmTot Q c ] discriminate (In Q c p) ≡ true ■

    τ : {k : K} (c : Op Q k) → SmallJ c → J
    τ c = (fst ∘ invEq (SmallJ≃pullback c))

    lem1 : (k : K) → (Σ[ expj ∈ Exp J ] Σ[ c ∈ Op Q k ] ((j : J) → Pm Q c (inr j) ≃ fiber (snd expj) j)) ≃ Op Q k
    lem1 k =
      Σ[ expj ∈ Exp J ] Σ[ c ∈ Op Q k ] ((j : J) → Pm Q c (inr j) ≃ fiber (snd expj) j)
        ≃⟨ strictEquiv (λ (expj , c , eq) → (c , expj , eq)) (λ (c , expj , eq) → (expj , c , eq)) ⟩
      Σ[ c ∈ Op Q k ] Σ[ expj ∈ Exp J ] ((j : J) → Pm Q c (inr j) ≃ fiber (snd expj) j)
        ≃⟨ (Σ-cong-equiv-snd λ c → Σ-cong-equiv-snd λ expj → equivΠCod λ j → equivComp (test-final c j) (idEquiv _)) ⟩
      Σ[ c ∈ Op Q k ] Σ[ expj ∈ Exp J ] ((j : J) → fiber (τ c) j ≃ fiber (snd expj) j)
        ≃⟨ (Σ-cong-equiv-snd λ c → Σ-cong-equiv-snd λ expj → FibrationIP _ _) ⟩
      Σ[ c ∈ Op Q k ] Σ[ expj ∈ Exp J ] (SmallJ c , τ c) ≡ expj
        ≃⟨ Σ-contractSnd (λ c → isContrSingl (SmallJ c , τ c)) ⟩
      Op Q k ■
      where

      test-final : (c : Op Q k) (j : J) → Pm Q c (inr j) ≃ fiber (τ c) j
      test-final c j =
        Pm Q c (inr j)
          ≃⟨ invEquiv (fiberEquiv (Pm Q c) (inr j)) ⟩
        fiber fst (inr j)
          ≃⟨ invEquiv (≃-fiber fst (invEquiv (Smallness Q k c .snd)) (inr j)) ⟩
        fiber (In Q c) (inr j)
          ≃⟨ invEquiv (base-change-fiber inr (In Q c) j) ⟩
        fiber fst j
          ≃⟨ invEquiv (≃-fiber fst (invEquiv (SmallJ≃pullback c)) j) ⟩
        fiber (τ c) j ■

    lem2 : (k : K) (c : Op Q k) (x : I ⊎ J) →
      Pm (uncurry (curry Q)) (invEq (lem1 k) c) x ≃ Pm Q c x
    lem2 k c (inl i) = idEquiv _
    lem2 k c (inr j) = 
      Σ[ a ∈ SmallJ c ] _ -- The reduced form of the RHS is too long to be written legibly here
        ≃⟨ Σ-cong-equiv-fst (invEquiv (SmallJ≃pullback c)) ⟩ -- But it reduces nicely after this first equivalence
      Σ[ a ∈ (Σ[ j' ∈ J ] Σ[ p ∈ PmTot Q c ] inr j' ≡ In Q c p) ] fst a ≡ j
        ≃⟨ strictEquiv (λ ((j' , p , eq) , eq') → p , (j' , eq') , eq) (λ (p , (j' , eq') , eq) → (j' , p , eq) , eq') ⟩
      Σ[ p ∈ PmTot Q c ] Σ[ a ∈ (Σ[ j' ∈ J ] j' ≡ j) ] inr (fst a) ≡ In Q c p
        ≃⟨ Σ-cong-equiv-snd (λ p → Σ-contractFst (isContrSingl' j)) ⟩
      Σ[ p ∈ PmTot Q c ] (inr j ≡ In Q c p)
        ≃⟨ Σ-cong-equiv (invEquiv (Smallness Q k c .snd)) (λ p → strictEquiv sym sym) ⟩
      Σ[ a ∈ Σ (I ⊎ J) (Pm Q c) ] fst a ≡ inr j
        ≃⟨ fiberEquiv (Pm Q c) (inr j) ⟩
      Pm Q c (inr j) ■


{-
comp⟦⟧ : ∀ {ℓ} {I J K : Type (ℓ-suc ℓ)} (P : I ↝ J) (Q : J ↝ K) {ℓ' : Level}
  → ⟦ P · Q ⟧ {ℓ'} ≡ ⟦ Q ⟧ ∘ ⟦ P ⟧
comp⟦⟧ {I = I} {J = J} {K = K} P Q {ℓ'} = funExt λ X → funExt λ k → ua (lem X k) where
  lem : (X : I → Type ℓ') (k : K) →
    (Σ[ a ∈ Σ[ c ∈ Op Q k ] (∀ j → Pm Q c j → Op P j) ] ((i : I) → (Σ[ j ∈ J ] Σ[ pQ ∈ Pm Q (fst a) j ] Pm P (snd a j pQ) i) → X i))
      ≃
    (Σ[ c ∈ Op Q k ] (∀ j → Pm Q c j → Σ[ c ∈ Op P j ] ((i : I) → Pm P c i → X i)))
  lem X k = strictEquiv
    (λ ((c , f) , g) → c , λ j pQ → f j pQ , λ i pP → g i (j , pQ , pP))
    (λ (c , f) → (c , λ j pQ → f j pQ .fst) , λ i (j , pQ , pP) → f j pQ .snd i pP)

⊎-funct-left : ∀ {ℓ} {I I' J : Type (ℓ-suc ℓ)} → (I ↝ I') → (I ⊎ J) ↝ (I' ⊎ J)
Op (⊎-funct-left {I = I} {I'} {J} P) (inl i') = Op P i'
Op (⊎-funct-left {I = I} {I'} {J} P) (inr j) = Lift ⊥
Pm (⊎-funct-left {I = I} {I'} {J} P) {inl i'} c = {!!}
Pm (⊎-funct-left {I = I} {I'} {J} P) {inr j} ()
Smallness (⊎-funct-left {I = I} {I'} {J} P) = {!!}
-}
{-
Exp-funct : ∀ {ℓ} {J K K' : Type (ℓ-suc ℓ)} → (K ↝ K') → (Exp J × K) ↝ (Exp J × K')
Op (Exp-funct P) ((E , π) , k') = {!!}
Pm (Exp-funct P) = {!!}
Smallness (Exp-funct P) = {!!}
-}

L = Lift {i = ℓ-zero} {j = ℓ-suc ℓ-zero}

-- This is the polynomial X↦X² corresponding to the diagram 1 ← 2 → 1 → 2)
X² : Poly (L Unit) (L Unit)
Op X² _ = L Unit
Pm X² _ _ = L Bool
Smallness X² _ _ = Bool , strictEquiv (λ (_ , lift b) → b) λ b → (_ , lift b)

left⊥ : L Unit ≡ L ⊥ ⊎ L Unit
left⊥ = ua (isoToEquiv f) where
  f : Iso (L Unit) (L ⊥ ⊎ L Unit)
  Iso.fun f _ = inr _
  Iso.inv f (inr _) = _
  Iso.rightInv f (inr _) = refl
  Iso.leftInv f _ = refl

-- Its curryfication should correspond to 0 ← 0 → 1 → "Type" (or ℕ)
cX² : Poly (L ⊥) (Exp (L Unit) × L Unit)
cX² = curry (subst (λ I → Poly I (L Unit)) left⊥ X²)


-- Which it does ! Its "Op"-type is contractible.
test1 : isContr (Σ[ x ∈ Exp (L Unit) × L Unit ] Op cX² x)
test1 = subst isContr (sym (ua sublemma)) (isContrSingl Bool) where
  sublemma : (Σ[ x ∈ Exp (L Unit) × L Unit ] Op cX² x) ≃ (Σ[ X ∈ Type ] Bool ≡ X)
  sublemma =
    Σ[ x ∈ (Exp (L Unit) × L Unit) ] (Σ[ c ∈ L Unit ] ((j : L Unit) → L Bool ≃ fiber (snd (fst x)) j))
      ≃⟨ strictEquiv (λ ((x , _) , _ , f) → x , f _) (λ (x , h) → (x , _) , _ , λ _ → h) ⟩
    Σ[ x ∈ Exp (L Unit) ] (L Bool ≃ fiber (snd x) _)
      ≃⟨ Σ-cong-equiv (strictEquiv fst (λ x → x , _)) (λ x → equivComp (invEquiv LiftEquiv) (Σ-contractSnd λ _ → refl , λ _ → refl)) ⟩
    Σ[ X ∈ Type ] Bool ≃ X
      ≃⟨ Σ-cong-equiv-snd (λ X → invEquiv univalence) ⟩
    Σ[ X ∈ Type ] (Bool ≡ X) ■

-- But the interesting is, the fiber of "Op→ℕ" over 𝟚 is not contractible !
-- It is itself 𝟚. This comes from the non-trivial isos in "ℕ" (here, Type).
test2 : Op cX² ((Bool , _) , _) ≃ Bool
test2 =
  Σ[ c ∈ L Unit ] ((j : L Unit) → L Bool ≃ (Σ[ b ∈ Bool ] (tt* ≡ tt*)))
    ≃⟨ strictEquiv (λ (c , f) → f c) (λ h → tt* , λ _ → h) ⟩
  L Bool ≃ (Σ[ b ∈ Bool ] (tt* ≡ tt*))
    ≃⟨ equivComp (invEquiv LiftEquiv) (Σ-contractSnd (λ _ → refl , λ _ → refl)) ⟩
  Bool ≃ Bool
    ≃⟨ invEquiv univalence ⟩
  Bool ≡ Bool
    ≃⟨ invEquiv BoolReflection.reflectEquiv ⟩
  Bool ■
