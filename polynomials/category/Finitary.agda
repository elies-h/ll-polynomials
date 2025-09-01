open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function renaming (_∘_ to _⊚_)
open import Cubical.Foundations.Equiv.Fiberwise hiding (fiberEquiv) -- for recognizeId
open import Cubical.Foundations.Path

open import Cubical.Functions.Embedding -- for FibrationIP
open import Cubical.Functions.Fibration -- for fiberEquiv

open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty
open import Cubical.Data.Sum renaming (elim to ⊎-elim)
open import Cubical.Data.FinSet
open import Cubical.Data.FinSet.Constructors
open import Cubical.Data.SumFin
open import Cubical.Data.Nat renaming (elim to ℕ-elim)

open import Cubical.HITs.PropositionalTruncation renaming (rec to recPropTrunc ; rec2 to recPropTrunc2)

open import Cubical.Reflection.StrictEquiv

open import higher-categories.2,1-Cat
open import higher-categories.SubCategory
open import higher-categories.Curryfication
open import polynomials.category.Base
open import polynomials.category.Product

open import Lemmas renaming (isUnivalent to isUnivRel ; isPropIsUnivalent to isPropIsUnivRel)

open 2,1-Cat
open Poly

module polynomials.category.Finitary where

private
  variable
    ℓ : Level

----
--- General lemmas to move elsewhere later
----

isPropSinglUniv : ∀ {ℓ ℓ' : Level} (X : Type ℓ) → isProp (Σ[ X' ∈ Type ℓ' ] X' ≃ X)
isPropSinglUniv X (Y , f) (Y' , g) = ΣPathP (ua (f ∙ₑ invEquiv g) , ΣPathPProp isPropIsEquiv (ua→ (λ y → sym (secEq g (fst f y)))))


---------
-- Lemmas about finiteness
---------

isFinSetRespectEquiv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} → A ≃ B → isFinSet A → isFinSet B
isFinSetRespectEquiv {A = A} {B} eq finA = fst finA , recPropTrunc isPropPropTrunc (λ eq' → ∣ invEquiv eq ∙ₑ eq' ∣₁) (snd finA)

isContr→≃Fin1 : ∀ {ℓ} {A : Type ℓ} → isContr A → A ≃ Fin 1
isContr→≃Fin1 contr = isContr→≃Unit contr ∙ₑ invEquiv Fin1≃Unit

isFinSetFst : ∀ {ℓ ℓ'} {A : Type ℓ} (B : Type ℓ') → isFinSet (A ⊎ B) → isFinSet A
isFinSetFst {A = A} B fin⊎ = isFinSetRespectEquiv (isoToEquiv eq) (isFinSetΣ (_ , fin⊎) λ x → _ , isFinSet-comes-from-A x) where
  comes-from-A : A ⊎ B → Type
  comes-from-A (inl a) = Unit
  comes-from-A (inr b) = ⊥

  isFinSet-comes-from-A : (a : A ⊎ B) → isFinSet (comes-from-A a)
  isFinSet-comes-from-A (inl a) = isFinSetUnit
  isFinSet-comes-from-A (inr b) = isFinSetFin

  eq : Iso (Σ (A ⊎ B) comes-from-A) A
  Iso.fun eq (inl a , _) = a
  Iso.inv eq a = inl a , _
  Iso.rightInv eq a = refl
  Iso.leftInv eq (inl a , _) = refl

isFinSetSnd : ∀ {ℓ ℓ'} (A : Type ℓ) {B : Type ℓ'} → isFinSet (A ⊎ B) → isFinSet B
isFinSetSnd A {B = B} fin⊎ = isFinSetFst A (isFinSetRespectEquiv ⊎-swap-≃ fin⊎)

isFinSetΣFst : ∀ {ℓ ℓ' ℓ''} {A : Type ℓ} {A' : Type ℓ'} {B : A ⊎ A' → Type ℓ''} → isFinSet (Σ _ B) → isFinSet (Σ A (B ⊚ inl))
isFinSetΣFst {A = A} {A'} {B} finΣ = isFinSetFst (Σ A' (B ⊚ inr)) (isFinSetRespectEquiv Σ⊎≃ finΣ)

isFinSetΣSnd : ∀ {ℓ ℓ' ℓ''} {A : Type ℓ} {A' : Type ℓ'} {B : A ⊎ A' → Type ℓ''} → isFinSet (Σ _ B) → isFinSet (Σ A' (B ⊚ inr))
isFinSetΣSnd {A = A} {A'} {B} finΣ = isFinSetSnd (Σ A (B ⊚ inl)) (isFinSetRespectEquiv Σ⊎≃ finΣ)

postulate
  -- To define later with HITs, as Samuel did earlier
  FinType : Type₀
  ⦅_⦆ : FinType → FinSet ℓ-zero
  isEquiv⦅⦆ : isEquiv ⦅_⦆

FinType≃FinSet : FinType ≃ FinSet ℓ-zero
FinType≃FinSet = ⦅_⦆ , isEquiv⦅⦆

FinSet→FinSet₀ : ∀ {ℓ} (X : FinSet ℓ) → Σ[ X₀ ∈ FinSet ℓ-zero ] (fst X₀ ≃ fst X)
FinSet→FinSet₀ (X , (n , eq-n)) = recPropTrunc
  (isOfHLevelRespectEquiv 1 (strictEquiv _ (λ ((Y , finY) , eq) → ((Y , eq) , finY))) (isPropΣ (isPropSinglUniv X) λ _ → isPropIsFinSet))
  (λ eq → (Fin n , isFinSetFin) , invEquiv eq) eq-n

Exp : ∀ {ℓ} → Type ℓ → Type ℓ
Exp X = Σ[ E ∈ FinType ] (fst ⦅ E ⦆ → X)

Exp→Fibration : ∀ {ℓ} {X : Type ℓ} → Exp X → Fibration X ℓ-zero
Exp→Fibration (E , π) = fst ⦅ E ⦆ , π

postulate -- To define later, like above
  finType-fibrationIP : ∀ {ℓ ℓ'} {A : Type ℓ} {B : A → Type ℓ'} → isFinSet (Σ A B) → Σ[ (E , π) ∈ Exp A ] ((a : A) → B a ≃ fiber π a)
--finType-fibrationIP fin = ((invEq FinType≃FinSet (fst (FinSet→FinSet₀ (_ , fin)))) , {!!}) , {!!} where



FinTypeEmbed : FinType ↪ Type
FinTypeEmbed = compEmbedding (fst , λ _ _ → isEmbeddingFstΣProp λ _ → isPropIsFinSet) (Equiv→Embedding FinType≃FinSet)

isEmbedding-Exp→Fibration : ∀ {ℓ} {X : Type ℓ} → isEmbedding (Exp→Fibration {X = X})
isEmbedding-Exp→Fibration a b = (invEquiv ΣPathP≃PathPΣ ∙ₑ Σ-cong-equiv-fst (_ , FinTypeEmbed .snd (fst a) (fst b)) ∙ₑ ΣPathP≃PathPΣ) .snd

Exp↪Fibration : ∀ {ℓ} {X : Type ℓ} → Exp X ↪ Fibration X _
Exp↪Fibration = Exp→Fibration , isEmbedding-Exp→Fibration

--------------
-- Finitary polynomial functors
--------------


isFinitary : {X Y : Type ℓ} → Poly X Y → Type ℓ
isFinitary {X = X} {Y} P = (y : Y) (o : op P y) → isFinSet (Σ[ x ∈ X ] pm P o x)

isPropIsFinitary : {X Y : Type ℓ} {P : Poly X Y} → isProp (isFinitary P)
isPropIsFinitary = isPropΠ2 (λ y o → isPropIsFinSet)

isFinitaryId : {X : Type ℓ} → isFinitary (idPoly X)
isFinitaryId {X = X} x tt* = isContr→isFinSet (isContrSingl x)

isFinitaryComp : {X Y Z : Type ℓ} {P : Poly X Y} {Q : Poly Y Z} → isFinitary P → isFinitary Q → isFinitary (polyComp P Q)
isFinitaryComp {X = X} {Y} {Z} {P} {Q} finP finQ z (opQ , opP) =
  isFinSetRespectEquiv lem (isFinSetΣ (_ , finQ z opQ) (λ (y , pQ) → _ , finP y (opP y pQ)))
  where
  lem : (Σ[ v ∈ Σ[ y ∈ Y ] pm Q opQ y ] (Σ[ x ∈ X ] pm P (opP (fst v) (snd v)) x)) ≃ (Σ[ x ∈ X ] (pm (polyComp P Q) (opQ , opP)) x)
  lem = strictEquiv _ (λ (x , y , pQ , pP) → ((y , pQ) , x , pP))

module _ {ℓ : Level} where
  open LocallyFullSubCat (PolynomialCat ℓ)
    (Lift ⊚ isFinitary)
    (λ P → isOfHLevelLift 1 isPropIsFinitary)
    (λ X → lift isFinitaryId)
    (λ finP finG → lift (isFinitaryComp (lower finP) (lower finG)))

  FinPolyCat : 2,1-Cat (ℓ-suc ℓ) (ℓ-suc ℓ)
  FinPolyCat = subCat
 
  ------------
  -- Cartesian products are preserved in finitary polynomials
  ------------

  -- The projections are finitary polynomials

  isFinitary-π₁ : (X Y : Type ℓ) → isFinitary (polyProduct X Y .fst .snd .fst)
  isFinitary-π₁ X Y x tt* = 1 , ∣ isContr→≃Fin1 (isContr-π₁ x) ∣₁ where
    isContr-π₁ : (x : X) → isContr (Σ[ t ∈ X ⊎ Y ] pm (polyProduct X Y .fst .snd .fst) {x} tt* t)
    isContr-π₁ x = isOfHLevelRespectEquiv 0
      (invEquiv (Σ⊎≃ ∙ₑ ⊎-emptyRight (λ (_ , lift contrad) → contrad)))
      (isContrSingl x)

  isFinitary-π₂ : (X Y : Type ℓ) → isFinitary (polyProduct X Y .fst .snd .snd)
  isFinitary-π₂ X Y y tt* = 1 , ∣ isContr→≃Fin1 (isContr-π₂ y) ∣₁ where
    isContr-π₂ : (y : Y) → isContr (Σ[ t ∈ X ⊎ Y ] pm (polyProduct X Y .fst .snd .snd) {y} tt* t)
    isContr-π₂ y = isOfHLevelRespectEquiv 0
      (invEquiv (Σ⊎≃ ∙ₑ ⊎-emptyLeft (λ (_ , lift contrad) → contrad)))
      (isContrSingl y)

  open Cartesian polyProduct
    (λ X Y → lift (isFinitary-π₁ X Y))
    (λ X Y → lift (isFinitary-π₂ X Y))
    (λ X Y S → lift (⊎-elim
      (λ x o → S .snd .fst .snd .lower x o)
      (λ y o → S .snd .snd .snd .lower y o)))

  finPolyProduct : isCartesian FinPolyCat
  finPolyProduct = isCartesianSubCat

  
  -----------
  -- Exponentials
  -----------
  module _ {I J K : Type ℓ} where -- Taken for (as of now) Polynomial3.agda
    polyUncurry : Poly I (Exp J × K) → Poly (I ⊎ J) K
    op (polyUncurry P) k = Σ[ expj ∈ Exp J ] op P (expj , k)
    pm (polyUncurry P) ((E , π) , c) (inl i) = pm P c i
    pm (polyUncurry P) ((E , π) , c) (inr j) = fiber π j

    polyCurry : Poly (I ⊎ J) K → Poly I (Exp J × K)
    op (polyCurry P) ((E , π) , k) = Σ[ c ∈ op P k ] (((j : J) → pm P c (inr j) ≃ fiber π j))
    pm (polyCurry P) c i = pm P (fst c) (inl i)

    poly-curry-uncurry : (P : Poly I (Exp J × K)) → PolyEq' (polyCurry (polyUncurry P)) P
    opEq' (poly-curry-uncurry P) ((E , π) , k) = invEquiv (
      (Σ[ ((E' , π') , opP) ∈ (Σ[ expj ∈ Exp J ] op P (expj , k)) ] ((j : J) → fiber π' j ≃ fiber π j))
        ≃⟨ strictEquiv (λ ((expj , opP) , eq) → ((expj , eq) , opP)) _ ⟩
      (Σ[ c ∈ (Σ[ expj ∈ Exp J ] ((j : J) → fiber (snd expj) j ≃ fiber π j)) ] op P (fst c , k))
        ≃⟨ Σ-cong-equiv-fst (Σ-cong-equiv-snd (λ (E' , π') → FibrationIP (_ , π') (_ , π))) ⟩
      (Σ[ c ∈ Σ[ (E' , π') ∈ Exp J ] (fst ⦅ E' ⦆ , π') ≡ (fst ⦅ E ⦆ , π) ] op P (fst c , k))
        ≃⟨ Σ-cong-equiv-fst (Σ-cong-equiv-snd λ expj' → invEquiv (_ , isEmbedding-Exp→Fibration _ _)) ⟩
      Σ[ c ∈ Σ[ (E' , π') ∈ Exp J ] (E' , π') ≡ (E , π) ] op P (fst c , k)
        ≃⟨ Σ-contractFst (isContrSingl' (E , π)) ⟩
      op P ((E , π) , k) ■)
    pmEq' (poly-curry-uncurry P) (expj , k) o i = pathToEquiv (cong (λ o → pm P o i) (transportRefl _ ∙ transportRefl _))

    poly-uncurry-curry : (P : Poly (I ⊎ J) K) → isFinitary P → PolyEq (polyUncurry (polyCurry P)) P
    opEq (poly-uncurry-curry P fin) k =
      Σ[ (E , π) ∈ Exp J ] Σ[ opP ∈ op P k ] ((j : J) → pm P opP (inr j) ≃ fiber π j)
        ≃⟨ strictEquiv (λ (expj , opP , eq) → (opP , expj , eq)) _ ⟩
      Σ[ opP ∈ op P k ] Σ[ (E , π) ∈ Exp J ] ((j : J) → pm P opP (inr j) ≃ fiber π j)
        ≃⟨ Σ-cong-equiv-snd (λ opP → Σ-cong-equiv-snd (λ (E , π) → equivΠCod (λ j → equivComp (lemma opP .snd j) (idEquiv _)))) ⟩
      Σ[ opP ∈ op P k ] Σ[ (E , π) ∈ Exp J ] ((j : J) → fiber (lemma opP .fst .snd) j ≃ fiber π j)
        ≃⟨ Σ-cong-equiv-snd (λ opP → Σ-cong-equiv-snd λ (E , π) → FibrationIP (Exp→Fibration (lemma opP .fst)) (Exp→Fibration (E , π))) ⟩
      Σ[ opP ∈ op P k ] Σ[ (E , π) ∈ Exp J ] (Exp→Fibration (lemma opP .fst)) ≡ Exp→Fibration (E , π)
        ≃⟨ Σ-cong-equiv-snd (λ opP → Σ-cong-equiv-snd λ (E , π) → invEquiv (_ , isEmbedding-Exp→Fibration _ _)) ⟩
      Σ[ opP ∈ op P k ] Σ[ (E , π) ∈ Exp J ] (lemma opP .fst) ≡ (E , π)
        ≃⟨ Σ-contractSnd (λ opP → isContrSingl (lemma opP .fst)) ⟩
      op P k ■ where
        lemma : (opP : op P k) → Σ[ T ∈ Exp J ] ((j : J) → (pm P opP (inr j)) ≃ fiber (snd T) j)
        lemma opP = finType-fibrationIP (isFinSetΣSnd (fin k opP))
      
    pmEq (poly-uncurry-curry P fin) k ((E , π) , opP , eq) (inl i) = idEquiv _
    pmEq (poly-uncurry-curry P fin) k ((E , π) , opP , eq) (inr j) = invEquiv (eq j)

    finPolyCurry : FinPolyCat [ (I ⊎ J) , K ] → FinPolyCat [ I , Exp J × K ]
    finPolyCurry (P , fin) = (polyCurry P) , lift fin-curry where
      fin-curry : isFinitary (polyCurry P)
      fin-curry (expj , k) (opP , fib) = isFinSetFst (Σ[ j ∈ J ] pm P opP (inr j)) (isFinSetRespectEquiv Σ⊎≃ (lower fin k opP))

    finPolyUncurry : FinPolyCat [ I , Exp J × K ] → FinPolyCat [ (I ⊎ J) , K ]
    finPolyUncurry (P , fin) = (polyUncurry P) , lift fin-uncurry where
      fin-uncurry : isFinitary (polyUncurry P)
      fin-uncurry k ((E , π) , opP) = isFinSetRespectEquiv (invEquiv Σ⊎≃) (isFinSet⊎
        (_ , lower fin ((E , π) , k) opP)
        (_ , isFinSetRespectEquiv (invEquiv eq) (snd ⦅ E ⦆))) where
          eq : Σ J (λ j → Σ (fst ⦅ E ⦆) (λ x → π x ≡ j)) ≃ fst ⦅ E ⦆
          eq = _
              ≃⟨ strictEquiv (λ (j , x , p) → (x , j , p)) _ ⟩
            Σ[ x ∈ fst ⦅ E ⦆ ] Σ[ j ∈ J ] π x ≡ j
              ≃⟨ Σ-contractSnd (λ x → isContrSingl (π x)) ⟩
            fst ⦅ E ⦆ ■

    finPoly-curry-uncurry : (P : FinPolyCat [ I , Exp J × K ]) → finPolyCurry (finPolyUncurry P) ≡ P
    finPoly-curry-uncurry (P , _) = Σ≡Prop (λ _ → isOfHLevelLift 1 isPropIsFinitary) (polyEq'Univ (poly-curry-uncurry P))

    finPoly-uncurry-curry : (P : FinPolyCat [ I ⊎ J , K ]) → finPolyUncurry (finPolyCurry P) ≡ P
    finPoly-uncurry-curry (P , lift fin) = Σ≡Prop (λ _ → isOfHLevelLift 1 isPropIsFinitary) (polyEqUniv (poly-uncurry-curry P fin))

  polyCartesianClosed : isCartesianClosed FinPolyCat finPolyProduct
  polyCartesianClosed = (λ X Y → Exp Y × X) , ((λ I J K → isoToEquiv (iso finPolyCurry finPolyUncurry
    finPoly-curry-uncurry finPoly-uncurry-curry)) ,
    λ X Y Z P → Σ≡Prop
    (λ _ → isOfHLevelLift 1 isPropIsFinitary)
    (polyEqUniv (naturality X Y Z P))) where
    naturality : (X Y Z : Type ℓ) ((P , fin) : FinPolyCat [ Z ⊎ X , Y ]) → PolyEq
      (polyComp (EXP.map⊗ (PolynomialCat ℓ) polyProduct (polyCurry P) (idPoly X)) (polyUncurry (idPoly (Exp X × Y))))
      P
    opEq (naturality I J K (P , fin)) j =
      Σ[ a ∈ Σ[ expi ∈ Exp I ] Lift ⊤ ] ((x : (Exp I × J) ⊎ I) → _ → _)

        ≃⟨ Σ-cong-equiv (Σ-contractSnd (λ _ → isContrUnit*)) (λ _ → Π⊎≃) ⟩
      Σ[ expi ∈ Exp I ]
        ((a : Exp I × J) → (expi , j) ≡ a → Σ[ o ∈ op (polyCurry P) a ] ((k : K) → _ → Lift ⊤)) ×
        ((i : I) → fiber (snd expi) i → Σ[ _ ∈ Lift ⊤ ] ((i' : I) → i ≡ i' → Lift ⊤))

        ≃⟨ Σ-cong-equiv-snd (λ expi → Σ-contractSnd λ _ → isOfHLevelΠ2 0 (λ _ _ → isContrΣ isContrUnit* λ _ → isOfHLevelΠ2 0 λ _ _ → isContrUnit*)) ⟩
      Σ[ expi ∈ Exp I ] ((a : Exp I × J) → (expi , j) ≡ a → Σ[ o ∈ op (polyCurry P) a ] ((k : K) → _ → Lift ⊤))

        ≃⟨ Σ-cong-equiv-snd (λ expi → invEquiv (equivJ) ∙ₑ Σ-contractSnd (λ _ → isOfHLevelΠ2 0 λ _ _ → isContrUnit*)) ⟩
      Σ[ expi ∈ Exp I ] op (polyCurry P) (expi , j)

        ≃⟨ strictEquiv (λ (expi , opP , eq) → (opP , expi , eq)) _ ⟩
      Σ[ opP ∈ op P j ] Σ[ expi ∈ Exp I ] ((i : I) → pm P opP (inr i) ≃ fiber (snd expi) i)


      -- The following lines are (essentially) the same as in uncurry-curry
        ≃⟨ Σ-cong-equiv-snd (λ opP → Σ-cong-equiv-snd (λ (E , π) → equivΠCod (λ j → equivComp (lemma opP .snd j) (idEquiv _)))) ⟩
      Σ[ opP ∈ op P j ] Σ[ (E , π) ∈ Exp I ] ((i : I) → fiber (lemma opP .fst .snd) i ≃ fiber π i)
        ≃⟨ Σ-cong-equiv-snd (λ opP → Σ-cong-equiv-snd λ (E , π) → FibrationIP (Exp→Fibration (lemma opP .fst)) (Exp→Fibration (E , π))) ⟩
      Σ[ opP ∈ op P j ] Σ[ (E , π) ∈ Exp I ] (Exp→Fibration (lemma opP .fst)) ≡ Exp→Fibration (E , π)
        ≃⟨ Σ-cong-equiv-snd (λ opP → Σ-cong-equiv-snd λ (E , π) → invEquiv (_ , isEmbedding-Exp→Fibration _ _)) ⟩
      Σ[ opP ∈ op P j ] Σ[ (E , π) ∈ Exp I ] (lemma opP .fst) ≡ (E , π)
        ≃⟨ Σ-contractSnd (λ opP → isContrSingl (lemma opP .fst)) ⟩
      op P j ■ where
        lemma : (opP : op P j) → Σ[ T ∈ Exp I ] ((i : I) → (pm P opP (inr i)) ≃ fiber (snd T) i)
        lemma opP = finType-fibrationIP (isFinSetΣSnd (lower fin j opP))

    pmEq (naturality I J K (P , fin)) y (((E , π) , _) , t) (inl k) =
      Σ[ a ∈ (Exp I × J) ⊎ I ] Σ _ _
        ≃⟨ Σ⊎≃ ∙ₑ ⊎-equiv (strictEquiv _ (λ ((a , eq) , (k' , eq') , p) → (a , eq , k' , p , eq'))) (idEquiv _) ⟩

      (Σ[ u ∈ (Σ[ a ∈ Exp I × J ] ((E , π) , y) ≡ a) ] Σ[ (k' , _) ∈ (Σ[ k' ∈ K ] k' ≡ k) ] pm P (fst (fst (t (inl (fst u)) (snd u)))) (inl k')) ⊎
      (Σ[ i ∈ I ] Σ[ _ ∈ fiber π i ] Σ[ i' ∈ I ] (i ≡ i') × Lift ⊥)

        ≃⟨ ⊎-emptyRight (λ (_ , _ , _ , _ , lift contrad) → contrad) ∙ₑ Σ-contractFst (isContrSingl ((E , π) , y)) ∙ₑ Σ-contractFst (isContrSingl' k) ⟩
      pm P (fst (fst (t (inl ((E , π) , y)) refl))) (inl k) ■

    pmEq (naturality I J K (P , fin)) y (((E , π) , _) , t) (inr i) =
      Σ[ a ∈ (Exp I × J) ⊎ I ] Σ _ _
        ≃⟨ Σ⊎≃ ∙ₑ ⊎-equiv (idEquiv _) (strictEquiv (λ (i' , fib , i'' , eq' , eq'') → (i'' , eq'') , (i' , eq') , fib) _) ⟩

      (Σ[ a ∈ Exp I × J ] Σ[ pQ ∈ (((E , π) , y) ≡ a) ] Σ[ k ∈ K ] Σ[ p ∈ (pm P (fst (fst (t (inl a) pQ))) (inl k)) ] Lift ⊥) ⊎
      (Σ[ (i'' , _) ∈ (Σ[ i'' ∈ I ] i'' ≡ i) ] Σ[ (i' , _) ∈ (Σ[ i' ∈ I ] i' ≡ i'') ] fiber π i')

        ≃⟨ ⊎-emptyLeft (λ (_ , _ , _ , _ , lift contrad) → contrad) ∙ₑ Σ-contractFst (isContrSingl' i) ∙ₑ Σ-contractFst (isContrSingl' i) ⟩
      fiber π i
        ≃⟨ invEquiv (t (inl ((E , π) , y)) refl .fst .snd i) ⟩
      pm P (fst (fst (t (inl ((E , π) , y)) refl))) (inr i) ■


  {-module _ {X Y : Type ℓ}  where
    ev : Poly ((Exp X × Y) ⊎ X) Y
    op ev y = Exp X
    pm ev {y} expX (inl (expX' , y')) = (y ≡ y') × (expX ≡ expX')
    pm ev (E , f) (inr x) = fiber f x

    ev' : Poly ((Exp X × Y) ⊎ X) Y
    ev' = polyUncurry (idPoly _)

    ev≡ev' : ev ≡ ev' -- To convince oneself that the above definition of ev is correct
    ev≡ev' = polyEqUniv eq where
      eq : PolyEq ev ev'
      opEq eq y = invEquiv (Σ-contractSnd (λ _ → isContrUnit*))
      pmEq eq y expX (inl (expX' , y')) = Σ-swap-≃ ∙ₑ ΣPath≃PathΣ 
      pmEq eq y expX (inr x) = idEquiv _

    isFinitary-ev : isFinitary ev
    isFinitary-ev y (E , f) = isFinSetRespectEquiv (invEquiv eq) (isFinSet⊎ (1 , ∣ invEquiv ⊎-⊥-≃ ∣₁) (snd ⦅ E ⦆)) where
      eq : (Σ ((Exp X × Y) ⊎ X) (pm ev {y} (E , f))) ≃ (Unit ⊎ fst ⦅ E ⦆)
      eq =
        _
          ≃⟨ Σ⊎≃ ⟩
        ((Σ[ v ∈ (Exp X × Y) ] (y ≡ snd v) × ((E , f) ≡ fst v)) ⊎ (Σ[ x ∈ X ] Σ[ n ∈ fst ⦅ E ⦆ ] f n ≡ x))
          ≃⟨ ⊎-equiv (strictEquiv (λ ((expX , y) , eq-y , eq-expX) → ((y , eq-y) , (expX , eq-expX))) _)
                     (strictEquiv (λ (x , n , eq) → (n , x , eq)) _) ⟩
        ((Σ[ y' ∈ Y ] y ≡ y') × (Σ[ expX' ∈ Exp X ] (E , f) ≡ expX')) ⊎ (Σ[ n ∈ fst ⦅ E ⦆ ] Σ[ x ∈ X ] f n ≡ x)
          ≃⟨ ⊎-equiv (isContr→≃Unit (isContrΣ (isContrSingl y) (λ _ → isContrSingl (E , f)))) (Σ-contractSnd (λ n → isContrSingl (f n))) ⟩
        (Unit ⊎ fst ⦅ E ⦆) ■

  open EXP

  finPolyExp : (X Y : ob FinPolyCat) → admit-exponent FinPolyCat finPolyProduct X Y
  finPolyExp X Y = ((Exp X × Y) , (ev , lift isFinitary-ev)) , {!!} where
    postulate
      exponent-hom-charac : (e e' : exponent FinPolyCat finPolyProduct X Y) →
        exponent-hom FinPolyCat finPolyProduct e e' ≃
        (Σ[ H ∈ exponent-hom (PolynomialCat ℓ) polyProduct (exponent-forget e) (exponent-forget e')] Lift {j = ℓ} (isFinitary (H .fst)))
    --exponent-hom-charac = {!subCat-exponent-hom-charac!} -- Agda doesn't seem to type-check this in finite time...


    exponent-hom-charac2 : (e e' : exponent (PolynomialCat ℓ) polyProduct X Y) →
      exponent-hom (PolynomialCat ℓ) polyProduct e e' ≃
      {!!}
    exponent-hom-charac2 e@(Z , P) e'@(Z' , P') =
      exponent-hom (PolynomialCat ℓ) polyProduct e e'
        ≃⟨ Σ-cong-equiv-snd (λ f → invEquiv polyEqUnivEquiv) ⟩
      Σ[ f ∈ Poly Z Z' ] PolyEq P (polyComp (map⊗ (PolynomialCat ℓ) polyProduct f (idPoly X)) P')
        ≃⟨ {!!} ⟩
      {!!} ■
        
-}
    {-connecting : (Z : exponent FinPolyCat finPolyProduct X Y) → exponent-hom FinPolyCat finPolyProduct Z (Exp X × Y , ev , lift isFinitary-ev)
    connecting S@(Z , f , fin-f) = invEq (exponent-hom-charac S (Exp X × Y , ev , lift isFinitary-ev)) {!!} where --((P , polyEqUniv (PolyEq'→PolyEq eq)) , lift isFinP) where

      P : Poly Z (Exp X × Y)
      P = polyCurry f

      lem : (y : Y) (o : op f y) (x : X) → pm f o (inr x) ≃ fiber (fst {B = λ x → pm f o (inr x)}) x
      lem y o x = invEquiv (fiberEquiv _ _)(FiberIso.p (λ x₁ → pm f o (fsuc x₁)) x)

      op-eq : (y : Y) → (Σ[ E ∈ Exp X ] op P (E , y)) ≃ op f y
      op-eq y = 
        Σ[ E ∈ Exp X ] op P (E , y)
          ≃⟨ strictEquiv (λ (E , a , b) → (a , E , b)) _ ⟩
        Σ[ o ∈ op f y ] (Σ[ E ∈ Exp X ] ((x : X) → pm f o (inr x) ≃ fiber (snd E) x))
          ≃⟨ Σ-cong-equiv-snd (λ o → Σ-cong-equiv-snd λ E → equivΠCod λ x → equivComp (invEquiv ({!!} ∙ₑ (fiberEquiv (λ x → pm f o (inr x)) x))) (idEquiv _)) ⟩
        Σ[ o ∈ op f y ] (Σ[ E ∈ Exp X ] ((x : X) → fiber {!!} x ≃ fiber (snd E) x))
          ≃⟨ (Σ-contractSnd λ o → isOfHLevelRespectEquiv 0 (Σ-cong-equiv-snd (λ E → invEquiv (FibrationIP _ _))) {!!}) ⟩
        op f y ■

      --postulate -- what we need
        --P : Poly Z (Exp X × Y)
        --op-eq : (y : Y) → (Σ[ v ∈ Exp X ] op P (v , y)) ≃ op f y

      {-eq : PolyEq' f (polyComp (map⊗ (PolynomialCat ℓ) polyProduct P (idPoly X)) ev)
      opEq' eq y = (
        Σ[ v ∈ Exp X ] ((t : (Exp X × Y) ⊎ X) → pm ev v t → op (map⊗ (PolynomialCat ℓ) polyProduct P (idPoly X)) t)
          ≃⟨ Σ-cong-equiv-snd (λ v → Π⊎≃) ⟩

        Σ[ v ∈ Exp X ] ((t : Exp X × Y) → (y ≡ snd t) × (v ≡ fst t) → Σ[ o ∈ op P t ] ((z : Z) → pm P o z → Lift Unit)) ×
                       ((x : X) → (Σ[ n ∈ fst ⦅ fst v ⦆ ] snd v n ≡ x) → Σ[ _ ∈ Lift Unit ] ((x' : X) → x ≡ x' → Lift Unit))
          ≃⟨ Σ-cong-equiv-snd (λ v → Σ-contractSnd (λ _ → isOfHLevelΠ2 0 λ _ _ → isContrΣ isContrUnit* (λ _ → isOfHLevelΠ2 0 λ _ _ → isContrUnit*)) ∙ₑ
                              equivΠCod (λ t → equivΠCod λ _ → Σ-contractSnd (λ _ → isOfHLevelΠ2 0 λ _ _ → isContrUnit*))) ⟩

        Σ[ v ∈ Exp X ] ((t : Exp X × Y) → (y ≡ snd t) × (v ≡ fst t) → op P t)
          ≃⟨ Σ-cong-equiv-snd (λ v → equivΠCod (λ t → equivΠ {B' = λ _ → op P t} (Σ-swap-≃ ∙ₑ ΣPath≃PathΣ) λ _ → idEquiv _) ∙ₑ
                              invEquiv equivJ) ⟩

        Σ[ v ∈ Exp X ] op P (v , y)
          ≃⟨ op-eq y ⟩

        op f y ■)

      pmEq' eq y (expX@(E , j) , ϵ) (inl z) =
        pm f (opEq' eq y .fst (expX , ϵ)) (inl z)
          ≃⟨ pathToEquiv (cong (λ r → pm f (op-eq y .fst r) (inl z)) (ΣPathP (refl , transportRefl _ ∙ transportRefl _))) ⟩
        pm f (op-eq y .fst (expX , ϵ (inl (expX , y)) (refl , refl) .fst)) (inl z)
          ≃⟨ pathToEquiv (cong (λ o → pm f o (inl z)) {!!}) ⟩
        pm P (fst (ϵ (inl (expX , y)) (refl , refl))) z
          ≃⟨ invEquiv (invEquiv Σ-assoc-≃ ∙ₑ Σ-contractFst (isOfHLevelRespectEquiv 0
                      (Σ-cong-equiv-snd λ _ → invEquiv ΣPath≃PathΣ ∙ₑ Σ-swap-≃)
                      (isContrSingl (expX , y)))) ⟩
        (Σ[ v ∈ Exp X × Y ] Σ[ p ∈ ((y ≡ snd v) × (expX ≡ fst v)) ] pm P (fst (ϵ (inl v) p)) z)
          ≃⟨ invEquiv (⊎-emptyRight (λ (_ , _ , _ , _ , lift contrad) → contrad) ∙ₑ Σ-cong-equiv-snd λ v → Σ-cong-equiv-snd λ p →
                      strictEquiv (λ (z' , p , eq) → ((z' , eq) , p)) _ ∙ₑ Σ-contractFst (isContrSingl' z)) ⟩
        (Σ[ v ∈ Exp X × Y ] Σ[ p ∈ ((y ≡ snd v) × (expX ≡ fst v)) ] Σ[ z' ∈ Z ] pm P (fst (ϵ (inl v) p)) z' × (z' ≡ z)) ⊎
        (Σ[ x ∈ X ] Σ[ r ∈ (Σ[ n ∈ fst ⦅ E ⦆ ] j n ≡ x) ] Σ[ x' ∈ X ] (x ≡ x') × Lift ⊥)
          ≃⟨ invEquiv Σ⊎≃ ⟩
        Σ[ v ∈ (Exp X × Y) ⊎ X ] (Σ[ p ∈ pm ev expX v ] _) ■

      pmEq' eq y (expX@(E , j) , ϵ) (inr x) =
        pm f (op-eq y .fst (expX , transport refl (transport refl (fst (ϵ (inl (expX , y)) (refl , refl)))))) (inr x)
          ≃⟨ pathToEquiv (cong (λ r → pm f (op-eq y .fst (expX , r)) (inr x)) (transportRefl _ ∙ transportRefl _)) ⟩
        pm f (op-eq y .fst (expX , fst (ϵ (inl (expX , y)) (refl , refl)))) (inr x)
          ≃⟨ {!!} ⟩
        Σ[ n ∈ fst ⦅ E ⦆ ] j n ≡ x
          ≃⟨ invEquiv (Σ-cong-equiv-snd (λ n → Σ-contractFst (isContrSingl' x) ∙ₑ Σ-contractFst (isContrSingl' x))) ⟩
        Σ[ n ∈ fst ⦅ E ⦆ ] (Σ[ (x'' , x''≡x) ∈ (Σ[ x'' ∈ X ] x'' ≡ x) ] (Σ[ (x' , x'≡x'') ∈ (Σ[ x' ∈ X ] x' ≡ x'') ] j n ≡ x'))
          ≃⟨ strictEquiv _ (λ (x' , (n , jn≡x') , x'' , x'≡x'' , x''≡x) → n , (x'' , x''≡x) , (x' , x'≡x'') , jn≡x') ⟩
        Σ[ x' ∈ X ] (Σ[ p ∈ (Σ[ n ∈ fst ⦅ E ⦆ ] j n ≡ x') ] Σ[ x'' ∈ X ] (x' ≡ x'') × (x'' ≡ x))
          ≃⟨ invEquiv (⊎-emptyLeft (λ (_ , _ , _ , _ , lift contrad) → contrad)) ⟩
        (Σ[ (expX' , y') ∈ Exp X × Y ] Σ[ p ∈ (y ≡ y') × (expX ≡ expX') ] Σ[ z ∈ Z ] Σ[ _ ∈ pm P (fst (ϵ (inl (expX' , y')) p)) z ] Lift ⊥) ⊎
        (Σ[ x' ∈ X ] (Σ[ p ∈ (Σ[ n ∈ fst ⦅ E ⦆ ] j n ≡ x') ] Σ[ x'' ∈ X ] (x' ≡ x'') × (x'' ≡ x)))
          ≃⟨ invEquiv Σ⊎≃ ⟩
        Σ[ v ∈ (Exp X × Y) ⊎ X ] (Σ[ p ∈ pm ev expX v ] _) ■

      isFinP : isFinitary P
      isFinP = {!!}
  
-}
-}

