{-# OPTIONS --cubical #-}

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Isomorphism


open import Cubical.Functions.FunExtEquiv


open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Displayed.Base
--open import Cubical.Displayed.Auto hiding (id)

open import Cubical.Reflection.StrictEquiv

open import Lemmas


module polynomials.Bicategory where

record Poly {ℓ} (X Y : Type ℓ) : Type (ℓ-suc ℓ) where
  constructor poly

  field
    op : Y → Type ℓ
    pm : {y : Y} → op y → X → Type ℓ
    grpd-op : (y : Y) → isGroupoid (op y)
    grpd-pm : {y : Y} (o : op y) → (x : X) → isGroupoid (pm o x)

isGroupoidPoly : ∀ {ℓ} {X Y : Type ℓ} → isGroupoid (Poly X Y)
isGroupoidPoly {ℓ} {X} {Y} = isOfHLevelRespectEquiv 3 (invEquiv lem) (isGroupoidΣ (isGroupoidΠ (λ y → {!isOfHLevel!})) {!!}) where
  lem : Poly X Y ≃ (Σ[ OP ∈ (Y → hGroupoid ℓ) ] ({y : Y} → fst (OP y) → X → hGroupoid ℓ))
  lem = strictEquiv
    _
    λ (OP , PM) → poly (λ y → fst (OP y)) (λ o x → fst (PM o x)) (λ y → snd (OP y)) λ o x → snd (PM o x)

open Poly public

⟦_⟧ : ∀ {ℓ} → {X Y : Type ℓ} → Poly X Y → {ℓ' : Level} → (X → Type ℓ') → (Y → Type (ℓ-max ℓ ℓ'))
⟦_⟧ P f y = Σ[ o ∈ op P y ] ((x : _) (p : pm P o x) → f x)

record PolyEq {ℓ : Level} {X Y : Type ℓ} (P Q : Poly X Y) : Type (ℓ-suc ℓ) where
  field
    opEq : ∀ y → op P y ≃ op Q y
    pmEq : ∀ y (o : op P y) (x : X) → pm P o x ≃ pm Q (opEq y .fst o) x

open PolyEq public

polyEqId : ∀ {ℓ} {X Y : Type ℓ} {P : Poly X Y} → PolyEq P P
PolyEq.opEq polyEqId = λ y → idEquiv _
PolyEq.pmEq polyEqId = λ y o x → idEquiv _

open import Cubical.Displayed.Record

{-polyUA : ∀ {ℓ} {X Y : Type ℓ} → UARel (Poly X Y) (ℓ-suc ℓ)
polyUA {ℓ} {X = X} {Y = Y} = make-𝒮 {_≅_ = PolyEq} (λ P → polyEqId) contr where
  lemma1 : (P : Poly X Y) → (Σ[ Q ∈ Poly X Y ] PolyEq P Q) ≃ _
  lemma1 P =
    Σ[ Q ∈ Poly X Y ] PolyEq P Q
      ≃⟨ strictEquiv (λ (Q , eq) → (op Q , opEq eq) , ((λ y → pm Q) , pmEq eq) , grpd-op Q , λ y → grpd-pm Q) _ ⟩
    (
    Σ[ A ∈ Σ[ opQ ∈ (Y → Type ℓ) ] (∀ y → op P y ≃ opQ y) ]
    Σ[ B ∈ Σ[ pmQ ∈ ((y : Y) → fst A y → X → Type ℓ) ] (∀ y (o : op P y) (x : X) → pm P o x ≃ pmQ y (snd A y .fst o) x) ]
    ((y : Y) → isGroupoid (fst A y)) ×
    ((y : Y) (o : fst A y) → (x : X) → isGroupoid (fst B y o x))
    ) ■

  contr : (P : _) → isContr (Σ[ Q ∈ _ ] PolyEq P Q)
  contr P = subst isContr (sym (ua (lemma1 P))) (isContrΣ
    (isOfHLevelRespectEquiv 0 (Σ-cong-equiv-snd (λ opQ → typeFamilyPath)) (isContrSingl (op P))) (λ A → isContrΣ
    (isOfHLevelRespectEquiv 0 (Σ-cong-equiv-snd λ pmQ → invEquiv funExt₃Equiv ∙ₑ equivΠCod (λ y → equivΠCod (λ o → equivΠCod (λ x → univalence)))) {!!}) λ B →
    inhProp→isContr
      ((λ y → isOfHLevelRespectEquiv 3 (snd A y) (grpd-op P y)) ,
      λ y o x → isOfHLevelRespectEquiv 3 (snd B y (invEq (snd A y) o) x ∙ₑ pathToEquiv (cong (λ o → fst B y o x) (secEq (snd A y) o))) (grpd-pm P (invEq (snd A y) o) x))
      (isProp× (isPropΠ λ y → isPropIsGroupoid)
               (isPropΠ3 (λ y o x → isPropIsGroupoid)))))
-}

postulate
  poly-ua : ∀ {ℓ : Level} {X Y : Type ℓ} {P Q : Poly X Y} → PolyEq P Q → P ≡ Q





module PolynomialCat (ℓ : Level) where
  ob : Type (ℓ-suc ℓ)
  ob = Σ (Type ℓ) isGroupoid

  hom : ob → ob → Type (ℓ-suc ℓ)
  hom (X , _) (Y , _) = Poly X Y

  id : (X : ob) → hom X X
  op (id (X , grpd)) = λ x → Lift Unit
  pm (id (X , grpd)) {y} = λ tt* x → x ≡ y
  grpd-op (id (X , grpd)) y = isSet→isGroupoid (isProp→isSet λ _ _ → refl)
  grpd-pm (id (X , grpd)) _ x = isSet→isGroupoid (grpd _ _)

  _∘_ : {X Y Z : ob} → hom Y Z → hom X Y → hom X Z
  op (P ∘ Q) = ⟦ P ⟧ (op Q)
  pm (P ∘ Q) (o , f) x = Σ[ y ∈ _ ] Σ[ pP ∈ pm P o y ] pm Q (f y pP) x
  grpd-op (P ∘ Q) z = isGroupoidΣ (grpd-op P z) (λ o → isGroupoidΠ2 λ y p → grpd-op Q y)
  grpd-pm (_∘_ {X = X} {Y = Y} {Z = Z} P Q) o x = isGroupoidΣ (snd Y)
    λ y → isGroupoidΣ (grpd-pm P _ _) λ p → grpd-pm Q _ _


  lid : {X Y : ob} (P : hom X Y) → _∘_ {X} {Y} {Y} (id Y) P ≡ P
  lid {X , gX} {Y , gY} P = poly-ua eq where
    eq : PolyEq (_∘_ {X = X , gX} {Y = Y , gY} {Z = Y , gY} (id (Y , gY)) P) P
    opEq eq y = strictEquiv _ (λ o → tt* , o) ∙ₑ isoToEquiv (lem y) where
      lem : (y : Y) → Iso ((x : Y) → x ≡ y → op P x) (op P y)
      Iso.fun (lem y) f = f y refl
      Iso.inv (lem y) o x p = subst (op P) (sym p) o
      Iso.rightInv (lem y) o = transportRefl o
      Iso.leftInv (lem y) f = funExt₂ λ x p → fromPathP {A = λ i → op P (p (~ i))} λ i → f (p (~ i)) λ j → p (~ i ∨ j)
    pmEq eq y (tt* , o) x =
      Σ[ y' ∈ Y ] Σ[ pP ∈ y' ≡ y ] pm P (o y' pP) x
        ≃⟨ strictEquiv (λ (a , b , c) → ((a , b) , c)) _ ⟩
      Σ[ α ∈ (Σ[ y' ∈ Y ] y' ≡ y) ] pm P (o (fst α) (snd α)) x
        ≃⟨ Σ-contractFst (isContrSingl' y) ⟩
      pm P (o y refl) x ■

  rid : {X Y : ob} (P : hom X Y) → _∘_ {X} {X} {Y} P (id X) ≡ P
  rid {X , gX} {Y , gY} P = poly-ua eq where
    eq : PolyEq (_∘_ {X = X , gX} {Y = X , gX} {Z = Y , gY} P (id (X , gX))) P
    opEq eq y = strictEquiv (λ (o , _) → o) λ o → (o , λ _ _ → tt*)
    pmEq eq y (o , _) x =
      Σ[ x' ∈ X ] Σ[ pP ∈ pm P o x' ] x ≡ x'
        ≃⟨ strictEquiv (λ (a , b , c) → ((a , c) , b)) _ ⟩
      Σ[ α ∈ (Σ[ x' ∈ X ] x ≡ x') ] pm P o (fst α)
        ≃⟨ Σ-contractFst (isContrSingl x) ⟩
      pm P o x ■

  

  assc : {X Y Z T : ob} {P : hom Z T} {Q : hom Y Z} {R : hom X Y} → _∘_ {X} {Y} {T} (_∘_ {Y} {Z} {T} P Q) R ≡ _∘_ {X} {Z} {T} P (_∘_ {X} {Y} {Z} Q R)
  assc {X , gX} {Y , gY} {Z , gZ} {T , gT} {P} {Q} {R} = poly-ua eq where
    eq : PolyEq _ _
    opEq eq t = strictEquiv
      (λ ((a , b) , c) → a , λ z pz → b z pz , λ y py → c y (z , pz , py))
      _
    pmEq eq y o x = strictEquiv
      (λ (y , (z , (pz , py)) , px) → z , pz , y , py , px)
      _

  --grpd : (X Y : ob) → isGroupoid (hom X Y)
  --grpd (X , _) (Y , _) = {!!} where
  --  lem : Poly X Y ≃ {!!}
  --  lem = {!!}
