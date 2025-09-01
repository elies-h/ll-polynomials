open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function renaming (_∘_ to _⊚_)
open import Cubical.Foundations.Equiv.Fiberwise -- for recognizeId
open import Cubical.Foundations.Path

open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty
open import Cubical.Data.Sum renaming (elim to ⊎-elim)

open import Cubical.Reflection.StrictEquiv

open import higher-categories.2,1-Cat
open import polynomials.category.Base

open import Lemmas renaming (isUnivalent to isUnivRel ; isPropIsUnivalent to isPropIsUnivRel)

open 2,1-Cat
open Poly
open isBiInv

module polynomials.category.Univalence where

private
  variable ℓ ℓ' : Level

{-isEquiv-poly : {X Y : Type ℓ} (P : Poly X Y) → Type ℓ
isEquiv-poly {X = X} {Y} P =
  Σ[ opContr ∈ ((y : Y) → isContr (op P y)) ]
  {!!}-}

lemma : {X Y : Type ℓ} (P : Poly X Y) → isBiInv (PolynomialCat _) P ≃ _
lemma {ℓ = ℓ} {X = X} {Y = Y} P =
  _
    ≃⟨ isBiInvCharac (PolynomialCat _) P ⟩
  _
    ≃⟨ ≃-×
      (Σ-cong-equiv-snd (λ Q → invEquiv polyEqUnivEquiv ∙ₑ strictEquiv (λ (poly-eq opEq pmEq) → (opEq , pmEq)) λ (opEq , pmEq) → poly-eq opEq pmEq))
      (Σ-cong-equiv-snd (λ Q → invEquiv polyEqUnivEquiv ∙ₑ strictEquiv (λ (poly-eq opEq pmEq) → (opEq , pmEq)) λ (opEq , pmEq) → poly-eq opEq pmEq)) ⟩
  (Σ[ Q ∈ Poly Y X ]
    ((x : X) → (Σ[ o ∈ op Q x ] ((y : Y) → pm Q o y → op P y)) ≃ Lift Unit) ×
    ((x : X) (o : Σ[ opQ ∈ op Q x ] ((y : Y) → pm Q opQ y → op P y)) (x' : X)
      → (Σ[ y ∈ Y ] Σ[ pQ ∈ pm Q (fst o) y ] pm P (snd o y pQ) x') ≃ (x ≡ x'))) ×
  (Σ[ Q ∈ Poly Y X ]
    ((y : Y) → (Σ[ o ∈ op P y ] ((x : X) → pm P o x → op Q x)) ≃ Lift Unit) ×
    ((y : Y) (o : Σ[ opP ∈ op P y ] ((x : X) → pm P opP x → op Q x)) (y' : Y) →
      (Σ[ x ∈ X ] (Σ[ pP ∈ pm P (fst o) x ] pm Q (snd o x pP) y')) ≃ (y ≡ y'))) ■ where

  lemma1 : (Q : Poly Y X) → 
      (((x : X) → (Σ[ o ∈ op Q x ] ((y : Y) → pm Q o y → op P y)) ≃ Lift {j = ℓ} Unit) ×
      ((x : X) (o : Σ[ opQ ∈ op Q x ] ((y : Y) → pm Q opQ y → op P y)) (x' : X)
        → (Σ[ y ∈ Y ] Σ[ pQ ∈ pm Q (fst o) y ] pm P (snd o y pQ) x') ≃ (x ≡ x')))
    ≃ ((x : X) → Σ[ eq ∈ ((Σ[ o ∈ op Q x ] ((y : Y) → pm Q o y → op P y)) ≃ Lift Unit) ]
          ((_ : Lift Unit) (x' : X) → (Σ[ y ∈ Y ] Σ[ pQ ∈ pm Q (invEq eq tt* .fst) y ] pm P (invEq eq tt* .snd y pQ) x') ≃ (x ≡ x')))

  lemma1 Q = invEquiv Σ-Π-≃ ∙ₑ equivΠCod (λ x → Σ-cong-equiv-snd (λ eq → equivΠ eq λ o → equivΠCod
    (λ x' → equivComp (Σ-cong-equiv-snd λ y → pathToEquiv (Σ-cong'
      (cong (λ r → pm Q (fst r) y) (sym (retEq eq o)))
      λ i → λ pQ → pm P (snd (retEq eq o (~ i)) y pQ) x')) -- Kind of ugly but it works. cong doesn't infer everything by itself if used here.
     (idEquiv _))))

module UnfoldingBiinv {X Y : Type ℓ} (P : Poly X Y) (biinv : isBiInv (PolynomialCat _) P) where
  f : X → Y
  f x = invEq (lemma P .fst biinv .fst .snd .snd x (invEq eq tt*) x) refl .fst where
    eq = lemma P .fst biinv .fst .snd .fst x

  A = isBiInv→iso (PolynomialCat _) biinv

  Q : Poly Y X
  Q = A .fst

  rightInv : ((x : X) → (Σ[ o ∈ op Q x ] ((y : Y) → pm Q o y → op P y)) ≃ Lift Unit) ×
    ((x : X) (o : Σ[ opQ ∈ op Q x ] ((y : Y) → pm Q opQ y → op P y)) (x' : X)
      → (Σ[ y ∈ Y ] Σ[ pQ ∈ pm Q (fst o) y ] pm P (snd o y pQ) x') ≃ (x ≡ x'))

  leftInv : ((y : Y) → (Σ[ o ∈ op P y ] ((x : X) → pm P o x → op Q x)) ≃ Lift Unit) ×
    ((y : Y) (o : Σ[ opP ∈ op P y ] ((x : X) → pm P opP x → op Q x)) (y' : Y)
      → (Σ[ x ∈ X ] Σ[ pP ∈ pm P (fst o) x ] pm Q (snd o x pP) y') ≃ (y ≡ y'))

  rightInv = eq .opEq , eq .pmEq where
    eq = invEq polyEqUnivEquiv (A .snd .fst)
  leftInv = eq .opEq , eq .pmEq where
    eq = invEq polyEqUnivEquiv (A .snd .snd)

  X→opQ : (x : X) → Σ[ o ∈ op Q x ] ((y : Y) → pm Q o y → op P y)
  X→opQ x = invEq (rightInv .fst x) tt*

  Y→opP : (y : Y) → Σ[ o ∈ op P y ] ((x : X) → pm P o x → op Q x)
  Y→opP y = invEq (leftInv .fst y) tt*

  contrΣ→contrFst : ∀ {ℓ ℓ'} {A : Type ℓ} (B : A → Type ℓ') → isContr (Σ A B) → ((a : A) → B a) → isContr A
  fst (contrΣ→contrFst B contr section) = contr .fst .fst
  snd (contrΣ→contrFst B contr section) a = cong fst (contr .snd (a , section a))

  contr-opQ : (x : X) → isContr (op Q x)
  contr-opQ x = contrΣ→contrFst (λ o → (y : Y) → pm Q o y → op P y)
    (isOfHLevelRespectEquiv 0 (invEquiv (rightInv .fst x)) isContrUnit*)
    λ _ y _ → Y→opP y .fst

  contr-opP : (y : Y) → isContr (op P y)
  contr-opP y = contrΣ→contrFst (λ o → (x : X) → pm P o x → op Q x)
    (isOfHLevelRespectEquiv 0 (invEquiv (leftInv .fst y)) isContrUnit*)
    λ _ x _ → X→opQ x .fst

  R : X → Y → Type ℓ
  R x y = pm Q (contr-opQ x .fst) y

  R' : X → Y → Type ℓ
  R' x y = pm P (contr-opP y .fst) x

  --  ((x : X) (o : Σ[ opQ ∈ op Q x ] ((y : Y) → pm Q opQ y → op P y)) (x' : X)
  --    → (Σ[ y ∈ Y ] Σ[ pQ ∈ pm Q (fst o) y ] pm P (snd o y pQ) x') ≃ (x ≡ x'))

  lemma1 : (x : X) (x' : X) → (Σ[ y ∈ Y ] (R x y) × (R' x' y)) ≃ (x ≡ x')
  lemma1 x x' = rightInv .snd x ((contr-opQ x .fst) , (λ y _ → contr-opP y .fst)) x'

  lemma2 : (y : Y) (y' : Y) → (Σ[ x ∈ X ] (R' x y) × (R x y')) ≃ (y ≡ y')
  lemma2 y y' = leftInv .snd y ((contr-opP y .fst) , (λ x _ → contr-opQ x .fst)) y'

  lemma3 : (x : X) → isContr (Σ[ y ∈ Y ] Σ[ x' ∈ X ] (R x y) × (R' x' y))
  lemma3 x = isOfHLevelRespectEquiv 0 eq (isContrSingl x) where
    eq : (Σ[ x' ∈ X ] x ≡ x') ≃ (Σ[ y ∈ Y ] Σ[ x' ∈ X ] (R x y) × (R' x' y))
    eq = Σ-cong-equiv-snd (λ x' → invEquiv (lemma1 x x')) ∙ₑ strictEquiv (λ (x' , y , r , r') → (y , x' , r , r')) _

  lemma3' : (x' : X) → isContr(Σ[ y ∈ Y ] Σ[ x ∈ X ] (R x y) × (R' x' y))
  lemma3' x' = isOfHLevelRespectEquiv 0 eq (isContrSingl' x') where
    eq : (Σ[ x ∈ X ] x ≡ x') ≃ (Σ[ y ∈ Y ] Σ[ x ∈ X ] (R x y) × (R' x' y))
    eq = Σ-cong-equiv-snd (λ x → invEquiv (lemma1 x x')) ∙ₑ strictEquiv (λ (x , y , r , r') → (y , x , r , r')) _

  lemma4 : (y : Y) → isContr (Σ[ x ∈ X ] Σ[ y' ∈ Y ] (R' x y) × (R x y'))
  lemma4 y = isOfHLevelRespectEquiv 0 eq (isContrSingl y) where
    eq : (Σ[ y' ∈ Y ] y ≡ y') ≃ (Σ[ x ∈ X ] Σ[ y' ∈ Y ] (R' x y) × (R x y'))
    eq = Σ-cong-equiv-snd (λ y' → invEquiv (lemma2 y y')) ∙ₑ strictEquiv (λ (y' , x , r' , r) → (x , y' , r' , r)) _

  lemma4' : (y' : Y) → isContr (Σ[ x ∈ X ] Σ[ y ∈ Y ] (R' x y) × (R x y'))
  lemma4' y' = isOfHLevelRespectEquiv 0 eq (isContrSingl' y') where
    eq : (Σ[ y ∈ Y ] y ≡ y') ≃ (Σ[ x ∈ X ] Σ[ y ∈ Y ] (R' x y) × (R x y'))
    eq = Σ-cong-equiv-snd (λ y → invEquiv (lemma2 y y')) ∙ₑ strictEquiv (λ (y , x , r' , r) → (x , y , r' , r)) _

  lemma5 : (x : X) → isContr (Σ[ y ∈ Y ] R x y)
  lemma5 x = contrΣ→contrFst (uncurry λ y r → Σ[ x' ∈ X ] R' x' y)
    (isOfHLevelRespectEquiv 0 (strictEquiv (λ (y , x' , r , r') → ((y , r) , x' , r')) _) (lemma3 x))
    (uncurry (λ y r → lemma4 y .fst .fst , lemma4 y .fst .snd .snd .fst))

  lemma5' : (x : X) → isContr (Σ[ y' ∈ Y ] R' x y')
  lemma5' x = contrΣ→contrFst (uncurry λ y' r' → Σ[ x ∈ X ] R x y')
    (isOfHLevelRespectEquiv 0 (strictEquiv (λ (y' , x , r , r') → ((y' , r') , x , r)) _) (lemma3' x))
    (uncurry λ y' r' → lemma4' y' .fst .fst , lemma4' y' .fst .snd .snd .snd)

  lemma6 : (y : Y) → isContr (Σ[ x ∈ X ] R' x y)
  lemma6 y = contrΣ→contrFst (uncurry λ x r' → Σ[ y' ∈ Y ] R x y')
    (isOfHLevelRespectEquiv 0 (strictEquiv (λ (x , y , r' , r) → ((x , r') , y , r)) _) (lemma4 y))
    (uncurry λ x r' → lemma3 x .fst .fst , lemma3 x .fst .snd .snd .fst)

  -- lemma6' could (and maybe should) be done similarly

  lemma7 : isUnivRel R'
  lemma7 = lemma5' , lemma6

{-
Objectif abstrait :
  Soient X et Y des types, R et R' : X → Y → Type des relations, telles qu'on ait :
  ax1 : (x x' : X) → (Σ[ y ∈ Y ] (R x y) × (R' x' y)) ≃ (x ≡ x')
  ax2 : (y y' : Y) → (Σ[ x ∈ X ] (R' x y) × (R x y')) ≃ (y ≡ y')

  On sait déduire que R définit une fonction X → Y et R' définit une fonction Y → X.
  On veut montrer que R = R', ainsi, on saura que ces deux fonctions forment une équivalence.

  Idée : plus haut on a sommé sur la deuxième variable dans ax1 et ax2 pour obtenir des résultats.
    On peut probablement en obtenir plus en faisant des raisonnements analogues mais en
      sommant la première variable, ce qui pourrait peut-être permettre de conclure.

  Finalement accompli : lemmaₙ -> lemmaₙ'
-}

isPolynomialEquiv : ∀ {ℓ} {X Y : Type ℓ} (P : Poly X Y) → Type ℓ
isPolynomialEquiv {X = X} {Y = Y} P = Σ[ o ∈ ((y : Y) → isContr (op P y)) ] isUnivRel (λ x y → pm P (o y .fst) x)

isPropIsPolynomialEquiv : ∀ {ℓ} {X Y : Type ℓ} (P : Poly X Y) → isProp (isPolynomialEquiv P)
isPropIsPolynomialEquiv P = isPropΣ (isPropΠ λ y → isPropIsContr) λ _ → isPropIsUnivRel

isBiInv→isPolynomialEquiv : ∀ {ℓ} {X Y : Type ℓ} (P : Poly X Y) → isBiInv (PolynomialCat ℓ) P → isPolynomialEquiv P
isBiInv→isPolynomialEquiv P biinv = UnfoldingBiinv.contr-opP P biinv , UnfoldingBiinv.lemma7 P biinv

isPolynomialEquiv→isBiInv : ∀ {ℓ} {X Y : Type ℓ} (P : Poly X Y) → isPolynomialEquiv P → isBiInv (PolynomialCat ℓ) P
isPolynomialEquiv→isBiInv {ℓ} {X} {Y} P (contr-op , univ-rel) = isbiinv Q Q (polyEqUniv rightInv) (polyEqUniv leftInv) where
  R : X → Y → Type ℓ
  R x y = pm P (contr-op y .fst) x

  Q : Poly Y X
  op Q x = Lift Unit
  pm Q {x} tt* y = R x y

  rightInv : PolyEq (polyComp P Q) (idPoly X)
  opEq rightInv x = isContr→Equiv (isContrΣ isContrUnit* (λ tt* → isContrΠ λ y → isContrΠ λ pmQ → contr-op y)) isContrUnit*
  pmEq rightInv x (tt* , o) x' =
    (Σ[ y ∈ Y ] Σ[ pQ ∈ R x y ] pm P (o y pQ) x' )
      ≃⟨ invEquiv Σ-assoc-≃ ∙ₑ Σ-contractFst (univ-rel .fst x) ⟩
    pm P (o y₀ r) x'
      ≃⟨ invEquiv (recognizeId (pm P (o y₀ r)) (subst (λ t → pm P t x) (contr-op y₀ .snd _) r) lem x') ⟩
    (x ≡ x') ■ where

    y₀ : Y
    y₀ = fst (univ-rel .fst x .fst)
    r : R x y₀
    r = snd (univ-rel .fst x .fst)

    lem : isContr (Σ X (pm P (o y₀ r)))
    lem = subst (λ t → isContr (Σ X (pm P t))) (contr-op y₀ .snd (o y₀ r)) (univ-rel .snd y₀)

  leftInv : PolyEq (polyComp Q P) (idPoly Y)
  opEq leftInv y = isContr→Equiv (isContrΣ (contr-op y) (λ o → isContrΠ λ x → isContrΠ λ pmP → isContrUnit*)) isContrUnit*
  pmEq leftInv y (opP , oQ) y' =
    (Σ[ x ∈ X ] Σ[ p ∈ pm P opP x ] pm P (contr-op y' .fst) x)
      ≃⟨ invEquiv Σ-assoc-≃ ∙ₑ Σ-contractFst (subst (λ t → isContr (Σ-syntax X (λ x → pm P t x))) (contr-op y .snd opP) (univ-rel .snd y)) ⟩
    pm P (contr-op y' .fst) (transport refl x₀)
      ≃⟨ pathToEquiv (cong (pm P (contr-op y' .fst)) (transportRefl x₀)) ⟩
    pm P (contr-op y' .fst) x₀
      ≃⟨ invEquiv (recognizeId (λ y' → R x₀ y') r (univ-rel .fst x₀) y') ⟩
    y ≡ y' ■ where

    x₀ : X
    x₀ = fst (univ-rel .snd y .fst)
    r : R x₀ y
    r = univ-rel .snd y .fst .snd

isBiInv≃isPolynomialEquiv : ∀ {ℓ} {X Y : Type ℓ} (P : Poly X Y) → isBiInv (PolynomialCat ℓ) P ≃ isPolynomialEquiv P
isBiInv≃isPolynomialEquiv P = propBiimpl→Equiv
  (isPropIsBiInv (PolynomialCat _) P)
  (isPropIsPolynomialEquiv P)
  (isBiInv→isPolynomialEquiv P)
  (isPolynomialEquiv→isBiInv P)


polynomialEquivFinal : ∀ {ℓ} (X Y : Type ℓ) → BiInv (PolynomialCat _) X Y ≃ (X ≃ Y)
polynomialEquivFinal {ℓ} X Y =
  (Σ[ P ∈ Poly X Y ] isBiInv (PolynomialCat _) P)
    ≃⟨ Σ-cong-equiv-snd isBiInv≃isPolynomialEquiv ⟩
  (Σ[ P ∈ Poly X Y ] isPolynomialEquiv P)
    ≃⟨ invEquiv Σ-assoc-≃ ∙ₑ Σ-cong-equiv-fst (isoToEquiv lem) ⟩
  (univalentRel X Y)
    ≃⟨ univalentRel≃equiv ⟩
  X ≃ Y ■ where

  lem : Iso (Σ (Poly X Y) (λ z → (y : Y) → isContr (op z y))) (X → Y → Type ℓ)
  Iso.fun lem (P , contr-op) x y = pm P (contr-op y .fst) x
  Iso.inv lem R = poly (λ y → Lift Unit) (λ {y} tt* x → R x y) , λ y → isContrUnit*
  Iso.rightInv lem R = refl
  Iso.leftInv lem (P , contr-op) = Σ≡Prop (λ P → isPropΠ λ y → isPropIsContr)
    (polyEqUniv (poly-eq (λ y → invEquiv (isContr→≃Unit* (contr-op y))) λ y tt* x → idEquiv _))

polynomialEquivUnivalence : ∀ {ℓ} (X Y : Type ℓ) → BiInv (PolynomialCat _) X Y ≃ (X ≡ Y)
polynomialEquivUnivalence X Y = polynomialEquivFinal X Y ∙ₑ invEquiv univalence

isUnivalentPolynomialCat : (ℓ : Level) → isUnivalent (PolynomialCat ℓ)
isUnivalentPolynomialCat ℓ X Y = subst isEquiv (sym (lem X Y)) (invEquiv (polynomialEquivUnivalence X Y) .snd) where
  lem : (X Y : Type ℓ) → Cat-pathToBiInv (PolynomialCat ℓ) {x = X} {y = Y} ≡ invEq (polynomialEquivUnivalence X Y)
  lem X Y = funExt (J (λ Y p → Cat-pathToBiInv (PolynomialCat ℓ) {x = X} {y = Y} p ≡ invEq (polynomialEquivUnivalence X Y) p)
    (Σ≡Prop (isPropIsBiInv (PolynomialCat _)) (polyEqUniv
      (poly-eq (λ x → idEquiv _)
      (λ x tt* x' → isoToEquiv symIso ∙ₑ pathToEquiv (cong (transport refl x' ≡_) (transportRefl x)))
    ))))
