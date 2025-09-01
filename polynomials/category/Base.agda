open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function renaming (_∘_ to _⊚_)

open import Cubical.Functions.FunExtEquiv

open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty
open import Cubical.Data.Sum renaming (elim to ⊎-elim)

open import Cubical.Reflection.StrictEquiv

open import higher-categories.2,1-Cat

open import Lemmas


module polynomials.category.Base where

record Poly {ℓ} (X Y : Type ℓ) : Type (ℓ-suc ℓ) where
  constructor poly

  field
    op : Y → Type ℓ
    pm : {y : Y} → op y → X → Type ℓ

open Poly

PolyΣ : ∀ {ℓ} (X Y : Type ℓ) → Type (ℓ-suc ℓ)
PolyΣ {ℓ} X Y = Σ[ op ∈ (Y → Type ℓ) ] ((y : Y) → op y → X → Type ℓ)

Poly≃PolyΣ :  ∀ {ℓ} {X Y : Type ℓ} → Poly X Y ≃ PolyΣ X Y
Poly≃PolyΣ = strictEquiv (λ (poly op pm) → (op , λ y → pm)) λ (op , pm) → poly op (pm _)

⟦_⟧ : ∀ {ℓ} → {X Y : Type ℓ} → Poly X Y → {ℓ' : Level} → (X → Type ℓ') → (Y → Type (ℓ-max ℓ ℓ'))
⟦_⟧ P f y = Σ[ o ∈ op P y ] ((x : _) (p : pm P o x) → f x)

idPoly : ∀ {ℓ} (X : Type ℓ) → Poly X X
op (idPoly X) = λ _ → Lift Unit
pm (idPoly X) {y} = λ tt* x → y ≡ x

polyComp : ∀ {ℓ} {X Y Z : Type ℓ} → Poly X Y → Poly Y Z → Poly X Z
op (polyComp P Q) = ⟦ Q ⟧ (op P)
pm (polyComp P Q) (o , f) x = Σ[ y ∈ _ ] Σ[ pQ ∈ pm Q o y ] pm P (f y pQ) x
record PolyEq {ℓ : Level} {X Y : Type ℓ} (P Q : Poly X Y) : Type (ℓ-suc ℓ) where
  constructor poly-eq
  field
    opEq : ∀ y → op P y ≃ op Q y
    pmEq : ∀ y (o : op P y) (x : X) → pm P o x ≃ pm Q (opEq y .fst o) x

record PolyEq' {ℓ : Level} {X Y : Type ℓ} (P Q : Poly X Y) : Type (ℓ-suc ℓ) where
  constructor poly-eq'
  field
    opEq' : ∀ y → op Q y ≃ op P y
    pmEq' : ∀ y (o : op Q y) (x : X) → pm P (opEq' y .fst o) x ≃ pm Q o x

open PolyEq public
open PolyEq' public

PolyEq'→PolyEq : {ℓ : Level} {X Y : Type ℓ} {P Q : Poly X Y} → PolyEq' P Q → PolyEq P Q
PolyEq'→PolyEq {P = P} {Q = Q} (poly-eq' op-eq pm-eq) = poly-eq (invEquiv ⊚ op-eq) λ y o x → pathToEquiv
  (cong (λ o → pm P o x) (sym (secEq (op-eq y) o))) ∙ₑ pm-eq y _ x

PolyEq→PolyEq' : {ℓ : Level} {X Y : Type ℓ} {P Q : Poly X Y} → PolyEq P Q → PolyEq' P Q
PolyEq→PolyEq' {P = P} {Q = Q} (poly-eq op-eq pm-eq) = poly-eq' (invEquiv ⊚ op-eq) λ y o x →
  pm-eq y _ x ∙ₑ pathToEquiv (cong (λ o → pm Q o x) (secEq (op-eq y) o))

{-PolyEq'≃PolyEq : {ℓ : Level} {X Y : Type ℓ} {P Q : Poly X Y} → PolyEq' P Q ≃ PolyEq P Q
PolyEq'≃PolyEq = isoToEquiv (iso PolyEq'→PolyEq PolyEq→PolyEq' sec ret) where
  sec : section PolyEq'→PolyEq PolyEq→PolyEq'
  sec (poly-eq op-eq pm-eq) = {!poly!}

  ret : retract PolyEq'→PolyEq PolyEq→PolyEq'
  ret = {!!}
-}
polyEqId : ∀ {ℓ} {X Y : Type ℓ} {P : Poly X Y} → PolyEq P P
PolyEq.opEq polyEqId = λ y → idEquiv _
PolyEq.pmEq polyEqId = λ y o x → idEquiv _

PolyEqComp : {ℓ : Level} {X Y : Type ℓ} {P Q R : Poly X Y} → PolyEq P Q → PolyEq Q R → PolyEq P R
opEq (PolyEqComp p q) y = opEq p y ∙ₑ opEq q y 
pmEq (PolyEqComp p q) y o x = pmEq p y o x ∙ₑ pmEq q y (opEq p y .fst o) x

PolyLeftWhiskering : {ℓ : Level} {X Y Z : Type ℓ} (P : Poly X Y) {Q Q' : Poly Y Z} → PolyEq Q Q' → PolyEq (polyComp P Q) (polyComp P Q')
opEq (PolyLeftWhiskering P p) z = Σ-cong-equiv (opEq p z) λ opQ → equivΠCod λ y → equiv→ (pmEq p z opQ y) (idEquiv _)
pmEq (PolyLeftWhiskering P p) z (opQ , f) x = Σ-cong-equiv-snd (λ y → Σ-cong-equiv (pmEq p z opQ y) λ pmQ →
  pathToEquiv (cong (λ t → pm P (f y t) x) (sym (retEq (pmEq p z opQ y) pmQ))))

PolyRightWhiskering : {ℓ : Level} {X Y Z : Type ℓ} {P P' : Poly X Y} → PolyEq P P' → (Q : Poly Y Z) → PolyEq (polyComp P Q) (polyComp P' Q)
opEq (PolyRightWhiskering p Q) z = Σ-cong-equiv-snd λ opQ → equivΠCod λ y → equiv→ (idEquiv _) (opEq p y)
pmEq (PolyRightWhiskering p Q) z (opQ , f) x = Σ-cong-equiv-snd λ y → Σ-cong-equiv-snd λ pmQ → pmEq p y (f y pmQ) x

polyEqUniv : ∀ {ℓ} {X Y : Type ℓ} {P Q : Poly X Y} → PolyEq P Q → P ≡ Q
polyEqUniv {X = X} {Y} {P} {Q} (poly-eq op-equiv pm-equiv) i = poly (op-eq i) (pm-eq i) where
  op-eq : op P ≡ op Q
  op-eq = funExt (λ y → ua (op-equiv y))

  pm-eq : PathP (λ i → {y : Y} → op-eq i y → X → Type _) (pm P) (pm Q)
  pm-eq = implicitFunExt (ua→ (λ opP → funExt λ x → ua (pm-equiv _ opP x)))

polyEq'Univ : ∀ {ℓ} {X Y : Type ℓ} {P Q : Poly X Y} → PolyEq' P Q → P ≡ Q
polyEq'Univ p = polyEqUniv (PolyEq'→PolyEq p)

{-
polyEqUnivInv : ∀ {ℓ} {X Y : Type ℓ} {P Q : Poly X Y} → P ≡ Q → PolyEq P Q
polyEqUnivInv {X = X} {Y} {P} {Q} p = poly-eq
  (λ y → pathToEquiv (cong op p ≡$ y))
  (lem (cong pm p))  where
  lem : PathP (λ i → {y : Y} → op (p i) y → X → Type _) (pm P) (pm Q) → (y : Y) (opP : op P y) (x : X) → pm P opP x ≃
      pm Q (pathToEquiv ((λ i → op (p i) y)) .fst opP) x

  lem r y opP x = pathToEquiv {!!}
-}

postulate -- To actually construct and prove later
  isEquiv-polyEqUniv : ∀ {ℓ} {X Y : Type ℓ} {P Q : Poly X Y} → isEquiv (polyEqUniv {P = P} {Q = Q})
  polyEqUnivId : ∀ {ℓ} {X Y : Type ℓ} {P : Poly X Y} → polyEqUniv (polyEqId {P = P}) ≡ refl
  polyEqUnivComp : {ℓ : Level} {X Y : Type ℓ} {P Q R : Poly X Y} (p : PolyEq P Q) (q : PolyEq Q R)
    → polyEqUniv (PolyEqComp p q) ≡ polyEqUniv p ∙ polyEqUniv q
  polyEqUnivLeftWhisker : {ℓ : Level} {X Y Z : Type ℓ} (P : Poly X Y) {Q Q' : Poly Y Z} (p : PolyEq Q Q')
    → polyEqUniv (PolyLeftWhiskering P p) ≡ cong (polyComp P) (polyEqUniv p)
  polyEqUnivRightWhisker : {ℓ : Level} {X Y Z : Type ℓ} {P P' : Poly X Y} (p : PolyEq P P') (Q : Poly Y Z)
    → polyEqUniv (PolyRightWhiskering p Q) ≡ cong (λ P → polyComp P Q) (polyEqUniv p)


polyEqUnivEquiv : ∀ {ℓ} {X Y : Type ℓ} {P Q : Poly X Y} → (PolyEq P Q) ≃ (P ≡ Q)
polyEqUnivEquiv = polyEqUniv , isEquiv-polyEqUniv

--polyEq'UnivEquiv : ∀ {ℓ} {X Y : Type ℓ} {P Q : Poly X Y} → (PolyEq' P Q) ≃ (P ≡ Q)
--polyEq'UnivEquiv = {!!} ∙ₑ polyEqUnivEquiv

polyEqUnivComp2 : {ℓ : Level} {X Y : Type ℓ} {P Q R S : Poly X Y} (p : PolyEq P Q) (q : PolyEq Q R) (r : PolyEq R S)
    → polyEqUniv (PolyEqComp p (PolyEqComp q r)) ≡ polyEqUniv p ∙ polyEqUniv q ∙ polyEqUniv r
polyEqUnivComp2 p q r = polyEqUnivComp p (PolyEqComp q r) ∙ cong (polyEqUniv p ∙_) (polyEqUnivComp q r)


polyEqEq : ∀ {ℓ} {X Y : Type ℓ} {P Q : Poly X Y} {p q : PolyEq P Q}
  → (path : opEq p ≡ opEq q)
  → PathP (λ i → (y : Y) (o : op P y) (x : X) → pm P o x ≃ pm Q (path i y .fst o) x) (pmEq p) (pmEq q)
  → p ≡ q
opEq (polyEqEq pathOp pathPm i) = pathOp i
pmEq (polyEqEq pathOp pathPm i) = pathPm i

abstract
  polyEqEq' : ∀ {ℓ} {X Y : Type ℓ} {P Q : Poly X Y} {p q : PolyEq P Q}
    → (eqEqOp : (y : Y) (opP : op P y) → opEq p y .fst opP ≡ opEq q y .fst opP)
    → (eqEqPm : (y : Y) (opP : op P y) (x : X) (pmP : pm P opP x) → PathP (λ i → pm Q (eqEqOp y opP i) x) (pmEq p y opP x .fst pmP) (pmEq q y opP x .fst pmP))
    → p ≡ q
  polyEqEq' {P = P} {Q = Q} {p = p}  eqEqOp eqEqPm = polyEqEq
    (funExt (λ y → equivEq (funExt (eqEqOp y))))
    (funExt₃ λ y opP x → toPathP (equivEq (fromPathP {A = λ i → pm P opP x → pm Q (eqEqOp y opP i) x} {x = fst (pmEq p y opP x)}
      (funExt λ pmP → eqEqPm y opP x pmP))))


open 2,1-Cat

PolynomialCat : (ℓ : Level) → 2,1-Cat (ℓ-suc ℓ) (ℓ-suc ℓ)
ob (PolynomialCat ℓ) = Type ℓ
Hom[_,_] (PolynomialCat ℓ) = Poly
id (PolynomialCat ℓ) = idPoly _
_⋆_ (PolynomialCat ℓ) = polyComp

⋆IdL (PolynomialCat ℓ) {x = X} {y = Y} P = polyEqUniv eq-idl where
  eq-idl : PolyEq (polyComp (idPoly _) P) P
  opEq eq-idl y = strictEquiv (λ (oP , _) → oP) (λ oP → (oP , _))
  pmEq eq-idl y (oP , _) x =
    (Σ[ x' ∈ X ] pm P oP x' × (x' ≡ x))
      ≃⟨ strictEquiv (λ (a , b , c) → (a , c) , b) _ ⟩
    (Σ[ c ∈ (Σ[ x' ∈ X ] x' ≡ x) ] pm P oP (fst c))
      ≃⟨ Σ-contractFst (isContrSingl' x) ⟩
    pm P oP x ■

⋆IdR (PolynomialCat ℓ) {x = X} {y = Y} P = polyEqUniv eq-idr where
  eq-idr : PolyEq (polyComp P (idPoly _)) P
  opEq eq-idr y =
    (Σ[ _ ∈ Lift Unit ] ((y' : Y) → y ≡ y' → op P y'))
      ≃⟨ strictEquiv (λ (_ , f) → f) _ ⟩ -- could use Σ-contractFst but would get ugly computations for pmEq
    ((y' : Y) → y ≡ y' → op P y')
      ≃⟨ invEquiv (J>_ , isEquivJ) ⟩
    op P y ■
  pmEq eq-idr y (_ , opP) x = invEquiv Σ-assoc-≃ ∙ₑ Σ-contractFst (isContrSingl y)


⋆Assoc (PolynomialCat ℓ) {x = X} {Y} {Z} {T} P Q R = polyEqUniv eq-assoc where
  eq-assoc : PolyEq (polyComp (polyComp P Q) R) (polyComp P (polyComp Q R))
  opEq eq-assoc t = strictEquiv (λ (opR , f) → (opR , λ z pmR → f z pmR .fst) , λ y (z , pmR , pmQ) → f z pmR .snd y pmQ) _
  pmEq eq-assoc t (opR , f) x = isoToEquiv (iso fun1 fun2 (λ _ → refl) (λ _ → refl)) where -- For some reason, using strictEquiv here messes up the termination checker..;
    fun1 : pm (polyComp (polyComp P Q) R) (opR , f) x → pm (polyComp P (polyComp Q R)) (opEq eq-assoc t .fst (opR , f)) x
    fun1 (z , pmR , y , pmQ , pmP) = y , (z , pmR , pmQ) , pmP

    fun2 : pm (polyComp P (polyComp Q R)) (opEq eq-assoc t .fst (opR , f)) x → pm (polyComp (polyComp P Q) R) (opR , f) x
    fun2 (y , (z , pmR , pmQ) , pmP) = z , pmR , y , pmQ , pmP


Triangle (PolynomialCat ℓ) {X} {Y} {Z} P Q = ADMITTED where
  {-composition-lemma (sym (polyEqUnivLeftWhisker P _)) ∙
  sym (polyEqUnivComp _ _) ∙
  cong polyEqUniv (polyEqEq' (λ y opP → refl) ADMITTED) ∙ --λ y opP x pmP → ΣPathP ((sym (pmP .snd .snd .snd .fst)) , (ΣPathP (symP (toPathP refl) , ADMITTED)))) ∙
  polyEqUnivRightWhisker _ Q
  where
  composition-lemma : ∀ {ℓ} {A : Type ℓ} {x y z : A} {p : x ≡ y} {q q' : y ≡ z} → q ≡ q'
    → p ∙ q ≡ p ∙ q'
  composition-lemma {p = p} b i = p ∙ b i
  -}
  postulate
    ADMITTED : _

Pentagon (PolynomialCat ℓ) P Q R S = ADMITTED where
  {-composition-lemma (sym (polyEqUnivRightWhisker _ _)) (sym (polyEqUnivLeftWhisker P _)) ∙
  sym (polyEqUnivComp2 _ _ _) ∙
  cong polyEqUniv (polyEqEq' (λ y opP → refl) ADMITTED) ∙ --λ y opP x pmP → ΣPathP (refl , ΣPathP (refl , {!!}))) ∙
  polyEqUnivComp _ _
  where
  composition-lemma : ∀ {ℓ} {A : Type ℓ} {x y z t : A} {p p' : x ≡ y} {q : y ≡ z} {r r' : z ≡ t} → p ≡ p' → r ≡ r'
    → p ∙ q ∙ r ≡ p' ∙ q ∙ r'
  composition-lemma {q = q} a b i = a i ∙ q ∙ b i
-}
  postulate
    ADMITTED : _

