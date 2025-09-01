open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Function renaming (_∘_ to _⊚_)

open import Cubical.Functions.FunExtEquiv

open import Cubical.Data.Sigma
open import Cubical.Data.Bool renaming (elim to Bool-elim)
open import Cubical.Data.Unit
open import Cubical.Data.Empty
open import Cubical.Data.Sum renaming (elim to ⊎-elim)
open import Cubical.HITs.S1 renaming (rec to S¹-rec ; elim to S¹-elim)
open import Cubical.HITs.Join

open import Cubical.Reflection.StrictEquiv

open import higher-categories.2,1-Cat

open import Lemmas
open import polynomials.category.Base
open Poly

module polynomials.category.Mystery where

postulate
  compPathP'-refl-refl : ∀ {ℓ ℓ'} (A : Type ℓ) {B : Type ℓ'} (x : A) {x' : B} → compPathP' {x = x} {B = λ _ → B} {x' = x'} {p = refl} {q = refl} refl refl ≡ refl ∙ refl

compPathP'-const : ∀ {ℓ ℓ'} (A : Type ℓ) {B : Type ℓ'} (x y : A)
  (p : x ≡ y) (z : A) (q : y ≡ z)  {x' y' z' : B} 
  (P : x' ≡ y') (Q : y' ≡ z')
     → compPathP' {B = λ _ → B} {p = p} {q = q} P Q ≡ P ∙ Q
compPathP'-const A {B} x y = J
  (λ y p → (z : A) → (q : y ≡ z) {x' y' z' : B} (P : x' ≡ y') (Q : y' ≡ z')
     → compPathP' {p = p} {q = q} P Q ≡ P ∙ Q)
  (λ z → J
     (λ z q → {x' y' z' : B}  (P : x' ≡ y') (Q : y' ≡ z') → compPathP' {B = λ _ → B} {p = refl} {q = q} P Q ≡ P ∙ Q)
     (J (λ y' P → (Q : _ ≡ _) → compPathP' {x = x} {B = λ _ → B} {p = refl} {q = refl} P Q ≡ P ∙ Q)
     (J (λ z' Q →  compPathP' {x = x} {B = λ _ → B} {p = refl} {q = refl} refl Q ≡ refl ∙ Q)
       (compPathP'-refl-refl A x))))

data Bℤ₂ : Type where
  pt : Bℤ₂
  l : pt ≡ pt
  invo : l ∙ l ≡ refl
  grpd : (x y : Bℤ₂) (p q : x ≡ y) (r s : p ≡ q) → r ≡ s

module _
  {ℓ} (P : Bℤ₂ → Type ℓ)
  (P-grpd : (x : Bℤ₂) → isGroupoid (P x))
  (P-pt : P pt)
  (P-l : PathP (λ i → P (l i)) P-pt P-pt)
  (P-invo : SquareP (λ i j → P (invo i j)) (compPathP' {B = P} P-l P-l) refl refl refl) where
  Bℤ₂-elim : (x : Bℤ₂) → P x
  Bℤ₂-elim pt = P-pt
  Bℤ₂-elim (l i) = P-l i
  Bℤ₂-elim (invo i j) = P-invo i j
  Bℤ₂-elim (grpd x y p q r s i j k ) = isOfHLevel→isOfHLevelDep 3 P-grpd
    (Bℤ₂-elim x) (Bℤ₂-elim y)
    (λ i → Bℤ₂-elim (p i)) (λ i → Bℤ₂-elim (q i))
    (λ i j → Bℤ₂-elim (r i j)) (λ i j → Bℤ₂-elim (s i j)) (grpd x y p q r s) i j k

module _
  {ℓ} (P : Bℤ₂ → Type ℓ)
  (P-set : (x : Bℤ₂) → isSet (P x))
  (P-pt : P pt)
  (P-l : PathP (λ i → P (l i)) P-pt P-pt) where
  Bℤ₂-elim-set : (x : Bℤ₂) → P x
  Bℤ₂-elim-set = Bℤ₂-elim P (λ x → isSet→isGroupoid (P-set x)) P-pt P-l (isOfHLevel→isOfHLevelDep 2 P-set _ _ _ _ _)
module _
  {ℓ} (P : Bℤ₂ → Type ℓ)
  (P-prop : (x : Bℤ₂) → isProp (P x))
  (P-pt : P pt) where
  Bℤ₂-elim-prop : (x : Bℤ₂) → P x
  Bℤ₂-elim-prop = Bℤ₂-elim-set P (λ x → isProp→isSet (P-prop x)) P-pt (isOfHLevel→isOfHLevelDep 1 P-prop _ _ _)

module _
  {ℓ} {A : Type ℓ}
  (A-grpd : isGroupoid A) (A-pt : A) (A-l : A-pt ≡ A-pt) (A-invo : A-l ∙ A-l ≡ refl) where
  Bℤ₂-rec : Bℤ₂ → A
  Bℤ₂-rec pt = A-pt
  Bℤ₂-rec (l i) = A-l i
  Bℤ₂-rec (invo i j) = lem i j where
    lem :  SquareP (λ i j → A) (compPathP' {B = λ _ → A} {p = l} {q = l} A-l A-l) refl refl refl
    lem = compPathP'-const Bℤ₂ pt pt l pt l A-l A-l ∙ A-invo
  Bℤ₂-rec (grpd x y p q r s i j k) = A-grpd (Bℤ₂-rec x) (Bℤ₂-rec y) (cong Bℤ₂-rec p) (cong Bℤ₂-rec q) (cong (cong Bℤ₂-rec) r) (cong (cong Bℤ₂-rec) s) i j k

π : S¹ → Bℤ₂
π base = pt
π (loop i) = l i 

H-hSet : Bℤ₂ → hSet ℓ-zero
H-hSet = Bℤ₂-rec isGroupoidHSet
  (Bool , isSetBool)
  (Σ≡Prop (λ _ → isPropIsSet) (ua notEquiv))
  (cong-Σ≡Prop
    (λ _ → isPropIsSet)
    (sym (sym uaIdEquiv
      ∙ cong ua (equivEq (funExt (Bool-elim refl refl)))
      ∙  uaCompEquiv notEquiv notEquiv)))

H : Bℤ₂ → Type
H x = fst (H-hSet x)

isSetH : (x : Bℤ₂) → isSet (H x)
isSetH = Bℤ₂-elim-prop _ (λ _ → isPropIsSet) isSetBool

cover : Unit → Bℤ₂
cover _ = pt

H→Ω : (x : Bℤ₂) → H x → pt ≡ x
H→Ω = Bℤ₂-elim-set _ (λ _ → isSetΠ (λ _ → grpd _ _)) (Bool-elim refl l) (toPathP (funExt (Bool-elim
  (substInPathsL l l ∙ invo )
  (substInPathsL l refl ∙ sym (lUnit l)))))

Ω→H : (x : Bℤ₂) → pt ≡ x → H x
Ω→H x p = subst H p true

H-Ω-sec : (x : Bℤ₂) → section (H→Ω x) (Ω→H x)
H-Ω-sec x p = J (λ x p → H→Ω x (Ω→H x p) ≡ p) refl p

H-Ω-ret : (x : Bℤ₂) → retract (H→Ω x) (Ω→H x)
H-Ω-ret = Bℤ₂-elim-prop _ (λ x → isPropΠ (λ _ → isSetH x _ _)) (Bool-elim refl refl)


data Bℤ₂' : Type where
  pt' : Bℤ₂'
  l' : pt' ≡ pt'
  invo' : l' ∙ l' ≡ refl
  coh' : assoc l' l' l' ∙ cong (_∙ l') invo' ∙ sym (lUnit l') ≡ cong (l' ∙_) invo' ∙ sym (rUnit l')
  2grpd : isOfHLevel 2 Bℤ₂'

{-
lem1 : Iso (fiber π pt) S¹
Iso.fun lem1 (base , p) = base
Iso.fun lem1 (loop i , p) = {!(loop ∙ loop) i!}
Iso.inv lem1 = {!!}
Iso.rightInv lem1 = {!!}
Iso.leftInv lem1 = {!!}

Mystery : Poly Unit Unit
op Mystery _ = Bℤ₂
pm Mystery x _ = fiber π x
-}
