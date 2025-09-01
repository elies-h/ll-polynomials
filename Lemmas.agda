{-# OPTIONS --cubical #-}
module Lemmas where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Functions.Embedding
open import Cubical.Functions.Fibration
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Equiv.Properties -- for congEquiv
open import Cubical.Foundations.Equiv.Fiberwise -- for the fundamental theorem of identity types : recognizeId

open import Cubical.Functions.FunExtEquiv

open import Cubical.Reflection.StrictEquiv

open import Cubical.HITs.Truncation renaming (elim to trunc-elim)

open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Sum renaming (elim to elim⊎)
open import Cubical.Data.Bool
open import Cubical.Data.Empty renaming (rec to rec⊥ ; elim to elim⊥)

pullback : ∀ {ℓ ℓ' ℓ''} {A : Type ℓ} {B : Type ℓ'} {C : Type ℓ''}
  → (A → C) → (B → C) → Type (ℓ-max (ℓ-max ℓ ℓ') ℓ'')
pullback {A = A} {B = B} f g = Σ[ a ∈ A ] Σ[ b ∈ B ] f a ≡ g b

base-change : ∀ {ℓB ℓB'} {B : Type ℓB} {B' : Type ℓB'} (f : B' → B)
  → {ℓE : Level} {E : Type ℓE} (p : E → B)
  → pullback f p → B'
base-change f p (b' , e , eq) = b'

base-change-fiber : ∀ {ℓB ℓB'} {B : Type ℓB} {B' : Type ℓB'} (f : B' → B)
  → {ℓE : Level} {E : Type ℓE} (p : E → B)
  → (b' : B') → fiber (base-change f p) b' ≃ fiber p (f b')
base-change-fiber f p b' = isoToEquiv lem where
  lem : Iso (fiber (base-change f p) b') (fiber p (f b'))
  Iso.fun lem ((_ , e , eq1) , eq2) = e , sym eq1 ∙ cong f eq2
  Iso.inv lem (e , eq) = (b' , e , sym eq) , refl
  Iso.rightInv lem (e , eq) = ΣPathP (refl , sym (rUnit eq))
  Iso.leftInv lem ((a , e , eq1) , eq2) = ΣPathP (ΣPathP (sym eq2 , ΣPathP (refl , compPathL→PathP lem1)) , lem2) where
    lem1 : cong f eq2 ∙ sym (sym eq1 ∙ cong f eq2) ∙ refl ≡ eq1
    lem1 =
      cong f eq2 ∙ sym (sym eq1 ∙ cong f eq2) ∙ refl
        ≡⟨ cong (cong f eq2 ∙_) (sym (rUnit _)) ⟩
      cong f eq2 ∙ sym (sym eq1 ∙ cong f eq2)
        ≡⟨ cong (cong f eq2 ∙_) (symDistr (sym eq1) (cong f eq2)) ⟩
      cong f eq2 ∙ cong f (sym eq2) ∙ eq1
        ≡⟨ compPathl-cancel _ _ ⟩
      eq1 ∎

    lem2 : PathP (λ i → eq2 (~ i) ≡ b') refl eq2
    lem2 i j = eq2 (~ i ∨ j)


≃-fiber : ∀ {ℓ ℓ' ℓ''} → {A : Type ℓ} {B : Type ℓ'} {B' : Type ℓ''}
  → (p : B → A) (e : B' ≃ B)
  → (a : A) → fiber (p ∘ fst e) a ≃ fiber p a
≃-fiber p e a = Σ-cong-equiv-fst e

{-
record PullBack {ℓA ℓB ℓC} {A : Type ℓA} {B : Type ℓB} {C : Type ℓC}
  (f : A → C) (g : B → C) {ℓ : Level} : Typeω where
  field
    carrier : Type ℓ
    π₁ : carrier → A
    π₂ : carrier → B
    eq : (x : carrier) → f (π₁ x) ≡ g (π₂ x)
    universalProp : (ℓ' : Level) (Z : Type ℓ') (p₁ : Z → A) (p₂ : Z → B) (eqₚ : (z : Z) → f (p₁ z) ≡ g (p₂ z)) → isContr (Σ[ h ∈ (Z → carrier) ] (π₁ ∘ h ≡ p₁) × (π₂ ∘ h ≡ p₂))

isCommSquare : ∀ {ℓA ℓX ℓB ℓC} {X : Type ℓX} {A : Type ℓA} {B : Type ℓB} {C : Type ℓC} 
  → (f : A → C) (g : B → C) (p : X → A) (q : X → B)
  → Type (ℓ-max ℓX ℓC)
isCommSquare {ℓA} {ℓX} {ℓB} {ℓC} {X} {A} {B} {C} f g p q =
  (x : X) → f (p x) ≡ g (q x)

isPullBackSquare : ∀ {ℓA ℓX ℓB ℓC} {X : Type ℓX} {A : Type ℓA} {B : Type ℓB} {C : Type ℓC} 
  → (f : A → C) (g : B → C) (p : X → A) (q : X → B)
  --→ ((x : X) → f (p x) ≡ g (q x))
  → Typeω
isPullBackSquare {ℓA} {ℓX} {ℓB} {ℓC} {X} {A} {B} {C} f g p q =
  {ℓZ : Level} {Z : Type ℓZ} {p' : Z → A} {q' : Z → B}
  → isCommSquare f g p' q'
  → isContr (Σ[ h ∈ (Z → X) ] ((z : Z) → p (h z) ≡ p' z) × ((z : Z) → q (h z) ≡ q' z))
{-
isPullback-pullback : ∀ {ℓ ℓ' ℓ''} {A : Type ℓ} {B : Type ℓ'} {C : Type ℓ''}
  → (f : A → C) (g : B → C)
  → isPullBackSquare {X = pullback f g} f g fst (fst ∘ snd)
isPullback-pullback f g {Z = Z} {p'} {q'} eq = (h , (λ _ → refl) , λ _ → refl) , lem where
  h : Z → pullback f g
  h z = p' z , q' z , eq z

  lem : (y : Σ[ h' ∈ (Z → pullback f g) ] _) → (h , _ , _) ≡ y
  lem (h' , eq1 , eq2) = ΣPathP (sublem1 , {!!}) where
    sublem1 : h ≡ h'
    sublem1 = funExt λ z → ΣPathP (sym (eq1 z) , ΣPathP (sym (eq2 z) , {!!}))
-}
-}

isPropSinglEmbedding : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
  → isEmbedding f
  → (b : B) → isProp (Σ[ a ∈ A ] f a ≡ b)
isPropSinglEmbedding f embed b = isEmbedding→hasPropFibers embed b

module _ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} where
  discriminate : A ⊎ B → Bool
  discriminate (inl a) = false
  discriminate (inr b) = true

  discr-right : (x : A ⊎ B) → (Σ[ b ∈ B ] inr b ≡ x) ≃ (discriminate x ≡ true)
  discr-right x = isoToEquiv (isProp→Iso prop1 prop2 f g) where
    prop1 : isProp (Σ[ b ∈ B ] inr b ≡ x)
    prop1 = isEmbedding→hasPropFibers isEmbedding-inr x

    prop2 : isProp (discriminate x ≡ true)
    prop2 = isSetBool _ _

    f : Σ[ b ∈ B ] inr b ≡ x → discriminate x ≡ true
    f (b , eq) = sym (cong discriminate eq)

    g : discriminate x ≡ true → Σ[ b ∈ B ] inr b ≡ x
    g = elim⊎ {C = λ x → discriminate x ≡ true → Σ[ b ∈ B ] inr b ≡ x}
      (λ a eq → rec⊥ (false≢true eq))
      (λ b _ → b , refl)
      x


isContrSingl' : ∀ {ℓ} {A : Type ℓ} (a : A) → isContr (Σ[ b ∈ A ] b ≡ a)
isContrSingl' a = (a , refl) , λ (b , p) i → p (~ i) , λ j → p (~ i ∨ j)

typeFamilyPath : ∀ {ℓ ℓ'} {A : Type ℓ} {B B' : A → Type ℓ'} →
  (B ≡ B') ≃ ((a : A) → B a ≃ B' a)
typeFamilyPath = invEquiv(funExtEquiv) ∙ₑ equivΠCod (λ a → univalence)


isEquivJ : ∀ {ℓ} {A : Type ℓ} {x : A} {ℓ'} {P : (y : A) → x ≡ y → Type ℓ'} →
  isEquiv (J>_ {P = P})
isEquivJ {A = A} {x = x} {P = P} = isoToEquiv (iso J>_ inv sec ret) .snd where
  inv : ((y : A) (p : x ≡ y) → P y p) → P x refl
  inv = (λ f → f _ refl)

  sec : section J>_ inv
  sec f = funExt₂ (λ a p → fromPathP {A = λ i → P (p i) (λ j → p (i ∧ j))} λ i → f (p i) λ j → p (i ∧ j))

  ret : retract J>_ inv
  ret p = transportRefl p

equivJ : ∀ {ℓ} {A : Type ℓ} {x : A} {ℓ'} {P : (y : A) → x ≡ y → Type ℓ'}
  → P x refl ≃ ((y : A) → (p : x ≡ y) → P y p)
equivJ = J>_ , isEquivJ

ΣPathP² : ∀ {ℓ ℓ' : Level} {A : Type ℓ} {B : A → Type ℓ'} {x y : Σ A B} {p q : x ≡ y} → (r : cong fst p ≡ cong fst q) (s : PathP (λ j → PathP (λ i → B (r j i)) (snd x) (snd y)) (cong snd p) (cong snd q)) → p ≡ q
ΣPathP² r s i j = r i j , s i j

cong-Σ≡Prop : ∀ {ℓ ℓ'} {A : Type ℓ} {P : A → Type ℓ'} → (P-prop : (a : A) → isProp (P a)) {x y : Σ A P} {p q : x ≡ y} → cong fst p ≡ cong fst q → p ≡ q
cong-Σ≡Prop {A = A} {P = P} P-prop {x} {y} {p} {q} r i j = r i j , isOfHLevelDepSuc 1 (isOfHLevel→isOfHLevelDep 1 P-prop) (snd x) (snd y) (cong snd p) (cong snd q) r i j

cong-fst-equiv : ∀ {ℓ ℓ'} {A : Type ℓ} {P : A → Type ℓ'} → (P-prop : (a : A) → isProp (P a)) {a b : Σ A P} → (a ≡ b) ≃ (fst a ≡ fst b)
cong-fst-equiv P-prop = isoToEquiv (iso (cong fst) (λ p → Σ≡Prop P-prop p) (λ p → refl) (λ p → cong-Σ≡Prop P-prop refl))

isEmbedding-fst-ΣProp : ∀ {ℓ ℓ'} {A : Type ℓ} {P : A → Type ℓ'} → (P-prop : (a : A) → isProp (P a)) → isEmbedding (fst {B = P})
isEmbedding-fst-ΣProp P-prop a b = snd (cong-fst-equiv P-prop)

cong-∙₂ : ∀ {ℓ} {A : Type ℓ} {x y z t : A} {B : Type ℓ} (f : A → B) (p : x ≡ y) (q : y ≡ z) (r : z ≡ t) → cong f (p ∙ q ∙ r) ≡ cong f p ∙ cong f q ∙ cong f r
cong-∙₂ f p q r = cong-∙ f p (q ∙ r) ∙ cong (cong f p ∙_) (cong-∙ f q r)



-- Groupoid truncation multiple variable elimination
open import Cubical.HITs.GroupoidTruncation renaming (elim to grpd-elim)

private
  variable
    ℓ ℓ' ℓ'' ℓ''' ℓB : Level
    A : Type ℓ
    A' : Type ℓ'
    A'' : Type ℓ''
    A''' : Type ℓ'''
  
grpd-elim2 : {B : ∥ A ∥₃ → ∥ A' ∥₃ → Type ℓB}
        (gB : ((x : ∥ A ∥₃) (y : ∥ A' ∥₃) → isGroupoid (B x y)))
        (g : (a : A) (a' : A') → B ∣ a ∣₃ ∣ a' ∣₃)
        (x : ∥ A ∥₃) (y : ∥ A' ∥₃) → B x y
grpd-elim2 gB g = grpd-elim (λ _ → isGroupoidΠ (λ _ → gB _ _))
                  (λ a → grpd-elim (gB _) (g a))
grpd-elim3 : {B : (x : ∥ A ∥₃) (y : ∥ A' ∥₃) (z : ∥ A'' ∥₃) → Type ℓ}
        (gB : ((x : ∥ A ∥₃) (y : ∥ A' ∥₃) (z : ∥ A'' ∥₃) → isGroupoid (B x y z)))
        (g : (a : A) (b : A') (c : A'') → B ∣ a ∣₃ ∣ b ∣₃ ∣ c ∣₃)
        (x : ∥ A ∥₃) (y : ∥ A' ∥₃) (z : ∥ A'' ∥₃) → B x y z
grpd-elim3 gB g = grpd-elim2 (λ _ _ → isGroupoidΠ (λ _ → gB _ _ _))
                   (λ a b → grpd-elim (gB _ _) (g a b))

grpd-elim4 : {B : (x : ∥ A ∥₃) (y : ∥ A' ∥₃) (z : ∥ A'' ∥₃) (t : ∥ A''' ∥₃) → Type ℓ}
        (gB : ((x : ∥ A ∥₃) (y : ∥ A' ∥₃) (z : ∥ A'' ∥₃) (t : ∥ A''' ∥₃) → isGroupoid (B x y z t)))
        (g : (a : A) (b : A') (c : A'') (d : A''') → B ∣ a ∣₃ ∣ b ∣₃ ∣ c ∣₃ ∣ d ∣₃)
        (x : ∥ A ∥₃) (y : ∥ A' ∥₃) (z : ∥ A'' ∥₃) (t : ∥ A''' ∥₃) → B x y z t
grpd-elim4 gB g = grpd-elim3 (λ _ _ _ → isGroupoidΠ (gB _ _ _))
  λ a b c → grpd-elim (gB _ _ _) (g a b c)


trunc-elim2 : {n : ℕ}
        {B : ∥ A ∥ n → ∥ A' ∥ n → Type ℓ'}
        (hB : ((x : ∥ A ∥ n) (y : ∥ A' ∥ n) → isOfHLevel n (B x y)))
        (g : (a : A) (b : A') → B ∣ a ∣ₕ ∣ b ∣ₕ)
        (x : ∥ A ∥ n) (y : ∥ A' ∥ n) →
        B x y
trunc-elim2 hB g = trunc-elim (λ _ → isOfHLevelΠ _ (λ _ → hB _ _)) λ a →
             trunc-elim (λ _ → hB _ _) (λ b → g a b)

trunc-elim3 : {n : ℕ}
        {B : (x : ∥ A ∥ n) (y : ∥ A' ∥ n) (z : ∥ A'' ∥ n) → Type ℓ'}
        (hB : ( (x : ∥ A ∥ n) (y : ∥ A' ∥ n) (z : ∥ A'' ∥ n) → isOfHLevel n (B x y z)))
        (g : (a : A) (b : A') (c : A'') → B (∣ a ∣ₕ) ∣ b ∣ₕ ∣ c ∣ₕ)
        (x : ∥ A ∥ n) (y : ∥ A' ∥ n) (z : ∥ A'' ∥ n) →
        B x y z
trunc-elim3 hB g = trunc-elim2 (λ _ _ → isOfHLevelΠ _ (hB _ _)) λ a b →
             trunc-elim (λ _ → hB _ _ _) (λ c → g a b c)

trunc-elim4 : {n : ℕ}
        {B : (x : ∥ A ∥ n) (y : ∥ A' ∥ n) (z : ∥ A'' ∥ n) (t : ∥ A''' ∥ n) → Type ℓ'}
        (hB : ( (x : ∥ A ∥ n) (y : ∥ A' ∥ n) (z : ∥ A'' ∥ n) (t : ∥ A''' ∥ n) → isOfHLevel n (B x y z t)))
        (g : (a : A) (b : A') (c : A'') (d : A''') → B (∣ a ∣ₕ) ∣ b ∣ₕ ∣ c ∣ₕ ∣ d ∣ₕ)
        (x : ∥ A ∥ n) (y : ∥ A' ∥ n) (z : ∥ A'' ∥ n) (t : ∥ A''' ∥ n) →
        B x y z t
trunc-elim4 hB g = trunc-elim3 (λ _ _ _ → isOfHLevelΠ _ (hB _ _ _)) λ a b c →
             trunc-elim (λ _ → hB _ _ _ _) (λ d → g a b c d)


ΣTruncElim-fst : ∀ {ℓ ℓ' ℓ''} {A : Type ℓ} {n : ℕ}
             {B : (x : ∥ A ∥ n) → Type ℓ'}
             {C : (Σ[ a ∈ (∥ A ∥ n) ] (B a)) → Type ℓ''}
             → ((x : (Σ[ a ∈ (∥ A ∥ n) ] (B a))) → isOfHLevel n (C x))
             → ((a : A) (b : B (∣ a ∣ₕ)) → C (∣ a ∣ₕ , b))
             → (x : (Σ[ a ∈ (∥ A ∥ n) ] (B a))) → C x
ΣTruncElim-fst {B = B} hC g = uncurry (trunc-elim (λ _ → isOfHLevelΠ _ λ _ → hC _) g)


ΣTruncFstIso :  ∀ {ℓ ℓ'} {A : Type ℓ} {n : ℕ} {B : (x : ∥ A ∥ n) → Type ℓ'} → ((a : ∥ A ∥ n) → isOfHLevel n (B a)) →
  Iso (Σ (∥ A ∥ n) B) (∥ Σ A (B ∘ ∣_∣ₕ) ∥ n)
ΣTruncFstIso {n = zero} hB = iso (λ _ → _) (λ _ → _ , hB _ .fst) (λ _ → refl) λ _ → ΣPathP (refl , hB _ .snd _)
Iso.fun (ΣTruncFstIso {n = suc n} hB) = ΣTruncElim-fst (λ _ → isOfHLevelTrunc _) λ a b → ∣ a , b ∣ₕ
Iso.inv (ΣTruncFstIso {n = suc n} hB) = trunc-elim (λ _ → isOfHLevelΣ (suc n) (isOfHLevelTrunc (suc n)) hB) λ (a , b) → ∣ a ∣ₕ , b
Iso.rightInv (ΣTruncFstIso {n = suc n} hB) = trunc-elim (λ _ → isOfHLevelPath (suc n) (isOfHLevelTrunc (suc n)) _ _) λ _ → refl
Iso.leftInv (ΣTruncFstIso {n = suc n} hB) = ΣTruncElim-fst
  (λ _ → isOfHLevelPath (suc n) (isOfHLevelΣ (suc n) (isOfHLevelTrunc (suc n)) hB) _ _)
  λ a b → refl

ΣTruncFst≃ :  ∀ {ℓ ℓ'} {A : Type ℓ} {n : ℕ} {B : (x : ∥ A ∥ n) → Type ℓ'} → ((a : ∥ A ∥ n) → isOfHLevel n (B a)) →
  Σ (∥ A ∥ n) B ≃ ∥ Σ A (B ∘ ∣_∣ₕ) ∥ n
ΣTruncFst≃ hB = isoToEquiv (ΣTruncFstIso hB)

--------
-- Connectedness
--------

-- Observation : ∥ (Σ A ∥ B ∥) ∥  is a equivalent to Σ A B under sufficient truncatedness assumptions
ΣTruncSndIso : (n : ℕ) {ℓ : Level} {A : Type ℓ} {ℓ' : Level} {B : A → Type ℓ'} →
  isOfHLevel n (Σ A B) → Iso (Σ A B) (∥ Σ[ a ∈ A ] (∥ B a ∥ n) ∥ (suc n))
Iso.fun (ΣTruncSndIso n hΣAB) = λ (a , b) → ∣ a , ∣ b ∣ₕ ∣ₕ
Iso.inv (ΣTruncSndIso n hΣAB) = trunc-elim (λ _ → isOfHLevelSuc n hΣAB) (uncurry λ a → trunc-elim (λ _ → hΣAB) (λ b → a , b))
Iso.leftInv (ΣTruncSndIso zero hΣAB) (a , b) = hΣAB .snd (a , b)
Iso.leftInv (ΣTruncSndIso (suc n) hΣAB) (a , b) = refl
Iso.rightInv (ΣTruncSndIso zero {B = B} hΣAB) = trunc-elim ((λ _ → isOfHLevelSuc zero (isOfHLevelPath' zero (isOfHLevelTrunc 1) _ _)))
  (uncurry λ a → trunc-elim {A = B a} (λ _ → isOfHLevelPath' zero (isOfHLevelTrunc 1) _ _)
  (λ b → cong ∣_∣ₕ (ΣPathP (cong fst (hΣAB .snd (a , b)) , refl))))
Iso.rightInv (ΣTruncSndIso (suc n) hΣAB) =
  trunc-elim (λ _ → isOfHLevelSuc (suc n) (isOfHLevelPath' (suc n) (isOfHLevelTrunc (suc (suc n))) _ _))
  (uncurry λ a → trunc-elim (λ _ → isOfHLevelPath' (suc n) (isOfHLevelTrunc (suc (suc n))) _ _)
  (λ b → refl))

open import Cubical.Homotopy.Connected

ΣConnectednessLemma : (n : ℕ) {ℓ : Level} {A : Type ℓ} {ℓ' : Level} {B : A → Type ℓ'} →
  isContr (Σ A B) → (isConnected (suc n) (Σ[ a ∈ A ] ∥ B a ∥ n))
ΣConnectednessLemma n {A = A} {B = B} hΣAB = isOfHLevelRespectEquiv 0 (isoToEquiv (ΣTruncSndIso n (isContr→isOfHLevel n hΣAB))) hΣAB

ΣTruncPathConnected : (n : ℕ) {ℓ : Level} {A : Type ℓ} (a₀ : A) → isConnected (suc n) (Σ[ a ∈ A ] ∥ a₀ ≡ a ∥ n)
ΣTruncPathConnected n a₀ = ΣConnectednessLemma n (isContrSingl a₀)

×∥ : ∀ {n ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} → ∥ A ∥ n × ∥ B ∥ n ≃ ∥ A × B ∥ n
×∥ {n = 0} = strictEquiv (λ (_ , _) → _) _
×∥ {n = suc m} {A = A} {B = B} = isoToEquiv (iso fun1 fun2 sec ret) where
  private
    n = suc m -- little trick to avoid carrying "suc n" everywhere
  fun1 : ∥ A ∥ n × ∥ B ∥ n → ∥ A × B ∥ n
  fun1 = uncurry (trunc-elim2 (λ _ _ → isOfHLevelTrunc n) (λ a b → ∣ a , b ∣ₕ))

  fun2 : ∥ A × B ∥ n → ∥ A ∥ n × ∥ B ∥ n
  fun2 = trunc-elim (λ _ → isOfHLevel× n (isOfHLevelTrunc n) (isOfHLevelTrunc n)) λ (a , b) → ∣ a ∣ₕ , ∣ b ∣ₕ

  sec : section fun1 fun2
  sec = trunc-elim (λ _ → isOfHLevelPath n (isOfHLevelTrunc n) _ _) (λ _ → refl)

  ret : retract fun1 fun2
  ret = uncurry (trunc-elim2 (λ _ _ → isOfHLevelPath n (isOfHLevel× n (isOfHLevelTrunc n) (isOfHLevelTrunc n)) _ _) λ _ _ → refl)



-- Different special cases of Σ-contractFst where the fst coordinate is judgmentally contractible
ΣUnit≃ : ∀ {ℓ : Level} {A : Unit → Type ℓ} → (Σ Unit A) ≃ A tt
ΣUnit≃ = strictEquiv (λ (_ , a) → a) (λ a → (_ , a))

ΣUnit*≃ : ∀ {ℓ ℓ' : Level} {A : Unit* {ℓ = ℓ} → Type ℓ'} → (Σ Unit* A) ≃ A tt*
ΣUnit*≃ = strictEquiv (λ (_ , a) → a) (λ a → (_ , a))


-- Generalizations of ⊎-⊥-≃
⊎-emptyLeft : ∀ {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'} → (A → ⊥) → A ⊎ B ≃ B
⊎-emptyLeft emptyA = isoToEquiv (iso (elim⊎ (rec⊥ ∘ emptyA) λ b → b) inr (λ b → refl) (elim⊎ (λ a → rec⊥ (emptyA a)) (λ b → refl)))

⊎-emptyRight : ∀ {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'} → (B → ⊥) → A ⊎ B ≃ A
⊎-emptyRight emptyB = isoToEquiv (iso (elim⊎ (λ a → a) (rec⊥ ∘ emptyB)) inl (λ a → refl) (elim⊎ (λ a → refl) (λ b → rec⊥ (emptyB b))))


{-Π-contractDom : ∀ {ℓ} {A : Type ℓ} (contr : isContr A) {ℓ' : Level} {B : A → Type ℓ'} → ((a : A) → B a) ≃ B (fst contr)
Π-contractDom contr {B = B} = isoToEquiv (iso (λ f → f (fst contr)) (λ b a → subst B (contr .snd a) b)
  (λ b → cong (λ p → subst B p b) lem1 ∙ transportRefl b)
  λ f → funExt λ a → fromPathP {A = λ i → B (contr .snd a i)} (cong f (contr .snd a))) where
  lem1 : contr .snd (fst contr) ≡ refl
  lem1 = isProp→isSet (isContr→isProp contr) _ _ _ _-}

equivJ' : ∀ {ℓ} {A : Type ℓ} {x : A} {ℓ' : Level} {P : (y : A) → x ≡ y → Type ℓ'} → P x refl ≃ ((y : A) (p : x ≡ y) → P y p)
equivJ' = invEquiv (invEquiv curryEquiv ∙ₑ Π-contractDom (isContrSingl _))

equivJ≡equivJ' : ∀ {ℓ} {A : Type ℓ} {x : A} {ℓ' : Level} {P : (y : A) → x ≡ y → Type ℓ'} → equivJ {P = P} ≡ equivJ'
equivJ≡equivJ' = equivEq refl

-- A version of Σ-contractFst for non-dependent Σ that does not use transport
×-contractFst : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} → isContr A → A × B ≃ B
×-contractFst contr = isoToEquiv (iso snd (λ b → fst contr , b) (λ b → refl) (λ (a , b) → ΣPathP (snd contr _ , refl)))




---------
-- Heterogeneous functional univalent relations
---------

isFunctional : ∀ {ℓ} {A : Type ℓ} {B : Type ℓ} (R : A → B → Type ℓ) → Type ℓ
isFunctional {A = A} {B = B} R = (a : A) → isContr (Σ[ b ∈ B ] R a b) 

functionalRel : ∀ {ℓ} (A : Type ℓ) (B : Type ℓ) → Type (ℓ-suc ℓ)
functionalRel {ℓ} A B = Σ (A → B → Type ℓ) isFunctional

functionalRel→fun : ∀ {ℓ} {A : Type ℓ} {B : Type ℓ} → functionalRel A B → (A → B)
functionalRel→fun (rel , func) a = func a .fst .fst

fun→functionalRel : ∀ {ℓ} {A : Type ℓ} {B : Type ℓ} → (A → B) → functionalRel A B
fun→functionalRel f = (λ a b → f a ≡ b) , λ a → isContrSingl (f a)

Iso-functionalRel-fun : ∀ {ℓ} {A : Type ℓ} {B : Type ℓ} → Iso (functionalRel A B) (A → B)
Iso-functionalRel-fun = iso functionalRel→fun fun→functionalRel sec ret where
  sec : section functionalRel→fun fun→functionalRel
  sec f = refl

  ret : retract functionalRel→fun fun→functionalRel
  ret (R , func) = Σ≡Prop (λ R → isPropΠ (λ a → isPropIsContr)) (funExt₂ (λ a b → ua (recognizeId (R a) (func a .fst .snd) (func a) b)))

functionalRel≃fun : ∀ {ℓ} {A : Type ℓ} {B : Type ℓ} → (functionalRel A B) ≃ (A → B)
functionalRel≃fun = isoToEquiv (Iso-functionalRel-fun)

isUnivalent : ∀ {ℓ} {A : Type ℓ} {B : Type ℓ} (R : A → B → Type ℓ) → Type ℓ
isUnivalent {A = A} {B = B} R = ((a : A) → isContr (Σ[ b ∈ B ] R a b)) × ((b : B) → isContr(Σ[ a ∈ A ] R a b))

isPropIsUnivalent : ∀ {ℓ} {A : Type ℓ} {B : Type ℓ} {R : A → B → Type ℓ} → isProp (isUnivalent R)
isPropIsUnivalent = isProp× (isPropΠ (λ a → isPropIsContr)) (isPropΠ λ b → isPropIsContr)

univalentRel : ∀ {ℓ} (A : Type ℓ) (B : Type ℓ) → Type (ℓ-suc ℓ)
univalentRel {ℓ} A B = Σ (A → B → Type ℓ) isUnivalent

univalentRel≃equiv : ∀ {ℓ} {A : Type ℓ} {B : Type ℓ} → (univalentRel A B) ≃ (A ≃ B)
univalentRel≃equiv {ℓ} {A} {B} =
  univalentRel A B
    ≃⟨ invEquiv Σ-assoc-≃ ⟩
  (Σ[ R ∈ functionalRel A B ] ((b : B) → isContr (Σ[ a ∈ A ] fst R a b)))
    ≃⟨ Σ-cong-equiv functionalRel≃fun (uncurry λ R func → equivΠCod λ b → pathToEquiv (cong isContr (ua
        (Σ-cong-equiv-snd (λ a → invEquiv (recognizeId (R a) (func a .fst .snd) (func a) b)))))) ⟩
  (Σ[ f ∈ (A → B) ] ((b : B) → isContr (fiber f b)))
    ≃⟨ Σ-cong-equiv-snd (λ f → invEquiv (isEquiv≃isEquiv' f)) ⟩
  A ≃ B ■


------------

implicit : ∀ {ℓ ℓ'} {A : Type ℓ} {B : A → Type ℓ'} → ((a : A) → B a) → ({a : A} → B a)
implicit f = f _


funExt² : {ℓ ℓ' : Level} {A : Type ℓ} {B : A → I → Type ℓ'}
  {f : (a : A) → B a i0}
  {g : (a : A) → B a i1}
  {p q : PathP (λ i → (a : A) → B a i) f g}
  → ((a : A) → PathP (λ j → PathP (B a) (f a) (g a)) (funExt⁻ p a) (funExt⁻ q a))
  → p ≡ q
funExt² r i j a = r a i j

{-funExt : {B : A → I → Type ℓ'}
  {f : (x : A) → B x i0} {g : (x : A) → B x i1}
  → ((x : A) → PathP (B x) (f x) (g x))
  → PathP (λ i → (x : A) → B x i) f g
funExt p i x = p x i-}
