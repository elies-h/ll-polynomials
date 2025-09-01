module higher-categories.SubCategory where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws

open import Cubical.Functions.Embedding

open import Cubical.HITs.Truncation renaming (rec to trunc-rec ; elim to trunc-elim)

open import Cubical.Data.Sigma
open import Cubical.Data.Nat

open import Cubical.Reflection.StrictEquiv

open import Lemmas renaming (isUnivalent to isUnivalentRel ; isPropIsUnivalent to isPropIsUnivRel)

open import higher-categories.2,1-Cat

private
  variable
    ℓ ℓ' : Level

open 2,1-Cat

-------------
-- Full subcategory
-------------

fullSubCat : {C : 2,1-Cat ℓ ℓ'} (P : C .ob → hProp ℓ) → 2,1-Cat ℓ ℓ'
ob (fullSubCat {C = C} P) = Σ[ x ∈ C .ob ] (P x .fst)
Hom[_,_] (fullSubCat {C = C} P) (x , _) (y , _) = C [ x , y ]
id (fullSubCat {C = C} P) = C .id
_⋆_ (fullSubCat {C = C} P) f g = f ⋆⟨ C ⟩ g
⋆IdL (fullSubCat {C = C} P) f = ⋆IdL C f
⋆IdR (fullSubCat {C = C} P) f = ⋆IdR C f
⋆Assoc (fullSubCat {C = C} P) f g h = ⋆Assoc C f g h
Triangle (fullSubCat {C = C} P) = Triangle C
Pentagon (fullSubCat {C = C} P) = Pentagon C

------------
-- Locally full subcategory
-- (restrict morphisms)
------------

-- Remark : a locally full subcat needs additional condition than just P being a prop, it needs to be coherent with identity and composition.
-- If we used set instead of prop, we would need coherences with the unitaly and associativity rules too,
-- and if we P was a groupoid, we'd need coherence w.r.t the triangle and pentagon identities.
-- More generally, we need P to be a kind of "dependent category over C".

module LocallyFullSubCat (C : 2,1-Cat ℓ ℓ') (P : {x y : C .ob} → C [ x , y ] → Type ℓ')
  (P-prop : {x y : C .ob} (f : C [ x , y ]) → isProp (P f))
  (P-id : (x : C .ob) → P (C .id {x}))
  (P-⋆ : {x y z : C .ob} {f : C [ x , y ]} {g : C [ y , z ]} → P f → P g → P (f ⋆⟨ C ⟩ g)) where
  
  subCat : 2,1-Cat ℓ ℓ'
  ob subCat = ob C
  Hom[_,_] subCat x y = Σ[ f ∈ C [ x , y ] ] P f
  id subCat = C .id , P-id _
  _⋆_ subCat (f , pf) (g , pg) = f ⋆⟨ C ⟩ g , P-⋆ pf pg
  ⋆IdL subCat (f , _) = Σ≡Prop P-prop (⋆IdL C f)
  ⋆IdR subCat (f , _) = Σ≡Prop P-prop (⋆IdR C f)
  ⋆Assoc subCat (f , _) (g , _) (h , _) = Σ≡Prop P-prop (⋆Assoc C f g h)
  Triangle subCat f g = cong-Σ≡Prop P-prop (cong-∙ fst
    (⋆Assoc subCat f (id subCat) g)
    (cong (subCat ⋆ f) (⋆IdL subCat g))
   ∙ Triangle C _ _)
  Pentagon subCat f g h l = cong-Σ≡Prop P-prop (cong-∙₂ fst
           (cong (λ m → subCat ._⋆_ m l) (⋆Assoc subCat f g h))
           (⋆Assoc subCat f (subCat ._⋆_ g h) l)
           (cong (subCat ⋆ f) (⋆Assoc subCat g h l)) ∙
    Pentagon C _ _ _ _ ∙
      sym (cong-∙ fst
        (⋆Assoc subCat (subCat ._⋆_ f g) h l)
        (⋆Assoc subCat f g (subCat ._⋆_ h l))))

  ------------------
  -- Products in a locally full subcategory
  ------------------

  span-forget : {A B : ob C} → span subCat A B → span C A B
  span-forget (Y , f , g) = Y , fst f , fst g

  span-hom-forget : {A B : ob C} {S S' : span subCat A B} → span-hom subCat S S' → span-hom C (span-forget S) (span-forget S')
  span-hom-forget (f , a , b) = fst f , cong fst a , cong fst b

  span-hom-charac : {A B : ob C} {S S' : span subCat A B}
    → (span-hom subCat S S') ≃ (Σ[ H ∈ span-hom C (span-forget S) (span-forget S') ] P (fst H))
  span-hom-charac = Σ-cong-equiv-snd (λ f → ≃-× (cong-fst-equiv P-prop) (cong-fst-equiv P-prop)) ∙ₑ
      strictEquiv (λ ((f , p) , eq1 , eq2) → ((f , eq1 , eq2) , p)) _

  span-hom-embed : {A B : ob C} {S S' : span subCat A B} →
    (span-hom subCat S S') ↪ span-hom C (span-forget S) (span-forget S')
  span-hom-embed = compEmbedding (fst , isEmbedding-fst-ΣProp λ a → P-prop (fst a)) (Equiv→Embedding span-hom-charac)
  
  subCat-admit-product : {A B : ob C} (X : admit-product C A B)
    → (P (X .fst .snd .fst))
    → (P (X .fst .snd .snd))
    → (P-connecting : (S : span subCat A B) → P (X .snd (span-forget S) .fst .fst))
    → admit-product subCat A B
  subCat-admit-product {A} {B} ((X , p₁ , p₂) , univ-prop) Pp₁ Pp₂ P-connecting = new-product , univ-prop-subCat where
    new-product : span subCat A B
    new-product = (X , (p₁ , Pp₁) , p₂ , Pp₂)

    univ-prop-subCat : (S : span subCat A B) → isContr (span-hom subCat S new-product)
    univ-prop-subCat S = (((univ-prop (span-forget S) .fst .fst) , P-connecting S) ,
      (Σ≡Prop P-prop (univ-prop (span-forget S) .fst .snd .fst) , Σ≡Prop P-prop (univ-prop (span-forget S) .fst .snd .snd))) ,
      Embedding-into-isProp→isProp span-hom-embed (isContr→isProp (univ-prop (span-forget S))) _

  module Cartesian (cartesian : isCartesian C)
    (Pp₁ : (x y : ob C) → P (cartesian x y .fst .snd .fst))
    (Pp₂ : (x y : ob C) → P (cartesian x y .fst .snd .snd))
    (P-connecting : (x y : ob C) (S : span subCat x y) → P (cartesian x y .snd (span-forget S) .fst .fst)) where

    isCartesianSubCat : isCartesian subCat
    isCartesianSubCat A B = subCat-admit-product (cartesian A B) (Pp₁ A B) (Pp₂ A B) (P-connecting A B)

    open EXP

    exponent-forget : {A B : ob C} → exponent subCat isCartesianSubCat A B → exponent C cartesian A B
    exponent-forget (X , f , _) = X , f

    subCat-exponent-hom-charac : {X Y : ob C} (e e' : exponent subCat isCartesianSubCat X Y) →
      exponent-hom subCat isCartesianSubCat e e' ≃ (Σ[ H ∈ exponent-hom C cartesian (exponent-forget e) (exponent-forget e') ] P (fst H))
    subCat-exponent-hom-charac e e' = Σ-cong-equiv-snd (λ f → cong-fst-equiv P-prop) ∙ₑ strictEquiv (λ ((f , Pf) , eq) → ((f , eq) , Pf)) _
