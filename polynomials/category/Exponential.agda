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

module polynomials.category.Exponential where

