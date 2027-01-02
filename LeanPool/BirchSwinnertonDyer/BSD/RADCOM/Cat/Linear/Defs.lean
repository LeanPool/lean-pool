/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Algebra.Field.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Defs

/-!
# Linear sheets and maps

`C.Linear K` exhibits a field acting on the sheet via
cut-preserving natural endomorphisms of the identity (its center).
`C.Compatible K` says this linearity is compatible with a tensor
structure, equivalently it comes from an action on the tensor unit.

For actions by more general rings, use the ring `C.Center` explicitly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

universe u v

/-- Natural endomorphisms of the identity respecting cut structure. -/
structure Center (C : Sheet) where
  /-- The endomorphism assigned to each object by the natural transformation. -/
  app : C.Ob → C.Arr
  on (X) : app X :ₒ X ⟶ X
  natural (f : C.Arr) : f ⊚ app f.src = app f.tgt ⊚ f
  stable (X U) : U ≤ X.full → (app X).map U ≤ U

/-- A linear structure of a field `K` on a sheet: a map from `K` to the center compatible with
addition, multiplication and one. -/
class Linear (C : Sheet) (K : Type u) [Field K] where
  /-- The map sending a field element to an element of the center of `C`. -/
  scalar : K → C.Center
  add (X a b) : (scalar (a + b)).app X = (scalar a).app X + (scalar b).app X
  mul (X a b) : (scalar (a * b)).app X = (scalar a).app X ⊚ (scalar b).app X
  one (X) : (scalar 1).app X = X.id

variable {C D : Sheet} {K : Type u} [Field K]

/-- The scalar arrow `a` acting on the object `X`. -/
def Ob.sca [C.Linear K] (X : C.Ob) (a : K) : C.Arr :=
  (Linear.scalar a).app X

instance [C.Linear K] : SMul K C.Arr :=
  ⟨fun a f => f.tgt.sca a ⊚ f⟩

/-- Compatibility of linearity with the tensor: `(X * Y).sca a = X.sca a * Y.id`. -/
class Compatible (C : Sheet) (K : Type u) [Field K] [C.Tensor] [C.Linear K] : Prop where
  tensor (X Y : C.Ob) (a : K) : (X * Y).sca a = X.sca a * Y.id

/-- A map `F` is linear if it sends the scalar `a` on `X` to the scalar `a` on `F.ob X`. -/
class Map.Linear (F : C.Map D) (K : Type u) [Field K] [C.Linear K] [D.Linear K] : Prop where
  sca (X) : F.Dom X → ∀ a : K, F.arr (X.sca a) = (F.ob X).sca a

/-- Semilinearity over a specified ring map (explicit, not a class). -/
def Map.SemiLinear (F : C.Map D) {L : Type v} [Field L] [C.Linear K] [D.Linear L]
    (σ : K →+* L) : Prop :=
  ∀ X, F.Dom X → ∀ a : K, F.arr (X.sca a) = (F.ob X).sca (σ a)

end OAI.NumberTheory.BSD.RADCOM.Sheet
