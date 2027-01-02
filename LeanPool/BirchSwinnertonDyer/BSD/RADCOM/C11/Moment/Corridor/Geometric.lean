/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.Basic

/-!
# Two kinds of relation, involving an auxiliary object X

* `Lace.Pos P X I U`: U is a cut on P⊞X, projecting into I (cut of P)
  and of length equal to the length of I.
* `Lace.Neg N X J V`: V on N⊞X contains J (cut of N), with
  length difference equal to the rank of X.
* `Lace.Link`: containment under c⊞id.

This encoding makes it easy to transport incidence through grading and
ultraproducts, without having actual graphs of arrows throughout.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet OAI.NumberTheory.HeckeWeil.AR
namespace Lace

variable {C : Sheet} [C.Length]

/-- `U` is a positive relation: a cut of `P ⊞ X` projecting into `I` with the same length as `I`. -/
structure Pos (P X : C.Ob) (I U : C.Cut) : Prop where
  host : U ≤ (P ⊞ X).full
  map : (P.fst X).map U ≤ I
  len : len U = len I

/-- `V` is a negative relation: a cut of `N ⊞ X` containing `J` with length `rk X + len J`. -/
structure Neg (N X : C.Ob) (J V : C.Cut) : Prop where
  host : V ≤ (N ⊞ X).full
  map : (N.inl X).map J ≤ V
  len : len V = X.rk + len J

/-- The map `c ⊞ id` sends `U` into `V`. -/
def Link (X : C.Ob) (c : C.Arr) (U V : C.Cut) : Prop :=
  (c ⊞ X.id).map U ≤ V

/-- The kernel of the relation `U`: its preimage under the inclusion of `X`. -/
def ker (P X : C.Ob) (U : C.Cut) : C.Cut :=
  (P.inr X).comap U

/-- The range of the relation `U`: its image under the projection to `X`. -/
def ran (P X : C.Ob) (U : C.Cut) : C.Cut :=
  (P.snd X).map U

end Lace
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
