/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Degree
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.JointRadical
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.UniformBoundOfObstruction
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.WittPolynomial
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.SavingsBound
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Nonexistence
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.JointRadicalBound

/-!
# Linear forms and joint radical bounds

The Witt-polynomial estimate controls the degree of one exceptional equation.
Probe savings and the finite obstruction then give a linear-forms bound
with one constant for every number field. Applying it to marked lines
gives the joint radical estimate used in the Jacobian argument.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms

public theorem uniformFormsBound : UniformFormsBound JetCount.exceptionalDegree :=
  uniformFormsBound_of_listObstruction JetCount.wittPolynomialBound
    ProbePlan.savingsBound FiniteObstruction.listObstruction

public theorem jointRadicalBound : JointRadicalBound :=
  JointRadicalBound.of_forms uniformFormsBound

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
