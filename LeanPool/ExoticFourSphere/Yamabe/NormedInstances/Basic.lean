/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! Scoped instances for the algebraic structures of normed spaces. -/

namespace ExoticFourSphere

/-!
# Optional instance shortcuts for normed hierarchies

Nested CLM expressions can be painfully slow to elaborate.  Even addition
of two 4x-nested CLMs can fail instance synthesis due to instance argument
diamonds. This module supplies an optional `open scoped Yamabe.NormedInstances`
which gives priority to deriving e.g. topology and addition by projection
from a `NormedAddCommGroup` whenever possible, and module structure from
a real normed space whenever possible. It memoizes these projection paths
with reducible instances, and provides direct shortcuts for real
`ContinuousLinearMap` and `ContinuousAlternatingMap` spaces based on
Mathlib's instances. There is no new mathematical content.

This can drastically accelerate instance synthesis and definitional equality
on nested CLM expressions, but your mileage may vary. As always with instance
priority tweaks:

* unrelated syntheses can slow down or run into diamonds.
* be alert to data instance changes (e.g., in contexts with multiple norms
  simultaneously).
* cross-file diamonds: discourage opening this scope on foundational APIs
  with many clients unless necessary, especially those already using custom
  instance priorities. Local `open scoped Yamabe.NormedInstances in` is an option.

Nothing takes effect without opening the scope.
-/

@[expose] public section
noncomputable section

namespace Yamabe.NormedInstances

section
variable {E : Type*} [n : NormedAddCommGroup E]
include n
/--
Scoped shortcut for the seminormed additive commutative group inherited from the normed
additive group.
-/
@[reducible] scoped instance (priority := 5000) instSeminormedAddCommGroup :
    SeminormedAddCommGroup E := inferInstance
/-- Scoped shortcut for the additive commutative group inherited from the normed additive group. -/
@[reducible] scoped instance (priority := 5000) instAddCommGroup : AddCommGroup E := inferInstance
/-- Scoped shortcut for the additive group inherited from the normed additive group. -/
@[reducible] scoped instance (priority := 5000) instAddGroup : AddGroup E := inferInstance
/-- Scoped shortcut for the subtraction and negation inherited from the normed additive group. -/
@[reducible] scoped instance (priority := 5000) instSubNegMonoid : SubNegMonoid E := inferInstance
/-- Scoped shortcut for the negation inherited from the normed additive group. -/
@[reducible] scoped instance (priority := 5000) instNeg : Neg E := inferInstance
/-- Scoped shortcut for the subtraction inherited from the normed additive group. -/
@[reducible] scoped instance (priority := 5000) instSub : Sub E := inferInstance
/--
Scoped shortcut for the additive commutative monoid inherited from the normed additive group.
-/
@[reducible] scoped instance (priority := 5000) instAddCommMonoid : AddCommMonoid E := inferInstance
/-- Scoped shortcut for the additive monoid inherited from the normed additive group. -/
@[reducible] scoped instance (priority := 5000) instAddMonoid : AddMonoid E := inferInstance
/--
Scoped shortcut for the addition and its zero identity inherited from the normed additive
group.
-/
@[reducible] scoped instance (priority := 5000) instAddZeroClass : AddZeroClass E := inferInstance
/-- Scoped shortcut for the addition inherited from the normed additive group. -/
@[reducible] scoped instance (priority := 5000) instAdd : Add E := inferInstance
/-- Scoped shortcut for the zero inherited from the normed additive group. -/
@[reducible] scoped instance (priority := 5000) instZero : Zero E := inferInstance
/-- Scoped shortcut for the pseudometric inherited from the normed additive group. -/
@[reducible] scoped instance (priority := 5000) instPseudoMetricSpace :
    PseudoMetricSpace E := inferInstance
/-- Scoped shortcut for the uniformity inherited from the normed additive group. -/
@[reducible] scoped instance (priority := 5000) instUniformSpace : UniformSpace E := inferInstance
/-- Scoped shortcut for the topology inherited from the normed additive group. -/
@[reducible] scoped instance (priority := 5000) instTopologicalSpace :
    TopologicalSpace E := inferInstance
/-- Scoped shortcut for the norm inherited from the normed additive group. -/
@[reducible] scoped instance (priority := 5000) instNorm : Norm E := inferInstance
/-- Scoped shortcut for the distance inherited from the normed additive group. -/
@[reducible] scoped instance (priority := 5000) instDist : Dist E := inferInstance
variable [v : NormedSpace ℝ E]
include v
/-- Scoped shortcut for the real module inherited from the real normed space. -/
@[reducible] scoped instance (priority := 5000) instModuleReal : Module ℝ E := inferInstance
/--
Scoped shortcut for the distributive real scalar action inherited from the real normed space.
-/
@[reducible] scoped instance (priority := 5000) instDistribMulActionReal :
    DistribMulAction ℝ E := inferInstance
/-- Scoped shortcut for the real scalar action inherited from the real normed space. -/
@[reducible] scoped instance (priority := 5000) instMulActionReal : MulAction ℝ E := inferInstance
/-- Scoped shortcut for the real semigroup action inherited from the real normed space. -/
@[reducible] scoped instance (priority := 5000) instSemigroupActionReal :
    SemigroupAction ℝ E := inferInstance
/-- Scoped shortcut for the real scalar multiplication inherited from the real normed space. -/
@[reducible] scoped instance (priority := 5000) instSMulReal : SMul ℝ E := inferInstance
end

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
/-- Scoped shortcut for the operator-norm additive group on real continuous linear maps. -/
scoped instance (priority := 6000) instNormedAddCommGroupContinuousLinearMapRealId :
    NormedAddCommGroup (E →L[ℝ] F) := inferInstance
/-- Scoped shortcut for the real operator-norm space of continuous linear maps. -/
scoped instance (priority := 6000) instNormedSpaceRealContinuousLinearMapId :
    NormedSpace ℝ (E →L[ℝ] F) := inferInstance

scoped instance (priority := 6000) [CompleteSpace F] :
    CompleteSpace (E →L[ℝ] F) := inferInstance
scoped instance (priority := 6000) [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    FiniteDimensional ℝ (E →L[ℝ] F) := inferInstance

variable {ι : Type*} [Fintype ι]
/-- Scoped shortcut for the operator-norm additive group on real continuous alternating maps. -/
scoped instance (priority := 6000) instNormedAddCommGroupContinuousAlternatingMapReal :
    NormedAddCommGroup (E [⋀^ι]→L[ℝ] F) := inferInstance
/-- Scoped shortcut for the real operator-norm space of continuous alternating maps. -/
scoped instance (priority := 6000) instNormedSpaceRealContinuousAlternatingMap :
    NormedSpace ℝ (E [⋀^ι]→L[ℝ] F) := inferInstance
scoped instance (priority := 6000) [CompleteSpace F] :
    CompleteSpace (E [⋀^ι]→L[ℝ] F) := inferInstance
end

end Yamabe.NormedInstances

end

end

end ExoticFourSphere
