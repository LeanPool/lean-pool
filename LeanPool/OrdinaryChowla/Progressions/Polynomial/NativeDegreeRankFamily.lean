/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.SourceUnitCover

/-! # Native Degree Rank Family -/

@[expose] public section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

/-- Family of normalized polynomial orbits with a common unit vertical observable. -/
structure NativeDegreeRankFamily (s r : ℕ) (A : Type*) (p : ℝ) where
  /-- Underlying rational Lie algebra of the shared nilmanifold. -/
  L : Type
  /-- Lie ring structure on the underlying space `L`. -/
  [lie : LieRing L]
  /-- Rational Lie algebra structure for the common model. -/
  [algebra : LieAlgebra ℚ L]
  /-- Dimension of the common rational nilmanifold model. -/
  dim : ℕ
  /-- Topology on the realification of the common Lie algebra. -/
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  /-- Filtered nilmanifold shared by all members of the family. -/
  model : RationalFilteredNilmanifold L s dim
  /-- Refinement of the model filtration with top-degree rank bound `r`. -/
  rank : model.DegreeRankStructure r
  complexity : rank.ComplexityLE p
  /-- Normalized one-variable polynomial orbit assigned to each parameter in `A`. -/
  orbit : A → model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)
  normalized : ∀ a, model.filtration.realification.polynomialOrbitEval (fun _ => 1) 0 (orbit a) = 1
  /-- Number of complex coordinates of the unit vertical observable. -/
  outputDim : ℕ
  output_pos : 0 < outputDim
  output_bound : (outputDim : ℝ) ≤ Real.exp p
  /-- Unit observable transforming vertically under the real subgroup of degree `s` and rank
  `r`. -/
  vertical : model.UnitVerticalObservable (rank.realSubgroup s r) (Fin outputDim) p

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff

namespace NativeDegreeRankFamily

variable {s r : ℕ} {A : Type*} {p q : ℝ} (W : NativeDegreeRankFamily s r A p)

/-- Evaluate coordinate `i` of the observable along orbit `a` at integer time `n`. -/
noncomputable def eval (i : Fin W.outputDim) (a : A) (n : ℤ) : ℂ :=
  W.vertical.observable i (QuotientGroup.mk
    (W.model.filtration.realification.polynomialOrbitEval (fun _ => 1) (fun _ => n) (W.orbit a)))

/-- Evaluate the family at the integer supplied by `ZMod.val`. -/
noncomputable def evalCyclic (N : ℕ) (i : Fin W.outputDim) (a : A) (n : ZMod N) : ℂ :=
  W.eval i a (n.val : ℤ)

theorem unit_eval (a : A) (n : ℤ) : ∑ i, ‖W.eval i a n‖ ^ 2 = 1 := W.vertical.unit _

theorem norm_eval (i : Fin W.outputDim) (a : A) (n : ℤ) : ‖W.eval i a n‖ ≤ 1 := W.vertical.norm i _

theorem orbit_rank_normalized (a : A) :
    W.rank.filtration.realification.associatedDegree.polynomialOrbitEval (fun _ : Unit => 1) 0
      (W.rank.orbitEquiv (fun _ : Unit => 1) (W.orbit a)) = 1 := by
  rw [W.rank.orbitEquiv_eval]
  exact W.normalized a

/-- Regard the family as satisfying the larger complexity bound `q`. -/
noncomputable def mono (hpq : p ≤ q) : NativeDegreeRankFamily s r A q :=
  { W with
    complexity := W.complexity.mono W.rank hpq
    output_bound := W.output_bound.trans (Real.exp_le_exp.mpr hpq)
    vertical := W.vertical.mono hpq }

theorem mono_eval (hpq : p ≤ q) (i : Fin W.outputDim) (a : A) (n : ℤ) :
    (W.mono hpq).eval i a n = W.eval i a n := rfl

end NativeDegreeRankFamily

end Erdos3

end

end OAI
