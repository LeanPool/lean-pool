/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Geometry
public import LeanPool.OrdinaryChowla.Direct.Observable

/-! # Freezing the observable on one native model -/

@[expose] public section
open OAI.Erdos3 Real
open scoped TensorProduct

namespace Chowla.Direct.Geometry

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} (D : Geometry s d) (q : ℝ)

/-- The finite set of actual observables approximates uniformly at
every group point, hence along every polynomial orbit simultaneously. -/
theorem freeze (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ S : Finset (D.Observable q),
      ∀ a : D.Observable q, ∃ b ∈ S, ∀ g n, ‖word a g n - word b g n‖ ≤ ε := by
  let := D.model.metricSpace
  let F (a : D.Observable q) := a.val.observable
  have hunit (a : D.Observable q) (x : D.model.Space) : ‖F a x‖ ≤ 1 :=
    (a.val.norm_le x).trans (by exact_mod_cast a.property.2)
  have hlip (a : D.Observable q) (x y : D.model.Space) :
      ‖F a x - F a y‖ ≤ exp q * dist x y := by
    rw [← dist_eq_norm]
    have hb := RationalFilteredNilmanifold.Niltest.observable_budget a.property.1
    have hK : (a.val.lipBound : ℝ) ≤ exp q :=
      (le_add_of_nonneg_left (by positivity)).trans hb
    exact (a.val.lipschitz.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hK dist_nonneg)
  obtain ⟨S, hS⟩ := @finite_observables D.model.Space (D.Observable q)
    D.model.metricSpace.toPseudoMetricSpace D.model.space_compact F (exp q)
    (exp_pos _).le hunit hlip ε hε hε1
  refine ⟨S, fun a => ?_⟩
  obtain ⟨b, hb, he⟩ := hS a
  exact ⟨b, hb, fun g n => he (QuotientGroup.mk
    (D.model.filtration.realification.polynomialOrbitEval
      (fun _ : Unit => 1) (fun _ => n) g))⟩

end Chowla.Direct.Geometry
