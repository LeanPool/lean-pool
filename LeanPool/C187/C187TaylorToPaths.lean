/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187GroundBranchTaylor
public import LeanPool.C187.C187ProtectedPhysicalPath
public import Mathlib.Topology.ContinuousMap.Compact

/-! Transfer the normed compact branch estimate to the physical path statement. -/

@[expose] public section

open Set Asymptotics Filter
open scoped Topology

namespace C187.PassB

/-- A norm expansion on the actual restrictions supplies the pointwise estimate
on the same compact. Each compact has its own radius and constant. -/
theorem compactUniformTaylor_of_compactMaps {X : Type*} [TopologicalSpace X]
    {branch : ℝ → X → ℝ} {u b : X → ℝ}
    (h : ∀ (K : Set X) (hK : IsCompact K),
      letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ∃ (F : ℝ → C(K, ℝ)) (U B : C(K, ℝ)),
        (∀ g z, F g z = branch g z.val) ∧
        (∀ z, U z = u z.val) ∧ (∀ z, B z = b z.val) ∧
        HasQuadraticExpansion F U B) :
    HasCompactUniformTaylor branch u b := by
  intro K hK
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨F, U, B, hF, hU, hB, hExp⟩ := h K hK
  obtain ⟨c, hc⟩ := (show (fun g => F g - U - g • B) =O[𝓝 0] (fun g : ℝ => g ^ 2) from hExp).bound
  obtain ⟨r, hr, hrBound⟩ := Metric.eventually_nhds_iff_ball.mp hc
  refine ⟨max 0 c, le_max_left _ _, r, hr, ?_⟩
  intro g hg x hx
  let y : K := ⟨x, hx⟩
  have hg' : g ∈ Metric.ball (0 : ℝ) r := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hg
  have H := ContinuousMap.norm_coe_le_norm (F g - U - g • B) y
  have hpoint : |branch g x - u x - g * b x| ≤ ‖F g - U - g • B‖ := by
    simpa only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      hF, hU, hB, Real.norm_eq_abs, y] using H
  calc
    _ ≤ ‖F g - U - g • B‖ := hpoint
    _ ≤ c * ‖g ^ 2‖ := hrBound g hg'
    _ ≤ max 0 c * |g| ^ 2 := by
      rw [← Real.norm_eq_abs, ← norm_pow]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end C187.PassB
