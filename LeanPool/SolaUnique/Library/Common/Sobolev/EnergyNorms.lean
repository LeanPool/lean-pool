/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.MeanInequalities

/-!
# Sobolev norm bounds and Young's inequality
-/

public section

namespace PLaplace

section

open MeasureTheory Filter Topology
open scoped ContDiff
variable {n : ℕ}

/-- The graph norm of a Sobolev element is at most the sum of its value and gradient norms. -/
theorem sobolev_norm_le_add {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (w : SobolevSpace Ω p) : ‖w‖ ≤ ‖w.value‖ + ‖w.grad‖ := by
  set u0 : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) := 0
  set G0 : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
    (volume.restrict (Ω : Set (Fin n → ℝ))) := 0
  have h : w.1 = WithLp.toLp (ENNReal.ofReal p) (w.value, G0) +
      WithLp.toLp (ENNReal.ofReal p) (u0, w.grad) := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  calc ‖w‖ = ‖w.1‖ := rfl
    _ ≤ ‖WithLp.toLp (ENNReal.ofReal p) (w.value, G0)‖ +
        ‖WithLp.toLp (ENNReal.ofReal p) (u0, w.grad)‖ := by
      rw [h]
      exact norm_add_le _ _
    _ = ‖w.value‖ + ‖w.grad‖ := by rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

/-- The value norm of a Sobolev element is at most its graph norm. -/
theorem sobolev_norm_value_le {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (w : SobolevSpace Ω p) : ‖w.value‖ ≤ ‖w‖ :=
  WithLp.norm_fst_le (x := w.1)

end

section

open MeasureTheory Filter Topology

/-- Young's inequality with weight `ε` on the `P`-th power: `a b ≤ ε a^P + K b^Q`. -/
theorem young_mul_le_with_constant {P Q : ℝ} (hPQ : P.HolderConjugate Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * b ≤ ε * a ^ P + K * b ^ Q := by
  have hP : 0 < P := hPQ.pos
  have hQ : 0 < Q := hPQ.symm.pos
  obtain ⟨t, ht, htP⟩ : ∃ t : ℝ, 0 < t ∧ t ^ P = ε * P :=
    ⟨(ε * P) ^ P⁻¹, by positivity, Real.rpow_inv_rpow (by positivity) hP.ne'⟩
  refine ⟨(t ^ Q)⁻¹ * Q⁻¹, by positivity, fun a b ha hb => ?_⟩
  have hy := Real.young_inequality_of_nonneg (mul_nonneg ht.le ha) (div_nonneg hb ht.le) hPQ
  rw [Real.mul_rpow ht.le ha, htP, Real.div_rpow hb ht.le] at hy
  have e1 : t * a * (b / t) = a * b := by field_simp
  have e2 : ε * P * a ^ P / P = ε * a ^ P := by field_simp
  have e3 : b ^ Q / t ^ Q / Q = (t ^ Q)⁻¹ * Q⁻¹ * b ^ Q := by ring
  rw [e1, e2, e3] at hy
  exact hy

end

end PLaplace

end
