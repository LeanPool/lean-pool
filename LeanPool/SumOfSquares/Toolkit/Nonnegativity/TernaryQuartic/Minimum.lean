/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Ternary quartics: subtracting a multiple of a positive form

* `SoS.TernaryQuartic.exists_mul_le_eq_of_isHomogeneous`: for forms `D ≥ 0` and `P` of the same
  degree in finitely many indeterminates, with `P > 0` away from `0`, the least value `c ≥ 0` of
  `D / P` on the unit sphere (of the sup norm) has `c P ≤ D` everywhere, by homogeneity, with
  equality at some point `x₀ ≠ 0`.

Used three times in the proof of Hilbert's theorem on ternary quartics
(`SoS.isSumSq_ternary_quartic`), each time to make a nonnegative form vanish at a new point.
-/

@[expose] public section

namespace SoS.TernaryQuartic

open MvPolynomial

/-- Every vector is a nonnegative multiple of a unit vector, given that one exists. -/
private theorem exists_nonneg_smul_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u₀ : E} (hu₀ : ‖u₀‖ = 1) (x : E) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ u : E, ‖u‖ = 1 ∧ x = t • u := by
  by_cases hx : x = 0
  · exact ⟨0, le_rfl, u₀, hu₀, by simp [hx]⟩
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  refine ⟨‖x‖, norm_nonneg x, ‖x‖⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx']
  · rw [smul_smul, mul_inv_cancel₀ hx', one_smul]

/-- For forms `D ≥ 0` and `P` of degree `k`, with `P > 0` away from `0`, some `c ≥ 0` has
`c P ≤ D` on `ℝⁿ`, with equality at some `x₀ ≠ 0`. -/
theorem exists_mul_le_eq_of_isHomogeneous {σ : Type*} [Finite σ] [Nonempty σ]
    {D P : MvPolynomial σ ℝ} {k : ℕ} (hD : D.IsHomogeneous k) (hP : P.IsHomogeneous k)
    (hDnn : ∀ x, 0 ≤ eval x D) (hP0 : ∀ x, x ≠ 0 → 0 < eval x P) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ x, c * eval x P ≤ eval x D) ∧
      ∃ x₀, x₀ ≠ 0 ∧ eval x₀ D = c * eval x₀ P := by
  classical
  obtain ⟨_⟩ := nonempty_fintype σ
  obtain ⟨i⟩ := ‹Nonempty σ›
  have hS0 : ∀ u ∈ Metric.sphere (0 : σ → ℝ) 1, 0 < eval u P := fun u hu ↦
    hP0 u (by rintro rfl; simp at hu)
  have hcont : ContinuousOn (fun x ↦ eval x D / eval x P) (Metric.sphere (0 : σ → ℝ) 1) :=
    (continuous_eval D).continuousOn.div (continuous_eval P).continuousOn
      fun u hu ↦ (hS0 u hu).ne'
  have hi : ‖(Pi.single i 1 : σ → ℝ)‖ = 1 := by rw [Pi.norm_single, norm_one]
  obtain ⟨x₀, hx₀, hmin⟩ :=
    (isCompact_sphere (0 : σ → ℝ) 1).exists_isMinOn ⟨_, mem_sphere_zero_iff_norm.2 hi⟩ hcont
  have hle : ∀ u ∈ Metric.sphere (0 : σ → ℝ) 1,
      eval x₀ D / eval x₀ P * eval u P ≤ eval u D := fun u hu ↦
    (le_div_iff₀ (hS0 u hu)).1 (isMinOn_iff.1 hmin u hu)
  refine ⟨eval x₀ D / eval x₀ P, div_nonneg (hDnn x₀) (hS0 x₀ hx₀).le, fun x ↦ ?_, x₀,
    fun h ↦ by simp [h] at hx₀, (div_mul_cancel₀ _ (hS0 x₀ hx₀).ne').symm⟩
  obtain ⟨t, ht, u, hu, rfl⟩ := exists_nonneg_smul_norm_eq_one hi x
  rw [hD.eval_smul, hP.eval_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hle u (mem_sphere_zero_iff_norm.2 hu)) (pow_nonneg ht k)

end SoS.TernaryQuartic
