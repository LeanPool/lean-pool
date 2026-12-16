/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.PowDeduce
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Real-length power bounds from the tangent inequality -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem powFluc_differentiable_slopeCost (μ : PtNorm 1) {α : ℝ}
    (hC1 : IsC1HolderOnCircle μ α) : Differentiable ℝ (slopeCost μ) := by
  intro t
  have hchart : (fun s : ℝ => pt2 1 s) = fun s => pt2 1 0 + s • pt2 0 1 := by
    funext s
    apply ptCoord_injective
    funext k
    rw [ptCoord_add, ptCoord_smul]
    cases k <;> simp [ptCoord, pt2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hne : pt2 1 t ≠ 0 := by
    intro h
    have hh := congrFun (congrArg ptCoord h) none
    change (1 : ℝ) = 0 at hh
    exact one_ne_zero hh
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => pt2 1 s) t := by
    rw [hchart]
    fun_prop
  exact (hC1.1 _ hne).comp t hdiff

/-- The exponent induced by the tangent bound, in the form used for the tail estimate. -/
theorem powFluc_exponent (p : ℝ) (hp : 2 ≤ p) :
    0 < 1 / (4 * p - 2) ∧ 1 / (4 * p - 2) ≤ 1 / 6 ∧
      (p - 1) / (2 * p - 1) = 1 / 2 - 1 / (4 * p - 2) := by
  have hd : 0 < 4 * p - 2 := by linarith
  refine ⟨one_div_pos.mpr hd, one_div_le_one_div_of_le (by norm_num) (by linarith), ?_⟩
  have hd' : 0 < 2 * p - 1 := by linarith
  have he : 4 * p - 2 = 2 * (2 * p - 1) := by ring
  apply (div_eq_iff hd'.ne').mpr
  rw [sub_mul, he, mul_comm 2 (2 * p - 1), div_mul_eq_div_div_swap,
    div_mul_cancel₀ _ hd'.ne']
  ring

/-- The same constant and exponent control the real-length scale and its envelope. -/
theorem powFluc_scales_of_tangent (μ : PtNorm 1) (p c α : ℝ) (hp : 2 ≤ p) (hc : 0 < c)
    (hC1 : IsC1HolderOnCircle μ α)
    (htangent : ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, |u| ≤ 1 →
      c * |u| ^ p ≤ slopeCost μ (t + u) - slopeCost μ t - deriv (slopeCost μ) t * u) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r : ℝ, 1 ≤ r →
      scaleR μ r t ≤ C * r ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2)) ∧
      envelopeB μ (1 / 10) 1 r t ≤ C * r ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2)) := by
  obtain ⟨C, hC, hR⟩ :=
    pow_scaleR_le_rpow_of_tangent μ p c hp hc (powFluc_differentiable_slopeCost μ hC1) htangent
  let β := (1 : ℝ) / 2 - 1 / (4 * p - 2)
  obtain ⟨_, hξ, hβ⟩ := powFluc_exponent p hp
  have hρ : (1 : ℝ) / 10 ≤ β := by dsimp [β]; linarith
  rw [hβ] at hR
  refine ⟨C, hC, fun t ht r hr => ⟨hR t ht r hr, ?_⟩⟩
  apply envelopeB_le_of_forall μ hr t
  intro m hm hmr
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  have hr₀ : 0 < r := hm₀.trans_le hmr
  have hratio : 1 ≤ r / m := (le_div_iff₀ hm₀).2 (by simpa only [one_mul] using hmr)
  rw [scaleRA_one]
  calc
    (r / m) ^ ((1 : ℝ) / 10) * scaleR μ m t
        ≤ (r / m) ^ ((1 : ℝ) / 10) * (C * m ^ β) :=
          mul_le_mul_of_nonneg_left (hR t ht m hm) (by positivity)
    _ ≤ (r / m) ^ β * (C * m ^ β) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hratio hρ) (by positivity)
    _ = C * r ^ β := by
          rw [mul_left_comm, ← Real.mul_rpow (by positivity : 0 ≤ r / m) hm₀.le,
            div_mul_cancel₀ _ hm₀.ne']

end FPPLattice
