/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173HierarchyFinal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reading the first physical root tangent from the exact eighth-order Hellinger contact -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace C173.Call47
open Hierarchy

/-- The printed no-half squared Hellinger on the common law is literally
the L² square of the difference of nonnegative representatives with the
actual two RN derivative squares. -/
theorem native_hellinger_eq_norm_sq_of_root {Y : Type*} [MeasurableSpace Y]
    (Q P P' : Measure Y) (f g : Lp ℝ 2 Q)
    (hf : P.rnDeriv Q =ᵐ[Q] fun y ↦ ENNReal.ofReal ((f y) ^ 2))
    (hg : P'.rnDeriv Q =ᵐ[Q] fun y ↦ ENNReal.ofReal ((g y) ^ 2))
    (hf₀ : ∀ᵐ y ∂Q, 0 ≤ f y) (hg₀ : ∀ᵐ y ∂Q, 0 ≤ g y) :
    hierarchySquaredHellinger Q P P' = ‖f-g‖^2 := by
  rw [hierarchySquaredHellinger, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hg, hf₀, hg₀, Lp.coeFn_sub f g] with y hy hz hy₀ hz₀ hd
  change (Real.sqrt ((P.rnDeriv Q y).toReal)-Real.sqrt ((P'.rnDeriv Q y).toReal)) ^ 2 =
    ⟪(f-g) y, (f-g) y⟫_ℝ
  rw [hy, hz, ENNReal.toReal_ofReal (sq_nonneg (f y)), ENNReal.toReal_ofReal (sq_nonneg (g y)),
    Real.sqrt_sq hy₀, Real.sqrt_sq hz₀, real_inner_self_eq_norm_sq, hd, Real.norm_eq_abs, sq_abs]
  rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Finite eighth-order squared contact forces equality of the two
actual first right derivatives; it does not claim an expansion of either
individual law. -/
theorem native_root_tangent_eq_of_eighth_squared_contact {f g : ℝ → F} {x y : F} {c : ℝ}
    (h₀ : f 0 = g 0)
    (hf : HasDerivWithinAt f x (Ioi 0) 0) (hg : HasDerivWithinAt g y (Ioi 0) 0)
    (h : Tendsto (fun t ↦ ‖f t - g t‖ ^ 2 / t ^ 8) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 c)) :
    x = y := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (not_lt.mpr (le_rfl : (0 : ℝ) ≤ 0))).1
    (hf.fun_sub hg)
  have hsSq := hs.norm.pow 2
  have hId : Tendsto (fun t : ℝ ↦ t ^ 6) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa only [id_eq, zero_pow (by decide : (6 : ℕ) ≠ 0)] using
      (tendsto_id'.mpr (nhdsWithin_le_nhds : 𝓝[Ioi (0 : ℝ)] 0 ≤ 𝓝 0)).pow 6
  have hZ : Tendsto (fun t ↦ (‖f t-g t‖^2/t ^ 8) * t ^ 6) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa only [mul_zero] using h.mul hId
  have he : (fun t ↦ ‖slope (fun u ↦ f u-g u) 0 t‖^2) =ᶠ[𝓝[Ioi (0 : ℝ)] 0]
      fun t ↦ (‖f t-g t‖^2/t ^ 8) * t ^ 6 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    rw [slope_def_module, sub_zero, h₀, sub_self, sub_zero, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hp.le)]
    field_simp [hp.ne']
  have hh : ‖x-y‖^2 = 0 := tendsto_nhds_unique (hsSq.congr' he) hZ
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-y)]))

end C173.Call47
