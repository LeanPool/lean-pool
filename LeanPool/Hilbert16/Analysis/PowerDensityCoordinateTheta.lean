/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FieldSimp

/-! Analytic detail of the Melnikov density, source §2.3, lines 243–249 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`. -/

@[expose] public section

noncomputable section
open Set Filter
open Asymptotics
open scoped Topology ContDiff
namespace Hilbert16.Analysis

/-- A regular inward change of coordinate preserves the endpoint power order.
The new quotient tends to `L / (d * d^p)`, where `d = ψ'(0) > 0`. -/
theorem powerDensity_coordinateTheta (h ψ : ℝ → ℝ) (p L : ℝ)
    (hL : L ≠ 0) (hlim : Tendsto (fun r ↦ h r / r ^ p) (𝓝[>] 0) (𝓝 L))
    (hψ : ContDiffAt ℝ ∞ ψ 0) (hψ0 : ψ 0 = 0) (hd : 0 < deriv ψ 0) :
    (fun r ↦ h r / |deriv ψ r|) =Θ[𝓝[>] 0] (fun r ↦ (ψ r) ^ p) := by
  have hψd := (hψ.differentiableAt (by simp)).hasDerivAt
  have hq : Tendsto (fun r ↦ ψ r / r) (𝓝[>] 0) (𝓝 (deriv ψ 0)) := by
    simpa [hψ0, div_eq_mul_inv, mul_comm] using hψd.tendsto_slope_zero_right
  have hder : ContinuousAt (deriv ψ) 0 := by
    exact (hψ.derivWithin (m := ∞) (by simp)).continuousAt
  have hderlim : Tendsto (fun r ↦ |deriv ψ r|) (𝓝[>] 0) (𝓝 (deriv ψ 0)) := by
    simpa [abs_of_pos hd] using hder.abs.tendsto.mono_left nhdsWithin_le_nhds
  have H := hlim.div (hderlim.mul (hq.rpow_const (Or.inl hd.ne')))
    (mul_ne_zero hd.ne' (ne_of_gt (Real.rpow_pos_of_pos hd p)))
  have H' : Tendsto (fun r ↦ (h r / |deriv ψ r|) / (ψ r) ^ p)
      (𝓝[>] 0) (𝓝 (L / (deriv ψ 0 * (deriv ψ 0) ^ p))) := by
    apply H.congr'
    have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < ψ r / r :=
      hq.eventually (eventually_gt_nhds hd)
    filter_upwards [self_mem_nhdsWithin, hpos] with r hr hpr
    have hr0 : 0 < r := hr
    have hψr : 0 < ψ r := (div_pos_iff_of_pos_right hr0).mp hpr
    change h r / r ^ p / (|deriv ψ r| * (ψ r / r) ^ p) = _
    rw [Real.div_rpow hψr.le hr0.le]
    have hrp := ne_of_gt (Real.rpow_pos_of_pos hr0 p)
    field_simp
  exact (isTheta_of_div_tendsto_nhds_ne_zero H'
    (div_ne_zero hL (mul_ne_zero hd.ne' (ne_of_gt (Real.rpow_pos_of_pos hd p))))).symm

end Hilbert16.Analysis
