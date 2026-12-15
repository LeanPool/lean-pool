/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173RootContrastTransfer
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! # The small-likelihood remainder from a first-order density estimate -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C173

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}

/-- The measure of the bad set for the bounded root transfer is controlled
by the deviation of either one of the two densities. -/
theorem root_contrast_bad_measure_le {f g : Ω → ℝ} {p : ℕ} (hp : p ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (hLp : eLpNorm (fun w ↦ f w - 1) p Q ≤ ENNReal.ofReal c) :
    (Q {w | f w < 1/2 ∧ g w < 1/2}).toReal ≤ (2*c)^p := by
  have hε : (ENNReal.ofReal (1/2)) ≠ 0 := by norm_num
  have hεTop : ENNReal.ofReal (1/2) ≠ ∞ := ENNReal.ofReal_ne_top
  have hpos : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp
  have hSub : {w | f w < 1/2 ∧ g w < 1/2} ⊆ {w | ENNReal.ofReal (1/2) ≤ ‖f w-1‖ₑ} := by
    intro w hw
    have h : f w < 1/2 := hw.1
    change ENNReal.ofReal (1/2) ≤ ‖f w-1‖ₑ
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonpos (by linarith only [h])]
    exact ENNReal.ofReal_le_ofReal (by linarith only [h])
  have hMk := meas_ge_le_mul_pow_eLpNorm_eNorm Q hpos (by simp)
    (f := fun w ↦ f w-1) hε (fun h ↦ (hεTop h).elim)
  have hR : (ENNReal.ofReal (1/2))⁻¹ = ENNReal.ofReal (2:ℝ) := by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (1/2 : ℝ))]
    norm_num
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast, hR] at hMk
  have hBound := (measure_mono hSub).trans (hMk.trans
    (show _ ≤ ENNReal.ofReal (2 : ℝ)^p * ENNReal.ofReal c^p by gcongr))
  have hBound' : Q {w | f w < 1/2 ∧ g w < 1/2} ≤ ENNReal.ofReal ((2*c)^p) := by
    rwa [← mul_pow, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ← ENNReal.ofReal_pow
      (by positivity)] at hBound
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*c)^p)] using
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound')

/-- A first-order `Lp` deviation with `p > 2r` makes the exceptional set
negligible after scaling the squared root contrast by `u^(-2r)`. -/
theorem root_contrast_tail_tendsto {f g : ℝ → Ω → ℝ} (r p : ℕ) (hp : 2 * r < p)
    {C : ℝ} (hC : 0 ≤ C)
    (hLp : ∀ᶠ u : ℝ in 𝓝[Set.Ioi 0] 0,
      eLpNorm (fun w ↦ f u w - 1) p Q ≤ ENNReal.ofReal (C * u)) :
    Tendsto (fun u ↦ ((u^r)⁻¹)^2 * (Q {w | f u w < 1/2 ∧ g u w < 1/2}).toReal)
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  have hp₀ : p ≠ 0 := (Nat.zero_le _ |>.trans_lt hp).ne'
  have hU : ∀ᶠ u : ℝ in 𝓝[Set.Ioi 0] 0, 0 < u := self_mem_nhdsWithin
  have hUp : Tendsto (fun u : ℝ ↦ (2*C)^p * u^(p-2*r)) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have hI : Tendsto (fun u : ℝ ↦ u) (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_pow (Nat.sub_ne_zero_of_lt hp), mul_zero] using
      (tendsto_const_nhds (x := (2*C)^p)).mul (hI.pow (p-2*r))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hU, hLp] with u hu h
  have hM := root_contrast_bad_measure_le (g := g u) hp₀ (mul_nonneg hC hu.le) h
  calc
    _ ≤ ((u^r)⁻¹)^2 * (2*(C*u))^p := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    _ = (2*C)^p * u^(p-2*r) := by
      rw [show 2*(C*u) = (2*C)*u by ring, mul_pow,
        show ((u^r)⁻¹)^2 = (u^(2*r))⁻¹ by rw [inv_pow, ← pow_mul, Nat.mul_comm]]
      have hPow : u^p = u^(p-2*r) * u^(2*r) := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hp)]
      rw [hPow]
      field_simp [hu.ne']

end C173
