/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.CutoffNotation

/-! # Growth -/

@[expose] public section

/-!
# Growth of the mollified spatial insertion

R, `pf_uxeps1` and `moll_Dmom`: differentiate the compactly supported
convolution, and sum its polynomial bounds along the Hamiltonian.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.Moments

/-- The derivative of a smoothed coordinate is the convolution with the
kernel derivative; R, `pf_uxeps1`. -/
theorem smoothed_hasDerivAt {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (i : Fin (n + 1)) (t : ℝ) :
    HasDerivAt ((smoothedModel M φ ε).val i)
      (noiseε M φ ε i t) t := by
  let e : PositiveReal := ⟨ε.val, ε.property.1⟩
  -- Use the fixed compact-kernel formula before differentiating.
  have hf : (fun t => (smoothedModel M φ ε).val i t) =
      (fun t => ∫ r, StationaryOneLevel.smoothingIntegrand φ.toFun e
        (fun (_ : Fin 2) u => M.val.val i u) 0 t r) := by
    funext t
    exact (mollification_change_variable M.val.val i φ.toFun
      (mollifier_domain φ) e t).2.2.symm
  have hd := (StationaryOneLevel.continuous_mollification_provider φ.toFun
    (mollifier_domain φ) e).2.2.2 (fun _ => M.val.val i) 0 t
  rw [← hf] at hd
  exact hd.differentiableAt.hasDerivAt

/-- The smoothed noise is continuous in space; R, `pf_uxeps1`. -/
theorem continuous_noise {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale) (i : Fin (n + 1)) :
    Continuous (noiseε M φ ε i) := by
  let e : PositiveReal := ⟨ε.val, ε.property.1⟩
  have hd := (StationaryOneLevel.continuous_mollification_provider φ.toFun
    (mollifier_domain φ) e).2.2.1
  have hc := (continuous_apply (0 : Fin 2)).comp
    (hd.comp ((continuous_const (y := fun _ : Fin 2 => M.val.val i)).prodMk continuous_id))
  have he (t : ℝ) : noiseε M φ ε i t =
      ∫ r, StationaryOneLevel.slopeIntegrand φ.toFun e
        (fun (_ : Fin 2) u => M.val.val i u) 0 t r := by
    have hf : (fun t => (smoothedModel M φ ε).val i t) =
        (fun t => ∫ r, StationaryOneLevel.smoothingIntegrand φ.toFun e
          (fun (_ : Fin 2) u => M.val.val i u) 0 t r) := by
      funext u
      exact (mollification_change_variable M.val.val i φ.toFun
        (mollifier_domain φ) e u).2.2.symm
    have h := (StationaryOneLevel.continuous_mollification_provider φ.toFun
      (mollifier_domain φ) e).2.2.2 (fun _ => M.val.val i) 0 t
    rw [← hf] at h
    exact h.deriv
  change Continuous (fun t => ∫ r, StationaryOneLevel.slopeIntegrand φ.toFun e
    (fun (_ : Fin 2) u => M.val.val i u) 0 t r) at hc
  exact hc.congr (fun t => (he t).symm)

/-- The smoothed noises form a continuous environment; R, `pf_uxeps1`. -/
noncomputable def noiseEnvironment {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale) : Environment n :=
  fun i => ⟨noiseε M φ ε i, continuous_noise M φ ε i⟩

/-- Differentiating the finite Hamiltonian gives its spatial insertion;
R, `app_spder`, Z, `eq:mollified-spatial-derivative`. -/
theorem velocity_eq {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (u : ℝ) (k : Fin (n + 1)) (γ : JumpTimes (n - k.val)) :
    velocityε M φ ε u k γ = H (noiseEnvironment M φ ε) u k γ := by
  have hd (i : Fin (n + 1)) (j : Fin (n - k.val + 1)) :
      HasDerivAt (fun v => (smoothedModel M φ ε).val i (v + jump γ j))
        (noiseε M φ ε i (u + jump γ j)) u := by
    simpa only [Function.comp_def, id_eq, one_mul, mul_one] using
      (smoothed_hasDerivAt M φ ε i (u + jump γ j)).comp u
        ((hasDerivAt_id u).add_const (jump γ j))
  -- Sum the bulk increments and the terminal coordinate derivative.
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin (n - k.val)))) =>
      (hd ⟨k.val + j.val, by omega⟩ j.succ).sub
        (hd ⟨k.val + j.val, by omega⟩ j.castSucc))
  simpa only [velocityε, H, noiseEnvironment, ContinuousMap.coe_mk,
    Pi.sub_apply, Pi.add_apply] using
    ((hd (Fin.last n) (Fin.last (n - k.val))).fun_add hsum).deriv

/-- The insertion is continuous in the jump variables; R, `pf_uxeps1`. -/
theorem continuous_velocity {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (u : ℝ) (k : Fin (n + 1)) : Continuous (velocityε M φ ε u k) := by
  exact (continuous_H (noiseEnvironment M φ ε) u k).congr
    (fun γ => (velocity_eq M φ ε u k γ).symm)

/-- A compactly supported convolution derivative preserves polynomial
growth, with a deterministic constant at fixed scale; R, `pf_uxeps1`. -/
theorem noise_polynomial_bound {n : ℕ} (φ : RealMollifier) (ε : Scale) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β : PositiveReal} (M : PolyModel β n) (i : Fin (n + 1)) (t : ℝ),
      |noiseε M φ ε i t| ≤ C *
        (polynomialBrownianEnvelope ⟨3 / 4, by norm_num, by norm_num⟩ M.val.val).toReal *
          (1 + |t| ^ (3 / 4 : ℝ)) := by
  let e : PositiveReal := ⟨ε.val, ε.property.1⟩
  let d : ℝ → ℝ := fun r => (e.val⁻¹) ^ 2 * deriv φ.toFun (r / e.val)
  obtain ⟨_, _, hdc, hd, _⟩ := StationaryOneLevel.mollifier_kernel_calculus
    φ.toFun (mollifier_domain φ) e
  -- The derivative kernel only sees a fixed bounded translation of the path.
  obtain ⟨R, hR, hs⟩ := hdc.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  let c := 1 + R ^ (3 / 4 : ℝ)
  let C := 1 + c * ∫ r, |d r|
  have hc : 0 < c := by dsimp only [c]; positivity
  have hdi : Integrable (fun r => |d r|) := hd.abs.integrable_of_hasCompactSupport hdc.abs
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro β M i t
  let E := (polynomialBrownianEnvelope ⟨3 / 4, by norm_num, by norm_num⟩ M.val.val).toReal
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have he : noiseε M φ ε i t = ∫ r, d r * M.val.val i (t - r) := by
    have hf : (fun t => (smoothedModel M φ ε).val i t) =
        (fun t => ∫ r, StationaryOneLevel.smoothingIntegrand φ.toFun e
          (fun (_ : Fin 2) u => M.val.val i u) 0 t r) := by
      funext u
      exact (mollification_change_variable M.val.val i φ.toFun
        (mollifier_domain φ) e u).2.2.symm
    have h := (StationaryOneLevel.continuous_mollification_provider φ.toFun
      (mollifier_domain φ) e).2.2.2 (fun _ => M.val.val i) 0 t
    rw [← hf] at h
    have hswap := integral_sub_left_eq_self (fun r => d r * M.val.val i (t - r)) volume t
    exact h.deriv.trans (by
      simpa only [StationaryOneLevel.slopeIntegrand, sub_sub_cancel, d] using hswap)
  have hbound (r : ℝ) (hr : r ∈ tsupport d) :
      |M.val.val i (t - r)| ≤ E * (c * (1 + |t| ^ (3 / 4 : ℝ))) := by
    have hrR : |r| ≤ R := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hs hr
    have hp := (Real.rpow_le_rpow (abs_nonneg _) (abs_sub t r)
      (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans
        ((Real.rpow_add_le_add_rpow (abs_nonneg t) (abs_nonneg r)
          (by norm_num) (by norm_num)).trans
            (add_le_add le_rfl (Real.rpow_le_rpow (abs_nonneg r) hrR (by norm_num))))
    have hpoly : 1 + |t - r| ^ (3 / 4 : ℝ) ≤ c * (1 + |t| ^ (3 / 4 : ℝ)) := by
      dsimp only [c]
      nlinarith only [hp, mul_nonneg (Real.rpow_nonneg hR.le (3 / 4 : ℝ))
        (Real.rpow_nonneg (abs_nonneg t) (3 / 4 : ℝ))]
    exact (polynomial_bound M i (t - r)).trans (mul_le_mul_of_nonneg_left hpoly hE)
  -- Integrate the path bound against the absolute derivative kernel.
  have hi := hdi.mul_const (E * (c * (1 + |t| ^ (3 / 4 : ℝ))))
  have hb := norm_integral_le_of_norm_le
    (f := fun r => d r * M.val.val i (t - r)) hi (Filter.Eventually.of_forall fun r => by
    change |d r * M.val.val i (t - r)| ≤ |d r| * (E * (c * (1 + |t| ^ (3 / 4 : ℝ))))
    by_cases hr : r ∈ tsupport d
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbound r hr) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hr, zero_mul, abs_zero, zero_mul])
  rw [Real.norm_eq_abs, integral_mul_const] at hb
  rw [he]
  have hnon : 0 ≤ E * (1 + |t| ^ (3 / 4 : ℝ)) := by positivity
  dsimp only [C]
  nlinarith only [hb, hnon]

end PathLaws.StationaryOCY.BF.Moments
