/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.CutoffNotation
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Spatial derivative aux -/

@[expose] public section

/-!
# Pathwise bounds for spatial differentiation

R, `pf_uxeps1`, and pinned ZH-E6 (5a), (39). Compact convolution kernels
give continuous coordinate derivatives with a polynomial envelope. Sublinear
growth then gives an integrable majorant uniformly over bounded starts.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set Filter
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.SpatialDerivative

/-- The smoothed coordinates have continuous derivatives and a shared
polynomial bound; R, `pf_uxeps1`, pinned ZH-E6 (4). -/
theorem coordinate_calculus {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale) :
    ∃ N : Environment n,
      (∀ i t, HasDerivAt ((smoothedModel M φ ε).val i) (N i t) t) ∧
      ∃ A : ℝ, 0 ≤ A ∧
        (∀ i t, |(smoothedModel M φ ε).val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) ∧
        (∀ i t, |N i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) := by
  let e : PositiveReal := ⟨ε.val, ε.property.1⟩
  let hφ := mollifier_domain φ
  let E := (polynomialBrownianEnvelope
    ⟨3 / 4, by norm_num, by norm_num⟩ M.val.val).toReal
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  let s (i : Fin (n + 1)) (t : ℝ) := ∫ r,
    StationaryOneLevel.slopeIntegrand φ.toFun e (fun _ => M.val.val i) 0 t r
  have hs (i : Fin (n + 1)) : Continuous (s i) := by
    exact (continuous_apply (0 : Fin 2)).comp
      (((StationaryOneLevel.continuous_mollification_provider φ.toFun hφ e).2.2.1).comp
        (continuous_const.prodMk continuous_id))
  let N : Environment n := fun i => ⟨s i, hs i⟩
  have hderiv (i : Fin (n + 1)) (t : ℝ) :
      HasDerivAt ((smoothedModel M φ ε).val i) (N i t) t := by
    have he : (fun u => (smoothedModel M φ ε).val i u) = fun u => ∫ r,
        StationaryOneLevel.smoothingIntegrand φ.toFun e (fun _ => M.val.val i) 0 u r := by
      funext u
      exact (mollification_change_variable M.val.val i φ.toFun hφ e u).2.2.symm
    rw [show ((smoothedModel M φ ε).val i : ℝ → ℝ) = _ from he]
    exact (StationaryOneLevel.continuous_mollification_provider φ.toFun hφ e).2.2.2
      (fun _ => M.val.val i) 0 t
  -- Put the differentiated compact kernel on the integration variable.
  let d (r : ℝ) := (e.val⁻¹) ^ 2 * deriv φ.toFun (r / e.val)
  obtain ⟨_, _, hdc, hdcont, _⟩ :=
    StationaryOneLevel.mollifier_kernel_calculus φ.toFun hφ e
  have hdi : Integrable (fun r => |d r|) :=
    (hdcont.integrable_of_hasCompactSupport hdc).abs
  obtain ⟨R, hR, hsupport⟩ := hdc.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  let I := ∫ r, |d r|
  have hI : 0 ≤ I := integral_nonneg fun r => abs_nonneg _
  have hnoise (i : Fin (n + 1)) (t : ℝ) :
      |N i t| ≤ I * E * (1 + R ^ (3 / 4 : ℝ)) * (1 + |t| ^ (3 / 4 : ℝ)) := by
    have he : N i t = ∫ r, d r * M.val.val i (t - r) := by
      have h := integral_sub_left_eq_self (fun r => d r * M.val.val i (t - r)) volume t
      change (∫ r, StationaryOneLevel.slopeIntegrand φ.toFun e
        (fun _ => M.val.val i) 0 t r) = _
      simpa only [StationaryOneLevel.slopeIntegrand, d, sub_sub_cancel] using h
    let D := E * (1 + R ^ (3 / 4 : ℝ)) * (1 + |t| ^ (3 / 4 : ℝ))
    have hb (r : ℝ) (hr : r ∈ tsupport d) : |M.val.val i (t - r)| ≤ D := by
      have hrR : |r| ≤ R := by
        simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hsupport hr
      have hp : |t - r| ^ (3 / 4 : ℝ) ≤ |t| ^ (3 / 4 : ℝ) + R ^ (3 / 4 : ℝ) :=
        (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) (by norm_num)).trans
          ((Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _)
            (by norm_num) (by norm_num)).trans
              (add_le_add le_rfl (Real.rpow_le_rpow (abs_nonneg _) hrR (by norm_num))))
      have hpoly : 1 + |t - r| ^ (3 / 4 : ℝ) ≤
          (1 + R ^ (3 / 4 : ℝ)) * (1 + |t| ^ (3 / 4 : ℝ)) := by
        nlinarith only [hp, mul_nonneg (Real.rpow_nonneg hR.le (3 / 4 : ℝ))
          (Real.rpow_nonneg (abs_nonneg t) (3 / 4 : ℝ))]
      exact (polynomial_bound M i (t - r)).trans
        ((mul_le_mul_of_nonneg_left hpoly hE).trans_eq (by dsimp only [D]; ring))
    have h := norm_integral_le_of_norm_le (f := fun r => d r * M.val.val i (t - r))
      (hdi.mul_const D) (Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hr : r ∈ tsupport d
        · exact mul_le_mul_of_nonneg_left (hb r hr) (abs_nonneg _)
        · rw [image_eq_zero_of_notMem_tsupport hr, abs_zero, zero_mul, zero_mul])
    rw [Real.norm_eq_abs, ← he, integral_mul_const] at h
    exact h.trans_eq (by dsimp only [I, D]; ring)
  obtain ⟨C, hC, hbound⟩ := mollification_polynomial_bound (n := n) φ.toFun hφ
  let A := C * E + I * E * (1 + R ^ (3 / 4 : ℝ))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨N, hderiv, A, hA, ?_, ?_⟩
  · intro i t
    exact ((hbound M.val.val E hE (polynomial_bound M) _ ε.property.2 i t).2).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  · intro i t
    exact (hnoise i t).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg hC.le hE)) (by positivity))

/-- Differentiate the terminal coordinate and each horizontal increment;
Z, `eq:mollified-spatial-derivative`. -/
theorem hamiltonian_hasDerivAt {n : ℕ} (B N : Environment n)
    (hD : ∀ i t, HasDerivAt (B i) (N i t) t)
    (k : Fin (n + 1)) (γ : JumpTimes (n - k.val)) (x : ℝ) :
    HasDerivAt (fun u => H B u k γ) (H N x k γ) x := by
  have hshift (i : Fin (n + 1)) (j : Fin (n - k.val + 1)) :
      HasDerivAt (fun u => B i (u + jump γ j)) (N i (x + jump γ j)) x := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hD i (x + jump γ j)).comp x ((hasDerivAt_id x).add_const (jump γ j))
  exact (hshift _ _).add (HasDerivAt.fun_sum fun j _ => (hshift _ _).sub (hshift _ _))

/-- Exponential terminal decay dominates the weight and its spatial
insertion uniformly on a bounded interval; R, `pf_uxeps1`, ZH-E6 (5a). -/
theorem weighted_velocity_bound {β : PositiveReal} {n : ℕ}
    (B N : Environment n) (A : ℝ) (hA : 0 ≤ A)
    (hB : ∀ i t, |B i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (hN : ∀ i t, |N i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (k : Fin (n + 1)) (R : ℝ) (hR : 0 ≤ R) :
    ∃ g : JumpTimes (n - k.val) → ℝ,
      Integrable g (reference β (n - k.val)) ∧
      ∀ x, |x| ≤ R → ∀ γ ∈ closedSimplex (n - k.val),
        weight β B x k γ * (1 + |H N x k γ|) ≤ g γ := by
  -- Absorb each sublinear polynomial into a quarter of the reference decay.
  obtain ⟨C, _, hC⟩ := uniform_H_linear_bound k A R (1 / 4) hA hR (by norm_num)
  obtain ⟨D, hD, hDb⟩ := H_polynomial_bound k R hR
  let δ := β.val / 4
  have hδ : 0 < δ := div_pos β.property (by norm_num)
  let a := D * A
  have ha : 0 ≤ a := mul_nonneg hD.le hA
  let c := a + a ^ 4 / δ ^ 3
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let g (γ : JumpTimes (n - k.val)) :=
    2 * Real.exp (β.val * C + c) * Real.exp (β.val / 2 * jump γ (Fin.last (n - k.val)))
  have hi : Integrable (fun γ : JumpTimes (n - k.val) =>
      Real.exp (β.val / 2 * jump γ (Fin.last (n - k.val)))) (reference β (n - k.val)) := by
    let B₀ : Environment n := fun _ => 0
    have hb₀ (i : Fin (n + 1)) (t : ℝ) :
        |B₀ i t| ≤ 0 * (1 + |t| ^ (3 / 4 : ℝ)) := by
      simp only [B₀, ContinuousMap.zero_apply, abs_zero, zero_mul, le_refl]
    have h := integrable_exp_tilted_H_of_polynomial β B₀ 0 le_rfl hb₀ 0 k 0
      (β.val / 2) le_rfl (by linarith only [β.property])
    simpa only [zero_mul, add_zero] using h
  refine ⟨g, hi.const_mul _, fun x hx γ hγ => ?_⟩
  let T := jump γ (Fin.last (n - k.val))
  have hT : 0 ≤ T := (jump_bounds hγ _).1
  have hvelocity : |H N x k γ| ≤ c + δ * T := by
    have hb := hDb N A hA hN x hx γ hγ
    have hy := PathLaws.mul_rpow_three_quarters_le a δ T ha hδ hT
    dsimp only [a, c] at hy ⊢
    nlinarith only [hb, hy]
  have hexp : 1 + |H N x k γ| ≤ 2 * Real.exp (c + δ * T) := by
    have h₁ : 1 ≤ Real.exp (c + δ * T) := Real.one_le_exp (by positivity)
    have h₂ : |H N x k γ| ≤ Real.exp (c + δ * T) := by
      linarith only [hvelocity, Real.add_one_le_exp (c + δ * T)]
    linarith only [h₁, h₂]
  have hweight : weight β B x k γ ≤ Real.exp (β.val * C + β.val / 4 * T) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hC B hB x hx γ hγ) β.property.le
    linarith only [h]
  calc
    _ ≤ Real.exp (β.val * C + β.val / 4 * T) *
        (2 * Real.exp (c + δ * T)) :=
      mul_le_mul hweight hexp (by positivity) (Real.exp_nonneg _)
    _ = g γ := by
      dsimp only [g, δ, T]
      rw [mul_left_comm _ 2, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      rw [show β.val * C + β.val / 4 * jump γ (Fin.last (n - k.val)) +
        (c + β.val / 4 * jump γ (Fin.last (n - k.val))) =
        β.val * C + c + β.val / 2 * jump γ (Fin.last (n - k.val)) by ring]

end PathLaws.StationaryOCY.BF.SpatialDerivative
