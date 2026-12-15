/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileNativeGradedFeasibility
public import LeanPool.C173.C173NativeProfileFiniteResidualMinimum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform linear part of the actual graded fourth-order mixed shift -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem norm_finite_coeff_le (z : ℝ × ℝ × ℝ) (M : ℝ) (hM : ‖z‖ ≤ M) :
    |z.1| ≤ M ∧ |z.2.1| ≤ M ∧ |z.2.2| ≤ M := by
  change max ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖) ≤ M at hM
  simpa only [max_le_iff, Real.norm_eq_abs] using hM

private theorem native_graded_lin_value {α κ T g : ℝ} (hg : 0 < g)
    (D : NativeGraphParams →L[ℝ] F) (z : ℝ × ℝ × ℝ) :
    let va := nativeGraphBasis 0
    let vk := nativeGraphBasis 1
    let vu := nativeGraphBasis 2
    let c := 3 * nativeProfileDarkSpringSlope α κ T
    (g ^ 4)⁻¹ • D (nativeProfileGradedPath α κ T g z-(α, κ, g)) =
      nativeProfileNuisance (D va) (D vu) ((g ^ 2)⁻¹ • (D vk-(c * g) • D va)) z := by
  let va := nativeGraphBasis 0
  let vk := nativeGraphBasis 1
  let vu := nativeGraphBasis 2
  let c := 3 * nativeProfileDarkSpringSlope α κ T
  have hX : nativeProfileGradedPath α κ T g z-(α, κ, g) =
      (z.1 * g ^ 4 - c * g * (z.2.2 * g ^ 2)) • va + (z.2.2 * g ^ 2) • vk + (z.2.1 * g ^ 4)
        • vu := by
    unfold nativeProfileGradedPath
    apply Prod.ext
    · change α-c * g * (z.2.2 * g ^ 2) + z.1 * g ^ 4-α =
        (z.1 * g ^ 4-c * g * (z.2.2 * g ^ 2)) * 1 + (z.2.2 * g ^ 2) * 0 + (z.2.1 * g ^ 4) * 0
      ring
    · apply Prod.ext
      · change κ + z.2.2 * g ^ 2-κ =
          (z.1 * g ^ 4-c * g * (z.2.2 * g ^ 2)) * 0 + (z.2.2 * g ^ 2) * 1 + (z.2.1 * g ^ 4) * 0
        ring
      · change g + z.2.1 * g ^ 4-g =
          (z.1 * g ^ 4-c * g * (z.2.2 * g ^ 2)) * 0 + (z.2.2 * g ^ 2) * 0 + (z.2.1 * g ^ 4) * 1
        ring
  change (g ^ 4)⁻¹ • D (nativeProfileGradedPath α κ T g z-(α, κ, g)) =
    z.1 • D va + z.2.1 • D vu + z.2.2 • ((g ^ 2)⁻¹ • (D vk-(c * g) • D va))
  rw [hX]
  simp only [map_add, map_smul, smul_add, smul_sub, smul_smul]
  have ha : (g ^ 4)⁻¹ * (z.1 * g ^ 4-c * g * (z.2.2 * g ^ 2)) = z.1-z.2.2 * ((g ^ 2)⁻¹ * (c
    * g)) := by
    field_simp [hg.ne']
  have hk : (g ^ 4)⁻¹ * (z.2.2 * g ^ 2) = z.2.2 * (g ^ 2)⁻¹ := by
    field_simp [hg.ne']
  have hu : (g ^ 4)⁻¹ * (z.2.1 * g ^ 4) = z.2.1 := by
    field_simp [hg.ne']
  rw [ha, hk, hu, sub_smul]
  abel

private theorem native_graded_spring_linear_limit {D : ℝ → NativeGraphParams →L[ℝ] F}
    {A A₁ V : F} {c : ℝ}
    (ha₁ : Tendsto (fun g : ℝ ↦ g⁻¹ • (D g (nativeGraphBasis 0)-A)) (𝓝[Ioi 0] 0) (𝓝 A₁))
    (hk₂ : Tendsto (fun g : ℝ ↦ (g ^ 2)⁻¹ • (D g (nativeGraphBasis 1)-(c * g) • A))
      (𝓝[Ioi 0] 0) (𝓝 V)) :
    Tendsto (fun g : ℝ ↦ (g ^ 2)⁻¹ • (D g (nativeGraphBasis 1)-(c * g) • D g (nativeGraphBasis 0)))
      (𝓝[Ioi 0] 0) (𝓝 (V-c • A₁)) := by
  have h := hk₂.sub (tendsto_const_nhds.smul ha₁ : Tendsto
    (fun g : ℝ ↦ c • (g⁻¹ • (D g (nativeGraphBasis 0)-A))) (𝓝[Ioi 0] 0) (𝓝 (c • A₁)))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  change 0 < g at hg
  have hCoeff : c * g⁻¹ = (g ^ 2)⁻¹ * (c * g) := by field_simp [hg.ne']
  simp only [smul_sub, smul_smul, hCoeff]
  abel

/-- With the actual one-dimensional B6 word expansions of the derivative
columns, the weighted linear Taylor term on the literal graded path
converges uniformly for bounded coefficients. The remaining part of
the alternative shift is its genuinely small nonlinear Taylor error. -/
theorem nativeProfile_uniform_graded_linear_part {α κ T : ℝ}
    (D : ℝ → NativeGraphParams →L[ℝ] F) (A U A₁ V : F)
    (ha : Tendsto (fun g : ℝ ↦ D g (nativeGraphBasis 0)) (𝓝[Ioi 0] 0) (𝓝 A))
    (hu : Tendsto (fun g : ℝ ↦ D g (nativeGraphBasis 2)) (𝓝[Ioi 0] 0) (𝓝 U))
    (ha₁ : Tendsto (fun g : ℝ ↦ g⁻¹ • (D g (nativeGraphBasis 0)-A)) (𝓝[Ioi 0] 0) (𝓝 A₁))
    (hk₂ : Tendsto (fun g : ℝ ↦ (g ^ 2)⁻¹ • (D g (nativeGraphBasis 1)-
        (3 * nativeProfileDarkSpringSlope α κ T * g) • A)) (𝓝[Ioi 0] 0) (𝓝 V)) :
    ∀ M ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝[Ioi (0 : ℝ)] 0, ∀ z : ℝ × ℝ × ℝ,
      ‖z‖ ≤ M →
      ‖(g ^ 4)⁻¹ • D g (nativeProfileGradedPath α κ T g z-(α, κ, g)) -
        nativeProfileNuisance A U (V-(3 * nativeProfileDarkSpringSlope α κ T) • A₁) z‖ ≤ ε := by
  intro M ε hε
  let c := 3 * nativeProfileDarkSpringSlope α κ T
  let K := V-c • A₁
  let H (g : ℝ) := (g ^ 2)⁻¹ • (D g (nativeGraphBasis 1)-(c * g) • D g (nativeGraphBasis 0))
  have hH : Tendsto H (𝓝[Ioi 0] 0) (𝓝 K) := native_graded_spring_linear_limit ha₁ hk₂
  let η := ε/(3 * (|M|+1))
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [(Metric.tendsto_nhds.mp ha) η hη,
      (Metric.tendsto_nhds.mp hu) η hη, (Metric.tendsto_nhds.mp hH) η hη,
      self_mem_nhdsWithin] with g hAg hUg hKg hg
  intro z hz
  change 0 < g at hg
  have hc := norm_finite_coeff_le z M hz
  have hMa : 0 ≤ M := (norm_nonneg _).trans hz
  rw [dist_eq_norm] at hAg hUg hKg
  have hLin := native_graded_lin_value (α := α) (κ := κ) (T := T) hg (D g) z
  change ‖(g ^ 4)⁻¹ • D g (nativeProfileGradedPath α κ T g z-(α, κ, g)) -
    nativeProfileNuisance A U K z‖ ≤ ε
  rw [hLin]
  change ‖(z.1 • D g (nativeGraphBasis 0) + z.2.1 • D g (nativeGraphBasis 2) + z.2.2 • H g) -
    (z.1 • A + z.2.1 • U + z.2.2 • K)‖ ≤ ε
  have hSum :
      (z.1 • D g (nativeGraphBasis 0) + z.2.1 • D g (nativeGraphBasis 2) + z.2.2 • H g) -
        (z.1 • A + z.2.1 • U + z.2.2 • K) =
      (z.1 • (D g (nativeGraphBasis 0)-A) + z.2.1 • (D g (nativeGraphBasis 2)-U))+
        z.2.2 • (H g-K) := by simp only [smul_sub]; abel
  rw [hSum]
  have hE1 : ‖z.1 • (D g (nativeGraphBasis 0)-A)‖ ≤ (|M|+1) * η := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hMa]
    exact mul_le_mul (hc.1.trans (le_add_of_nonneg_right zero_le_one)) hAg.le (norm_nonneg
      _) (by positivity)
  have hE2 : ‖z.2.1 • (D g (nativeGraphBasis 2)-U)‖ ≤ (|M|+1) * η := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hMa]
    exact mul_le_mul (hc.2.1.trans (le_add_of_nonneg_right zero_le_one)) hUg.le
      (norm_nonneg _) (by positivity)
  have hE3 : ‖z.2.2 • (H g-K)‖ ≤ (|M|+1) * η := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hMa]
    exact mul_le_mul (hc.2.2.trans (le_add_of_nonneg_right zero_le_one)) hKg.le
      (norm_nonneg _) (by positivity)
  calc
    _ ≤ (|M|+1) * η + (|M|+1) * η + (|M|+1) * η :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hE1 hE2)) hE3)
    _ = ε := by unfold η; field_simp; ring

end C173.Call47
