/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NativeOrbitMean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cor3 Native Width Ball Geometry -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise InnerProductSpace Topology

namespace C181Broader

/-- A physical body with interior has strictly positive true mean width.
An actual interior ball gives the same uniform antipodal lower bound
in every true unit direction. -/
theorem cor3_native_mean_width_radius_pos {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (iA : (interior A).Nonempty) :
    0 < cor3NativeMeanWidth A / 2 := by
  let : IsProbabilityMeasure (cor3NativeSphereLaw d) := cor3_native_sphere_law_probability hd
  obtain ⟨p, hp⟩ := iA
  obtain ⟨t, ht, b⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have nA : A.Nonempty := ⟨p, interior_subset hp⟩
  let r := t / 2
  have hr : 0 < r := half_pos ht
  have hsmall : r < t := half_lt_self ht
  have hC := (cor3_native_support_lipschitz A hA nA).choose_spec.continuous
  have hW : Continuous (fun y : Cor3NativeSphere d => cor3NativeDirectionalWidth A y) :=
    (hC.comp continuous_subtypeVal).add (hC.comp continuous_subtypeVal.neg)
  have hI : Integrable (fun y : Cor3NativeSphere d => cor3NativeDirectionalWidth A y)
      (cor3NativeSphereLaw d) := hW.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hlow (y : Cor3NativeSphere d) : 2 * r ≤ cor3NativeDirectionalWidth A y := by
    let z : PhysicalSpace d := y
    have hz : ‖z‖ = 1 := (dist_zero_right z).symm.trans y.property
    have hy (v : PhysicalSpace d) (hv : ‖v‖ = 1) : p + r • v ∈ A := by
      apply interior_subset
      apply b
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hr.le, hv, mul_one]
      exact hsmall
    obtain ⟨_, _, _, h₁⟩ := cor3_native_body_support_attained A hA nA z
    obtain ⟨_, _, _, h₂⟩ := cor3_native_body_support_attained A hA nA (-z)
    have he (v : PhysicalSpace d) (hv : ‖v‖ = 1) : inner ℝ (p + r • v) v = inner ℝ p v + r := by
      simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_mul_norm, hv,
        mul_one]
    have e₁ := h₁ (p + r • z) (hy z hz)
    have e₂ := h₂ (p + r • (-z)) (hy (-z) (by rw [norm_neg, hz]))
    rw [he z hz] at e₁
    rw [he (-z) (by rw [norm_neg, hz]), inner_neg_right] at e₂
    change 2 * r ≤ cor3NativeBodySupport A z + cor3NativeBodySupport A (-z)
    linarith
  have hMass := integral_mono (integrable_const (2 * r)) hI hlow
  rw [integral_const, probReal_univ, one_smul] at hMass
  unfold cor3NativeMeanWidth
  linarith

/-- The exact weighted first strict pair of A and its orthogonal image
has the original spherical mean width, with no volume-radius replacement. -/
theorem cor3_native_mean_width_half_orthogonal_average {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (nA : A.Nonempty)
    (Q : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) :
    cor3NativeMeanWidth ((1 / 2 : ℝ) • (A + Q '' A)) = cor3NativeMeanWidth A := by
  let : IsProbabilityMeasure (cor3NativeSphereLaw d) := cor3_native_sphere_law_probability hd
  let B := (1 / 2 : ℝ) • (A + Q '' A)
  have hQa : IsCompact (Q '' A) := hA.image Q.continuous
  have hQn : (Q '' A).Nonempty := nA.image _
  have nSum : (A + Q '' A).Nonempty := nA.add hQn
  have hB : IsCompact B := (hA.add hQa).smul _
  have nB : B.Nonempty := nSum.smul_set
  have hx (y : Cor3NativeSphere d) :
      cor3NativeBodySupport B y = (1 / 2 : ℝ) * (cor3NativeBodySupport A y+
        cor3NativeBodySupport A (Q.symm y)) := by
    rw [show B = (1 / 2 : ℝ) • (A + Q '' A) from rfl,
      cor3_native_body_support_smul _ (hA.add hQa) nSum _ (by norm_num),
      cor3_native_body_support_add A _ hA nA hQa hQn, cor3_native_support_orthogonal_image]
  have hC := (cor3_native_support_lipschitz A hA nA).choose_spec.continuous
  have h₁ : Integrable (fun y : Cor3NativeSphere d => cor3NativeBodySupport A y)
      (cor3NativeSphereLaw d) :=
    (hC.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun y : Cor3NativeSphere d => cor3NativeBodySupport A (Q.symm y))
      (cor3NativeSphereLaw d) :=
    (hC.comp (Q.symm.continuous.comp continuous_subtypeVal)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change cor3NativeMeanWidth B = _
  apply (div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0)).1
  rw [cor3_native_half_mean_width_support hd B hB nB,
    cor3_native_half_mean_width_support hd A hA nA]
  simp_rw [hx]
  rw [integral_const_mul, integral_add h₁ h₂, cor3_native_support_spherical_integral_isometry]
  ring

end C181Broader
