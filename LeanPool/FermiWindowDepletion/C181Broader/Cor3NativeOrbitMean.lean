/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NativeOrbitSupport
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! # Cor3 Native Orbit Mean -/

public section
noncomputable section
open Set Filter MeasureTheory Function TopologicalSpace
open scoped Pointwise InnerProductSpace Topology

namespace C181Broader

/-- The exact spherical isometry used for measurable invariant
integration, with inverse obtained from the original inverse isometry. -/
@[expose] def cor3NativeSphereHomeo {d : ℕ} (e : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) :
    Cor3NativeSphere d ≃ₜ Cor3NativeSphere d where
  toFun := cor3NativeSphereMap e
  invFun := cor3NativeSphereMap e.symm
  left_inv y := Subtype.ext (e.symm_apply_apply (y : PhysicalSpace d))
  right_inv y := Subtype.ext (e.apply_symm_apply (y : PhysicalSpace d))
  continuous_toFun := cor3_native_sphere_map_continuous e
  continuous_invFun := cor3_native_sphere_map_continuous e.symm

/-- The integral of support is preserved by an actual orthogonal change
of direction in the normalized spherical measure. -/
theorem cor3_native_support_spherical_integral_isometry {d : ℕ}
    (A : Set (PhysicalSpace d)) (e : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) :
    (∫ y : Cor3NativeSphere d, cor3NativeBodySupport A (e y) ∂cor3NativeSphereLaw d) =
    ∫ y : Cor3NativeSphere d, cor3NativeBodySupport A y ∂cor3NativeSphereLaw d :=
  (cor3_native_spherical_law_isometry e).integral_comp (cor3NativeSphereHomeo
    e).measurableEmbedding
    (fun y : Cor3NativeSphere d => cor3NativeBodySupport A y)

/-- The average of the full printed directional widths is exactly
twice the average support, by antipodal spherical invariance. -/
theorem cor3_native_half_mean_width_support {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (nA : A.Nonempty) :
    cor3NativeMeanWidth A / 2 =
      ∫ y : Cor3NativeSphere d, cor3NativeBodySupport A y ∂cor3NativeSphereLaw d := by
  let : IsProbabilityMeasure (cor3NativeSphereLaw d) := cor3_native_sphere_law_probability hd
  let f (y : Cor3NativeSphere d) := cor3NativeBodySupport A y
  let e : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d := LinearIsometryEquiv.neg ℝ
  have hC := (cor3_native_support_lipschitz A hA nA).choose_spec.continuous
  have h₁ : Integrable f (cor3NativeSphereLaw d) :=
    (hC.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace f)
  have h₂ : Integrable (fun y : Cor3NativeSphere d => cor3NativeBodySupport A (-y.val))
      (cor3NativeSphereLaw d) :=
    (hC.comp continuous_subtype_val.neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have antif := cor3_native_support_spherical_integral_isometry A e
  change (∫ y : Cor3NativeSphere d, cor3NativeBodySupport A (-y.val) ∂cor3NativeSphereLaw d) = _
    at antif
  unfold cor3NativeMeanWidth cor3NativeDirectionalWidth
  rw [integral_add h₁ h₂, antif]
  ring

/-- The actual inverse-action Haar mean of support is the same at
every true spherical direction; left Haar invariance suffices. -/
theorem cor3_native_orbit_support_integral_const {d : ℕ}
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (nA : A.Nonempty)
    (y z : Cor3NativeSphere d) :
    (∫ Q, cor3NativeOrbitContinuousSupport A hA nA Q y ∂cor3NativeRotationLaw d) =
    ∫ Q, cor3NativeOrbitContinuousSupport A hA nA Q z ∂cor3NativeRotationLaw d := by
  obtain ⟨R, hR⟩ := cor3_native_rotation_sphere_transitive y z
  let f (Q : Cor3NativeOrthogonal d) := cor3NativeOrbitContinuousSupport A hA nA Q y
  have hE := (measurePreserving_mul_left (cor3NativeRotationLaw d) R⁻¹).integral_comp
    (MeasurableEquiv.mulLeft R⁻¹).measurableEmbedding f
  refine hE.symm.trans (integral_congr_ae (Eventually.of_forall (fun Q => ?_)))
  change cor3NativeBodySupport A (cor3NativeRotationEquiv d (R⁻¹ * Q)⁻¹ y) =
    cor3NativeBodySupport A (cor3NativeRotationEquiv d Q⁻¹ z)
  rw [mul_inv_rev, inv_inv, map_mul]
  change cor3NativeBodySupport A (cor3NativeRotationEquiv d Q⁻¹
    (cor3NativeRotationEquiv d R y)) = _
  rw [hR]

/-- The exact joint compact O(d)–sphere integration gives a constant
support profile whose value is one half of the original mean width.
This identifies the manuscript's radius before quadrature. -/
theorem cor3_native_orbit_support_integral_eq_half_width {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (nA : A.Nonempty)
    (y : Cor3NativeSphere d) :
    (∫ Q, cor3NativeOrbitContinuousSupport A hA nA Q y ∂cor3NativeRotationLaw d) =
    cor3NativeMeanWidth A / 2 := by
  let : IsProbabilityMeasure (cor3NativeSphereLaw d) := cor3_native_sphere_law_probability hd
  let G (Q : Cor3NativeOrthogonal d) (z : Cor3NativeSphere d) :=
    cor3NativeOrbitContinuousSupport A hA nA Q z
  have hCont : Continuous (uncurry G) := by
    exact continuous_eval.comp
      (((cor3_native_orbit_support_continuous A hA nA).comp continuous_fst).prodMk continuous_snd)
  have hInt : Integrable (uncurry G) ((cor3NativeRotationLaw d).prod (cor3NativeSphereLaw d)) :=
    hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let B : ℝ := ∫ Q, G Q y ∂cor3NativeRotationLaw d
  have hl : ∀ z : Cor3NativeSphere d, (∫ Q, G Q z ∂cor3NativeRotationLaw d) = B :=
    fun z => cor3_native_orbit_support_integral_const A hA nA z y
  have hr (Q : Cor3NativeOrthogonal d) :
      (∫ z, G Q z ∂cor3NativeSphereLaw d) = cor3NativeMeanWidth A / 2 :=
    (cor3_native_support_spherical_integral_isometry A (cor3NativeRotationEquiv d Q⁻¹)).trans
      (cor3_native_half_mean_width_support hd A hA nA).symm
  change B = _
  calc
    B = ∫ z, ∫ Q, G Q z ∂cor3NativeRotationLaw d ∂cor3NativeSphereLaw d := by
      simp_rw [hl, integral_const, probReal_univ, one_smul]
    _ = ∫ Q, ∫ z, G Q z ∂cor3NativeSphereLaw d ∂cor3NativeRotationLaw d :=
      (integral_integral_swap hInt).symm
    _ = _ := by simp_rw [hr, integral_const, probReal_univ, one_smul]

end C181Broader
