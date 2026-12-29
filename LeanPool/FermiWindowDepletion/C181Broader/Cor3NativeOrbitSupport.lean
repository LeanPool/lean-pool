/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NativeOrthogonalHaar
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NativeMeanWidth
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.CompactOpen

/-! # Cor3 Native Orbit Support -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise InnerProductSpace NNReal Topology

namespace C181Broader

/-- The attaining support functions have a common Lipschitz bound on all
true physical directions, with the original norm radius of the body. -/
theorem cor3_native_support_lipschitz {d : ℕ} (A : Set (PhysicalSpace d))
    (hA : IsCompact A) (nA : A.Nonempty) :
    ∃ C : ℝ≥0, LipschitzWith C (cor3NativeBodySupport A) := by
  obtain ⟨B, hB⟩ := hA.isBounded.subset_closedBall (0 : PhysicalSpace d)
  let C : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have cap (x : PhysicalSpace d) (hx : x ∈ A) : ‖x‖ ≤ (C : ℝ) := by
    have h := hB hx
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left _ _)
  have step (y z : PhysicalSpace d) :
      cor3NativeBodySupport A y-cor3NativeBodySupport A z ≤ (C : ℝ)*‖y-z‖ := by
    obtain ⟨x, hx, ex, _⟩ := cor3_native_body_support_attained A hA nA y
    obtain ⟨_, _, _, hm⟩ := cor3_native_body_support_attained A hA nA z
    calc
      _ ≤ inner ℝ x y-inner ℝ x z := by rw [ex]; exact sub_le_sub_left (hm _ hx) _
      _ = inner ℝ x (y-z) := (inner_sub_right _ _ _).symm
      _ ≤ ‖x‖*‖y-z‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (cap _ hx) (norm_nonneg _)
  refine ⟨C, LipschitzWith.of_dist_le_mul ?_⟩
  intro y z
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_sub_le_iff.mpr ⟨step y z, by simpa only [norm_sub_rev] using step z y⟩

/-- Orthogonal images transform support by the genuine inverse action. -/
theorem cor3_native_support_orthogonal_image {d : ℕ} (A : Set (PhysicalSpace d))
    (e : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) (y : PhysicalSpace d) :
    cor3NativeBodySupport (e '' A) y = cor3NativeBodySupport A (e.symm y) := by
  unfold cor3NativeBodySupport
  rw [image_image]
  congr 1
  apply image_congr
  intro x _
  simpa only [e.apply_symm_apply] using e.inner_map_map x (e.symm y)

/-- Orthogonal transitivity of the genuine sphere, even for d=1. -/
theorem cor3_native_rotation_sphere_transitive {d : ℕ} (y z : Cor3NativeSphere d) :
    ∃ Q : Cor3NativeOrthogonal d, cor3NativeRotationEquiv d Q y = (z : PhysicalSpace d) := by
  have hn : ‖(y : PhysicalSpace d)‖ = ‖(z : PhysicalSpace d)‖ := by
    have hy : ‖(y : PhysicalSpace d)‖ = 1 :=
        (dist_zero_right (y : PhysicalSpace d)).symm.trans y.property
    have hz : ‖(z : PhysicalSpace d)‖ = 1 :=
        (dist_zero_right (z : PhysicalSpace d)).symm.trans z.property
    exact hy.trans hz.symm
  let e : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d :=
    (ℝ ∙ ((y : PhysicalSpace d)-(z : PhysicalSpace d)))ᗮ.reflection
  refine ⟨(cor3NativeRotationEquiv d).symm e, ?_⟩
  rw [(cor3NativeRotationEquiv d).apply_symm_apply]
  exact Submodule.reflection_sub hn

/-- Actual rotated support family, simultaneously for every true unit
direction. Integrating this in C(Sphere) gives uniform quadrature,
rather than selecting independent rotations for each direction. -/
@[expose] def cor3NativeOrbitContinuousSupport {d : ℕ} (A : Set (PhysicalSpace d))
    (hA : IsCompact A) (nA : A.Nonempty) (Q : Cor3NativeOrthogonal d) :
    C(Cor3NativeSphere d, ℝ) :=
  ⟨fun y => cor3NativeBodySupport A (cor3NativeRotationEquiv d Q⁻¹ y),
    ((cor3_native_support_lipschitz A hA nA).choose_spec.continuous).comp
      ((cor3NativeRotationEquiv d Q⁻¹).continuous.comp continuous_subtypeVal)⟩

/-- The support family is continuous in the actual compact O(d)
parameter in the uniform topology on unit directions. -/
theorem cor3_native_orbit_support_continuous {d : ℕ}
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (nA : A.Nonempty) :
    Continuous (cor3NativeOrbitContinuousSupport A hA nA) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hQ : Continuous (fun p : Cor3NativeOrthogonal d × Cor3NativeSphere d => p.1⁻¹) :=
    continuous_fst.inv
  have hY : Continuous (fun p : Cor3NativeOrthogonal d × Cor3NativeSphere d =>
      (p.2 : PhysicalSpace d)) := continuous_subtypeVal.comp continuous_snd
  have hP : Continuous (fun p : Cor3NativeOrthogonal d × Cor3NativeSphere d =>
      (p.1⁻¹, (p.2 : PhysicalSpace d))) := hQ.prodMk hY
  let T : Cor3NativeOrthogonal d × PhysicalSpace d → PhysicalSpace d :=
    fun p => cor3NativeRotationEquiv d p.1 p.2
  have hT : Continuous T := cor3_native_rotation_continuous_action d
  change Continuous (cor3NativeBodySupport A ∘ T ∘
    (fun p : Cor3NativeOrthogonal d × Cor3NativeSphere d => (p.1⁻¹, (p.2 : PhysicalSpace d))))
  exact (cor3_native_support_lipschitz A hA nA).choose_spec.continuous.comp (hT.comp hP)

end C181Broader
