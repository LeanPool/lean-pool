/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq21ActualRoofVerticalArea
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeRoofPlane
import all LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeRoofPlane
import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeRoofConcave
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Positivity

/-! # Eq21 Actual Native Scaled Roof -/

public section
noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped Pointwise

namespace C181Broader

/-- The actual Fourier grade chart carries the unchanged compact body,
its nonempty interior, convexity and positive base Haar. -/
theorem eq21_actual_native_angular_base_geometry {d : ℕ} (F : Set (PhysicalSpace d))
    (hF : IsCompact F) (hc : Convex ℝ F) (hi : (interior F).Nonempty) :
    IsCompact (cor3AngularBody F) ∧ Convex ℝ (cor3AngularBody F) ∧
    (interior (cor3AngularBody F)).Nonempty ∧ 0 < volume.real (cor3AngularBody F) := by
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  have hFc : IsCompact (cor3AngularBody F) := hF.image e.continuous
  have hFv : Convex ℝ (cor3AngularBody F) := hc.linear_image
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
  have hFi : (interior (cor3AngularBody F)).Nonempty := by
    change (interior (e '' F)).Nonempty
    rw [← e.image_interior]
    exact hi.image _
  have hP : (volume : Measure (Fin d → ℝ)) (interior (cor3AngularBody F)) ≠ 0 :=
    (isOpen_interior.measure_pos volume hFi).ne'
  refine ⟨hFc, hFv, hFi, ENNReal.toReal_pos ?_ hFc.measure_lt_top.ne⟩
  exact ne_of_gt (pos_of_ne_zero hP |>.trans_le (measure_mono interior_subset))

/-- Appendix A.4’s actual compact roof at a fixed physical scale s.
It uses the unchanged grade coordinates, native directional monic roof,
and only stretches height by s^(-(d+1)). -/
theorem eq21_actual_native_scaled_roof_compact {d : ℕ} (A F : Set (PhysicalSpace d))
    (hF : IsCompact F) (hc : Convex ℝ F) (hi : (interior F).Nonempty)
    {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) (g : (Fin d → ℝ) → ℝ)
    (hg : Cor3PhysicalRoof A F s u g) :
    ∃ K : NonemptyCompacts ((Fin d → ℝ) × ℝ),
      (K : Set ((Fin d → ℝ) × ℝ)) =
        eq21ActualVerticalStretch (s^(d + 1))⁻¹ (eq21ActualClosedRoof (cor3AngularBody F) g) ∧
      Convex ℝ (K : Set ((Fin d → ℝ) × ℝ)) ∧
      Prod.fst '' (K : Set ((Fin d → ℝ) × ℝ)) = cor3AngularBody F ∧
      cor3AngularBody F ×ˢ ({0} : Set ℝ) ⊆ (K : Set ((Fin d → ℝ) × ℝ)) ∧
      (∀ x : (Fin d → ℝ) × ℝ, x ∈ (K : Set ((Fin d → ℝ) × ℝ)) → 0 ≤ x.2) ∧
      volume.real (K : Set ((Fin d → ℝ) × ℝ)) = (∫ x, g x) / s^(d + 1) := by
  obtain ⟨hFc, hFv, hFi, _⟩ := eq21_actual_native_angular_base_geometry F hF hc hi
  obtain ⟨hgb, hgz, hgi, hgd⟩ := hg
  let c : ℝ := (s^(d + 1))⁻¹
  have cp : 0 < c := inv_pos.mpr (pow_pos hs _)
  have hG : ConcaveOn ℝ (interior (cor3AngularBody F)) g :=
    cor3_negative_directional_roof_concave hFv hs.le hu hgd
  have hC : ContinuousOn g (interior (cor3AngularBody F)) :=
    hG.continuousOn isOpen_interior
  have hC' : ConcaveOn ℝ (interior (cor3AngularBody F)) (fun x => c * g x) := hG.smul cp.le
  have hG' : ∀ x ∈ interior (cor3AngularBody F), 0 ≤ c * g x :=
    fun x _ => mul_nonneg cp.le (hgb x).1
  let V := eq21ActualClosedRoof (cor3AngularBody F) (fun x => c * g x)
  have hS : eq21ActualVerticalStretch c (eq21ActualClosedRoof (cor3AngularBody F) g) = V :=
    eq21_actual_vertical_stretch_closed_roof _ _ cp
  have hCap : V ⊆ cor3AngularBody F ×ˢ Icc 0 (c * (u * s / 2)) :=
    eq21_actual_closed_roof_in_cylinder _ hFc.isClosed _ _
      (fun x _ => mul_le_mul_of_nonneg_left (hgb x).2 cp.le)
  have hVc : IsCompact V := (hFc.prod isCompact_Icc).of_isClosed_subset isClosed_closure hCap
  have hVF := eq21_actual_closed_roof_zero_floor _ hFc.isClosed hFv hFi _ hG'
  let x := hFi.choose
  have hx := hFi.choose_spec
  let K : NonemptyCompacts ((Fin d → ℝ) × ℝ) :=
    ⟨⟨V, hVc⟩, ⟨(x, 0), hVF ⟨interior_subset hx, rfl⟩⟩⟩
  have hVol := eq21_actual_stretched_roof_volume_eq_integral _ hFc.isClosed hFv g hC hgi
    (fun y _ => (hgb y).1) hgz cp
  rw [hS] at hVol
  refine ⟨K, hS.symm, eq21_actual_closed_roof_convex _ _ hC',
    eq21_actual_closed_roof_projection _ hFc.isClosed hFv hFi _ hG',
    hVF, fun y hy => (hCap hy).2.1, ?_⟩
  change volume.real V = _
  rw [hVol, div_eq_mul_inv]
  exact mul_comm _ _

end C181Broader
