/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NonballOrthogonalWitness
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NativeWidthOrbitApprox
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualRotationOrbitTransfer
import Mathlib.Tactic.NormNum

/-! # Frozen Corollary 3, spherical-sea width-ball maximization -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace C181Broader

/-- The closed comparison ball at exactly half the original normalized
mean directional width has the genuine compact convex interior geometry. -/
theorem cor3_actual_width_ball_geometry {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (iA : (interior A).Nonempty) :
    IsCompact (cor3NativeWidthBall A) ∧ Convex ℝ (cor3NativeWidthBall A) ∧
      (interior (cor3NativeWidthBall A)).Nonempty := by
  have p := cor3_native_mean_width_radius_pos hd A hA iA
  exact ⟨isCompact_closedBall _ _, convex_closedBall _ _,
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self
      p)⟩⟩

/-- A fixed first half-average with one actual orthogonal image
has outer rotation covers at the same original mean-width ball. -/
theorem cor3_actual_width_ball_first_pair_outer_approx {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (Q : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) :
    Cor3HasOrbitOuterApprox ((1 / 2 : ℝ) • (A + Q '' A)) (cor3NativeWidthBall A) := by
  obtain ⟨Qc, _, Qi⟩ := cor3_actual_weighted_rotation_geometry A hA cA iA Q (w:=1) one_pos
  rw [one_smul] at Qc Qi
  let C := (1 / 2 : ℝ) • (A + Q '' A)
  have Cc : IsCompact C := (hA.add Qc).smul _
  have Ci : (interior C).Nonempty := by
    change (interior ((1 / 2 : ℝ) • (A + Q '' A))).Nonempty
    rw [interior_smul₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    exact (cor3_actual_minkowski_interior iA Qi).image _
  have e := cor3_native_mean_width_half_orthogonal_average hd A hA (iA.mono interior_subset) Q
  have e' : cor3NativeWidthBall C = cor3NativeWidthBall A := by
    unfold cor3NativeWidthBall
    rw [show cor3NativeMeanWidth C = cor3NativeMeanWidth A from e]
  exact e' ▸ cor3_native_width_ball_orbit_outer_approx hd C Cc Ci

/-- The original pressure at the same strictly positive field is
maximized by the literal mean-width ball for a spherical sea, strictly
unless the original spatial body is itself a translated ball. -/
theorem cor3_actual_spherical_sea_width_ball_pressure {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    let F := Metric.closedBall (0 : PhysicalSpace d) r
    let B := cor3NativeWidthBall A
    cor3ActualPressure A F u ≤ cor3ActualPressure B F u ∧
      ((¬ ∃ (a : PhysicalSpace d) (s : ℝ), 0 < s ∧ A = Metric.closedBall a s) →
        cor3ActualPressure A F u < cor3ActualPressure B F u) := by
  obtain ⟨hB, cB, iB⟩ := cor3_actual_width_ball_geometry hd A hA iA
  refine ⟨cor3_actual_pressure_le_of_orbit_outer_approx hd A _ hA cA iA hB cB iB
    (cor3_native_width_ball_orbit_outer_approx hd A hA iA) hr hu, ?_⟩
  intro hn
  obtain ⟨Q, hQ⟩ := cor3_actual_nonball_has_nonhomothetic_orthogonal hd A hA cA iA hn
  exact cor3_actual_pressure_lt_of_first_rotation_orbit_outer_approx hd A _ hA cA iA hB cB iB Q hQ
    (cor3_actual_width_ball_first_pair_outer_approx hd A hA cA iA Q) hr hu

/-- Frozen C181 Broad Corollary 3's rotational assertion, including
zero quota: the literal width ball has at least the original partial
depletion action and strictly more unless the original spatial body is
a translated ball. The same absolute quota is below both native means. -/
theorem cor3_actual_spherical_sea_width_ball_depletion {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    (hxν : x < volume.real A * volume.real (Metric.closedBall (0 : PhysicalSpace d) r) / (2 *
      Real.pi) ^ d) :
    let F := Metric.closedBall (0 : PhysicalSpace d) r
    let B := cor3NativeWidthBall A
    x < volume.real B * volume.real F / (2 * Real.pi)^d ∧
    cor3ActualDepletionRate A F x ≤ cor3ActualDepletionRate B F x ∧
      ((¬ ∃ (a : PhysicalSpace d) (s : ℝ), 0 < s ∧ A = Metric.closedBall a s) →
        cor3ActualDepletionRate A F x < cor3ActualDepletionRate B F x) := by
  obtain ⟨hB, cB, iB⟩ := cor3_actual_width_ball_geometry hd A hA iA
  obtain ⟨le, dom⟩ := cor3_actual_depletion_and_quota_of_orbit_outer_approx hd A _ hA cA iA hB cB
    iB
    (cor3_native_width_ball_orbit_outer_approx hd A hA iA) hr hx hxν
  refine ⟨dom, le, ?_⟩
  intro hn
  obtain ⟨Q, hQ⟩ := cor3_actual_nonball_has_nonhomothetic_orthogonal hd A hA cA iA hn
  exact cor3_actual_depletion_lt_of_first_rotation_orbit_outer_approx hd A _ hA cA iA hB cB iB Q hQ
    (cor3_actual_width_ball_first_pair_outer_approx hd A hA cA iA Q) hr hx hxν

end C181Broader
