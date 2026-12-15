/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualCanonicalAngularHardLimit

/-! # Eq14 Actual Common Finite Profile Moments -/

public section
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped BigOperators ENNReal InnerProductSpace Pointwise Topology

namespace C181Broader

/-- Exact provenance of a finite radius-R profile: complete spatial basis
of the original aperture operator and the literal half-threshold index.
This assertion does not treat a coincident eigenvalue as one mode. -/
@[expose] def IsEq14NativeFiniteProfileAt {d : ℕ}
    (A F : Set (PhysicalSpace d)) (ha : IsCompact A) (hf : IsCompact F)
    (R : ℝ) (g : ℝ → ℝ) : Prop :=
  let _ : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := eq14_compact_cycle_band_finite F
    hf
  let _ : IsFiniteMeasure (volume.restrict (R • A)) :=
    isFiniteMeasure_restrict.mpr (ha.smul R).measure_lt_top.ne
  let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
    (volume.restrict (R • A))
  ∃ (I : Type) (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict (R • A))))
      (ell : I → ℝ) (H : Finset I),
    (∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i) ∧
    (∀ i, i ∈ H ↔ (1 : ℝ) / 2 ≤ ell i) ∧
    g = eq14NativeFiniteProfile ell H d R

/-- Common genuine finite profiles for every real R≥1. Their bounded
support and all fixed positive moments are obtained one family at a time,
from the same angular real-R covariance and determinant.
The limit value on each moment is the actual accepted canonical hard
rate (the literal limUnder of the native angular cost). This does not
yet extract a common limiting profile or identify its height at zero. -/
theorem eq14_actual_common_finite_profile_moments {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (ha : IsCompact A) (hf : IsCompact F)
    (ca : Convex ℝ A) (cf : Convex ℝ F)
    (ia : (interior A).Nonempty) (ifreq : (interior F).Nonempty)
    {M L : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L) :
    let ν := volume.real A * volume.real F / (2 * Real.pi)^d
    let C := eq10EscapeRate M L
    ∃ h : ℝ → ℝ → ℝ,
      (∀ R : ℝ, 1 ≤ R →
        IsEq14NativeFiniteProfileAt A F ha hf R (h R) ∧
        Antitone (h R) ∧ (∀ t : ℝ, 0 ≤ h R t ∧ h R t ≤ 2 * ν) ∧
        (∀ t : ℝ, C ≤ t → h R t = 0)) ∧
      ∀ n : ℕ,
        let W := eq14NativePowerBody A n
        let P := eq14NativePowerBody F n
        let J := limUnder atTop (fun R : ℝ =>
          -Real.log (eq10AngularSeries P (R • W) 0) / R^(eq14NativePowerDim d n + 1))
        0 < J ∧
          Tendsto (fun R : ℝ => ∫ t in Ioc (0 : ℝ) C, (h R t)^(n + 1)) atTop (𝓝 J) := by
  classical
  intro ν C
  let OK (R : ℝ) (g : ℝ → ℝ) : Prop :=
    IsEq14NativeFiniteProfileAt A F ha hf R g ∧ Antitone g ∧
    (∀ t : ℝ, 0 ≤ g t ∧ g t ≤ 2 * ν) ∧ (∀ t : ℝ, C ≤ t → g t = 0) ∧
    ∀ n : ℕ,
      |(-Real.log (eq10AngularSeries (eq14NativePowerBody F n) (R • eq14NativePowerBody A n) 0)) /
          R^((n + 1) * d + 1) - ∫ t in Ioc (0 : ℝ) C, (g t)^(n + 1)| ≤
        ((2 * ν)^(n + 1) * Real.log (n + 1) + 2 * ν^(n + 1)) / R
  have hExists (R : ℝ) (hR : 1 ≤ R) : ∃ g : ℝ → ℝ, OK R g := by
    obtain ⟨I, u, ell, H, he, hH, -, hAnti, hBounds, hSupport, hErr⟩ :=
      eq14_actual_real_radius_profile_moment_bound hd A F ha hf ca cf ia ifreq hM hL hR hP hA
    refine ⟨eq14NativeFiniteProfile ell H d R, ⟨I, u, ell, H, he, hH, rfl⟩,
      hAnti, hBounds, hSupport, fun n => (hErr n).2⟩
  let h (R : ℝ) : ℝ → ℝ :=
    if hR : 1 ≤ R then Classical.choose (hExists R hR) else fun _ => 0
  have hOK (R : ℝ) (hR : 1 ≤ R) : OK R (h R) := by
    dsimp only [h]
    rw [dite_eq_left hR]
    exact Classical.choose_spec (hExists R hR)
  refine ⟨h, ?_, fun n => ?_⟩
  · intro R hR
    obtain ⟨hNative, hAnti, hBounds, hSupport, -⟩ := hOK R hR
    exact ⟨hNative, hAnti, hBounds, hSupport⟩
  · have hDim : 0 < eq14NativePowerDim d n := by
      rw [eq14_native_power_dimension]
      exact Nat.mul_pos (Nat.succ_pos n) hd
    obtain ⟨hAc, cAc, iAc⟩ := eq14_native_power_convex_body A ha ca ia n
    obtain ⟨hFc, cFc, iFc⟩ := eq14_native_power_convex_body F hf cf ifreq n
    obtain ⟨hPos, hHard⟩ := eq14_actual_canonical_hard_series_limit hDim
      (eq14NativePowerBody A n) (eq14NativePowerBody F n) hAc hFc cAc cFc iAc iFc
    refine ⟨hPos, eq14_tendsto_actual_power_profile_moment A F n C ν _ h hHard ?_⟩
    intro R hR
    obtain ⟨-, -, -, -, hErr⟩ := hOK R hR
    exact hErr n

end C181Broader
