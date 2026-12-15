/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualCommonNativeProfileLimit
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualNearFullExponentialProfile

/-! # Eq14 Actual Profile With Initial Height -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- Original Eq. (14), now including the right endpoint height h(0+).
The finite profiles, empirical convergence, and Cartesian moments are
the unchanged proved common profile for the original aperture. -/
theorem eq14_actual_common_native_profile_limit_initial_height {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (ha : IsCompact A) (hf : IsCompact F)
    (ca : Convex ℝ A) (cf : Convex ℝ F)
    (ia : (interior A).Nonempty) (ifreq : (interior F).Nonempty)
    {M L : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L) :
    let ν := volume.real A * volume.real F / (2 * Real.pi)^d
    let C := eq10EscapeRate M L
    ∃ (hR : ℝ → ℝ → ℝ) (h : ℝ → ℝ),
      (∀ R : ℝ, 1 ≤ R → IsEq14NativeFiniteProfileAt A F ha hf R (hR R)) ∧
      Antitone h ∧ (∀ t, 0 ≤ h t ∧ h t ≤ 2 * ν) ∧ (∀ t, C ≤ t → h t = 0) ∧
      (∀ t, ContinuousWithinAt h (Ici t) t) ∧ h 0 = ν ∧
      (∀ n : ℕ,
        let W := eq14NativePowerBody A n
        let P := eq14NativePowerBody F n
        (∫ t in Ioi (0 : ℝ), (h t)^(n + 1)) =
          limUnder atTop (fun R : ℝ =>
            -Real.log (eq10AngularSeries P (R • W) 0) / R^(eq14NativePowerDim d n + 1))) ∧
      (∀ t : ℝ, 0 < t → ContinuousAt h t → Tendsto (fun R : ℝ => hR R t) atTop (𝓝 (h t))) ∧
      ∀ p : ℝ, 0 < p →
        Tendsto (fun R : ℝ => ∫ t in Ioi (0 : ℝ), |hR R t-h t|^p) atTop (𝓝 0) := by
  intro ν C
  obtain ⟨g, h, hg, hAnti, hBounds, hSupp, hRight, hPower, hPcont, hLp⟩ :=
    eq14_actual_common_native_profile_limit hd A F ha hf ca cf ia ifreq hM hL hP hA
  have hLower : ν ≤ h 0 := eq14_actual_initial_height_lower hd A F ha hf ca cf ifreq
    hM hL hP hA g h hg hAnti (hBounds 0).1 hPcont
  have hUpper : h 0 ≤ ν := eq14_actual_profile_initial_height_le_density A F ha hf ca g h
    hg hAnti (hRight 0) hPcont
  exact ⟨g, h, hg, hAnti, hBounds, hSupp, hRight, le_antisymm hUpper hLower, hPower, hPcont, hLp⟩

end C181Broader
