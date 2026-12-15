/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualCommonFiniteProfileMoments
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeProfileConvergenceFromMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Eq14 Actual Common Native Profile Limit -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise Topology

namespace C181Broader

private theorem eq14_integral_positive_cut_of_zero_after (C : ℝ) (f : ℝ → ℝ)
    (hf : ∀ t, C ≤ t → f t = 0) :
    (∫ t in Ioi (0 : ℝ), f t) = ∫ t in Ioc (0 : ℝ) C, f t := by
  have hSub : Ioc (0 : ℝ) C ⊆ Ioi (0 : ℝ) := fun _ ht => ht.1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hSub
  intro t ht
  have hc : ¬ t ≤ C := fun h => ht.2 ⟨ht.1, h⟩
  exact hf t (lt_of_not_ge hc).le

/-- The exact fixed-body Cartesian profile limit of Eq. (14), with the
original native finite spectral profile at every real R≥1, all real-R
finite-p discrepancy limits and convergence at positive continuity
depths, and every Cartesian-power canonical moment on the entire
positive depth axis. The endpoint height h(0+) and strict depletion
claims are separate. -/
theorem eq14_actual_common_native_profile_limit {d : ℕ} (hd : 0 < d)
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
      (∀ t, ContinuousWithinAt h (Ici t) t) ∧
      (∀ n : ℕ,
        let W := eq14NativePowerBody A n
        let P := eq14NativePowerBody F n
        (∫ t in Ioi (0 : ℝ), (h t)^(n + 1)) =
          limUnder atTop (fun R : ℝ =>
            -Real.log (eq10AngularSeries P (R • W) 0) / R^(eq14NativePowerDim d n + 1))) ∧
      (∀ t : ℝ, 0 < t → ContinuousAt h t → Tendsto (fun R : ℝ => hR R t) atTop (𝓝 (h t))) ∧
      ∀ p : ℝ, 0 < p →
        Tendsto (fun R : ℝ => ∫ t in Ioi (0 : ℝ), |hR R t-h t|^p) atTop (𝓝 0) := by
  classical
  intro ν C
  obtain ⟨orig, hOrig, hLimits⟩ :=
    eq14_actual_common_finite_profile_moments hd A F ha hf ca cf ia ifreq hM hL hP hA
  let f (R : ℝ) : ℝ → ℝ := if 1 ≤ R then orig R else fun _ => 0
  let J (n : ℕ) : ℝ := limUnder atTop (fun R : ℝ =>
    -Real.log (eq10AngularSeries (eq14NativePowerBody F n) (R • eq14NativePowerBody A n) 0) /
      R^(eq14NativePowerDim d n + 1))
  have hFpos (R : ℝ) (h : 1 ≤ R) : f R = orig R := ite_eq_left h
  have hFneg (R : ℝ) (h : ¬ 1 ≤ R) : f R = fun _ => 0 := ite_eq_right h
  have hν : 0 ≤ ν :=
    div_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
      (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _)
  have hBound (R t : ℝ) : f R t ∈ Icc (0 : ℝ) (2 * ν) := by
    by_cases hR : 1 ≤ R
    · rw [hFpos R hR]
      exact (hOrig R hR).2.2.1 t
    · rw [hFneg R hR]
      exact ⟨le_rfl, mul_nonneg zero_le_two hν⟩
  have hAnti (R : ℝ) : Antitone (f R) := by
    by_cases hR : 1 ≤ R
    · rw [hFpos R hR]
      exact (hOrig R hR).2.1
    · rw [hFneg R hR]
      exact fun _ _ _ => le_rfl
  have hCut (R t : ℝ) (ht : C ≤ t) : f R t = 0 := by
    by_cases hR : 1 ≤ R
    · rw [hFpos R hR]
      exact (hOrig R hR).2.2.2 t ht
    · rw [hFneg R hR]
  have hM (n : ℕ) :
      Tendsto (fun R : ℝ => ∫ t in Ioc (0 : ℝ) C, (f R t)^(n + 1)) atTop (𝓝 (J n)) :=
    (hLimits n).2.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun R hR => by
      change (∫ t in Ioc (0 : ℝ) C, (orig R t)^(n + 1)) = ∫ t in Ioc (0 : ℝ) C, (f R t)^(n + 1)
      rw [hFpos R hR])
  obtain ⟨h, hhAnti, hhBound, hhCut, hhRight, hhM, hhPoint, hhLp⟩ :=
    eq14_native_profile_convergence_from_moments (2 * ν) C f J hBound hAnti hCut hM
  refine ⟨f, h, ?_, hhAnti, hhBound, hhCut, hhRight, ?_, hhPoint, ?_⟩
  · intro R hR
    rw [hFpos R hR]
    exact (hOrig R hR).1
  · intro n W P
    have he : (∫ t in Ioi (0 : ℝ), (h t)^(n + 1)) = ∫ t in Ioc (0 : ℝ) C, (h t)^(n + 1) :=
      eq14_integral_positive_cut_of_zero_after C _ (fun t ht => by rw [hhCut t ht, zero_pow
        (Nat.succ_ne_zero n)])
    exact he.trans (hhM n)
  · intro p hp
    apply (hhLp p hp).congr'
    exact Eventually.of_forall fun R =>
      (eq14_integral_positive_cut_of_zero_after C _ (fun t ht => by
        rw [hCut R t ht, hhCut t ht, sub_zero, abs_zero, Real.zero_rpow hp.ne'])).symm

end C181Broader
