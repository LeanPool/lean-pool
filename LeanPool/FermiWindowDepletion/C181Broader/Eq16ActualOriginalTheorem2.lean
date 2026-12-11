/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16NativePressureDual
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14RightAntitoneProfileUniqueness
import Mathlib.Topology.MetricSpace.Bounded

/-! # Eq16 Actual Original Theorem2 -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- The exact positive-n Cartesian moment family determines the original
right-continuous profile even when two independently retrieved escape
ceilings differ. In particular it determines the profile up to null sets. -/
theorem eq14_canonical_profile_unique_for_any_caps (B C D : ℝ) (f g : ℝ → ℝ)
    (hf : Antitone f) (hg : Antitone g)
    (hfB : ∀ t, f t ∈ Icc (0 : ℝ) B) (hgB : ∀ t, g t ∈ Icc (0 : ℝ) B)
    (rf : ∀ t, ContinuousWithinAt f (Ici t) t)
    (rg : ∀ t, ContinuousWithinAt g (Ici t) t)
    (hsf : ∀ t, C ≤ t → f t = 0) (hsg : ∀ t, D ≤ t → g t = 0)
    (hMom : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ), (f t)^(n + 1)) = ∫ t in Ioi (0 : ℝ), (g t)^(n + 1)) :
    ∀ t : ℝ, 0 ≤ t → f t = g t := by
  let E := max C D
  have hF (t : ℝ) (ht : E ≤ t) := hsf t ((le_max_left C D).trans ht)
  have hG (t : ℝ) (ht : E ≤ t) := hsg t ((le_max_right C D).trans ht)
  refine eq14_right_antitone_profile_eq_of_moments B E f g hf hg hfB hgB rf rg hF hG ?_
  intro n
  have hSub : Ioc (0 : ℝ) E ⊆ Ioi 0 := fun _ ht => ht.1
  have hRestrict (z : ℝ → ℝ) (hz : ∀ t, E ≤ t → z t=0) :
      (∫ t in Ioi (0 : ℝ), (z t)^(n + 1)) = ∫ t in Ioc (0 : ℝ) E, (z t)^(n + 1) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hSub
    intro t ht
    rw [hz t (le_of_not_ge (fun h => ht.2 ⟨ht.1, h⟩)),
      zero_pow (Nat.succ_ne_zero n)]
  exact (hRestrict f hF).symm.trans ((hMom n).trans (hRestrict g hG))

/-- Compactness automatically supplies both physical norm bounds; no
spectral regularity or extra aperture geometry is requested in Theorem 2. -/
theorem eq16_compact_body_exp_bounds {d : ℕ} (A F : Set (PhysicalSpace d))
    (hA : IsCompact A) (hF : IsCompact F) :
    ∃ M L : ℝ, 1 ≤ M ∧ 0 ≤ L ∧ (∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) ∧ ∀ x ∈ A, ‖x‖ ≤ L := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hQeq : eq10CycleBand F = ((2 * Real.pi)⁻¹ : ℝ) • F := by
    ext p
    change (2 * Real.pi) • p ∈ F ↔ p ∈ ((2 * Real.pi)⁻¹ : ℝ) • F
    rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hπ.ne'), inv_inv]
  have hQ : IsCompact (eq10CycleBand F) := hQeq ▸ hF.smul _
  obtain ⟨L, hLB⟩ := hA.isBounded.subset_closedBall 0
  obtain ⟨M, hMB⟩ := hQ.isBounded.subset_closedBall 0
  refine ⟨max M 1, max L 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro p hp
    have h := hMB hp
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left _ _)
  · intro x hx
    have h := hLB hx
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left _ _)

/-- Frozen Broader v0.7 Pass B2 Theorem 2: one actual profile with the
original variance/packing endpoint, all Cartesian hard moments, real-R
exact and lower-tail depletion, negative pressure and its attained dual.
The measured assertions apply to every supplied original count-law
realization, not to a replacement experiment or an excess-count regime. -/
theorem eq16_actual_original_theorem2 {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (ha : IsCompact A) (hf : IsCompact F)
    (ca : Convex ℝ A) (cf : Convex ℝ F)
    (ia : (interior A).Nonempty) (ifreq : (interior F).Nonempty)
    (Ω : ℝ → Type*) [∀ R, MeasurableSpace (Ω R)]
    (P : ∀ R, Measure (Ω R)) (S : ∀ R, Ω R → Finset (PhysicalSpace d))
    (hS : ∀ R, 1 ≤ R → AEMeasurable (fun ω => (S R ω).card) (P R))
    (law : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (P R) (S R)
      (volume.restrict (R • A)) (eq10AngularCountKernel F)) :
    let ν := volume.real A * volume.real F / (2 * Real.pi)^d
    let ρ (R : ℝ) := Measure.map (fun ω => (S R ω).card) (P R)
    ∃ (g : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (C : ℝ),
      0 < C ∧ (∀ R : ℝ, 1 ≤ R → IsEq14NativeFiniteProfileAt A F ha hf R (g R)) ∧
      Antitone h ∧ (∀ t, h t ∈ Icc (0 : ℝ) (2 * ν)) ∧ (∀ t, C ≤ t → h t = 0) ∧
      (∀ t, ContinuousWithinAt h (Ici t) t) ∧ h 0 = ν ∧
      (∀ n : ℕ,
        (∫ t in Ioi (0 : ℝ), (h t)^(n + 1)) = limUnder atTop (fun R : ℝ =>
          -Real.log (eq10AngularSeries (eq14NativePowerBody F n) (R • eq14NativePowerBody A n) 0) /
            R^(eq14NativePowerDim d n + 1))) ∧
      (∀ t : ℝ, 0 < t → ContinuousAt h t → Tendsto (fun R : ℝ => g R t) atTop (𝓝 (h t))) ∧
      (∀ p : ℝ, 0 < p → Tendsto (fun R : ℝ => ∫ t in Ioi (0 : ℝ), |g R t-h t|^p) atTop (𝓝 0)) ∧
      (∀ (k : ℝ → ℕ) {x : ℝ}, 0 ≤ x → x < ν →
        Tendsto (fun R : ℝ => (k R : ℝ) / R^d) atTop (𝓝 x) →
        Tendsto (fun R : ℝ => -Real.log ((ρ R).real {k R}) / R^(d + 1)) atTop
          (𝓝 (eq15NativeDepletionRate h x)) ∧
        Tendsto (fun R : ℝ => -Real.log ((ρ R).real (Iic (k R))) / R^(d + 1)) atTop
          (𝓝 (eq15NativeDepletionRate h x))) ∧
      (∀ u ≥ 0, Tendsto (fun R : ℝ => -Real.log (∫ n : ℕ, Real.exp (-u * R * (n : ℝ)) ∂ρ R) /
        R^(d + 1)) atTop (𝓝 (eq16NativeNegativePressure h u))) ∧
      (∀ x ≥ 0, IsLUB ((fun u : ℝ => eq16NativeNegativePressure h u-u * x) '' Ici 0)
        (eq15NativeDepletionRate h x)) ∧
      ContinuousOn (eq15NativeDepletionRate h) (Ici 0) ∧
      ConvexOn ℝ (Ici 0) (eq15NativeDepletionRate h) ∧
      AntitoneOn (eq15NativeDepletionRate h) (Ici 0) ∧
      (∀ x ∈ Ico (0 : ℝ) ν, 0 < eq15NativeDepletionRate h x) ∧
      eq15NativeDepletionRate h 0 = limUnder atTop (fun R : ℝ =>
        -Real.log (eq10AngularSeries F (R • A) 0) / R^(d + 1)) ∧
      eq15NativeDepletionRate h ν = 0 := by
  intro ν ρ
  obtain ⟨M, L, hM, hL, hP, hA⟩ := eq16_compact_body_exp_bounds A F ha hf
  let C := eq10EscapeRate M L
  have hC : 0 < C := by
    unfold C eq10EscapeRate
    have hM' : 0 ≤ M := zero_le_one.trans hM
    have hLog : 0 < Real.log 16 := Real.log_pos (by norm_num)
    positivity
  obtain ⟨g, h, hg, hh, hB, hS', hR, h0, hMom, hCts, hLp⟩ :=
    eq14_actual_common_native_profile_limit_initial_height hd A F ha hf ca cf ia ifreq hM hL hP hA
  have hLp₁ : Tendsto (fun R : ℝ => ∫ t in Ioi (0 : ℝ), |g R t-h t|) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using hLp 1 zero_lt_one
  have hEnd := eq15_native_rate_endpoints h hh (fun t => (hB t).1)
  have hMom0 : (∫ t in Ioi (0 : ℝ), h t) = limUnder atTop (fun R : ℝ =>
      -Real.log (eq10AngularSeries F (R • A) 0) / R^(d + 1)) := by
    have hAux := hMom 0
    change (∫ t in Ioi (0 : ℝ), h t^(1 : ℕ)) = limUnder atTop (fun R : ℝ =>
      -Real.log (eq10AngularSeries F (R • A) 0) / R^(d + 1)) at hAux
    simpa only [pow_one] using hAux
  have hMeanEnd : eq15NativeDepletionRate h ν = 0 := by
    change eq15NativeDepletionRate h (volume.real A * volume.real F / (2 * Real.pi)^d) = 0
    rw [← h0]
    exact hEnd.2
  obtain ⟨hLip, hConv, hAnti⟩ := eq15_native_rate_regular h hh hC.le hS'
  refine ⟨g, h, C, hC, hg, hh, hB, hS', hR, h0, hMom, hCts, hLp, ?_, ?_, ?_, hLip.continuousOn,
    hConv, hAnti, ?_, hEnd.1.trans hMom0, hMeanEnd⟩
  · intro k x hx hxν hk
    exact eq15_actual_original_subtypical_limits hd A F ha hf ca hM hL hP hA Ω P S hS law
      g h hg hh hS' hLp₁ k hx hxν hk
  · intro u hu
    exact eq16_actual_observed_negative_pressure_limit hd A F ha hf ca hM hL hP hA
      g h hg hh hS' hLp₁ Ω P S hS law u hu
  · intro x hx
    exact eq16_native_pressure_dual_isLUB h hh hC.le hx hS'
  · intro x hx
    exact eq15_native_rate_positive_below_height h hh hx.1 (by rw [h0]; exact hx.2) (hR 0) hS'

end C181Broader
