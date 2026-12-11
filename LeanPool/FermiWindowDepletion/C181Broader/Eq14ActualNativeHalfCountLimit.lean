/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualHalfThresholdCount
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualSpatialVarianceTendsto
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualCommonFiniteProfileMoments

/-! # Eq14 Actual Native Half Count Limit -/

public section
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace Pointwise Topology

namespace C181Broader

/-- An actual half-threshold count tied to the very witness of the finite
radius profile, using the exact checked angular physical operator. -/
@[expose] def IsEq14NativeProfileAndHalfCountAt {d : ℕ}
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (R : ℝ) (g : ℝ → ℝ) (m : ℕ) : Prop :=
  let _ : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := eq14_compact_cycle_band_finite F
    hF
  let _ : IsFiniteMeasure (volume.restrict (R • A)) :=
    isFiniteMeasure_restrict.mpr (hA.smul R).measure_lt_top.ne
  let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
    (volume.restrict (R • A))
  ∃ (I : Type) (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict (R • A))))
      (ell : I → ℝ) (H : Finset I),
    (∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i) ∧
    (∀ i, i ∈ H ↔ (1 : ℝ) / 2 ≤ ell i) ∧
    g = eq14NativeFiniteProfile ell H d R ∧ H.card = m

/-- Along the same actual Eq. (14) profiles, the fixed half-threshold counts
have M_R/R^d→ν along all real radii, as asserted separately in Appendix B. -/
theorem eq14_actual_profile_half_counts_tendsto {d : ℕ}
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F) (ca : Convex ℝ A)
    (g : ℝ → ℝ → ℝ) (hg : ∀ R : ℝ, 1 ≤ R → IsEq14NativeFiniteProfileAt A F hA hF R (g R)) :
    ∃ M : ℝ → ℕ,
      (∀ R : ℝ, 1 ≤ R → IsEq14NativeProfileAndHalfCountAt A F hA hF R (g R) (M R)) ∧
      Tendsto (fun R : ℝ => (M R : ℝ) / R^d) atTop
        (𝓝 (volume.real A * volume.real F / (2 * Real.pi)^d)) := by
  classical
  let : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := eq14_compact_cycle_band_finite F hF
  have hExists (R : ℝ) (hR : 1 ≤ R) : ∃ m, IsEq14NativeProfileAndHalfCountAt A F hA hF R (g R) m
    := by
    obtain ⟨I, u, ell, H, he, hCut, hg'⟩ := hg R hR
    exact ⟨H.card, I, u, ell, H, he, hCut, hg', rfl⟩
  let M (R : ℝ) := if hR : 1 ≤ R then Classical.choose (hExists R hR) else 0
  have hM (R : ℝ) (hR : 1 ≤ R) : IsEq14NativeProfileAndHalfCountAt A F hA hF R (g R) (M R) := by
    dsimp only [M]
    rw [dite_eq_left hR]
    exact Classical.choose_spec (hExists R hR)
  refine ⟨M, hM, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  have hV := (eq14_actual_spatial_variance_integral_tendsto F A hF.measurableSet hA ca).const_mul 2
  rw [mul_zero] at hV
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hV
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let : IsFiniteMeasure (volume.restrict (R • A)) :=
    isFiniteMeasure_restrict.mpr (hA.smul R).measure_lt_top.ne
  obtain ⟨I, u, ell, H, he, hCut, -, hCard⟩ := hM R hR
  change |(M R : ℝ) / R^d - volume.real A * volume.real F / (2 * Real.pi)^d| ≤ _
  rw [← hCard]
  exact eq14_actual_half_threshold_count_bound F A hF.measurableSet hA hR₀ u ell H he hCut

end C181Broader
