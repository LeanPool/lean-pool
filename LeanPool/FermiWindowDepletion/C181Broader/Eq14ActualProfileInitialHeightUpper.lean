/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualNativeHalfCountLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Monotone

/-! # Eq14 Actual Profile Initial Height Upper -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- Exact finite depth count never exceeds that same finite profile's
half-threshold population M_R. No claim is made that the latter all survive
at any fixed positive depth. -/
theorem eq14_native_profile_half_count_majorant {d : ℕ}
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    {R : ℝ} (hR : 0 < R) (g : ℝ → ℝ) (m : ℕ)
    (hg : IsEq14NativeProfileAndHalfCountAt A F hA hF R g m) (t : ℝ) :
    g t ≤ (m : ℝ) / R^d := by
  classical
  obtain ⟨I, u, ell, H, he, hCut, hProfile, hCard⟩ := hg
  rw [hProfile, ← hCard]
  unfold eq14NativeFiniteProfile
  apply (div_le_div_iff_of_pos_right (pow_pos hR _)).2
  exact_mod_cast (show eq14NativeStrictLevelCount
    (fun i : ↥H => -Real.log (1 - ell i.val) / R) t ≤ H.card by
    unfold eq14NativeStrictLevelCount
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp))

/-- Unconditional upper half of the small-field endpoint, for the actual
common profile. The near-full exponential confinement lower bound is not
a consequence of the half-threshold limit and is not assumed here. -/
theorem eq14_actual_profile_initial_height_le_density {d : ℕ}
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F) (ca : Convex ℝ A)
    (g : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (hg : ∀ R : ℝ, 1 ≤ R → IsEq14NativeFiniteProfileAt A F hA hF R (g R))
    (ha : Antitone h) (hr : ContinuousWithinAt h (Ici 0) 0)
    (hp : ∀ t : ℝ, 0 < t → ContinuousAt h t → Tendsto (fun R : ℝ => g R t) atTop (𝓝 (h t))) :
    h 0 ≤ volume.real A * volume.real F / (2 * Real.pi)^d := by
  let ν := volume.real A * volume.real F / (2 * Real.pi)^d
  obtain ⟨M, hM, hLim⟩ := eq14_actual_profile_half_counts_tendsto A F hA hF ca g hg
  have hCont (t : ℝ) (ht : 0 < t) (hc : ContinuousAt h t) : h t ≤ ν := by
    apply le_of_tendsto_of_tendsto (hp t ht hc) hLim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact eq14_native_profile_half_count_majorant A F hA hF (zero_lt_one.trans_le hR)
      (g R) (M R) (hM R hR) t
  have hPos (t : ℝ) (ht : 0 < t) : h t ≤ ν := by
    have hMeasure : (volume : Measure ℝ) (Ioo 0 t) ≠ 0 := by
      rw [Real.volume_Ioo, sub_zero]
      exact (ENNReal.ofReal_pos.mpr ht).ne'
    let : NeBot (ae ((volume : Measure ℝ).restrict (Ioo 0 t))) := ae_restrict_neBot.2 hMeasure
    have hE : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) t)), v ∈ Ioo (0 : ℝ) t ∧ ContinuousAt h v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ha.countable_not_continuousAt.ae_notMem (volume.restrict (Ioo (0 : ℝ) t))] with v hv hc
      change ¬ ¬ ContinuousAt h v at hc
      exact ⟨hv, not_not.mp hc⟩
    obtain ⟨s, hs, hc⟩ := hE.exists
    exact (ha hs.2.le).trans (hCont s hs.1 hc)
  have hRight : Tendsto h (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (h 0)) := hr.mono Ioi_subset_Ici_self
  apply le_of_tendsto hRight
  exact (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).mono fun t ht => hPos t ht

end C181Broader
