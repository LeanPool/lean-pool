/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHScaledBridgeTubeMass

/-! # CH uniform chord tube -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace PathLaws.DL

open PathLaws.BrownianBridgeGibbs

/-- The scalar uniform bound derived from the bridge input used on page 40 of
Corwin–Hammond, Lemma 5.13, using `map_affineBridgeRescale_brownianBridgeLaw`
and `centered_bridge_ball_zero_pos`. -/
theorem ch_bridge_chord_tube_uniform_lower (U ρ : ℝ) (hU : 0 < U) (hρ : 0 < ρ) :
    ∃ q : ℝ≥0∞, 0 < q ∧ q ≤ 1 ∧
      ∀ {a b : ℝ} (hab : a < b), b - a ≤ U →
        ∀ x y : ℝ,
          q ≤ (brownianBridgeLaw hab x y standardWienerPathLaw :
            Measure C(Icc a b, ℝ))
              {p | ‖p - brownianBridgePath hab x y (ContinuousMap.const NNReal 0)‖ < ρ} := by
  let r := ρ / Real.sqrt U
  have hr : 0 < r := div_pos hρ (Real.sqrt_pos.2 hU)
  let q : ℝ≥0∞ := (brownianBridgeLaw (show (0 : ℝ) < 1 by norm_num)
    0 0 standardWienerPathLaw : Measure C(Icc (0 : ℝ) 1, ℝ)) {p | ‖p‖ < r}
  refine ⟨q, ?_, ?_, ?_⟩
  · have hp := centered_bridge_ball_zero_pos 1 (by norm_num) hr
    convert hp using 1
    congr 1
  · calc
      q ≤ _ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  · intro a b hab hD x y
    let D : ℝ≥0 := ⟨b - a, (sub_pos.mpr hab).le⟩
    have hDpos : 0 < (D : ℝ) := sub_pos.mpr hab
    have hDc : 0 < D := by exact_mod_cast hDpos
    have hs : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.2 hDpos
    have hrad : r * Real.sqrt D ≤ ρ := by
      dsimp [r]
      have hle : Real.sqrt (D : ℝ) ≤ Real.sqrt U := Real.sqrt_le_sqrt hD
      calc
        ρ / Real.sqrt U * Real.sqrt D ≤ ρ / Real.sqrt U * Real.sqrt U :=
          mul_le_mul_of_nonneg_left hle (le_of_lt hr)
        _ = ρ := div_mul_cancel₀ ρ (ne_of_gt (Real.sqrt_pos.2 hU))
    have hraw (H : a + (D : ℝ) * 0 < a + (D : ℝ) * 1) :
        q ≤ (brownianBridgeLaw H x y standardWienerPathLaw :
          Measure C(Icc (a + D * 0) (a + D * 1), ℝ))
          {p | ‖p - brownianBridgePath H x y (ContinuousMap.const NNReal 0)‖ < ρ} := by
      -- Rescale time and subtract the endpoint interpolant.
      have hmap := map_affineBridgeRescale_brownianBridgeLaw
        (show (0 : ℝ) < 1 by norm_num) D hDc a
        (-(Real.sqrt D)⁻¹ * x) ((Real.sqrt D)⁻¹ * (x - y))
        x y standardWienerPathLaw standardWienerPathLaw
        standardWienerPathLaw_isBrownian standardWienerPathLaw_isBrownian
      simp only [mul_zero, add_zero, mul_one] at hmap
      have hx : (Real.sqrt (D : ℝ))⁻¹ * x + -(Real.sqrt D)⁻¹ * x = 0 := by ring
      have hy : (Real.sqrt (D : ℝ))⁻¹ * y + -(Real.sqrt D)⁻¹ * x +
          (Real.sqrt D)⁻¹ * (x - y) = 0 := by ring
      rw [hx, hy] at hmap
      have hB : MeasurableSet {p : C(Icc (0 : ℝ) 1, ℝ) | ‖p‖ < r} :=
        measurableSet_lt (by fun_prop) measurable_const
      have hm := Measure.map_apply (μ := (brownianBridgeLaw H x y standardWienerPathLaw :
        Measure C(Icc (a + D * 0) (a + D * 1), ℝ)))
        (continuous_affineBridgeRescale (a := 0) (b := 1) D a
          (-(Real.sqrt D)⁻¹ * x) ((Real.sqrt D)⁻¹ * (x - y))).measurable hB
      rw [hmap] at hm
      -- Every physical time is reached by the affine clock.
      have hsurj : Function.Surjective (affineIntervalTime (a := 0) (b := 1) D a) := by
        intro t
        let u : Icc (0 : ℝ) 1 := ⟨((t : ℝ) - a) / D, by
          constructor
          · apply div_nonneg _ hDpos.le
            have ht := t.property.1
            simpa using sub_nonneg.mpr ht
          · apply (div_le_one hDpos).2
            have ht := t.property.2
            simpa [add_comm] using (sub_le_iff_le_add).2 ht⟩
        refine ⟨u, ?_⟩
        apply Subtype.ext
        simp only [affineIntervalTime, ContinuousMap.coe_mk, u]
        field_simp
        ring
      -- The pulled-back unit ball is contained in the physical chord tube.
      have hsub : (affineBridgeRescale (a := 0) (b := 1) D a
          (-(Real.sqrt D)⁻¹ * x) ((Real.sqrt D)⁻¹ * (x - y))) ⁻¹'
            {p : C(Icc (0 : ℝ) 1, ℝ) | ‖p‖ < r} ⊆
          {p | ‖p - brownianBridgePath H x y (ContinuousMap.const NNReal 0)‖ < ρ} := by
        intro p hp
        simp only [mem_preimage, mem_ofPred_eq] at hp ⊢
        rw [ContinuousMap.norm_lt_iff _ hr] at hp
        rw [ContinuousMap.norm_lt_iff _ hρ]
        intro t
        obtain ⟨u, rfl⟩ := hsurj t
        have hp' := hp u
        have heq : affineBridgeRescale D a (-(Real.sqrt D)⁻¹ * x)
            ((Real.sqrt D)⁻¹ * (x - y)) p u =
            (p (affineIntervalTime D a u) -
              brownianBridgePath H x y (ContinuousMap.const NNReal 0)
                (affineIntervalTime D a u)) / Real.sqrt D := by
          simp only [affineBridgeRescale, affineIntervalTime, brownianBridgePath,
            ContinuousMap.coe_mk, ContinuousMap.const, sub_zero, mul_zero, add_zero]
          have hd : (D : ℝ) ≠ 0 := ne_of_gt hDpos
          field_simp [hd]
          ring
        rw [heq, norm_div] at hp'
        simp only [Real.norm_eq_abs, abs_of_pos hs] at hp'
        have := (div_lt_iff₀ hs).mp hp'
        simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using lt_of_lt_of_le this hrad
      calc
        q = _ := hm
        _ ≤ _ := measure_mono hsub
    have hgen (c d : ℝ) (hc : c = a + (D : ℝ) * 0)
        (hd : d = a + (D : ℝ) * 1) (H : c < d) :
        q ≤ (brownianBridgeLaw H x y standardWienerPathLaw : Measure C(Icc c d, ℝ))
          {p | ‖p - brownianBridgePath H x y (ContinuousMap.const NNReal 0)‖ < ρ} := by
      subst c
      subst d
      exact hraw H
    exact hgen a b (by simp) (by change b = a + (b - a) * 1; ring) hab

end PathLaws.DL
