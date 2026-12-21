/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.AffineRescaling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgePositivity

/-! # CH scaled bridge tube mass -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PathLaws.DL

open PathLaws.BrownianBridgeGibbs

/-- Corwin–Hammond, Lemma 5.9: scaling and centering identify equal-endpoint
bridge tube mass with a positive unit-bridge ball, using
`map_affineBridgeRescale_brownianBridgeLaw` and `centered_bridge_ball_zero_pos`. -/
theorem ch_equal_endpoint_bridge_scaled_tube_mass (r : ℝ) (hr : 0 < r) :
    ∃ q : ℝ≥0∞, 0 < q ∧ q ≤ 1 ∧
      ∀ (T : NNReal) (hT : (0 : ℝ) < T) (z : ℝ),
        (brownianBridgeLaw hT z z standardWienerPathLaw :
          Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
          {p | ‖p - ContinuousMap.const _ z‖ < r * Real.sqrt T} = q := by
  let q : ℝ≥0∞ :=
    (brownianBridgeLaw (show (0 : ℝ) < (1 : ℝ) by norm_num)
        0 0 standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (1 : ℝ), ℝ)) {p | ‖p‖ < r}
  refine ⟨q, ?_, ?_, ?_⟩
  · -- The unit centered bridge has positive mass in every positive ball.
    have hp := centered_bridge_ball_zero_pos 1 (by norm_num) hr
    convert hp using 1
    congr 1
  · -- A probability measure assigns at most one to the ball.
    calc
      q ≤ _ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  · intro T hT z
    have hc : 0 < T := by exact_mod_cast hT
    have hs : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hT
    have hraw (e : ℝ) (H : e + (T : ℝ) * 0 < e + (T : ℝ) * 1) :
        (brownianBridgeLaw
          H
          z z standardWienerPathLaw :
          Measure C(Icc (e + T * 0) (e + T * 1), ℝ))
          {p | ‖p - ContinuousMap.const _ z‖ < r * Real.sqrt T} = q := by
      -- Center and scale the bridge, obtaining the unit centered law.
      have hmap := map_affineBridgeRescale_brownianBridgeLaw
        (show (0 : ℝ) < 1 by norm_num) T hc e (-(Real.sqrt T)⁻¹ * z) 0
        z z standardWienerPathLaw standardWienerPathLaw
        standardWienerPathLaw_isBrownian standardWienerPathLaw_isBrownian
      simp only [mul_zero, add_zero, mul_one] at hmap
      have hz : (Real.sqrt T)⁻¹ * z + -(Real.sqrt T)⁻¹ * z = 0 := by ring
      rw [hz] at hmap
      have hB : MeasurableSet {p : C(Icc (0 : ℝ) (1 : ℝ), ℝ) | ‖p‖ < r} :=
        measurableSet_lt (by fun_prop) measurable_const
      have hmeasure := Measure.map_apply (μ := (brownianBridgeLaw
        (show e + (T : ℝ) * 0 < e + (T : ℝ) * 1 by simpa using hT)
        z z standardWienerPathLaw : Measure C(Icc (e + T * 0) (e + T * 1), ℝ)))
        (continuous_affineBridgeRescale (a := 0) (b := 1) T e
          (-(Real.sqrt T)⁻¹ * z) 0).measurable hB
      rw [hmap] at hmeasure
      -- The affine time map is onto, with inverse clock (t-e)/T.
      have hsurj : Function.Surjective (affineIntervalTime (a := 0) (b := 1) T e) := by
        intro x
        let u : Icc (0 : ℝ) 1 := ⟨((x : ℝ) - e) / T, by
          constructor
          · apply div_nonneg _ hT.le
            have hx := x.property.1
            simpa using sub_nonneg.mpr hx
          · apply (div_le_one hT).2
            have hx := x.property.2
            simpa [add_comm] using (sub_le_iff_le_add).2 hx⟩
        refine ⟨u, ?_⟩
        apply Subtype.ext
        simp only [affineIntervalTime, ContinuousMap.coe_mk, u]
        field_simp
        ring
      -- Pointwise inequalities show the pulled-back ball is the physical tube.
      have hevent :
          (affineBridgeRescale (a := 0) (b := 1) T e (-(Real.sqrt T)⁻¹ * z) 0) ⁻¹'
            {p : C(Icc (0 : ℝ) (1 : ℝ), ℝ) | ‖p‖ < r} =
          {p : C(Icc (e + T * 0) (e + T * 1), ℝ) |
            ‖p - ContinuousMap.const _ z‖ < r * Real.sqrt T} := by
        ext p
        simp only [mem_preimage, mem_ofPred_eq]
        rw [ContinuousMap.norm_lt_iff _ hr, ContinuousMap.norm_lt_iff _ (mul_pos hr hs)]
        have hpoint (x : Icc (0 : ℝ) 1) :
            ‖affineBridgeRescale T e (-(Real.sqrt T)⁻¹ * z) 0 p x‖ < r ↔
              ‖p (affineIntervalTime T e x) - z‖ <
                r * Real.sqrt T := by
          simp only [affineBridgeRescale, ContinuousMap.coe_mk, zero_mul, add_zero]
          have heq : (Real.sqrt (T : ℝ))⁻¹ * p (affineIntervalTime T e x) +
              -(Real.sqrt (T : ℝ))⁻¹ * z =
              (p (affineIntervalTime T e x) - z) / Real.sqrt T := by ring
          rw [heq, norm_div]
          simp only [Real.norm_eq_abs, abs_of_pos hs]
          exact div_lt_iff₀ hs
        constructor
        · intro hp x
          obtain ⟨u, rfl⟩ := hsurj x
          simpa only [ContinuousMap.sub_apply, ContinuousMap.const_apply] using (hpoint u).mp (hp u)
        · intro hp u
          apply (hpoint u).mpr
          simpa only [ContinuousMap.sub_apply, ContinuousMap.const_apply] using hp
            (affineIntervalTime T e u)
      rw [hevent] at hmeasure
      exact hmeasure.symm
    -- Specialize the raw interval only after the measured equality is proved.
    have hgen (a b : ℝ) (ha : a = 0 + (T : ℝ) * 0)
        (hb : b = 0 + (T : ℝ) * 1) (H : a < b) :
        (brownianBridgeLaw H z z standardWienerPathLaw : Measure C(Icc a b, ℝ))
          {p | ‖p - ContinuousMap.const _ z‖ < r * Real.sqrt T} = q := by
      subst a
      subst b
      exact hraw 0 H
    exact hgen 0 T (by simp only [mul_zero, add_zero])
      (by simp only [mul_one, zero_add]) hT

end PathLaws.DL
