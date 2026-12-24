/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortSliceInversion
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBulkDilation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortExitCoupling

/-! # Brownian short slice scaling -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- The simultaneous short-slice tail holds at every positive Brownian scale,
by `brownian_short_slice_inverted_tail`, `shortExitBulkValue_dilate`, and
`shortExit_brownian_input_map_dilate` (provenance: `P:cross-prob`, `L:tail-lpp`,
`E:ln-1`, Brownian tail route Step 6). -/
theorem brownian_short_slice_scaled_tail :
    ∃ A c C : ℝ, 0 < A ∧ 0 < c ∧ 0 ≤ C ∧
      ∀ (n : ℕ+) (P : Measure (StationaryOCY.LastPassageModel n.val))
        [IsProbabilityMeasure P],
        (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
        iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P →
        ∀ r a : ℝ, 0 < r → 0 ≤ a →
        let N : ℝ := n.val
        let M := N ^ ((1 : ℝ) / 3)
        let E := {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
          C + a < N ^ ((1 : ℝ) / 6) *
            (shortExitBulkValue n 0 t zero_le g / r -
              Real.sqrt N * (1 + (t : ℝ) / r ^ 2))}
        MeasurableSet E ∧ (rectangleBrownianInputLaw n P).real E ≤
          A * Real.exp (-c * min (a ^ ((3 : ℝ) / 2))
            (M ^ ((3 : ℝ) / 2) * a ^ ((3 : ℝ) / 4))) := by
  obtain ⟨A, c, C, hA, hc, hC, ht⟩ := brownian_short_slice_inverted_tail
  refine ⟨A, c, C, hA, hc, hC, ?_⟩
  intro n P _ hB hind r a hr ha
  dsimp only
  let D := fun (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) i =>
    rectanglePathDilation r hr (g i)
  let F := {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
    C + a < (n.val : ℝ) ^ ((1 : ℝ) / 6) *
      (shortExitBulkValue n 0 t zero_le g - Real.sqrt (n.val : ℝ) * (1 + (t : ℝ)))}
  let q : ℝ≥0 := (NNReal.mk r hr.le) ^ 2
  have hq : q ≠ 0 := ne_of_gt (pow_pos hr 2)
  have hqreal : (q : ℝ) = r ^ 2 := by simp [q]
  -- Dilation and the bijective reparameterization of nonnegative time.
  have hevent : {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
      C + a < (n.val : ℝ) ^ ((1 : ℝ) / 6) *
        (shortExitBulkValue n 0 t zero_le g / r -
          Real.sqrt (n.val : ℝ) * (1 + (t : ℝ) / r ^ 2))} = D ⁻¹' F := by
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, F]
    constructor
    · rintro ⟨t, h⟩
      refine ⟨t / q, ?_⟩
      rw [shortExitBulkValue_dilate]
      have htime : q * (t / q) = t := by rw [mul_div_cancel₀ _ hq]
      change (NNReal.mk r hr.le) ^ 2 * (t / q) = t at htime
      rw [htime]
      simpa only [NNReal.coe_div, hqreal] using h
    · rintro ⟨s, h⟩
      refine ⟨q * s, ?_⟩
      rw [shortExitBulkValue_dilate] at h
      have htime : ((q * s : ℝ≥0) : ℝ) / r ^ 2 = (s : ℝ) := by
        rw [NNReal.coe_mul, hqreal, mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne')]
      simpa only [htime] using h
  -- Event measurability and transport through the invariant joint law.
  have hD : Measurable D := measurable_pi_iff.mpr fun i =>
    (((ContinuousMap.continuous_precomp
      ⟨fun t : ℝ≥0 => (NNReal.mk r hr.le) ^ 2 * t,
        continuous_const.mul continuous_id⟩).const_smul r⁻¹).measurable).comp
      (measurable_pi_apply i)
  have htail := ht n P hB hind a ha
  change MeasurableSet F ∧ _ at htail
  refine ⟨hevent ▸ hD htail.1, ?_⟩
  have hmap := shortExit_brownian_input_map_dilate n r hr P hB hind
  change (rectangleBrownianInputLaw n P).map D = _ at hmap
  have hmeasure : (rectangleBrownianInputLaw n P).real (D ⁻¹' F) =
      (rectangleBrownianInputLaw n P).real F := by
    unfold Measure.real
    exact congrArg ENNReal.toReal ((Measure.map_apply hD htail.1).symm.trans
      (congrArg (fun μ : Measure _ => μ F) hmap))
  -- Apply the normalized inverted tail with the same constants.
  rw [hevent, hmeasure]
  exact htail.2

end PathLaws.DL
end
