/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Pair
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanBlocksAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RescaleExcess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyPeriodDefectMeanAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeMeanAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.PeriodDefect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.PeriodStationarity
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.Invariant

/-!
# Road-level helpers for the period mean of the concatenated road

Source: Part V, Section 9.5. For an admissible road at scale `D n`:

* `periodMean_le_forward`: the mean period excess at scale `D n` is at most the mean of the forward
excess charged at the
  scale `n` (the same physical walk), because the expected displacement of a period is the period
  vector, which pairs
  nonnegatively with the supporting form (`forwardExcess_rescale`);
* `forwardExcess_shift`: the forward excess between the first cuts of the levels `1` and `s + 1` of
a road is that of
  the translated road between the first cuts of the levels `0` and `s`, in the translated weights.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable

namespace AhlbergHoffman.Strict.Improvement.PeriodMeanBlocksAux

variable {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- The tilt increases with the scale (the first conjunct of `forwardExcess_rescale`). -/
theorem tilt_le_tilt_mul (n D : ℕ+) : tilt n ≤ tilt (D * n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hD : (1 : ℝ) ≤ D := by exact Nat.one_le_cast.mpr D.pos
  have hscale : (n : ℝ) ≤ (D * n : ℕ+) := by
    simpa only [PNat.mul_coe, Nat.cast_mul] using le_mul_of_one_le_left hn.le hD
  unfold tilt
  apply sub_le_sub_left
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hscale 2) (by norm_num)

/-- The mean period excess at scale `D n` is at most the mean forward excess charged at scale `n`.
-/
theorem periodMean_le_forward (hPF : IsIIDWeights P F) (h : Plane →L[ℝ] ℝ) (n D : ℕ+)
    {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField} (hd : 0 ≤ h d)
    (R : AdmissibleRoad P (D * n) frame d r U) :
    periodMean h R ≤ ∫ q, forwardExcess h n q.1 (R.rule q) (cutParameter (R.rule q) 0)
      (cutParameter (R.rule q) 1) ∂(P.prod (Measure.infinitePi U.law)) := by
  have := U.countable_index
  have (i : U.Index) := U.probability i
  set μQ := P.prod (Measure.infinitePi U.law) with hμQ
  let A : Config × (U.Index → U.Sample) → ℝ := fun q => forwardExcess h n q.1 (R.rule q)
    (cutParameter (R.rule q) 0) (cutParameter (R.rule q) 1)
  let Hd : Config × (U.Index → U.Sample) → ℝ := fun q =>
    h (Roads.roadCut R q 1) - h (Roads.roadCut R q 0)
  have hH : Integrable Hd μQ := (Roads.integrable_linear_cut R h 1).sub
    (Roads.integrable_linear_cut R h 0)
  have hA : Integrable A μQ := by
    have := Roads.integrable_signedPeriod ((tilt n) • h) R 0
    refine this.congr (Filter.Eventually.of_forall fun q => ?_)
    have hc : roadPeriodCost q.1 (R.rule q) 0 = fractionalOccurrenceCost q.1 (R.rule q)
        (cutParameter (R.rule q) 0) (cutParameter (R.rule q) 1) := by
      simp only [roadPeriodCost, Int.cast_zero, zero_add]
      rfl
    simp only [A, Roads.signedPeriod, forwardExcess, smul_apply, smul_eq_mul, map_sub,
      Roads.roadCut]
    simp only [Int.cast_zero, zero_add]
    rw [hc]
    ring
  obtain ⟨z, hz⟩ := R.period_lattice
  have hz1 : toPlane z = ((D * n : ℕ+) : ℝ) • (((1 : ℤ) : ℝ) • d) := by rw [hz]; simp
  -- the mean displacement of a period
  have hHmean : ∫ q, Hd q ∂μQ = h (toPlane z) := by
    have hcov : ∀ᵐ q ∂μQ, h (Roads.roadCut R q 1) =
        h (Roads.roadCut R (Roads.inputShift U z q) 0) + h (toPlane z) := by
      filter_upwards [R.covariance] with q hq
      obtain ⟨k, hv, hc⟩ := hq 1 z hz1
      have hv' : ∀ j : ℤ, (R.rule q).val.1 (j + k) = (R.rule (Roads.inputShift U z q)).val.1 j +
          z := by
        simpa only [Roads.inputShift, Roads.privateShift, Shape.shift_apply] using hv
      have hc' : ∀ t : ℝ, (R.rule q).val.2 (t + k) = (R.rule (Roads.inputShift U z q)).val.2 t +
          ((1 :
        ℤ) : ℝ) := by
        simpa only [Roads.inputShift, Roads.privateShift, Shape.shift_apply] using hc
      have := Roads.cutPoint_translate k 1 z hv' hc' 0
      simp only [zero_add, Int.cast_one] at this
      rw [← map_add]
      unfold Roads.roadCut
      rw [this]
    have hi0 := Roads.integrable_linear_cut R h 0
    have hmps := Roads.measurePreserving_inputShift hPF U z
    have his : Integrable (fun q => h (Roads.roadCut R (Roads.inputShift U z q) 0)) μQ :=
      hmps.integrable_comp_of_integrable hi0
    have h1 : ∫ q, h (Roads.roadCut R q 1) ∂μQ = ∫ q, h (Roads.roadCut R q 0) ∂μQ + h (toPlane z)
      := by
      rw [integral_congr_ae hcov, integral_add his (integrable_const _), integral_const,
        probReal_univ, one_smul]
      rw [AhlbergHoffman.integral_comp_eq hmps hi0.aestronglyMeasurable]
    simp only [Hd]
    rw [integral_sub (Roads.integrable_linear_cut R h 1) hi0, h1]
    ring
  have hper : periodMean h R = ∫ q, A q ∂μQ - (tilt (D * n) - tilt n) * h (toPlane z) := by
    have hfun : ∀ q, periodExcess h (D * n) q.1 (R.rule q) 0 = A q - (tilt (D * n) - tilt n) * Hd q
      := by
      intro q
      have := (forwardExcess_rescale h n D q.1 (R.rule q) (cutParameter (R.rule q) 0)
        (cutParameter (R.rule q) 1)).2
      simp only [periodExcess, Int.cast_zero, zero_add]
      rw [this]
      simp only [A, Hd, Roads.roadCut, map_sub]
    unfold periodMean
    rw [integral_congr_ae (Filter.Eventually.of_forall hfun), integral_sub hA (hH.const_mul _),
      integral_const_mul, hHmean]
  rw [hper]
  have hmono := tilt_le_tilt_mul n D
  have hdz : 0 ≤ h (toPlane z) := by
    rw [hz, map_smul, smul_eq_mul]
    exact mul_nonneg (by positivity) hd
  have := mul_nonneg (sub_nonneg.2 hmono) hdz
  linarith only [this]

end AhlbergHoffman.Strict.Improvement.PeriodMeanBlocksAux
