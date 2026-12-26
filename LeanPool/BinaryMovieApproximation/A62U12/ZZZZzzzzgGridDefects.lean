/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzfMarkedCampbell

/-! Explicit bad-boundary probability for S7, uniform in the moving
early/late bins. Includes short visits needed to rule out missed pairs. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open A62U12.Bridge A62U12.Accuracy MeasureTheory Set
open scoped ENNReal NNReal
theorem ordinary_mixture (k c hc) :
    mixedOrd k c hc =
      (2 : ℝ≥0∞)⁻¹ • ordinary k c hc false + (2 : ℝ≥0∞)⁻¹ • ordinary k c hc true := by
  rw [mixedOrd, mixedRoot, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul];
  rfl
/-- Closed time interval of radius `d` around `x`. -/
def timeBand (x d : ℝ) := Icc (x-d) (x+d)
/-- Nonnegative durations lying in the specified time band. -/
def dwellBand (x d : ℝ) : Set ℝ≥0 := (fun t : ℝ≥0 => (t:ℝ)) ⁻¹' timeBand x d
theorem dwellBand_meas (x d : ℝ) : MeasurableSet
    (dwellBand x d) := measurableSet_Icc.preimage measurable_coe_nnreal_real
theorem band_volume (x d : ℝ) : volume (timeBand x d)=ENNReal.ofReal (2*d) := by
  rw [timeBand,Real.volume_Icc];congr 1;ring
theorem dwellBand_upper (x d : ℝ) : expLaw (dwellBand x d)≤ENNReal.ofReal (2*d) := by
  rw [expLaw,withDensity_apply _ (dwellBand_meas ..)]
  calc
    _≤∫⁻ _ in dwellBand x d,
        (1:ℝ≥0∞) ∂clockVol := by
          apply lintegral_mono
          intro t
          exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.val_nonneg))
    _=clockVol (dwellBand x d) := by simp
    _≤volume (timeBand x d) := by
      rw [clockVol,Measure.map_apply (by fun_prop) (dwellBand_meas ..),posVol,
          Measure.restrict_apply ((dwellBand_meas ..).preimage (by fun_prop))]
      apply measure_mono;intro t ht;have e := ht.1;change (t.toNNReal:ℝ)∈timeBand x d at e
      simpa [Real.coe_toNNReal _ ht.2.le] using e
    _=_ := band_volume ..
/-- Origins with an edge near a window endpoint or an in-window duration near a cut. -/
def boundaryBad (I : Set ℝ) (ends cuts : Finset ℝ) (d : ℝ) : Set OriginSpace :=
  (⋃ x∈ends,⋃ j : ℤ,strike (timeBand x d) univ j) ∪ (⋃ x∈cuts,⋃ j : ℤ,strike I (dwellBand x d) j)
theorem boundaryBad_bound (k c hc) {I : Set ℝ} (mI : MeasurableSet I) (ends cuts : Finset ℝ)
    (d : ℝ) :
    mixedOrd k c hc (boundaryBad I ends cuts d) ≤
      ends.card * ENNReal.ofReal (2 * d) + cuts.card * (volume I * ENNReal.ofReal (2 * d)) := by
  let P := mixedOrd k c hc
  apply (measure_union_le _ _).trans; apply add_le_add
  · apply (measure_biUnion_finset_le ..).trans
    calc
      _ ≤ ∑ _x ∈ ends, ENNReal.ofReal (2 * d) :=
        Finset.sum_le_sum
          (fun x _ => by
            simpa [band_volume] using
              marked_crossing_bound k c hc (I := timeBand x d) measurableSet_Icc (E := univ)
                MeasurableSet.univ)
      _ = _ := by simp [nsmul_eq_mul]
  · apply (measure_biUnion_finset_le ..).trans
    calc
      _ ≤ ∑ _x ∈ cuts, volume I * ENNReal.ofReal (2 * d) :=
        Finset.sum_le_sum
          (fun x _ =>
            (marked_crossing_bound k c hc mI (dwellBand_meas x d)).trans
              (mul_le_mul_right (dwellBand_upper x d) _))
      _ = _ := by simp [nsmul_eq_mul]
theorem single_jump_cell {s : Lengths} (hg : good s) (a t h : ℝ) {i j : ℤ} (ij : i < j)
    (one : edge s i - a ∈ Icc t (t + h)) (two : edge s j - a ∈ Icc t (t + h)) :
    (s i : ℝ) ≤ h := by
  have le := (edge_strict hg).monotone (show i + 1 ≤ j by omega); rw [edge_next] at le
  linarith [one.1, two.2]
end A62U12.Ideal
