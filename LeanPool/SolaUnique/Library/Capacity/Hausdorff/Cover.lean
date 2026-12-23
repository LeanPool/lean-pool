/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Euclidean fine covers of Hausdorff-null sets

A set `E ⊆ ℝⁿ` (coordinate vectors `Fin n → ℝ`) whose `L²` copy `WithLp.toLp 2 '' E` has zero
`s`-dimensional Hausdorff measure, `s > 0`, admits for all `ε, δ > 0` a countable cover by sets
of Euclidean diameter `< δ` (diameter written out with the frozen length `len`) whose diameter
`s`-powers sum to less than `ε`. The cover is the `toLp`-preimage of a near-optimal cover from
`MeasureTheory.Measure.hausdorffMeasure_apply` at scale `δ / 2`.

## Main statements

* `PLaplace.Capacity.exists_fine_cover_of_hausdorff_zero`: the fine cover.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace PLaplace.Capacity

section PH1_helpers

/-- The extended distance between two coordinate vectors in the Euclidean `L²` norm is `len (x -
y)`. -/
theorem PH1_edist_toLp {n : ℕ} (x y : Fin n → ℝ) :
    edist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 y) =
      ENNReal.ofReal (len (x - y)) := by
  rw [edist_dist, EuclideanSpace.dist_eq, len, dot]
  simp only [Real.dist_eq, Pi.sub_apply, sq, abs_mul_abs_self]

/-- The written-out Euclidean diameter of a coordinate set is the extended diameter of its
`L²` copy. -/
theorem PH1_iSup_len_eq_ediam {n : ℕ} (A : Set (Fin n → ℝ)) :
    (⨆ x ∈ A, ⨆ y ∈ A, ENNReal.ofReal (len (x - y))) =
      Metric.ediam (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n))) := by
  simp only [Metric.ediam, iSup_image, PH1_edist_toLp]

end PH1_helpers

/-- For `s > 0`, a set `E` of zero Euclidean `s`-dimensional Hausdorff measure has, for all
`ε, δ > 0`, a countable cover by sets of Euclidean diameter `< δ` whose diameter `s`-powers sum to
less than `ε`. -/
theorem exists_fine_cover_of_hausdorff_zero {n : ℕ} {s : ℝ} (hs : 0 < s)
    {E : Set (Fin n → ℝ)}
    (hE : (Measure.hausdorffMeasure s : Measure (EuclideanSpace ℝ (Fin n)))
      (WithLp.toLp 2 '' E) = 0)
    (ε δ : ℝ≥0) (he : 0 < ε) (hd : 0 < δ) :
    ∃ A : ℕ → Set (Fin n → ℝ), E ⊆ ⋃ j, A j ∧
      (∀ j, (⨆ x ∈ A j, ⨆ y ∈ A j, ENNReal.ofReal (len (x - y))) < (δ : ℝ≥0∞)) ∧
      (∑' j, (⨆ x ∈ A j, ⨆ y ∈ A j, ENNReal.ofReal (len (x - y))) ^ s) < (ε : ℝ≥0∞) := by
  have hδ0 : (δ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  have hr : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) / 2 := ENNReal.half_pos hδ0
  rw [Measure.hausdorffMeasure_apply] at hE
  have hinf := (ENNReal.iSup_eq_zero.1 hE ((δ : ℝ≥0∞) / 2))
  have hinf' := ENNReal.iSup_eq_zero.1 hinf hr
  have hlt := lt_of_eq_of_lt hinf' (show (0 : ℝ≥0∞) < ε by exact_mod_cast he)
  simp only [iInf_lt_iff] at hlt
  obtain ⟨t, hcov, hdiam, hsum⟩ := hlt
  refine ⟨fun j => WithLp.toLp 2 ⁻¹' t j, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov (Set.mem_image_of_mem _ hx))
    exact Set.mem_iUnion.2 ⟨j, hj⟩
  · intro j
    rw [PH1_iSup_len_eq_ediam, Set.image_preimage_eq _ (WithLp.toLp_surjective 2)]
    exact (hdiam j).trans_lt (ENNReal.half_lt_self hδ0 ENNReal.coe_ne_top)
  · refine lt_of_eq_of_lt (tsum_congr fun j => ?_) hsum
    rw [PH1_iSup_len_eq_ediam, Set.image_preimage_eq _ (WithLp.toLp_surjective 2)]
    rcases (t j).eq_empty_or_nonempty with h | h
    · simp [h, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hs]
    · simp [h]

end PLaplace.Capacity

end
