/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Gap.GapCarrier2
public import LeanPool.KPZDirectedLandscape.TASEP.Encode.Restrictions
public import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Terminal
import Mathlib.Probability.ConditionalProbability

/-! Finite signed void probabilities on the observed TASEP layers. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem rectangle_gap_iff {N m : ℕ} (labels : Fin m ↪ Fin N) (a : Fin m → ℝ)
    {L U : ℤ} (hU : ∀ i, ⌊a i⌋ ≤ U) {A : ParticleArray N}
    (hA : A ∈ rectangleArrays N L U) (hi : arrayInterlaces A) :
    (∀ p ∈ gapRectangleSites labels a (L := L) hU, ¬arrayHasPoint A (p.1, p.2.val)) ↔
      ∀ i, a i < (arrayEdge A (labels i) : ℝ) := by
  constructor
  · intro h i
    by_contra! hle
    let z : ↥(gapWindow a L) :=
      ⟨(i, arrayEdge A (labels i)),
        mem_gapWindow.mpr ⟨(mem_rectangleArrays.mp hA (labels i) 0).1, hle⟩⟩
    exact h (gapRectangleEmbedding labels a hU z)
      (Finset.mem_map.mpr ⟨z, Finset.mem_univ _, rfl⟩) ⟨0, rfl⟩
  · intro h p hp
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hp
    rintro ⟨j, hj⟩
    have hm : A (labels z.val.1) 0 ≤ A (labels z.val.1) j :=
      (strictMono_arrayRow A hi _).monotone (Fin.zero_le j)
    change A (labels z.val.1) j = z.val.2 at hj
    rw [hj] at hm
    exact (not_lt_of_ge ((Int.cast_le.mpr hm).trans (mem_gapWindow.mp z.property).2))
      (h z.val.1)

open Classical in
/-- Sum the array weights over interlacing arrays satisfying the gap restrictions. -/
noncomputable def rectangleGapWeight {N m : ℕ} (t : ℝ≥0) (y : Config N)
    (labels : Fin m ↪ Fin N) (a : Fin m → ℝ) (L U : ℤ) : ℝ :=
  ∑ A ∈ rectangleArrays N L U with arrayInterlaces A ∧
    (∀ i, a i < (arrayEdge A (labels i) : ℝ)), arrayTerminalWeight (bfpsTerminal t y) A

open Classical in
/-- The normalized gap weight is a finite determinant on the fixed window. -/
theorem rectangle_gap_weight_div {N m : ℕ} (t : ℝ≥0) (y : Config N)
    (labels : Fin m ↪ Fin N) (a : Fin m → ℝ) {L U : ℤ}
    (hU : ∀ i, ⌊a i⌋ ≤ U) (hZ : rectangleSignedMass L U (bfpsTerminal t y) ≠ 0) :
    let e := gapRectangleEmbedding labels a hU
    let K := signedLayerKernel rectangleB (rectangleC (bfpsTerminal t y)) (1 - rectangleW)
      rectangle_one_sub_W_det_ne_zero (rectangle_moment_det_ne_zero _ hZ)
    rectangleGapWeight t y labels a L U / rectangleSignedMass L U (bfpsTerminal t y) =
      (1 - K.submatrix e e).det := by
  dsimp only
  let O := gapRectangleSites labels a (L := L) hU
  have he := rectangle_void (bfpsTerminal t y) hZ O
  dsimp only at he
  let e : ↥(gapWindow a L) ≃ ↥O := gapRectangleEquiv labels a hU
  have hreindex (M : Matrix ↥O ↥O ℝ) :
      (1 - M).det = (1 - M.submatrix e e).det := by
    calc
      _ = ((1 - M).submatrix e e).det := (Matrix.det_submatrix_equiv_self e _).symm
      _ = _ := by
        change ((1 : Matrix ↥O ↥O ℝ).submatrix e e - M.submatrix e e).det = _
        rw [Matrix.submatrix_one e e.injective]
  rw [hreindex, Matrix.submatrix_submatrix] at he
  refine Eq.trans ?_ he
  congr 1
  unfold rectangleGapWeight
  rw [← Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A hA => ?_
  obtain ⟨hb, hi⟩ := Finset.mem_filter.mp hA
  exact if_congr (rectangle_gap_iff labels a hU hb hi).symm rfl rfl

end KPZDirectedLandscape.TASEP
