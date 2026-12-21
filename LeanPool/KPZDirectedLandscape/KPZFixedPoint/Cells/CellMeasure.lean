/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Cells.Coordinates
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmMeasure
public import LeanPool.KPZDirectedLandscape.TASEP.Gap.GapCarrier
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Exact cell measure

Each allowed integer is the image of a real cell of width `√ε` in its
tag's half-line. The threshold itself is removed from the first cell.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Apply the lattice coordinate map while retaining the observation tag. -/
noncomputable def packedCellPoint {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (ξ b : Fin m → ℝ) (v : Fin m × ℝ) : Fin m × ℤ :=
  (v.1, packedCell h ε (ξ v.1) (b v.1) v.2)

theorem measurable_packedCellPoint {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (ξ b : Fin m → ℝ) :
    Measurable (packedCellPoint h ε ξ b) := by
  refine measurable_fst.prodMk ?_
  have hb : Measurable fun v : Fin m × ℝ => b v.1 :=
    (measurable_of_countable b).comp measurable_fst
  have hc : Measurable fun v : Fin m × ℝ => TASEP.latticeObservation h ε (ξ v.1) - 1 :=
    (measurable_of_countable fun i => TASEP.latticeObservation h ε (ξ i) - 1).comp measurable_fst
  exact hc.sub (Int.measurable_floor.comp ((measurable_snd.sub hb).div_const _))

private theorem packedCell_floor_fiber {d : ℝ} (hd : 0 < d) (b : ℝ) (n : ℤ)
    (v : ℝ) :
    ⌊(v - b) / d⌋ = n ↔ v ∈ Ico (b + (n : ℝ) * d) (b + ((n : ℝ) + 1) * d) := by
  rw [Int.floor_eq_iff, mem_Ico, le_div_iff₀ hd, div_lt_iff₀ hd]
  constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith only [hl], by linarith only [hu]⟩

private theorem packedCell_volume_fiber {d : ℝ} (hd : 0 < d) (b : ℝ) (n : ℤ) :
    volume ({v : ℝ | ⌊(v - b) / d⌋ = n} ∩ Ioi b) =
      if 0 ≤ n then ENNReal.ofReal d else 0 := by
  let L := b + (n : ℝ) * d
  let U := b + ((n : ℝ) + 1) * d
  have hcell : {v : ℝ | ⌊(v - b) / d⌋ = n} = Ico L U :=
    Set.ext (packedCell_floor_fiber hd b n)
  rw [hcell]
  split_ifs with hn
  · have hbL : b ≤ L := le_add_of_nonneg_right
      (mul_nonneg (by exact_mod_cast hn) hd.le)
    have hdiff : Ico L U ∩ Ioi b = Ico L U \ {b} := by
      ext v
      change (v ∈ Ico L U ∧ b < v) ↔ (v ∈ Ico L U ∧ v ≠ b)
      exact and_congr_right fun hv =>
        ⟨fun hlt => hlt.ne', fun hne => (hbL.trans hv.1).lt_of_ne hne.symm⟩
    rw [hdiff, measure_sdiff_null Real.volume_singleton, Real.volume_Ico]
    congr 1
    dsimp [L, U]
    ring
  · have hn' : n + 1 ≤ 0 := by omega
    have hnr : (n : ℝ) + 1 ≤ 0 := by exact_mod_cast hn'
    have hUb : U ≤ b := add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hnr hd.le)
    have hempty : Ico L U ∩ Ioi b = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro v ⟨hv, hb⟩
      exact (hb.not_gt (hv.2.trans_le hUb))
    rw [hempty, measure_empty]

/-- Every singleton in the discrete half-line receives one cell's volume. -/
theorem map_packedCellPoint {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (ξ b : Fin m → ℝ) :
    (fredholmMeasure b).map (packedCellPoint h ε ξ b) =
      ENNReal.ofReal (Real.sqrt ε.val) •
        TASEP.gapMeasure (fun i => ((TASEP.latticeObservation h ε (ξ i) - 1 : ℤ) : ℝ)) := by
  apply Measure.ext_of_singleton
  rintro ⟨i, z⟩
  let c : ℤ := TASEP.latticeObservation h ε (ξ i) - 1
  let d := Real.sqrt ε.val
  have hd : 0 < d := Real.sqrt_pos_of_pos ε.property
  have hf := measurable_packedCellPoint h ε ξ b
  rw [Measure.map_apply hf (measurableSet_singleton _), fredholmMeasure,
    Measure.restrict_apply (hf (measurableSet_singleton _))]
  have hfiber :
      packedCellPoint h ε ξ b ⁻¹' {(i, z)} ∩ {v | b v.1 < v.2} =
        {i} ×ˢ ({v : ℝ | ⌊(v - b i) / d⌋ = c - z} ∩ Ioi (b i)) := by
    ext v
    obtain ⟨j, v⟩ := v
    change ((j, packedCell h ε (ξ j) (b j) v) = (i, z) ∧ b j < v) ↔
      (j = i ∧ ⌊(v - b i) / d⌋ = c - z ∧ b i < v)
    rw [Prod.mk.injEq, and_assoc]
    refine and_congr_right fun hji => ?_
    subst j
    exact and_congr_left' (show c - ⌊(v - b i) / d⌋ = z ↔ _ by omega)
  rw [hfiber, Measure.prod_prod, Measure.count_singleton, one_mul, packedCell_volume_fiber hd,
    smul_apply, TASEP.gapMeasure, Measure.restrict_apply (measurableSet_singleton _)]
  have hcast : (z : ℝ) ≤ (c : ℝ) ↔ 0 ≤ c - z := by
    rw [sub_nonneg, Int.cast_le]
  let allowed : Set (Fin m × ℤ) :=
    {p | (p.2 : ℝ) ≤ ((TASEP.latticeObservation h ε (ξ p.1) - 1 : ℤ) : ℝ)}
  change ((if 0 ≤ c - z then ENNReal.ofReal d else 0) : ℝ≥0∞) =
    ENNReal.ofReal d * Measure.count ({(i, z)} ∩ allowed)
  have hallowed : (i, z) ∈ allowed ↔ 0 ≤ c - z := hcast
  split_ifs with hz
  · rw [singleton_inter_of_mem (hallowed.mpr hz), Measure.count_singleton, mul_one]
  · rw [singleton_inter_eq_empty.mpr (fun hm => hz (hallowed.mp hm)), measure_empty, mul_zero]

end KPZDirectedLandscape.KPZFixedPoint
