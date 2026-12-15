/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
import Mathlib.Topology.Order.Compact

/-! Spatial cells and kinetic bounds for the equal time steps in the ratio estimate. -/

@[expose] public section

noncomputable section

open MeasureTheory Set FPPFluctuations.Arr

namespace FPPFluctuations.Ratio

/-- The `i`-th of `n` equal steps of the unit interval. -/
def stepPair (n : ℕ) (hn : 0 < n) (i : Fin n) : TimePair :=
  pair ((i : ℚ) / n) (((i : ℚ) + 1) / n)
    (div_lt_div_of_pos_right (lt_add_one _) (by exact_mod_cast hn))

/-- The cell supremum of the absolute correction on the pair of cells. -/
def cellSup (ζ : FieldArray) (p : TimePair) (w : ℝ) (j k : ℤ) : ℝ :=
  ⨆ (x : Set.Icc (j * w) ((j + 1) * w)) (y : Set.Icc (k * w) ((k + 1) * w)),
    |ζ p ((x : ℝ), (y : ℝ)) - kin p.dur x y|

/-- The closed spatial cell with label `j`. -/
def ratioCell (w : ℝ) (j : ℤ) : Set ℝ := Icc (j * w) ((j + 1) * w)

/-- The absolute correction on a pair of cells for one field. -/
def ratioCellSup (f : FieldMap) (r w : ℝ) (j k : ℤ) : ℝ :=
  ⨆ (x : ratioCell w j) (y : ratioCell w k), |f (x, y) - kin r x y|

theorem stepPair_dur {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ((stepPair n hn i).dur : ℝ) = 1 / n := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  change (((((i : ℚ) + 1) / n - (i : ℚ) / n : ℚ)) : ℝ) = _
  rw [← sub_div]
  norm_num

theorem ratioCell_left_mem {w : ℝ} (hw : 0 ≤ w) (j : ℤ) :
    (j : ℝ) * w ∈ ratioCell w j :=
  ⟨le_rfl, mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hw⟩

private theorem ratioCellSup_eq_iSup (f : FieldMap) (r w : ℝ) (j k : ℤ) :
    ratioCellSup f r w j k =
      ⨆ z : ratioCell w j × ratioCell w k, |f (z.1, z.2) - kin r z.1 z.2| := by
  unfold ratioCellSup
  symm
  apply ciSup_prod
  let g : ℝ × ℝ → ℝ := fun z => |f z - kin r z.1 z.2|
  have hg : Continuous g := by
    unfold g kin
    fun_prop
  have hc : IsCompact (ratioCell w j ×ˢ ratioCell w k) := isCompact_Icc.prod isCompact_Icc
  refine (hc.bddAbove_image hg.continuousOn).mono ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨(z.1, z.2), ⟨z.1.property, z.2.property⟩, rfl⟩

private theorem ratioCellSup_eq_sSup (f : FieldMap) (r w : ℝ) (j k : ℤ) :
    ratioCellSup f r w j k =
      sSup ((fun z : ℝ × ℝ => |f z - kin r z.1 z.2|) '' (ratioCell w j ×ˢ ratioCell w k)) := by
  rw [ratioCellSup_eq_iSup, iSup]
  congr 1
  ext a
  exact ⟨fun ⟨z, hz⟩ => ⟨(z.1, z.2), ⟨z.1.property, z.2.property⟩, hz⟩,
    fun ⟨z, hz, ha⟩ => ⟨(⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩), ha⟩⟩

theorem continuous_ratioCellSup (r w : ℝ) (j k : ℤ) :
    Continuous (fun f : FieldMap => ratioCellSup f r w j k) := by
  simp_rw [ratioCellSup_eq_sSup]
  apply (isCompact_Icc.prod isCompact_Icc).continuous_sSup
  have he : Continuous (fun q : FieldMap × (ℝ × ℝ) => q.1 q.2) := continuous_eval
  unfold kin
  fun_prop

theorem abs_sub_kin_le_ratioCellSup (f : FieldMap) (r : ℝ) {w : ℝ} {j k : ℤ}
    {x y : ℝ} (hx : x ∈ ratioCell w j) (hy : y ∈ ratioCell w k) :
    |f (x, y) - kin r x y| ≤ ratioCellSup f r w j k := by
  rw [ratioCellSup_eq_sSup]
  refine le_csSup ?_ (mem_image_of_mem _ (show (x, y) ∈ ratioCell w j ×ˢ ratioCell w k from ⟨hx,
    hy⟩))
  apply (isCompact_Icc.prod isCompact_Icc).bddAbove_image
  apply Continuous.continuousOn
  have hf := f.continuous
  unfold kin
  fun_prop

theorem ratioCellSup_nonneg (f : FieldMap) (r : ℝ) {w : ℝ} (hw : 0 ≤ w) (j k : ℤ) :
    0 ≤ ratioCellSup f r w j k :=
  (abs_nonneg _).trans (abs_sub_kin_le_ratioCellSup f r
    (ratioCell_left_mem hw j) (ratioCell_left_mem hw k))

theorem mem_ratioCell_floor {w : ℝ} (hw : 0 < w) (x : ℝ) :
    x ∈ ratioCell w ⌊x / w⌋ := by
  refine ⟨(le_div_iff₀ hw).mp (Int.floor_le _), (div_lt_iff₀ hw).mp ?_ |>.le⟩
  exact Int.lt_floor_add_one _

theorem ratio_kinetic_cell_lower {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 < B)
    {j k : ℤ} {x y : ℝ} (hx : x ∈ ratioCell (Real.sqrt (B / n)) j)
    (hy : y ∈ ratioCell (Real.sqrt (B / n)) k) :
    B * (((k : ℝ) - j) ^ 2 / 4 - 1 / 2) ≤ kin (1 / n) x y := by
  let w := Real.sqrt (B / n)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hw : w ^ 2 = B / n := Real.sq_sqrt (by positivity)
  have hB' : w ^ 2 * n = B := (eq_div_iff hn'.ne').mp hw
  change (j : ℝ) * w ≤ x ∧ x ≤ ((j : ℝ) + 1) * w at hx
  change (k : ℝ) * w ≤ y ∧ y ≤ ((k : ℝ) + 1) * w at hy
  let d := ((k : ℝ) - j) * w
  have hlo : -w ≤ d - (y - x) := by dsimp [d]; nlinarith only [hx.1, hy.2]
  have hhi : d - (y - x) ≤ w := by dsimp [d]; nlinarith only [hx.2, hy.1]
  have hs : (d - (y - x)) ^ 2 ≤ w ^ 2 :=
    sq_le_sq' hlo hhi
  have hd : d ^ 2 ≤ 2 * (y - x) ^ 2 + 2 * w ^ 2 := by
    nlinarith only [hs, sq_nonneg (d - 2 * (y - x))]
  have hh := mul_le_mul_of_nonneg_right hd hn'.le
  have hk : kin (1 / (n : ℝ)) x y = (y - x) ^ 2 * n / 2 := by
    unfold kin
    field_simp
  rw [hk, ← hB']
  dsimp [d] at hh
  nlinarith only [hh]

end FPPFluctuations.Ratio
