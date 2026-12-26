/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.DensityGradient.Bounds
public import LeanPool.DensityGradient.C19Density

/-!
# Exact prediction table

Density ratio x, sector A mass 511x/1000 MeV declared calibration,
stiffness 12x/361, gap squared. Falsifiable form: gradient sign
and magnitude at stated `Dr` (`pred_sign`), constant-density
recovery, heavy/light gradient ratio. Candidate only.
-/

namespace LeanPool.DensityGradient

public section

theorem pred_gap_sq_1 : sectorA 1 * sectorA 1
    = 261121/1000000 := by
  simpa only [sectorA_lab] using lab_gap_sq

theorem pred_stiffness_2 : stiffness 2 = 24/361 := by
  simp [stiffness] <;> grind

theorem pred_sectorA_3 : sectorA 3 = 1533/1000 := by
  simp [sectorA] <;> grind
theorem pred_stiffness_3 : stiffness 3 = 36/361 := by
  simp [stiffness] <;> grind
theorem pred_gap_sq_3 : sectorA 3 * sectorA 3
    = 2350089/1000000 := by
  rw [pred_sectorA_3] <;> grind
theorem pred_sectorA_4 : sectorA 4 = 2044/1000 := by
  simp [sectorA] <;> grind
theorem pred_stiffness_4 : stiffness 4 = 48/361 := by
  simp [stiffness] <;> grind
theorem pred_gap_sq_4 : sectorA 4 * sectorA 4
    = 4177936/1000000 := by
  rw [pred_sectorA_4] <;> grind
theorem pred_sectorA_5 : sectorA 5 = 2555/1000 := by
  simp [sectorA] <;> grind
theorem pred_stiffness_5 : stiffness 5 = 60/361 := by
  simp [stiffness] <;> grind
theorem pred_gap_sq_5 : sectorA 5 * sectorA 5
    = 6528025/1000000 := by
  rw [pred_sectorA_5] <;> grind
theorem pred_sectorA_6 : sectorA 6 = 3066/1000 := by
  simp [sectorA] <;> grind
theorem pred_stiffness_6 : stiffness 6 = 72/361 := by
  simp [stiffness] <;> grind
theorem pred_gap_sq_6 : sectorA 6 * sectorA 6
    = 9400356/1000000 := by
  rw [pred_sectorA_6] <;> grind
theorem pred_sectorA_8 : sectorA 8 = 4088/1000 := by
  simp [sectorA] <;> grind
theorem pred_stiffness_8 : stiffness 8 = 96/361 := by
  simp [stiffness] <;> grind
theorem pred_gap_sq_8 : sectorA 8 * sectorA 8
    = 16711744/1000000 := by
  rw [pred_sectorA_8] <;> grind
theorem pred_sectorA_10 : sectorA 10 = 5110/1000 := by
  simp [sectorA] <;> grind
theorem pred_stiffness_10 : stiffness 10 = 120/361 := by
  simp [stiffness] <;> grind
theorem pred_gap_sq_10 : sectorA 10 * sectorA 10
    = 26112100/1000000 := by
  rw [pred_sectorA_10] <;> grind
theorem pred_sectorA_12 : sectorA 12 = 6132/1000 := by
  simp [sectorA] <;> grind
theorem pred_stiffness_12 : stiffness 12 = 144/361 := by
  simp [stiffness] <;> grind
theorem pred_gap_sq_12 : sectorA 12 * sectorA 12
    = 37601424/1000000 := by
  rw [pred_sectorA_12] <;> grind
theorem pred_sectorA_20 : sectorA 20 = 10220/1000 := by
  simp [sectorA] <;> grind
theorem pred_stiffness_20 : stiffness 20 = 240/361 := by
  simp [stiffness] <;> grind
theorem pred_gap_sq_20 : sectorA 20 * sectorA 20
    = 104448400/1000000 := by
  rw [pred_sectorA_20] <;> grind

/-- The fractions are the continuum peak slopes of the gate's three tanh ramps,
obtained by dividing amplitude by width. They serve as prescribed forward
differences in the rational model. The gate's sampled numerical maxima are
approximately `0.004998959`, `0.024870600`, and `0.085721532`.
With the second spinor component equal to one, the first gradient component
is the negative of the prescribed difference.

See the [gate script](https://zenodo.org/api/records/25661461/files/01-density-gradient-gate.py/content)
and [results](https://zenodo.org/api/records/25661461/files/01-density-gradient-results.json/content). -/
theorem pred_ramp_table (r:Field)(psi:Spinor)(n:Nat)
    (hp:psi.2 n = 1) :
    (D r n = 1/200 → (gradTerm r psi).1 n = -1/200)
    ∧ (D r n = 1/40 → (gradTerm r psi).1 n = -1/40)
    ∧ (D r n = 7/80 → (gradTerm r psi).1 n = -7/80) := by
  refine ⟨?_, fun hr => pred_sign r psi n hr hp, ?_⟩
  · intro hr
    rw [gradTerm_fst, hr, hp, Rat.mul_one] <;> grind
  · intro hr
    rw [gradTerm_fst, hr, hp, Rat.mul_one] <;> grind

/-- Heavy sector gradient exceeds light at same Dr > 0. -/
theorem heavy_grad_dominates {dr:Rat}(h:0<dr) :
    (1/200000000) * dr < (511/1000) * dr := by
  have := Rat.mul_lt_mul_of_pos_right
    (show (1/200000000:Rat) < 511/1000 by grind) h
  grind

end

end LeanPool.DensityGradient
