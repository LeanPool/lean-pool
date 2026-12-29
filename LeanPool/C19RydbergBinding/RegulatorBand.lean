/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.NativeProbe

/-! # The free transverse regulator propagation band -/

@[expose] public section

namespace Rydberg.RegulatorBand

open Stage1Native Stage1Native.SharedAction
open scoped BigOperators
noncomputable section

/-- Set of cubic lattice sites for the free regulator comparison. -/
abbrev S := CubicSite
/-- Free regulator C19 spatial operator. -/
abbrev L := Rydberg.Native.stencil

/-- Axial lattice plane wave with a prescribed wavenumber. -/
def axisPhase (z : ℂ) (i : S) : ℂ := z ^ (i 0)

theorem c19_axis_symbol (z : ℂ) (hz : z ≠ 0) (i : S) :
    2 * L (axisPhase z) i = 12 * (2 - z - z⁻¹) * axisPhase z i := by
  have phase (j : C19Neighbor) :
      axisPhase z (infiniteGeometry.neighbor i j) =
        axisPhase z i * z ^ (c19Coord 0 j) := by
    unfold axisPhase infiniteGeometry
    exact zpow_add₀ hz _ _
  change 2 * scalarC19Laplacian infiniteGeometry (axisPhase z) i = _
  unfold scalarC19Laplacian
  simp_rw [phase]
  rw [Finset.mul_sum]
  have h (j : C19Neighbor) :
      2 * ((c19Weight j : ℂ) * (axisPhase z i - axisPhase z i * z ^ (c19Coord 0 j))) =
        (2 * (c19Weight j : ℂ) * (1 - z ^ (c19Coord 0 j))) * axisPhase z i := by ring
  simp only [h, ← Finset.sum_mul]
  congr 1
  change (∑ j : C19Neighbor,
    2 * (LeanDirac.c19Weight j : ℂ) * (1 - z ^ LeanDirac.c19Coord 0 j)) = _
  simp [Fin.sum_univ_succ, LeanDirac.c19Coord, LeanDirac.c19Weight]
  ring

/-- The exact V3.7 transverse χ spring at the quiet far-field
threshold has an axial traveling wave at every squared frequency
between 0 and 48. These are extended waves. -/
theorem quiet_free_regulator_band (q : ℝ) (h₀ : 0 ≤ q) (h₁ : q ≤ 48) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧
      ∀ i, Rydberg.Native.restoring (fun _ => 0) (fun _ => 19)
        (fun _ => 0) (axisPhase z) i = (q : ℂ) * axisPhase z i := by
  let k := q / 12
  have hk : 0 ≤ V2.centeredPhaseRateSq 1 k := by
    unfold V2.centeredPhaseRateSq
    dsimp [k]
    apply mul_nonneg (by positivity)
    linarith
  let z := V2.harmonicPhaseStep 1 k
  obtain ⟨norm, eq⟩ := V2.harmonic_phase_step_laws 1 k hk
  have hn : Complex.normSq z = 1 := norm
  have he : z ^ 2 = (2 - (k : ℂ)) * z - 1 := by simpa [z] using eq
  have nz : z ≠ 0 := by intro h; simp [h] at hn
  have hz : 2 - z - z⁻¹ = (k : ℂ) := by
    apply (mul_left_cancel₀ nz)
    calc
      z * (2 - z - z⁻¹) = 2 * z - z ^ 2 - 1 := by field_simp [nz]
      _ = z * (k : ℂ) := by rw [he]; ring
  refine ⟨z, hn, fun i => ?_⟩
  have hc := c19_axis_symbol z nz i
  rw [hz] at hc
  have hm : 12 * (k : ℂ) = (q : ℂ) := by simp [k]; ring
  rw [hm] at hc
  simp only [Rydberg.Native.restoring, Complex.normSq_ofNat, zero_add,
    show ((19 : ℝ) * 19) = 361 by norm_num, sub_self, zero_pow (by decide : 5 ≠ 0),
    mul_zero, zero_div, Complex.ofReal_zero, map_zero, zero_mul, sub_zero]
  exact hc

end
end Rydberg.RegulatorBand
