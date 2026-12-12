/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.FiniteLatticeDiagnostics
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Exact obstructions for the unrestricted action and its vacuum symbol -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open LeanEinstein.V37Substrate

/-- The oblique wave vector paired with the axial vector of length `3 * q`. -/
def obliqueMomentum (q : ℝ) : LeanDirac.LatticeMomentum := ![2 * q, 2 * q, q]

theorem axial_oblique_symbol_difference (q : ℝ) :
    LeanDirac.c19TransportSymbol (obliqueMomentum q) -
      LeanDirac.c19TransportSymbol (axialMomentum (3 * q)) =
        32 * (1 - Real.cos q) ^ 3 * (1 + Real.cos q) := by
  rw [transport_cartesian (obliqueMomentum q), axial_transport_symbol]
  simp only [obliqueMomentum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [Real.cos_two_mul, Real.cos_three_mul]
  ring

/-- Exact anisotropy also occurs inside the positive certificate's
momentum band. These are continuous local-symbol labels. -/
theorem in_band_direction_obstruction (q : ℝ) (hq : 0 < q) (hqmax : q ≤ 1 / 6) :
    let a := axialMomentum (3 * q)
    let b := obliqueMomentum q
    (∀ j, |a j| ≤ 1 / 2 ∧ |b j| ≤ 1 / 2) ∧ momentumNormSq a = momentumNormSq b ∧
      LeanDirac.c19TransportSymbol a < LeanDirac.c19TransportSymbol b := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have htwo : |2 * q| ≤ 1 / 2 := by rw [abs_of_nonneg (by positivity)]; linarith
    fin_cases j
    · exact ⟨by change |(0 : ℝ)| ≤ 1 / 2; norm_num, htwo⟩
    · exact ⟨by change |(0 : ℝ)| ≤ 1 / 2; norm_num, htwo⟩
    · change |3 * q| ≤ 1 / 2 ∧ |q| ≤ 1 / 2
      rw [abs_of_pos (by positivity), abs_of_pos hq]
      constructor <;> linarith
  · norm_num [momentumNormSq, axialMomentum, obliqueMomentum]
    ring
  · rw [← sub_pos, axial_oblique_symbol_difference]
    have hlt : Real.cos q < 1 := by
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hq.le, by linarith [Real.pi_gt_three]⟩ hq
    have hcos : 0 < Real.cos q := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    exact mul_pos (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hlt) 3)) (by linarith)

/-- On the principal centered branch, a nonzero timelike aligned mode
cannot be sent to an allowed raw rest phase by an ordinary boost.
The invariant uses the phase rate θ/dt throughout. -/
theorem centered_aligned_rest_obstruction (k : LeanDirac.LatticeMomentum)
    (dt θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi)
    (haligned : 2 * (1 - Real.cos θ) = dt ^ 2 * chi0 ^ 2)
    (hpos : 0 < momentumNormSq k) (htimelike : 12 * momentumNormSq k < (θ / dt) ^ 2) :
    ¬ ∃ rest ∈ Set.Icc 0 Real.pi,
      (2 * (1 - Real.cos rest) = dt ^ 2 * chi0 ^ 2 ∨ 2 * (1 - Real.cos rest) = 0) ∧
      (rest / dt) ^ 2 = (θ / dt) ^ 2 - 12 * momentumNormSq k := by
  rintro ⟨rest, hrest, ⟨hMass | hZero, hinvariant⟩⟩
  · have heq : rest = θ := Real.strictAntiOn_cos.injOn hrest hθ (by linarith)
    rw [heq] at hinvariant
    linarith
  · have hzero : rest = 0 := Real.strictAntiOn_cos.injOn hrest ⟨le_rfl, Real.pi_pos.le⟩
      (by rw [Real.cos_zero]; linarith)
    rw [hzero, zero_div, zero_pow (by decide)] at hinvariant
    linarith

end
end LeanLorentz
