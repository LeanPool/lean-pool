/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteActualMaximumLocation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FosterKrasikovOscillatoryEnvelope
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.KrasikovHermiteNormalization
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.KrasikovOscillatoryUpperEstimate

/-! # Krasikov hermite mode bound -/

@[expose] public section

namespace PathLaws

/-- The global weighted estimate from Foster–Krasikov Theorem 1 and Krasikov
Lemmas 3–5, evaluated at the actual maximizing point. -/
theorem krasikov_global_weighted_bound (k : ℕ) (hk : 6 ≤ k) (x : ℝ) :
    (2 * (k : ℝ)) ^ (1 / 6 : ℝ) * (physicistsHermite k x ^ 2 * Real.exp (-x ^ 2)) ≤
      (2 / 3) * krasikovConstant k hk *
        Real.exp (15 / 8 * (1 + 12 / (4 * (2 * (k : ℝ)) ^ (1 / 3 : ℝ) - 9))) := by
  -- Locate the global maximum in the domain of the oscillatory estimate.
  obtain ⟨ω, hω, hpos, hmax, hcrit, hloc, hlower, hend, hupper⟩ :=
    physicistsHermite_maximum_location k hk
  have hkR : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : ω ^ 2 < 2 * (k : ℝ) - 3 / 2 := by linarith
  have he := foster_krasikov_oscillatory_envelope k hk ω hx
  dsimp only at he
  have hc : (if k % 2 = 0 then
      2 * (k : ℝ) * Real.sqrt (4 * (k : ℝ) - 2) / Real.sqrt (8 * (k : ℝ) ^ 2 - 8 * k + 3) *
        ((k.factorial : ℝ) ^ 2 / ((k / 2).factorial : ℝ) ^ 2)
      else Real.sqrt (16 * (k : ℝ) ^ 2 - 16 * k + 6) / Real.sqrt (2 * (k : ℝ) - 1) *
        ((k.factorial : ℝ) * ((k - 1).factorial : ℝ) / (((k - 1) / 2).factorial : ℝ) ^ 2)) =
      krasikovConstant k hk := by
    unfold krasikovConstant
    by_cases h : k % 2 = 0
    · have hv : Even k := Nat.even_iff.mpr h
      simp only [h, hv, ite_true]
      ring
    · have hv : ¬ Even k := by simpa [Nat.even_iff] using h
      have hd : (k - 1) / 2 = k / 2 := by omega
      simp only [h, hv, ite_false, hd]
      ring
  rw [hc] at he
  -- Compare the scalar envelope on the maximum-location interval.
  have hs := krasikov_fg_upper_comparison hkR hlower.le hupper
  have hC : 0 ≤ krasikovConstant k hk := by
    unfold krasikovConstant
    split <;> positivity
  have hroot : 0 ≤ (2 * (k : ℝ)) ^ (1 / 6 : ℝ) := by positivity
  have hinv : (2 * (k : ℝ)) ^ (1 / 6 : ℝ) *
      (2 * (k : ℝ)) ^ (-1 / 6 : ℝ) = 1 := by
    rw [show (-1 / 6 : ℝ) = -(1 / 6) by ring, Real.rpow_neg (by positivity)]
    exact mul_inv_cancel₀ (by positivity)
  calc
    _ ≤ (2 * (k : ℝ)) ^ (1 / 6 : ℝ) *
        (physicistsHermite k ω ^ 2 * Real.exp (-ω ^ 2)) := mul_le_mul_of_nonneg_left (hmax x) hroot
    _ ≤ (2 * (k : ℝ)) ^ (1 / 6 : ℝ) * (krasikovConstant k hk * _) :=
      mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using he) hroot
    _ ≤ (2 * (k : ℝ)) ^ (1 / 6 : ℝ) * (krasikovConstant k hk * _) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs.le hC) hroot
    _ = _ := by
      calc
        _ = ((2 * (k : ℝ)) ^ (1 / 6 : ℝ) * (2 * (k : ℝ)) ^ (-1 / 6 : ℝ)) * ((2 / 3) *
          krasikovConstant k hk * Real.exp (15 / 8 * (1 + 12 / (4 * (2 * (k : ℝ)) ^ (1 / 3 : ℝ) -
          9)))) := by ring
        _ = _ := by rw [hinv, one_mul]

/-- The normalized Hermite mode estimate in Adler–van Moerbeke (7.8), from
`krasikov_global_weighted_bound` and `hermiteMode_bound_of_krasikov`. -/
theorem hermiteMode_krasikov_bound :
    ∃ C > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ x : ℝ,
      |hermiteMode k x| ≤ C * (k : ℝ) ^ (-(1 : ℝ) / 12) := by
  -- Apply the checked Stirling normalization and coordinate conversion.
  simpa only [neg_div] using hermiteMode_bound_of_krasikov krasikov_global_weighted_bound

end PathLaws
