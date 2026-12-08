/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.SpectrumStages
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stage growth and rational rounding for the spectrum

Dai, Lathrop, Lutz and Mayordomo (2004), Theorems 6.2 and 6.3.
Each data width rounds down the prescribed fraction of a row. A partial
cycle has negligible length relative to the stage.
-/

@[expose] public section



namespace Agafonov.FSD

open Filter Topology

private theorem rat_cast_num_natAbs (r : ℚ) (hr : 0 ≤ r) :
    (r : ℝ) = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
  have hn : 0 ≤ r.num := Rat.num_nonneg.mpr hr
  have he := congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hn)
  rw [Int.cast_natCast] at he
  rw [Rat.cast_def, he]

/-- The floor used for a data width has an error in `[0,1)` lanes. -/
theorem spectrumDataWidth_rounding (r : ℚ) (hr : 0 ≤ r) (m : ℕ) :
    0 ≤ (r : ℝ) * spectrumWidth m - spectrumDataWidth r m ∧
      (r : ℝ) * spectrumWidth m - spectrumDataWidth r m < 1 := by
  let n := r.num.natAbs * spectrumWidth m
  have hd : 0 < r.den := r.den_pos
  have hdR : (0 : ℝ) < r.den := by exact_mod_cast hd
  have hlo : (n / r.den : ℕ) * r.den ≤ n := Nat.div_mul_le_self _ _
  have hhi : n < (n / r.den + 1) * r.den := by
    have hmod := Nat.mod_lt n hd
    have hsum := Nat.mod_add_div n r.den
    rw [Nat.add_mul, Nat.mul_comm (n / r.den) r.den]
    omega
  have hloR : (n / r.den : ℕ) ≤ (n : ℝ) / (r.den : ℝ) := by
    apply (le_div_iff₀ hdR).mpr
    exact_mod_cast hlo
  have hhiR : (n : ℝ) / (r.den : ℝ) < ((n / r.den : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hdR).mpr
    exact_mod_cast hhi
  have he : (r : ℝ) * spectrumWidth m = (n : ℝ) / (r.den : ℝ) := by
    rw [rat_cast_num_natAbs r hr, div_mul_eq_mul_div]
    simp only [n, Nat.cast_mul]
  rw [he]
  change 0 ≤ _ - ((n / r.den : ℕ) : ℝ) ∧ _ - ((n / r.den : ℕ) : ℝ) < 1
  constructor <;> linarith only [hloR, hhiR]

theorem spectrumDataWidth_le (r : ℚ) (hr : 0 ≤ r) (h₁ : r ≤ 1) (m : ℕ) :
    spectrumDataWidth r m ≤ spectrumWidth m := by
  have ha := (spectrumDataWidth_rounding r hr m).1
  have h₁R : (r : ℝ) ≤ 1 := by exact_mod_cast h₁
  have hh := mul_le_mul_of_nonneg_right h₁R (Nat.cast_nonneg (spectrumWidth m))
  exact_mod_cast (show (spectrumDataWidth r m : ℝ) ≤ spectrumWidth m by linarith)

theorem spectrumWidth_tendsto : Tendsto spectrumWidth atTop atTop := by
  refine tendsto_atTop.mpr (fun b => eventually_atTop.mpr ⟨2 ^ (2 * b), fun m hm => ?_⟩)
  have h := spectrumWidth_large b m (hm.trans (Nat.le_succ m))
  exact ((show b < 2 ^ b from Nat.lt_two_pow_self).le).trans h

/-- Full cycles use all low data bits of the row index. -/
def spectrumCycleLength (r : ℚ) (m : ℕ) : ℕ :=
  spectrumWidth m * 2 ^ spectrumDataWidth r m

/-- The proportion of a stage lost to its final incomplete cycle tends to zero. -/
theorem spectrumCycleLength_relative_tendsto (r : ℚ) (hr : 0 ≤ r) (h₁ : r ≤ 1) :
    Tendsto (fun m : ℕ => (spectrumCycleLength r m : ℝ) / 2 ^ m) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun m : ℕ => ((2 : ℝ)⁻¹) ^ spectrumWidth m) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp spectrumWidth_tendsto
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ hsmall
  filter_upwards [spectrumWidth_tendsto.eventually_ge_atTop 4] with m hm
  let b := spectrumWidth m
  have hb : 4 ≤ b := hm
  have hn : 3 * b ≤ m := by
    have hsq : b ^ 2 ≤ m + 1 := spectrumWidth_sq_le m
    have hmul := Nat.mul_le_mul_right b hb
    nlinarith
  have hlen : spectrumCycleLength r m ≤ 2 ^ (m - b) := by
    unfold spectrumCycleLength
    change b * 2 ^ spectrumDataWidth r m ≤ _
    calc
      b * 2 ^ spectrumDataWidth r m ≤ 2 ^ b * 2 ^ b :=
        Nat.mul_le_mul ((show b < 2 ^ b from Nat.lt_two_pow_self).le) (Nat.pow_le_pow_right (by
          decide)
          (spectrumDataWidth_le r hr h₁ m))
      _ = 2 ^ (b + b) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hlenR : (spectrumCycleLength r m : ℝ) ≤ (2 : ℝ) ^ (m - b) := by exact_mod_cast hlen
  have hden : (0 : ℝ) < 2 ^ m := by positivity
  apply (div_le_iff₀ hden).mpr
  change (spectrumCycleLength r m : ℝ) ≤ ((2 : ℝ)⁻¹) ^ b * 2 ^ m
  conv_rhs => rw [← Nat.sub_add_cancel (show b ≤ m by omega), pow_add]
  calc
    (spectrumCycleLength r m : ℝ) ≤ (2 : ℝ) ^ (m - b) := hlenR
    _ = _ := by
      rw [inv_pow, ← mul_assoc, mul_comm (((2 : ℝ) ^ b)⁻¹) ((2 : ℝ) ^ (m - b)),
        mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

end Agafonov.FSD
