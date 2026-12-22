/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.PhysicalClock

/-! # Polynomial effective clock rate for the native sparse instrument -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open Jump
open scoped ENNReal NNReal
/--
Exponential cost per site of the longest patch: the path count and energy contribute additively.
-/
def costSlope (T : ℝ) : ℝ :=
  Real.log 15872 + 225 / (2 * T)
/-- Uniform normalized lower bound on the true continuous-time Poincaré rate. -/
def rateScale (T : ℝ) : ℝ :=
  max 1 (4 * hardyFactor (tailR T))
private theorem hpos {T : ℝ} (hT : 0 < T) : 0 < hardyFactor (tailR T) :=
  hardy_pos (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hT : -1 / T < 0))
private theorem slope_pos {T : ℝ} (hT : 0 < T) : 0 < costSlope T :=
  add_pos (Real.log_pos (by norm_num)) (by positivity)
private theorem scale_pos (T : ℝ) : 0 < rateScale T :=
  (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
/-- Exact effective clock after cancelling proposal normalization. Clipping affects only
the upper saturation at the true total mark rate. -/
theorem effective_clock (L d m : ℕ) {T η : ℝ} (hT : 0 < T) (hη : 0 < η) :
    (2 * clockBase d m η) * (rate L T (ENNReal.ofReal (η / clockBase d m η)) : ℝ) =
      min (2 * clockBase d m η)
        (η * Real.exp (-(costSlope T) * L) / (4 * hardyFactor (tailR T))) :=
  by
  let B := clockBase d m η
  let H := hardyFactor (tailR T)
  have hb : 0 < B := base_pos hη _ _
  have hh : 0 < H := hpos hT
  have hn : ENNReal.ofReal H ≠ 0 := (ENNReal.ofReal_pos.mpr hh).ne'
  have hn2 : (4 * ENNReal.ofReal H * (15872 : ℝ≥0∞) ^ L) ≠ 0 := by
    positivity [ENNReal.ofReal_pos.mpr hh]
  have hf : tickBound L T (ENNReal.ofReal (η / B)) ≠ ⊤ :=
    by
    unfold tickBound
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hn2) (by unfold ee; finiteness)
  change 2 * B * (_ : ℝ) = min (2 * B) _
  rw [rate, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_min ENNReal.one_ne_top hf,
    ENNReal.toReal_one, mul_min_of_nonneg _ _ (by positivity), mul_one]
  congr 1
  simp only [tickBound, ee, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (hpos hT).le,
    ENNReal.toReal_ofReal (div_pos hη hb).le, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have ex :
    Real.exp (-(costSlope T) * L) =
      ((15872 : ℝ) ^ L)⁻¹ * Real.exp (-(225 * (L : ℝ)) / (2 * T)) :=
    by
    rw [show
        -(costSlope T) * (L : ℝ) = -((L : ℝ) * Real.log 15872) + (-(225 * (L : ℝ)) / (2 * T))
        by unfold costSlope; ring,
      Real.exp_add, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  rw [ex]
  change 2 * B * ((4 * H * 15872 ^ L)⁻¹ * (η / B * 2⁻¹ * _)) = _ / (4 * H)
  field_simp [hb.ne', hh.ne']
/-- Inverse-polynomial η and logarithmic patch span yield an inverse-polynomial effective
rate at fixed temperature without any bound on the number of unwanted proposals. -/
theorem polynomial_clock (L d m : ℕ) {T η A p : ℝ} (hT : 0 < T) (hη : 0 < η) (hη1 : η ≤ 1)
    (hspan : (L : ℝ) ≤ A * Real.log ((d : ℝ) + 2)) (hfloor : ((d : ℝ) + 2) ^ (-p) ≤ η) :
    ((d : ℝ) + 2) ^ (-(p + costSlope T * A)) / rateScale T ≤
      (2 * clockBase d m η) * (rate L T (ENNReal.ofReal (η / clockBase d m η)) : ℝ) :=
  by
  let D : ℝ := d + 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hk := slope_pos hT
  have ep : D ^ (-(p + costSlope T * A)) ≤ η * Real.exp (-(costSlope T) * (L : ℝ)) := by
    calc
      _ = D ^ (-p) * Real.exp (-(costSlope T) * (A * Real.log D)) := by
        rw [Real.rpow_def_of_pos hD, Real.rpow_def_of_pos hD, ← Real.exp_add]; congr 1; ring
      _ ≤ _ :=
        mul_le_mul hfloor
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hspan (neg_nonpos.mpr hk.le)))
          (Real.exp_pos _).le hη.le
  rw [effective_clock L d m hT hη, le_min_iff]
  constructor
  · have ex : Real.exp (-(costSlope T) * (L : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (by positivity))
    have hB : 2 ≤ clockBase d m η := by
      unfold clockBase
      linarith only [Nat.cast_nonneg (α := ℝ) d,
        mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) (3 * (design d m).length - 2))]
    have he : D ^ (-(p + costSlope T * A)) ≤ 1 :=
      ep.trans (by simpa using mul_le_mul hη1 ex (Real.exp_pos _).le (by norm_num))
    exact ((div_le_one (scale_pos T)).mpr (he.trans (le_max_left _ _))).trans (by linarith)
  · exact
      (div_le_div_of_nonneg_right ep (scale_pos T).le).trans
        (div_le_div_of_nonneg_left (mul_nonneg hη.le (Real.exp_pos _).le)
          (by positivity [hpos hT]) (le_max_right _ _))
end C200.Physical.Patch.Array
