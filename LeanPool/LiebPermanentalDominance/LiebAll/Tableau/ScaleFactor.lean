/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ClassModel
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.RateNat

/-!
# Scaling a signed interval back to a character bound

The falling-factorial loss and the inverse power of the square root both
decrease with the order. Thus only the lower end of the interval is used.
-/

public section

namespace Lieb.Tableau
namespace Machine

open Real

variable {n l k m H : ℕ}

/-- The scale used to round square roots in support normalization. -/
@[expose] def rootUnit : ℕ := 10^8
theorem rootUnit_pos : 0 < rootUnit := by decide

/-- The scaled square root rounded down for computing a safe coefficient denominator. -/
@[expose] def rootFloor (m : ℕ) := Nat.sqrt (m * rootUnit^2)

theorem rootFloor_pos (hm : 0 < m) : 0 < rootFloor m :=
  Nat.sqrt_pos.mpr (Nat.mul_pos hm (pow_pos rootUnit_pos _))

theorem rootFloor_le (hm : m ≤ n) : rootFloor m / (rootUnit : ℝ) ≤ √(n : ℝ) := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [div_pow, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr rootUnit_pos) _)]
  exact_mod_cast (Nat.sqrt_le' _).trans (Nat.mul_le_mul_right (rootUnit^2) hm)

theorem prefactor_anti (hm : m ≤ n) (hl : l ≤ m) :
    (n : ℝ)^l / n.descFactorial l ≤ (m : ℝ)^l / m.descFactorial l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hmn := Nat.cast_le (α := ℝ) |>.mpr hm
    have hlm := Nat.cast_lt (α := ℝ) |>.mpr (show l < m from hl)
    have hs : (n : ℝ) / (n - (l : ℝ)) ≤ (m : ℝ) / (m - (l : ℝ)) := by
      rw [div_le_div_iff₀ (sub_pos.mpr (hlm.trans_le hmn)) (sub_pos.mpr hlm)]
      nlinarith [mul_le_mul_of_nonneg_right hmn (Nat.cast_nonneg (α := ℝ) l)]
    rw [pow_succ, pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ((Nat.le_of_lt hl).trans hm),
      Nat.cast_sub (Nat.le_of_lt hl), mul_comm ((n:ℝ)-l), mul_comm ((m:ℝ)-l),
      ← div_mul_div_comm, ← div_mul_div_comm]
    exact mul_le_mul (ih (Nat.le_of_lt hl)) hs (div_nonneg (by positivity)
      (sub_nonneg.mpr (hlm.le.trans hmn))) (by positivity)

/-- The scaled numerator and denominator in the normalized character bound. -/
@[expose] def factor (m l k mag : ℕ) : ℕ × ℕ :=
  (mag * m^l * rootUnit^(l-k), Box.scale * m.descFactorial l * rootFloor m ^ (l-k))

theorem factor_pos (hm : 0 < m) (hl : l ≤ m) (k mag : ℕ) : 0 < (factor m l k mag).2 :=
  Nat.mul_pos (Nat.mul_pos Box.scale_pos (Nat.descFactorial_pos.mpr hl))
    (pow_pos (rootFloor_pos hm) _)

theorem ratio_factor (hm : 0 < m) (hl : l ≤ m) (k mag : ℕ) :
    ratio (factor m l k mag) =
      (mag / (Box.scale : ℝ)) * ((m : ℝ)^l / m.descFactorial l) /
        (rootFloor m / (rootUnit : ℝ))^(l-k) := by
  have h1 := Box.scale_pos
  have h2 := rootUnit_pos
  have h3 := rootFloor_pos hm
  have h4 := Nat.descFactorial_pos.mpr hl
  simp only [ratio, factor, Nat.cast_mul, Nat.cast_pow, div_pow]
  field_simp

/-- The inverse square root used to normalize the complex content variable. -/
@[expose] noncomputable def invRoot (n : ℕ) : ℂ := ↑(√(n : ℝ))⁻¹

theorem invRoot_sq (hn : 0 < n) : (n : ℂ) * invRoot n ^ 2 = 1 := by
  rw [invRoot, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel₀ (by exact_mod_cast hn.ne')]

theorem rescale (p : Nat.Partition n) (hn : 0 < n) (cs : List (List (Fin n)))
    (hl : cs.flatten.length = l) (hk : cs.length = k) (hkl : k ≤ l) (hln : l ≤ n) :
    ‖spechtChar p (cycles cs) / spechtChar p 1‖ =
      ‖unmarkedY p (invRoot n) cs‖ * ((n : ℝ)^l / n.descFactorial l) / (√(n : ℝ))^(l-k) := by
  have hd := Nat.descFactorial_pos.mpr hln
  have hr : 0 < √(n : ℝ) := by positivity
  have he : (√(n : ℝ))^(l+k) * (√(n : ℝ))^(l-k) = (n : ℝ)^l := by
    rw [← pow_add, show l+k+(l-k) = 2*l by omega, pow_mul,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [unmarkedY, hl, hk, norm_mul, Complex.norm_natCast, norm_pow,
    invRoot, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le),
    inv_pow]
  rw [← he]
  field_simp

theorem char_le_factor (p : Nat.Partition n) (hm : 0 < m) (hmn : m ≤ n)
    (cs : List (List (Fin n))) (hl : cs.flatten.length = l) (hk : cs.length = k)
    (hkl : k ≤ l) (hlm : l ≤ m) (a : Box) (ha : a.Contains (unmarkedY p (invRoot n) cs)) :
    ‖spechtChar p (cycles cs) / spechtChar p 1‖ ≤ ratio (factor m l k a.magnitude) := by
  rw [rescale p (hm.trans_le hmn) cs hl hk hkl (hlm.trans hmn), ratio_factor hm hlm]
  have h1 := Box.scale_pos
  have h2 := rootUnit_pos
  have h3 := rootFloor_pos hm
  apply div_le_div₀ (by positivity) _ (by positivity)
    (pow_le_pow_left₀ (by positivity) (rootFloor_le hmn) _)
  exact mul_le_mul ha.norm (prefactor_anti hmn hlm) (by positivity) (by positivity)

end Machine

end Lieb.Tableau
