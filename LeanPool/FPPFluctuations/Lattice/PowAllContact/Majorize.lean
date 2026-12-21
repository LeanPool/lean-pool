/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import LeanPool.FPPFluctuations.Lattice.PowAllContact.Parameters

/-! Comparison of the corridor recurrence with the uniform majorant in power.tex. -/

public section

open Filter Set
open scoped ENNReal Topology

namespace FPPLattice

/-- Absorb the sixth power of the search radius and its fixed prefactor. -/
theorem powAllContact_first_term {C B x r : ℝ} (hC : 0 ≤ C) (hB : 9 ≤ B)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : r ≤ 2 * Real.exp x) (habsorb : 64 * C ≤ Real.exp x) :
    C * r ^ 6 * Real.exp ((6 / 5 : ℝ) * x) ≤ Real.exp (B * x) := by
  calc
    _ ≤ C * (2 * Real.exp x) ^ 6 * Real.exp ((6 / 5 : ℝ) * x) := by gcongr
    _ = (64 * C) * Real.exp (6 * x) * Real.exp ((6 / 5 : ℝ) * x) := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      push_cast
      ring
    _ ≤ Real.exp x * Real.exp (6 * x) * Real.exp ((6 / 5 : ℝ) * x) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hB hx, hx])

private theorem ofReal_cube_nat (r : ℕ) :
    ENNReal.ofReal ((r : ℝ) ^ 3) = (r : ℝ≥0∞) ^ 3 := by
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Enlarge the recurrence constants and put the shifted dyadic tail on all of `ℕ`. -/
theorem powAllContact_compare_recurrence {C B c D L x : ℝ} {j : ℕ}
    (hC : 1 ≤ C) (hCB : C ≤ B) (hc : 0 < c) (hD : D ≤ B) (hL : 1 ≤ L)
    (hx : 0 ≤ x) (hB : 9 ≤ B) (habsorb : 64 * C ≤ Real.exp x)
    (hR : (2 : ℝ) ^ j ≤ 2 * Real.exp x) {J : ℝ → ℝ≥0∞}
    (hmono : MonotoneOn J (Ici 1)) :
    let R : ℕ := 2 ^ j
    ENNReal.ofReal (C * (R : ℝ) ^ 6 * Real.exp ((6 / 5 : ℝ) * x)) +
        ENNReal.ofReal (C * Real.exp (-(c * R / L ^ D))) *
          ((R : ℝ≥0∞) ^ 3 + J (C * R)) +
        (∑' i : ℕ, ENNReal.ofReal (C * Real.exp (-(c * (2 : ℝ) ^ (j + i)))) *
          (((2 : ℝ≥0∞) ^ (j + i)) ^ 3 + J (C * (2 : ℝ) ^ (j + i)))) ≤
      ENNReal.ofReal (Real.exp (B * x)) +
        ENNReal.ofReal (B * Real.exp (-(c * R / L ^ B))) *
          (ENNReal.ofReal ((R : ℝ) ^ 3) + J (B * R)) +
        ∑' i : ℕ, if R ≤ 2 ^ i then
          ENNReal.ofReal (B * Real.exp (-(c * (2 : ℝ) ^ i))) *
            (ENNReal.ofReal (((2 : ℝ) ^ i) ^ 3) + J (B * (2 : ℝ) ^ i)) else 0 := by
  let R : ℕ := 2 ^ j
  change _ ≤ ENNReal.ofReal (Real.exp (B * x)) + _ + _
  have hC0 : 0 ≤ C := by linarith
  have hJ {r : ℝ} (hr : 1 ≤ r) : J (C * r) ≤ J (B * r) := by
    have hr0 : 0 ≤ r := by linarith
    have hCr : 1 ≤ C * r := by
      exact hr.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hr0)
    have hle := mul_le_mul_of_nonneg_right hCB hr0
    exact hmono hCr (hCr.trans hle) hle
  have hpow (i : ℕ) : 1 ≤ (2 : ℝ) ^ i :=
    one_le_pow₀ (by norm_num)
  have hcast : (R : ℝ) = (2 : ℝ) ^ j := by simp [R]
  have hfirst := powAllContact_first_term hC0 hB hx (Nat.cast_nonneg R) (hcast ▸ hR) habsorb
  have hnear : C * Real.exp (-(c * R / L ^ D)) ≤ B * Real.exp (-(c * R / L ^ B)) := by
    apply mul_le_mul hCB _ (Real.exp_nonneg _) (hC0.trans hCB)
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply div_le_div_of_nonneg_left (mul_nonneg hc.le (Nat.cast_nonneg R))
      (Real.rpow_pos_of_pos (by linarith) D)
    exact Real.rpow_le_rpow_of_exponent_le hL hD
  apply add_le_add
  · apply add_le_add (ENNReal.ofReal_le_ofReal hfirst)
    rw [ofReal_cube_nat]
    apply mul_le_mul' (ENNReal.ofReal_le_ofReal hnear)
    exact add_le_add_right (hJ (hcast ▸ hpow j)) _
  · let tail (i : ℕ) :=
      if R ≤ 2 ^ i then ENNReal.ofReal (B * Real.exp (-(c * (2 : ℝ) ^ i))) *
        (ENNReal.ofReal (((2 : ℝ) ^ i) ^ 3) + J (B * (2 : ℝ) ^ i)) else 0
    refine le_trans ?_ (tsum_comp_le_tsum_of_injective
      (f := fun i : ℕ => j + i) (fun _ _ h => Nat.add_left_cancel h) tail)
    apply tsum_le_tsum
    intro i
    have hi : R ≤ 2 ^ (j + i) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right j i)
    dsimp only [tail]
    rw [ite_eq_left hi]
    have hcube := ofReal_cube_nat (2 ^ (j + i))
    push_cast at hcube
    rw [hcube]
    apply mul_le_mul'
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCB (Real.exp_nonneg _))
    · exact add_le_add_right (hJ (hpow (j + i))) _

/-- Extend a uniform large-height bound to every height at least one. -/
theorem powAllContact_extend {a B H₁ : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ → ℝ≥0∞, MonotoneOn J (Ici 1) →
      (∀ h : ℝ, H₁ ≤ h →
        J h ≤ ENNReal.ofReal (2 * Real.exp ((B + 2) * h / Real.log (2 + h) ^ a))) →
      ∀ h : ℝ, 1 ≤ h →
        J h ≤ ENNReal.ofReal (C * Real.exp (C * h / Real.log (2 + h) ^ a)) := by
  let H := max 1 H₁
  let C := max (B + 2) (2 * Real.exp ((B + 2) * H / Real.log (2 + H) ^ a))
  have hC : B + 2 ≤ C := le_max_left _ _
  have hC0 : 0 < C := by linarith
  have hH : 1 ≤ H := le_max_left _ _
  have hH₁ : H₁ ≤ H := le_max_right _ _
  refine ⟨C, hC0, fun J hmono hbound h hh => ?_⟩
  have hh0 : 0 ≤ h := by linarith
  have hden := Real.rpow_pos_of_pos (powAllContact_log_pos hh0) a
  by_cases hlarge : H₁ ≤ h
  · refine (hbound h hlarge).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul (by linarith) _ (Real.exp_nonneg _) hC0.le
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC hh0) hden.le)
  · refine (hmono hh hH (le_max_of_le_right (le_of_not_ge hlarge))).trans
      ((hbound H hH₁).trans (ENNReal.ofReal_le_ofReal ?_))
    calc
      _ ≤ C := le_max_right _ _
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.one_le_exp (div_nonneg (mul_nonneg hC0.le hh0) hden.le)) hC0.le

end FPPLattice
