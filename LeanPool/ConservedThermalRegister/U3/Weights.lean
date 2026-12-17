/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.Projection

/-! # U3 Weights -/

@[expose] public section
namespace U3
/-- The coefficient of zero-based active site `i` in the integer charge of a `d`-site register. -/
def W (d i : ℕ) : ℤ := 2 ^ (d - (i + 1)) * F (i + 1)

theorem raw_weighted (d : ℕ) (x : Fin d → ℤ) :
    raw d x = ∑ i : Fin d, W d i * x i := by
  induction d with
  | zero => simp [raw]
  | succ d ih =>
    rw [raw, ih, Fin.sum_univ_castSucc, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have hi : d + 1 - (i.val + 1) = (d - (i.val + 1)) + 1 := by omega
      simp [W, hi, pow_succ]; ring
    · simp [W]

/-- Physical integer index 0,1 are anchors. -/
def physicalW (d : ℕ) : ℕ → ℤ
  | 0 | 1 => 0
  | i + 2 => W d i

theorem triple_neutral (d j : ℕ) (hj : j + 1 ≤ d) :
    ((2 * physicalW d j - physicalW d (j + 1) + 2 * physicalW d (j + 2) : ℤ) : G d) = 0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  push_cast
  obtain _ | _ | i := j
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    use 1; simp [physicalW, W, F, pow_add]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    use 0; simp [physicalW, W, F, show 2 + k - 1 = k + 1 by omega, pow_succ]; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    use 0
    simp only [physicalW, W, mul_zero]
    rw [show i + 2 + 1 + k - (i + 1) = k + 2 by omega,
        show i + 2 + 1 + k - (i + 1 + 1) = k + 1 by omega,
        show i + 2 + 1 + k - (i + 2 + 1) = k by omega]
    rw [show F (i + 2 + 1) = F (i + 2) - 4 * F (i + 1) by rfl]
    ring

/-- Every signed elementary marked dry contact contributes its own weight. -/
theorem Q_unit (d : ℕ) (j : Fin d) (a : ℤ) :
    Q (fun i => if i = j then a else 0) = ((W d j * a : ℤ) : G d) := by
  simp [Q, raw_weighted, mul_ite]

end U3
