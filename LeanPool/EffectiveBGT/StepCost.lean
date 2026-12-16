/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasipolyExponents
public import LeanPool.EffectiveBGT.StepScale
public import LeanPool.EffectiveBGT.QuasipolyCost

/-! Explicit bounds on the cost in binary digits of the class refinement. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Root


variable {u E t : ℕ}

theorem expense_le (tp : 0 < t) (et : 2 * E ≤ t) (ut : u ≤ t) :
    expense E u ≤ 100000 * t ^ 6 := by
  have t3 : t ≤ t ^ 3 := Nat.le_self_pow (by decide) _
  have s34 : t ^ 3 ≤ t ^ 4 := Nat.pow_le_pow_right tp (by decide)
  have s45 : t ^ 4 ≤ t ^ 5 := Nat.pow_le_pow_right tp (by decide)
  have d : depth (2 * E) ≤ 2048 * t ^ 3 := by
    have low : 2 * E + 1 ≤ 2 * t := by omega
    have cube := Nat.pow_le_pow_left low 3
    unfold depth
    nlinarith only [cube, t3, tp, et]
  have j : trials E u ≤ 2060 * t ^ 4 := by
    have le := Nat.mul_le_mul (by omega : E ≤ t) (show depth (2 * E) + 1 ≤ 2049 * t ^ 3 by omega)
    rw [trials]
    nlinarith only [le, ut, t3, s34, tp]
  have b : bits E u ≤ 66000 * t ^ 5 := by
    have e := Nat.mul_le_mul (by omega : 16 * (2 * E + 1) ≤ 32 * t)
      (by omega : 2 * E + trials E u + 1 ≤ 2062 * t ^ 4)
    rw [bits, precision]
    nlinarith only [e]
  have l : totalCuts E u + 1 ≤ 100000 * t ^ 5 := by unfold totalCuts sideBits; omega
  have z := Nat.mul_le_mul (by omega : E ≤ t) l
  unfold expense
  nlinarith only [z]

theorem class_cost (lo : 2 ^ 32 ≤ u) (et : 2 * E ≤ u ^ quasipolyStructureExponent) :
    expense E u ≤ u ^ quasipolyLogStepLossExponent := by
  have p : 0 < u := by omega
  have a := expense_le (pow_pos p quasipolyStructureExponent) et (Nat.le_self_pow (by decide) u)
  rw [← pow_mul] at a
  apply a.trans
  rw [quasipolyLogStepLossExponent, pow_add, pow_one]
  exact Nat.mul_le_mul_right _ (by omega)

end BGT.Layers
