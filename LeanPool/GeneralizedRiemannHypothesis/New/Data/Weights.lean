/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Data.Magnitudes

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: size bookkeeping for the data of this proof.

This file: Size comparisons among nominal weights and weights of the lifts. -/

@[expose] public section

namespace GRH

open Real Set

namespace Data

variable {P} (D : Data P) {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ)
attribute [local simp] w nominalWeight b₁ b₂

lemma nominalWeight_mem_Icc :
  D.nominalWeight σ ∈ Icc (D.a / D.x₁) (D.a / D.x) := by
  simp only [nominalWeight, mem_Icc]
  split
  · exact ⟨D.le_of_hasLogBound, le_rfl⟩
  · exact ⟨le_rfl, D.le_of_hasLogBound⟩

instance {u} : D.HasLogBound u (D.nominalWeight σ) (D.logB + ite u 1 (-D.logX₁)) :=
  .of_mem_Icc _ _ (nominalWeight_mem_Icc ..)

@[simp, bound] lemma nominalWeight_nonneg : 0 ≤ D.nominalWeight σ := (HasLogBound.pos D).le

/-- At every infinite place σ of E, the nominal weight w(σ) = `Data.nominalWeight` σ satisfies w(σ)
+ x⁴² ≤ 2b. -/
lemma nominalWeight_add_le : D.nominalWeight σ + D.x ^ 42 ≤ 2 * D.b := by
  grw [(nominalWeight_mem_Icc ..).2, a, D.roundUp_mem_Icc.2, two_mul, add_div,
    add_assoc]; simpa using D.le_of_hasLogBound

lemma nominalWeight_le_w_sub j σ : D.nominalWeight σ ≤
  D.w j σ - D.h₂ := by
  simp only [nominalWeight, w, b₁, b₂, Nat.cast_add, Nat.cast_ite, Nat.cast_mul,
    add_sub_cancel_right]
  split <;> grw [← D.roundUp_mem_Icc.1] <;> bound

include hj

/-- For j ≤ 2m and every infinite place σ of E, the weight w_j(σ) exceeds the nominal weight
w(σ) by at most x^42. -/
lemma w_le_nominalWeight_add : D.w j σ ≤ D.nominalWeight σ + D.x ^ 42 := by
  simp only [w, b₁, b₂, Nat.cast_add, Nat.cast_ite, Nat.cast_mul, nominalWeight]
  split <;> grw [hj, D.roundUp_mem_Icc.2] <;>
    simpa [add_assoc] using D.le_of_hasLogBound

/-- For j ≤ 2m and every infinite place σ of E, the weight w_j(σ) is at most 2b. -/
lemma w_le_two_mul_b :
  D.w j σ ≤ 2 * D.b := by grw [w_le_nominalWeight_add _ hj, nominalWeight_add_le]

instance : D.HasLogUpper (D.w 0 σ) (2 + D.logB) :=
  hasLogUpper_of_le_of_nonneg (D.w_le_two_mul_b bot_le _)

instance {l} [D.HasLogLower (D.nominalWeight σ) l] :
  D.HasLogLower (D.w j σ) l := by grind [HasLogBound, D.nominalWeight_le_w_sub j σ]

/-- For j ≤ 2m and every infinite place σ of E, log w_j(σ) ≤ log w(σ) + 1/x, where w_j is the j-th
weight and w = `Data.nominalWeight` is the nominal weight. -/
lemma log_w_le : log (D.w j σ) ≤ log (D.nominalWeight σ) + D.x⁻¹ := by
  grw [log_le_iff_le_exp, w_le_nominalWeight_add _ hj, exp_add, exp_log, ← add_one_le_exp, mul_add,
    add_comm]
  · simp only [mul_one, add_le_add_iff_right]
    exact D.le_of_hasLogBound
  all_goals first
    | exact D.nominalWeight_nonneg σ
    | exact HasLogBound.pos (F := D.nominalWeight σ) D
    | exact HasLogBound.pos (F := (D.w j σ : ℝ)) D

end Data

end GRH
