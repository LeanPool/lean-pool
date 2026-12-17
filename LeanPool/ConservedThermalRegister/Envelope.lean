/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.PulseRefinement

/-! # Explicit multiscale envelope. Use scales A² → A⁵; allocating the Dirichlet
budget A⁴ leaves one spare factor A on each side of the next scale. -/

@[expose] public section

namespace C200.Entropy.Pulse
open Polynomial

/-- Actual integer pulse with a small tail and a core shorter than a quarter block;
D budgets the ratio of core length to the running-best return index. -/
structure Envelope (N D : ℕ) (E : ℝ) where
  /-- The pulse polynomial with integer coefficients and constant coefficient one. -/
  p : Polynomial ℤ
  /-- An upper bound on the pulse's degree used for its core energy and length budgets. -/
  L : ℕ
  pivot_one : p.coeff 0 = 1
  degree_le : p.natDegree ≤ L
  amp_le : amp p ≤ 1 / (N : ℝ)
  quarter : 4 * L ≤ N
  ratio : L ≤ D * best (N ^ 2)
  energy : coreEnergy p L + 2 ≤ E

/-- An envelope can be amplified from scale A² to A⁵. Both its amplitude and
length leave slack A, while the energy budget only doubles. -/
noncomputable def Envelope.advance {A D : ℕ} {E : ℝ} (old : Envelope (A ^ 2) D E)
    (hA : 0 < A) (room : 4 * (2 * D + 1) ≤ A)
    (slack : (D + 1 : ℝ) * (2 * Real.pi) ≤ A) : Envelope (A ^ 5) (2 * D + 1) (2 * E) := by
  let R := (A ^ 2) ^ 2
  let q := best R
  let m := old.L / q + 1
  let r := shiftLength old.L q
  have Rpos : 0 < R := by dsimp [R]; positivity
  have qp : 0 < q := best_pos R
  have qR : q ≤ R := best_le Rpos
  obtain ⟨hhead, hdeg, _, hlength, ha, he⟩ :=
    refine_pulse Rpos old.p old.degree_le old.pivot_one
  change (improve r old.p).natDegree ≤ r + old.L at hdeg
  change r + old.L ≤ 2 * old.L + q at hlength
  change amp (improve r old.p) ≤ ((m : ℝ) * (2 * Real.pi / ((R : ℝ) + 1))) * amp old.p at ha
  change coreEnergy (improve r old.p) (r + old.L) ≤ 2 * coreEnergy old.p old.L + (q : ℝ) * (amp
    old.p) ^ 2 + (old.L : ℝ) * amp old.p at he
  have oldratio : old.L ≤ D * q := old.ratio
  have hm : m ≤ D + 1 := Nat.add_le_add_right (Nat.div_le_of_le_mul (by
    simpa [Nat.mul_comm] using oldratio)) 1
  have len : r + old.L ≤ (2 * D + 1) * q := by nlinarith [oldratio]
  have pow5 : A ^ 5 = A * R := by dsimp [R]; ring
  have hRnext : R ≤ (A ^ 5) ^ 2 := by
    dsimp [R]; rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right hA (by decide)
  refine ⟨improve r old.p, r + old.L, hhead, hdeg, ?_, ?_, ?_, ?_⟩
  · have aa : (0 : ℝ) < A := by exact_mod_cast hA
    have positiveR : (0 : ℝ) < R := by exact_mod_cast Rpos
    have hm' : (m : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast hm
    have resid : amp old.p ≤ 1 / (A : ℝ) ^ 2 := by simpa using old.amp_le
    have small : (m : ℝ) * (2 * Real.pi / ((R : ℝ) + 1)) ≤ (A : ℝ) / (R : ℝ) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) positiveR]
      have hma := (mul_le_mul_of_nonneg_right hm' (show 0 ≤ 2 * Real.pi by positivity)).trans slack
      nlinarith [mul_le_mul_of_nonneg_right hma positiveR.le]
    have s := ha.trans (mul_le_mul small resid (norm_nonneg _) (by positivity))
    refine s.trans_eq ?_
    dsimp [R]
    push_cast
    field_simp
  · have lq := Nat.mul_le_mul_left 4 len
    rw [pow5]
    calc
      _ ≤ 4 * ((2 * D + 1) * q) := lq
      _ = (4 * (2 * D + 1)) * q := by ring
      _ ≤ A * R := Nat.mul_le_mul room qR
  · exact len.trans (Nat.mul_le_mul_left _ (best_mono hRnext))
  · have aa : (0 : ℝ) < A := by exact_mod_cast hA
    have Np : 0 < (A : ℝ) ^ 2 := by positivity
    have rr : amp old.p ≤ 1 / (A : ℝ) ^ 2 := by simpa using old.amp_le
    have hi : (old.L : ℝ) ≤ (A : ℝ) ^ 2 := by exact_mod_cast (show old.L ≤ A ^ 2 by
      have := old.quarter; omega)
    have hq' : (q : ℝ) ≤ ((A : ℝ) ^ 2) ^ 2 := by exact_mod_cast qR
    have a0 : 0 ≤ amp old.p := norm_nonneg _
    have t : (q : ℝ) * (amp old.p) ^ 2 ≤ 1 := by
      calc
        _ ≤ ((A : ℝ) ^ 2) ^ 2 * (1 / (A : ℝ) ^ 2) ^ 2 :=
          mul_le_mul hq' (pow_le_pow_left₀ a0 rr 2) (sq_nonneg _) (by positivity)
        _ = 1 := by field_simp
    have t' : (old.L : ℝ) * amp old.p ≤ 1 := by
      calc
        _ ≤ (A : ℝ) ^ 2 * (1 / (A : ℝ) ^ 2) := mul_le_mul hi rr a0 Np.le
        _ = 1 := by field_simp
    linarith [old.energy]

end C200.Entropy.Pulse
