/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.ThreeStateC1

/-! # Literal signed rates and exact algebraic part of C.2–C.3

These are the finite inequalities at the start of Appendix C. They do not
assert the singular Schur limit, sector compactness of a whole sequence,
or the eventual uniform three-state lower bound.
-/

@[expose] public section

noncomputable section
open Matrix Finset
open scoped BigOperators Norms.Operator

namespace C153.ThreeStateC1

open C153.FiniteSampleCH

/-- The printed unsigned transition rate aᵢⱼ, with range exactly contained
in −1,0,+1. Only off-diagonal values are used as transition rates below. -/
def unsignedRate (m : PhysicalThree) (i j : Fin 3) : ℝ :=
  m.rates i j (-1) + m.rates i j 0 + m.rates i j 1

/-- The actual signed off-diagonal entry at z=−1: even minus odd. -/
def signedRate (m : PhysicalThree) (i j : Fin 3) : ℝ :=
  m.rates i j 0 - (m.rates i j (-1) + m.rates i j 1)

/-- Twice the two same-phase odd jump rates: the mark-zero self
transition cancels out of the original generator's diagonal. -/
def selfOddTwice (m : PhysicalThree) (j : Fin 3) : ℝ :=
  2 * (m.rates j j (-1) + m.rates j j 1)

/-- Literal positive magnitude dⱼ of the signed diagonal at parity. -/
def diagonalRate (m : PhysicalThree) (j : Fin 3) : ℝ :=
  (∑ i ∈ (Finset.univ : Finset (Fin 3)).erase j, unsignedRate m i j) + selfOddTwice m j

private theorem allowedMarks : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide

private theorem rawParity_eq (m : PhysicalThree) (i j : Fin 3) :
    (∑ r ∈ Finset.Icc (-1 : ℤ) 1, (m.rates i j r : ℂ) * (-1 : ℂ) ^ r) =
      (signedRate m i j : ℂ) := by
  rw [allowedMarks]
  norm_num [signedRate, Finset.sum_insert, _root_.zpow_neg, Complex.ofReal_sub, Complex.ofReal_add]
  ring

private theorem exitRate_eq (m : PhysicalThree) (j : Fin 3) :
    m.exitRate j = (∑ i ∈ (Finset.univ : Finset (Fin 3)).erase j, unsignedRate m i j) +
      unsignedRate m j j := by
  unfold Model.exitRate
  simp only [Nat.cast_one, allowedMarks]
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  exact Finset.sum_congr rfl (fun i _ ↦ by norm_num [unsignedRate, Finset.sum_insert]; ring)

theorem parityGenerator_offdiag_rates (m : PhysicalThree) {i j : Fin 3} (h : i ≠ j) :
    parityGenerator m i j = (signedRate m i j : ℂ) := by
  unfold parityGenerator Model.tilted
  simp only [Nat.cast_one, ite_eq_right h, sub_zero, rawParity_eq]

theorem parityGenerator_diag_rates (m : PhysicalThree) (j : Fin 3) :
    parityGenerator m j j = -(diagonalRate m j : ℂ) := by
  unfold parityGenerator Model.tilted
  simp only [Nat.cast_one, ite_true, rawParity_eq, exitRate_eq, diagonalRate, selfOddTwice,
    signedRate, unsignedRate]
  push_cast
  ring

theorem unsignedRate_nonneg (m : PhysicalThree) (i j : Fin 3) : 0 ≤ unsignedRate m i j := by
  unfold unsignedRate
  linarith [m.rates_nonneg i j (-1), m.rates_nonneg i j 0, m.rates_nonneg i j 1]

theorem signedRate_abs_le_unsigned (m : PhysicalThree) (i j : Fin 3) :
    |signedRate m i j| ≤ unsignedRate m i j := by
  rw [abs_le]
  unfold signedRate unsignedRate
  constructor <;> linarith [m.rates_nonneg i j (-1), m.rates_nonneg i j 0,
    m.rates_nonneg i j 1]

theorem unsignedRate_le_diagonal (m : PhysicalThree) {i j : Fin 3} (hij : i ≠ j) :
    unsignedRate m i j ≤ diagonalRate m j := by
  have h := Finset.single_le_sum (s := Finset.univ.erase j)
    (f := fun k ↦ unsignedRate m k j) (fun k _ ↦ unsignedRate_nonneg m k j)
    (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  unfold diagonalRate selfOddTwice
  linarith [m.rates_nonneg j j (-1), m.rates_nonneg j j 1]

private theorem signed_product_le_unsigned (m : PhysicalThree) (i j : Fin 3) :
    signedRate m i j * signedRate m j i ≤ unsignedRate m i j * unsignedRate m j i := by
  calc
    _ ≤ |signedRate m i j * signedRate m j i| := le_abs_self _
    _ = _ := abs_mul _ _
    _ ≤ _ := mul_le_mul (signedRate_abs_le_unsigned m i j) (signedRate_abs_le_unsigned m j i)
      (abs_nonneg _) (unsignedRate_nonneg _ _ _)

/-- The actual Dᵢⱼ of Appendix C, not an independent positive table. -/
def principalMinor (m : PhysicalThree) (i j : Fin 3) : ℝ :=
  diagonalRate m i * diagonalRate m j - signedRate m i j * signedRate m j i

theorem principalMinor_ge_unsigned_defect (m : PhysicalThree) (i j : Fin 3) :
    diagonalRate m i * diagonalRate m j - unsignedRate m i j * unsignedRate m j i ≤
      principalMinor m i j := by
  unfold principalMinor
  linarith [signed_product_le_unsigned m i j]

theorem principalMinor_nonneg (m : PhysicalThree) {i j : Fin 3} (hij : i ≠ j) :
    0 ≤ principalMinor m i j := by
  have hda := unsignedRate_le_diagonal m hij
  have hdb := unsignedRate_le_diagonal m hij.symm
  have hbound := mul_le_mul hda hdb (unsignedRate_nonneg m _ _)
    ((unsignedRate_nonneg m _ _).trans hda)
  have hprod := signed_product_le_unsigned m i j
  unfold principalMinor
  nlinarith

private theorem diagonal_zero_breakdown (m : PhysicalThree) :
    diagonalRate m 0 = unsignedRate m 1 0 + unsignedRate m 2 0 + selfOddTwice m 0 := by
  have h : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  simp [diagonalRate, h, Finset.sum_insert]

private theorem diagonal_one_breakdown (m : PhysicalThree) :
    diagonalRate m 1 = unsignedRate m 0 1 + unsignedRate m 2 1 + selfOddTwice m 1 := by
  have h : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  simp [diagonalRate, h, Finset.sum_insert]

/-- Exact algebraic fast-pair estimates (C.3) on the original marked
rates, after the printed relabeling d₀≥d₁≥d₂. The two upper bounds on
the actual minors are explicit inputs here, not conclusions about an
unproved compactness or spectral limit. -/
theorem fastPair_bounds_C3 (m : PhysicalThree) {K : ℝ}
    (h01 : diagonalRate m 1 ≤ diagonalRate m 0)
    (h12 : diagonalRate m 2 ≤ diagonalRate m 1) (h1 : 0 < diagonalRate m 1)
    (hD01 : principalMinor m 0 1 ≤ K * diagonalRate m 0)
    (hD02 : principalMinor m 0 2 ≤ K * diagonalRate m 0) :
    diagonalRate m 0 * (diagonalRate m 1 - K) ≤ unsignedRate m 1 0 * unsignedRate m 0 1 ∧
    unsignedRate m 2 0 + selfOddTwice m 0 ≤ K * diagonalRate m 0 / diagonalRate m 1 ∧
    unsignedRate m 2 1 + selfOddTwice m 1 ≤ K ∧ diagonalRate m 2 ≤ 2 * K := by
  have h0 := h1.trans_le h01
  have hab := unsignedRate_le_diagonal m (by decide : (0 : Fin 3) ≠ 1)
  have hba := unsignedRate_le_diagonal m (by decide : (1 : Fin 3) ≠ 0)
  have hac := unsignedRate_le_diagonal m (by decide : (0 : Fin 3) ≠ 2)
  have hΔ01 := (principalMinor_ge_unsigned_defect m 0 1).trans hD01
  have hb0 := diagonal_zero_breakdown m
  have hb1 := diagonal_one_breakdown m
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · apply (le_div_iff₀ h1).mpr
    have h := mul_le_mul_of_nonneg_left hab (unsignedRate_nonneg m 1 0)
    nlinarith
  · have h := mul_le_mul_of_nonneg_right hba (unsignedRate_nonneg m 0 1)
    apply le_of_mul_le_mul_left _ h0
    nlinarith
  · have hTop : unsignedRate m 0 1 * unsignedRate m 1 0 +
        unsignedRate m 0 2 * unsignedRate m 2 0 ≤ diagonalRate m 1 * diagonalRate m 0 := by
      have hA := mul_le_mul_of_nonneg_right hab (unsignedRate_nonneg m 1 0)
      have hB := mul_le_mul_of_nonneg_right (hac.trans h12) (unsignedRate_nonneg m 2 0)
      have hself : 0 ≤ selfOddTwice m 0 := by
        unfold selfOddTwice
        linarith [m.rates_nonneg (0 : Fin 3) 0 (-1), m.rates_nonneg (0 : Fin 3) 0 1]
      have hC := mul_le_mul_of_nonneg_left
        (show unsignedRate m 1 0 + unsignedRate m 2 0 ≤ diagonalRate m 0 by linarith)
        h1.le
      nlinarith
    have hM := principalMinor_ge_unsigned_defect m 0 2
    have hN := principalMinor_ge_unsigned_defect m 0 1
    apply le_of_mul_le_mul_left _ h0
    nlinarith

end C153.ThreeStateC1
