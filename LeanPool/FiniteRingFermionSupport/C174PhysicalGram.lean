/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174GramFilters
import Mathlib.Tactic

/-!
# Gram feasibility from arbitrary finite families of derivative amplitudes

The rows may index jumps, parity and any matrix entries. Their number need
not agree with the filter length. Gram compression recovers square matrices
of that length.
-/

open Matrix C174GramFilters
open scoped BigOperators ComplexOrder MatrixOrder

@[expose] public section

noncomputable section

namespace C174PhysicalGram

variable {ι : Type*} [Fintype ι] {r : ℕ}

/-- Sum of squared amplitudes from all physical derivative rows. -/
def rowRate (U : Matrix ι (Fin r) ℂ) (z : ℂ) : ℝ :=
  ∑ i, ‖(U *ᵥ powerVector r z) i‖ ^ 2

/-- Squared mass of all local coefficients. -/
def rowMass (U : Matrix ι (Fin r) ℂ) : ℝ := ∑ j, ∑ i, ‖U i j‖ ^ 2

theorem gramRate_rows (U : Matrix ι (Fin r) ℂ) (z : ℂ) :
    gramRate (Uᴴ * U) z = rowRate U z := by
  unfold gramRate rowRate
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]

theorem gram_trace_rows (U : Matrix ι (Fin r) ℂ) :
    (Uᴴ * U).trace = (rowMass U : ℂ) := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.conj_mul', rowMass]

theorem rowMass_nonneg (U : Matrix ι (Fin r) ℂ) : 0 ≤ rowMass U :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem rowMass_pos_of_apply_ne_zero (U : Matrix ι (Fin r) ℂ)
    (i : ι) (j : Fin r) (h : U i j ≠ 0) : 0 < rowMass U := by
  unfold rowMass
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  exact ⟨j, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr h) 2⟩⟩

theorem gramRate_scale (c : ℝ) (A : Matrix (Fin r) (Fin r) ℂ) (z : ℂ) :
    gramRate ((c : ℂ) • A) z = c * gramRate A z := by
  unfold gramRate
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Physical balanced rates with positive total coefficient mass give the
manuscript's normalized semidefinite feasibility. -/
theorem gram_of_rows {N : ℕ} (nodes : Fin N → ℂ) (f : Fin N → ℝ)
    (hf : ∀ m, f m < 1) (U V : Matrix ι (Fin r) ℂ)
    (hMass : 0 < rowMass U + rowMass V)
    (hBalance : ∀ m, (1 - f m) * rowRate U (nodes m) = f m * rowRate V (nodes m)) :
    ∃ A B : Matrix (Fin r) (Fin r) ℂ, A.PosSemidef ∧ B.PosSemidef ∧
      A.trace + B.trace = 1 ∧
      ∀ m, gramRate A (nodes m) = (f m / (1 - f m)) * gramRate B (nodes m) := by
  let c := (rowMass U + rowMass V)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr hMass.le
  refine ⟨(c : ℂ) • (Uᴴ * U), (c : ℂ) • (Vᴴ * V), ?_, ?_, ?_, ?_⟩
  · exact (Matrix.posSemidef_conjTranspose_mul_self U).smul (by exact_mod_cast hc)
  · exact (Matrix.posSemidef_conjTranspose_mul_self V).smul (by exact_mod_cast hc)
  · rw [Matrix.trace_smul, Matrix.trace_smul, gram_trace_rows, gram_trace_rows]
    simp only [smul_eq_mul, ← mul_add, ← Complex.ofReal_add, ← Complex.ofReal_mul]
    change (((rowMass U + rowMass V)⁻¹ * (rowMass U + rowMass V) : ℝ) : ℂ) = 1
    rw [inv_mul_cancel₀ hMass.ne', Complex.ofReal_one]
  · intro m
    rw [gramRate_scale, gramRate_scale, gramRate_rows, gramRate_rows, div_mul_eq_mul_div]
    apply (eq_div_iff (sub_pos.mpr (hf m)).ne').mpr
    calc
      c * rowRate U (nodes m) * (1 - f m) = c * ((1 - f m) * rowRate U (nodes m)) := by ring
      _ = c * (f m * rowRate V (nodes m)) := by rw [hBalance]
      _ = f m * (c * rowRate V (nodes m)) := by ring

end C174PhysicalGram

end

end
