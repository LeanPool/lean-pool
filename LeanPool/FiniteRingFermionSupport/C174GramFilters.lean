/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp

/-!
# Finite Gram and filter feasibility for C174

The normalized positive Gram feasibility problem in Theorem 1 can be
realized by a finite family of length-`r` amplitude rows at the modal nodes.
-/

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

@[expose] public section

noncomputable section

namespace C174GramFilters

/-- The vector of powers used to evaluate a length-`r` filter. -/
def powerVector (r : ℕ) (z : ℂ) : Fin r → ℂ := fun j => z ^ (j : ℕ)

/-- The real Gram rate at the sample point. -/
def gramRate {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (z : ℂ) : ℝ :=
  (star (powerVector r z) ⬝ᵥ (A *ᵥ powerVector r z)).re

/-- Sum of the modal squared amplitudes of the filter rows. -/
def filterRate {r : ℕ} (U : Matrix (Fin r) (Fin r) ℂ) (z : ℂ) : ℝ :=
  ∑ i, ‖(U *ᵥ powerVector r z) i‖ ^ 2

/-- Sum of the squared absolute values of the filter coefficients. -/
def coefficientMass {r : ℕ} (U : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  ∑ j, ∑ i, ‖U i j‖ ^ 2

theorem gramRate_factor {r : ℕ} (U : Matrix (Fin r) (Fin r) ℂ) (z : ℂ) :
    gramRate (Uᴴ * U) z = filterRate U z := by
  unfold gramRate filterRate
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]

theorem gram_trace_factor {r : ℕ} (U : Matrix (Fin r) (Fin r) ℂ) :
    (Uᴴ * U).trace = (coefficientMass U : ℂ) := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Complex.conj_mul', coefficientMass]

/-- Gram feasibility at the nodes is equivalent to exact gain/loss balance
for length-`r` coefficient rows with total squared mass one. -/
theorem gram_feasibility_iff_filters {r N : ℕ}
    (nodes : Fin N → ℂ) (f : Fin N → ℝ) (hf : ∀ m, f m < 1) :
    (∃ A B : Matrix (Fin r) (Fin r) ℂ,
      A.PosSemidef ∧ B.PosSemidef ∧ A.trace + B.trace = 1 ∧
        ∀ m, gramRate A (nodes m) = (f m / (1 - f m)) * gramRate B (nodes m)) ↔
    (∃ U V : Matrix (Fin r) (Fin r) ℂ,
      coefficientMass U + coefficientMass V = 1 ∧
        ∀ m, (1 - f m) * filterRate U (nodes m) = f m * filterRate V (nodes m)) := by
  constructor
  · rintro ⟨A, B, hA, hB, hTrace, hBalance⟩
    obtain ⟨U, hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
    obtain ⟨V, hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
    change A = Uᴴ * U at hU
    change B = Vᴴ * V at hV
    refine ⟨U, V, ?_, ?_⟩
    · rw [hU, hV, gram_trace_factor, gram_trace_factor] at hTrace
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.one_re] using
        congrArg Complex.re hTrace
    · intro m
      have hm := hBalance m
      rw [hU, hV, gramRate_factor, gramRate_factor] at hm
      rw [hm]
      field_simp [ne_of_gt (sub_pos.mpr (hf m))]
  · rintro ⟨U, V, hMass, hBalance⟩
    refine ⟨Uᴴ * U, Vᴴ * V, Matrix.posSemidef_conjTranspose_mul_self U,
      Matrix.posSemidef_conjTranspose_mul_self V, ?_, ?_⟩
    · rw [gram_trace_factor, gram_trace_factor, ← Complex.ofReal_add, hMass,
        Complex.ofReal_one]
    · intro m
      rw [gramRate_factor, gramRate_factor, div_mul_eq_mul_div]
      exact (eq_div_iff (ne_of_gt (sub_pos.mpr (hf m)))).mpr (by
        rw [mul_comm (filterRate U (nodes m))]
        exact hBalance m)

/-- At least one modal rate is positive for a mass-one filter pair sampled
at distinct nodes, provided there are at least as many nodes as coefficients. -/
theorem exists_positive_sample {r N : ℕ}
    (nodes : Fin N → ℂ) (hDistinct : Function.Injective nodes) (hSize : r ≤ N)
    (U V : Matrix (Fin r) (Fin r) ℂ) (hMass : coefficientMass U + coefficientMass V = 1) :
    ∃ m, 0 < filterRate U (nodes m) ∨ 0 < filterRate V (nodes m) := by
  have hZero (W : Matrix (Fin r) (Fin r) ℂ)
      (hNone : ∀ m, ¬ 0 < filterRate W (nodes m)) : W = 0 := by
    have hModal (m : Fin N) : filterRate W (nodes m) = 0 := by
      exact le_antisymm (le_of_not_gt (hNone m))
        (Finset.sum_nonneg fun i _ => sq_nonneg ‖(W *ᵥ powerVector r (nodes m)) i‖)
    ext i j
    have hRow : W i = 0 := by
      apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
        (hDistinct.comp (Fin.castLE_injective hSize))
      intro m
      have hSq := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg ‖(W *ᵥ powerVector r (nodes (Fin.castLE hSize m))) j‖)).mp
        (hModal (Fin.castLE hSize m)) i (Finset.mem_univ i)
      have hValue : (W *ᵥ powerVector r (nodes (Fin.castLE hSize m))) i = 0 :=
        norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using hSq))
      simpa only [Matrix.mulVec, dotProduct, powerVector, Function.comp_apply, mul_comm]
        using hValue
    exact congrFun hRow j
  by_contra h
  have hU := hZero U fun m hm => h ⟨m, Or.inl hm⟩
  have hV := hZero V fun m hm => h ⟨m, Or.inr hm⟩
  simp [hU, hV, coefficientMass] at hMass

end C174GramFilters

end

end
