/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp

/-! Rescaling self-reversed coefficients and preserving mode support. -/

@[expose] public section

open scoped BigOperators

namespace C113
namespace JW

/-- A nonzero coefficient vector can be normalized by a strictly positive real scalar. -/
theorem exists_positive_coefficient_normalization {ι : Type*} [Fintype ι] {v : ι → ℂ}
    (hv : v ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ (∑ i, ((a : ℂ) * v i) * star ((a : ℂ) * v i)) = 1 := by
  classical
  have hfind : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨j, hj⟩ := hfind
  let s := ∑ i, Complex.normSq (v i)
  have hs : 0 < s := Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (v i))
    ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr hj⟩
  let a := (Real.sqrt s)⁻¹
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos_of_pos hs
  refine ⟨a, inv_pos.mpr hsqrt, ?_⟩
  have hsum : (∑ i, Complex.normSq ((a : ℂ) * v i)) = 1 := by
    simp_rw [Complex.normSq_mul, Complex.normSq_ofReal]
    rw [← Finset.mul_sum]
    change (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ * s = 1
    field_simp [ne_of_gt hsqrt]
    simpa only [sq] using (Real.sq_sqrt hs.le).symm
  calc
    _ = ∑ i, Complex.ofRealHom (Complex.normSq ((a : ℂ) * v i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Complex.mul_conj _
    _ = Complex.ofRealHom 1 := by rw [← map_sum, hsum]
    _ = 1 := map_one _

end JW
end C113
