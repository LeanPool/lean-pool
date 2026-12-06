/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Spectrum

/-! The spectrum and eigenvectors of a positive Jacobi path. -/

@[expose] public section

open scoped Matrix

namespace C113Jacobi

/-- The open path has an edge between exactly the consecutive indices. -/
def Neighbor {N : ℕ} (i j : Fin N) : Prop := i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The tridiagonal recurrence propagates a zero first coordinate through the full eigenvector.
The diagonal is arbitrary here. -/
theorem eigenvector_eq_zero_of_first_eq_zero {N : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hband : ∀ i j, i ≠ j → ¬ Neighbor i j → A i j = 0)
    (hedge : ∀ i j, i.val + 1 = j.val → A i j ≠ 0)
    (eigenvalue : ℝ) (v : Fin (N + 1) → ℝ) (hv : A *ᵥ v = eigenvalue • v)
    (h₀ : v 0 = 0) : v = 0 := by
  suffices hz : ∀ k : ℕ, ∀ j : Fin (N + 1), j.val = k → v j = 0 by
    funext j
    exact hz j.val j rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro j hj
    by_cases h : k = 0
    · have hj₀ : j = 0 := Fin.ext (hj.trans h)
      simpa [hj₀] using h₀
    let i : Fin (N + 1) := ⟨k - 1, by omega⟩
    have hij : i.val + 1 = j.val := by change k - 1 + 1 = j.val; omega
    have hvi : v i = 0 := ih i.val (by change k - 1 < k; omega) i rfl
    have hrow := congrFun hv i
    change (∑ l, A i l * v l) = eigenvalue * v i at hrow
    rw [hvi, mul_zero, Finset.sum_eq_single j] at hrow
    · exact (mul_eq_zero.mp hrow).resolve_left (hedge i j hij)
    · intro l _ hlj
      by_cases hil : i = l
      · rw [← hil, hvi, mul_zero]
      by_cases hnl : Neighbor i l
      · have hlt : l.val < k := by
          rcases hnl with hnl | hnl
          · exfalso
            exact hlj (Fin.ext (hnl.symm.trans hij))
          · omega
        rw [ih l.val hlt l rfl, mul_zero]
      · rw [hband i l hil hnl, zero_mul]
    · simp

/-- In the spectral basis every mode of an open Jacobi path couples to the first coordinate. -/
theorem eigenvectorBasis_first_ne_zero {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hA : A.IsHermitian)
    (hband : ∀ i j, i ≠ j → ¬ Neighbor i j → A i j = 0)
    (hedge : ∀ i j, i.val + 1 = j.val → A i j ≠ 0) (j : Fin (N + 1)) :
    (hA.eigenvectorBasis j) 0 ≠ 0 := by
  intro hz
  have h := eigenvector_eq_zero_of_first_eq_zero A hband hedge (hA.eigenvalues j)
    (⇑(hA.eigenvectorBasis j)) (hA.mulVec_eigenvectorBasis j) hz
  exact hA.eigenvectorBasis.orthonormal.ne_zero j ((WithLp.ofLp_eq_zero 2).mp h)

/-- A real symmetric open Jacobi path with nonzero bonds has simple spectrum. -/
theorem eigenvalues_injective {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hA : A.IsHermitian)
    (hband : ∀ i j, i ≠ j → ¬ Neighbor i j → A i j = 0)
    (hedge : ∀ i j, i.val + 1 = j.val → A i j ≠ 0) : Function.Injective hA.eigenvalues := by
  intro i j heigenvalue
  by_contra hij
  let u : Fin (N + 1) → ℝ := ⇑(hA.eigenvectorBasis i)
  let v : Fin (N + 1) → ℝ := ⇑(hA.eigenvectorBasis j)
  let c : ℝ := v 0 / u 0
  have hu : A *ᵥ u = hA.eigenvalues i • u := hA.mulVec_eigenvectorBasis i
  have hv : A *ᵥ v = hA.eigenvalues i • v := by
    rw [heigenvalue]
    exact hA.mulVec_eigenvectorBasis j
  have hw : A *ᵥ (c • u - v) = hA.eigenvalues i • (c • u - v) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hu, hv, smul_sub, smul_comm c]
  have h₀ : (c • u - v) 0 = 0 := by
    change (v 0 / u 0) * u 0 - v 0 = 0
    rw [div_mul_cancel₀ _ (eigenvectorBasis_first_ne_zero hA hband hedge i), sub_self]
  have hwz := eigenvector_eq_zero_of_first_eq_zero A hband hedge _ _ hw h₀
  have he : c • hA.eigenvectorBasis i = hA.eigenvectorBasis j := by
    apply sub_eq_zero.mp
    apply (WithLp.ofLp_eq_zero 2).mp
    exact hwz
  have hj := congrArg (fun w => hA.eigenvectorBasis.toBasis.repr w j) he
  simp [Ne.symm hij] at hj

end C113Jacobi
