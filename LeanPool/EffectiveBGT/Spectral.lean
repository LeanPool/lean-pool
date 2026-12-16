/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.Analysis.Matrix.Spectrum

/-! # Spectral mass and separation for finite real matrices -/

@[expose] public noncomputable section
namespace BGT.Spectral
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The squared Frobenius norm of a real matrix. -/
def mass (M : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

omit [DecidableEq ι] in
theorem mass_trace (M : Matrix ι ι ℝ) : mass M = trace (M * star M) := by
  simp [mass, trace, Matrix.mul_apply, pow_two, Matrix.star_eq_conjTranspose]

/-- The matrix of an operator after unitary conjugation into the new basis. -/
def change (U : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  star (U : Matrix ι ι ℝ) * M * U

theorem change_mul (U : Matrix.unitaryGroup ι ℝ) (M N : Matrix ι ι ℝ) :
    change U (M * N) = change U M * change U N := by
  unfold change
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Matrix ι ι ℝ) (star _), U.property.2, one_mul]

theorem mass_change (U : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    mass (change U M) = mass M := by
  have st : star (change U M) = change U (star M) := by
    simp only [change, StarMul.star_mul, star_star, Matrix.mul_assoc]
  rw [mass_trace, st, ← change_mul, mass_trace]
  unfold change
  rw [trace_mul_cycle, U.property.2, one_mul]

theorem diag_change {M : Matrix ι ι ℝ} (h : M.IsHermitian) :
    change h.eigenvectorUnitary M = diagonal h.eigenvalues := by
  simpa [change, Unitary.conjStarAlgAut_star_apply] using h.conjStarAlgAut_star_eigenvectorUnitary

theorem spectral_mass {M : Matrix ι ι ℝ} (h : M.IsHermitian) :
    ∑ i, h.eigenvalues i ^ 2 = mass M := by
  rw [← mass_change h.eigenvectorUnitary M, diag_change h]
  simp [mass, Matrix.diagonal_apply]

omit [DecidableEq ι] in
/-- An empty open interval of width a³/(2H) with a = 1/L.
The argument counts disjoint occupied intervals using total energy. -/
theorem gap (v : ι → ℝ) (H L : ℕ) (hH : 0 < H) (hL : 0 < L)
    (bound : ∑ i, v i ^ 2 ≤ (H : ℝ)) :
    ∃ t : ℝ, (L : ℝ)⁻¹ ≤ t ∧ t + (2 * (H : ℝ) * L ^ 3)⁻¹ ≤ 2 * (L : ℝ)⁻¹ ∧
      ∀ i, |v i| ≤ t ∨ t + (2 * (H : ℝ) * L ^ 3)⁻¹ ≤ |v i| := by
  classical
  let N := 2 * H * L ^ 2
  let a := (L : ℝ)⁻¹
  let d := (2 * (H : ℝ) * L ^ 3)⁻¹
  have dp : 0 < d := by unfold d; positivity
  have ap : 0 < a := by unfold a; positivity
  have span : (N : ℝ) * d = a := by unfold N d a; push_cast; field_simp
  by_contra fail
  have occ : ∀ k : Fin N, ∃ i, a + k.val * d < |v i| ∧ |v i| < a + k.val * d + d := by
    intro k
    by_contra empty
    apply fail
    refine ⟨a + k.val * d, le_add_of_nonneg_right (by positivity),?_,?_⟩
    · have le : ((k.val : ℝ) + 1) * d ≤ (N : ℝ) * d :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt) dp.le
      change a + k.val * d + d ≤ 2 * a
      linarith
    · intro i
      by_cases e : |v i| ≤ a + k.val * d
      · exact .inl e
      exact .inr (le_of_not_gt (fun u => empty ⟨i, lt_of_not_ge e, u⟩))
  choose f hf using occ
  have sep : ∀ k j : Fin N, k < j → f k ≠ f j := by
    intro k j lt eq
    have le : ((k.val : ℝ) + 1) * d ≤ (j.val : ℝ) * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show k.val + 1 ≤ j.val from lt)) dp.le
    have u := (hf k).2
    rw [eq] at u
    linarith [(hf j).1]
  have inj : Function.Injective f := by
    intro k j eq
    rcases lt_trichotomy k j with lt|e|gt
    · exact (sep k j lt eq).elim
    · exact e
    · exact (sep j k gt eq.symm).elim
  have high : (N : ℝ) * a ^ 2 ≤ (H : ℝ) := by
    calc
      _ = ∑ _ : Fin N, a ^ 2 := by simp
      _ ≤ ∑ k : Fin N, v (f k) ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [← sq_abs (v (f k))]
        exact pow_le_pow_left₀ ap.le ((le_add_of_nonneg_right (by positivity)).trans (hf k).1.le) _
      _ = ∑ i ∈ univ.image f, v i ^ 2 := by rw [sum_image inj.injOn]
      _ ≤ ∑ i, v i ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ ≤ _ := bound
  have eq : (N : ℝ) * a ^ 2 = 2 * (H : ℝ) := by unfold N a; push_cast; field_simp
  have : 0 < (H : ℝ) := by positivity
  linarith
end BGT.Spectral
