/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.Fredholm.OrderedGram
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! Rank-independent pointwise determinant majorant from a Bessel diagonal bound.
Only the common bound on the diagonal, not equality of diagonal entries, is needed. -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder Matrix
namespace C182Fredholm

theorem norm_det_le_diag_bound {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) (b : ℝ) (hd : ∀ i, (M i i).re ≤ b) :
    ‖M.det‖ ≤ b ^ n := by
  classical
  by_cases hn : n = 0
  · subst n; simp
  let ev := hM.isHermitian.eigenvalues
  have hp : ∀ i, 0 ≤ ev i := hM.eigenvalues_nonneg
  have hs : (∑ i, ev i) = ∑ i, (M i i).re := by
    have he := congrArg Complex.re hM.isHermitian.trace_eq_sum_eigenvalues
    simpa [Matrix.trace, Matrix.diag, ev, Complex.re_sum] using he.symm
  have hle : (∑ i, ev i) ≤ n * b := calc
    _ = _ := hs
    _ ≤ ∑ _i : Fin n, b := Finset.sum_le_sum (fun i _ => hd i)
    _ = _ := by simp
  have hnorm : ‖M.det‖ = ∏ i, ev i := by
    rw [hM.isHermitian.det_eq_prod_eigenvalues, norm_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simp [ev, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i)]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have ham := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) ev
    (by simp) (by simpa using hn') (fun i _ ↦ hp i)
  have hroot : (∏ i, ev i) ^ ((n : ℝ)⁻¹) ≤ b := by
    have hmean : (∑ i, ev i) / n ≤ b := (div_le_iff₀ hn').mpr (by linarith)
    exact (by simpa using ham : (∏ i, ev i) ^ ((n : ℝ)⁻¹) ≤ (∑ i, ev i)/n).trans hmean
  have hprod := Finset.prod_nonneg (s := Finset.univ) (fun i _ ↦ hp i)
  rw [hnorm, ← Real.rpow_inv_natCast_pow hprod hn]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hprod _) hroot n

theorem corr_finite_bounds {X J : Type*} [Fintype J] (φ : J → X → ℂ)
    (b : ℝ) (hb : ∀ x, (∑ j, ‖φ j x‖ ^ 2) ≤ b) {n : ℕ} (p : Fin n → X) :
    0 ≤ corr (kernel φ) p ∧ ‖corr (kernel φ) p‖ ≤ b^n := by
  let A : Matrix J (Fin n) ℂ := Matrix.of fun j i => φ j (p i)
  have hs : (Matrix.of fun i j => kernel φ (p i) (p j)).PosSemidef := by
    exact (Matrix.posSemidef_conjTranspose_mul_self A)
  refine ⟨hs.det_nonneg, norm_det_le_diag_bound hs b ?_⟩
  intro i
  simpa only [Matrix.of_apply, kernel, Complex.re_sum, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re] using hb (p i)

end C182Fredholm
