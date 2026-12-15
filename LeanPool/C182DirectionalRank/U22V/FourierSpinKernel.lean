/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-! DRE16, DUALITY.md. The positive phase below is for the displacement q − p,
corresponding to the occupied band −RA with the usual p − q kernel convention. -/

@[expose] public section


noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ComplexOrder BigOperators Matrix

namespace U22V

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [MeasurableSpace D] [BorelSpace D] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The plane wave indexed by an observation position, as a bounded continuous
function of the unscaled frequency. -/
def bandWave (R : ℝ) (p : D) : BoundedContinuousFunction D ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ξ ↦ Complex.exp (((R * ⟪ξ, p⟫_ℝ : ℝ) : ℂ) * Complex.I))
    (by fun_prop) 1 (fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)

/-- The scalar Fourier kernel before the positive Fourier-normalization factor. -/
def bandKernel (μ : Measure D) (R : ℝ) (p q : D) : ℂ :=
  ∫ ξ, Complex.exp (((R * ⟪ξ, q - p⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂μ

theorem bandKernel_eq_wave_inner (μ : Measure D) [IsFiniteMeasure μ] (R : ℝ) (p q : D) :
    bandKernel μ R p q =
      ⟪BoundedContinuousFunction.toLp 2 μ ℂ (bandWave R p),
        BoundedContinuousFunction.toLp 2 μ ℂ (bandWave R q)⟫_ℂ := by
  rw [MeasureTheory.BoundedContinuousFunction.inner_toLp]
  apply integral_congr_ae
  filter_upwards with ξ
  change Complex.exp _ = Complex.exp _ * conj (Complex.exp _)
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp [inner_sub_right, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

omit [BorelSpace D] in
theorem bandKernel_diag (μ : Measure D) (R : ℝ) (p : D) :
    bandKernel μ R p p = (μ.real Set.univ : ℂ) := by
  simp [bandKernel, Complex.real_smul]

/-- The point correlation matrix for observations with local unit-ray analyzers.
Take μ equal to aperture-restricted Lebesgue measure and c = (R/(2π))ᵈ in DRE16. -/
def spinBandMatrix {n : ℕ} (μ : Measure D) (R c : ℝ) (p : Fin n → D)
    (u : Fin n → H) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ⟪u i, u j⟫_ℂ * ((c : ℂ) * bandKernel μ R (p i) (p j))

theorem spinBandMatrix_posSemidef {n : ℕ} (μ : Measure D) [IsFiniteMeasure μ]
    (R c : ℝ) (hc : 0 ≤ c) (p : Fin n → D) (u : Fin n → H) :
    (spinBandMatrix μ R c p u).PosSemidef := by
  let w i := BoundedContinuousFunction.toLp 2 μ ℂ (bandWave R (p i))
  have h := (Matrix.posSemidef_gram ℂ u).hadamard
    ((Matrix.posSemidef_gram ℂ w).smul hc)
  convert h using 1
  ext i j
  simp [spinBandMatrix, Matrix.hadamard_apply, w, Matrix.smul_apply,
    Complex.real_smul, bandKernel_eq_wave_inner]

omit [BorelSpace D] in
theorem spinBandMatrix_diag {n : ℕ} (μ : Measure D) (R c : ℝ)
    (p : Fin n → D) (u : Fin n → H) (hu : ∀ i, ‖u i‖ = 1) (i : Fin n) :
    spinBandMatrix μ R c p u i i = ((c * μ.real Set.univ : ℝ) : ℂ) := by
  simp [spinBandMatrix, bandKernel_diag, inner_self_eq_norm_sq_to_K, hu]

/-- For a positive matrix with constant diagonal, the determinant is at most
the common diagonal value raised to the matrix size. The eigenvalue arithmetic
mean is that diagonal value, so ordinary AM–GM suffices here. -/
theorem norm_det_le_const_diag_pow {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) (b : ℝ) (hd : ∀ i, M i i = (b : ℂ)) :
    ‖M.det‖ ≤ b ^ n := by
  classical
  by_cases hn : n = 0
  · subst n
    simp
  let evals := hM.isHermitian.eigenvalues
  have hevals : ∀ i, 0 ≤ evals i := hM.eigenvalues_nonneg
  have htrace : (∑ i, evals i) = n * b := by
    have he := congrArg Complex.re hM.isHermitian.trace_eq_sum_eigenvalues
    simpa [Matrix.trace, Matrix.diag, hd, evals, Complex.re_sum] using he.symm
  have hnorm : ‖M.det‖ = ∏ i, evals i := by
    rw [hM.isHermitian.det_eq_prod_eigenvalues, norm_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simp [evals, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hevals i)]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have ham := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) evals
    (by simp) (by simpa using hn') (fun i _ ↦ hevals i)
  have hroot : (∏ i, evals i) ^ ((n : ℝ)⁻¹) ≤ b := by
    simpa [htrace, ne_of_gt hn', mul_div_cancel_left₀] using ham
  have hprod := Finset.prod_nonneg (s := Finset.univ) (fun i _ ↦ hevals i)
  rw [hnorm, ← Real.rpow_inv_natCast_pow hprod hn]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hprod _) hroot n

/-- Finite-point Fourier-spin correlations are nonnegative real determinants with
the exact constant-diagonal exponential bound. The empty array is included. -/
theorem spinBandMatrix_det_bounds {n : ℕ} (μ : Measure D) [IsFiniteMeasure μ]
    (R c : ℝ) (hc : 0 ≤ c) (p : Fin n → D) (u : Fin n → H)
    (hu : ∀ i, ‖u i‖ = 1) :
    0 ≤ (spinBandMatrix μ R c p u).det ∧
    ‖(spinBandMatrix μ R c p u).det‖ ≤ (c * μ.real Set.univ) ^ n := by
  have h := spinBandMatrix_posSemidef μ R c hc p u
  exact ⟨h.det_nonneg, norm_det_le_const_diag_pow h _ (spinBandMatrix_diag μ R c p u hu)⟩

/-- Joint continuity in the two observation positions follows from finite band
measure and the pointwise unit amplitude of the Fourier integrand. -/
theorem continuous_bandKernel (μ : Measure D) [IsFiniteMeasure μ] (R : ℝ) :
    Continuous (fun t : D × D ↦ bandKernel μ R t.1 t.2) := by
  unfold bandKernel
  apply continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
  · intro p
    exact (show Continuous _ by fun_prop).aestronglyMeasurable
  · intro p
    exact Filter.Eventually.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun _ ↦ by fun_prop



end U22V
