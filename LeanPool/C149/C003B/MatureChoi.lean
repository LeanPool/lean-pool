/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.Channel

/-! Choi perturbation bounds and trace-preserving residual decompositions. -/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

namespace C003B.MatureChoi

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- Monotonicity of the literal Loewner order under nonnegative real scaling. -/
theorem real_smul_mono {A B : Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t) (hAB : A ≤ B) :
    (t : ℂ) • A ≤ (t : ℂ) • B := by
  rw [Matrix.le_iff]
  simpa only [smul_sub] using hAB.smul (Complex.zero_le_real.mpr ht)

/-- The norm here is the genuine Euclidean L2 operator norm, by the explicit scoped instance. -/
theorem opNorm_order_ball {Δ : Matrix n n ℂ} (hΔ : Δ.IsHermitian)
    {r : ℝ} (_hr : 0 ≤ r) (hnorm : ‖Δ‖ ≤ r) :
    -((r : ℂ) • (1 : Matrix n n ℂ)) ≤ Δ ∧ Δ ≤ (r : ℂ) • (1 : Matrix n n ℂ) := by
  have hscalar : ((‖Δ‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ (r : ℂ) • 1 := by
    rw [Matrix.le_iff]
    rw [← sub_smul, ← Complex.ofReal_sub]
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hnorm))
  have hu := hΔ.isSelfAdjoint.le_algebraMap_norm_self
  have hl := hΔ.isSelfAdjoint.neg_algebraMap_norm_le_self
  have hcast : algebraMap ℝ (Matrix n n ℂ) ‖Δ‖ = ((‖Δ‖ : ℝ) : ℂ) • 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (IsScalarTower.algebraMap_smul ℂ ‖Δ‖ (1 : Matrix n n ℂ)).symm
  rw [hcast] at hu hl
  exact ⟨(neg_le_neg hscalar).trans hl, hu.trans hscalar⟩

/-- A norm-bounded perturbation of a faithful Choi center satisfies the two-sided CP-order sandwich.
    The bound follows from finite matrix algebra. -/
theorem norm_choi_sandwich {N M : Matrix n n ℂ} {μ t : ℝ}
    (ht : 0 ≤ t) (hcenter : (μ : ℂ) • (1 : Matrix n n ℂ) ≤ N)
    (hΔ : (M - N).IsHermitian) (hnorm : ‖M - N‖ ≤ t * μ) :
    ((1 - t : ℝ) : ℂ) • N ≤ M ∧ M ≤ ((1 + t : ℝ) : ℂ) • N := by
  have hr : 0 ≤ t * μ := (norm_nonneg _).trans hnorm
  obtain ⟨hl, hu⟩ := opNorm_order_ball hΔ hr hnorm
  have hc := real_smul_mono ht hcenter
  have hc' : ((t * μ : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ (t : ℂ) • N := by
    simpa only [smul_smul, Complex.ofReal_mul] using hc
  have low : -((t : ℂ) • N) ≤ M - N := (neg_le_neg hc').trans hl
  have high : M - N ≤ (t : ℂ) • N := hu.trans hc'
  constructor
  · have h := add_le_add_right low N
    convert h using 1 <;>
      (try simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]) <;> module
  · have h := add_le_add_right high N
    convert h using 1 <;> simp [add_smul, add_comm]

/-- Normalize the forward Choi residual. -/
noncomputable def forwardResidual (N M : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  ((t : ℂ)⁻¹) • (M - ((1 - t : ℝ) : ℂ) • N)

/-- Normalize the reverse Choi residual. -/
noncomputable def reverseResidual (N M : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  ((t : ℂ)⁻¹) • (((1 + t : ℝ) : ℂ) • N - M)

theorem residuals_posSemidef {N M : Matrix n n ℂ} {μ t : ℝ}
    (ht : 0 < t) (hcenter : (μ : ℂ) • (1 : Matrix n n ℂ) ≤ N)
    (hΔ : (M - N).IsHermitian) (hnorm : ‖M - N‖ ≤ t * μ) :
    (forwardResidual N M t).PosSemidef ∧ (reverseResidual N M t).PosSemidef := by
  obtain ⟨hl, hu⟩ := norm_choi_sandwich ht.le hcenter hΔ hnorm
  have hi : (0 : ℂ) ≤ (t : ℂ)⁻¹ := inv_nonneg.mpr (Complex.zero_le_real.mpr ht.le)
  exact ⟨hl.smul hi, hu.smul hi⟩

omit [Fintype n] [DecidableEq n] in
theorem forward_mixture (N M : Matrix n n ℂ) {t : ℝ} (ht : t ≠ 0) :
    M = ((1 - t : ℝ) : ℂ) • N + (t : ℂ) • forwardResidual N M t := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  simp [forwardResidual, smul_smul, htc]

omit [Fintype n] [DecidableEq n] in
theorem reverse_mixture (N M : Matrix n n ℂ) {t : ℝ} (ht : t ≠ 0) (hp : 1 + t ≠ 0) :
    N = (((1 + t : ℝ) : ℂ)⁻¹) • M +
      (((t / (1 + t) : ℝ) : ℂ)) • reverseResidual N M t := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hpc : (1 + (t : ℂ)) ≠ 0 := by exact_mod_cast hp
  ext i j
  simp only [reverseResidual, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
  field_simp
  ring

/-- The exact Loewner margin retained after the perturbation. -/
theorem perturbed_lower_margin {N M : Matrix n n ℂ} {μ t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hcenter : (μ : ℂ) • (1 : Matrix n n ℂ) ≤ N)
    (hΔ : (M - N).IsHermitian) (hnorm : ‖M - N‖ ≤ t * μ) :
    (((1 - t) * μ : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ M := by
  obtain ⟨hl, _⟩ := norm_choi_sandwich ht hcenter hΔ hnorm
  have hc := real_smul_mono (sub_nonneg.mpr ht1) hcenter
  have hc' : (((1 - t) * μ : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ ((1 - t : ℝ) : ℂ) • N := by
    simpa only [smul_smul, Complex.ofReal_mul] using hc
  exact hc'.trans hl

/-- The quantitative margin gives strict positivity of the perturbed matrix. -/
theorem perturbed_posDef {N M : Matrix n n ℂ} {μ t : ℝ} (hμ : 0 < μ)
    (ht : 0 ≤ t) (ht1 : t < 1) (hcenter : (μ : ℂ) • (1 : Matrix n n ℂ) ≤ N)
    (hΔ : (M - N).IsHermitian) (hnorm : ‖M - N‖ ≤ t * μ) : M.PosDef := by
  obtain ⟨hl, _⟩ := norm_choi_sandwich ht hcenter hΔ hnorm
  have hf : 0 < (1 - t) * μ := mul_pos (sub_pos.mpr ht1) hμ
  have hm : (((1 - t) * μ : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ M := by
    have hc := real_smul_mono (sub_nonneg.mpr ht1.le) hcenter
    have hc' : (((1 - t) * μ : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ ((1 - t : ℝ) : ℂ) • N := by
      simpa only [smul_smul, Complex.ofReal_mul] using hc
    exact hc'.trans hl
  have hid : ((((1 - t) * μ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hf)
  have hsum := hid.add_posSemidef hm
  simpa only [add_sub_cancel] using hsum

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [DecidableEq κ] in
/-- Trace preservation of both residual Choi matrices is a proved normalization identity.
    `partialTrace` traces the output/system factor in the input-first Choi ordering. -/
theorem residuals_partialTrace (N M : Matrix (ι × κ) (ι × κ) ℂ) {t : ℝ}
    (ht : t ≠ 0) (hN : C003B.partialTrace N = 1) (hM : C003B.partialTrace M = 1) :
    C003B.partialTrace (forwardResidual N M t) = 1 ∧
    C003B.partialTrace (reverseResidual N M t) = 1 := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  constructor <;> simp only [forwardResidual, reverseResidual, C003B.partialTrace_smul,
    C003B.partialTrace_sub, hN, hM, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
  · ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    field_simp
    ring
  · ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    field_simp
    ring


end C003B.MatureChoi
