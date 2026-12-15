/-
Copyright (c) 2026 Sirui Lu and QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Spectral.Radius.SubperipheralSpectrum

/-!
# Complex spectral bounds from traceless Hermitian contraction

A trace-preserving Hermiticity-preserving endomorphism that contracts
traceless Hermitian matrices in trace norm also contracts arbitrary
traceless complex matrices under iteration, with the same exponential
rate and a factor of two. This yields the common eigenvector argument
behind Wolf's Choi lower bound (8.87) and its projective-diameter analogue.
-/

@[expose] public section

open Filter Topology
open scoped Matrix

noncomputable section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

omit [DecidableEq ι] in
private theorem trace_matrixHermitianPart_eq_zero {X : Mat} (h : X.trace = 0) :
    (matrixHermitianPart X).trace = 0 := by
  rw [matrixHermitianPart, trace_smul, trace_add, trace_conjTranspose, h]
  simp

/-- Uniform trace-norm contraction on traceless Hermitian matrices iterates
with the same rate, since the maps preserve Hermiticity and trace. -/
theorem rectangularTraceNorm_pow_apply_le_of_contracts_traceless_hermitian
    {T : Module.End ℂ Mat} (hherm : ∀ X : Mat, X.IsHermitian → (T X).IsHermitian)
    (htr : ∀ X : Mat, (T X).trace = X.trace) {q : ℝ} (hq : 0 ≤ q)
    (hcontr : ∀ H : Mat, H.IsHermitian → H.trace = 0 →
      rectangularTraceNorm (T H) ≤ q * rectangularTraceNorm H)
    (n : ℕ) {H : Mat} (hH : H.IsHermitian) (hH₀ : H.trace = 0) :
    rectangularTraceNorm ((T ^ n) H) ≤ q ^ n * rectangularTraceNorm H := by
  have hpres (k : ℕ) : ((T ^ k) H).IsHermitian ∧ ((T ^ k) H).trace = 0 := by
    induction k with
    | zero => simpa using And.intro hH hH₀
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, htr]
      exact ⟨hherm _ ih.1, ih.2⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    calc
      _ ≤ q * rectangularTraceNorm ((T ^ n) H) := hcontr _ (hpres n).1 (hpres n).2
      _ ≤ q * (q ^ n * rectangularTraceNorm H) := mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (n + 1) * rectangularTraceNorm H := by rw [pow_succ', mul_assoc]

/-- On arbitrary complex traceless matrices the powers have the same
exponential rate, up to a dimension-independent factor of two. -/
theorem rectangularTraceNorm_pow_apply_le_of_contracts_traceless
    {T : Module.End ℂ Mat} (hherm : ∀ X : Mat, X.IsHermitian → (T X).IsHermitian)
    (htr : ∀ X : Mat, (T X).trace = X.trace) {q : ℝ} (hq : 0 ≤ q)
    (hcontr : ∀ H : Mat, H.IsHermitian → H.trace = 0 →
      rectangularTraceNorm (T H) ≤ q * rectangularTraceNorm H)
    (n : ℕ) {X : Mat} (hX : X.trace = 0) :
    rectangularTraceNorm ((T ^ n) X) ≤ q ^ n * (2 * rectangularTraceNorm X) := by
  let H := matrixHermitianPart X
  let K := matrixHermitianPart (-Complex.I • X)
  have heq : X = H + Complex.I • K := eq_matrixHermitianPart_add_I_smul X
  have hH₀ := trace_matrixHermitianPart_eq_zero hX
  have hK₀ : K.trace = 0 := trace_matrixHermitianPart_eq_zero (by simp [trace_smul, hX])
  have hH := rectangularTraceNorm_pow_apply_le_of_contracts_traceless_hermitian hherm htr
    hq hcontr n (matrixHermitianPart_isHermitian X) hH₀
  have hK := rectangularTraceNorm_pow_apply_le_of_contracts_traceless_hermitian hherm htr
    hq hcontr n (matrixHermitianPart_isHermitian (-Complex.I • X)) hK₀
  have hH_le : rectangularTraceNorm H ≤ rectangularTraceNorm X :=
    rectangularTraceNorm_matrixHermitianPart_le X
  have hK_le : rectangularTraceNorm K ≤ rectangularTraceNorm X := by
    have h := rectangularTraceNorm_matrixHermitianPart_le (-Complex.I • X)
    simpa only [rectangularTraceNorm_smul, norm_neg, Complex.norm_I, one_mul] using h
  calc
    _ = rectangularTraceNorm ((T ^ n) H + Complex.I • (T ^ n) K) := by
      rw [← map_smul, ← map_add, ← heq]
    _ ≤ rectangularTraceNorm ((T ^ n) H) + rectangularTraceNorm (Complex.I • (T ^ n) K) :=
      rectangularTraceNorm_add_le _ _
    _ ≤ q ^ n * rectangularTraceNorm H + q ^ n * rectangularTraceNorm K := by
      rw [rectangularTraceNorm_smul, Complex.norm_I, one_mul]
      exact add_le_add hH hK
    _ ≤ q ^ n * (2 * rectangularTraceNorm X) := by
      rw [← mul_add, two_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hH_le hK_le) (pow_nonneg hq _)

/-- The modulus of an eigenvalue with a nonzero traceless eigenvector
is at most the uniform contraction factor on traceless Hermitian matrices. -/
theorem norm_le_of_traceless_eigenvector_of_traceNorm_contracts
    {T : Module.End ℂ Mat} (hherm : ∀ X : Mat, X.IsHermitian → (T X).IsHermitian)
    (htr : ∀ X : Mat, (T X).trace = X.trace) {q : ℝ} (hq : 0 ≤ q)
    (hcontr : ∀ H : Mat, H.IsHermitian → H.trace = 0 →
      rectangularTraceNorm (T H) ≤ q * rectangularTraceNorm H)
    {z : ℂ} {X : Mat} (hX : T.HasEigenvector z X) (hXtr : X.trace = 0) :
    ‖z‖ ≤ q := by
  by_contra! hlt
  have hzpos : 0 < ‖z‖ := hq.trans_lt hlt
  have hle (n : ℕ) : rectangularTraceNorm X ≤
      (q / ‖z‖) ^ n * (2 * rectangularTraceNorm X) := by
    have hb := rectangularTraceNorm_pow_apply_le_of_contracts_traceless hherm htr hq hcontr n hXtr
    rw [hX.pow_apply, rectangularTraceNorm_smul, norm_pow] at hb
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hzpos _), mul_comm]
    exact hb
  have hlim : Tendsto (fun n : ℕ => (q / ‖z‖) ^ n * (2 * rectangularTraceNorm X)) atTop (𝓝 0) := by
    have h₀ : 0 ≤ q / ‖z‖ := div_nonneg hq hzpos.le
    have h₁ : q / ‖z‖ < 1 := (div_lt_one hzpos).2 hlt
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).mul_const
      (2 * rectangularTraceNorm X)
  have hzero := le_antisymm (ge_of_tendsto' hlim hle) (rectangularTraceNorm_nonneg X)
  exact hX.2 ((rectangularTraceNorm_eq_zero_iff X).1 hzero)

/-- Trace preservation makes each eigenvector with eigenvalue other
than one traceless. The contraction bound therefore applies to every
such eigenvalue, without a prior subperipheral assumption. -/
theorem norm_le_of_ne_one_eigenvalue_of_traceNorm_contracts
    {T : Module.End ℂ Mat} (hherm : ∀ X : Mat, X.IsHermitian → (T X).IsHermitian)
    (htr : ∀ X : Mat, (T X).trace = X.trace) {q : ℝ} (hq : 0 ≤ q)
    (hcontr : ∀ H : Mat, H.IsHermitian → H.trace = 0 →
      rectangularTraceNorm (T H) ≤ q * rectangularTraceNorm H)
    {z : ℂ} (hz : z ≠ 1) (heig : T.HasEigenvalue z) : ‖z‖ ≤ q := by
  obtain ⟨X, hX⟩ := heig.exists_hasEigenvector
  apply norm_le_of_traceless_eigenvector_of_traceNorm_contracts hherm htr hq hcontr hX
  have h := htr X
  rw [hX.apply_eq_smul, trace_smul, smul_eq_mul] at h
  have he : (z - 1) * X.trace = 0 := by rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hz)

/-- Wolf's subperipheral modulus inherits the same bound, with zero
for an empty subperipheral spectrum. -/
theorem subperipheralModulus_le_of_traceNorm_contracts
    {T : Module.End ℂ Mat} (hherm : ∀ X : Mat, X.IsHermitian → (T X).IsHermitian)
    (htr : ∀ X : Mat, (T X).trace = X.trace) {q : ℝ} (hq : 0 ≤ q)
    (hcontr : ∀ H : Mat, H.IsHermitian → H.trace = 0 →
      rectangularTraceNorm (T H) ≤ q * rectangularTraceNorm H) :
    T.subperipheralModulus ≤ q := by
  by_cases hn : T.subperipheralSpectrum.Nonempty
  · obtain ⟨z, hz, heq⟩ := T.exists_norm_eq_subperipheralModulus hn
    rw [← heq]
    apply norm_le_of_ne_one_eigenvalue_of_traceNorm_contracts hherm htr hq hcontr _ hz.1
    rintro rfl
    exact (lt_irrefl (1 : ℝ)) (by simpa only [norm_one] using hz.2)
  · rw [T.subperipheralModulus_eq_zero_of_empty (Set.not_nonempty_iff_eq_empty.mp hn)]
    exact hq

end Matrix
