/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.TraceNorm.TraceDistance

/-!
# Trace distance from two-sided matrix order

For density matrices with \(m\sigma \le \rho \le M\sigma\), split the difference
into two positive pieces using the two order inequalities. The trace of the
positive piece bounds the trace distance, and two scalar comparisons give the
finite-ratio bounds in Wolf, *Quantum Channels & Operations*, (8.70)–(8.74).
The proof uses the decomposition of Reeb, Kastoryano and Wolf,
*Hilbert's projective metric in quantum information theory*, Proposition 7
and its remark, arXiv:1102.5170.

The scales need not be optimal and the matrices need not be invertible.
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma sandwichScales_le_one_le
    {ρ σ : Matrix n n ℂ} {m M : ℝ} (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1)
    (hlo : m • σ ≤ ρ) (hhi : ρ ≤ M • σ) : m ≤ 1 ∧ 1 ≤ M := by
  have h₁ := (RCLike.nonneg_iff.mp (Matrix.le_iff.mp hlo).trace_nonneg).1
  have h₂ := (RCLike.nonneg_iff.mp (Matrix.le_iff.mp hhi).trace_nonneg).1
  change 0 ≤ (ρ - m • σ).trace.re at h₁
  change 0 ≤ (M • σ - ρ).trace.re at h₂
  simp only [trace_sub, trace_smul, hρ1, hσ1, Complex.sub_re, Complex.one_re,
    Complex.smul_re, smul_eq_mul, mul_one] at h₁ h₂
  exact ⟨sub_nonneg.mp h₁, sub_nonneg.mp h₂⟩

/-- The positive pieces from a two-sided sandwich give the sharper rational
bound preceding Wolf's (8.70), as in Reeb–Kastoryano–Wolf (28). -/
theorem traceDistance_le_sandwich_fraction
    {ρ σ : Matrix n n ℂ} {m M : ℝ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) (hlt : m < M)
    (hlo : m • σ ≤ ρ) (hhi : ρ ≤ M • σ) :
    traceDistance ρ σ ≤ (M - 1) * (1 - m) / (M - m) := by
  obtain ⟨hm, hM⟩ := sandwichScales_le_one_le hρ1 hσ1 hlo hhi
  let A : Matrix n n ℂ := (M - 1) • (ρ - m • σ)
  let B : Matrix n n ℂ := (1 - m) • (M • σ - ρ)
  have hA : A.PosSemidef := (Matrix.le_iff.mp hlo).smul (sub_nonneg.mpr hM)
  have hB : B.PosSemidef := (Matrix.le_iff.mp hhi).smul (sub_nonneg.mpr hm)
  have hAB : A - B = (M - m) • (ρ - σ) := by
    dsimp only [A, B]
    module
  have hta : A.trace.re = (M - 1) * (1 - m) := by
    simp [A, trace_smul, trace_sub, hρ1, hσ1]
  have hX := hρ.isHermitian.sub hσ.isHermitian
  let P := hX.posPartSupportProj
  have hP : P * (ρ - σ) = (ρ - σ)⁺ := hX.posPartSupportProj_mul_self
  have hpos := (re_trace_posPart_eq_traceDistance hρ.isHermitian hσ.isHermitian
    (hρ1.trans hσ1.symm)).1
  have hscale : (M - m) * traceDistance ρ σ = (P * A).trace.re - (P * B).trace.re := by
    have h := congrArg (fun X : Matrix n n ℂ ↦ (P * X).trace.re) hAB
    simpa only [mul_sub, mul_smul_comm, hP, trace_sub, Complex.sub_re, trace_smul,
      Complex.smul_re, smul_eq_mul, hpos] using h.symm
  have hupper := hA.re_trace_mul_le_of_le_one hX.posPartSupportProj_le_one
  have hlower := hX.posPartSupportProj_posSemidef.re_trace_mul_nonneg hB
  apply (le_div_iff₀ (sub_pos.mpr hlt)).2
  rw [mul_comm, hscale, ← hta]
  linarith

/-- Wolf (8.70) for any nonnegative two-sided order scales. The right-hand
side is zero when both scales coincide, in which case the states coincide. -/
theorem traceDistance_le_sandwich_reciprocal_sub
    {ρ σ : Matrix n n ℂ} {m M : ℝ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) (hm₀ : 0 ≤ m)
    (hlo : m • σ ≤ ρ) (hhi : ρ ≤ M • σ) :
    traceDistance ρ σ ≤ (1 + m)⁻¹ - (1 + M)⁻¹ := by
  obtain ⟨hm, hM⟩ := sandwichScales_le_one_le hρ1 hσ1 hlo hhi
  rcases (hm.trans hM).lt_or_eq with hlt | heq
  · refine (traceDistance_le_sandwich_fraction hρ hσ hρ1 hσ1 hlt hlo hhi).trans ?_
    have ha : 0 < 1 + m := by positivity
    have hb : 0 < 1 + M := by linarith
    rw [← one_div, ← one_div, div_sub_div _ _ ha.ne' hb.ne']
    apply (div_le_div_iff₀ (sub_pos.mpr hlt) (mul_pos ha hb)).2
    nlinarith only [sq_nonneg (1 - m * M)]
  · have hm1 : m = 1 := le_antisymm hm (heq ▸ hM)
    subst M
    subst m
    rw [one_smul] at hlo hhi
    rw [le_antisymm hhi hlo]
    simp [traceDistance]

/-- Wolf (8.74) for positive order scales; the square-root ratio is the
hyperbolic tangent of one quarter of the finite log ratio. -/
theorem traceDistance_le_sandwich_sqrt_ratio
    {ρ σ : Matrix n n ℂ} {m M : ℝ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) (hm₀ : 0 < m)
    (hlo : m • σ ≤ ρ) (hhi : ρ ≤ M • σ) :
    traceDistance ρ σ ≤ (√M - √m) / (√M + √m) := by
  obtain ⟨hm, hM⟩ := sandwichScales_le_one_le hρ1 hσ1 hlo hhi
  refine (traceDistance_le_sandwich_reciprocal_sub hρ hσ hρ1 hσ1 hm₀.le hlo hhi).trans ?_
  have hM₀ : 0 < M := by linarith
  have ha : 0 < 1 + m := by positivity
  have hb : 0 < 1 + M := by positivity
  have hr : 0 < √M + √m := by positivity
  have hd : 0 ≤ √M - √m := sub_nonneg.mpr (Real.sqrt_le_sqrt (hm.trans hM))
  have hs : (√M + √m)^2 ≤ (1 + m) * (1 + M) := by
    nlinarith only [Real.sq_sqrt hm₀.le, Real.sq_sqrt hM₀.le, sq_nonneg (1 - √M * √m),
      congrArg (m * ·) (Real.sq_sqrt hM₀.le),
      congrArg ((√M)^2 * ·) (Real.sq_sqrt hm₀.le)]
  rw [← one_div, ← one_div, div_sub_div _ _ ha.ne' hb.ne']
  apply (div_le_div_iff₀ (mul_pos ha hb) hr).2
  have hf : 1 * (1 + M) - (1 + m) * 1 = (√M - √m) * (√M + √m) := by
    nlinarith only [Real.sq_sqrt hm₀.le, Real.sq_sqrt hM₀.le]
  rw [hf, mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_left hs hd

end Matrix
