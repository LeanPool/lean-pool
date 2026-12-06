/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113CPClosure
public import LeanPool.FiniteStrictKMSLocality.QuadraticEulerLimit

/-! Genuine GKSL operator exponential complete positivity. The convergence
of actual CP quadratic Euler approximants is proved, not assumed. -/

@[expose] public section

noncomputable section
open Matrix Filter
open scoped C113 ComplexOrder MatrixOrder BigOperators Matrix.Norms.Elementwise Topology
namespace C113
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

/-- Actual bounded-operator exponential with explicit operator codomain. -/
def gkslChannel (B : Matrix n n ℂ) (L : k → Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  NormedSpace.exp ((t : ℂ) • gkslOperator B L)

theorem gkslEuler_tendsto_exponential {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) (t : ℝ) :
    Tendsto (fun r : ℕ => (gkslEuler B L (t / (r : ℝ))) ^ r) atTop
      (𝓝 (gkslChannel B L t)) := by
  let A := Matrix n n ℂ →L[ℂ] Matrix n n ℂ
  let : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A
  have h := QuadraticEulerLimit.tendsto_quadratic_euler
    (gkslOperator B L) (conjugationOperator (drift B (jumpIntensity L))) t
  have hsmul (r : ℝ) (F : A) : r • F = (r : ℂ) • F := by
    exact (IsScalarTower.algebraMap_smul ℂ r F).symm
  simpa only [gkslEuler_operator_quadratic hB, hsmul, Complex.ofReal_pow, gkslChannel] using! h

omit [DecidableEq n] in
/-- Every finite amplification of the actual GKSL exponential preserves genuine
PSD matrices for nonnegative time. The Hamiltonian is any Hermitian matrix;
the jumps are arbitrary finite matrices, with no modular or stationarity premise. -/
theorem gksl_exponential_amplification_posSemidef {m : Type*}
    [Finite m] {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t)
    {X : Matrix (n × m) (n × m) ℂ} (hX : X.PosSemidef) :
    (matrixAmplification (gkslChannel B L t) X).PosSemidef := by
  classical
  apply amplification_posSemidef_of_tendsto (gkslEuler_tendsto_exponential hB L t)
  exact Eventually.of_forall fun r => gkslEuler_pow_amplification_posSemidef B L
    (div_nonneg ht (Nat.cast_nonneg r)) r hX

omit [DecidableEq n] in
/-- Actual trace preservation for all matrices and all real times. A normalized
reference reset is only used to encode the trace functional; no stationarity
or modular relation for the given B,L is required. -/
theorem gksl_exponential_trace_preserving [Nonempty n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (L : k → Matrix n n ℂ)
    (t : ℝ) (X : Matrix n n ℂ) :
    Matrix.trace (gkslChannel B L t X) = Matrix.trace X := by
  classical
  let ρ := diagonalGibbs 0 (fun _ : n => (0 : ℝ))
  let P := resetProjection ρ
  let A := Matrix n n ℂ →L[ℂ] Matrix n n ℂ
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hρ : Matrix.trace ρ = 1 := diagonalGibbs_trace _ _
  have hPG : P * gkslOperator B L = 0 := by
    ext Y
    simp [P, generator_trace_preserving hB L]
  have h : SemiconjBy P ((t : ℂ) • gkslOperator B L) (0 : A) := by
    change P * ((t : ℂ) • gkslOperator B L) = 0 * P
    rw [zero_mul]
    change P.comp ((t : ℂ) • gkslOperator B L) = 0
    rw [ContinuousLinearMap.comp_smul]
    change (t : ℂ) • (P * gkslOperator B L) = 0
    rw [hPG]
    ext Y i j
    simp
  have he : P * gkslChannel B L t = P := by
    have hexp := h.exp_right
    unfold SemiconjBy at hexp
    erw [NormedSpace.exp_zero, one_mul] at hexp
    exact hexp
  have ht := congrArg (fun T : A => Matrix.trace (T X)) he
  change Matrix.trace (Matrix.trace (gkslChannel B L t X) • ρ) =
    Matrix.trace (Matrix.trace X • ρ) at ht
  simpa only [Matrix.trace_smul, hρ, smul_eq_mul, mul_one] using ht

omit [DecidableEq n] in
/-- Every finite ancilla amplification preserves the actual matrix trace, on
arbitrary matrices. Empty ancillas are included. -/
theorem gksl_exponential_amplification_trace [Nonempty n] {m : Type*}
    [Fintype m] {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) (t : ℝ) (X : Matrix (n × m) (n × m) ℂ) :
    Matrix.trace (matrixAmplification (gkslChannel B L t) X) = Matrix.trace X := by
  simp only [Matrix.trace, Matrix.diag, matrixAmplification, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i u => X (i,u) (i,u))]
  apply Finset.sum_congr rfl
  intro u hu
  exact gksl_exponential_trace_preserving hB L t (fun i j => X (i,u) (j,u))

omit [DecidableEq n] in
theorem gksl_exponential_amplification_cptp [Nonempty n] {m : Type*}
    [Fintype m] {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t)
    {X : Matrix (n × m) (n × m) ℂ} (hX : X.PosSemidef) :
    (matrixAmplification (gkslChannel B L t) X).PosSemidef ∧
      Matrix.trace (matrixAmplification (gkslChannel B L t) X) = Matrix.trace X :=
  ⟨gksl_exponential_amplification_posSemidef hB L ht hX,
    gksl_exponential_amplification_trace hB L t X⟩

end C113
