/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HierarchyAdjacencyModal
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The exact physical global bright line for any nonempty regular graph.
The separate rank-one term never erases other eigenvectors at the degree. -/

@[expose] public section
noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Set Polynomial
open scoped BigOperators NNReal

namespace C173.Hierarchy
open RootDensity (harmonicGraphMatrix)

variable {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]

/-- The matrix of the physical global bright projection. -/
def hierarchyBright (U : Type) [Fintype U] : Matrix U U ℝ :=
  fun _ _ ↦ (Fintype.card U : ℝ)⁻¹

/-- The physical dark projector removes one global line, not the whole
adjacency eigenspace at the common degree. -/
def hierarchyDark (U : Type) [Fintype U] [DecidableEq U] : Matrix U U ℝ :=
  1-hierarchyBright U

omit [Nonempty U] in
/-- The projected path coordinates are the literal state minus its
unweighted bright sum divided by the original site count. -/
theorem hierarchyDark_apply (x : U → ℝ) (i : U) :
    (hierarchyDark U *ᵥ x) i = x i-(∑ j, x j)/(Fintype.card U : ℝ) := by
  rw [hierarchyDark, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, hierarchyBright, ← Finset.mul_sum, div_eq_mul_inv]
  ring

omit [DecidableEq U] [Nonempty U] in
private theorem bright_transpose : (hierarchyBright U).transpose = hierarchyBright U := rfl

omit [Nonempty U] in
/-- The physical dark projector is symmetric. -/
theorem hierarchyDark_transpose : (hierarchyDark U).transpose = hierarchyDark U := by
  rw [hierarchyDark, Matrix.transpose_sub, Matrix.transpose_one, bright_transpose]

omit [DecidableEq U] in
private theorem bright_mul_self : hierarchyBright U * hierarchyBright U = hierarchyBright U := by
  classical
  ext i j
  have hN : (Fintype.card U : ℝ) ≠ 0 := by positivity
  simp only [Matrix.mul_apply, hierarchyBright, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

omit [Nonempty U] in
private theorem regular_degree_matrix (G : SimpleGraph U) [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.degMatrix ℝ = (d:ℝ) • (1 : Matrix U U ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [SimpleGraph.degMatrix, hd i]
  · simp [SimpleGraph.degMatrix, hij]

omit [DecidableEq U] [Nonempty U] in
/-- The global constant vector has the native adjacency eigenvalue d,
regardless of connectedness or multiplicity of d. -/
theorem regular_adjacency_mulVec_const (G : SimpleGraph U) [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) :
    (G.adjMatrix ℝ) *ᵥ (1 : U → ℝ) = (d:ℝ) • (1 : U → ℝ) := by
  classical
  have h := G.lapMatrix_mulVec_one_eq_zero ℝ
  rw [SimpleGraph.lapMatrix, regular_degree_matrix G hd, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
  exact h.symm

omit [DecidableEq U] [Nonempty U] in
private theorem adjacency_bright_right (G : SimpleGraph U) [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.adjMatrix ℝ * hierarchyBright U = (d:ℝ) • hierarchyBright U := by
  classical
  ext i j
  have hrow : (∑ k, (G.adjMatrix ℝ) i k) = d := by
    have h := congrFun (regular_adjacency_mulVec_const G hd) i
    simpa [Matrix.mulVec, dotProduct] using h
  simp only [Matrix.mul_apply, hierarchyBright, Matrix.smul_apply, smul_eq_mul,
    ← Finset.sum_mul, hrow]

omit [DecidableEq U] [Nonempty U] in
private theorem adjacency_bright_left (G : SimpleGraph U) [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) :
    hierarchyBright U * G.adjMatrix ℝ = (d:ℝ) • hierarchyBright U := by
  classical
  have h := congrArg Matrix.transpose (adjacency_bright_right G hd)
  simpa only [Matrix.transpose_mul, Matrix.transpose_smul, bright_transpose,
    (G.isSymm_adjMatrix (α := ℝ)).eq] using h

omit [Nonempty U] in
/-- The physical transformed leg may apply the global dark projector
before or after any natural power of the actual stiffness. -/
theorem dark_mul_stiffness_pow (G : SimpleGraph U) [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (α κ : ℝ) (a : ℕ) :
    hierarchyDark U * (harmonicGraphMatrix G α κ)^a =
      (harmonicGraphMatrix G α κ)^a * hierarchyDark U := by
  have h : Commute (hierarchyDark U) (harmonicGraphMatrix G α κ) := by
    change hierarchyDark U * harmonicGraphMatrix G α κ =
      harmonicGraphMatrix G α κ * hierarchyDark U
    have hb : hierarchyBright U * harmonicGraphMatrix G α κ =
        harmonicGraphMatrix G α κ * hierarchyBright U := by
      rw [regular_stiffness_eq_adjacency G hd]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        adjacency_bright_left G hd, adjacency_bright_right G hd]
    rw [hierarchyDark, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hb]
  exact (h.pow_right a).eq

omit [Nonempty U] in
private theorem aeval_bright_right (G : SimpleGraph U) [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (p : ℝ[X]) :
    Polynomial.aeval (G.adjMatrix ℝ) p * hierarchyBright U =
      p.eval (d:ℝ) • hierarchyBright U := by
  let A := G.adjMatrix ℝ
  let P := hierarchyBright U
  have hp (n : ℕ) : A^n * P = ((d:ℝ)^n) • P := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [pow_succ', mul_assoc, hn, Matrix.mul_smul,
        show A*P = (d:ℝ)•P from adjacency_bright_right G hd,
        smul_smul, pow_succ]
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul]
  change (∑ n ∈ Finset.range (p.natDegree+1), (p.coeff n • A^n)*P) = _
  simp_rw [Matrix.smul_mul, hp, smul_smul]
  rw [← Finset.sum_smul, Polynomial.eval_eq_sum_range]

omit [Nonempty U] in
private theorem aeval_bright_left (G : SimpleGraph U) [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (p : ℝ[X]) :
    hierarchyBright U * Polynomial.aeval (G.adjMatrix ℝ) p =
      p.eval (d:ℝ) • hierarchyBright U := by
  let A := G.adjMatrix ℝ
  let P := hierarchyBright U
  have hp (n : ℕ) : P * A^n = ((d:ℝ)^n) • P := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [pow_succ, ← mul_assoc, hn, Matrix.smul_mul,
        show P*A = (d:ℝ)•P from adjacency_bright_left G hd, smul_smul, pow_succ]
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  change (∑ n ∈ Finset.range (p.natDegree+1), P*(p.coeff n • A^n)) = _
  simp_rw [Matrix.mul_smul, hp, smul_smul]
  rw [← Finset.sum_smul, Polynomial.eval_eq_sum_range]

/-- Applying the two actual dark projections to any adjacency polynomial
subtracts exactly the single global bright component. -/
theorem dark_mul_polynomial_mul_dark (G : SimpleGraph U) [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (p : ℝ[X]) :
    hierarchyDark U * Polynomial.aeval (G.adjMatrix ℝ) p * (hierarchyDark U).transpose =
      Polynomial.aeval (G.adjMatrix ℝ) p - (p.eval (d:ℝ)) • hierarchyBright U := by
  rw [hierarchyDark_transpose, hierarchyDark, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, aeval_bright_right G hd,
    aeval_bright_left G hd, Matrix.smul_mul, bright_mul_self, sub_self, sub_zero]

/-- The regular degree is necessarily an actual adjacency spectral node.
Thus the same union interpolant already seats the bright correction. -/
theorem regular_degree_mem_spectrum (G : SimpleGraph U) [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) :
    (d:ℝ) ∈ spectrum ℝ (G.adjMatrix ℝ) := by
  rw [spectrum.mem_iff]
  intro hu
  have hi := Matrix.mulVec_injective_of_isUnit hu
  have hz : (algebraMap ℝ (Matrix U U ℝ) (d:ℝ) - G.adjMatrix ℝ) *ᵥ (1 : U → ℝ) =
      (algebraMap ℝ (Matrix U U ℝ) (d:ℝ) - G.adjMatrix ℝ) *ᵥ (0 : U → ℝ) := by
    rw [Matrix.mulVec_zero, Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, regular_adjacency_mulVec_const G hd, sub_self]
  have bad := hi hz
  obtain ⟨i⟩ := ‹Nonempty U›
  have h := congrFun bad i
  norm_num at h

end C173.Hierarchy
