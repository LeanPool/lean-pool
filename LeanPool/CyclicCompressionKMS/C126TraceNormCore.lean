/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126TypedCyclicActualReturn
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Trace

/-! Historical development note before the 2026-11-26 pinned build.

Focused source draft, UNCOMPILED. No kernel or canonical credit.
The only matrix norm defined here is the supplied sum of singular values.
Operator norms occur only on the dual witnesses. Zero singular values are
handled by inverse_zero, so no nonempty-basis assumption is introduced.
-/

@[expose] public section

noncomputable section
namespace C126TraceNormCore
open C126TypedCyclicDraft
open scoped BigOperators ComplexOrder InnerProductSpace

/-- The supplied actual sum-of-singular-values definition, unchanged. -/
def traceNorm {A : Type} [Fintype A] (x : Mat A) : ℝ := by
  classical
  exact (Matrix.toEuclideanLin x).singularValues.sum (fun _ s => s)

section Spectral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- The source spectral basis of the positive map T†T. -/
def rightBasis (T : E →ₗ[ℂ] E) :
    OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E :=
  T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

/-- The actual singular values, indexed only through the domain dimension. -/
def singular (T : E →ₗ[ℂ] E) (i : Fin (Module.finrank ℂ E)) : ℝ :=
  T.singularValues i

/-- The same singular-value sum on an arbitrary finite complex Hilbert space. -/
def linearTraceNorm (T : E →ₗ[ℂ] E) : ℝ :=
  T.singularValues.sum (fun _ s => s)

/-- No trace norm hypothesis: this is a finite support conversion. -/
theorem linearTraceNorm_eq_sum (T : E →ₗ[ℂ] E) :
    linearTraceNorm T = ∑ i : Fin (Module.finrank ℂ E), singular T i := by
  classical
  unfold linearTraceNorm singular
  have hsupport : T.singularValues.support ⊆ Finset.range (Module.finrank ℂ E) := by
    intro i hi
    rw [Finset.mem_range]
    by_contra! hle
    exact (Finsupp.mem_support_iff.mp hi) (T.singularValues_of_finrank_le hle)
  rw [Finsupp.sum_of_support_subset _ hsupport _ (by simp), Fin.sum_univ_eq_sum_range]

/-- Exact Gram identity from the installed spectral theorem and adjoint API. -/
theorem image_gram (T : E →ₗ[ℂ] E)
    (i j : Fin (Module.finrank ℂ E)) :
    inner ℂ (T (rightBasis T i)) (T (rightBasis T j)) =
      ((singular T j ^ 2 : ℝ) : ℂ) * (if i = j then 1 else 0) := by
  classical
  rw [← LinearMap.adjoint_inner_right T]
  change inner ℂ (rightBasis T i)
    ((T.adjoint ∘ₗ T) (rightBasis T j)) = _
  rw [show (T.adjoint ∘ₗ T) (rightBasis T j) =
      ((T.isSymmetric_adjoint_comp_self.eigenvalues rfl j : ℝ) : ℂ) •
        rightBasis T j from
      T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl j]
  rw [inner_smul_right, ← T.sq_singularValues_fin rfl j]
  rw [OrthonormalBasis.inner_eq_ite]
  rfl

/-- The spectral images have the genuine singular-value lengths. -/
theorem norm_image (T : E →ₗ[ℂ] E) (i : Fin (Module.finrank ℂ E)) :
    ‖T (rightBasis T i)‖ = singular T i := by
  apply (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg i)).mp
  rw [@norm_sq_eq_re_inner ℂ, image_gram]
  simp only [ite_true, mul_one]
  change singular T i ^ 2 = T.singularValues i ^ 2
  rfl

/-- Normalized image; a zero singular value gives the zero vector. -/
def leftVector (T : E →ₗ[ℂ] E) (i : Fin (Module.finrank ℂ E)) : E :=
  ((singular T i : ℂ)⁻¹) • T (rightBasis T i)

/-- The normalized images form a partial orthonormal family, without an
arbitrary completion on the kernel. -/
theorem leftVector_gram (T : E →ₗ[ℂ] E)
    (i j : Fin (Module.finrank ℂ E)) :
    inner ℂ (leftVector T i) (leftVector T j) =
      if i = j then (if singular T i = 0 then 0 else 1) else 0 := by
  classical
  rw [leftVector, leftVector, inner_smul_left, inner_smul_right, image_gram]
  by_cases hij : i = j
  · subst j
    by_cases hs : singular T i = 0
    · simp [hs]
    · have hsC : (singular T i : ℂ) ≠ 0 := by exact_mod_cast hs
      simp only [ite_true, hs, ite_false, mul_one, map_inv₀,
        Complex.conj_ofReal, Complex.ofReal_pow]
      field_simp
  · simp [hij]

/-- The concrete partial polar factor assembled from the spectral basis. -/
def polarLinear (T : E →ₗ[ℂ] E) : E →ₗ[ℂ] E where
  toFun x := ∑ i, (rightBasis T).repr x i • leftVector T i
  map_add' x y := by
    simp [map_add, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z x := by
    simp [map_smul, PiLp.smul_apply, smul_smul, Finset.smul_sum]

/-- Squared norm of that partial polar factor; zero directions are omitted. -/
theorem polarLinear_norm_sq (T : E →ₗ[ℂ] E) (x : E) :
    ‖polarLinear T x‖ ^ 2 =
      ∑ i : Fin (Module.finrank ℂ E),
        if singular T i = 0 then 0 else ‖(rightBasis T).repr x i‖ ^ 2 := by
  classical
  rw [@norm_sq_eq_re_inner ℂ]
  change (inner ℂ
    (∑ i, (rightBasis T).repr x i • leftVector T i)
    (∑ i, (rightBasis T).repr x i • leftVector T i)).re = _
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    leftVector_gram, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  change Complex.reAddGroupHom (∑ i, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : singular T i = 0
  · simp [hs]
  · simp only [hs, ite_false, mul_one]
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self]
    change Complex.normSq (((rightBasis T).repr x) i) = _
    exact Complex.normSq_eq_norm_sq _

/-- The polar factor is a contraction in the ordinary Hilbert norm. -/
theorem polarLinear_contracts (T : E →ₗ[ℂ] E) (x : E) :
    ‖polarLinear T x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [polarLinear_norm_sq]
  calc
    (∑ i : Fin (Module.finrank ℂ E),
        if singular T i = 0 then 0 else ‖(rightBasis T).repr x i‖ ^ 2) ≤
        ∑ i : Fin (Module.finrank ℂ E), ‖(rightBasis T).repr x i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    _ = ‖x‖ ^ 2 := by
      simp_rw [OrthonormalBasis.repr_apply_apply]
      exact (rightBasis T).sum_sq_norm_inner_right x

/-- A continuous operator with the same explicit polar factor. -/
def polar (T : E →ₗ[ℂ] E) : E →L[ℂ] E :=
  (polarLinear T).mkContinuous 1 (fun x => by
    simpa only [one_mul] using polarLinear_contracts T x)

/-- The ordinary Euclidean operator norm of the dual witness is at most one. -/
theorem norm_polar_le (T : E →ₗ[ℂ] E) : ‖polar T‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa [polar] using polarLinear_contracts T x

/-- The polar factor sends each right spectral basis vector to its normalized image. -/
theorem polar_basis (T : E →ₗ[ℂ] E) (i : Fin (Module.finrank ℂ E)) :
    polar T (rightBasis T i) = leftVector T i := by
  classical
  simp [polar, polarLinear, OrthonormalBasis.repr_self,
    PiLp.single_apply]

/-- Complex trace pairing, before taking its real part. -/
def complexPair (B : E →L[ℂ] E) (T : E →ₗ[ℂ] E) : ℂ :=
  LinearMap.trace ℂ E (B.toLinearMap.adjoint ∘ₗ T)

/-- Exact basis expansion of the actual adjoint trace pairing. -/
theorem complexPair_eq_sum (B : E →L[ℂ] E) (T : E →ₗ[ℂ] E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) :
    complexPair B T = ∑ i, inner ℂ (B (b i)) (T (b i)) := by
  classical
  rw [complexPair, LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, LinearMap.comp_apply,
    LinearMap.adjoint_inner_right, ContinuousLinearMap.coe_coe]

/-- Upper dual estimate from actual singular-value lengths and Cauchy–Schwarz. -/
theorem norm_complexPair_le (B : E →L[ℂ] E) (hB : ‖B‖ ≤ 1)
    (T : E →ₗ[ℂ] E) : ‖complexPair B T‖ ≤ linearTraceNorm T := by
  rw [complexPair_eq_sum B T (rightBasis T), linearTraceNorm_eq_sum]
  calc
    ‖∑ i, inner ℂ (B (rightBasis T i)) (T (rightBasis T i))‖ ≤
      ∑ i, ‖inner ℂ (B (rightBasis T i)) (T (rightBasis T i))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, singular T i := by
      apply Finset.sum_le_sum
      intro i _
      calc
        ‖inner ℂ (B (rightBasis T i)) (T (rightBasis T i))‖ ≤
          ‖B (rightBasis T i)‖ * ‖T (rightBasis T i)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * singular T i := by
          rw [norm_image]
          exact mul_le_mul_of_nonneg_right
            (by simpa using B.le_of_opNorm_le hB (rightBasis T i))
            (T.singularValues_nonneg i)
        _ = singular T i := one_mul _

/-- The explicitly constructed polar contraction attains the real singular-value sum. -/
theorem complexPair_polar (T : E →ₗ[ℂ] E) :
    complexPair (polar T) T = (linearTraceNorm T : ℂ) := by
  classical
  rw [complexPair_eq_sum _ _ (rightBasis T), linearTraceNorm_eq_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [polar_basis, leftVector, inner_smul_left, image_gram]
  by_cases hs : singular T i = 0
  · simp [hs]
  · have hsC : (singular T i : ℂ) ≠ 0 := by exact_mod_cast hs
    simp only [ite_true, mul_one, map_inv₀, Complex.conj_ofReal,
      Complex.ofReal_pow]
    field_simp

/-- Genuine trace/operator duality, with both a bound and attained witness. -/
theorem linearTraceNorm_duality (T : E →ₗ[ℂ] E) :
    (∀ B : E →L[ℂ] E, ‖B‖ ≤ 1 → (complexPair B T).re ≤ linearTraceNorm T) ∧
    ∃ B : E →L[ℂ] E, ‖B‖ ≤ 1 ∧ (complexPair B T).re = linearTraceNorm T := by
  constructor
  · intro B hB
    exact (Complex.re_le_norm _).trans (norm_complexPair_le B hB T)
  · refine ⟨polar T, norm_polar_le T, ?_⟩
    rw [complexPair_polar, Complex.ofReal_re]

end Spectral

/-- The actual real adjoint trace pairing with a Euclidean operator. -/
def dualPair {A : Type} [Fintype A]
    (B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) (X : Mat A) : ℝ := by
  classical
  exact (complexPair B (Matrix.toEuclideanLin X)).re

/-- The chosen operator pairing is exactly the source's matrix adjoint trace.
This is a coordinate conversion, not an additional duality assumption. -/
theorem dualPair_matrix {A : Type} [Fintype A] (B X : Mat A) :
    dualPair (by
      classical
      exact (Matrix.toEuclideanLin B).toContinuousLinearMap) X =
      (tr (Matrix.conjTranspose (Matrix.of B) * Matrix.of X)).re := by
  classical
  change (LinearMap.trace ℂ (EuclideanSpace ℂ A)
    ((Matrix.toEuclideanLin (Matrix.of B)).adjoint ∘ₗ
      Matrix.toEuclideanLin (Matrix.of X))).re = _
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← Matrix.toLpLin_mul_same (p := 2) (Matrix.conjTranspose (Matrix.of B)) (Matrix.of X)]
  change (LinearMap.trace ℂ (EuclideanSpace ℂ A)
    (Matrix.toEuclideanLin (Matrix.conjTranspose (Matrix.of B) * Matrix.of X))).re =
    (Matrix.trace (Matrix.conjTranspose (Matrix.of B) * Matrix.of X)).re
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]

/-- Every Euclidean operator contraction bounds the genuine trace norm. -/
theorem dualPair_le_traceNorm {A : Type} [Fintype A] (X : Mat A)
    (B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) (hB : ‖B‖ ≤ 1) :
    dualPair B X ≤ traceNorm X := by
  classical
  exact (linearTraceNorm_duality (Matrix.toEuclideanLin X)).1 B hB

/-- An attained dual witness; also valid for an empty finite basis. -/
theorem exists_dualPair_eq_traceNorm {A : Type} [Fintype A] (X : Mat A) :
    ∃ B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A,
      ‖B‖ ≤ 1 ∧ dualPair B X = traceNorm X := by
  classical
  exact (linearTraceNorm_duality (Matrix.toEuclideanLin X)).2

@[simp] theorem dualPair_add {A : Type} [Fintype A]
    (B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) (X Y : Mat A) :
    dualPair B (X + Y) = dualPair B X + dualPair B Y := by
  classical
  change (complexPair B (Matrix.toEuclideanLin (Matrix.of X + Matrix.of Y))).re =
    (complexPair B (Matrix.toEuclideanLin (Matrix.of X))).re +
      (complexPair B (Matrix.toEuclideanLin (Matrix.of Y))).re
  rw [(Matrix.toEuclideanLin : Matrix A A ℂ ≃ₗ[ℂ] _).map_add]
  simp [complexPair, LinearMap.comp_add]

@[simp] theorem dualPair_neg {A : Type} [Fintype A]
    (B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) (X : Mat A) :
    dualPair B (-X) = -dualPair B X := by
  classical
  change (complexPair B (Matrix.toEuclideanLin (-Matrix.of X))).re =
    -(complexPair B (Matrix.toEuclideanLin (Matrix.of X))).re
  have hneg : Matrix.toEuclideanLin (-Matrix.of X) =
      -Matrix.toEuclideanLin (Matrix.of X) :=
    (Matrix.toEuclideanLin : Matrix A A ℂ ≃ₗ[ℂ] _).map_neg (Matrix.of X)
  rw [hneg]
  simp [complexPair, LinearMap.comp_neg]

@[simp] theorem dualPair_real_smul {A : Type} [Fintype A]
    (B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) (r : ℝ) (X : Mat A) :
    dualPair B (r • X) = r * dualPair B X := by
  classical
  change (complexPair B (Matrix.toEuclideanLin ((r : ℂ) • Matrix.of X))).re =
    r * (complexPair B (Matrix.toEuclideanLin (Matrix.of X))).re
  rw [(Matrix.toEuclideanLin : Matrix A A ℂ ≃ₗ[ℂ] _).map_smul]
  simp [complexPair, LinearMap.comp_smul, Complex.mul_re]

@[simp] theorem dualPair_neg_left {A : Type} [Fintype A]
    (B : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) (X : Mat A) :
    dualPair (-B) X = -dualPair B X := by
  classical
  simp [dualPair, complexPair, map_neg, LinearMap.neg_comp]

@[simp] theorem traceNorm_zero {A : Type} [Fintype A] :
    traceNorm (0 : Mat A) = 0 := by
  classical
  change ((Matrix.toEuclideanLin (0 : Matrix A A ℂ)).singularValues.sum (fun _ s => s)) = 0
  rw [(Matrix.toEuclideanLin : Matrix A A ℂ ≃ₗ[ℂ] _).map_zero]
  simp

/-- Nonnegativity for precisely the supplied singular-value sum. -/
theorem traceNorm_nonneg {A : Type} [Fintype A] (X : Mat A) :
    0 ≤ traceNorm X := by
  classical
  unfold traceNorm
  exact Finset.sum_nonneg (fun i _ => (Matrix.toEuclideanLin X).singularValues_nonneg i)

/-- Triangle inequality derived from an attained contraction for X+Y. -/
theorem traceNorm_add_le {A : Type} [Fintype A] (X Y : Mat A) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨B, hB, heq⟩ := exists_dualPair_eq_traceNorm (X + Y)
  rw [← heq, dualPair_add]
  exact add_le_add (dualPair_le_traceNorm X B hB) (dualPair_le_traceNorm Y B hB)

/-- Negation invariance derived from duality, without a new singular-value premise. -/
@[simp] theorem traceNorm_neg {A : Type} [Fintype A] (X : Mat A) :
    traceNorm (-X) = traceNorm X := by
  have h (Y : Mat A) : traceNorm (-Y) ≤ traceNorm Y := by
    obtain ⟨B, hB, heq⟩ := exists_dualPair_eq_traceNorm (-Y)
    calc
      traceNorm (-Y) = dualPair (-B) Y := by rw [← heq]; simp
      _ ≤ traceNorm Y := dualPair_le_traceNorm Y (-B) (by simpa using hB)
  exact le_antisymm (h X) (by simpa using h (-X))

/-- Nonnegative-real homogeneity derived from both attained dual witnesses. -/
theorem traceNorm_real_smul {A : Type} [Fintype A] (r : ℝ) (hr : 0 ≤ r)
    (X : Mat A) : traceNorm ((r : ℂ) • X) = r * traceNorm X := by
  apply le_antisymm
  · obtain ⟨B, hB, heq⟩ := exists_dualPair_eq_traceNorm ((r : ℂ) • X)
    rw [← heq, Complex.coe_smul, dualPair_real_smul]
    exact mul_le_mul_of_nonneg_left (dualPair_le_traceNorm X B hB) hr
  · obtain ⟨B, hB, heq⟩ := exists_dualPair_eq_traceNorm X
    calc
      r * traceNorm X = dualPair B ((r : ℂ) • X) := by
        rw [Complex.coe_smul, dualPair_real_smul, heq]
      _ ≤ traceNorm ((r : ℂ) • X) := dualPair_le_traceNorm _ B hB

end C126TraceNormCore

/- Ordinary rooted dependency audits: required for EVERY owned declaration. -/
