/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.DRE43TraceAlgebra
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! The finite complex trace-compression bound for arbitrary orthogonal projections. -/

@[expose] public section

open scoped BigOperators MatrixOrder ComplexOrder
open Matrix

namespace C149.DRE43TraceCompression

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real quadratic expectation of a complex matrix. -/
def expectation (v : n → ℂ) : Matrix n n ℂ →ₗ[ℝ] ℝ where
  toFun A := (star v ⬝ᵥ (A *ᵥ v)).re
  map_add' A B := by simp [add_mulVec, dotProduct_add]
  map_smul' r A := by simp [smul_mulVec, dotProduct_smul]

omit [DecidableEq n] in
lemma expectation_nonneg (v : n → ℂ) (A : Matrix n n ℂ) (hA : 0 ≤ A) :
    0 ≤ expectation v A :=
  (Complex.nonneg_iff.mp (hA.posSemidef.dotProduct_mulVec_nonneg v)).1

lemma expectation_one (v : EuclideanSpace ℂ n) (hv : ‖v‖ = 1) :
    expectation (⇑v) (1 : Matrix n n ℂ) = 1 := by
  change (star (⇑v) ⬝ᵥ ((1 : Matrix n n ℂ) *ᵥ ⇑v)).re = 1
  rw [one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  simp [inner_self_eq_norm_sq_to_K, hv]

/-- The exact compression-vector moment estimate, with no restriction on dimension
or on the complex unit vector. -/
theorem unit_vector_loss (T D : Matrix n n ℂ) (v : EuclideanSpace ℂ n)
    (m M d0 : ℝ) (hv : ‖v‖ = 1) (hm : 0 < m) (hd0 : 0 ≤ d0)
    (hTD : Commute T D)
    (hlo : 0 ≤ T - m • (1 : Matrix n n ℂ))
    (hhi : 0 ≤ M • (1 : Matrix n n ℂ) - T)
    (hD : 0 ≤ D) (hDhi : 0 ≤ d0 • (1 : Matrix n n ℂ) - D) :
    -(C149.DRE43TraceScalar.chi (M / m) * d0 * expectation (⇑v) T) ≤
      2 * expectation (⇑v) (T * D) - expectation (⇑v) T * expectation (⇑v) D :=
  C149.DRE43TraceAlgebra.positive_functional_loss T D (expectation (⇑v)) m M d0
    (expectation_nonneg (⇑v)) (expectation_one v hv) hm hd0 hTD hlo hhi hD hDhi

omit [DecidableEq n] in
lemma hermitian_move (A : Matrix n n ℂ) (hA : A.IsHermitian) (v w : n → ℂ) :
    star (A *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (A *ᵥ w) := by
  rw [star_mulVec, hA.eq, ← dotProduct_mulVec]

omit [DecidableEq n] in
/-- An eigenvector of RTR with nonzero eigenvalue is in the range of R. -/
lemma compression_eigenvector_fixed (R T : Matrix n n ℂ) (v : n → ℂ) (μ : ℝ)
    (hRR : R * R = R) (hμ : μ ≠ 0)
    (hev : (R * T * R) *ᵥ v = μ • v) : R *ᵥ v = v := by
  have h := congrArg (fun w => R *ᵥ w) hev
  have hRRT : R * (R * T * R) = R * T * R := by
    simp only [← Matrix.mul_assoc, hRR]
  rw [mulVec_smul, mulVec_mulVec, hRRT, hev] at h
  exact (smul_right_injective (n → ℂ) hμ) h.symm

/-- Positivity of T excludes additional kernel vectors on the range of R. -/
lemma compression_zero_eigenvector (R T : Matrix n n ℂ) (v : n → ℂ) (m : ℝ)
    (hR : R.IsHermitian) (hm : 0 < m)
    (hlo : 0 ≤ T - m • (1 : Matrix n n ℂ))
    (hev : (R * T * R) *ᵥ v = 0) : R *ᵥ v = 0 := by
  let u := R *ᵥ v
  have hq : star u ⬝ᵥ (T *ᵥ u) = 0 := by
    change star (R *ᵥ v) ⬝ᵥ (T *ᵥ (R *ᵥ v)) = 0
    rw [hermitian_move R hR, mulVec_mulVec, mulVec_mulVec, hev, dotProduct_zero]
  have hn := Complex.nonneg_iff.mp (dotProduct_star_self_nonneg u)
  have hp := expectation_nonneg u _ hlo
  change 0 ≤ (star u ⬝ᵥ ((T - m • (1 : Matrix n n ℂ)) *ᵥ u)).re at hp
  simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    hq, Complex.sub_re, Complex.zero_re, Complex.smul_re, smul_eq_mul] at hp
  have hz : (star u ⬝ᵥ u).re = 0 := by nlinarith [hn.1]
  apply dotProduct_star_self_eq_zero.mp
  apply Complex.ext
  · exact hz
  · exact hn.2.symm

omit [DecidableEq n] in
lemma retrace_eq_sum_expectation (A : Matrix n n ℂ)
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    A.trace.re = ∑ j, expectation (⇑(b j)) A := by
  classical
  have ht : LinearMap.trace ℂ (EuclideanSpace ℂ n) A.toEuclideanLin = A.trace := by
    rw [toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
  have h := congrArg Complex.re (LinearMap.trace_eq_sum_inner A.toEuclideanLin b)
  rw [ht] at h
  rw [Complex.re_sum] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  change (inner ℂ (b j) (A.toEuclideanLin (b j))).re =
    (star (⇑(b j)) ⬝ᵥ (A *ᵥ ⇑(b j))).re
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

omit [DecidableEq n] in
lemma expectation_left_fixed (R A : Matrix n n ℂ) (v : n → ℂ)
    (hR : R.IsHermitian) (hv : R *ᵥ v = v) :
    expectation v (R * A) = expectation v A := by
  change (star v ⬝ᵥ ((R * A) *ᵥ v)).re = (star v ⬝ᵥ (A *ᵥ v)).re
  rw [← mulVec_mulVec, ← hermitian_move R hR, hv]

omit [DecidableEq n] in
lemma expectation_left_zero (R A : Matrix n n ℂ) (v : n → ℂ)
    (hR : R.IsHermitian) (hv : R *ᵥ v = 0) : expectation v (R * A) = 0 := by
  change (star v ⬝ᵥ ((R * A) *ᵥ v)).re = 0
  rw [← mulVec_mulVec, ← hermitian_move R hR, hv]
  simp

omit [DecidableEq n] in
lemma expectation_right_fixed (A R : Matrix n n ℂ) (v : n → ℂ)
    (hv : R *ᵥ v = v) : expectation v (A * R) = expectation v A := by
  change (star v ⬝ᵥ ((A * R) *ᵥ v)).re = (star v ⬝ᵥ (A *ᵥ v)).re
  rw [← mulVec_mulVec, hv]

omit [DecidableEq n] in
lemma expectation_eigen_product (A B : Matrix n n ℂ) (v : n → ℂ) (μ : ℝ)
    (hA : A.IsHermitian) (hev : A *ᵥ v = μ • v) :
    expectation v (A * B) = μ * expectation v B := by
  change (star v ⬝ᵥ ((A * B) *ᵥ v)).re = μ * (star v ⬝ᵥ (B *ᵥ v)).re
  rw [← mulVec_mulVec, ← hermitian_move A hA, hev]
  simp [star_smul, smul_dotProduct]

/-- A single eigenvector's contribution to the full arbitrary-projection trace bound. -/
lemma compression_eigen_summand (T D R : Matrix n n ℂ) (v : EuclideanSpace ℂ n)
    (m M d0 μ : ℝ) (hv : ‖v‖ = 1) (hm : 0 < m) (hd0 : 0 ≤ d0)
    (hTD : Commute T D) (hR : R.IsHermitian) (hRR : R * R = R)
    (hA : (R * T * R).IsHermitian)
    (hlo : 0 ≤ T - m • (1 : Matrix n n ℂ))
    (hhi : 0 ≤ M • (1 : Matrix n n ℂ) - T)
    (hD : 0 ≤ D) (hDhi : 0 ≤ d0 • (1 : Matrix n n ℂ) - D)
    (hev : (R * T * R) *ᵥ ⇑v = μ • ⇑v) :
    -(C149.DRE43TraceScalar.chi (M / m) * d0 * expectation (⇑v) (R * T)) ≤
      2 * expectation (⇑v) (R * T * D) - expectation (⇑v) (R * T * R * D) := by
  by_cases hμ : μ = 0
  · have hRv : R *ᵥ ⇑v = 0 :=
      compression_zero_eigenvector R T (⇑v) m hR hm hlo (by simpa [hμ] using hev)
    simp only [Matrix.mul_assoc, expectation_left_zero R _ (⇑v) hR hRv, mul_zero, neg_zero,
      sub_self, le_refl]
  · have hRv := compression_eigenvector_fixed R T (⇑v) μ hRR hμ hev
    have hφμ := expectation_eigen_product (R * T * R) 1 (⇑v) μ hA hev
    rw [mul_one, expectation_one v hv, mul_one] at hφμ
    have hφT : expectation (⇑v) T = μ := by
      rw [Matrix.mul_assoc, expectation_left_fixed R (T * R) (⇑v) hR hRv,
        expectation_right_fixed T R (⇑v) hRv] at hφμ
      exact hφμ
    have hprod := expectation_eigen_product (R * T * R) D (⇑v) μ hA hev
    rw [expectation_left_fixed R T (⇑v) hR hRv,
      show R * T * D = R * (T * D) from Matrix.mul_assoc ..,
      expectation_left_fixed R (T * D) (⇑v) hR hRv, hprod]
    have h := unit_vector_loss T D v m M d0 hv hm hd0 hTD hlo hhi hD hDhi
    simpa [hφT] using h

/-- Full finite complex Hermitian trace-compression estimate, with d0 >= 0
spelled out. The following theorem removes that redundant assumption. -/
theorem trace_compression_bound_of_nonneg (T D P : Matrix n n ℂ) (m M d0 : ℝ)
    (hT : T.IsHermitian) (_hDherm : D.IsHermitian) (hTD : Commute T D)
    (hP : P.IsHermitian) (hPP : P * P = P)
    (hm : 0 < m) (hd0 : 0 ≤ d0)
    (hlo : m • (1 : Matrix n n ℂ) ≤ T)
    (hhi : T ≤ M • (1 : Matrix n n ℂ))
    (hD : 0 ≤ D) (hDhi : D ≤ d0 • (1 : Matrix n n ℂ)) :
    -(C149.DRE43TraceScalar.chi (M / m) * d0 * (T * (1 - P)).trace.re) ≤
      (T * D).trace.re - (T * P * D * P).trace.re := by
  let R := (1 : Matrix n n ℂ) - P
  have hR : R.IsHermitian := Matrix.isHermitian_one.sub hP
  have hRR : R * R = R := by
    dsimp [R]
    simp only [mul_sub, sub_mul, mul_one, one_mul, hPP]
    abel
  have hA : (R * T * R).IsHermitian := by
    simpa only [hR.eq] using Matrix.isHermitian_mul_mul_conjTranspose R hT
  let b := hA.eigenvectorBasis
  have hs (j : n) := compression_eigen_summand T D R (b j) m M d0 (hA.eigenvalues j)
    (b.orthonormal.norm_eq_one j) hm hd0 hTD hR hRR hA
    (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi) hD (sub_nonneg.mpr hDhi)
    (hA.mulVec_eigenvectorBasis j)
  have hraw : -(C149.DRE43TraceScalar.chi (M / m) * d0 * (R * T).trace.re) ≤
      2 * (R * T * D).trace.re - (R * T * R * D).trace.re := by
    calc
      -(C149.DRE43TraceScalar.chi (M / m) * d0 * (R * T).trace.re) =
          ∑ j, -(C149.DRE43TraceScalar.chi (M / m) * d0 * expectation (⇑(b j)) (R * T)) := by
        rw [retrace_eq_sum_expectation (R * T) b, Finset.mul_sum, Finset.sum_neg_distrib]
      _ ≤ ∑ j, (2 * expectation (⇑(b j)) (R * T * D) -
          expectation (⇑(b j)) (R * T * R * D)) :=
        Finset.sum_le_sum fun j _ => hs j
      _ = 2 * (R * T * D).trace.re - (R * T * R * D).trace.re := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← retrace_eq_sum_expectation (R * T * D) b,
          ← retrace_eq_sum_expectation (R * T * R * D) b]
  have hc0 : (R * T).trace = (T * R).trace := Matrix.trace_mul_comm R T
  have hc1 : (R * T * D).trace = (T * D * R).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hc2 : (R * T * R * D).trace = (T * R * D * R).trace := by
    rw [Matrix.mul_assoc R T R, Matrix.mul_assoc R (T * R) D, Matrix.trace_mul_comm]
  rw [hc0, hc1, hc2] at hraw
  have hid := congrArg Complex.re (C149.DRE43TraceAlgebra.trace_complement_identity T D P hTD)
  norm_num [Complex.sub_re, Complex.mul_re] at hid
  change (T * D).trace.re - (T * P * D * P).trace.re =
    2 * (T * D * R).trace.re - (T * R * D * R).trace.re at hid
  change -(C149.DRE43TraceScalar.chi (M / m) * d0 * (T * R).trace.re) ≤ _
  linarith

/-- Native DRE43 Lemma 43.2, at arbitrary finite complex dimension and arbitrary
orthogonal projection P. MatrixOrder is the Hermitian positive-semidefinite order.
Real parts explicitly represent the real-valued traces in the source inequality. -/
theorem lemma43_2_commuting_trace_compression (T D P : Matrix n n ℂ) (m M d0 : ℝ)
    (hT : T.IsHermitian) (hDherm : D.IsHermitian) (hTD : Commute T D)
    (hP : P.IsHermitian) (hPP : P * P = P) (hm : 0 < m)
    (hlo : m • (1 : Matrix n n ℂ) ≤ T)
    (hhi : T ≤ M • (1 : Matrix n n ℂ))
    (hD : 0 ≤ D) (hDhi : D ≤ d0 • (1 : Matrix n n ℂ)) :
    -(C149.DRE43TraceScalar.chi (M / m) * d0 * (T * (1 - P)).trace.re) ≤
      (T * D).trace.re - (T * P * D * P).trace.re := by
  cases isEmpty_or_nonempty n with
  | inl hn =>
      let _ := hn
      simp [Matrix.trace]
  | inr hn =>
      let _ := hn
      let i : n := Classical.arbitrary n
      have hd0I : 0 ≤ d0 • (1 : Matrix n n ℂ) := hD.trans hDhi
      have hdiag := hd0I.posSemidef.diag_nonneg (i := i)
      have hd0 : 0 ≤ d0 := by
        simpa using (Complex.nonneg_iff.mp hdiag).1
      exact trace_compression_bound_of_nonneg T D P m M d0 hT hDherm hTD hP hPP hm hd0
        hlo hhi hD hDhi







end C149.DRE43TraceCompression
