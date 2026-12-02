/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Optimization.HermitianMatrixCone
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Order.ConeDualRatios
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Real.BirkhoffProjectiveDistance
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.TraceNorm.ProjectiveTraceBound

/-!
# Hilbert projective distance bounds trace distance

The cone of Hermitian positive-semidefinite matrices has the Löwner order
comparisons used in the matrix trace sandwich estimate. Wolf Proposition 8.3
(Equations (8.70)–(8.71)) bounds the half trace distance between density
matrices first by the reciprocal-ratio difference
\((1 + \inf(B/A))^{-1} - (1 + \sup(B/A))^{-1}\) (including the boundary case
where the upper ratio is infinite) and then by the Birkhoff contraction factor
\(\tanh(D(A, B)/4)\). Combining this with \(\tanh(x) \le x\) yields the linear
trace-norm estimate \(\lVert A - B \rVert_1 \le D(A, B)/2\) of Wolf
Equation (8.75).
-/

@[expose] public section

open scoped MatrixOrder ComplexOrder ENNReal

namespace SemidefiniteProgram.HermitianMatrix

variable {n : Type*} [Fintype n]

/-- The matrix representation is injective on the Hermitian real space. -/
theorem toMatrix_injective : Function.Injective (toMatrix n) :=
  fun _ _ h ↦ Subtype.ext ((matrixRealLinearEquiv n).injective h)

/-- A lower-scale residual belongs to the positive cone exactly when the
corresponding Löwner comparison holds. -/
theorem sub_smul_mem_psdCone_iff (A B : HermitianMatrix n) (r : ℝ) :
    A - r • B ∈ psdCone n ↔ r • toMatrix n B ≤ toMatrix n A := by
  rw [mem_psdCone_iff, toMatrix_sub, toMatrix_smul, Matrix.le_iff]
  rfl

/-- The positive-semidefinite cone contains no opposite nonzero rays. -/
theorem psdCone_salient : ((psdCone n : ProperCone ℝ (HermitianMatrix n)) :
    ConvexCone ℝ (HermitianMatrix n)).Salient := by
  intro A hA hA₀ hneg
  have h₁ : 0 ≤ toMatrix n A := Matrix.nonneg_iff_posSemidef.mpr hA
  have h₂ : 0 ≤ -(toMatrix n A) := by
    have h : 0 ≤ toMatrix n (-A) := Matrix.nonneg_iff_posSemidef.mpr hneg
    rw [← zero_sub A, toMatrix_sub, toMatrix_zero, zero_sub] at h
    exact h
  have hz := le_antisymm (neg_nonneg.mp h₂) h₁
  apply hA₀
  apply toMatrix_injective
  simpa only [toMatrix_zero] using hz

/-- Trace-one Hermitian matrices represent nonzero vectors of the cone's
ambient real vector space. -/
theorem ne_zero_of_toMatrix_trace_eq_one {A : HermitianMatrix n}
    (hA : (toMatrix n A).trace = 1) : A ≠ 0 := by
  intro h
  rw [h, toMatrix_zero, Matrix.trace_zero] at hA
  exact zero_ne_one hA

private lemma inv_one_add_upperRatio_toReal {A B : HermitianMatrix n}
    (hA : A ∈ psdCone n) (hB : B ∈ psdCone n) (hB₀ : B ≠ 0)
    (hAB : 0 < (psdCone n).lowerRatio A B) :
    ((1 + (psdCone n).upperRatio B A)⁻¹).toReal = (1 + ((psdCone n).lowerRatio A B)⁻¹)⁻¹ := by
  have hup := ProperCone.upperRatio_eq_inv_lowerRatio (C := psdCone n)
    (psdCone_salient (n := n)) hB hA hB₀
  have hM : 0 < ((psdCone n).lowerRatio A B)⁻¹ := inv_pos.mpr hAB
  rw [hup, ← ENNReal.ofReal_inv_of_pos hAB, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one hM.le, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

/-- Wolf Proposition 8.3, Equation (8.70): the half trace distance between
density matrices is bounded by
\((1 + \inf(B/A))^{-1} - (1 + \sup(B/A))^{-1}\), with the second term
vanishing when the extended upper ratio is infinite. -/
theorem traceDistance_le_reciprocal_sub_upperRatio [DecidableEq n] {A B : HermitianMatrix n}
    (hA : A ∈ psdCone n) (hB : B ∈ psdCone n)
    (htA : (toMatrix n A).trace = 1) (htB : (toMatrix n B).trace = 1) :
    Matrix.traceDistance (toMatrix n A) (toMatrix n B) ≤
      (1 + (psdCone n).lowerRatio B A)⁻¹ -
        ((1 + (psdCone n).upperRatio B A)⁻¹).toReal := by
  let C := psdCone n
  have hA₀ := ne_zero_of_toMatrix_trace_eq_one htA
  have hB₀ := ne_zero_of_toMatrix_trace_eq_one htB
  have hsal := psdCone_salient (n := n)
  obtain ⟨hm₀, hloC⟩ := ProperCone.lowerRatio_mem_of_salient (C := C) hsal hB hA hA₀
  let m := C.lowerRatio B A
  have hlo : m • toMatrix n A ≤ toMatrix n B := (sub_smul_mem_psdCone_iff B A m).1 hloC
  change _ ≤ (1 + m)⁻¹ - ((1 + C.upperRatio B A)⁻¹).toReal
  by_cases hTop : C.upperRatio B A = ⊤
  · simp only [hTop, add_top, ENNReal.inv_top, ENNReal.toReal_zero, sub_zero]
    have htr := (RCLike.nonneg_iff.mp (Matrix.le_iff.mp hlo).trace_nonneg).1
    change 0 ≤ (toMatrix n B - m • toMatrix n A).trace.re at htr
    simp only [Matrix.trace_sub, Matrix.trace_smul, htA, htB, Complex.sub_re, Complex.one_re,
      Complex.smul_re, smul_eq_mul, mul_one] at htr
    have hm1 : m ≤ 1 := sub_nonneg.mp htr
    have hX := hA.isHermitian.sub hB.isHermitian
    let P := hX.posPartSupportProj
    have hP : P * (toMatrix n A - toMatrix n B) = (toMatrix n A - toMatrix n B)⁺ :=
      hX.posPartSupportProj_mul_self
    have hpos := (Matrix.re_trace_posPart_eq_traceDistance hA.isHermitian hB.isHermitian
      (htA.trans htB.symm)).1
    have hdecomp : toMatrix n A - toMatrix n B =
        (1 - m) • toMatrix n A - (toMatrix n B - m • toMatrix n A) := by
      module
    have htd : Matrix.traceDistance (toMatrix n A) (toMatrix n B) =
        (1 - m) * (P * toMatrix n A).trace.re -
          (P * (toMatrix n B - m • toMatrix n A)).trace.re := by
      have h := congrArg (fun X : Matrix n n ℂ ↦ (P * X).trace.re) hdecomp
      rw [hP, hpos, Matrix.mul_sub, mul_smul_comm, Matrix.trace_sub, Complex.sub_re,
        Matrix.trace_smul, Complex.smul_re, smul_eq_mul] at h
      exact h
    have hupper : (P * toMatrix n A).trace.re ≤ 1 := by
      simpa only [htA, Complex.one_re] using
        hA.re_trace_mul_le_of_le_one hX.posPartSupportProj_le_one
    have hlower : 0 ≤ (P * (toMatrix n B - m • toMatrix n A)).trace.re :=
      hX.posPartSupportProj_posSemidef.re_trace_mul_nonneg (Matrix.le_iff.mp hlo)
    have hle : Matrix.traceDistance (toMatrix n A) (toMatrix n B) ≤ 1 - m := by
      nlinarith
    refine hle.trans ?_
    rw [← one_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + m)]
    nlinarith
  · have hup := ProperCone.upperRatio_eq_inv_lowerRatio (C := C) hsal hB hA hB₀
    obtain ⟨hn₀, hrevC⟩ := ProperCone.lowerRatio_mem_of_salient (C := C) hsal hA hB hB₀
    have hAB : 0 < C.lowerRatio A B := lt_of_le_of_ne hn₀ fun h ↦
      hTop (by rw [hup, ← h, ENNReal.ofReal_zero, ENNReal.inv_zero])
    have hhi : toMatrix n B ≤ (C.lowerRatio A B)⁻¹ • toMatrix n A :=
      (le_inv_smul_iff_of_pos hAB).2 ((sub_smul_mem_psdCone_iff A B _).1 hrevC)
    rw [inv_one_add_upperRatio_toReal hA hB hB₀ hAB, Matrix.traceDistance_comm]
    exact Matrix.traceDistance_le_sandwich_reciprocal_sub hB hA htB htA hm₀ hlo hhi

/-- Wolf Proposition 8.3, Equation (8.71): the reciprocal-ratio difference is
bounded by the Birkhoff contraction factor
\(\tanh(\overline{D}_C(A, B) / 4)\), taking the value \(1\) when the extended
projective distance is infinite. -/
theorem reciprocal_sub_upperRatio_le_projectiveContractionFactor
    {A B : HermitianMatrix n}
    (hA : A ∈ psdCone n) (hB : B ∈ psdCone n)
    (htA : (toMatrix n A).trace = 1) (htB : (toMatrix n B).trace = 1) :
    (1 + (psdCone n).lowerRatio B A)⁻¹ -
        ((1 + (psdCone n).upperRatio B A)⁻¹).toReal ≤
      (ProperCone.projectiveContractionFactor ((psdCone n).projectiveEDist A B)).toReal := by
  let C := psdCone n
  have hA₀ := ne_zero_of_toMatrix_trace_eq_one htA
  have hB₀ := ne_zero_of_toMatrix_trace_eq_one htB
  have hsal := psdCone_salient (n := n)
  change (1 + C.lowerRatio B A)⁻¹ - ((1 + C.upperRatio B A)⁻¹).toReal ≤
    (ProperCone.projectiveContractionFactor (C.projectiveEDist A B)).toReal
  by_cases hTop : C.projectiveEDist A B = ⊤
  · simp only [ProperCone.projectiveContractionFactor, hTop, ite_true, ENNReal.toReal_one]
    have hm₀ := (ProperCone.lowerRatio_mem_of_salient (C := C) hsal hB hA hA₀).1
    have hinv : (1 + C.lowerRatio B A)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith [ENNReal.toReal_nonneg (a := (1 + C.upperRatio B A)⁻¹)]
  obtain ⟨hAB, hBA⟩ := (ProperCone.projectiveEDist_ne_top_iff (C := C) hA₀ hB₀).1 hTop
  let m := C.lowerRatio B A
  let M := (C.lowerRatio A B)⁻¹
  have hM : 0 < M := inv_pos.mpr hAB
  have hprod := ProperCone.lowerRatio_mul_le_one_of_salient (C := C) hsal hA hB hA₀ hB₀
  have hmM : m ≤ M := by
    dsimp [m, M]
    rw [← one_div, le_div_iff₀ hAB]
    linarith
  have hd : 0 ≤ C.finiteProjectiveDistance A B :=
    neg_nonneg.mpr (Real.log_nonpos (mul_pos hAB hBA).le hprod)
  have hcoeff : 0 ≤ Real.tanh (C.finiteProjectiveDistance A B / 4) := by
    simpa only [zero_div, Real.tanh_zero] using Real.birkhoff_tanh_quarter_mono hd
  rw [inv_one_add_upperRatio_toReal hA hB hB₀ hAB, ProperCone.projectiveContractionFactor,
    ite_eq_right hTop, ProperCone.projectiveEDist_eq_ofReal (C := C) hA₀ hB₀ hAB hBA,
    ENNReal.toReal_ofReal hd, ENNReal.toReal_ofReal hcoeff]
  have hlog : Real.log (M / m) = C.finiteProjectiveDistance A B := by
    have hr : M / m = (C.lowerRatio A B * C.lowerRatio B A)⁻¹ := by
      dsimp [M, m]
      rw [div_eq_inv_mul, mul_comm, ← mul_inv]
    rw [hr, Real.log_inv]
    rfl
  rw [← hlog, ← Real.birkhoff_sqrt_ratio_eq_tanh hBA hM]
  have hgap := (Real.birkhoff_logistic_derivative_bounds hBA hmM zero_le_one).2
  simp only [mul_one] at hgap
  have hrec : (1 + m)⁻¹ - (1 + M)⁻¹ = M / (1 + M) - m / (1 + m) := by
    have hm1 : (1 + m : ℝ) ≠ 0 := by positivity
    have hM1 : (1 + M : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [show (1 + C.lowerRatio B A)⁻¹ - (1 + (C.lowerRatio A B)⁻¹)⁻¹ =
    (1 + m)⁻¹ - (1 + M)⁻¹ from rfl, hrec]
  exact hgap

/-- Wolf Proposition 8.3, Equations (8.70)–(8.71): the half trace distance
between trace-one cone vectors is bounded by the hyperbolic tangent of one
quarter of their extended Hilbert distance. Infinite distance gives the
ordinary bound by one. -/
theorem traceDistance_le_projectiveContractionFactor [DecidableEq n] {A B : HermitianMatrix n}
    (hA : A ∈ psdCone n) (hB : B ∈ psdCone n)
    (htA : (toMatrix n A).trace = 1) (htB : (toMatrix n B).trace = 1) :
    Matrix.traceDistance (toMatrix n A) (toMatrix n B) ≤
      (ProperCone.projectiveContractionFactor ((psdCone n).projectiveEDist A B)).toReal :=
  (traceDistance_le_reciprocal_sub_upperRatio hA hB htA htB).trans
    (reciprocal_sub_upperRatio_le_projectiveContractionFactor hA hB htA htB)

private lemma tanh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  let f : ℝ → ℝ := fun t ↦ t * (Real.exp t + Real.exp (-t)) - (Real.exp t - Real.exp (-t))
  have hderiv (t : ℝ) : HasDerivAt f (t * (Real.exp t - Real.exp (-t))) t := by
    have hneg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [mul_neg_one] using (hasDerivAt_id' t).fun_neg.exp
    have hsum := (Real.hasDerivAt_exp t).fun_add hneg
    have hdiff := (Real.hasDerivAt_exp t).fun_sub hneg
    have h := ((hasDerivAt_id' t).fun_mul hsum).fun_sub hdiff
    convert h using 1
    ring
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · exact fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (hderiv t).hasDerivWithinAt
    · intro t ht
      have ht₀ : 0 ≤ t := le_of_lt (interior_Ici.subset ht)
      exact mul_nonneg ht₀ (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  have hf0 : 0 ≤ f x := by
    simpa only [f, zero_mul, neg_zero, sub_self] using hmono (Set.mem_Ici.mpr le_rfl) hx hx
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x), Real.sinh_eq, Real.cosh_eq]
  linarith [show f x = x * (Real.exp x + Real.exp (-x)) - (Real.exp x - Real.exp (-x)) from rfl]

/-- Wolf Equation (8.75): the trace norm \(\lVert A - B \rVert_1\) between
density matrices is bounded by half their extended Hilbert projective distance,
holding trivially when the distance is infinite. -/
theorem traceNorm_le_half_projectiveEDist {D : ℕ} {A B : HermitianMatrix (Fin D)}
    (hA : A ∈ psdCone (Fin D)) (hB : B ∈ psdCone (Fin D))
    (htA : (toMatrix (Fin D) A).trace = 1) (htB : (toMatrix (Fin D) B).trace = 1) :
    ENNReal.ofReal (Matrix.traceNorm (toMatrix (Fin D) A - toMatrix (Fin D) B)) ≤
      (psdCone (Fin D)).projectiveEDist A B / 2 := by
  let C := psdCone (Fin D)
  change ENNReal.ofReal (Matrix.traceNorm (toMatrix (Fin D) A - toMatrix (Fin D) B)) ≤
    C.projectiveEDist A B / 2
  by_cases hTop : C.projectiveEDist A B = ⊤
  · rw [hTop, ENNReal.top_div_of_ne_top (by norm_num)]
    exact le_top
  have htd := traceDistance_le_projectiveContractionFactor hA hB htA htB
  rw [Matrix.traceDistance_eq_traceNorm] at htd
  set d : ℝ := (C.projectiveEDist A B).toReal
  have hd₀ : 0 ≤ d := ENNReal.toReal_nonneg
  have htanh₀ : 0 ≤ Real.tanh (d / 4) := by
    simpa only [zero_div, Real.tanh_zero] using Real.birkhoff_tanh_quarter_mono hd₀
  have hfac :
      (ProperCone.projectiveContractionFactor (C.projectiveEDist A B)).toReal =
        Real.tanh (d / 4) := by
    rw [ProperCone.projectiveContractionFactor, ite_eq_right hTop, ENNReal.toReal_ofReal htanh₀]
  rw [hfac] at htd
  have hlin : Matrix.traceNorm (toMatrix (Fin D) A - toMatrix (Fin D) B) ≤ d / 2 := by
    have hle := tanh_le_self (div_nonneg hd₀ (by norm_num : (0 : ℝ) ≤ 4))
    linarith
  calc
    ENNReal.ofReal (Matrix.traceNorm (toMatrix (Fin D) A - toMatrix (Fin D) B))
        ≤ ENNReal.ofReal (d / 2) := ENNReal.ofReal_le_ofReal hlin
    _ = ENNReal.ofReal d / 2 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    _ = C.projectiveEDist A B / 2 := by rw [ENNReal.ofReal_toReal hTop]

end SemidefiniteProgram.HermitianMatrix
