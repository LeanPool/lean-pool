/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.LogBanachIntegral
public import LeanPool.C149.C003B.QuantumEntropy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The Umegaki entropy Hessian and affine integral

The trace differential and noncommuting Hessian give a weighted integral formula
for the relative entropy along each faithful affine segment.
-/

@[expose] public section

noncomputable section
open scoped Interval ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open Matrix Unitary MeasureTheory
namespace C003B.UmegakiHessian
open ArithmeticResolvent LogBanachIntegral
attribute [local instance] Measure.Subtype.measureSpace
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Fixed-base spectral calculation; the tangent need not commute with the base. -/
lemma trace_mul_spectralDividedLog (U : unitary (Matrix n n ℂ))
    (p : n → ℝ) (hp : ∀ i, 0 < p i) (X : Matrix n n ℂ) :
    Matrix.trace (spectralMatrix U p * spectralDividedLog U p X) = Matrix.trace X := by
  let φ := conjStarAlgAut ℂ (Matrix n n ℂ) U
  have htr (Y : Matrix n n ℂ) : Matrix.trace (φ Y) = Matrix.trace Y :=
    QuantumEntropy.trace_unitary_conjugate U Y
  change Matrix.trace (φ (realDiagonal p) *
    φ (schur (fun i j => dividedLog (p i) (p j)) (φ.symm X))) = _
  rw [← map_mul, htr]
  have hi := htr (φ.symm X)
  rw [StarAlgEquiv.apply_symm_apply] at hi
  rw [hi]
  rw [Matrix.trace, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  change (realDiagonal p * schur (fun i j => dividedLog (p i) (p j)) (φ.symm X)) i i =
    (φ.symm X) i i
  simp only [realDiagonal, Matrix.diagonal_mul, schur, dividedLog_self]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hp i).ne', Complex.ofReal_one, one_mul]

lemma trace_mul_faithfulDividedLog (A : Matrix n n ℂ) (hA : A.PosDef)
    (X : Matrix n n ℂ) :
    Matrix.trace (A * faithfulDividedLog A hA X) = Matrix.trace X := by
  have h := trace_mul_spectralDividedLog hA.isHermitian.eigenvectorUnitary
    hA.isHermitian.eigenvalues hA.eigenvalues_pos X
  simpa only [faithfulDividedLog, faithful_spectralMatrix A hA] using h

lemma rTr_mul_faithfulDividedLog (A : Matrix n n ℂ) (hA : A.PosDef)
    (X : Matrix n n ℂ) :
    PositiveTrace.rTr (A * faithfulDividedLog A hA X) = PositiveTrace.rTr X := by
  exact congrArg Complex.re (trace_mul_faithfulDividedLog A hA X)

/-- The real trace as a continuous real-linear functional. -/
def rTrCLM : Matrix n n ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap n ℝ ℂ).toContinuousLinearMap

omit [DecidableEq n] in
@[simp] lemma rTrCLM_apply (A : Matrix n n ℂ) :
    rTrCLM A = PositiveTrace.rTr A := rfl

/-- The unnormalized trace functional of a matrix and its logarithm. -/
def traceEntropy (A : Matrix n n ℂ) : ℝ :=
  PositiveTrace.rTr (A * QuantumEntropy.matrixLog A)

/-- The genuine first entropy differential on the full real Hermitian space. -/
def traceEntropyDerivative (A : Matrix n n ℂ) : HermitianSpace (n := n) →L[ℝ] ℝ :=
  (rTrCLM.comp ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip
    (QuantumEntropy.matrixLog A))).comp (HermitianSpace (n := n)).subtypeL +
      rTrCLM.comp (HermitianSpace (n := n)).subtypeL

@[simp] lemma traceEntropyDerivative_apply (A : Matrix n n ℂ)
    (X : HermitianSpace (n := n)) :
    traceEntropyDerivative A X =
      PositiveTrace.rTr ((X:Matrix n n ℂ) * QuantumEntropy.matrixLog A) +
        PositiveTrace.rTr (X:Matrix n n ℂ) := rfl

theorem hasFDerivAt_traceEntropy_hermitian (A : HermitianSpace (n := n))
    (hA : (A : Matrix n n ℂ).PosDef) :
    HasFDerivAt (fun B : HermitianSpace (n := n) => traceEntropy (B:Matrix n n ℂ))
      (traceEntropyDerivative (A:Matrix n n ℂ)) A := by
  have hp := (HermitianSpace (n := n)).subtypeL.hasFDerivAt.mul'
    (hasFDerivAt_matrixLog_hermitian A hA)
  have ht := rTrCLM.hasFDerivAt.comp A hp
  convert ht using 1
  · rfl
  · ext X
    change PositiveTrace.rTr ((X:Matrix n n ℂ) * QuantumEntropy.matrixLog (A:Matrix n n ℂ)) +
      PositiveTrace.rTr (X:Matrix n n ℂ) =
      PositiveTrace.rTr ((A:Matrix n n ℂ) * compactLogDerivative (A:Matrix n n ℂ) (X:Matrix n n ℂ) +
        (X:Matrix n n ℂ) * QuantumEntropy.matrixLog (A:Matrix n n ℂ))
    rw [PositiveTrace.rTr_add, compactLogDerivative_apply _ hA, rTr_mul_faithfulDividedLog]
    ring

theorem fderiv_traceEntropy_hermitian_apply (A : HermitianSpace (n := n))
    (hA : (A : Matrix n n ℂ).PosDef) (X : HermitianSpace (n := n)) :
    fderiv ℝ (fun B : HermitianSpace (n := n) => traceEntropy (B:Matrix n n ℂ)) A X =
      PositiveTrace.rTr ((X:Matrix n n ℂ) * QuantumEntropy.matrixLog (A:Matrix n n ℂ)) +
        PositiveTrace.rTr (X:Matrix n n ℂ) := by
  rw [(hasFDerivAt_traceEntropy_hermitian A hA).fderiv]
  rfl

/-- A mixed Hessian slice on arbitrary noncommuting Hermitian directions. -/
def traceEntropyHessianSlice (A : Matrix n n ℂ) (X : HermitianSpace (n := n)) :
    HermitianSpace (n := n) →L[ℝ] ℝ :=
  rTrCLM.comp ((X:Matrix n n ℂ) • ((compactLogDerivative A).comp
    (HermitianSpace (n := n)).subtypeL))

theorem hasFDerivAt_fderiv_traceEntropy_apply (A : HermitianSpace (n := n))
    (hA : (A : Matrix n n ℂ).PosDef) (X : HermitianSpace (n := n)) :
    HasFDerivAt (fun B : HermitianSpace (n := n) =>
      fderiv ℝ (fun C : HermitianSpace (n := n) => traceEntropy (C:Matrix n n ℂ)) B X)
      (traceEntropyHessianSlice (A:Matrix n n ℂ) X) A := by
  have hl := (hasFDerivAt_matrixLog_hermitian A hA).const_mul (X:Matrix n n ℂ)
  have ht := (rTrCLM.hasFDerivAt.comp A hl).add_const (PositiveTrace.rTr (X:Matrix n n ℂ))
  apply ht.congr_of_eventuallyEq
  filter_upwards [posDef_eventually_hermitian A hA] with B hB
  exact fderiv_traceEntropy_hermitian_apply B hB X

theorem fderiv_fderiv_traceEntropy_apply (A : HermitianSpace (n := n))
    (hA : (A : Matrix n n ℂ).PosDef) (X Y : HermitianSpace (n := n)) :
    fderiv ℝ (fun B : HermitianSpace (n := n) =>
      fderiv ℝ (fun C : HermitianSpace (n := n) => traceEntropy (C:Matrix n n ℂ)) B X) A Y =
      PositiveTrace.rTr ((X:Matrix n n ℂ) *
        faithfulDividedLog (A:Matrix n n ℂ) hA (Y:Matrix n n ℂ)) := by
  rw [(hasFDerivAt_fderiv_traceEntropy_apply A hA X).fderiv]
  change PositiveTrace.rTr ((X:Matrix n n ℂ) * compactLogDerivative (A:Matrix n n ℂ)
    (Y:Matrix n n ℂ)) = _
  rw [compactLogDerivative_apply _ hA]

/-- The affine path with base A and tangent Z. -/
def affinePath (A Z : Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ := A + s • Z

omit [Fintype n] [DecidableEq n] in
lemma affinePath_isHermitian (A Z : Matrix n n ℂ) (hA : A.IsHermitian)
    (hZ : Z.IsHermitian) (s : ℝ) : (affinePath A Z s).IsHermitian := by
  exact hA.add (hZ.smul (show star s = s from rfl))

omit [Fintype n] [DecidableEq n] in
lemma hasDerivAt_affinePath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A Z : E) (s : ℝ) : HasDerivAt (fun t => A + t • Z) Z s := by
  exact (((hasDerivAt_id s).smul_const Z).const_add A).congr_deriv (one_smul ℝ Z)

omit [Fintype n] [DecidableEq n] in
lemma affinePath_posDef (A B : Matrix n n ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : (affinePath A (B-A) s).PosDef := by
  have he : affinePath A (B-A) s = (1-s) • A + s • B := by
    simp only [affinePath, smul_sub, sub_smul, one_smul]
    abel
  rw [he]
  by_cases h1 : s = 1
  · simpa [h1] using hB
  · exact (hA.smul (sub_pos.mpr (lt_of_le_of_ne hs.2 h1))).add_posSemidef
      (hB.posSemidef.smul hs.1)

lemma hasDerivAt_matrixLog_affinePath (A Z : Matrix n n ℂ)
    (hA : A.IsHermitian) (hZ : Z.IsHermitian) (s : ℝ)
    (hP : (affinePath A Z s).PosDef) :
    HasDerivAt (fun t => QuantumEntropy.matrixLog (affinePath A Z t))
      (faithfulDividedLog (affinePath A Z s) hP Z) s := by
  let AH : HermitianSpace (n := n) := ⟨A, hA.isSelfAdjoint⟩
  let ZH : HermitianSpace (n := n) := ⟨Z, hZ.isSelfAdjoint⟩
  have hp : HasDerivAt (fun t : ℝ => AH + t • ZH) ZH s :=
    by simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const ZH).const_add AH
  have hl := (hasFDerivAt_matrixLog_hermitian (AH + s • ZH) hP).comp_hasDerivAt s hp
  convert hl using 1
  · rfl
  · exact (compactLogDerivative_apply (affinePath A Z s) hP Z).symm

lemma hasDerivAt_traceEntropy_affinePath (A Z : Matrix n n ℂ)
    (hA : A.IsHermitian) (hZ : Z.IsHermitian) (s : ℝ)
    (hP : (affinePath A Z s).PosDef) :
    HasDerivAt (fun t => traceEntropy (affinePath A Z t))
      (PositiveTrace.rTr (Z * QuantumEntropy.matrixLog (affinePath A Z s)) +
        PositiveTrace.rTr Z) s := by
  have hpath : HasDerivAt (affinePath A Z) Z s := hasDerivAt_affinePath A Z s
  have hprod := hpath.mul
    (hasDerivAt_matrixLog_affinePath A Z hA hZ s hP)
  have ht := rTrCLM.hasFDerivAt.comp_hasDerivAt s hprod
  convert ht using 1
  · rfl
  · simp only [rTrCLM_apply, PositiveTrace.rTr_add, rTr_mul_faithfulDividedLog]

lemma continuousAt_compactLogDerivative_apply (A : Matrix n n ℂ) (hA : A.PosDef)
    (X : Matrix n n ℂ) : ContinuousAt (fun B => compactLogDerivative B X) A := by
  have hp : ContinuousAt (pencilCM (n := n)) A := by
    unfold pencilCM
    fun_prop
  obtain ⟨u, hu⟩ := pencilCM_isUnit A hA
  have hi0 := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).continuousAt
  rw [hu] at hi0
  have hi := hi0.comp hp
  change ContinuousAt (fun B => averageCLM
    (Ring.inverse (pencilCM B) * constCLM X * Ring.inverse (pencilCM B))) A
  exact averageCLM.continuous.continuousAt.comp ((hi.mul continuousAt_const).mul hi)

/-- The first trace entropy derivative along the affine path. -/
def pathFirst (A Z : Matrix n n ℂ) (s : ℝ) : ℝ :=
  PositiveTrace.rTr (Z * QuantumEntropy.matrixLog (affinePath A Z s)) + PositiveTrace.rTr Z

/-- The second trace entropy derivative along the affine path. -/
def pathSecond (A Z : Matrix n n ℂ) (s : ℝ) : ℝ :=
  PositiveTrace.rTr (Z * compactLogDerivative (affinePath A Z s) Z)

lemma hasDerivAt_pathFirst (A Z : Matrix n n ℂ)
    (hA : A.IsHermitian) (hZ : Z.IsHermitian) (s : ℝ)
    (hP : (affinePath A Z s).PosDef) :
    HasDerivAt (pathFirst A Z) (pathSecond A Z s) s := by
  have hl := (hasDerivAt_matrixLog_affinePath A Z hA hZ s hP).const_mul Z
  have ht := (rTrCLM.hasFDerivAt.comp_hasDerivAt s hl).add_const (PositiveTrace.rTr Z)
  convert ht using 1
  · rfl
  · simp only [pathSecond, compactLogDerivative_apply _ hP, rTrCLM_apply]

lemma continuousAt_pathSecond (A Z : Matrix n n ℂ) (s : ℝ)
    (hP : (affinePath A Z s).PosDef) : ContinuousAt (pathSecond A Z) s := by
  have hd := (continuousAt_compactLogDerivative_apply (affinePath A Z s) hP Z).comp
    (hasDerivAt_affinePath A Z s).continuousAt
  exact rTrCLM.continuous.continuousAt.comp (continuousAt_const.mul hd)

/-- The genuine scalar entropy has the expected noncommuting second derivative. -/
theorem traceEntropy_affine_derivatives (A Z : Matrix n n ℂ)
    (hA : A.IsHermitian) (hZ : Z.IsHermitian) (s : ℝ)
    (hP : (affinePath A Z s).PosDef) :
    HasDerivAt (fun t => traceEntropy (affinePath A Z t)) (pathFirst A Z s) s ∧
    HasDerivAt (pathFirst A Z)
      (PositiveTrace.rTr (Z * faithfulDividedLog (affinePath A Z s) hP Z)) s := by
  refine ⟨hasDerivAt_traceEntropy_affinePath A Z hA hZ s hP, ?_⟩
  simpa only [pathSecond, compactLogDerivative_apply _ hP] using
    hasDerivAt_pathFirst A Z hA hZ s hP

omit [Fintype n] [DecidableEq n] in
lemma affinePath_posDef_eventually [Finite n] (A Z : Matrix n n ℂ)
    (hA : A.IsHermitian) (hZ : Z.IsHermitian) (s : ℝ)
    (hP : (affinePath A Z s).PosDef) :
    ∀ᶠ t : ℝ in 𝓝 s, (affinePath A Z t).PosDef := by
  let AH : HermitianSpace (n := n) := ⟨A, hA.isSelfAdjoint⟩
  let ZH : HermitianSpace (n := n) := ⟨Z, hZ.isSelfAdjoint⟩
  have hc : Continuous (fun t : ℝ => AH + t • ZH) := by fun_prop
  exact hc.continuousAt.tendsto.eventually (posDef_eventually_hermitian (AH + s • ZH) hP)

/-- An actual derivative-of-derivative statement, not just an assigned quadratic form. -/
theorem hasDerivAt_deriv_traceEntropy_affinePath (A Z : Matrix n n ℂ)
    (hA : A.IsHermitian) (hZ : Z.IsHermitian) (s : ℝ)
    (hP : (affinePath A Z s).PosDef) :
    HasDerivAt (fun t => deriv (fun u => traceEntropy (affinePath A Z u)) t)
      (PositiveTrace.rTr (Z * faithfulDividedLog (affinePath A Z s) hP Z)) s := by
  have h := (traceEntropy_affine_derivatives A Z hA hZ s hP).2
  apply h.congr_of_eventuallyEq
  filter_upwards [affinePath_posDef_eventually A Z hA hZ s hP] with t ht
  exact (hasDerivAt_traceEntropy_affinePath A Z hA hZ t ht).deriv

theorem deriv_deriv_traceEntropy_affinePath (A Z : Matrix n n ℂ)
    (hA : A.IsHermitian) (hZ : Z.IsHermitian) (s : ℝ)
    (hP : (affinePath A Z s).PosDef) :
    deriv (fun t => deriv (fun u => traceEntropy (affinePath A Z u)) t) s =
      PositiveTrace.rTr (Z * faithfulDividedLog (affinePath A Z s) hP Z) :=
  (hasDerivAt_deriv_traceEntropy_affinePath A Z hA hZ s hP).deriv

/-- Taylor's weighted remainder, proved from the actual scalar entropy derivatives. -/
lemma traceEntropy_weighted_remainder (A B : Matrix n n ℂ)
    (hA : A.PosDef) (hB : B.PosDef) :
    (∫ s in (0:ℝ)..1, (1-s) * pathSecond A (B-A) s) =
      traceEntropy B - traceEntropy A - pathFirst A (B-A) 0 := by
  let Z := B-A
  have hZ : Z.IsHermitian := hB.isHermitian.sub hA.isHermitian
  have hp (s : ℝ) (hs : s ∈ Set.uIcc (0:ℝ) 1) : (affinePath A Z s).PosDef :=
    affinePath_posDef A B hA hB s (by simpa only [Set.uIcc_of_le zero_le_one] using hs)
  have hq : ContinuousOn (pathSecond A Z) (Set.uIcc (0:ℝ) 1) := by
    intro s hs
    exact (continuousAt_pathSecond A Z s (hp s hs)).continuousWithinAt
  have hint : IntervalIntegrable (fun s => (1-s) * pathSecond A Z s) volume 0 1 :=
    ((by fun_prop : ContinuousOn (fun s : ℝ => 1-s) (Set.uIcc (0:ℝ) 1)).mul hq).intervalIntegrable
  have hder (s : ℝ) (hs : s ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => traceEntropy (affinePath A Z t) + (1-t) * pathFirst A Z t)
        ((1-s) * pathSecond A Z s) s := by
    have hf := hasDerivAt_traceEntropy_affinePath A Z hA.isHermitian hZ s (hp s hs)
    have hg := hasDerivAt_pathFirst A Z hA.isHermitian hZ s (hp s hs)
    have hw : HasDerivAt (fun t : ℝ => 1-t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    convert hf.add (hw.mul hg) using 1
    simp only [pathFirst]
    ring
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  simpa only [affinePath, Z, one_smul, add_sub_cancel, zero_smul, add_zero,
    sub_self, zero_mul, one_mul, sub_zero, zero_sub, add_sub_assoc, sub_add_eq_sub_sub] using ht

/-- Unnormalized Umegaki is the actual trace-Bregman remainder plus the linear trace correction. -/
theorem quantumRelEntropy_eq_weighted_integral_add_trace (A B : Matrix n n ℂ)
    (hA : A.PosDef) (hB : B.PosDef) :
    QuantumEntropy.quantumRelEntropy B A =
      (∫ s in (0:ℝ)..1, (1-s) * pathSecond A (B-A) s) +
        PositiveTrace.rTr (B-A) := by
  rw [traceEntropy_weighted_remainder A B hA hB]
  simp only [traceEntropy, pathFirst, affinePath, zero_smul, add_zero,
    QuantumEntropy.quantumRelEntropy, sub_mul, mul_sub, PositiveTrace.rTr_sub]
  ring

/-- A literal inverse-arithmetic integrand on the entire faithful affine segment.
The zero value outside the interval only totalizes the interval-integral notation. -/
theorem quantumRelEntropy_eq_faithful_integral_add_trace (A B : Matrix n n ℂ)
    (hA : A.PosDef) (hB : B.PosDef) :
    QuantumEntropy.quantumRelEntropy B A =
      (∫ s in (0:ℝ)..1, if hs : s ∈ Set.Icc (0:ℝ) 1 then
        (1-s) * PositiveTrace.rTr ((B-A) * faithfulDividedLog
          (affinePath A (B-A) s) (affinePath_posDef A B hA hB s hs) (B-A)) else 0) +
        PositiveTrace.rTr (B-A) := by
  rw [quantumRelEntropy_eq_weighted_integral_add_trace A B hA hB]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Set.Icc (0:ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using hs
  dsimp only
  rw [dite_eq_left hs']
  simp only [pathSecond, compactLogDerivative_apply _ (affinePath_posDef A B hA hB s hs')]

/-- The oriented Umegaki path identity for arbitrary faithful equal-trace endpoints.
No simultaneous diagonalization or commutation of endpoints is required. -/
theorem quantumRelEntropy_eq_faithful_integral (A B : Matrix n n ℂ)
    (hA : A.PosDef) (hB : B.PosDef) (htrace : Matrix.trace A = Matrix.trace B) :
    QuantumEntropy.quantumRelEntropy B A =
      ∫ s in (0:ℝ)..1, if hs : s ∈ Set.Icc (0:ℝ) 1 then
        (1-s) * PositiveTrace.rTr ((B-A) * faithfulDividedLog
          (affinePath A (B-A) s) (affinePath_posDef A B hA hB s hs) (B-A)) else 0 := by
  have htr : PositiveTrace.rTr (B-A) = 0 := by
    simp only [PositiveTrace.rTr, Matrix.trace_sub, htrace, sub_self, Complex.zero_re]
  simpa only [htr, add_zero] using quantumRelEntropy_eq_faithful_integral_add_trace A B hA hB

/-- The same literal oriented identity on the compact interval subtype, with no
outside-interval totalization in its integrand. -/
theorem quantumRelEntropy_eq_faithful_subtype_integral (A B : Matrix n n ℂ)
    (hA : A.PosDef) (hB : B.PosDef) (htrace : Matrix.trace A = Matrix.trace B) :
    QuantumEntropy.quantumRelEntropy B A =
      ∫ s : UnitInterval, (1-(s:ℝ)) * PositiveTrace.rTr ((B-A) * faithfulDividedLog
        (affinePath A (B-A) s) (affinePath_posDef A B hA hB s s.property) (B-A)) := by
  rw [quantumRelEntropy_eq_faithful_integral A B hA hB htrace]
  let f : ℝ → ℝ := fun s => if hs : s ∈ Set.Icc (0:ℝ) 1 then
    (1-s) * PositiveTrace.rTr ((B-A) * faithfulDividedLog
      (affinePath A (B-A) s) (affinePath_posDef A B hA hB s hs) (B-A)) else 0
  change (∫ s in (0:ℝ)..1, f s) = _
  calc
    _ = ∫ s in Set.Icc (0:ℝ) 1, f s := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
    _ = ∫ s : UnitInterval, f s := (integral_subtype measurableSet_Icc f).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun s => by simp only [f, dite_eq_left s.property])

end C003B.UmegakiHessian
