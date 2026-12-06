/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113DiamondCalculus
public import LeanPool.FiniteStrictKMSLocality.C113ThermalSpectral

/-! DRE13 Corollary B for actual two finite Kraus maps. The distance is the
existing genuine all-finite-ancilla, all-matrix Schatten-one diamond supremum.
No abstract finite-Kraus representation theorem is asserted. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
namespace C113.SchattenOne
variable {n k l : Type*} [Fintype n] [DecidableEq n] [Fintype k] [Fintype l]

/-- The trace is bounded by the genuine trace norm on Hermitian matrices. -/
theorem trace_norm_le_schatten_hermitian {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    ‖Matrix.trace X‖ ≤ norm X := by
  calc
    ‖Matrix.trace X‖ = ‖∑ i, (hX.eigenvalues i : ℂ)‖ :=
      congrArg (fun z : ℂ => ‖z‖) hX.trace_eq_sum_eigenvalues
    _ ≤ ∑ i, ‖(hX.eigenvalues i : ℂ)‖ := _root_.norm_sum_le _ _
    _ = norm X := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using (norm_eq_sum_abs_eigenvalues hX).symm

/-- A genuine rank-one state detects the operator norm of an indefinite
Hermitian matrix through the absolute value of its expectation. -/
theorem hermitian_norm_probe [Nonempty n] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) :
    ∃ P : Matrix n n ℂ, P.PosSemidef ∧ Matrix.trace P = 1 ∧
      norm P = 1 ∧ ‖Matrix.trace (Q * P)‖ = ‖Q‖ := by
  have hi : ∃ i, |hQ.eigenvalues i| = ‖Q‖ := by
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum Q hQ.isSelfAdjoint with hm | hm
    · rw [hQ.spectrum_real_eq_range_eigenvalues] at hm
      obtain ⟨i, hi⟩ := hm
      exact ⟨i, by rw [hi, abs_of_nonneg (_root_.norm_nonneg Q)]⟩
    · rw [hQ.spectrum_real_eq_range_eigenvalues] at hm
      obtain ⟨i, hi⟩ := hm
      exact ⟨i, by rw [hi, abs_neg, abs_of_nonneg (_root_.norm_nonneg Q)]⟩
  obtain ⟨i, hi⟩ := hi
  let E : Matrix n n ℂ := Matrix.diagonal (Pi.single i 1)
  let U := hQ.eigenvectorUnitary
  let P := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U E
  have hE : E.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro j
    by_cases hj : j = i <;> simp [hj]
  have hP : P.PosSemidef := by
    simpa only [P, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hE.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  have ht : Matrix.trace P = 1 := by
    rw [trace_conjugate]
    simp [E, Matrix.trace_diagonal]
  have hQP : Q * P = (hQ.eigenvalues i : ℂ) • P := by
    conv_lhs => arg 1; rw [hQ.spectral_theorem]
    change Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
      (Matrix.diagonal (fun j => (hQ.eigenvalues j : ℂ))) *
      Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U E =
      (hQ.eigenvalues i : ℂ) • Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U E
    rw [← map_mul, ← map_smul]
    congr 1
    ext a b
    by_cases hab : a = b
    · subst b
      by_cases ha : a = i
      · subst a; simp [E]
      · simp [E, ha]
    · simp [E, hab]
  refine ⟨P, hP, ht, ?_, ?_⟩
  · rw [norm_of_posSemidef hP, ht]; rfl
  · rw [hQP, Matrix.trace_smul, ht]
    simpa only [smul_eq_mul, mul_one, Complex.norm_real, Real.norm_eq_abs] using hi

/-- Literal CP-map difference, without any Kraus-label matching. -/
def noiseDifference (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (C113.noiseOperator L).toLinearMap - (C113.noiseOperator K).toLinearMap

/-- The difference between the two Kraus intensity operators. -/
def effectDifference (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ) : Matrix n n ℂ :=
  C113.jumpIntensity L - C113.jumpIntensity K

lemma noiseDifference_diamondValues_bddAbove (L : k → Matrix n n ℂ)
    (K : l → Matrix n n ℂ) : BddAbove (diamondValues (noiseDifference L K)) :=
  diamondValues_sub_bddAbove _ _
    ⟨‖C113.jumpIntensity L‖, noise_diamondValues_le L⟩
    ⟨‖C113.jumpIntensity K‖, noise_diamondValues_le K⟩

/-- This is the actual adjoint-at-identity effect. The noise adjoints are
already verified actual trace-Hilbert-Schmidt adjoints in C113KMSCompletion. -/
lemma effectDifference_eq_adjoint_one (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ) :
    effectDifference L K = C113.noiseAdjoint L 1 - C113.noiseAdjoint K 1 := by
  simp [effectDifference, C113.noiseAdjoint, C113.jumpIntensity]

lemma noiseDifference_trace (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ)
    (X : Matrix n n ℂ) :
    Matrix.trace (noiseDifference L K X) = Matrix.trace (effectDifference L K * X) := by
  change Matrix.trace (C113.noiseMap L X - C113.noiseMap K X) = _
  rw [Matrix.trace_sub, noiseMap_trace, noiseMap_trace, effectDifference,
    Matrix.sub_mul, Matrix.trace_sub]

/-- The displayed difference adjoint is the actual Hilbert-Schmidt adjoint,
for every complex pair of probe matrices. -/
lemma noiseDifference_hilbertSchmidt (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ)
    (X Y : Matrix n n ℂ) :
    Matrix.trace (Yᴴ * noiseDifference L K X) =
      Matrix.trace ((C113.noiseAdjoint L Y - C113.noiseAdjoint K Y)ᴴ * X) := by
  change Matrix.trace (Yᴴ * (C113.noiseMap L X - C113.noiseMap K X)) = _
  simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.conjTranspose_sub, Matrix.sub_mul]
  rw [C113.noise_hilbertSchmidt L X Y, C113.noise_hilbertSchmidt K X Y]

/-- Eq. (14): the actual indefinite adjoint effect is bounded by the actual
CP-map distance. The rank-one witness is built, rather than assumed. -/
theorem effectDifference_norm_le_diamond [Nonempty n] (L : k → Matrix n n ℂ)
    (K : l → Matrix n n ℂ) :
    ‖effectDifference L K‖ ≤ diamondNorm (noiseDifference L K) := by
  have hQ : (effectDifference L K).IsHermitian :=
    (C113.jumpIntensity_hermitian L).sub (C113.jumpIntensity_hermitian K)
  obtain ⟨P,hP,ht,hn,hprobe⟩ := hermitian_norm_probe hQ
  have hY : (noiseDifference L K P).IsHermitian :=
    (noiseMap_posSemidef L hP).isHermitian.sub (noiseMap_posSemidef K hP).isHermitian
  have htrace := trace_norm_le_schatten_hermitian hY
  rw [noiseDifference_trace, hprobe] at htrace
  exact htrace.trans (le_csSup (noiseDifference_diamondValues_bddAbove L K)
    (unamplified_norm_mem_diamondValues _ hn.le))

/-- Half the actual anticommutator superoperator. -/
def antiMap (A : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (1 / 2 : ℂ) • (leftMulMap A + rightMulMap A)

lemma anti_amplification_norm_le {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n ℂ) (X : Matrix (n × m) (n × m) ℂ) :
    norm (C113.matrixAmplification (antiMap A) X) ≤ ‖A‖ * norm X := by
  rw [antiMap, matrixAmplification_smul, matrixAmplification_add, norm_smul]
  norm_num only [_root_.norm_div, norm_one, Complex.norm_ofNat]
  have h := norm_add_le_all_matrices
    (C113.matrixAmplification (leftMulMap A) X)
    (C113.matrixAmplification (rightMulMap A) X)
  have h1 := leftMul_amplification_norm_le A X
  have h2 := rightMul_amplification_norm_le A X
  linarith

/-- Exact full, state-acting generator difference; no Hamiltonian term is dropped. -/
lemma generatorDifference_split (B C : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ) :
    generatorMap B L - generatorMap C K =
      coherentMap (B - C) + noiseDifference L K - antiMap (effectDifference L K) := by
  apply LinearMap.ext
  intro X
  dsimp [generatorMap, coherentMap, dissipatorMap, noiseDifference, antiMap,
    effectDifference, leftMulMap, rightMulMap]
  simp only [Matrix.sub_mul, Matrix.mul_sub, smul_sub, smul_add]
  module

/-- Boundedness of the actual full generator difference is proved independently
of its claimed continuity bound, before relying on its real supremum. -/
lemma generatorDifference_diamondValues_bddAbove (B C : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ) :
    BddAbove (diamondValues (generatorMap B L - generatorMap C K)) :=
  diamondValues_sub_bddAbove _ _
    (generator_diamondValues_bddAbove B L) (generator_diamondValues_bddAbove C K)

/-- A bound on the literal full generator difference with its exact two
finite Kraus CP maps, exact effect difference and actual coherent difference. -/
theorem generatorDifference_diamond_bound (B C : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ) :
    diamondNorm (generatorMap B L - generatorMap C K) ≤
      diamondNorm (noiseDifference L K) + ‖effectDifference L K‖ + 2 * ‖B - C‖ := by
  apply csSup_le ⟨0, zero_mem_diamondValues _⟩
  rintro r ⟨m, X, hX, rfl⟩
  rw [generatorDifference_split, matrixAmplification_sub, matrixAmplification_add]
  have hn : norm (C113.matrixAmplification (noiseDifference L K) X) ≤
      diamondNorm (noiseDifference L K) :=
    le_csSup (noiseDifference_diamondValues_bddAbove L K) ⟨m,X,hX,rfl⟩
  have ha := (anti_amplification_norm_le (effectDifference L K) X).trans
    (mul_le_of_le_one_right (_root_.norm_nonneg _) hX)
  have hc := (coherent_amplification_norm_le (B - C) X).trans
    (mul_le_of_le_one_right (by positivity : 0 ≤ 2 * ‖B - C‖) hX)
  have hsub := norm_sub_le_all_matrices
    (C113.matrixAmplification (coherentMap (B - C)) X +
      C113.matrixAmplification (noiseDifference L K) X)
    (C113.matrixAmplification (antiMap (effectDifference L K)) X)
  have hadd := norm_add_le_all_matrices
    (C113.matrixAmplification (coherentMap (B - C)) X)
    (C113.matrixAmplification (noiseDifference L K) X)
  linarith

/-- The actual spectral completion is complex linear, in particular on an
indefinite effect difference. -/
lemma spectralCompletion_sub {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (A B : Matrix n n ℂ) :
    C113.ThermalSpectral.completion hH β (A - B) =
      C113.ThermalSpectral.completion hH β A -
      C113.ThermalSpectral.completion hH β B := by
  simp only [C113.ThermalSpectral.completion, C113.ThermalSpectral.conjugate_sub,
    C113.thermalCompletion_sub]

/-- The canonical thermal completion for the specified Kraus family. -/
def canonicalCompletion {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (L : k → Matrix n n ℂ) : Matrix n n ℂ :=
  C113.ThermalSpectral.completion hH β (C113.jumpIntensity L)

/-- The actual canonical correction has the required Hamiltonian self-adjointness. -/
lemma canonicalCompletion_hermitian {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (L : k → Matrix n n ℂ) : (canonicalCompletion hH β L).IsHermitian :=
  C113.ThermalSpectral.completion_hermitian hH β (C113.jumpIntensity_hermitian L)

/-- The completion solves the actual non-diagonal exponential Sylvester equation. -/
lemma canonicalCompletion_sylvester {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (L : k → Matrix n n ℂ) :
    let M := NormedSpace.exp ((-β / 2 : ℂ) • H)
    canonicalCompletion hH β L * M + M * canonicalCompletion hH β L =
      (Complex.I / 2) • (C113.jumpIntensity L * M - M * C113.jumpIntensity L) :=
  C113.ThermalSpectral.completion_sylvester hH β (C113.jumpIntensity L)

lemma canonicalCompletion_difference {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ) :
    canonicalCompletion hH β L - canonicalCompletion hH β K =
      C113.ThermalSpectral.completion hH β (effectDifference L K) :=
  (spectralCompletion_sub hH β _ _).symm

lemma widthCoefficient_nonneg [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    0 ≤ C113.ThermalNormBound.g (β * C113.ThermalNormBound.energyWidth hH.eigenvalues) :=
  C113.ThermalNormBound.g_nonneg (mul_nonneg hβ.le
    (sub_nonneg.mpr (C113.ThermalNormBound.energyMin_le_energyMax hH.eigenvalues)))

/-- Eq. (15), with the actual finite Hermitian Hamiltonian and actual spectral
energy width. The generic indefinite coefficient is g, not its positive-input half. -/
theorem canonicalCompletion_continuity [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ) :
    ‖canonicalCompletion hH β L - canonicalCompletion hH β K‖ ≤
      C113.ThermalNormBound.g (β * C113.ThermalNormBound.energyWidth hH.eigenvalues) *
      diamondNorm (noiseDifference L K) := by
  rw [canonicalCompletion_difference]
  exact (C113.ThermalSpectral.completion_energy_width_bound hH hβ _).trans
    (mul_le_mul_of_nonneg_left (effectDifference_norm_le_diamond L K)
      (widthCoefficient_nonneg hH hβ))

/-- Eq. (16): continuity of the literal entire canonical state-acting forward
GKSL expression, including both CP terms, both anticommutators and both
Hamiltonian commutators. Finite Kraus lists need not have the same index type,
be label-aligned, be centered, or be KMS closed. -/
theorem canonicalGenerator_continuity [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ) :
    diamondNorm (generatorMap (canonicalCompletion hH β L) L -
      generatorMap (canonicalCompletion hH β K) K) ≤
      2 * (1 + C113.ThermalNormBound.g
        (β * C113.ThermalNormBound.energyWidth hH.eigenvalues)) *
      diamondNorm (noiseDifference L K) := by
  have hb := generatorDifference_diamond_bound
    (canonicalCompletion hH β L) (canonicalCompletion hH β K) L K
  have hQ := effectDifference_norm_le_diamond L K
  have hB := canonicalCompletion_continuity hH hβ L K
  nlinarith

/-- The maps in the continuity verdict act by the literal full source formula. -/
lemma canonicalGenerator_difference_apply {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (β : ℝ) (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ) (X : Matrix n n ℂ) :
    (generatorMap (canonicalCompletion hH β L) L -
      generatorMap (canonicalCompletion hH β K) K) X =
      C113.generator (canonicalCompletion hH β L) L X -
      C113.generator (canonicalCompletion hH β K) K X := by
  simp only [LinearMap.sub_apply, generatorMap_apply]

/-- Joined finite-Kraus Corollary B, equations (14), (15), and (16). -/
theorem finiteKraus_corollaryB [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ) :
    let e := diamondNorm (noiseDifference L K)
    let c := C113.ThermalNormBound.g
      (β * C113.ThermalNormBound.energyWidth hH.eigenvalues)
    ‖effectDifference L K‖ ≤ e ∧
    ‖canonicalCompletion hH β L - canonicalCompletion hH β K‖ ≤ c * e ∧
    diamondNorm (generatorMap (canonicalCompletion hH β L) L -
      generatorMap (canonicalCompletion hH β K) K) ≤ 2 * (1 + c) * e :=
  ⟨effectDifference_norm_le_diamond L K, canonicalCompletion_continuity hH hβ L K,
    canonicalGenerator_continuity hH hβ L K⟩

end C113.SchattenOne
