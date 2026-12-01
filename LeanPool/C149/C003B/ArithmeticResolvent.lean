/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Inverse arithmetic maps and spectral divided logarithms
-/

@[expose] public section

noncomputable section
open scoped Interval ComplexOrder Matrix.Norms.L2Operator
open Matrix Unitary MeasureTheory

namespace C003B.ArithmeticResolvent

/-- The eigenvalue of `(1-t)L_R+t R_R` on a matrix unit. -/
def arithmeticMean (x y t : ℝ) : ℝ := (1-t)*x+t*y

lemma arithmeticMean_pos {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < arithmeticMean x y t := by
  unfold arithmeticMean
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (le_of_lt hx),
    mul_nonneg ht.1 (le_of_lt hy)]

lemma continuousOn_inv_arithmeticMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ContinuousOn (fun t => (arithmeticMean x y t)⁻¹) (Set.Icc (0 : ℝ) 1) := by
  apply ContinuousOn.inv₀ (by unfold arithmeticMean; fun_prop)
  intro t ht
  exact (arithmeticMean_pos hx hy ht).ne'

lemma intervalIntegrable_inv_arithmeticMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (fun t => (arithmeticMean x y t)⁻¹) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  simpa only [Set.uIcc_of_le zero_le_one] using continuousOn_inv_arithmeticMean hx hy

/-- Divided logarithm, with the correct coincident-eigenvalue branch. -/
def dividedLog (x y : ℝ) : ℝ :=
  if x = y then x⁻¹ else (Real.log x - Real.log y)/(x-y)

@[simp] lemma dividedLog_self (x : ℝ) : dividedLog x x = x⁻¹ := by
  simp [dividedLog]

lemma dividedLog_symm (x y : ℝ) : dividedLog x y = dividedLog y x := by
  by_cases hxy : x = y
  · subst y; rfl
  · simp only [dividedLog, ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]
    rw [← neg_sub (Real.log x), ← neg_sub x, neg_div_neg_eq]

lemma dividedLog_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < dividedLog x y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · rw [dividedLog, ite_eq_right hlt.ne]
    exact div_pos_of_neg_of_neg
      (sub_neg.mpr (Real.strictMonoOn_log hx hy hlt)) (sub_neg.mpr hlt)
  · subst y
    simpa using inv_pos.mpr hx
  · rw [dividedLog, ite_eq_right hgt.ne']
    exact div_pos (sub_pos.mpr (Real.strictMonoOn_log hy hx hgt)) (sub_pos.mpr hgt)

/-- The scalar arithmetic-resolvent integral, including repeated eigenvalues. -/
theorem integral_inv_arithmeticMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∫ t in (0 : ℝ)..1, (arithmeticMean x y t)⁻¹) = dividedLog x y := by
  by_cases hxy : x = y
  · subst y
    have hm : ∀ t, arithmeticMean x x t = x := by intro t; unfold arithmeticMean; ring
    simp [hm, dividedLog]
  · have hyx : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    have hm : (fun t => (arithmeticMean x y t)⁻¹) =
        (fun t => ((y-x)*t+x)⁻¹) := by
      funext t
      congr 1
      unfold arithmeticMean
      ring
    rw [hm, intervalIntegral.integral_comp_mul_add (f := fun z : ℝ => z⁻¹) hyx]
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel]
    rw [integral_inv_of_pos hx hy, Real.log_div hy.ne' hx.ne']
    simp only [dividedLog, ite_eq_right hxy, smul_eq_mul]
    field_simp
    ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Actual arithmetic left/right multiplication superoperator. -/
def arithmetic (R : Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ((1-t : ℝ) : ℂ) • (R * X) + (t : ℂ) • (X * R)

/-- The same actual superoperator, with its complex-linear structure exposed. -/
def arithmeticLinearMap (R : Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  ((1-t : ℝ) : ℂ) • LinearMap.mulLeft ℂ R + (t : ℂ) • LinearMap.mulRight ℂ R

@[simp] lemma arithmeticLinearMap_apply (R : Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) :
    arithmeticLinearMap R t X = arithmetic R t X := rfl

/-- Diagonal matrix with the given real entries embedded in ℂ. -/
def realDiagonal (p : n → ℝ) : Matrix n n ℂ := diagonal fun i => (p i : ℂ)

/-- Entrywise spectral multiplier; no derivative identification is built into the definition. -/
def schur (q : n → n → ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  fun i j => (q i j : ℂ) * X i j

lemma arithmetic_diagonal_apply (p : n → ℝ) (t : ℝ) (X : Matrix n n ℂ) (i j : n) :
    arithmetic (realDiagonal p) t X i j =
      (arithmeticMean (p i) (p j) t : ℂ) * X i j := by
  simp [arithmetic, realDiagonal, arithmeticMean, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]
  ring

/-- Matrix obtained by conjugating a real diagonal by the given unitary. -/
def spectralMatrix (U : unitary (Matrix n n ℂ)) (p : n → ℝ) : Matrix n n ℂ :=
  conjStarAlgAut ℂ _ U (realDiagonal p)

/-- Resolve the arithmetic map by entrywise reciprocal scaling in the given basis. -/
def spectralResolvent (U : unitary (Matrix n n ℂ)) (p : n → ℝ)
    (t : ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  let φ := conjStarAlgAut ℂ (Matrix n n ℂ) U
  φ (schur (fun i j => (arithmeticMean (p i) (p j) t)⁻¹) (φ.symm X))

/-- Apply divided logarithms entrywise in the given spectral basis. -/
def spectralDividedLog (U : unitary (Matrix n n ℂ)) (p : n → ℝ)
    (X : Matrix n n ℂ) : Matrix n n ℂ :=
  let φ := conjStarAlgAut ℂ (Matrix n n ℂ) U
  φ (schur (fun i j => dividedLog (p i) (p j)) (φ.symm X))

lemma arithmetic_conjugate (U : unitary (Matrix n n ℂ))
    (R X : Matrix n n ℂ) (t : ℝ) :
    arithmetic (conjStarAlgAut ℂ _ U R) t (conjStarAlgAut ℂ _ U X) =
      conjStarAlgAut ℂ _ U (arithmetic R t X) := by
  unfold arithmetic
  rw [map_add, map_smul, map_smul, map_mul, map_mul]

lemma arithmetic_spectralResolvent (U : unitary (Matrix n n ℂ)) (p : n → ℝ)
    (hp : ∀ i, 0 < p i) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (X : Matrix n n ℂ) :
    arithmetic (spectralMatrix U p) t (spectralResolvent U p t X) = X := by
  let φ := conjStarAlgAut ℂ (Matrix n n ℂ) U
  change arithmetic (φ (realDiagonal p)) t
    (φ (schur (fun i j => (arithmeticMean (p i) (p j) t)⁻¹) (φ.symm X))) = X
  rw [arithmetic_conjugate]
  have hh : arithmetic (realDiagonal p) t
      (schur (fun i j => (arithmeticMean (p i) (p j) t)⁻¹) (φ.symm X)) = φ.symm X := by
    ext i j
    rw [arithmetic_diagonal_apply]
    simp only [schur, Complex.ofReal_inv]
    rw [← mul_assoc, mul_inv_cancel₀, one_mul]
    exact_mod_cast (arithmeticMean_pos (hp i) (hp j) ht).ne'
  rw [hh, φ.apply_symm_apply]

lemma spectralResolvent_arithmetic (U : unitary (Matrix n n ℂ)) (p : n → ℝ)
    (hp : ∀ i, 0 < p i) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (X : Matrix n n ℂ) :
    spectralResolvent U p t (arithmetic (spectralMatrix U p) t X) = X := by
  let φ := conjStarAlgAut ℂ (Matrix n n ℂ) U
  have hx : X = φ (φ.symm X) := (φ.apply_symm_apply X).symm
  conv_lhs => rw [hx]
  unfold spectralMatrix spectralResolvent
  rw [arithmetic_conjugate]
  change φ (schur _ (φ.symm (φ (arithmetic (realDiagonal p) t (φ.symm X))))) = X
  rw [φ.symm_apply_apply]
  have hh : schur (fun i j => (arithmeticMean (p i) (p j) t)⁻¹)
      (arithmetic (realDiagonal p) t (φ.symm X)) = φ.symm X := by
    ext i j
    simp only [schur, arithmetic_diagonal_apply, Complex.ofReal_inv]
    rw [← mul_assoc, inv_mul_cancel₀, one_mul]
    exact_mod_cast (arithmeticMean_pos (hp i) (hp j) ht).ne'
  rw [hh, φ.apply_symm_apply]

omit [Fintype n] [DecidableEq n] in
lemma continuousOn_diagonalResolvent (p : n → ℝ) (hp : ∀ i, 0 < p i)
    (X : Matrix n n ℂ) :
    ContinuousOn (fun t => schur (fun i j => (arithmeticMean (p i) (p j) t)⁻¹) X)
      (Set.Icc (0 : ℝ) 1) := by
  apply continuousOn_pi.2
  intro i
  apply continuousOn_pi.2
  intro j
  exact (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_inv_arithmeticMean (hp i) (hp j))).mul continuousOn_const

lemma continuousOn_spectralResolvent (U : unitary (Matrix n n ℂ)) (p : n → ℝ)
    (hp : ∀ i, 0 < p i) (X : Matrix n n ℂ) :
    ContinuousOn (fun t => spectralResolvent U p t X) (Set.Icc (0 : ℝ) 1) := by
  let φ := conjStarAlgAut ℂ (Matrix n n ℂ) U
  exact φ.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn
    (continuousOn_diagonalResolvent p hp (φ.symm X))

lemma intervalIntegrable_spectralResolvent (U : unitary (Matrix n n ℂ)) (p : n → ℝ)
    (hp : ∀ i, 0 < p i) (X : Matrix n n ℂ) :
    IntervalIntegrable (fun t => spectralResolvent U p t X) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  simpa only [Set.uIcc_of_le zero_le_one] using continuousOn_spectralResolvent U p hp X

/-- Continuous linear map evaluating matrix entry `(i, j)`. -/
def entryCLM (i j : n) : Matrix n n ℂ →L[ℂ] ℂ :=
  ({ toFun := fun X => X i j
     map_add' := by intros; rfl
     map_smul' := by intros; rfl } : Matrix n n ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap

lemma integral_diagonalResolvent (p : n → ℝ) (hp : ∀ i, 0 < p i)
    (X : Matrix n n ℂ) :
    (∫ t in (0 : ℝ)..1, schur (fun i j => (arithmeticMean (p i) (p j) t)⁻¹) X) =
      schur (fun i j => dividedLog (p i) (p j)) X := by
  have hint : IntervalIntegrable
      (fun t => schur (fun i j => (arithmeticMean (p i) (p j) t)⁻¹) X) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le zero_le_one] using continuousOn_diagonalResolvent p hp X
  ext i j
  have he := (entryCLM i j).intervalIntegral_comp_comm hint
  change (∫ t in (0 : ℝ)..1, ((arithmeticMean (p i) (p j) t)⁻¹ : ℝ) * X i j) = _ at he
  change (entryCLM i j) (∫ t in (0 : ℝ)..1,
    schur (fun i j => (arithmeticMean (p i) (p j) t)⁻¹) X) = _
  rw [← he]
  simp only [schur]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    integral_inv_arithmeticMean (hp i) (hp j)]

/-- Actual matrix-valued Bochner integral of the inverse arithmetic map is the
spectral divided-logarithm multiplier. This theorem does not yet assert that this
multiplier is the Fréchet derivative of CFC matrix logarithm. -/
theorem integral_spectralResolvent (U : unitary (Matrix n n ℂ)) (p : n → ℝ)
    (hp : ∀ i, 0 < p i) (X : Matrix n n ℂ) :
    (∫ t in (0 : ℝ)..1, spectralResolvent U p t X) = spectralDividedLog U p X := by
  let φ := conjStarAlgAut ℂ (Matrix n n ℂ) U
  let L : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
    φ.toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
  have hint : IntervalIntegrable
      (fun t => schur (fun i j => (arithmeticMean (p i) (p j) t)⁻¹) (φ.symm X))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le zero_le_one] using
      continuousOn_diagonalResolvent p hp (φ.symm X)
  change (∫ t in (0 : ℝ)..1, L (schur (fun i j => (arithmeticMean (p i) (p j) t)⁻¹)
    (φ.symm X))) = φ (schur (fun i j => dividedLog (p i) (p j)) (φ.symm X))
  rw [L.intervalIntegral_comp_comm hint, integral_diagonalResolvent p hp]
  rfl

omit [Fintype n] [DecidableEq n] in
/-- Every real symmetric Schur multiplier preserves the actual Hermitian subspace. -/
lemma schur_isHermitian (q : n → n → ℝ) (hq : ∀ i j, q i j = q j i)
    (X : Matrix n n ℂ) (hX : X.IsHermitian) : (schur q X).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [schur, hq j i, hX.apply i j]

lemma spectralDividedLog_isHermitian (U : unitary (Matrix n n ℂ)) (p : n → ℝ)
    (X : Matrix n n ℂ) (hX : X.IsHermitian) : (spectralDividedLog U p X).IsHermitian := by
  let φ := conjStarAlgAut ℂ (Matrix n n ℂ) U
  have hx : (φ.symm X).IsHermitian := (hX.isSelfAdjoint.map φ.symm).isHermitian
  exact ((schur_isHermitian (fun i j => dividedLog (p i) (p j))
    (fun i j => dividedLog_symm (p i) (p j)) (φ.symm X) hx).isSelfAdjoint.map φ).isHermitian

lemma spectralDividedLog_spectralMatrix (U : unitary (Matrix n n ℂ))
    (p h : n → ℝ) :
    spectralDividedLog U p (spectralMatrix U h) =
      spectralMatrix U (fun i => (p i)⁻¹ * h i) := by
  unfold spectralDividedLog spectralMatrix
  dsimp only
  rw [StarAlgEquiv.symm_apply_apply]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp [schur, realDiagonal, dividedLog]
  · simp [schur, realDiagonal, hij]

lemma spectralDividedLog_base (U : unitary (Matrix n n ℂ)) (p : n → ℝ)
    (hp : ∀ i, 0 < p i) : spectralDividedLog U p (spectralMatrix U p) = 1 := by
  rw [spectralDividedLog_spectralMatrix]
  have hp' : (fun i => (p i)⁻¹ * p i) = (fun _ : n => (1:ℝ)) := by
    funext i
    exact inv_mul_cancel₀ (hp i).ne'
  rw [hp']
  simp [spectralMatrix, realDiagonal]

/-- Canonical spectral realization from the actual spectral theorem of a faithful matrix. -/
def faithfulResolvent (R : Matrix n n ℂ) (hR : R.PosDef)
    (t : ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  spectralResolvent hR.isHermitian.eigenvectorUnitary hR.isHermitian.eigenvalues t X

/-- Divided-logarithm multiplier in the canonical spectral basis of `R`. -/
def faithfulDividedLog (R : Matrix n n ℂ) (hR : R.PosDef)
    (X : Matrix n n ℂ) : Matrix n n ℂ :=
  spectralDividedLog hR.isHermitian.eigenvectorUnitary hR.isHermitian.eigenvalues X

lemma faithfulDividedLog_isHermitian (R : Matrix n n ℂ) (hR : R.PosDef)
    (X : Matrix n n ℂ) (hX : X.IsHermitian) : (faithfulDividedLog R hR X).IsHermitian :=
  spectralDividedLog_isHermitian hR.isHermitian.eigenvectorUnitary
    hR.isHermitian.eigenvalues X hX

lemma faithful_spectralMatrix (R : Matrix n n ℂ) (hR : R.PosDef) :
    spectralMatrix hR.isHermitian.eigenvectorUnitary hR.isHermitian.eigenvalues = R := by
  exact hR.isHermitian.spectral_theorem.symm

lemma faithfulDividedLog_base (R : Matrix n n ℂ) (hR : R.PosDef) :
    faithfulDividedLog R hR R = 1 := by
  have h := spectralDividedLog_base hR.isHermitian.eigenvectorUnitary
    hR.isHermitian.eigenvalues hR.eigenvalues_pos
  rw [faithful_spectralMatrix R hR] at h
  exact h

/-- Two-sided inverse of the actual arithmetic superoperator for every faithful
finite complex matrix, including the endpoint parameters. -/
theorem arithmetic_faithfulResolvent (R : Matrix n n ℂ) (hR : R.PosDef)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (X : Matrix n n ℂ) :
    arithmetic R t (faithfulResolvent R hR t X) = X := by
  have h := arithmetic_spectralResolvent hR.isHermitian.eigenvectorUnitary
    hR.isHermitian.eigenvalues hR.eigenvalues_pos t ht X
  rw [faithful_spectralMatrix R hR] at h
  exact h

theorem faithfulResolvent_arithmetic (R : Matrix n n ℂ) (hR : R.PosDef)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (X : Matrix n n ℂ) :
    faithfulResolvent R hR t (arithmetic R t X) = X := by
  have h := spectralResolvent_arithmetic hR.isHermitian.eigenvectorUnitary
    hR.isHermitian.eigenvalues hR.eigenvalues_pos t ht X
  rw [faithful_spectralMatrix R hR] at h
  exact h

omit [DecidableEq n] in
lemma arithmetic_bijective (R : Matrix n n ℂ) (hR : R.PosDef)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Function.Bijective (arithmetic R t) := by
  classical
  constructor
  · intro X Y heq
    have h := congrArg (faithfulResolvent R hR t) heq
    simpa only [faithfulResolvent_arithmetic R hR t ht] using h
  · intro X
    exact ⟨faithfulResolvent R hR t X, arithmetic_faithfulResolvent R hR t ht X⟩

/-- The arithmetic map is a genuine invertible linear operator; its inverse is
exactly the constructed arithmetic resolvent. -/
def arithmeticLinearEquiv (R : Matrix n n ℂ) (hR : R.PosDef)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Matrix n n ℂ ≃ₗ[ℂ] Matrix n n ℂ where
  toFun := arithmetic R t
  map_add' := (arithmeticLinearMap R t).map_add
  map_smul' := (arithmeticLinearMap R t).map_smul
  invFun := faithfulResolvent R hR t
  left_inv := faithfulResolvent_arithmetic R hR t ht
  right_inv := arithmetic_faithfulResolvent R hR t ht

@[simp] lemma arithmeticLinearEquiv_symm_apply (R : Matrix n n ℂ) (hR : R.PosDef)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (X : Matrix n n ℂ) :
    (arithmeticLinearEquiv R hR t ht).symm X = faithfulResolvent R hR t X := rfl

/-- Inverse uniqueness identifies every positive unitary diagonalization with
our canonical spectral-theorem construction. -/
theorem spectralResolvent_eq_faithfulResolvent (R : Matrix n n ℂ) (hR : R.PosDef)
    (U : unitary (Matrix n n ℂ)) (p : n → ℝ) (hp : ∀ i, 0 < p i)
    (hrep : R = spectralMatrix U p) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (X : Matrix n n ℂ) : spectralResolvent U p t X = faithfulResolvent R hR t X := by
  apply (arithmetic_bijective R hR t ht).injective
  rw [arithmetic_faithfulResolvent R hR t ht, hrep]
  exact arithmetic_spectralResolvent U p hp t ht X

lemma intervalIntegrable_faithfulResolvent (R : Matrix n n ℂ) (hR : R.PosDef)
    (X : Matrix n n ℂ) :
    IntervalIntegrable (fun t => faithfulResolvent R hR t X) volume 0 1 :=
  intervalIntegrable_spectralResolvent hR.isHermitian.eigenvectorUnitary
    hR.isHermitian.eigenvalues hR.eigenvalues_pos X

/-- Genuine inverse-superoperator Bochner integral for arbitrary finite faithful
matrices. The right side is an actual spectral divided-logarithm map. -/
theorem integral_faithfulResolvent (R : Matrix n n ℂ) (hR : R.PosDef)
    (X : Matrix n n ℂ) :
    (∫ t in (0 : ℝ)..1, faithfulResolvent R hR t X) = faithfulDividedLog R hR X :=
  integral_spectralResolvent hR.isHermitian.eigenvectorUnitary
    hR.isHermitian.eigenvalues hR.eigenvalues_pos X

/-- The integrated divided-log map is independent of the positive spectral
representation, including freedom inside repeated-eigenvalue subspaces. -/
theorem spectralDividedLog_eq_faithfulDividedLog (R : Matrix n n ℂ) (hR : R.PosDef)
    (U : unitary (Matrix n n ℂ)) (p : n → ℝ) (hp : ∀ i, 0 < p i)
    (hrep : R = spectralMatrix U p) (X : Matrix n n ℂ) :
    spectralDividedLog U p X = faithfulDividedLog R hR X := by
  rw [← integral_spectralResolvent U p hp, ← integral_faithfulResolvent R hR]
  apply intervalIntegral.integral_congr
  intro t ht
  apply spectralResolvent_eq_faithfulResolvent R hR U p hp hrep t
  simpa only [Set.uIcc_of_le zero_le_one] using ht

end C003B.ArithmeticResolvent
