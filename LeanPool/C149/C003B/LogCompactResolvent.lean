/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.LogSpectralSlice
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Compact resolvent formulas for the matrix logarithm

Diagonalization identifies the logarithm and its sandwich derivative with compact integrals.
-/

@[expose] public section

noncomputable section
open scoped Interval ComplexOrder Matrix.Norms.L2Operator Topology
open Matrix Unitary MeasureTheory
namespace C003B.LogCompactResolvent
open ArithmeticResolvent LogSpectralSlice
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The ordinary affine pencil used in the compact logarithm integral. -/
def pencil (A : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ := 1 + t • (A-1)

/-- An ambient extension of the logarithm integrand, defined with the ordinary ring inverse. -/
def logIntegrand (A : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  (A-1) * Ring.inverse (pencil A t)

/-- Noncommuting derivative of the compact integrand. -/
def sandwichCLM (A : Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  ContinuousLinearMap.mulLeftRight ℝ _ (Ring.inverse (pencil A t))
    (Ring.inverse (pencil A t))

lemma pencil_spectralMatrix (U : unitary (Matrix n n ℂ)) (p : n → ℝ) (t : ℝ) :
    pencil (spectralMatrix U p) t =
      spectralMatrix U (fun i => arithmeticMean 1 (p i) t) := by
  unfold pencil spectralMatrix
  have hm (X : Matrix n n ℂ) :
      (conjStarAlgAut ℂ (Matrix n n ℂ) U) (t • X) =
        t • (conjStarAlgAut ℂ (Matrix n n ℂ) U) X := by
    exact ((conjStarAlgAut ℂ (Matrix n n ℂ) U).toAlgEquiv.toLinearMap.restrictScalars ℝ).map_smul
      t X
  rw [← map_one (conjStarAlgAut ℂ (Matrix n n ℂ) U), ← map_sub, ← hm, ← map_add]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j
    simp [realDiagonal, arithmeticMean]
    ring
  · simp [realDiagonal, h]

lemma realDiagonal_isUnit (p : n → ℝ) (hp : ∀ i, p i ≠ 0) :
    IsUnit (realDiagonal p) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨realDiagonal (fun i => (p i)⁻¹), ?_⟩
  · ext i j
    by_cases h : i = j
    · subst j; simp [realDiagonal, hp]
    · simp [realDiagonal, h]

lemma pencil_isUnit (A : Matrix n n ℂ) (hA : A.PosDef) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsUnit (pencil A t) := by
  rw [← faithful_spectralMatrix A hA, pencil_spectralMatrix]
  exact (realDiagonal_isUnit _ (fun i =>
    (arithmeticMean_pos zero_lt_one (hA.eigenvalues_pos i) ht).ne')).map
      (conjStarAlgAut ℂ _ hA.isHermitian.eigenvectorUnitary).toMonoidHom

lemma integral_scalar_log {x : ℝ} (hx : 0 < x) :
    (∫ t in (0 : ℝ)..1, (x-1) * (arithmeticMean 1 x t)⁻¹) = Real.log x := by
  rw [intervalIntegral.integral_const_mul, integral_inv_arithmeticMean zero_lt_one hx]
  by_cases h : (1 : ℝ) = x
  · subst x; simp
  · rw [dividedLog, ite_eq_right h, Real.log_one, zero_sub]
    field_simp
    ring

lemma integral_scalar_sandwich {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∫ t in (0 : ℝ)..1,
      (arithmeticMean 1 x t)⁻¹ * (arithmeticMean 1 y t)⁻¹) = dividedLog x y := by
  have hc : ContinuousOn (fun t =>
      (arithmeticMean 1 x t)⁻¹ * (arithmeticMean 1 y t)⁻¹) (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_inv_arithmeticMean zero_lt_one hx).mul
      (continuousOn_inv_arithmeticMean zero_lt_one hy)
  have hint : IntervalIntegrable (fun t =>
      (arithmeticMean 1 x t)⁻¹ * (arithmeticMean 1 y t)⁻¹) volume 0 1 := by
    exact hc.intervalIntegrable_of_Icc zero_le_one
  by_cases hxy : x = y
  · subst y
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => t / arithmeticMean 1 x t)
          ((arithmeticMean 1 x t)⁻¹ * (arithmeticMean 1 x t)⁻¹) t := by
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa using ht
      have hb := (arithmeticMean_pos zero_lt_one hx ht').ne'
      have hm : HasDerivAt (fun t => arithmeticMean 1 x t) (x-1) t := by
        convert! (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).mul_const 1).add
          ((hasDerivAt_id t).mul_const x) using 1
        simp only [zero_sub, mul_one, one_mul]
        ring
      convert! (hasDerivAt_id t).div hm hb using 1
      field_simp
      unfold arithmeticMean
      simp only [id_eq]
      ring
    simpa [arithmeticMean] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  · have heq : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        (arithmeticMean 1 x t)⁻¹ * (arithmeticMean 1 y t)⁻¹ =
        ((x-1) * (arithmeticMean 1 x t)⁻¹ -
         (y-1) * (arithmeticMean 1 y t)⁻¹) / (x-y) := by
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa using ht
      have hbx := (arithmeticMean_pos zero_lt_one hx ht').ne'
      have hby := (arithmeticMean_pos zero_lt_one hy ht').ne'
      field_simp
      unfold arithmeticMean
      ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_div,
      intervalIntegral.integral_sub]
    · rw [integral_scalar_log hx, integral_scalar_log hy, dividedLog, ite_eq_right hxy]
    · exact (intervalIntegrable_inv_arithmeticMean zero_lt_one hx).const_mul (x-1)
    · exact (intervalIntegrable_inv_arithmeticMean zero_lt_one hy).const_mul (y-1)


lemma inverse_realDiagonal (p : n → ℝ) (hp : ∀ i, p i ≠ 0) :
    Ring.inverse (realDiagonal p) = realDiagonal (fun i => (p i)⁻¹) := by
  have hprod : realDiagonal p * realDiagonal (fun i => (p i)⁻¹) = 1 := by
    ext i j
    by_cases h : i = j
    · subst j; simp [realDiagonal, hp]
    · simp [realDiagonal, h]
  calc
    Ring.inverse (realDiagonal p) = Ring.inverse (realDiagonal p) *
        (realDiagonal p * realDiagonal (fun i => (p i)⁻¹)) := by rw [hprod, mul_one]
    _ = realDiagonal (fun i => (p i)⁻¹) := by
      rw [← mul_assoc, Ring.inverse_mul_cancel _ (realDiagonal_isUnit p hp), one_mul]

lemma inverse_pencil_spectralMatrix (U : unitary (Matrix n n ℂ)) (p : n → ℝ)
    (hp : ∀ i, 0 < p i) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Ring.inverse (pencil (spectralMatrix U p) t) =
      spectralMatrix U (fun i => (arithmeticMean 1 (p i) t)⁻¹) := by
  rw [pencil_spectralMatrix]
  unfold spectralMatrix
  rw [← (realDiagonal_isUnit _ (fun i =>
    (arithmeticMean_pos zero_lt_one (hp i) ht).ne')).map_ringInverse
      (conjStarAlgAut ℂ (Matrix n n ℂ) U), inverse_realDiagonal]
  intro i
  exact (arithmeticMean_pos zero_lt_one (hp i) ht).ne'

lemma logIntegrand_spectralMatrix (U : unitary (Matrix n n ℂ)) (p : n → ℝ)
    (hp : ∀ i, 0 < p i) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    logIntegrand (spectralMatrix U p) t = spectralMatrix U
      (fun i => (p i-1) * (arithmeticMean 1 (p i) t)⁻¹) := by
  rw [logIntegrand, inverse_pencil_spectralMatrix U p hp t ht]
  unfold spectralMatrix
  rw [← map_one (conjStarAlgAut ℂ (Matrix n n ℂ) U), ← map_sub, ← map_mul]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j; simp [realDiagonal, Matrix.mul_diagonal, Complex.ofReal_mul]
  · simp [realDiagonal, Matrix.mul_diagonal, h]

lemma integral_spectralMatrix (U : unitary (Matrix n n ℂ)) (f : ℝ → n → ℝ)
    (hf : ∀ i, IntervalIntegrable (fun t => f t i) volume 0 1) :
    (∫ t in (0 : ℝ)..1, spectralMatrix U (f t)) =
      spectralMatrix U (fun i => ∫ t in (0 : ℝ)..1, f t i) := by
  let L := spectralCLM U
  have hg : IntervalIntegrable f volume 0 1 := by
    exact ⟨integrable_pi_iff.mpr (fun i => (hf i).1),
      integrable_pi_iff.mpr (fun i => (hf i).2)⟩
  change (∫ t in (0 : ℝ)..1, L (f t)) = L (fun i => ∫ t in (0 : ℝ)..1, f t i)
  rw [L.intervalIntegral_comp_comm hg]
  congr 1
  ext i
  exact ((ContinuousLinearMap.proj i : (n → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hg).symm

/-- The actual CFC logarithm equals a compact Bochner resolvent integral at every
faithful matrix. No differential identification is assumed. -/
theorem matrixLog_eq_integral_logIntegrand (A : Matrix n n ℂ) (hA : A.PosDef) :
    matrixLog A = ∫ t in (0 : ℝ)..1, logIntegrand A t := by
  let U := hA.isHermitian.eigenvectorUnitary
  let p := hA.isHermitian.eigenvalues
  have hp : ∀ i, 0 < p i := hA.eigenvalues_pos
  have hrep : spectralMatrix U p = A := faithful_spectralMatrix A hA
  rw [← hrep, matrixLog_spectralMatrix]
  have heq : (∫ t in (0 : ℝ)..1, logIntegrand (spectralMatrix U p) t) =
      ∫ t in (0 : ℝ)..1, spectralMatrix U
        (fun i => (p i-1) * (arithmeticMean 1 (p i) t)⁻¹) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact logIntegrand_spectralMatrix U p hp t (by simpa using ht)
  rw [heq, integral_spectralMatrix U _ (fun i =>
    (intervalIntegrable_inv_arithmeticMean zero_lt_one (hp i)).const_mul (p i-1))]
  congr 1
  ext i
  exact (integral_scalar_log (hp i)).symm

/-- The sandwich derivative integrand has its exact arbitrary-matrix entry
multiplier in a fixed eigenbasis; X is not required to commute with A. -/
lemma sandwich_spectralMatrix (U : unitary (Matrix n n ℂ)) (p : n → ℝ)
    (hp : ∀ i, 0 < p i) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (X : Matrix n n ℂ) :
    sandwichCLM (spectralMatrix U p) t X =
      (conjStarAlgAut ℂ (Matrix n n ℂ) U)
        (schur (fun i j => (arithmeticMean 1 (p i) t)⁻¹ *
          (arithmeticMean 1 (p j) t)⁻¹)
          ((conjStarAlgAut ℂ (Matrix n n ℂ) U).symm X)) := by
  simp only [sandwichCLM, ContinuousLinearMap.mulLeftRight_apply]
  rw [inverse_pencil_spectralMatrix U p hp t ht]
  let φ := conjStarAlgAut ℂ (Matrix n n ℂ) U
  have hX : X = φ (φ.symm X) := (φ.apply_symm_apply X).symm
  conv_lhs => rw [hX]
  unfold spectralMatrix
  rw [← map_mul, ← map_mul]
  congr 1
  ext i j
  simp only [realDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, schur]
  change ((↑((arithmeticMean 1 (p i) t)⁻¹):ℂ) * (φ.symm X) i j) *
      ↑((arithmeticMean 1 (p j) t)⁻¹) =
    ↑((arithmeticMean 1 (p i) t)⁻¹ * (arithmeticMean 1 (p j) t)⁻¹) * (φ.symm X) i j
  push_cast
  ring

omit [Fintype n] [DecidableEq n] in
lemma continuousOn_schurSandwich (p : n → ℝ) (hp : ∀ i, 0 < p i)
    (X : Matrix n n ℂ) : ContinuousOn (fun t =>
      schur (fun i j => (arithmeticMean 1 (p i) t)⁻¹ *
        (arithmeticMean 1 (p j) t)⁻¹) X) (Set.Icc (0 : ℝ) 1) := by
  apply continuousOn_pi.2
  intro i
  apply continuousOn_pi.2
  intro j
  exact (Complex.continuous_ofReal.comp_continuousOn
    ((continuousOn_inv_arithmeticMean zero_lt_one (hp i)).mul
      (continuousOn_inv_arithmeticMean zero_lt_one (hp j)))).mul continuousOn_const

lemma integral_schurSandwich (p : n → ℝ) (hp : ∀ i, 0 < p i)
    (X : Matrix n n ℂ) :
    (∫ t in (0 : ℝ)..1,
      schur (fun i j => (arithmeticMean 1 (p i) t)⁻¹ *
        (arithmeticMean 1 (p j) t)⁻¹) X) =
      schur (fun i j => dividedLog (p i) (p j)) X := by
  have hint : IntervalIntegrable (fun t =>
      schur (fun i j => (arithmeticMean 1 (p i) t)⁻¹ *
        (arithmeticMean 1 (p j) t)⁻¹) X) volume 0 1 :=
    (continuousOn_schurSandwich p hp X).intervalIntegrable_of_Icc zero_le_one
  ext i j
  have he := (entryCLM i j).intervalIntegral_comp_comm hint
  change (∫ t in (0 : ℝ)..1,
    (((arithmeticMean 1 (p i) t)⁻¹ * (arithmeticMean 1 (p j) t)⁻¹ : ℝ) : ℂ) * X i j) = _ at he
  change (entryCLM i j) (∫ t in (0 : ℝ)..1,
    schur (fun i j => (arithmeticMean 1 (p i) t)⁻¹ *
      (arithmeticMean 1 (p j) t)⁻¹) X) = _
  rw [← he]
  simp only [schur]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    integral_scalar_sandwich (hp i) (hp j)]

/-- The compact sandwich integral equals the already verified arithmetic
inverse-superoperator integral for arbitrary tangents, without commutativity. -/
theorem integral_sandwichCLM (A : Matrix n n ℂ) (hA : A.PosDef) (X : Matrix n n ℂ) :
    (∫ t in (0 : ℝ)..1, sandwichCLM A t X) = faithfulDividedLog A hA X := by
  let U := hA.isHermitian.eigenvectorUnitary
  let p := hA.isHermitian.eigenvalues
  let φ := conjStarAlgAut ℂ (Matrix n n ℂ) U
  let L : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
    φ.toAlgEquiv.toLinearMap.toContinuousLinearMap
  have hp : ∀ i, 0 < p i := hA.eigenvalues_pos
  have hrep : spectralMatrix U p = A := faithful_spectralMatrix A hA
  have hint : IntervalIntegrable (fun t => schur
      (fun i j => (arithmeticMean 1 (p i) t)⁻¹ *
        (arithmeticMean 1 (p j) t)⁻¹) (φ.symm X)) volume 0 1 :=
    (continuousOn_schurSandwich p hp (φ.symm X)).intervalIntegrable_of_Icc zero_le_one
  have heq : (∫ t in (0 : ℝ)..1, sandwichCLM A t X) =
      ∫ t in (0 : ℝ)..1, L (schur
        (fun i j => (arithmeticMean 1 (p i) t)⁻¹ *
          (arithmeticMean 1 (p j) t)⁻¹) (φ.symm X)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [← hrep]
    exact sandwich_spectralMatrix U p hp t (by simpa using ht) X
  rw [heq, L.intervalIntegral_comp_comm hint, integral_schurSandwich p hp]
  rfl

end C003B.LogCompactResolvent
