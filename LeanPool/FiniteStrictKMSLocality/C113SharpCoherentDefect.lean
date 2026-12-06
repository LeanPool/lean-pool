/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113CoherentStability
public import LeanPool.FiniteStrictKMSLocality.C113DiamondCalculus
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! C113 Sharp Coherent Defect for the selected C113 scope. -/

@[expose] public section


noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
namespace C113.CoherentStability
open C113.SchattenOne
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sum of the coherent drift and its conjugation by the modular weight. -/
def defectMatrix (M C : Matrix n n ℂ) := C + M * C * M⁻¹

/-- The difference of left drift multiplication and right adjoint drift multiplication. -/
def defectMap (M C : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  -Complex.I • (leftMulMap (defectMatrix M C) - rightMulMap (defectMatrix M C)ᴴ)

lemma defect_amplification_norm_le (M C : Matrix n n ℂ) {m : Type*}
    [Fintype m] [DecidableEq m] (X : Matrix (n × m) (n × m) ℂ) :
    SchattenOne.norm (C113.matrixAmplification (defectMap M C) X) ≤
      (‖defectMatrix M C‖ + ‖(defectMatrix M C)ᴴ‖) * SchattenOne.norm X := by
  rw [defectMap, matrixAmplification_smul, matrixAmplification_sub, SchattenOne.norm_smul]
  simp only [_root_.norm_neg, Complex.norm_I, one_mul]
  have h := norm_sub_le_all_matrices
    (C113.matrixAmplification (leftMulMap (defectMatrix M C)) X)
    (C113.matrixAmplification (rightMulMap (defectMatrix M C)ᴴ) X)
  have h1 := leftMul_amplification_norm_le (defectMatrix M C) X
  have h2 := rightMul_amplification_norm_le (defectMatrix M C)ᴴ X
  linarith

lemma defect_diamondValues_bddAbove (M C : Matrix n n ℂ) :
    BddAbove (diamondValues (defectMap M C)) := by
  refine ⟨‖defectMatrix M C‖ + ‖(defectMatrix M C)ᴴ‖, ?_⟩
  rintro r ⟨m, X, hX, rfl⟩
  exact (defect_amplification_norm_le M C X).trans
    (mul_le_of_le_one_right (by positivity) hX)

lemma coherent_diamondValues_bddAbove (C : Matrix n n ℂ) :
    BddAbove (diamondValues (coherentMap C)) := by
  refine ⟨2 * ‖C‖, ?_⟩
  rintro r ⟨m, X, hX, rfl⟩
  exact (coherent_amplification_norm_le C X).trans
    (mul_le_of_le_one_right (by positivity) hX)

lemma coherent_diamondNorm_le (C : Matrix n n ℂ) :
    diamondNorm (coherentMap C) ≤ 2 * ‖C‖ := by
  apply csSup_le ⟨0, zero_mem_diamondValues _⟩
  rintro r ⟨m, X, hX, rfl⟩
  exact (coherent_amplification_norm_le C X).trans
    (mul_le_of_le_one_right (by positivity) hX)

lemma coherent_scalar_shift (C : Matrix n n ℂ) (r : ℝ) :
    coherentMap (C - (r : ℂ) • (1 : Matrix n n ℂ)) = coherentMap C := by
  apply LinearMap.ext
  intro X
  change -Complex.I • ((C - (r : ℂ) • 1) * X - X * (C - (r : ℂ) • 1)) =
    -Complex.I • (C * X - X * C)
  simp only [Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

lemma spectral_interval (D : Matrix n n ℂ) (hD : D.IsHermitian) (a b : ℝ)
    (ha : ∀ i, a ≤ hD.eigenvalues i) (hb : ∀ i, hD.eigenvalues i ≤ b) :
    (D - (a : ℂ) • (1 : Matrix n n ℂ)).PosSemidef ∧
      ((b : ℂ) • (1 : Matrix n n ℂ) - D).PosSemidef := by
  let U := hD.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
  have hs : D = f (Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ))) := hD.spectral_theorem
  constructor
  · have hp : (Matrix.diagonal (fun i => ((hD.eigenvalues i - a : ℝ) : ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun i => by
        change (0 : ℂ) ≤ _
        exact_mod_cast sub_nonneg.mpr (ha i))
    have he : D - (a : ℂ) • (1 : Matrix n n ℂ) =
        f (Matrix.diagonal (fun i => ((hD.eigenvalues i - a : ℝ) : ℂ))) := by
      conv_lhs => rw [hs]
      rw [show Matrix.diagonal (fun i => ((hD.eigenvalues i - a : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) - (a : ℂ) • 1 by
          ext i j; by_cases h : i = j <;> simp [h]]
      simp only [map_sub, map_smul, map_one]
    rw [he]
    simpa only [f, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hp.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  · have hp : (Matrix.diagonal (fun i => ((b - hD.eigenvalues i : ℝ) : ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun i => by
        change (0 : ℂ) ≤ _
        exact_mod_cast sub_nonneg.mpr (hb i))
    have he : (b : ℂ) • (1 : Matrix n n ℂ) - D =
        f (Matrix.diagonal (fun i => ((b - hD.eigenvalues i : ℝ) : ℂ))) := by
      conv_lhs => rw [hs]
      rw [show Matrix.diagonal (fun i => ((b - hD.eigenvalues i : ℝ) : ℂ)) =
        (b : ℂ) • 1 - Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) by
          ext i j; by_cases h : i = j <;> simp [h]]
      simp only [map_sub, map_smul, map_one]
    rw [he]
    simpa only [f, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hp.mul_mul_conjTranspose_same (U : Matrix n n ℂ)

lemma sqrt_isUnit {M : Matrix n n ℂ} (hM : M.PosDef) : IsUnit (CFC.sqrt M) := by
  have he := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hi : IsUnit (CFC.sqrt M * CFC.sqrt M) := he.symm ▸ hM.isUnit
  exact isUnit_of_mul_isUnit_left hi


/-- The sum of the two opposite similarity transforms by `S`. -/
def transformedMatrix (S C : Matrix n n ℂ) := S⁻¹ * C * S + S * C * S⁻¹

lemma transformedMatrix_hermitian {S C : Matrix n n ℂ}
    (hS : S.IsHermitian) (hC : C.IsHermitian) : (transformedMatrix S C).IsHermitian := by
  simp only [Matrix.IsHermitian, transformedMatrix, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, hS.eq, hS.inv.eq, hC.eq]
  simp only [Matrix.mul_assoc, add_comm]

lemma transformed_congruence {S C M : Matrix n n ℂ} [Invertible S]
    (hSquare : S * S = M) : S * transformedMatrix S C * S = M * C + C * M := by
  simp only [transformedMatrix, mul_add, add_mul, Matrix.mul_assoc,
    Matrix.mul_inv_cancel_left_of_invertible, Matrix.inv_mul_of_invertible, mul_one]
  rw [← Matrix.mul_assoc S S, hSquare, add_comm]

lemma spectral_interval_transfer {S C M : Matrix n n ℂ} [Invertible S]
    (hS : S.IsHermitian) (hC : C.IsHermitian) (hM : M.PosDef)
    (hSquare : S * S = M) (a b : ℝ)
    (ha : (transformedMatrix S C - (a : ℂ) • 1).PosSemidef)
    (hb : ((b : ℂ) • 1 - transformedMatrix S C).PosSemidef) :
    (C - ((a / 2 : ℝ) : ℂ) • 1).PosSemidef ∧
      (((b / 2 : ℝ) : ℂ) • 1 - C).PosSemidef := by
  have hid (r : ℝ) :
      M * (C - ((r / 2 : ℝ) : ℂ) • 1) + (C - ((r / 2 : ℝ) : ℂ) • 1) * M =
      S * (transformedMatrix S C - (r : ℂ) • 1) * S := by
    simp only [mul_sub, sub_mul]
    rw [transformed_congruence hSquare]
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat, hSquare]
    module
  have hc (r : ℝ) : (C - ((r / 2 : ℝ) : ℂ) • 1).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hC.eq]
  constructor
  · apply posSemidef_of_anticommutator hM (hc a)
    rw [hid]
    simpa only [hS.eq] using ha.mul_mul_conjTranspose_same S
  · have he : M * (((b / 2 : ℝ) : ℂ) • 1 - C) + (((b / 2 : ℝ) : ℂ) • 1 - C) * M =
        S * ((b : ℂ) • 1 - transformedMatrix S C) * S := by
      calc
        _ = -(M * (C - ((b / 2 : ℝ) : ℂ) • 1) + (C - ((b / 2 : ℝ) : ℂ) • 1) * M) := by
          simp only [mul_sub, sub_mul]
          module
        _ = -(S * (transformedMatrix S C - (b : ℂ) • 1) * S) := congrArg Neg.neg (hid b)
        _ = _ := by simp only [mul_sub, sub_mul]; module
    have hcb := (hc b).neg
    rw [neg_sub] at hcb
    apply posSemidef_of_anticommutator hM hcb
    rw [he]
    simpa only [hS.eq] using hb.mul_mul_conjTranspose_same S

lemma midpoint_norm_le [Nonempty n] {C : Matrix n n ℂ}
    (hC : C.IsHermitian) (a b : ℝ) (hab : a ≤ b)
    (ha : (C - ((a / 2 : ℝ) : ℂ) • 1).PosSemidef)
    (hb : (((b / 2 : ℝ) : ℂ) • 1 - C).PosSemidef) :
    ‖C - (((a + b) / 4 : ℝ) : ℂ) • 1‖ ≤ (b - a) / 4 := by
  let r : ℝ := (b - a) / 4
  let q : ℝ := (a + b) / 4
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hLo : (-r : ℂ) • (1 : Matrix n n ℂ) ≤ C - (q : ℂ) • 1 := by
    apply Matrix.le_iff.mpr
    have he : (C - (q : ℂ) • 1) - (-r : ℂ) • 1 = C - ((a / 2 : ℝ) : ℂ) • 1 := by
      dsimp [q, r]
      push_cast
      module
    rw [he]
    exact ha
  have hHi : C - (q : ℂ) • 1 ≤ (r : ℂ) • (1 : Matrix n n ℂ) := by
    apply Matrix.le_iff.mpr
    have he : (r : ℂ) • (1 : Matrix n n ℂ) - (C - (q : ℂ) • 1) =
        ((b / 2 : ℝ) : ℂ) • 1 - C := by
      dsimp [q, r]
      module
    rw [he]
    exact hb
  have hHerm : (C - (q : ℂ) • 1).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hC.eq]
  have h := IsSelfAdjoint.norm_le_max_of_le_of_le hLo hHi hHerm.isSelfAdjoint
  simpa only [_root_.norm_smul, norm_one, mul_one, _root_.norm_neg, Complex.norm_real,
    Real.norm_eq_abs,
    abs_neg, abs_of_nonneg hr, max_self] using h

lemma defect_similarity {S C M : Matrix n n ℂ} [Invertible S]
    (hSquare : S * S = M) :
    defectMatrix M C = S * transformedMatrix S C * S⁻¹ := by
  rw [defectMatrix, ← hSquare, Matrix.mul_inv_rev]
  simp only [transformedMatrix, mul_add, add_mul, Matrix.mul_assoc,
    Matrix.mul_inv_cancel_left_of_invertible, Matrix.mul_inv_of_invertible, mul_one]

lemma eigenmatrix (D : Matrix n n ℂ) (hD : D.IsHermitian) (i j : n) :
    ∃ E : Matrix n n ℂ, SchattenOne.norm E = 1 ∧
      D * E - E * D = ((hD.eigenvalues i - hD.eigenvalues j : ℝ) : ℂ) • E := by
  let U := hD.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
  let E : Matrix n n ℂ := Matrix.single i j 1
  refine ⟨f E, ?_, ?_⟩
  · rw [norm_unitary_conjugate]
    exact norm_single i j
  · conv_lhs => rw [hD.spectral_theorem]
    change f (Matrix.diagonal (fun a => (hD.eigenvalues a : ℂ))) * f E -
      f E * f (Matrix.diagonal (fun a => (hD.eigenvalues a : ℂ))) = _
    rw [← map_mul, ← map_mul, ← map_sub, ← map_smul]
    congr 1
    ext a b
    simp [E, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single]
    split_ifs <;> simp_all

lemma defect_eigenvalue_le {S C M : Matrix n n ℂ} [Invertible S]
    (hS : S.IsHermitian) (hC : C.IsHermitian) (hSquare : S * S = M)
    (i j : n) :
    |(transformedMatrix_hermitian hS hC).eigenvalues i -
      (transformedMatrix_hermitian hS hC).eigenvalues j| ≤ diamondNorm (defectMap M C) := by
  let D := transformedMatrix S C
  let hD := transformedMatrix_hermitian hS hC
  let d : ℝ := hD.eigenvalues i - hD.eigenvalues j
  obtain ⟨E, hE, hev⟩ := eigenmatrix D hD i j
  let X := S * E * S
  have hXne : X ≠ 0 := by
    intro hx
    have he := congrArg (fun Y : Matrix n n ℂ => S⁻¹ * Y * S⁻¹) hx
    simp only [X, Matrix.mul_assoc, Matrix.inv_mul_cancel_left_of_invertible,
      Matrix.mul_inv_of_invertible, mul_one, mul_zero, zero_mul] at he
    have hh : SchattenOne.norm E = 0 := he ▸ SchattenOne.norm_zero
    linarith
  have hXpos : 0 < SchattenOne.norm X := lt_of_le_of_ne (SchattenOne.norm_nonneg X)
    (Ne.symm (fun hx => hXne ((SchattenOne.norm_eq_zero_iff X).mp hx)))
  have hStar : (defectMatrix M C)ᴴ = S⁻¹ * D * S := by
    rw [defect_similarity hSquare]
    dsimp [D]
    simp only [Matrix.conjTranspose_mul, hS.eq, hS.inv.eq, hD.eq, Matrix.mul_assoc]
  have hAX : defectMatrix M C * X - X * (defectMatrix M C)ᴴ = (d : ℂ) • X := by
    rw [hStar, defect_similarity hSquare]
    change (S * D * S⁻¹) * X - X * (S⁻¹ * D * S) = _
    have he : (S * D * S⁻¹) * X - X * (S⁻¹ * D * S) = S * (D * E - E * D) * S := by
      simp only [X, mul_sub, sub_mul, Matrix.mul_assoc,
        Matrix.inv_mul_cancel_left_of_invertible, Matrix.mul_inv_cancel_left_of_invertible]
    rw [he, hev]
    simp only [smul_mul_assoc, mul_smul_comm, X, d]
  have hTX : defectMap M C X = (-Complex.I * (d : ℂ)) • X := by
    change -Complex.I • (defectMatrix M C * X - X * (defectMatrix M C)ᴴ) = _
    rw [hAX, smul_smul]
  let Y : Matrix n n ℂ := ((SchattenOne.norm X)⁻¹ : ℂ) • X
  have hY : SchattenOne.norm Y = 1 := by
    change SchattenOne.norm (((SchattenOne.norm X)⁻¹ : ℂ) • X) = 1
    rw [SchattenOne.norm_smul, _root_.norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hXpos.le, inv_mul_cancel₀ hXpos.ne']
  have hTY : defectMap M C Y = (-Complex.I * (d : ℂ)) • Y := by
    simp only [Y, map_smul, hTX, smul_smul]
    congr 1
    ring
  have hsup : SchattenOne.norm (defectMap M C Y) ≤ diamondNorm (defectMap M C) :=
    le_csSup (defect_diamondValues_bddAbove M C)
      (unamplified_norm_mem_diamondValues _ hY.le)
  rw [hTY, SchattenOne.norm_smul, hY, mul_one, _root_.norm_mul, _root_.norm_neg,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hsup
  exact hsup

/-- DRE11 sharp coherent stability, at the actual coherent-defect map.
The endpoints and norm bounds are all derived, without a condition number. -/
theorem coherent_le_half_defect [Nonempty n] {M C : Matrix n n ℂ}
    (hM : M.PosDef) (hC : C.IsHermitian) :
    diamondNorm (coherentMap C) ≤ diamondNorm (defectMap M C) / 2 := by
  let S := CFC.sqrt M
  have hS : S.IsHermitian := (CFC.sqrt_nonneg M).posSemidef.isHermitian
  let _ : Invertible S := (sqrt_isUnit hM).invertible
  have hSquare : S * S = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  let D := transformedMatrix S C
  let hD := transformedMatrix_hermitian hS hC
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ hD.eigenvalues Finset.univ_nonempty
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ hD.eigenvalues Finset.univ_nonempty
  let a := hD.eigenvalues i
  let b := hD.eigenvalues j
  have ha : ∀ k, a ≤ hD.eigenvalues k := fun k => hmin k (Finset.mem_univ k)
  have hb : ∀ k, hD.eigenvalues k ≤ b := fun k => hmax k (Finset.mem_univ k)
  have hab : a ≤ b := ha j
  obtain ⟨hLoD, hHiD⟩ := spectral_interval D hD a b ha hb
  obtain ⟨hLoC, hHiC⟩ := spectral_interval_transfer hS hC hM hSquare a b hLoD hHiD
  have hn := midpoint_norm_le hC a b hab hLoC hHiC
  have hw : b - a ≤ diamondNorm (defectMap M C) := by
    have hh := defect_eigenvalue_le hS hC hSquare j i
    change |b - a| ≤ diamondNorm (defectMap M C) at hh
    rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hh
  have hc := coherent_diamondNorm_le (C - (((a + b) / 4 : ℝ) : ℂ) • 1)
  rw [coherent_scalar_shift] at hc
  linarith

lemma coherent_eigenvalue_le {C : Matrix n n ℂ} (hC : C.IsHermitian) (i j : n) :
    |hC.eigenvalues i - hC.eigenvalues j| ≤ diamondNorm (coherentMap C) := by
  obtain ⟨E, hE, hev⟩ := eigenmatrix C hC i j
  have hh : SchattenOne.norm (coherentMap C E) ≤ diamondNorm (coherentMap C) :=
    le_csSup (coherent_diamondValues_bddAbove C)
      (unamplified_norm_mem_diamondValues _ hE.le)
  change SchattenOne.norm (-Complex.I • (C * E - E * C)) ≤ _ at hh
  rw [hev, SchattenOne.norm_smul, SchattenOne.norm_smul, _root_.norm_neg,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hE, mul_one] at hh
  exact hh

/-- Exact commutator diamond norm, using attained spectral endpoints.
The endpoints are not assumed norm/spectral-radius equalities. -/
theorem coherent_diamondNorm_eq_width [Nonempty n] {C : Matrix n n ℂ}
    (hC : C.IsHermitian) (i j : n)
    (hmin : ∀ k, hC.eigenvalues i ≤ hC.eigenvalues k)
    (hmax : ∀ k, hC.eigenvalues k ≤ hC.eigenvalues j) :
    diamondNorm (coherentMap C) = hC.eigenvalues j - hC.eigenvalues i := by
  let a := hC.eigenvalues i
  let b := hC.eigenvalues j
  have hab : a ≤ b := hmin j
  obtain ⟨hLo, hHi⟩ := spectral_interval C hC a b hmin hmax
  have hLo' : (C - (((2 * a) / 2 : ℝ) : ℂ) • 1).PosSemidef := by
    rw [show 2 * a / 2 = a by ring]
    exact hLo
  have hHi' : ((((2 * b) / 2 : ℝ) : ℂ) • 1 - C).PosSemidef := by
    rw [show 2 * b / 2 = b by ring]
    exact hHi
  have hn := midpoint_norm_le hC (2 * a) (2 * b) (by linarith) hLo' hHi'
  have hc := coherent_diamondNorm_le (C - (((2 * a + 2 * b) / 4 : ℝ) : ℂ) • 1)
  rw [coherent_scalar_shift] at hc
  have hUpper : diamondNorm (coherentMap C) ≤ b - a := by linarith
  have hLower : b - a ≤ diamondNorm (coherentMap C) := by
    have hh := coherent_eigenvalue_le hC j i
    change |b - a| ≤ _ at hh
    rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hh
  exact le_antisymm hUpper hLower

lemma fixed_noise_difference {k : Type*} [Fintype k]
    (B B0 : Matrix n n ℂ) (L : k → Matrix n n ℂ) :
    generatorMap B L - generatorMap B0 L = coherentMap (B - B0) := by
  apply LinearMap.ext
  intro X
  change (-Complex.I • (B * X - X * B) + dissipatorMap L X) -
      (-Complex.I • (B0 * X - X * B0) + dissipatorMap L X) =
      -Complex.I • ((B - B0) * X - X * (B - B0))
  simp only [sub_mul, mul_sub]
  module




end C113.CoherentStability
