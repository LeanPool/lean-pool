/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PrincipalInverse
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Tactic

/-! Physical prerequisites for the conditional response bridge: positive
sensor return rates, nonnegative hidden rates, and positive root injections.
The hidden graph need not be connected for normalized occupation positivity,
because every hidden vertex receives a positive root injection. -/

@[expose] public section

open Matrix
open scoped BigOperators

namespace CXS61.PhysicalStationarity

variable {H : Type*} [Fintype H] [DecidableEq H]

lemma vecMul_killed (r : H → ℝ) (q : Matrix H H ℝ) (x : H → ℝ) (j : H) :
    (x ᵥ* PrincipalInverse.killedMatrix r q) j =
      r j * x j + ∑ i ∈ Finset.univ.erase j, q j i * (x j - x i) := by
  simp only [Matrix.vecMul, dotProduct]
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)]
  have he : (∑ i ∈ Finset.univ.erase j,
      x i * PrincipalInverse.killedMatrix r q i j) =
      -(∑ i ∈ Finset.univ.erase j, q j i * x i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [PrincipalInverse.killedMatrix,
      ite_eq_right (Finset.mem_erase.mp hi).1]
    ring
  rw [he]
  simp only [PrincipalInverse.killedMatrix, ite_true]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Finite minimum principle, in the column-generator convention. -/
theorem vecMul_killed_nonneg (r : H → ℝ) (q : Matrix H H ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j)
    (x : H → ℝ) (hx : ∀ j, 0 ≤ (x ᵥ* PrincipalInverse.killedMatrix r q) j) :
    ∀ i, 0 ≤ x i := by
  intro i
  by_contra hi
  have hxi : x i < 0 := lt_of_not_ge hi
  let : Nonempty H := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_min x
  have hxj : x j < 0 := lt_of_le_of_lt (hj i) hxi
  have hsum : (∑ k ∈ Finset.univ.erase j, q j k * (x j - x k)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro k hk
    exact mul_nonpos_of_nonneg_of_nonpos
      (hq j k (Finset.mem_erase.mp hk).1.symm) (sub_nonpos.mpr (hj k))
  have hneg : r j * x j < 0 := mul_neg_of_pos_of_neg (hr j) hxj
  have hh := hx j
  rw [vecMul_killed] at hh
  linarith

/-- Inverse nonnegativity follows from the finite minimum principle, without
assuming an M-matrix theorem or a desired response identity. -/
theorem killed_inverse_nonneg (r : H → ℝ) (q : Matrix H H ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j) :
    ∀ i j, 0 ≤ (PrincipalInverse.killedMatrix r q)⁻¹ i j := by
  have hu := PrincipalInverse.killedMatrix_isUnit r q hr hq
  have hd : IsUnit (PrincipalInverse.killedMatrix r q).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu
  intro i
  apply vecMul_killed_nonneg r q hr hq
  intro j
  have hm := congrFun (congrFun
    (Matrix.nonsing_inv_mul (PrincipalInverse.killedMatrix r q) hd) i) j
  change (∑ k, (PrincipalInverse.killedMatrix r q)⁻¹ i k *
    PrincipalInverse.killedMatrix r q k j) = (1 : Matrix H H ℝ) i j at hm
  change 0 ≤ ∑ k, (PrincipalInverse.killedMatrix r q)⁻¹ i k *
    PrincipalInverse.killedMatrix r q k j
  rw [hm]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- The numerator star matrix is nonnegative and column stochastic. -/
theorem killed_star_nonneg_column_stochastic (r : H → ℝ) (q : Matrix H H ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j) :
    (∀ i j, 0 ≤ (diagonal r * (PrincipalInverse.killedMatrix r q)⁻¹) i j) ∧
      (∀ j, ∑ i, (diagonal r * (PrincipalInverse.killedMatrix r q)⁻¹) i j = 1) := by
  constructor
  · intro i j
    rw [Matrix.diagonal_mul]
    exact mul_nonneg (le_of_lt (hr i)) (killed_inverse_nonneg r q hr hq i j)
  · intro j
    have hu := PrincipalInverse.killedMatrix_isUnit r q hr hq
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
    have hm := Matrix.mul_nonsing_inv (PrincipalInverse.killedMatrix r q) hd
    have hs := congrArg (fun M : Matrix H H ℝ => ∑ i, M i j) hm
    simp only [Matrix.mul_apply] at hs
    rw [Finset.sum_comm] at hs
    simp only [← Finset.sum_mul, PrincipalInverse.killedMatrix_column_sum] at hs
    simpa only [Matrix.diagonal_mul, Matrix.one_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using hs

/-- Unnormalized hidden occupation produced by actual positive root injections. -/
noncomputable def hiddenOccupation (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ) : H → ℝ :=
  (PrincipalInverse.killedMatrix r q)⁻¹ *ᵥ a

lemma hiddenOccupation_solve (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j) :
    PrincipalInverse.killedMatrix r q *ᵥ hiddenOccupation r q a = a := by
  have hu := PrincipalInverse.killedMatrix_isUnit r q hr hq
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [hiddenOccupation, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd,
    Matrix.one_mulVec]

theorem hiddenOccupation_nonneg (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j)
    (ha : ∀ i, 0 ≤ a i) : ∀ i, 0 ≤ hiddenOccupation r q a i := by
  intro i
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (killed_inverse_nonneg r q hr hq i j) (ha j)

/-- Every hidden occupation is positive if each hidden state receives a
positive injection. Hidden connectivity is unnecessary for this conclusion. -/
theorem hiddenOccupation_pos (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j)
    (ha : ∀ i, 0 < a i) : ∀ i, 0 < hiddenOccupation r q a i := by
  have hx := hiddenOccupation_nonneg r q a hr hq (fun i => le_of_lt (ha i))
  intro i
  by_contra hi
  have hzero : hiddenOccupation r q a i = 0 := le_antisymm (le_of_not_gt hi) (hx i)
  have hs := congrFun (hiddenOccupation_solve r q a hr hq) i
  have hle : (PrincipalInverse.killedMatrix r q *ᵥ hiddenOccupation r q a) i ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    by_cases hij : i = j
    · subst j
      simp [hzero]
    · exact mul_nonpos_of_nonpos_of_nonneg
        (by simpa [PrincipalInverse.killedMatrix, hij] using
          neg_nonpos.mpr (hq j i (Ne.symm hij))) (hx j)
  rw [hs] at hle
  linarith [ha i]

/-- Source-faithful full negative column generator on root plus hidden states. -/
def physicalGenerator (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ) :
    Matrix (Unit ⊕ H) (Unit ⊕ H) ℝ :=
  fromBlocks (Matrix.of fun _ _ : Unit => ∑ i, a i)
    (Matrix.of fun (_ : Unit) i => -r i)
    (Matrix.of fun i (_ : Unit) => -a i) (PrincipalInverse.killedMatrix r q)

/-- Actual normalization-row replacement of `physicalGenerator`. -/
def normalizationMatrix (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ) :
    Matrix (Unit ⊕ H) (Unit ⊕ H) ℝ :=
  fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun (_ : Unit) (_ : H) => 1)
    (Matrix.of fun i (_ : Unit) => -a i) (PrincipalInverse.killedMatrix r q)

lemma normalizationMatrix_eq_updateRow (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ) :
    normalizationMatrix r q a = (physicalGenerator r q a).updateRow (Sum.inl ())
      (fun _ => 1) := by
  ext i j
  rcases i with ⟨⟨⟩⟩ | i <;> rcases j with ⟨⟨⟩⟩ | j <;>
    simp [normalizationMatrix, physicalGenerator, Matrix.fromBlocks]

lemma physicalGenerator_column_sum (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ)
    (j : Unit ⊕ H) : ∑ i, physicalGenerator r q a i j = 0 := by
  cases j with
  | inl j =>
    simp [physicalGenerator, Matrix.fromBlocks, Fintype.sum_sum_type, Finset.sum_neg_distrib]
  | inr j =>
    simp [physicalGenerator, Matrix.fromBlocks, Fintype.sum_sum_type,
      PrincipalInverse.killedMatrix_column_sum]

lemma physicalGenerator_killed (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ) :
    (physicalGenerator r q a).submatrix Sum.inr Sum.inr =
      PrincipalInverse.killedMatrix r q := by
  rfl

lemma normalizationMatrix_det (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j) :
    (normalizationMatrix r q a).det =
      (PrincipalInverse.killedMatrix r q).det * (1 + ∑ i, hiddenOccupation r q a i) := by
  have hu := PrincipalInverse.killedMatrix_isUnit r q hr hq
  cases hu.nonempty_invertible
  rw [normalizationMatrix, Matrix.det_fromBlocks₂₂]
  congr 1
  simp only [Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.invOf_eq_nonsing_inv]
  have hc : (((Matrix.of fun (_ : Unit) (_ : H) => (1 : ℝ)) *
      (PrincipalInverse.killedMatrix r q)⁻¹ * (Matrix.of fun (i : H) (_ : Unit) => -a i))
      () ()) = -(∑ i, hiddenOccupation r q a i) := by
    simp only [Matrix.mul_apply, Matrix.of_apply, one_mul, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_mul, hiddenOccupation, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
  rw [hc]
  ring

/-- The actual normalization matrix is invertible under positive returns and
nonnegative injections; no stationarity or determinant conclusion is assumed. -/
theorem normalizationMatrix_det_ne_zero (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j)
    (ha : ∀ i, 0 ≤ a i) : (normalizationMatrix r q a).det ≠ 0 := by
  rw [normalizationMatrix_det r q a hr hq]
  apply mul_ne_zero
  · exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (PrincipalInverse.killedMatrix_isUnit r q hr hq))
  · have hsum : 0 ≤ ∑ i, hiddenOccupation r q a i :=
      Finset.sum_nonneg (fun i _ => hiddenOccupation_nonneg r q a hr hq ha i)
    linarith

/-- The mass denominator used to normalize stationary occupations. -/
noncomputable def occupationDenominator (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ) : ℝ :=
  1 + ∑ i, hiddenOccupation r q a i

lemma occupationDenominator_pos (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j)
    (ha : ∀ i, 0 ≤ a i) : 0 < occupationDenominator r q a := by
  have hsum := Finset.sum_nonneg
    (fun i (_ : i ∈ Finset.univ) => hiddenOccupation_nonneg r q a hr hq ha i)
  dsimp [occupationDenominator]
  linarith

/-- The actual normalized law, with root occupation `1/(1+sum(S⁻¹a))`. -/
noncomputable def stationaryLaw (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ) :
    (Unit ⊕ H) → ℝ :=
  Sum.elim (fun _ => (occupationDenominator r q a)⁻¹)
    (fun i => (occupationDenominator r q a)⁻¹ * hiddenOccupation r q a i)

theorem stationaryLaw_positive (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j)
    (ha : ∀ i, 0 < a i) : ∀ i, 0 < stationaryLaw r q a i := by
  have hz := inv_pos.mpr (occupationDenominator_pos r q a hr hq (fun i => le_of_lt (ha i)))
  intro i
  cases i with
  | inl i => exact hz
  | inr i => exact mul_pos hz (hiddenOccupation_pos r q a hr hq ha i)

lemma stationaryLaw_sum (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j)
    (ha : ∀ i, 0 ≤ a i) : ∑ i, stationaryLaw r q a i = 1 := by
  have hz := occupationDenominator_pos r q a hr hq ha
  rw [Fintype.sum_sum_type]
  simp only [stationaryLaw, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    ← Finset.mul_sum]
  calc
    _ = (occupationDenominator r q a)⁻¹ * occupationDenominator r q a := by
      dsimp [occupationDenominator]
      ring
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hz)

lemma return_balance (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j) :
    ∑ i, r i * hiddenOccupation r q a i = ∑ i, a i := by
  have hs := congrArg (fun v : H → ℝ => ∑ i, v i) (hiddenOccupation_solve r q a hr hq)
  simp only [Matrix.mulVec, dotProduct] at hs
  rw [Finset.sum_comm] at hs
  simpa only [← Finset.sum_mul, PrincipalInverse.killedMatrix_column_sum] using hs

/-- This constructed law solves the full generator, including the root equation. -/
theorem stationaryLaw_stationary (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j) :
    physicalGenerator r q a *ᵥ stationaryLaw r q a = 0 := by
  ext i
  cases i with
  | inl i =>
    have hf : (∑ j, -r j * ((occupationDenominator r q a)⁻¹ * hiddenOccupation r q a j)) =
        -(occupationDenominator r q a)⁻¹ * ∑ j, r j * hiddenOccupation r q a j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      physicalGenerator, Matrix.fromBlocks, Matrix.of_apply, stationaryLaw,
      Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, Pi.zero_apply]
    rw [hf, return_balance r q a hr hq]
    ring
  | inr i =>
    have hf : (∑ j, PrincipalInverse.killedMatrix r q i j *
        ((occupationDenominator r q a)⁻¹ * hiddenOccupation r q a j)) =
        (occupationDenominator r q a)⁻¹ *
          (PrincipalInverse.killedMatrix r q *ᵥ hiddenOccupation r q a) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      physicalGenerator, Matrix.fromBlocks, Matrix.of_apply, stationaryLaw,
      Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, Pi.zero_apply]
    rw [hf, hiddenOccupation_solve r q a hr hq]
    ring

/-- The stationary-law condition with total mass one. -/
def IsNormalizedStationary (L : Matrix (Unit ⊕ H) (Unit ⊕ H) ℝ)
    (π : (Unit ⊕ H) → ℝ) : Prop := L *ᵥ π = 0 ∧ ∑ i, π i = 1

lemma normalization_system (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ)
    (π : (Unit ⊕ H) → ℝ) (hπ : IsNormalizedStationary (physicalGenerator r q a) π) :
    normalizationMatrix r q a *ᵥ π = Pi.single (Sum.inl ()) 1 := by
  rw [normalizationMatrix_eq_updateRow]
  ext i
  cases i with
  | inl i =>
    cases i
    simpa [Matrix.mulVec, dotProduct] using hπ.2
  | inr i =>
    simpa [Matrix.mulVec, dotProduct] using congrFun hπ.1 (Sum.inr i)

/-- Source-faithful actual normalized stationarity, positivity and uniqueness. -/
theorem physical_stationary_unique (r : H → ℝ) (q : Matrix H H ℝ) (a : H → ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j)
    (ha : ∀ i, 0 < a i) :
    IsNormalizedStationary (physicalGenerator r q a) (stationaryLaw r q a) ∧
      (∀ i, 0 < stationaryLaw r q a i) ∧
      (∀ π, IsNormalizedStationary (physicalGenerator r q a) π → π = stationaryLaw r q a) := by
  have hl : IsNormalizedStationary (physicalGenerator r q a) (stationaryLaw r q a) :=
    ⟨stationaryLaw_stationary r q a hr hq,
      stationaryLaw_sum r q a hr hq (fun i => le_of_lt (ha i))⟩
  refine ⟨hl, stationaryLaw_positive r q a hr hq ha, ?_⟩
  intro π hπ
  have hd : IsUnit (normalizationMatrix r q a).det := isUnit_iff_ne_zero.mpr
    (normalizationMatrix_det_ne_zero r q a hr hq (fun i => le_of_lt (ha i)))
  have he : normalizationMatrix r q a *ᵥ π =
      normalizationMatrix r q a *ᵥ stationaryLaw r q a := by
    rw [normalization_system r q a π hπ, normalization_system r q a _ hl]
  have hi := congrArg (fun v => (normalizationMatrix r q a)⁻¹ *ᵥ v) he
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd,
    Matrix.one_mulVec] using hi

/-- All physical occupation and determinant prerequisites survive every positive
barrier. The same `c_i` scales the root injection and return of root edge `i`.
Hidden controls `d_ij` may be arbitrary positive; the symmetric physical case
is included by imposing `d_ij=d_ji` in the application. -/
theorem positive_barrier_prerequisites
    (r : H → ℝ) (q : Matrix H H ℝ) (a c : H → ℝ) (d : Matrix H H ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i)
    (hd : ∀ i j, i ≠ j → 0 < d i j) :
    let rb := fun i => c i * r i
    let qb := Matrix.of fun i j => d i j * q i j
    let ab := fun i => c i * a i
    IsNormalizedStationary (physicalGenerator rb qb ab) (stationaryLaw rb qb ab) ∧
      (∀ i, 0 < stationaryLaw rb qb ab i) ∧
      (normalizationMatrix rb qb ab).det ≠ 0 ∧
      (PrincipalInverse.killedMatrix rb qb).det ≠ 0 ∧
      (∀ π, IsNormalizedStationary (physicalGenerator rb qb ab) π → π
        = stationaryLaw rb qb ab) := by
  dsimp only
  have hrb : ∀ i, 0 < c i * r i := fun i => mul_pos (hc i) (hr i)
  have hqb : ∀ i j, i ≠ j → 0 ≤ (Matrix.of fun i j => d i j * q i j) i j :=
    fun i j hij => mul_nonneg (le_of_lt (hd i j hij)) (hq i j hij)
  have hab : ∀ i, 0 < c i * a i := fun i => mul_pos (hc i) (ha i)
  have hs := physical_stationary_unique _ _ _ hrb hqb hab
  refine ⟨hs.1, hs.2.1, normalizationMatrix_det_ne_zero _ _ _ hrb hqb
    (fun i => le_of_lt (hab i)), ?_, hs.2.2⟩
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (PrincipalInverse.killedMatrix_isUnit _ _ hrb hqb))

end CXS61.PhysicalStationarity
