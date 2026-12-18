/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Linear.MinkowskiSecondBoxBasis

/-!
# Rounding lifts from a projected lattice

Project away the line through the first basis vector. Rounding its coefficient
changes the lift by a lattice vector and leaves its projection unchanged.
When the first vector is shortest, the norm of a nonzero lift is at most twice
the norm of its projection. The spanning argument is in `ReducedLatticeBasis`.
-/

@[expose] public section
namespace OAI

section

namespace Erdos3.BohrLattice.MinkowskiSecondBox

open scoped BigOperators Matrix
open Erdos3.BohrLattice.BoxCertificate Set Module Submodule

/-- Lift integer tail coefficients through `B` with first coefficient zero. -/
def rawTailLift {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (z : Fin n → ℤ) : Fin (n + 1) → ℝ :=
  Matrix.mulVec B (Fin.cons 0 (intCastVec z))

theorem deleteProjection_rawTailLift {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (z : Fin n → ℤ) :
    deleteProjection h (fun i ↦ B i 0) (rawTailLift B z) =
      Matrix.mulVec (projectedTail h B) (intCastVec z) := by
  funext i
  simp only [deleteProjection, rawTailLift, Matrix.mulVec, dotProduct,
    projectedTail]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero,
    zero_add]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  congr 1
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Basis of real coordinate space given by the columns of the nonsingular matrix `D`. -/
noncomputable def matrixBasis {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.det ≠ 0) : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
  (Pi.basisFun ℝ (Fin n)).map
    (D.toLinearEquiv' (D.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hD)))

@[simp] theorem matrixBasis_apply {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.det ≠ 0) (j : Fin n) :
    matrixBasis D hD j = fun i ↦ D i j := by
  ext i
  rw [matrixBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change Matrix.mulVec D (Pi.single j 1) i = D i j
  simp [Matrix.mulVec]

theorem matrix_mulVec_intCastVec_mem_span {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.det ≠ 0)
    (z : Fin n → ℤ) :
    Matrix.mulVec D (intCastVec z) ∈
      Submodule.span ℤ (Set.range (matrixBasis D hD)) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨z, ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, intCastVec, mul_comm]

theorem minkowskiSecondConstant_succ (n : ℕ) :
    minkowskiSecondConstant (n + 1) =
      (2 : ℝ) ^ n * minkowskiSecondConstant n := by
  unfold minkowskiSecondConstant
  have he : (n + 1) * ((n + 1) - 1) / 2 = n + n * (n - 1) / 2 := by
    rw [← Nat.choose_two_right, ← Nat.choose_two_right]
    simp [Nat.choose_succ_succ]
  rw [he, pow_add]

theorem exists_abs_apply_eq_norm {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ∃ h, |x h| = ‖x‖ := by
  classical
  obtain ⟨h, -, hh⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|)
    Finset.univ_nonempty
  refine ⟨h, le_antisymm (abs_apply_le_norm x h) ?_⟩
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg (x h))]
  intro i
  simpa only [Real.norm_eq_abs] using hh i (Finset.mem_univ i)

theorem realBox_smul_one_eq_const {n : ℕ} (s : ℝ) :
    realBox (s • (fun _ : Fin n ↦ (1 : ℝ))) = realBox (fun _ ↦ s) := by
  congr 1
  funext i
  simp

/-- Adjust the tail lift by a rounded multiple of column zero using coordinate `h`. -/
noncomputable def roundedTailLift {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (z : Fin n → ℤ) :
    Fin (n + 1) → ℝ :=
  rawTailLift B z -
    (roundedCoefficient ((rawTailLift B z) h / B h 0) : ℝ) •
      (fun i ↦ B i 0)

theorem deleteProjection_roundedTailLift {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hB : B h 0 ≠ 0)
    (z : Fin n → ℤ) :
    deleteProjection h (fun i ↦ B i 0) (roundedTailLift h B z) =
      Matrix.mulVec (projectedTail h B) (intCastVec z) := by
  rw [roundedTailLift, sub_eq_add_neg, ← neg_smul]
  rw [deleteProjection_add_smul h (fun i ↦ B i 0) (rawTailLift B z)
    (-(roundedCoefficient ((rawTailLift B z) h / B h 0) : ℝ)) hB]
  exact deleteProjection_rawTailLift h B z

theorem roundedTailLift_norm_le_two {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (z : Fin n → ℤ)
    (hh : |B h 0| = ‖(fun i ↦ B i 0)‖) (hB : B h 0 ≠ 0)
    (hshort : ‖(fun i ↦ B i 0)‖ ≤ ‖roundedTailLift h B z‖) :
    ‖roundedTailLift h B z‖ ≤
      2 * ‖Matrix.mulVec (projectedTail h B) (intCastVec z)‖ := by
  let x := rawTailLift B z
  let v : Fin (n + 1) → ℝ := fun i ↦ B i 0
  let a : ℝ := -(roundedCoefficient (x h / v h) : ℝ)
  have ha : |x h / v h + a| ≤ (1 : ℝ) / 2 := by
    change |x h / v h - (round (x h / v h) : ℝ)| ≤ (1 : ℝ) / 2
    simpa only [sub_eq_add_neg] using abs_sub_round (x h / v h)
  have hproj : ‖deleteProjection h v x‖ ≤
      ‖Matrix.mulVec (projectedTail h B) (intCastVec z)‖ := by
    rw [deleteProjection_rawTailLift]
  have hu := reducedLift_apply_le h v x
    ‖Matrix.mulVec (projectedTail h B) (intCastVec z)‖ a hh hB ha hproj
  have hlift : x + a • v = roundedTailLift h B z := by
    simp [x, v, a, roundedTailLift, sub_eq_add_neg]
  rw [hlift] at hu
  have hhalf : ‖(fun i ↦ B i 0)‖ / 2 ≤
      ‖Matrix.mulVec (projectedTail h B) (intCastVec z)‖ := by
    linarith
  linarith

theorem rawTailLift_mem_of_columns_mem {n : ℕ}
    (L : Submodule ℤ (Fin (n + 1) → ℝ))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hcol : ∀ j, (fun i ↦ B i j) ∈ L) (z : Fin n → ℤ) :
    rawTailLift B z ∈ L := by
  have heq : rawTailLift B z =
      ∑ j : Fin n, z j • (fun i ↦ B i j.succ) := by
    ext i
    rw [rawTailLift, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, intCastVec, mul_zero, zero_add,
      Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
    simpa only [smul_eq_mul] using
      Int.cast_smul_eq_zsmul ℝ (z j) (B i j.succ)
  rw [heq]
  apply Submodule.sum_mem
  intro j _
  exact L.smul_mem (z j) (hcol j.succ)

theorem roundedTailLift_mem_of_columns_mem {n : ℕ} (h : Fin (n + 1))
    (L : Submodule ℤ (Fin (n + 1) → ℝ))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hcol : ∀ j, (fun i ↦ B i j) ∈ L) (z : Fin n → ℤ) :
    roundedTailLift h B z ∈ L := by
  apply L.sub_mem (rawTailLift_mem_of_columns_mem L B hcol z)
  simpa only [Int.cast_smul_eq_zsmul] using
    L.smul_mem (roundedCoefficient ((rawTailLift B z) h / B h 0)) (hcol 0)

theorem roundedTailLift_linearIndependent {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hB : B h 0 ≠ 0)
    (z : Fin n → Fin n → ℤ)
    (hli : LinearIndependent ℝ (fun j ↦
      Matrix.mulVec (projectedTail h B) (intCastVec (z j)))) :
    LinearIndependent ℝ (Fin.cons (fun i ↦ B i 0)
      (fun j ↦ roundedTailLift h B (z j))) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc i
  have hp := congrArg (deleteProjectionLinear h (fun i ↦ B i 0)) hc
  simp only [map_sum, map_smul, map_zero] at hp
  rw [Fin.sum_univ_succ] at hp
  simp only [Fin.cons_zero, Fin.cons_succ,
    deleteProjectionLinear_apply] at hp
  rw [deleteProjection_self h (fun i ↦ B i 0) hB] at hp
  simp_rw [deleteProjection_roundedTailLift h B hB] at hp
  simp only [smul_zero, zero_add] at hp
  have htail : ∀ j : Fin n, c j.succ = 0 := by
    exact fun j ↦ hli (fun j ↦ c j.succ) hp j
  have hc' := hc
  rw [Fin.sum_univ_succ] at hc'
  simp only [Fin.cons_zero, Fin.cons_succ] at hc'
  simp_rw [htail, zero_smul] at hc'
  simp only [Finset.sum_const_zero, add_zero] at hc'
  have hc0 : c 0 = 0 := by
    have hh := congrFun hc' h
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
    exact (mul_eq_zero.mp hh).resolve_right hB
  exact Fin.cases hc0 htail i

end Erdos3.BohrLattice.MinkowskiSecondBox

end

end OAI
