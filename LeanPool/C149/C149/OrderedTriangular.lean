/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# Congruence bounds for ordered diagonal matrices and triangular maps
-/

@[expose] public section

noncomputable section

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators

namespace C149.OrderedTriangular

variable {n : ℕ}

/-- Projection onto coordinates strictly above the threshold `k`. -/
def tailProjection (n k : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal (fun i => if k < i.val then 1 else 0)

lemma tailProjection_hermitian (n k : ℕ) :
    (tailProjection n k).IsHermitian := by
  change (tailProjection n k)ᴴ = tailProjection n k
  ext i j
  by_cases hij : i = j
  · subst j
    simp [tailProjection, Matrix.conjTranspose_apply]
  · simp [tailProjection, Matrix.conjTranspose_apply, hij, Ne.symm hij]

lemma tailProjection_idempotent (n k : ℕ) :
    tailProjection n k * tailProjection n k = tailProjection n k := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [tailProjection]
  · simp [tailProjection, hij]

lemma tailProjection_le_one (n k : ℕ) :
    tailProjection n k ≤ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  apply Matrix.le_iff.mpr
  have heq : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - tailProjection n k =
      Matrix.diagonal (fun i => if k < i.val then (0 : ℂ) else 1) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [tailProjection, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
      split_ifs <;> norm_num
    · simp [tailProjection, hij]
  rw [heq]
  exact Matrix.PosSemidef.diagonal (fun i => by split_ifs <;> simp)

lemma congruence_mono {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (h : A ≤ B) (C : Matrix ι ι ℂ) :
    C * A * Cᴴ ≤ C * B * Cᴴ := by
  classical
  apply Matrix.le_iff.mpr
  have hp := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same Cᴴ
  simpa only [conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul] using hp

/-- Lower triangularity preserves every coordinate tail. -/
lemma lower_preserves_tail (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hL : L.IsLowerTriangular) (k : ℕ) :
    tailProjection n k * L * tailProjection n k = L * tailProjection n k := by
  ext i j
  by_cases hi : k < i.val
  · by_cases hj : k < j.val <;>
      simp [tailProjection, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]
  · by_cases hj : k < j.val
    · have hij : i < j := by exact (show i.val < j.val by omega)
      have hz : L i j = 0 := hL hij
      simp [tailProjection, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj, hz]
    · simp [tailProjection, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]

/-- A scalar upper Gram bound restricts to every invariant tail. -/
lemma lower_tail_congruence_le
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hL : L.IsLowerTriangular) (k : ℕ) (b : ℝ)
    (hgram : L * Lᴴ ≤ b • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :
    L * tailProjection n k * Lᴴ ≤ b • tailProjection n k := by
  let P := tailProjection n k
  have hP : Pᴴ = P := (tailProjection_hermitian n k).eq
  have hP2 : P * P = P := tailProjection_idempotent n k
  have hLP : P * L * P = L * P := lower_preserves_tail L hL k
  have hLPstar : P * Lᴴ * P = P * Lᴴ := by
    have hh := congrArg Matrix.conjTranspose hLP
    simpa only [conjTranspose_mul, hP, conjTranspose_conjTranspose, Matrix.mul_assoc] using hh
  have h₁ : L * P * Lᴴ ≤ L * Lᴴ := by
    simpa only [Matrix.mul_one] using congruence_mono (tailProjection_le_one n k) L
  have h₂ := congruence_mono h₁ P
  have h₃ := congruence_mono hgram P
  have heq : P * (L * P * Lᴴ) * P = L * P * Lᴴ := by
    calc
      P * (L * P * Lᴴ) * P = (P * L * P) * Lᴴ * P := by simp only [Matrix.mul_assoc]
      _ = L * P * Lᴴ * P := by rw [hLP]
      _ = L * (P * Lᴴ * P) := by simp only [Matrix.mul_assoc]
      _ = L * (P * Lᴴ) := by rw [hLPstar]
      _ = L * P * Lᴴ := by simp only [Matrix.mul_assoc]
  rw [hP, heq] at h₂
  have hright : P * (b • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) * Pᴴ =
      b • P := by
    simp only [hP, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hP2]
  rw [hright] at h₃
  rw [hP] at h₃
  exact h₂.trans h₃

/-- Extend the finite diagonal constantly past its last coordinate. -/
def diagonalSequence (lam : Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  lam ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩

lemma diagonalSequence_at (lam : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    diagonalSequence lam i.val = lam i := by
  simp only [diagonalSequence, Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)]

lemma diagonalSequence_mono (lam : Fin (n + 1) → ℝ) (hmono : Monotone lam) :
    Monotone (diagonalSequence lam) := by
  intro i j hij
  apply hmono
  exact min_le_min_right n hij

lemma sum_steps_cutoff (f : ℕ → ℝ) (N i : ℕ) (hi : i ≤ N) :
    (∑ k ∈ Finset.range N, if k < i then f (k + 1) - f k else 0) = f i - f 0 := by
  rw [← Finset.sum_filter]
  have hs : (Finset.range N).filter (fun k => k < i) = Finset.range i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs, Finset.sum_range_sub]

/-- Exact finite layer decomposition, including repeated diagonal entries. -/
lemma diagonal_eq_layers (lam : Fin (n + 1) → ℝ) :
    Matrix.diagonal (fun i => (lam i : ℂ)) =
      diagonalSequence lam 0 • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) +
        ∑ k ∈ Finset.range n,
          (diagonalSequence lam (k + 1) - diagonalSequence lam k) • tailProjection n k := by
  ext i j
  by_cases hij : i = j
  · subst j
    have hs := sum_steps_cutoff (diagonalSequence lam) n i.val
      (Nat.le_of_lt_succ i.isLt)
    rw [diagonalSequence_at] at hs
    have hs' : diagonalSequence lam 0 +
        (∑ k ∈ Finset.range n, if k < i.val then
          diagonalSequence lam (k + 1) - diagonalSequence lam k else 0) = lam i := by
      linarith
    have hc := congrArg (fun x : ℝ => (x : ℂ)) hs'
    push_cast at hc
    simp only [apply_ite, Complex.ofReal_sub, Complex.ofReal_zero] at hc
    simpa [tailProjection, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      mul_ite, Matrix.diagonal_apply] using hc.symm
  · simp [tailProjection, hij, Matrix.sum_apply]

/-- Increasing diagonals transfer a scalar Gram bound through a lower
triangular congruence. This is the nonnegative-weight core of source (4). -/
theorem lower_congruence_le_of_gram
    (lam : Fin (n + 1) → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hL : L.IsLowerTriangular)
    (b : ℝ)
    (hgram : L * Lᴴ ≤ b • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :
    L * Matrix.diagonal (fun i => (lam i : ℂ)) * Lᴴ ≤
      b • Matrix.diagonal (fun i => (lam i : ℂ)) := by
  have h0 : 0 ≤ diagonalSequence lam 0 := hlam _
  have hd (k : ℕ) : 0 ≤ diagonalSequence lam (k + 1) - diagonalSequence lam k :=
    sub_nonneg.mpr (diagonalSequence_mono lam hmono (Nat.le_succ k))
  have hbase := smul_le_smul_of_nonneg_left hgram h0
  have hsum :
      (∑ k ∈ Finset.range n, (diagonalSequence lam (k + 1) - diagonalSequence lam k) •
        (L * tailProjection n k * Lᴴ)) ≤
      ∑ k ∈ Finset.range n, (diagonalSequence lam (k + 1) - diagonalSequence lam k) •
        (b • tailProjection n k) := by
    apply Finset.sum_le_sum
    intro k hk
    exact smul_le_smul_of_nonneg_left (lower_tail_congruence_le L hL k b hgram) (hd k)
  rw [diagonal_eq_layers lam]
  convert add_le_add hbase hsum using 1 <;>
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_sum, Matrix.sum_mul, smul_add, Finset.smul_sum,
      smul_smul, mul_comm]

/-- Source equation (4), upper half, with the L2 operator norm. -/
theorem lower_congruence_le_norm_sq
    (lam : Fin (n + 1) → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hL : L.IsLowerTriangular) :
    L * Matrix.diagonal (fun i => (lam i : ℂ)) * Lᴴ ≤
      ‖L‖ ^ 2 • Matrix.diagonal (fun i => (lam i : ℂ)) := by
  apply lower_congruence_le_of_gram lam hlam hmono L hL (‖L‖ ^ 2)
  simpa only [star_eq_conjTranspose, Algebra.algebraMap_eq_smul_one] using
    CStarAlgebra.mul_star_le_algebraMap_norm_sq L

/-- Source equation (4), lower half, by applying the upper half to `L⁻¹`.
The finite diagonal is positive, increasing, and has no distinctness assumption. -/
theorem inv_norm_sq_le_lower_congruence
    (lam : Fin (n + 1) → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hL : L.IsLowerTriangular)
    (hunit : IsUnit L) :
    (‖L⁻¹‖ ^ 2)⁻¹ • Matrix.diagonal (fun i => (lam i : ℂ)) ≤
      L * Matrix.diagonal (fun i => (lam i : ℂ)) * Lᴴ := by
  let : Invertible L := hunit.invertible
  have hLi : L⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hL
  have hi : L * L⁻¹ = 1 := Matrix.mul_inv_of_invertible L
  have hni : L⁻¹ ≠ 0 := by
    intro hz
    have hh : (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 1 := by simp [hz] at hi
    exact zero_ne_one hh
  have hk : 0 < ‖L⁻¹‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hni)
  have hh := congruence_mono (lower_congruence_le_norm_sq lam hlam hmono L⁻¹ hLi) L
  have heq : L * (L⁻¹ * Matrix.diagonal (fun i => (lam i : ℂ)) * (L⁻¹)ᴴ) * Lᴴ =
      Matrix.diagonal (fun i => (lam i : ℂ)) := by
    have histar : (L⁻¹)ᴴ * Lᴴ = 1 := by rw [← conjTranspose_mul, hi, conjTranspose_one]
    calc
      _ = (L * L⁻¹) * Matrix.diagonal (fun i => (lam i : ℂ)) * ((L⁻¹)ᴴ * Lᴴ) := by
        noncomm_ring
      _ = Matrix.diagonal (fun i => (lam i : ℂ)) := by rw [hi, histar]; simp
  rw [heq] at hh
  have hh' := smul_le_smul_of_nonneg_left hh (inv_pos.mpr hk).le
  simpa only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hk.ne',
    one_smul] using hh'

theorem increasing_diagonal_triangular_congruence
    (lam : Fin (n + 1) → ℝ) (hlam : ∀ i, 0 < lam i) (hmono : Monotone lam)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hL : L.IsLowerTriangular)
    (hunit : IsUnit L) :
    (‖L⁻¹‖ ^ 2)⁻¹ • Matrix.diagonal (fun i => (lam i : ℂ)) ≤
      L * Matrix.diagonal (fun i => (lam i : ℂ)) * Lᴴ ∧
    L * Matrix.diagonal (fun i => (lam i : ℂ)) * Lᴴ ≤
      ‖L‖ ^ 2 • Matrix.diagonal (fun i => (lam i : ℂ)) := by
  exact ⟨inv_norm_sq_le_lower_congruence lam (fun i => (hlam i).le) hmono L hL hunit,
    lower_congruence_le_norm_sq lam (fun i => (hlam i).le) hmono L hL⟩


end C149.OrderedTriangular
