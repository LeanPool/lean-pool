/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Compression

/-! # Bounds in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Spectral
open Matrix Finset
variable {ι : Type} [Fintype ι]

theorem normSq_nonneg (x : ι → ℝ) : 0 ≤ normSq x := by unfold normSq; positivity

theorem OpSq.mono {M : Matrix ι ι ℝ} {a b : ℝ} (p : OpSq M a) (le : a ≤ b) :
    OpSq M b := fun x => (p x).trans (mul_le_mul_of_nonneg_right le (normSq_nonneg x))

theorem OpSq.mul {M N : Matrix ι ι ℝ} {a b : ℝ} (p : OpSq M a) (q : OpSq N b)
    (ha : 0 ≤ a) : OpSq (M * N) (a * b) := by
  intro x
  rw [← mulVec_mulVec, mul_assoc]
  exact (p _).trans (mul_le_mul_of_nonneg_left (q _) ha)

theorem normSq_add {x y : ι → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : normSq x ≤ a ^ 2 * c) (hy : normSq y ≤ b ^ 2 * c) :
    normSq (x + y) ≤ (a + b) ^ 2 * c := by
  have cs : (∑ i, x i * y i) ^ 2 ≤ (a * b * c) ^ 2 := by
    refine (sum_mul_sq_le_sq_mul_sq univ x y).trans ?_
    exact (mul_le_mul hx hy (normSq_nonneg _) (by positivity)).trans_eq (by ring)
  have bd := le_of_sq_le_sq cs (by positivity)
  have e : normSq (x + y) = normSq x + normSq y + 2 * ∑ i, x i * y i := by
    simp only [normSq, ← sum_add_distrib, mul_sum, Pi.add_apply]
    apply sum_congr rfl
    intros
    ring
  rw [e]
  linarith only [hx, hy, bd]

theorem OpSq.add {M N : Matrix ι ι ℝ} {a b : ℝ}
    (p : OpSq M (a ^ 2)) (q : OpSq N (b ^ 2)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    OpSq (M + N) ((a + b) ^ 2) := by
  intro x
  rw [add_mulVec]
  exact normSq_add ha hb (normSq_nonneg _) (p _) (q _)

theorem normSq_diag {v : ι → ℝ} {a : ℝ} (bd : ∀ i, |v i| ≤ a) (x : ι → ℝ) :
    normSq (fun i => v i * x i) ≤ a ^ 2 * normSq x := by
  unfold normSq
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_pow, ← sq_abs (v i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (bd i) _) (sq_nonneg _)

variable [DecidableEq ι]

theorem normSq_unitary {U : Matrix ι ι ℝ} (h : star U * U = 1) (x : ι → ℝ) :
    normSq (U *ᵥ x) = normSq x := by
  have t : Uᵀ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using h
  have e : (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, t, one_mulVec]
  simpa only [normSq, dotProduct, sq] using e

theorem op_back (U : Matrix.unitaryGroup ι ℝ) {v : ι → ℝ} {a : ℝ}
    (bd : ∀ i, |v i| ≤ a) : OpSq (back U (diagonal v)) (a ^ 2) := by
  intro x
  rw [back, ← mulVec_mulVec, ← mulVec_mulVec, normSq_unitary U.property.1]
  have e := normSq_diag bd (star (U : Matrix ι ι ℝ) *ᵥ x)
  rw [normSq_unitary (by rw [star_star]; exact U.property.2)] at e
  simpa only [normSq, mulVec_diagonal] using e

theorem projection_factor {T : Matrix ι ι ℝ} (h : T.IsHermitian) {t a : ℝ}
    (ha : 0 < a) (lo : a ≤ t) :
    ∃ B, projection h t = T * B ∧ OpSq B (a⁻¹ ^ 2) := by
  let v := h.eigenvalues
  let b := fun i => if t < |v i| then (v i)⁻¹ else 0
  refine ⟨back h.eigenvectorUnitary (diagonal b),?_, op_back _ ?_⟩
  · apply (Function.LeftInverse.injective (back_change h.eigenvectorUnitary))
    rw [projection, change_back, change_mul, diag_change h, change_back, diagonal_mul_diagonal]
    unfold cut
    congr 1
    funext i
    change (if t < |v i| then _ else _) = v i * b i
    by_cases e : t < |v i|
    · have nz := abs_pos.mp (ha.trans (lo.trans_lt e))
      simp [b, e, nz]
    simp [b, e]
  · intro i
    unfold b
    split
    · rename_i hi
      rw [abs_inv]
      exact inv_anti₀ ha (lo.trans hi.le)
    simp [ha.le]

theorem projection_residual {T : Matrix ι ι ℝ} (h : T.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    OpSq ((1 - projection h t) * T) (t ^ 2) := by
  let v := h.eigenvalues
  let b := fun i => if t < |v i| then 0 else v i
  have e : (1 - projection h t) * T = back h.eigenvectorUnitary (diagonal b) := by
    apply (Function.LeftInverse.injective (back_change h.eigenvectorUnitary))
    rw [change_mul, change_sub, change_one, projection, change_back, change_back, diag_change h,
      sub_mul, one_mul, cut, diagonal_mul_diagonal, diagonal_sub]
    congr 1
    funext i
    simp only [b, v]
    split <;> simp
  rw [e]
  apply op_back
  intro i
  unfold b
  split
  · simpa using ht
  exact le_of_not_gt (by assumption)

end BGT.Spectral

namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
theorem op_delta {P : Matrix ι ι ℝ} {σ : Equiv.Perm ι} {c : ℝ} :
    OpSq ((1 - shift σ) * P) c ↔ ∀ x, normSq (delta σ (P *ᵥ x)) ≤ c * normSq x := by
  simp only [OpSq, ← mulVec_mulVec, delta_apply]

open Classical in
theorem lift_displacement {T : Matrix ι ι ℝ} (h : T.IsHermitian) {t a c : ℝ}
    (ha : 0 < a) (lo : a ≤ t) (hc : 0 ≤ c)
    {σ : Equiv.Perm ι} (op : OpSq ((1 - shift σ) * T) c) :
    OpSq ((1 - shift σ) * projection h t) (c * (a⁻¹) ^ 2) := by
  obtain ⟨B, e, b⟩ := projection_factor h ha lo
  rw [e, ← Matrix.mul_assoc]
  exact op.mul b hc

open Classical in
theorem lower_displacement {T : Matrix ι ι ℝ} (h : T.IsHermitian) {t c d : ℝ}
    (ht : 0 ≤ t) (hc : 0 ≤ c) (bd : OpSq T d)
    {σ : Equiv.Perm ι} (op : OpSq ((1 - shift σ) * projection h t) c) :
    OpSq ((1 - shift σ) * T) (2 * c * d + 8 * t ^ 2) := by
  let P := projection h t
  intro x
  have e : (1 - shift σ) * T = (1 - shift σ) * P * T - (1 - shift σ) * (-(1 - P) * T) := by
    simp only [neg_mul, mul_neg, sub_neg_eq_add, ← Matrix.mul_assoc, ← add_mul, ← mul_add,
      add_sub_cancel, mul_one]
  rw [e, sub_mulVec]
  refine (norm_sub _ _).trans ?_
  have a := (op.mul bd hc) x
  have b := (projection_residual h ht) x
  have r : normSq (((1 - shift σ) * (-(1 - P) * T)) *ᵥ x) ≤ 4 * (t ^ 2 * normSq x) := by
    rw [← mulVec_mulVec, delta_apply]
    apply (norm_delta _ _).trans
    simp only [neg_mul, neg_mulVec, normSq, Pi.neg_apply, neg_sq]
    exact mul_le_mul_of_nonneg_left b (by norm_num)
  change normSq (((1 - shift σ) * P * T) *ᵥ x) ≤ _ at a
  linarith only [r, a]

end BGT.Local.Paths
