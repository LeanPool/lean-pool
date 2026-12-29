/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PartialGreen
public import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Optional positive determinant strengthening of the same killed/Green
bridge. The straight line to identity remains nonsingular, so its determinant
cannot cross zero. -/

@[expose] public section

open Matrix
open scoped BigOperators

namespace CXS61.PartialGreen
variable {H : Type*} [Fintype H] [DecidableEq H]

theorem principal_det_pos (M : Matrix H H ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hcol : ∀ j, 0 ≤ ∑ i, M i j)
    (hreach : ReachesStrict M) (p : H → Prop) [DecidablePred p] :
    0 < (M.submatrix (Subtype.val : {i // p i} → H) (Subtype.val : {i // p i} → H)).det := by
  classical
  let A : ℝ → Matrix H H ℝ := fun t => (1-t) • (1 : Matrix H H ℝ) + t • M
  let F : ℝ → ℝ := fun t => (A t).submatrix
    (Subtype.val : {i // p i} → H) (Subtype.val : {i // p i} → H) |>.det
  have hi : (1 : Matrix H H ℝ).submatrix
      (Subtype.val : {i // p i} → H) (Subtype.val : {i // p i} → H) = 1 := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.one_apply, Subtype.ext_iff]
  have h0 : F 0 = 1 := by simp [F, A, hi]
  have h1 : F 1 = (M.submatrix
      (Subtype.val : {i // p i} → H) (Subtype.val : {i // p i} → H)).det := by simp [F, A]
  have hf : Continuous F := by
    dsimp [F, A]
    fun_prop
  have hn : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t ≠ 0 := by
    intro t ht
    have hu : IsUnit ((A t).submatrix
        (Subtype.val : {i // p i} → H) (Subtype.val : {i // p i} → H)) := by
      by_cases he : t = 1
      · simpa [A, he] using principal_isUnit M hoff hcol hreach p
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 he
      have ho : ∀ i j, i ≠ j → A t i j ≤ 0 := by
        intro i j hij
        simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply, ite_eq_right hij, mul_zero, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos ht.1 (hoff i j hij)
      have hc : ∀ j, 0 < ∑ i, A t i j := by
        intro j
        have hs : (∑ i, A t i j) = 1-t + t * (∑ i, M i j) := by
          simp [A, Matrix.one_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hs]
        have hp := mul_nonneg ht.1 (hcol j)
        linarith
      apply principal_isUnit (A t) ho (fun j => le_of_lt (hc j)) ?_ p
      exact fun j => ⟨j, .refl, hc j⟩
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rw [← h1]
  by_contra hpos
  have hle : F 1 ≤ 0 := le_of_not_gt hpos
  have hz : (0 : ℝ) ∈ Set.Icc (F 1) (F 0) := ⟨hle, by rw [h0]; norm_num⟩
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    hf.continuousOn hz
  exact hn t ht hFt

theorem det_pos (M : Matrix H H ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hcol : ∀ j, 0 ≤ ∑ i, M i j)
    (hreach : ReachesStrict M) : 0 < M.det := by
  let e : {i : H // True} ≃ H := Equiv.subtypeUnivEquiv (fun _ => True.intro)
  have hp := principal_det_pos M hoff hcol hreach (fun _ => True)
  change 0 < (M.submatrix e e).det at hp
  rw [Matrix.det_submatrix_equiv_self e M] at hp
  exact hp

lemma inverse_block11_det_pos {a b : Type*}
    [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a a ℝ) (U : Matrix a b ℝ) (V : Matrix b a ℝ) (D : Matrix b b ℝ)
    (hD : IsUnit D) (hG : IsUnit (fromBlocks A U V D))
    (hDpos : 0 < D.det) (hGpos : 0 < (fromBlocks A U V D).det) :
    0 < (fromBlocks A U V D)⁻¹.toBlocks₁₁.det := by
  cases hD.nonempty_invertible
  cases hG.nonempty_invertible
  let : Invertible (A - U * ⅟D * V) := invertibleOfFromBlocks₂₂Invertible A U V D
  have hs : 0 < (A - U * ⅟D * V).det := by
    apply (mul_pos_iff_of_pos_left hDpos).mp
    simpa only [← Matrix.det_fromBlocks₂₂] using hGpos
  have hi := invOf_fromBlocks₂₂_eq A U V D
  have hb : (fromBlocks A U V D)⁻¹.toBlocks₁₁ = (A - U * ⅟D * V)⁻¹ := by
    simpa only [invOf_eq_nonsing_inv, toBlocks_fromBlocks₁₁] using
      congrArg Matrix.toBlocks₁₁ hi
  rw [hb, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_pos.mpr hs

/-- The selected Green principal determinant is positive even without
symmetry. This closes the sign asserted in the DRE10 Jacobi argument. -/
theorem inverse_principal_det_pos (M : Matrix H H ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hcol : ∀ j, 0 ≤ ∑ i, M i j)
    (hreach : ReachesStrict M) (p : H → Prop) [DecidablePred p] :
    0 < ((M⁻¹).submatrix (Subtype.val : {i // p i} → H)
      (Subtype.val : {i // p i} → H)).det := by
  let e := Equiv.sumCompl p
  let G := M.submatrix e e
  have huM := isUnit_of_reachesStrict M hoff hcol hreach
  have huG : IsUnit G := (Matrix.isUnit_submatrix_equiv e e).mpr huM
  have huD : IsUnit G.toBlocks₂₂ := by
    change IsUnit (M.submatrix (Subtype.val : {i // ¬p i} → H)
      (Subtype.val : {i // ¬p i} → H))
    exact principal_isUnit M hoff hcol hreach (fun i => ¬p i)
  have hDpos : 0 < G.toBlocks₂₂.det := by
    change 0 < (M.submatrix (Subtype.val : {i // ¬p i} → H)
      (Subtype.val : {i // ¬p i} → H)).det
    exact principal_det_pos M hoff hcol hreach (fun i => ¬p i)
  have hGpos : 0 < G.det := by
    dsimp [G]
    rw [Matrix.det_submatrix_equiv_self]
    exact det_pos M hoff hcol hreach
  have hG : IsUnit (fromBlocks G.toBlocks₁₁ G.toBlocks₁₂ G.toBlocks₂₁ G.toBlocks₂₂) := by
    rw [fromBlocks_toBlocks]
    exact huG
  have hp := inverse_block11_det_pos G.toBlocks₁₁ G.toBlocks₁₂ G.toBlocks₂₁ G.toBlocks₂₂
    huD hG hDpos (by simpa only [fromBlocks_toBlocks] using hGpos)
  rw [fromBlocks_toBlocks] at hp
  have he : G⁻¹.toBlocks₁₁ = (M⁻¹).submatrix
      (Subtype.val : {i // p i} → H) (Subtype.val : {i // p i} → H) := by
    dsimp [G]
    rw [inv_submatrix_equiv]
    rfl
  rw [he] at hp
  exact hp

end CXS61.PartialGreen
