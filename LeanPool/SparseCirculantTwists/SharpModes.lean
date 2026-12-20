/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SharpGraph

/-! Every nontrivial character of a Hamming graph has a direction of
strictly negative energy curvature. The test varies on one coordinate. -/

@[expose] public section

noncomputable section
namespace Twist.Sharp

variable {m : ℕ} [NeZero m]

section Orthogonality
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Real part of character orthogonality (arbitrary target exponent). -/
theorem sum_cos {χ : G →+ ZMod m} (hχ : χ ≠ 0) :
    ∑ u, Real.cos (charAngle χ u) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, χ a ≠ 0 := by
    by_contra! h
    exact hχ (AddMonoidHom.ext h)
  have hsin : ∑ u, Real.sin (charAngle χ u) = 0 := by
    have he : ∑ u, Real.sin (charAngle χ u) = -∑ u, Real.sin (charAngle χ u) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.neg G) _ _ ?_
      intro u
      change _ = -Real.sin (angle (χ (-u)))
      rw [map_neg, ← zero_sub (χ u), ← periodic_sub _ Real.sin_add_two_pi]
      simp [charAngle, angle]
    linarith
  have he : ∑ u, Real.cos (charAngle χ u) =
      ∑ u, Real.cos (charAngle χ a - charAngle χ u) := by
    refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun u => ?_
    unfold charAngle
    rw [periodic_sub _ Real.cos_add_two_pi, ← map_sub]
    simp
  simp_rw [Real.cos_sub] at he
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsin, mul_zero, add_zero] at he
  have hne : 1 - Real.cos (charAngle χ a) ≠ 0 := by
    have h0 := nonzero_twist ha
    simp only [twist, mul_one] at h0
    change 1 - Real.cos (angle (χ a)) ≠ 0
    have hs := Real.sin_pos_of_pos_of_lt_pi (x := angle (χ a) / 2)
      (by linarith [h0.1]) (by linarith [h0.2.1])
    have h := Real.cos_two_mul (angle (χ a) / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
    exact ne_of_gt (by nlinarith [Real.sin_sq_add_cos_sq (angle (χ a) / 2)])
  exact (mul_eq_zero.mp (show (1 - Real.cos (charAngle χ a)) *
    (∑ u, Real.cos (charAngle χ u)) = 0 by rw [sub_mul, one_mul, ← he, sub_self])).resolve_left hne

end Orthogonality

variable {p k : ℕ} [NeZero p]

/-- Character restricted to a single coordinate. -/
def line (χ : Cube p k →+ ZMod m) (i : Fin k) : ZMod p →+ ZMod m where
  toFun a := χ (axis i a)
  map_zero' := by simp
  map_add' a b := by rw [axis_add, map_add]

omit [NeZero p] [NeZero m] in
theorem exists_active {χ : Cube p k →+ ZMod m} (hχ : χ ≠ 0) :
    ∃ i, line χ i ≠ 0 := by
  by_contra! h
  apply hχ
  apply AddMonoidHom.ext
  intro u
  have hz (i : Fin k) : χ (axis i (u i)) = 0 := DFunLike.congr_fun (h i) _
  calc
    χ u = χ (∑ i, axis i (u i)) := by rw [sum_axis]
    _ = 0 := by simp only [map_sum, hz, Finset.sum_const_zero]

theorem neighbor_sum (u : Cube p k) (f : Cube p k → ℝ) :
    (∑ v ∈ (cayley (jumps p k)).neighborFinset u, f v) =
      ∑ a ∈ jumps p k, f (u - a) := by
  refine Finset.sum_bij (fun v _ => u - v) ?_ ?_ ?_ ?_
  · intro v hv
    exact adj_iff.mp (((cayley (jumps p k)).mem_neighborFinset u v).mp hv)
  · exact fun _ _ _ _ h => sub_right_inj.mp h
  · intro a ha
    refine ⟨u - a, ?_, sub_sub_cancel u a⟩
    rw [SimpleGraph.mem_neighborFinset, adj_iff, sub_sub_cancel]
    exact ha
  · intro v _
    rw [sub_sub_cancel]

theorem form_sum (χ : Cube p k →+ ZMod m) (x : Cube p k → ℝ) :
    2 * form (cayley (jumps p k)) (charAngle χ) x =
      ∑ a ∈ jumps p k, Real.cos (charAngle χ a) * ∑ u, (x u - x (u - a)) ^ 2 := by
  unfold form
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := jumps p k)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [neighbor_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold charAngle
  rw [periodic_sub _ Real.cos_add_two_pi, ← map_sub, sub_sub_cancel]

end Twist.Sharp
