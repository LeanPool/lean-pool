/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Final.Conic

/-!
# The Laplacian of products of polynomial factors
-/

@[expose] public section

noncomputable section
namespace Niven
open MvPolynomial Conic Finset

/-- Twice the inner product of the polynomial gradients of `u` and `v`. -/
def cross (u v : Form) := 2 * (pderiv 0 u * pderiv 0 v + pderiv 1 u * pderiv 1 v +
    pderiv 2 u * pderiv 2 v)

theorem lap_mul (u v : Form) : lap (u * v) = lap u * v + u * lap v + cross u v := by
  simp only [lap, cross, Derivation.leibniz, smul_eq_mul, map_add]
  ring

theorem cross_mul (u v w : Form) : cross (u * v) w = cross u w * v + u * cross v w := by
  simp only [cross, Derivation.leibniz, smul_eq_mul]
  ring

variable {ι : Type} [DecidableEq ι]

theorem cross_prod (K : ι → Form) (T : Finset ι) (w : Form) :
    cross (∏ i ∈ T, K i) w =
      ∑ i ∈ T, cross (K i) w * ∏ j ∈ T.erase i, K j := by
  induction T using Finset.induction_on with
  | empty => simp [cross]
  | @insert a T ha ih =>
    rw [prod_insert ha, cross_mul, ih, sum_insert ha, erase_insert ha, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hn : a ≠ i := ne_of_mem_of_not_mem hi ha |>.symm
    rw [erase_insert_of_ne hn, prod_insert (by simp [ha])]
    ring

/-- Laplacian recurrence. The two ordered contributions of each unordered pair
    are supplied by the opposite partial fraction coefficients. -/
theorem lap_prod (W : Form) (K : ι → Form) (u : ι → Form) (v : ι → ι → Form)
    (hw : lap W = 0)
    (hu : ∀ i, lap (W * K i) = u i * W)
    (hv : ∀ i j, i ≠ j → cross (K i) (K j) = v i j * K j + v j i * K i)
    (diag : ∀ i, v i i = 0) (T : Finset ι) :
    lap (W*∏ i ∈ T, K i) =
      ∑ i ∈ T, (u i + ∑ j ∈ T, v i j) * W * (∏ j ∈ T.erase i, K j) := by
  induction T using Finset.induction_on with
  | empty => simp [hw]
  | @insert a T ha ih =>
    have base := hu a
    rw [lap_mul, hw, zero_mul, zero_add] at base
    rw [prod_insert ha, mul_left_comm W, mul_comm (K a), lap_mul, ih, cross_mul,
      cross_prod, sum_insert ha, erase_insert ha, sum_insert ha, diag, zero_add]
    let P := ∏ j ∈ T, K j
    have hsum : (∑ i ∈ T, (u i + ∑ j ∈ T, v i j) * W * (∏ j ∈ T.erase i, K j)) * K a +
        W * (∑ i ∈ T, cross (K i) (K a) * (∏ j ∈ T.erase i, K j)) =
        (∑ i ∈ T, (u i + ∑ j ∈ insert a T, v i j) * W * (∏ j ∈ (insert a T).erase i, K j)) +
        (∑ i ∈ T, v a i) * W * P := by
      rw [sum_mul, mul_sum, ←sum_add_distrib, sum_mul, sum_mul, ←sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have hn := ne_of_mem_of_not_mem hi ha
      rw [hv i a hn, sum_insert ha, erase_insert_of_ne hn.symm, prod_insert (by simp [ha])]
      have hP : P = K i * ∏ j ∈ T.erase i, K j := (mul_prod_erase T K hi).symm
      rw [hP]
      ring
    dsimp only [P] at hsum
    linear_combination hsum + (∏ i ∈ T, K i) * base

end Niven
end
