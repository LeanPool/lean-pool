/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkRotation

/-! Estimates for the projected translations on the same permutation window. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
variable {P : Law G} {N : ℕ} {A δ : ℝ} {D : ℕ} {ε : ℝ}
variable {O : Orbit P ι N A δ}

namespace Slice
variable (Z : Slice O D ε) {x y z : G} {a b : ℝ} {n : ℕ}

theorem c_one : Z.c 1 = 0 := by simp [c, O.zero]
theorem d_one : Z.d 1 = 0 := by simp [d, Z.c_one]
theorem d_nonneg (x : G) : 0 ≤ Z.d x := len_nn _

theorem d_bound (hn : n ≤ N) (hx : x ∈ P.dom ^ n) : Z.d x ≤ n * A :=
  (Z.shrink _).trans (O.q_bound (by omega) hx)

theorem c_diff (hx : x ∈ P.dom ^ (4 * N)) (hy : y ∈ P.dom ^ (4 * N)) :
    Z.c (x * y) - Z.c x = Z.Q *ᵥ O.U x *ᵥ O.b y := by
  rw [c, c, ← mulVec_sub, O.diff hx hy]

theorem c_error (hn : n ≤ N) (hx : x ∈ P.dom ^ n) (hy : y ∈ P.dom ^ (2 * N)) :
    len (Z.c (x * y) - (Z.c x + O.U x *ᵥ Z.c y)) ≤ n * ε * O.q y := by
  rw [← sub_sub, Z.c_diff (O.pad hx (by omega)) (O.pad hy (by omega)), len_comm]
  exact Z.word_comm hn hx (O.valid_b hy)

theorem c_mul (hn : n ≤ N) (hx : x ∈ P.dom ^ n) (hy : y ∈ P.dom ^ n) :
    len (Z.c (x * y) - (Z.c x + O.U x *ᵥ Z.c y)) ≤ n * ε * (n * A) :=
  (Z.c_error hn hx (O.pad hy (by omega))).trans (mul_le_mul_of_nonneg_left
    (O.q_bound (by omega) hy) (mul_nonneg (by positivity) Z.ep))

theorem c_step (hn : n ≤ N) (hx : x ∈ P.dom ^ n) (hy : y ∈ P.dom ^ n) :
    len (Z.c (x * y) - Z.c x) ≤ Z.d y + n * ε * (n * A) := by
  have t := Z.c_mul hn hx hy
  rw [← sub_sub] at t
  have u := (len_diff _ _).trans t
  rw [O.isometry] at u
  exact (sub_le_iff_le_add'.mp u)

theorem d_mul (hn : n ≤ N) (hx : x ∈ P.dom ^ n) (hy : y ∈ P.dom ^ n) :
    Z.d (x * y) ≤ Z.d x + Z.d y + n * ε * (n * A) := by
  have t := (len_diff _ _).trans (Z.c_step hn hx hy)
  unfold d at *
  linarith only [t]

theorem d_compare (hn : n ≤ N) (hx : x ∈ P.dom ^ n) (hxy : x⁻¹ * y ∈ P.dom ^ n) :
    Z.d (x⁻¹ * y) ≤ len (Z.c y - Z.c x) + n * ε * (n * A) := by
  have t := Z.c_mul hn hx hxy
  rw [mul_inv_cancel_left, ← sub_sub, len_comm] at t
  have u := (len_diff _ _).trans t
  rw [O.isometry] at u
  exact sub_le_iff_le_add'.mp u

theorem c_swap (hn : n ≤ N) (hx : x ∈ P.dom ^ n) (hy : y ∈ P.dom ^ n)
    (ax : Z.Near x a) (ap : 0 ≤ a) :
    len (Z.c (x * y) - (Z.c x + Z.c y)) ≤ n * ε * (n * A) + a * (n * A) := by
  apply (len_chain _ (Z.c x + O.U x *ᵥ Z.c y) _).trans
  rw [add_sub_add_left_eq_sub]
  exact add_le_add (Z.c_mul hn hx hy)
    ((ax _ (Z.fixed_c _)).trans (mul_le_mul_of_nonneg_left (Z.d_bound hn hy) ap))

theorem d_bracket (hn : n ≤ N) (hx : x ∈ P.dom ^ n) (hy : y ∈ P.dom ^ n)
    (yx : y * x ∈ P.dom ^ n) (br : (y * x)⁻¹ * (x * y) ∈ P.dom ^ n)
    (ax : Z.Near x a) (ay : Z.Near y a) (ap : 0 ≤ a) :
    Z.d ((y * x)⁻¹ * (x * y)) ≤ 2 * a * (n * A) + 3 * (n * ε * (n * A)) := by
  apply (Z.d_compare hn yx br).trans
  have t := len_chain (Z.c (x * y)) (Z.c x + Z.c y) (Z.c (y * x))
  rw [len_comm (Z.c x + Z.c y), add_comm (Z.c x)] at t
  have u := Z.c_swap hn hx hy ax ap
  rw [add_comm (Z.c x)] at u
  linarith only [t, u, Z.c_swap hn hy hx ay ap]

theorem d_conj (hn : n ≤ N) (hx : x ∈ P.dom ^ n) (hy : y ∈ P.dom ^ n)
    (conj : y⁻¹ * (x * y) ∈ P.dom ^ n) (ax : Z.Near x a) (ap : 0 ≤ a) :
    Z.d (y⁻¹ * (x * y)) ≤ Z.d x + a * (n * A) + 2 * (n * ε * (n * A)) := by
  apply (Z.d_compare hn hy conj).trans
  have t := len_chain (Z.c (x * y)) (Z.c x + Z.c y) (Z.c y)
  rw [add_sub_cancel_right] at t
  unfold d
  linarith only [t, Z.c_swap hn hx hy ax ap]

end Slice
end BGT.Walks
