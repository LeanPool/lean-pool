/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkRotation

/-! A finite coloring for rotations at fixed precision. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
theorem rotated_entry (U : Matrix.unitaryGroup ι ℝ) (σ : Equiv.Perm ι) (i j : ι) :
    |changeLR U U (shift σ) i j| ≤ ((1 : ℕ) : ℝ) := by
  let T := change U (shift σ)
  have st : star (shift σ) * shift σ = 1 := by
    ext x y
    simp [Matrix.star_eq_conjTranspose, shift, Matrix.mul_apply, Matrix.one_apply, eq_comm,
        Function.swap]
  have e : star T * T = 1 := by
    have a : star T = change U (star (shift σ)) := by
      simp only [T, change, StarMul.star_mul, star_star, Matrix.mul_assoc]
    rw [a, show T = change U (shift σ) from rfl, ← change_mul, st, change_one]
  have z : ∑ k, T k j ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, sq] using congrFun (congrFun e j) j
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, Nat.cast_one, one_pow]
  exact (single_le_sum (f := fun k => T k j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq z

variable {G : Type} [Group G] [DecidableEq G] {P : Law G} {N : ℕ} {A δ : ℝ} {D : ℕ} {ε : ℝ}
variable {O : Orbit P ι N A δ}

namespace Slice
variable (Z : Slice O D ε) {x y : G}

open Classical in
theorem close_cut (h : Z.Q.IsHermitian) {a : ℝ} (ap : 0 ≤ a)
    (close : let T := projection h 0
             OpSq (T * O.U x * T - T * O.U y * T) (a ^ 2))
    {v : ι → ℝ} (hv : Z.Fixed v) :
    len (Z.Q *ᵥ O.U x *ᵥ v - Z.Q *ᵥ O.U y *ᵥ v) ≤ a * len v := by
  let T := projection h 0
  have g : Z.Q * T = Z.Q := by
    have e := gram_right Z.Q h (by rw [← Matrix.star_eq_conjTranspose, Z.st, Z.id])
    rw [mul_sub, mul_one] at e
    exact (sub_eq_zero.mp e).symm
  have t : T * Z.Q = Z.Q := by
    have e := congrArg star g
    rwa [StarMul.star_mul, Z.st, show star T = T from (projection_laws h 0).2] at e
  have v0 : T *ᵥ v = v := by
    have b : Z.Q *ᵥ v = v := hv
    conv_lhs => rhs; rw [← b]
    rw [mulVec_mulVec, t, b]
  have z := (Z.shrink _).trans (op_len ap close v)
  change len (Z.Q *ᵥ (T * O.U x * T - T * O.U y * T) *ᵥ v) ≤ _ at z
  have k (w : G) : Z.Q *ᵥ (T * O.U w * T) *ᵥ v = Z.Q *ᵥ O.U w *ᵥ v := by
    rw [← mulVec_mulVec, v0, mulVec_mulVec, ← Matrix.mul_assoc, g, ← mulVec_mulVec]
  rwa [sub_mulVec, mulVec_sub, k, k] at z

open Classical in
theorem near_of_cut {n : ℕ} (hn : n ≤ N) (hx : x ∈ P.dom ^ n)
    (hy : y ∈ P.dom ^ n) {a : ℝ} (close : ∀ v, Z.Fixed v →
      len (Z.Q *ᵥ O.U x *ᵥ v - Z.Q *ᵥ O.U y *ᵥ v) ≤ a * len v) :
    Z.Near (x⁻¹ * y) (a + 2 * n * ε) := by
  apply Z.near_pair (O.pad hx hn) (O.pad hy hn)
  intro v hv
  have s := len_chain (O.U x *ᵥ v) (Z.Q *ᵥ O.U x *ᵥ v) (O.U y *ᵥ v)
  have t := len_chain (Z.Q *ᵥ O.U x *ᵥ v) (Z.Q *ᵥ O.U y *ᵥ v) (O.U y *ᵥ v)
  rw [len_comm (Z.Q *ᵥ O.U y *ᵥ v)] at t
  linarith only [s, t, close _ hv, Z.leak hn hx hv, Z.leak hn hy hv]

open Classical in
theorem coloring (dp : 0 < D) {n : ℕ} (hn : n ≤ N) :
    ∃ (β : Type) (_ : Fintype β) (f : G → β),
      Fintype.card β ≤ (2 * 1 * (1000 * D ^ 2) + 1) ^ (D ^ 2 * D ^ 2) ∧
        ∀ x ∈ P.dom ^ n, ∀ y ∈ P.dom ^ n,
          f x = f y → Z.Near (x⁻¹ * y) ((1000 : ℝ)⁻¹ + 2 * n * ε) := by
  have h : Z.Q.IsHermitian := by rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, Z.st]
  let S := active h
  let l := D ^ 2
  let m := 1000 * l
  let U := h.eigenvectorUnitary
  let f := fun x (i : ↥S) (j : ↥S) => bin 1 m _ (rotated_entry U (O.act x) i j)
  have sl : S.card ≤ l := (active_card h).trans Z.rank
  refine ⟨↥S → ↥S → Fin (2 * 1 * m + 1), inferInstance, f,?_,?_⟩
  · rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul sl sl)
  intro x hx y hy eq
  apply Z.near_of_cut hn hx hy
  intro v hv
  refine Z.close_cut h (by positivity) ?_ hv
  have lp : 0 < l := by unfold l; positivity
  have p := compressed_dist (M := O.U x) (N := O.U y) h h lp
    (by decide : 0 < 1000) sl sl
  simp only [Nat.cast_ofNat] at p
  apply p
  intro i hi j hj
  have e := congrFun (congrFun eq ⟨i, hi⟩) ⟨j, hj⟩
  have hb := bin_dist (show 0 < m by unfold m; positivity) e
  simp only [m, Nat.cast_mul, Nat.cast_ofNat] at hb
  exact hb

end Slice
end BGT.Walks
