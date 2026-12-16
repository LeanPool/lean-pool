/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.LatticeObstructionStatement
public import LeanPool.EffectiveBGT.LatticeCosets

/-! Unbounded superpolynomial cost, including for covers containing
the identity. The threshold is chosen by comparing the second half
of a factorial to a single power. -/

@[expose] public noncomputable section
namespace BGT
open Finset _root_.BGT.Lattice
open scoped Pointwise

open Classical in
theorem factorialObstruction : FactorialObstruction := by
  intro n
  let R := n.factorial
  exact ⟨Motion n, inferInstance, inferInstance, box n R, corners n R, unit n R, fun _ => inverse,
    corners_sub n R, corners_size n R, fun _ => corners_inv, cover n R,
    fun _ I _ _ _ => cosets_lower I le_rfl, translations n, abelian n, cosets_upper n R⟩

namespace Lattice

open Classical in
theorem factorial_exceeds (c M : ℕ) :
    ∃ n : ℕ, M ≤ 2 ^ n + 1 ∧ 2 ≤ 2 ^ n + 1 ∧ (2 ^ n + 1) ^ c < n.factorial := by
  let m := 2 ^ (4 * c) + M + 1
  have large : 2 ^ (4 * c) < m + 1 := by unfold m; omega
  have pos : 0 < m := Nat.succ_pos _
  have lm : M ≤ m := (Nat.le_add_left _ _).trans (Nat.le_succ _)
  have t : m + m < 2 ^ (m + m) := Nat.lt_two_pow_self
  refine ⟨m + m, by omega, by omega,?_⟩
  calc
    _ ≤ (2 ^ (m + m + 1)) ^ c := Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
    _ = 2 ^ ((m + m + 1) * c) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ ((4 * c) * m) := Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_right c (show m + m + 1 ≤ 4 * m by omega)).trans_eq (by ring))
    _ = (2 ^ (4 * c)) ^ m := pow_mul _ _ _
    _ < (m + 1) ^ m := Nat.pow_lt_pow_left large pos.ne'
    _ ≤ m.factorial * (m + 1) ^ m := Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)
    _ ≤ _ := Nat.factorial_mul_pow_le_factorial

end Lattice

open Classical in
theorem noPolynomialCover : NoPolynomialCover := by
  intro c M
  obtain ⟨n, lo, big, cost⟩ := factorial_exceeds c M
  obtain ⟨G, inst, dec, A, X, one, inv, sub, sz, sym, cov, count, _⟩ := factorialObstruction n
  refine ⟨_, lo, big, G, inst, dec, A, insert 1 X, one, inv, insert_subset one sub,
    (card_insert_le _ _).trans (Nat.add_le_add_right sz _), mem_insert_self _ _,?_,
    cov.trans (mul_subset_mul (subset_insert _ _) (Subset.refl _)),
    fun H I hn fi nil => cost.trans_le (count H I hn fi nil)⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|a
  · simp
  exact mem_insert_of_mem (sym x a)

end BGT
