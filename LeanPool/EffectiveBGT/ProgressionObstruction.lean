/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.LatticeObstruction
public import LeanPool.EffectiveBGT.LatticeVolume
public import LeanPool.EffectiveBGT.ProgressionSubgroup
public import LeanPool.EffectiveBGT.ProgressionObstructionStatement

/-! No uniform polynomial size bound for coset nilprogressions
inside any fixed positive power, even in honest groups with
symmetric identity-containing covering sets. -/

@[expose] public noncomputable section
namespace BGT
open Finset _root_.BGT.Lattice
open scoped Pointwise

open Classical in
theorem Lattice.approx (n R : ℕ) :
    (Global.total (Motion n)).Approximate (↑(2 ^ n + 1 : ℕ)) (box n R) := by
  let X := insert (1 : Motion n) (corners n R)
  have sub : X ⊆ box n R := insert_subset (unit _ _) (corners_sub _ _)
  have in3 : X ⊆ box n R ^ 3 := by
    simpa using sub.trans (show box n R ⊆ box n R ^ 3 by
      simpa using pow_subset_pow_right (unit n R) (by decide : 1 ≤ 3))
  apply Global.approx (unit _ _) (fun _ => inverse)
  refine ⟨X, mem_insert_self _ _,?_, in3,
    Nat.cast_le.mpr ((card_insert_le _ _).trans (Nat.add_le_add_right (corners_size _ _) _)),
    (cover n R).trans (mul_subset_mul (subset_insert _ _) (Subset.refl _))⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|a
  · simp [X]
  exact mem_insert_of_mem (corners_inv a)

open Classical in
theorem factorialProgressionObstruction : FactorialProgressionObstruction := by
  intro n R hR
  refine ⟨Motion n, Global.total _, box n R, Lattice.approx _ _, box_size _ _,?_⟩
  intro d hd P r s C sub normal
  obtain ⟨U, I, hn, inU, fin, nil⟩ := Global.contains_progression normal
  rw [Global.power] at sub
  have large : n.factorial ≤ 2 * (d * R) + 1 :=
    (hR.trans (Nat.le_mul_of_pos_left _ hd)).trans (by omega)
  have sz := sharp I inU ((show P ⊆ (box n R) ^ d from sub).trans (box_pow _ _ _)) large
  refine ⟨sz,?_⟩
  rw [box_size, mul_left_comm (d ^ n), ← mul_pow]
  exact Nat.mul_le_mul_left _ (sz.trans (Nat.pow_le_pow_left (by nlinarith) n))

open Classical in
theorem noPolynomialProgression : NoPolynomialProgression := by
  intro c d M hd
  obtain ⟨n, lo, big, cost⟩ := factorial_exceeds (c + d) M
  obtain ⟨G, L, A, h, sz, ob⟩ := factorialProgressionObstruction n n.factorial le_rfl
  refine ⟨_, lo, big, G, L, A, h,?_⟩
  intro P r s C sub normal
  have b := (ob d hd P r s C sub normal).2
  have x : d ^ n ≤ (2 ^ n + 1) ^ d := by
    calc
      _ ≤ (2 ^ d) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := d)).le _
      _ = (2 ^ n) ^ d := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_succ _) _
  rcases P.card.eq_zero_or_pos with z|p
  · rw [z, mul_zero, sz]
    exact Nat.mul_pos (Nat.factorial_pos _) (by positivity)
  apply (Nat.mul_lt_mul_right (show 0 < (2 ^ n + 1) ^ d by positivity)).mp
  rw [mul_right_comm, ← pow_add, mul_comm A.card]
  exact (Nat.mul_lt_mul_of_pos_right cost p).trans_le (b.trans (Nat.mul_le_mul_right _ x))

end BGT
