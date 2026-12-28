/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexFar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The all-one coset in a projective code missing fewer than r points. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

variable {I : Type*} [Fintype I] {g : I → V}

theorem opposite_sum (pg : projective g) {y : I → ZMod 2} {b : Form V}
    (opp : ∀ i, y i ≠ b (g i)) (a : Form V) :
    2 * (distance g y (b + a) : ℤ) - Fintype.card I +
        (∑ x ∈ missing g, spin (a x)) + 1 = ∑ x, spin (a x) := by
  rw [← count_sign, ← projective_sum pg a]
  congr 2
  apply sum_congr rfl
  intro i _
  exact (by decide : ∀ x u v, x ≠ u → -spin x * spin (u + v) = spin v)
    _ _ _ (opp i)

theorem opposite_reaches {y : I → ZMod 2} (pg : projective g) (opp : opposite g y)
    {r : ℕ} (len : 2 * r + (missing g).card + 1 = Fintype.card I) : reaches g r y := by
  obtain ⟨b, opp⟩ := opp
  intro a
  have q := opposite_sum pg opp (b + a)
  rw [← add_assoc b, add_own b, zero_add] at q
  have s := spin_nonneg (b + a)
  have m : ∑ x ∈ missing g, spin ((b + a) x) ≤ ((missing g).card : ℤ) := by
    calc
      _ ≤ ∑ _x ∈ missing g, (1 : ℤ) :=
        sum_le_sum (fun _ _ => (by decide : ∀ t, spin t ≤ 1) _)
      _ = _ := by simp
  omega

theorem opposite_boundary (pg : projective g) {y : I → ZMod 2} (opp : opposite g y)
    (small : (missing g).card < Module.finrank (ZMod 2) V)
    {r : ℕ} (len : 2 * r + (missing g).card + 1 = Fintype.card I) :
    ∃ u : Form V, distance g y u = r := by
  obtain ⟨b, opp⟩ := opp
  obtain ⟨a, ne, vac⟩ := zero_off small
  refine ⟨b + a, ?_⟩
  have q := opposite_sum pg opp a
  rw [spin_sum a ne] at q
  have c : ∑ x ∈ missing g, spin (a x) = ((missing g).card : ℤ) := by
    calc
      _ = ∑ _x ∈ missing g, (1 : ℤ) :=
        sum_congr rfl (fun x hx => by rw [vac x hx, spin_zero])
      _ = _ := by simp
  omega

omit [Fintype V] [Fintype I] in
theorem all_one_opposite (g : I → V) : opposite g (fun _ => 1) :=
  ⟨0, fun _ => (by decide : (1 : ZMod 2) ≠ 0)⟩

theorem radius_of_block (pg : projective g)
    (small : (missing g).card < Module.finrank (ZMod 2) V)
    {r : ℕ} (len : 2 * r + (missing g).card + 1 = Fintype.card I)
    (block : ∀ y, reaches g (r + 1) y → opposite g y) : radius g r := by
  refine ⟨?_, _, opposite_reaches pg (all_one_opposite g) len⟩
  intro y
  by_contra! out
  obtain ⟨u, h⟩ := opposite_boundary pg (block y (fun a => out a)) small len
  exact (out u).ne h.symm

end
end ThreeWeight.General.IntegralWalsh
