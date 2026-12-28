/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexPalette
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Rigidity on a dense signed support with an extremal diagonal. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

open Classical in
/-- Nonzero points at which the integer weight vanishes. -/
def holes (d : V → ℤ) := univ.filter fun x => x ≠ 0 ∧ d x = 0

open Classical in
theorem holes_card_in (d : V → ℤ) (U : Submodule (ZMod 2) V)
    (c : ∀ x ∈ holes d, x ∈ U) :
    (univ.filter fun u : U => u.val ∈ holes d).card = (holes d).card := by
  apply card_bij (fun u _ => u.val)
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact fun x hx => ⟨⟨x, c x hx⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩

open Classical in
theorem on_flat {d : V → ℤ} (good : ∀ a, 0 ≤ coeff d ⊤ a)
    (ran : ∀ x, x ≠ 0 → d x = 0 ∨ d x = 1 ∨ d x = -1)
    (diag : d 0 ≤ (holes d).card + (1 : ℤ))
    (U : Submodule (ZMod 2) V) (c : ∀ x ∈ holes d, x ∈ U)
    (many : crowd (Fintype.card U) ≤ Fintype.card V) :
    ∃ b : Form U, ∀ u : U, u.val ≠ 0 → d u.val ≠ 0 → d u.val = spin (b u) := by
  have off (x : V) (hx : x ∉ U) : d x = 1 ∨ d x = -1 := by
    have n : x ≠ 0 := fun h => hx (h.symm ▸ U.zero_mem)
    apply (ran x n).resolve_left
    exact fun e => hx (c x (mem_filter.mpr ⟨mem_univ _, n, e⟩))
  obtain ⟨b, hb⟩ := local_peak good U off many
  let cap (u : U) : ℤ := 1 - (if u.val ∈ holes d then 1 else 0) +
    (if u = 0 then ((holes d).card : ℤ) else 0)
  have mass : ∑ u : U, cap u = (Fintype.card U : ℤ) := by
    simp only [cap, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      mul_one, sum_boole, holes_card_in d U c, sum_ite_eq', mem_univ, ite_true]
    ring
  have bound (u : U) (_ : u ∈ univ) : d u.val * spin (b u) ≤ cap u := by
    by_cases n : u = 0
    · simp only [n, ZeroMemClass.coe_zero, map_zero, spin_zero, mul_one, holes, ne_eq,
        mem_filter, mem_univ, ZeroMemClass.coe_eq_zero, true_and, not_true_eq_false,
        false_and, ↓reduceIte, sub_zero, cap]
      change d 0 ≤ 1 + ((holes d).card : ℤ)
      omega
    have nz : u.val ≠ 0 := fun h => n (Subtype.ext h)
    have one := ran u nz
    simp only [cap, holes, mem_filter, mem_univ, true_and, spin, ite_eq_right n]
    split_ifs <;> rcases one with t | t | t <;> simp only [mul_neg, mul_one] <;> omega
  rw [traceSum, plain] at hb
  simp only [zero_add] at hb
  have eq := (sum_eq_sum_iff_of_le bound).mp (le_antisymm (sum_le_sum bound) (mass.trans_le hb))
  refine ⟨b, fun u nz hd => ?_⟩
  have n : u ≠ 0 := fun h => nz (congrArg Subtype.val h)
  have ee := eq u (mem_univ _)
  simp only [holes, ne_eq, mem_filter, mem_univ, ZeroMemClass.coe_eq_zero, true_and, n,
      not_false_eq_true, hd, and_false, ↓reduceIte, sub_zero, add_zero, cap] at ee
  calc
    _ = d u.val * spin (b u) * spin (b u) := by rw [mul_assoc, spin_double, mul_one]
    _ = _ := by rw [ee, one_mul]

end
end ThreeWeight.General.IntegralWalsh
