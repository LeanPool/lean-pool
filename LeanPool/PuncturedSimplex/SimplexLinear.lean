/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexFifteenExclude
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A linear threshold in the number of simplex deletions. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

variable {I : Type*} [Fintype I] {g : I → V}

open Classical in
theorem linear_control {q : ℕ} (pg : projective g)
    (y : I → ZMod 2) (far : reaches g q y)
    (len : Fintype.card I ≤ 2 * q + (missing g).card + 1)
    (big : 15 ≤ Module.finrank (ZMod 2) V)
    (few : (missing g).card + 1 ≤ Module.finrank (ZMod 2) V) :
    ∃ (a : Form V) (F : Finset V), F ⊆ univ.image g ∧
      (∀ i, y i = a (g i) ↔ g i ∈ F) ∧
      (F.card = 0 ∨ ((missing g).card + 1 = Module.finrank (ZMod 2) V ∧ F.card ≤ 2)) := by
  let k := (missing g).card + 1
  let d := padded g y k
  have pos (a : Form V) : 0 ≤ coeff d ⊤ a := by
    unfold d
    rw [spectrum_distance]
    have := far a
    dsimp [k]
    omega
  have dim : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have diag : d 0 = (holes d).card + (1 : ℤ) := by
    unfold d
    rw [diag_count pg, holes_eq pg]
    simp [k]
  have ran := sign_range pg y k
  obtain ⟨a, M, e, w, hi, cub⟩ := max_coefficient pg y k pos
  have n := missing_count pg
  have ieq : (Fintype.card I : ℤ) = (Fintype.card V : ℤ) - k := by unfold k; omega
  rw [ieq] at w hi cub
  have room := (Fifteen.polynomial_room _ big).1
  rw [← dim] at room
  have small := Fifteen.sharpen (Fintype.card V) (Module.finrank (ZMod 2) V) k M
    (by unfold k; omega) (by exact_mod_cast few) (by exact_mod_cast big)
    (by exact_mod_cast room) w (by omega) cub
  have net := walsh_debit a ran diag
  rw [e] at net
  rw [net, ← mul_assoc, show (10 : ℤ) * 2 = 20 by decide] at small
  have sub : flaws d a ⊆ univ.image g := by
    intro v hv
    obtain ⟨-, nz, fill⟩ := mem_filter.mp hv
    by_contra no
    have mis : v ∈ missing g := mem_sdiff.mpr ⟨mem_univ _, by simp [nz, no]⟩
    rw [← holes_eq pg y k] at mis
    have q : d v = 0 := (mem_filter.mp mis).2.2
    rw [q, zero_mul] at fill
    contradiction
  have flip (i : I) : y i = a (g i) ↔ g i ∈ flaws d a := by
    simp only [flaws, mem_filter, mem_univ, true_and, pg.1.2 i, ne_eq,
      not_false_eq_true, d, used pg]
    exact (by decide : ∀ t u, t = u ↔ -spin t * spin u = -1) _ _
  have bound := Fifteen.control_flaws (d := d) (a := a) dim big
    (by unfold d; rw [holes_eq pg]; exact few) pos ran diag (by exact_mod_cast small)
  unfold d at bound
  rw [holes_eq pg] at bound
  exact ⟨a, flaws d a, sub, flip, bound⟩

theorem linear_opposite {q : ℕ} (pg : projective g)
    (y : I → ZMod 2) (far : reaches g q y)
    (len : Fintype.card I ≤ 2 * q + (missing g).card + 1)
    (big : 15 ≤ Module.finrank (ZMod 2) V)
    (few : (missing g).card + 1 < Module.finrank (ZMod 2) V) : opposite g y := by
  obtain ⟨a, F, _, h, b⟩ := linear_control pg y far len big few.le
  have f := b.resolve_right (fun x => few.ne x.1)
  exact ⟨a, fun i hi => by have mem := (h i).mp hi; simp [card_eq_zero.mp f] at mem⟩

/-- The full parameter range from rank 15. At most r−2 deletions,
no restrictions on how the missing points intersect each other. -/
theorem linear_radius (pg : projective g)
    (big : 15 ≤ Module.finrank (ZMod 2) V)
    (few : (missing g).card + 1 < Module.finrank (ZMod 2) V)
    {q : ℕ} (len : 2 * q + (missing g).card + 1 = Fintype.card I) :
    radius g q ∧ ∀ y, reaches g q y ↔ opposite g y := by
  have f (y : I → ZMod 2) (h : reaches g q y) :=
    linear_opposite pg y h len.ge big few
  exact ⟨radius_of_block pg (by omega) len
    (fun y h => f y (fun a => Nat.le_of_succ_le (h a))),
    fun y => ⟨f y, fun z => opposite_reaches pg z len⟩⟩

end
end ThreeWeight.General.IntegralWalsh
