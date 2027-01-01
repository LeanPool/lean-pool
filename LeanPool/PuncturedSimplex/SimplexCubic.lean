/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexConvolve
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A cubic constraint on the largest Walsh coefficient of a projective code received word. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

variable {I : Type*} [Fintype I] {g : I → V}

theorem signed_square (pg : projective g) (y : I → ZMod 2) (k : ℤ) :
    (∑ v, padded g y k v ^ 2) = (Fintype.card I : ℤ) + k ^ 2 := by
  classical
  have e : (0 : V) ∉ univ.image g := by simp [pg.1.2]
  rw [← sum_subset (subset_univ (insert 0 (univ.image g))), sum_insert e,
    diag_count pg, sum_image pg.2.injOn]
  · have t (i : I) : padded g y k (g i) ^ 2 = 1 := by
      rw [used pg, neg_sq, sq, spin_double]
    simp [t, add_comm]
  · intro v _ hv
    have m : v ∈ holes (padded g y k) := by
      rw [holes_eq pg]
      exact mem_sdiff.mpr ⟨mem_univ v, hv⟩
    rw [(mem_filter.mp m).2.2]
    simp

theorem cube_shift (pg : projective g) (y : I → ZMod 2) (k : ℤ) (a : Form V) :
    coeff (fun v => padded g y k v ^ 3) ⊤ a =
      coeff (padded g y k) ⊤ a + (k ^ 3 - k) := by
  classical
  have h : (fun v => padded g y k v ^ 3) = fun v =>
      padded g y k v + if v = 0 then k ^ 3 - k else 0 := by
    ext v
    by_cases hv : v = 0
    · rw [hv, diag_count pg, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hv]
      rcases sign_range pg y k v hv with c | c | c <;> rw [c] <;> decide
  rw [h, plain, plain]
  simp only [add_mul, ite_mul, zero_mul, sum_add_distrib]
  simp

theorem atom_cubic (pg : projective g) (y : I → ZMod 2) (k : ℤ)
    (pos : ∀ a, 0 ≤ coeff (padded g y k) ⊤ a)
    (a : Form V) (M : ℤ) (eq : coeff (padded g y k) ⊤ a = M) :
    M * (3 * (Fintype.card V : ℤ) * ((Fintype.card I : ℤ) + k ^ 2)
        - (Fintype.card V : ℤ) ^ 2 - 2 * M ^ 2) ≤ (Fintype.card V : ℤ) ^ 2 * (k ^ 3 - k) := by
  let _ := allForms (V := V)
  have p := triple_pairs _ pos a
  rw [integer_cube, cube_shift pg, integer_parseval, card_forms, signed_square pg, eq] at p
  linarith only [p]

theorem max_coefficient (pg : projective g) (y : I → ZMod 2) (k : ℤ)
    (pos : ∀ a, 0 ≤ coeff (padded g y k) ⊤ a) :
    ∃ a : Form V, ∃ M : ℤ, coeff (padded g y k) ⊤ a = M ∧
      (Fintype.card I : ℤ) + k ^ 2 ≤ k * M ∧ M ≤ (Fintype.card I : ℤ) + k ∧
      M * (3 * (Fintype.card V : ℤ) * ((Fintype.card I : ℤ) + k ^ 2)
        - (Fintype.card V : ℤ) ^ 2 - 2 * M ^ 2) ≤ (Fintype.card V : ℤ) ^ 2 * (k ^ 3 - k) := by
  let _ := allForms (V := V)
  let A := coeff (padded g y k) ⊤
  obtain ⟨a, _, e⟩ := exists_max_image univ A univ_nonempty
  refine ⟨a, A a, rfl, ?_, ?_, atom_cubic pg y k pos a _ rfl⟩
  · have h : ∑ b, A b ^ 2 ≤ (∑ b, A b) * A a := by
      rw [sum_mul]
      exact sum_le_sum fun b hb => by rw [sq]; exact mul_le_mul_of_nonneg_left (e b hb) (pos b)
    have s := integer_inversion (padded g y k) 0
    simp only [map_zero, spin_zero, mul_one, card_forms, diag_count pg] at s
    unfold A at h
    rw [s, integer_parseval, card_forms, signed_square pg, mul_assoc] at h
    exact le_of_mul_le_mul_left h (by exact_mod_cast Fintype.card_pos)
  · have h : distance g y a ≤ Fintype.card I := card_filter_le _ _
    dsimp [A]
    rw [spectrum_distance]
    omega

end
end ThreeWeight.General.IntegralWalsh
