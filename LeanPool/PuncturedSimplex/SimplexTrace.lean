/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexSpin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Local Fourier sums on parallel affine flats. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

theorem integer_parseval [Fintype (Form V)] (d : V → ℤ) :
    (∑ a : Form V, coeff d ⊤ a ^ 2) =
      (Fintype.card (Form V) : ℤ) * ∑ v, d v ^ 2 := by
  calc
    _ = ∑ a : Form V, ∑ v, d v * (coeff d ⊤ a * spin (a v)) := by
      apply sum_congr rfl
      intro a _
      rw [sq]
      conv_lhs => rhs; rw [plain]
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro v _
      rw [← mul_sum, integer_inversion]
      ring

theorem flat_sign_spectrum (p : V → ℤ) (values : ∀ v, p v = 1 ∨ p v = -1)
    (pos : ∀ b : Form V, 0 ≤ coeff p ⊤ b) :
    ∃ b : Form V, (Fintype.card V : ℤ) ≤ coeff p ⊤ b := by
  let _ := allForms (V := V)
  by_contra! small
  have e := integer_inversion p 0
  simp only [map_zero, spin_zero, mul_one] at e
  have n : 0 < (Fintype.card (Form V) : ℤ) := by exact_mod_cast Fintype.card_pos
  have h : ∑ a : Form V, coeff p ⊤ a ≤ (Fintype.card (Form V) : ℤ) := by
    rcases values 0 with b | b <;> rw [b] at e <;> omega
  have hs : (∑ v, p v ^ 2) = (Fintype.card V : ℤ) := by
    have s (v : V) : p v ^ 2 = 1 := by rcases values v with j | j <;> simp [j]
    simp [s]
  have u := integer_parseval p
  rw [hs] at u
  have c : 1 ≤ (Fintype.card V : ℤ) := by exact_mod_cast Fintype.card_pos (α := V)
  have t : (∑ a : Form V, coeff p ⊤ a ^ 2) ≤
      (∑ a : Form V, coeff p ⊤ a) * ((Fintype.card V : ℤ) - 1) := by
    rw [sum_mul]
    apply sum_le_sum
    intro a _
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by have := small a; omega) (pos a)
  have r := t.trans (mul_le_mul_of_nonneg_right h (by omega))
  rw [u] at r
  linarith only [r, n]

open Classical in
/-- Walsh coefficient of the translate of d restricted to U. -/
def traceSum (d : V → ℤ) (U : Submodule (ZMod 2) V) (b : Form U) (w : V) : ℤ :=
  coeff (fun u : U => d (w + u.val)) ⊤ b

/-- Restrict the ambient form to U and add the form b on U. -/
def pull (U : Submodule (ZMod 2) V) (b : Form U) (a : Form V) : Form U :=
  a.comp U.subtype + b

open Classical in
theorem trace_inversion [Fintype (Form V)] (d : V → ℤ) (U : Submodule (ZMod 2) V)
    (b : Form U) (w : V) :
    (Fintype.card (Form V) : ℤ) * traceSum d U b w =
      ∑ a : Form V, (coeff d ⊤ a * ∑ u : U, spin (pull U b a u)) * spin (a w) := by
  unfold traceSum
  rw [plain, mul_sum]
  calc
    _ = ∑ u : U, ∑ a : Form V,
        coeff d ⊤ a * spin (pull U b a u) * spin (a w) := by
      apply sum_congr rfl
      intro u _
      rw [← mul_assoc, ← integer_inversion, sum_mul]
      apply sum_congr rfl
      intro a _
      change _ = coeff d ⊤ a * spin (a u.val + b u) * _
      rw [map_add, spin_add, spin_add]
      ring
    _ = _ := by
      rw [sum_comm]
      simp_rw [mul_sum, sum_mul]

end
end ThreeWeight.General.IntegralWalsh
