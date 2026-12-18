/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Joint
public import LeanPool.OrdinaryChowla.LocalSieve.Allowed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Admissibility of the joint test with one cut

A single order-connected set uses at most three pieces. The two
observables are multiplied after conjugating the test on the base.
-/

@[expose] public section
noncomputable section
open scoped ComplexConjugate

namespace Chowla.Minimax

variable {Q N : ℕ} {I : Set ℤ} {X : Type*} {d : X → X → ℝ}

open scoped Classical in
/-- Three-way label for membership, a point past the start, or a point before the set. -/
def cell (I : Set ℤ) (n : ℕ) : ℕ :=
  if (n : ℤ) ∈ I then 1 else if ∃ a ∈ I, a ≤ (n : ℤ) then 2 else 0

lemma cell_lt (I : Set ℤ) (n : ℕ) : cell I n < 3 := by
  classical
  unfold cell
  split_ifs <;> decide

lemma cell_mem (I : Set ℤ) (n : ℕ) : cell I n = 1 ↔ (n : ℤ) ∈ I := by
  classical
  unfold cell
  split_ifs <;> simp_all

lemma cell_mono (hI : I.OrdConnected) : Monotone (cell I) := by
  classical
  intro n m hnm
  have h : (n : ℤ) ≤ m := by exact_mod_cast hnm
  unfold cell
  by_cases hn : (n : ℤ) ∈ I
  · rw [ite_eq_left hn, ite_eq_left (show ∃ a ∈ I, a ≤ (m : ℤ) from ⟨_, hn, h⟩)]
    split <;> decide
  rw [ite_eq_right hn]
  by_cases h' : ∃ a ∈ I, a ≤ (n : ℤ)
  · rw [ite_eq_left h']
    obtain ⟨a, ha, han⟩ := h'
    have hm : (m : ℤ) ∉ I := fun hm => hn (hI.out ha hm (Set.mem_Icc.mpr ⟨han, h⟩))
    rw [ite_eq_right hm, ite_eq_left (show ∃ a ∈ I, a ≤ (m : ℤ) from ⟨_, ha, han.trans h⟩)]
  · rw [ite_eq_right h']
    exact Nat.zero_le _

/-- Finite alphabet encoding of the position relative to the interval. -/
def cellLabel (hQ : 3 ≤ Q) (I : Set ℤ) (n : ℕ) : Fin Q :=
  ⟨cell I n, (cell_lt I n).trans_le hQ⟩

lemma cell_connected (hQ : 3 ≤ Q) (hI : I.OrdConnected) (i : Fin Q) :
    ((cellLabel hQ I) ⁻¹' {i}).OrdConnected := by
  have hm : Monotone (cellLabel hQ I) := fun _ _ h => cell_mono hI h
  exact Set.ordConnected_singleton.preimage_mono hm

/-- A bound for a single factor in a joint observation. -/
structure Regular (d : X → X → ℝ) (K : ℝ) (φ : X → ℂ) : Prop where
  bound : ∀ x, ‖φ x‖ ≤ 1
  lip : ∀ x y, ‖φ x - φ y‖ ≤ K * d x y

variable {K L : ℝ} {φ ψ : X → ℂ} {z : ℂ}

theorem joint_lip (hφ : Regular d K φ) (hψ : Regular d L ψ)
    (hz : ‖z‖ = 1) (x y : X) :
    ‖z * ψ x * conj (φ x) - z * ψ y * conj (φ y)‖ ≤ (K + L) * d x y := by
  have hx : ‖z * ψ x‖ ≤ 1 := by rw [norm_mul, hz, one_mul]; exact hψ.bound x
  have hy : ‖conj (φ y)‖ ≤ 1 := by rw [Complex.norm_conj]; exact hφ.bound y
  rw [show z * ψ x * conj (φ x) - z * ψ y * conj (φ y) =
    z * ψ x * conj (φ x - φ y) + (z * (ψ x - ψ y)) * conj (φ y) by rw [map_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (z * ψ x), Complex.norm_conj, norm_mul (z * _), norm_mul z (ψ x - ψ y), hz, one_mul,
    add_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hx).trans (hφ.lip x y))
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans (hψ.lip x y))

theorem joint_allowed (hd : ∀ x y, 0 ≤ d x y)
    (hφ : Regular d K φ) (hψ : Regular d L ψ)
    (hQ : 3 ≤ Q) (hKL : K + L ≤ Q) (hz : ‖z‖ = 1) (hI : I.OrdConnected) :
    LocalSieve.Allowed N Q d (jointTest φ ψ z I) := by
  classical
  refine ⟨?_, 1, by decide, by omega, cellLabel hQ I, cell_connected hQ hI, ?_⟩
  · intro n hn x
    unfold jointTest
    split
    · rw [norm_mul, norm_mul, hz, one_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hφ.bound _)).trans (hψ.bound _)
    · simp
  intro n hn m hm hc _ x y
  have he : cell I n = cell I m := congrArg Fin.val hc
  have hi : (n : ℤ) ∈ I ↔ (m : ℤ) ∈ I := by rw [← cell_mem, ← cell_mem, he]
  unfold jointTest
  rw [hi]
  split
  · exact (joint_lip hφ hψ hz x y).trans
      ((mul_le_mul_of_nonneg_right hKL (hd x y)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (Nat.cast_nonneg _)))
  · rw [sub_self, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (abs_nonneg _) (hd x y))

end Chowla.Minimax
