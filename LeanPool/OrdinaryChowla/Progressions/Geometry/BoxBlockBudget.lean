/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.ProgressionPartitionComposition
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Ring.IsFormallyReal

/-! # Box Block Budget -/

@[expose] public section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem expect_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (i : ι) (f : X i → ℝ) :
    (𝔼 x : (∀ j, X j), f (x i)) = 𝔼 a, f a := by
  have h := Fintype.expect_equiv (Equiv.piSplitAt i X)
    (fun x => f (x i)) (fun x => f x.1) (fun _ => rfl)
  rw [h]
  simpa using Finset.expect_product' (Finset.univ : Finset (X i))
    (Finset.univ : Finset (∀ j : {j // j ≠ i}, X j)) (fun a _ => f a)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

/-- Tuples with at least one coordinate in the exceptional set `B`. -/
noncomputable def coordinateExceptional {ι X : Type*} [Fintype ι] [Fintype X]
    (B : Finset X) : Finset (ι → X) := by
  classical
  exact Finset.univ.filter (fun x => ∃ i, x i ∈ B)

theorem not_mem_coordinateExceptional {ι X : Type*} [Fintype ι] [Fintype X]
    (B : Finset X) (x : ι → X) : x ∉ coordinateExceptional B ↔ ∀ i, x i ∉ B := by
  classical
  simp [coordinateExceptional]

theorem coordinateExceptional_density_le {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype X] [Nonempty X] (B : Finset X) :
    ((coordinateExceptional (ι := ι) B).card : ℝ) / Fintype.card (ι → X) ≤
      (Fintype.card ι : ℝ) * (B.card : ℝ) / Fintype.card X := by
  classical
  have hpoint (x : ι → X) : (if ∃ i, x i ∈ B then (1 : ℝ) else 0) ≤
      ∑ i, if x i ∈ B then (1 : ℝ) else 0 := by
    by_cases h : ∃ i, x i ∈ B
    · obtain ⟨i, hi⟩ := h
      rw [ite_eq_left ⟨i, hi⟩]
      calc
        (1 : ℝ) = if x i ∈ B then 1 else 0 := by rw [ite_eq_left hi]
        _ ≤ _ := Finset.single_le_sum
          (f := fun j : ι => if x j ∈ B then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  calc
    _ = 𝔼 x : ι → X, if ∃ i, x i ∈ B then (1 : ℝ) else 0 := by
      rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      congr 3
      ext x
      simp [coordinateExceptional]
    _ ≤ 𝔼 x : ι → X, ∑ i, if x i ∈ B then (1 : ℝ) else 0 :=
      Finset.expect_le_expect (fun x _ => hpoint x)
    _ = ∑ i, 𝔼 x : ι → X, if x i ∈ B then (1 : ℝ) else 0 := Finset.expect_sum_comm _ _ _
    _ = ∑ _i : ι, (B.card : ℝ) / Fintype.card X := by
      congr 1
      funext i
      rw [expect_coordinate (X := fun _ : ι => X) i (fun x : X => if x ∈ B then (1 : ℝ) else 0)]
      simp [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem]
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Erdos3

end

section

namespace Erdos3.BoxProgressionPartition

variable {ι : Type*} {N : ι → ℕ}
    (P : ∀ i, FiniteProgressionPartition (N i))

/-- Label of the product cell containing `x` in the box partition. -/
def cell (x : ∀ i, Fin (N i)) : ∀ i, (P i).Label := fun i => (P i).cell (x i)

/-- Point of the box obtained at the local indices `j` in the cell labeled `a`. -/
def point (a : ∀ i, (P i).Label) (j : ∀ i, Fin ((P i).length (a i))) : ∀ i, Fin (N i) :=
  fun i => (P i).point (a i) (j i)

@[simp] theorem point_val (a : ∀ i, (P i).Label) (j : ∀ i, Fin ((P i).length (a i))) (i : ι) :
    (point P a j i).val = (P i).start (a i) + (P i).step (a i) * (j i).val :=
  (P i).point_val _ _

@[simp] theorem cell_point (a : ∀ i, (P i).Label) (j : ∀ i, Fin ((P i).length (a i))) :
    cell P (point P a j) = a := by
  funext i
  exact (P i).cell_point _ _

end Erdos3.BoxProgressionPartition

end

section

namespace Erdos3.BoxProgressionPartition

variable {ι : Type*} [Fintype ι] {N : ι → ℕ}
    (P : ∀ i, FiniteProgressionPartition (N i))

/-- Coordinates of a box point divided by the respective side lengths. -/
noncomputable def normalizedPoint (x : ∀ i, Fin (N i)) : ι → ℝ :=
  fun i => (x i).val / (N i : ℝ)

/-- Starting coordinates of cell `a` divided by the respective box side lengths. -/
noncomputable def normalizedStart (a : ∀ i, (P i).Label) : ι → ℝ :=
  fun i => ((P i).start (a i) : ℝ) / N i

theorem normalizedPoint_dist_start (hN : ∀ i, 0 < N i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (a : ∀ i, (P i).Label)
    (hwidth : ∀ i, ((P i).step (a i) : ℝ) * (P i).length (a i) ≤ ρ * N i)
    (j : ∀ i, Fin ((P i).length (a i))) :
    dist (normalizedPoint (point P a j)) (normalizedStart P a) ≤ ρ := by
  apply (dist_pi_le_iff hρ).mpr
  intro i
  have hNi : (0 : ℝ) < N i := by exact_mod_cast hN i
  have hj : ((j i).val : ℝ) ≤ (P i).length (a i) := by exact_mod_cast (j i).isLt.le
  rw [Real.dist_eq]
  change |((point P a j i).val : ℝ) / N i - ((P i).start (a i) : ℝ) / N i| ≤ ρ
  rw [point_val, Nat.cast_add, Nat.cast_mul, ← sub_div, add_sub_cancel_left]
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hNi).mpr
  exact (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)).trans (hwidth i)

omit [Fintype ι] in
theorem point_residue (a : ∀ i, (P i).Label) (j : ∀ i, Fin ((P i).length (a i)))
    (q : ℕ) (hstep : ∀ i, q ∣ (P i).step (a i)) (i : ι) :
    (point P a j i).val % q = (P i).start (a i) % q := by
  rw [point_val, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (hstep i)]
  simp

end Erdos3.BoxProgressionPartition

end

section

namespace Erdos3

open scoped BigOperators

theorem progressionBlock_short_side_bound {N q H : ℕ} (hN : 0 < N) (hH : 0 < H)
    (hfit : q * H ≤ N) {L : ℝ} (hL : 0 ≤ L) :
    (Fintype.card (Fin q × Fin (N / q / H + 1)) : ℝ) * L / N ≤ 2 * L / H := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  apply (div_le_div_iff₀ hNr hHr).mpr
  have hc : (Fintype.card (Fin q × Fin (N / q / H + 1)) : ℝ) * H ≤ 2 * N := by
    exact_mod_cast progressionBlock_label_count_mul_le_twice hfit
  nlinarith [mul_le_mul_of_nonneg_right hc hL]

theorem boxBlock_short_side_budget {ι : Type*} [Fintype ι] (N H : ι → ℕ) (q : ℕ)
    (hN : ∀ i, 0 < N i) (hH : ∀ i, 0 < H i) (hfit : ∀ i, q * H i ≤ N i)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    (∑ i, (Fintype.card (Fin q × Fin (N i / q / H i + 1)) : ℝ) *
      (θ * H i / (2 * (Fintype.card ι + 1))) / N i) ≤ θ := by
  have hn : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  calc
    _ ≤ ∑ i, 2 * (θ * H i / (2 * (Fintype.card ι + 1))) / H i := by
      apply Finset.sum_le_sum
      intro i _
      exact progressionBlock_short_side_bound (hN i) (hH i) (hfit i) (by positivity)
    _ = ∑ _i : ι, θ / (Fintype.card ι + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      have hHi : (H i : ℝ) ≠ 0 := by exact_mod_cast (hH i).ne'
      field_simp
    _ ≤ θ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hn).mpr
      nlinarith

theorem exists_box_block_mesh {ι : Type*} (N : ι → ℕ) (q : ℕ) (hq : 0 < q)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hlarge : ∀ i, 2 * (q : ℝ) ≤ ρ * N i) :
    ∃ H : ι → ℕ, (∀ i, 0 < H i) ∧ (∀ i, q * H i ≤ N i) ∧
      (∀ i, (q : ℝ) * H i ≤ ρ * N i) ∧
      (∀ i, ρ * N i / (2 * q) ≤ (H i : ℝ)) := by
  let H : ι → ℕ := fun i => ⌊ρ * N i / q⌋₊
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hx (i) : 2 ≤ ρ * N i / q := (le_div_iff₀ hqr).mpr (hlarge i)
  have hlo (i) : ρ * N i / q - 1 < (H i : ℝ) := Nat.sub_one_lt_floor _
  have hhi (i) : (H i : ℝ) ≤ ρ * N i / q := Nat.floor_le (by positivity)
  have hH (i) : 0 < H i := by
    have h : (0 : ℝ) < H i := by linarith [hlo i, hx i]
    exact_mod_cast h
  have hwidth (i) : (q : ℝ) * H i ≤ ρ * N i := by
    have h := (le_div_iff₀ hqr).mp (hhi i)
    simpa only [mul_comm] using h
  refine ⟨H, hH, ?_, hwidth, ?_⟩
  · intro i
    have h := (hwidth i).trans (mul_le_of_le_one_left (Nat.cast_nonneg (N i)) hρ1)
    exact_mod_cast h
  · intro i
    have heq : ρ * N i / (2 * q) = (ρ * N i / q) / 2 := by ring
    rw [heq]
    linarith [hlo i, hx i]

end Erdos3

end

end OAI
