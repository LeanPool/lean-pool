/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Integral
public import LeanPool.OrdinaryChowla.Swap.Division
import Mathlib.Tactic.Linarith

/-! # Translations, divisibility slices and time restrictions of the ordinary law

Translation loses two bounded end sums. The other identities already hold
on each finite grid, including for observations without a uniform bound.
-/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

private theorem raw_shift_error (b : ℕ) {f : Obs} (hf : Bdd f) (a : ℕ) :
    Tendsto (fun X => raw b (fun Y n => f Y (n + a)) X - raw b f X) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf
  refine squeeze_zero_norm (fun X => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat ((a : ℝ) * C + a * C))
  let F (i : ℕ) := f X (i + 1)
  have bound (k : ℕ) : |∑ i ∈ range a, F (k + i)| ≤ (a : ℝ) * C := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [card_range, nsmul_eq_mul] using
      sum_le_card_nsmul (range a) (fun i => |F (k + i)|) C (fun i _ => hC X _)
  have h := sum_range_add F a (b * X)
  rw [Nat.add_comm a (b * X), sum_range_add F (b * X) a] at h
  have hshift : (∑ i ∈ range (b * X), f X (i + 1 + a)) = ∑ i ∈ range (b * X), F (a + i) :=
    sum_congr rfl fun i _ => congrArg (f X) (by omega : i + 1 + a = a + i + 1)
  have hend : (∑ i ∈ range (b * X), F (a + i)) - (∑ i ∈ range (b * X), F i) =
      (∑ i ∈ range a, F (b * X + i)) - (∑ i ∈ range a, F (0 + i)) := by
    simp only [zero_add]
    linarith only [h]
  rw [Real.norm_eq_abs, raw, raw, ← sub_div, hshift, hend, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    ((abs_sub _ _).trans (add_le_add (bound (b * X)) (bound 0))) (Nat.cast_nonneg _)

/-- Every fixed forward shift preserves the integral of a bounded observation. -/
theorem I_shift (u : Cut) (b : ℕ) {f : Obs} (hf : Bdd f) (a : ℕ) :
    I u b (fun X n => f X (n + a)) = I u b f := by
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique
    ((tendsto_I u b (hf.comp (fun n => n + a))).sub (tendsto_I u b hf))
    ((raw_shift_error b hf a).mono_left u.large)

/-- Division by d identifies its divisibility slice with the shorter grid. -/
theorem I_slice (u : Cut) (b : ℕ) (f : Obs) {d : ℕ} (hd : 0 < d) :
    I u (d * b) (fun X n => if d ∣ n then f X (n / d) else 0) = I u b f := by
  have he : raw (d * b) (fun X n => if d ∣ n then f X (n / d) else 0) = raw b f := by
    funext X
    rw [raw, raw, Swap.sum_dvd_div, Nat.mul_assoc, Nat.mul_div_cancel_left _ hd]
  unfold I
  rw [he]

/-- Dilation pulls an observation back from a divisibility slice. -/
theorem I_dilate (u : Cut) (b : ℕ) (f : Obs) {d : ℕ} (hd : 0 < d) :
    I u (d * b) (fun X n => if d ∣ n then f X n else 0) =
      I u b (fun X n => f X (d * n)) := by
  rw [← I_slice u b (fun X n => f X (d * n)) hd]
  apply I_congr
  intro X n _ _
  by_cases hn : d ∣ n
  · rw [ite_eq_left hn, ite_eq_left hn, Nat.mul_div_cancel' hn]
  · rw [ite_eq_right hn, ite_eq_right hn]

/-- Restricting the time coordinate to (0,a] shortens the integral. -/
theorem I_restrict (u : Cut) {a b : ℕ} (hab : a ≤ b) (f : Obs) :
    I u b (fun X n => if n ≤ a * X then f X n else 0) = I u a f := by
  have he : raw b (fun X n => if n ≤ a * X then f X n else 0) = raw a f := by
    funext X
    have ht : (range (b * X)).filter (fun i => i + 1 ≤ a * X) = range (a * X) := by
      ext i
      rw [mem_filter, mem_range, mem_range]
      have := Nat.mul_le_mul_right X hab
      omega
    rw [raw, raw, ← sum_filter, ht]
  unfold I
  rw [he]

end Chowla.Law
