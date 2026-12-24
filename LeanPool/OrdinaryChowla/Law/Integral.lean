/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Linearity and order for the ordinary law -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

variable (u : Cut) (b : ℕ) {f g : Obs}

@[simp] theorem I_const (a : ℝ) : I u b (fun _ _ => a) = b * a := by
  apply tendsto_nhds_unique (tendsto_I u b (bdd_const a))
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hX
  simp only [raw, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]
  rw [eq_div_iff (by positivity : (X : ℝ) ≠ 0)]
  ring

theorem I_zero : I u b (fun _ _ => 0) = 0 := by simp

theorem I_add (hf : Bdd f) (hg : Bdd g) :
    I u b (fun X n => f X n + g X n) = I u b f + I u b g := by
  apply tendsto_nhds_unique (tendsto_I u b (hf.add hg))
  unfold raw
  simpa only [raw, sum_add_distrib, add_div] using (tendsto_I u b hf).add (tendsto_I u b hg)

theorem I_sub (hf : Bdd f) (hg : Bdd g) :
    I u b (fun X n => f X n - g X n) = I u b f - I u b g := by
  apply tendsto_nhds_unique (tendsto_I u b (hf.sub hg))
  unfold raw
  simpa only [raw, sum_sub_distrib, sub_div] using (tendsto_I u b hf).sub (tendsto_I u b hg)

theorem I_const_mul (c : ℝ) (hf : Bdd f) :
    I u b (fun X n => c * f X n) = c * I u b f := by
  apply tendsto_nhds_unique (tendsto_I u b ((bdd_const c).mul hf))
  unfold raw
  simpa only [raw, ← mul_sum, mul_div_assoc] using (tendsto_I u b hf).const_mul c

theorem I_mul_const (hf : Bdd f) (c : ℝ) :
    I u b (fun X n => f X n * c) = I u b f * c := by
  simp only [mul_comm _ c]
  exact I_const_mul u b c hf

theorem I_sum {α : Type*} (s : Finset α) (F : α → Obs) (h : ∀ a ∈ s, Bdd (F a)) :
    I u b (fun X n => ∑ a ∈ s, F a X n) = ∑ a ∈ s, I u b (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [forall_mem_insert] at h
    simp only [sum_insert ha, I_add u b h.1 (bdd_sum s F h.2), ih h.2]

theorem I_le (hf : Bdd f) (hg : Bdd g)
    (h : ∀ X n, 0 < n → n ≤ b * X → f X n ≤ g X n) :
    I u b f ≤ I u b g := by
  apply le_of_tendsto_of_tendsto (tendsto_I u b hf) (tendsto_I u b hg)
  exact Eventually.of_forall fun X =>
    div_le_div_of_nonneg_right
      (sum_le_sum fun i hi => h X (i + 1) (by omega) (mem_range.mp hi)) (Nat.cast_nonneg X)

theorem I_mono (hf : Bdd f) (hg : Bdd g) (h : ∀ X n, f X n ≤ g X n) :
    I u b f ≤ I u b g := I_le u b hf hg fun X n _ _ => h X n

theorem I_congr (h : ∀ X n, 0 < n → n ≤ b * X → f X n = g X n) :
    I u b f = I u b g := by
  have he : raw b f = raw b g := by
    funext X
    exact congrArg (· / (X : ℝ)) (sum_congr rfl fun i hi => h X (i + 1) (by omega)
      (mem_range.mp hi))
  unfold I
  rw [he]

theorem I_nonneg (hf : Bdd f) (h : ∀ X n, 0 ≤ f X n) : 0 ≤ I u b f := by
  simpa using I_mono u b (bdd_const 0) hf h

theorem abs_I_le (hf : Bdd f) : |I u b f| ≤ I u b (fun X n => |f X n|) := by
  apply le_of_tendsto_of_tendsto (tendsto_I u b hf).abs (tendsto_I u b hf.abs)
  filter_upwards with X
  simp only [raw, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem I_abs_bound {C : ℝ} (hf : ∀ X n, |f X n| ≤ C) : |I u b f| ≤ b * C := by
  apply (abs_I_le u b ⟨C, hf⟩).trans
  simpa using I_mono u b (Bdd.abs ⟨C, hf⟩) (bdd_const C) hf

end Chowla.Law
