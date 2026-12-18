/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Padding
public import LeanPool.OrdinaryChowla.Progressions.Dynamics.CyclicDetectionBudget

/-! # A uniform quantitative bound for the interval detector -/

@[expose] public section
open OAI.Erdos3

namespace Chowla.Direct

/-- A test for which one has a cyclic Gowers lower bound. The extra
eight units in the input budget cover the density lost by padding. -/
def CyclicWitness (d c : ℕ) (p : ℝ) (u : ℤ → ℂ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) →
    Real.exp (-(p + 8)) ≤ ‖finiteCorrelation Finset.univ f (fun x => u x.val)‖ →
    Real.exp (-((p + 8 + c) ^ c)) ≤ gowersNorm (d + 1) f

private theorem padded_threshold (M : ℕ) [NeZero M] (p : ℝ) :
    Real.exp (-(p + 8)) ≤ ((M : ℝ) / ((2 * M : ℕ) : ℝ)) * Real.exp (-p) := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  calc
    _ = Real.exp (-p - 8) := by congr 1; ring
    _ ≤ Real.exp (-p) / 8 := exp_sub_eight_le_eighth_exp _
    _ ≤ Real.exp (-p) / 2 := by gcongr; norm_num
    _ = _ := by push_cast; field_simp

private theorem cutoff_threshold (s c : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    Real.exp (-cyclicCutoffBudget s c p) ≤ Real.exp (-((p + 8 + c) ^ c)) := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  have hfac : (1 : ℝ) ≤ ((2 ^ (s + 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_two_pow
  unfold cyclicCutoffBudget
  exact (le_mul_of_one_le_left (by positivity) hfac).trans (le_add_of_nonneg_left (by positivity))

/-- Degree at least one is essential for removing an interval cutoff.
The resulting exponent is uniform in the test, the cut, and the length. -/
theorem exists_cut_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ v : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖ →
      Real.exp (-((p + C) ^ C)) ≤
        finiteSupportGowersNorm (d + 1) (Finset.Ico 0 (M : ℤ)) v := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨C, hC, hbound⟩ := exists_cyclicDetectionBudget_bound s c
  refine ⟨C, hC, ?_⟩
  intro p hp u hu M _ a b hab hb v hv hc
  refine (Real.exp_le_exp.mpr (neg_le_neg (hbound p hp))).trans
    ((cyclic_transfer_exponential s c p).trans ?_)
  apply interval_cut_of_cyclic s (le_refl (2 * M)) hab hb v u hv (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (cyclicCutoffBudget_nonneg s c hp))) hc
  intro f hf h
  exact (cutoff_threshold s c hp).trans (hu (2 * M) f hf ((padded_threshold M p).trans h))

end Chowla.Direct
