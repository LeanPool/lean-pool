/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! DRE12 HARD_PAIR §4: countably/incomparably indexed scalar cross modes.
Pointwise costs are dominated by trace mass plus an indicator of locked modes. -/

@[expose] public section

noncomputable section
open Finset
namespace C182Pair
/-- The logarithmic cost contributed by a spectral value to the hard determinant. -/
def cost (x : ℝ) := - Real.log (1-x)
theorem cost_nonneg {x : ℝ} (hx : 0 ≤ x) (h : x < 1) : 0 ≤ cost x := by
  exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
theorem low_cost {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1 / 2) : cost x ≤ 2 * x := by
  have hp : 0 < 1-x := by linarith
  have ha := Real.one_sub_inv_le_log_of_pos hp
  have hb : (1-x)⁻¹-1 = x / (1-x) := by field_simp;ring
  have hc : x / (1-x) ≤ 2 * x := (div_le_iff₀ hp).mpr (by nlinarith [mul_nonneg hx (show 0 ≤ 1-2
    * x by
    linarith)])
  unfold cost;linarith
theorem channel_envelope {x t M : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (_hm : 0 ≤ M)
    (hcap : cost x ≤ M) :
    cost x ≤ (2 + 2 * t) * x + (if t ≤ cost x then M else 0) := by
  split_ifs with h
  · nlinarith [mul_nonneg ht hx]
  · by_cases hl : x ≤ 1 / 2
    · nlinarith [low_cost hx hl, mul_nonneg ht hx]
    · nlinarith [mul_nonneg ht (show 0 ≤ 2 * x-1 by linarith)]
theorem finite_locked_budget {ι : Type*} (s : Finset ι) (x : ι → ℝ) {t M : ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (ht : 0 ≤ t) (hm : 0 ≤ M) (hc : ∀ i ∈ s, cost (x i) ≤ M) :
    ∑ i ∈ s, cost (x i) ≤ (2 + 2 * t) * (∑ i ∈ s, x i) + ((s.filter (fun i => t ≤ cost (x
      i))).card :
      ℝ) * M := by
  classical
  calc
    _ ≤ ∑ i ∈ s, ((2 + 2 * t) * x i + if t ≤ cost (x i) then M else 0) :=
      sum_le_sum (fun i hi => channel_envelope (hx i hi) ht hm (hc i hi))
    _ = _ := by simp [sum_add_distrib, mul_sum, ← sum_filter]
/-- If a positive amount of log cost remains above the trace tail,
an actual finite family of channels realizes any strict lower population bound. -/
theorem locked_population {ι : Type*} (x : ι → ℝ) {t M B L : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, x i < 1) (hs : Summable x)
    (hB : ∑' i, x i ≤ B) (ht : 0 ≤ t) (hm : 0 ≤ M) (hc : ∀ i, cost (x i) ≤ M)
    (hL : (2 + 2 * t) * B + L * M < ∑' i, cost (x i)) :
    ∃ a : Finset ι, L < a.card ∧ ∀ i ∈ a, 1-x i ≤ Real.exp (-t) := by
  classical
  by_contra! h
  apply hL.not_ge
  apply Real.tsum_le_of_sum_le (fun i => cost_nonneg (hx i) (hu i))
  intro s
  let a := s.filter (fun i => t ≤ cost (x i))
  have ha : (a.card : ℝ) ≤ L := by
    by_contra! hn
    obtain ⟨i, hi, hh⟩ := h a hn
    have hh' := (mem_filter.mp hi).2
    have hp : 0 < 1-x i := by linarith [hu i]
    have hlog : Real.log (1-x i) ≤ -t := by dsimp [cost] at hh'; linarith
    exact hh.not_ge ((Real.log_le_iff_le_exp hp).mp hlog)
  exact (finite_locked_budget s x (fun i _ => hx i) ht hm (fun i _ => hc i)).trans
    (add_le_add (mul_le_mul_of_nonneg_left ((hs.sum_le_tsum s (fun i _ => hx i)).trans hB) (by
      linarith))
      (mul_le_mul_of_nonneg_right ha hm))
end C182Pair
