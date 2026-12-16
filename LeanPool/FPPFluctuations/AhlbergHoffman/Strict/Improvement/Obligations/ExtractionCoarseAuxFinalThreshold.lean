/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxFinalArith

/-!
# Helpers for `extraction_coarse`: the largeness threshold of the removed-piece cost allowance

For `lam := cs / (4 (Crem + 1))` the condition `(n^(9/10) + 2 lam n) Crem ≤ cs n` of `stage2` holds
for all large `n`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux

theorem hcond_eventually (cs Crem : ℝ) (hcs : 0 < cs) (hCrem : 0 ≤ Crem) :
    ∀ᶠ n : ℕ+ in atTop,
      ((n : ℝ) ^ (9 / 10 : ℝ) + 2 * (cs / (4 * (Crem + 1))) * (n : ℝ)) * Crem ≤ cs * (n : ℝ) := by
  have h : Tendsto (fun n : ℕ+ => (n : ℝ) ^ (-(1 / 10 : ℝ)) * (2 * Crem)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      tendsto_pnat_real).mul_const
      (2 * Crem)
    simpa using this
  filter_upwards [h.eventually (gt_mem_nhds hcs)] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast n.pos
  have e : (n : ℝ) ^ (9 / 10 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
    rw [← Real.rpow_one_add' hn0.le (by norm_num)]
    norm_num
  rw [e]
  set a : ℝ := (n : ℝ) ^ (-(1 / 10 : ℝ)) with ha
  have h1 : (Crem + 1) ≠ 0 := by positivity
  have hlam : 2 * (cs / (4 * (Crem + 1))) * Crem ≤ cs / 2 := by
    rw [show 2 * (cs / (4 * (Crem + 1))) * Crem = cs * Crem / (2 * (Crem + 1)) by field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hn1 : (n : ℝ) * (a * (2 * Crem)) ≤ (n : ℝ) * cs := mul_le_mul_of_nonneg_left hn.le hn0.le
  have hlam' := mul_le_mul_of_nonneg_left hlam hn0.le
  nlinarith

theorem eventually_ge_real (c : ℝ) : ∀ᶠ n : ℕ+ in atTop, c ≤ (n : ℝ) :=
  tendsto_pnat_real.eventually_ge_atTop c

/-- `K ≤ Nn / 2 - 1` for all `Nn ≥ n²` once `n` is large. -/
theorem eventually_K_le (K : ℝ) :
    ∀ᶠ n : ℕ+ in atTop, ∀ Nn : ℕ, (n : ℕ) ^ 2 ≤ Nn → K ≤ (Nn : ℝ) / 2 - 1 := by
  filter_upwards [eventually_ge_real (2 * K + 4), eventually_ge_real 1] with n hn hn1 Nn hNn
  have h1 : ((n : ℕ) : ℝ) ^ 2 ≤ (Nn : ℝ) := by exact_mod_cast hNn
  have h2 : ((n : ℕ+) : ℝ) = ((n : ℕ) : ℝ) := rfl
  nlinarith

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
