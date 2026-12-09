/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.PositiveGambler
public import LeanPool.FiniteStateNormality.Agafonov.WindowAverages

/-!
# One State Rate
-/

@[expose] public section

namespace Agafonov.PositiveGambler
open Filter Topology
open scoped BigOperators
noncomputable section

/-- One-state log capital is the sum of its one-symbol window contributions. -/
theorem unit_log_capital_prefix {α : Type u} [Fintype α] (H : PositiveGambler α Unit)
    (x : ℕ → α) (n : ℕ) :
    Real.log (H.capital () (prefixList x n)) =
      ∑ i ∈ Finset.range n, Real.log (H.capital () (prefixList (fun j => x (i + j)) 1)) := by
  induction n with
  | zero => simp [capital]
  | succ n ih =>
    rw [prefix_add, capital_append, Real.log_mul (ne_of_gt (H.capital_pos () _))
      (ne_of_gt (H.capital_pos _ _))]
    have hr : H.run () (prefixList x n) = () := Subsingleton.elim _ _
    rw [hr, ih, Finset.sum_range_succ]

/-- Strict negativity of the uniform one-symbol mean for a nonneutral fair strategy. -/
theorem sum_log_one_word_neg {b : ℕ} (H : PositiveGambler (Fin b) Unit)
    (hbad : ∃ a : Fin b, H.factor () a ≠ 1) :
    (∑ w : Fin 1 → Fin b, Real.log (H.capital () (List.ofFn w))) < 0 := by
  obtain ⟨a, ha⟩ := hbad
  have hsum : (∑ w : Fin 1 → Fin b, Real.log (H.capital () (List.ofFn w))) <
      ∑ w : Fin 1 → Fin b, (H.capital () (List.ofFn w) - 1) := by
    apply Finset.sum_lt_sum
    · intro w _
      exact Real.log_le_sub_one_of_pos (H.capital_pos () _)
    · refine ⟨fun _ => a, Finset.mem_univ _, ?_⟩
      apply Real.log_lt_sub_one_of_pos (H.capital_pos () _)
      simpa [capital] using ha
  apply lt_of_lt_of_eq hsum
  rw [Finset.sum_sub_distrib, H.sum_capital]
  simp

/-- Uniform mean log return of a gambler with one state. -/
def unitMeanLog {b : ℕ} (H : PositiveGambler (Fin b) Unit) : ℝ :=
  (b : ℝ)⁻¹ * ∑ w : Fin 1 → Fin b, Real.log (H.capital () (List.ofFn w))

theorem unitMeanLog_neg {b : ℕ} (hb : 0 < b) (H : PositiveGambler (Fin b) Unit)
    (hbad : ∃ a : Fin b, H.factor () a ≠ 1) : H.unitMeanLog < 0 := by
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hbR) (H.sum_log_one_word_neg hbad)

/-- On a normal input, a one-state gambler's normalized log capital has its fair-symbol mean. -/
theorem unit_log_rate_tendsto {b : ℕ} (hb : 0 < b) (H : PositiveGambler (Fin b) Unit)
    (x : ℕ → Fin b) (hx : IsNormal x) :
    Tendsto (fun n : ℕ => Real.log (H.capital () (prefixList x n)) / n)
      atTop (𝓝 H.unitMeanLog) := by
  have he : (fun n : ℕ => Real.log (H.capital () (prefixList x n)) / n) =
      (fun n : ℕ => (∑ i ∈ Finset.range n,
        Real.log (H.capital () (prefixList (fun j => x (i + j)) 1))) / n) := by
    funext n
    rw [unit_log_capital_prefix]
  rw [he]
  simpa only [pow_one, unitMeanLog] using
    hx.windowAverage_tendsto hb 1 (fun u => Real.log (H.capital () u))

end
end Agafonov.PositiveGambler
