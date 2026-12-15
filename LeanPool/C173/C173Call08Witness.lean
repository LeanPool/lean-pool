/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173FourTimeKernel
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exact nonzero witness for the Rook–Shrikhande contrast -/

@[expose] public section

noncomputable section

namespace C173.Call08

open C173.SpringProfile Set
open scoped BigOperators RealInnerProductSpace

/-- Appendix (E8)'s coefficient at physical trap and spring rates, with the
common temperature factor placed outside the kernel. -/
def physicalCoefficient (α κ : ℝ) (color : Fin 6 → Bool) : ℝ :=
  (∏ e : Fin 6, (if color e then (-1 : ℝ) else 1) / (4 * darkRate α κ (color e))) *
    ∏ i : Fin 4, (α + ∑ e : Fin 6,
      if edgeStart e = i ∨ edgeEnd e = i then darkRate α κ (color e) else 0)

/-- Specializing the physical coefficient preserves the frozen unit coefficient exactly. -/
theorem physicalCoefficient_unit (color : Fin 6 → Bool) :
    physicalCoefficient 1 1 color = unitCoefficient color := rfl

/-- Every edge factor and every vertex factor of the all-plus coloring is positive. -/
theorem physicalCoefficient_all_plus_pos {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    0 < physicalCoefficient α κ (fun _ ↦ false) := by
  have hrate : 0 < darkRate α κ false := by
    simp [darkRate]
    linarith
  unfold physicalCoefficient
  apply mul_pos
  · apply Finset.prod_pos
    intro e _
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      (div_pos zero_lt_one (mul_pos (by norm_num : (0 : ℝ) < 4) hrate))
  · apply Finset.prod_pos
    intro i _
    apply add_pos_of_pos_of_nonneg hα
    apply Finset.sum_nonneg
    intro e _
    split
    · exact hrate.le
    · exact le_rfl

/-- The physical-rate E8 kernel is nonzero at an equally spaced quadruple
strictly inside every positive window. The common positive thermal prefactor
does not affect this result. -/
theorem physical_four_time_nonzero {α κ τ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hτ : 0 < τ) :
    ∃ s ∈ Ioo (0 : ℝ) (τ / 4),
      (∑ color : Fin 6 → Bool,
        physicalCoefficient α κ color * Real.exp (-fourTimeSlope α κ color * s)) ≠ 0 :=
  exp_sum_nonzero_on_interval (fun _ ↦ false) (physicalCoefficient_all_plus_pos hα hκ).ne'
    (all_plus_slowest α hκ) (by linarith)

/-- Hilbert-space endpoint for the four-bump calculation: three orthogonality
identities and one nonzero pairing imply a strict bound for every triple. -/
theorem residual_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W q Sα Sg K : E} (hα : inner ℝ W Sα = 0) (hg : inner ℝ W Sg = 0)
    (hK : inner ℝ W K = 0) (hq : inner ℝ W q ≠ 0) (A B C : ℝ) :
    0 < |inner ℝ W q| ^ 2 / ‖W‖ ^ 2 ∧
      |inner ℝ W q| ^ 2 / ‖W‖ ^ 2 ≤ ‖q - A • Sα - B • Sg - C • K‖ ^ 2 := by
  let r := q - A • Sα - B • Sg - C • K
  have hr : inner ℝ W r = inner ℝ W q := by
    simp [r, inner_sub_right, real_inner_smul_right, hα, hg, hK]
  have hW : W ≠ 0 := by
    intro h
    apply hq
    simp [h]
  have hn : 0 < ‖W‖ ^ 2 := pow_pos (norm_pos_iff.mpr hW) _
  have hpair : 0 < |inner ℝ W q| ^ 2 := pow_pos (abs_pos.mpr hq) _
  have hcs : |inner ℝ W q| ≤ ‖W‖ * ‖r‖ := by
    rw [← hr]
    exact abs_real_inner_le_norm W r
  refine ⟨div_pos hpair hn, (div_le_iff₀ hn).2 ?_⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  simpa [r, mul_pow, mul_comm] using hsq

end C173.Call08
