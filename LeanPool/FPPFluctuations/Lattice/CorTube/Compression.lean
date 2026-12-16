/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Compressing the displacement, budget, and rate of a segment list into five segment types. -/

public section

open Set

namespace FPPLattice

/-- Compress a sum of four-dimensional vectors while conserving its total coefficient. -/
theorem corTube_compress_vectors {q : ℕ} (hq : 0 < q) (X : Fin q → Fin 4 → ℝ)
    {L : ℝ} (hL : 0 < L) :
    ∃ (p : ℕ) (_ : p ≤ 5) (j : Fin p → Fin q) (c : Fin p → ℝ),
      (∀ i, 0 ≤ c i) ∧ (∑ i, c i) = (q : ℝ) / L ∧
        ∑ i, c i • X (j i) = L⁻¹ • ∑ i, X i := by
  classical
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmean : (q : ℝ)⁻¹ • ∑ i, X i ∈ convexHull ℝ (range X) := by
    rw [Finset.smul_sum]
    refine (convex_convexHull ℝ (range X)).sum_mem (fun _ _ => by positivity) ?_ ?_
    · simp [hqr]
    · exact fun i _ => subset_convexHull ℝ (range X) (mem_range_self i)
  obtain ⟨ι, _, Y, w, hY, hind, hw, hsum, heq⟩ := eq_pos_convex_span_of_mem_convexHull hmean
  have hdim := Submodule.finrank_le (vectorSpan ℝ (range Y))
  rw [Module.finrank_fin_fun] at hdim
  have hc : Fintype.card ι ≤ 5 := by
    have := hind.card_le_finrank_succ
    omega
  choose j hj using fun i => hY (mem_range_self i)
  let e := (Fintype.equivFin ι).symm
  let scale : ℝ := q / L
  have hscale : scale * (q : ℝ)⁻¹ = L⁻¹ := by dsimp [scale]; field_simp
  refine ⟨Fintype.card ι, hc, j ∘ e, fun i => scale * w (e i),
    fun i => mul_nonneg (by positivity) (hw _).le, ?_, ?_⟩
  · rw [← Finset.mul_sum, e.sum_comp w, hsum, mul_one]
  · have hsum' := congrArg (fun v : Fin 4 → ℝ => scale • v) heq
    change ∑ i, (scale * w (e i)) • X (j (e i)) = _
    rw [e.sum_comp (fun i => (scale * w i) • X (j i))]
    simpa only [Finset.smul_sum, smul_smul, hscale, ← hj] using hsum'

end FPPLattice
