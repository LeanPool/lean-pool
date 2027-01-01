/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Graph

/-! # Continuous page restrictions in L² -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff

/-- Each sheet measure is dominated by the measure of the entire book. -/
theorem sheet_le_one_smul (d : ℕ) (i : Fin N) : sheet d i ≤ (1 : ℝ≥0∞) • μ N d := by
  simpa using sheet_le d i

theorem preserving (d : ℕ) (i : Fin N) :
    MeasurePreserving (fold i) (half d) (sheet d i) := ⟨(fold_cont i).measurable,rfl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restrict an L² function on the book to a selected page. -/
def pull (i : Fin N) : Lp E 2 (μ N d) →L[ℝ] Lp E 2 (half d) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fold i) (preserving d i)).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (sheet_le_one_smul d i))

theorem pull_ae (i : Fin N) (w : Lp E 2 (μ N d)) :
    ⇑(pull i w) =ᵐ[half d] ⇑w ∘ fold i := by
  let v : Lp E 2 (sheet d i) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (sheet_le_one_smul d i) w
  apply (Lp.coeFn_compMeasurePreserving v (preserving d i)).trans
  exact (sheet_ae i (p := fun x => v x = w x)).mp
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (sheet_le_one_smul d i) w)

theorem pull_mem (i : Fin N) (w : Lp E 2 (μ N d)) :
    MemLp (⇑w ∘ fold i) 2 (half d) := (Lp.memLp _).ae_eq (pull_ae i w)

end
end LiYau.Book
