/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.SimplexWeight
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Continuous simplex weight -/

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

/-- Joint continuity of the weight in H `OCYpart`, for arbitrary real endpoints.
The exponential weight is defined before restricting its integration coordinates. -/
theorem continuous_simplexWeight_joint_real (m : ℤ) (d : ℕ) :
    Continuous (fun q : (Environment × InverseTemperature × (ℝ × ℝ)) × (Fin d → ℝ) =>
      simplexWeight q.1.1 q.1.2.1 m d q.1.2.2.1 q.1.2.2.2 q.2) := by
  -- Both endpoint-augmented coordinate vectors vary continuously.
  have hl : Continuous (fun q : (Environment × InverseTemperature × (ℝ × ℝ)) ×
      (Fin d → ℝ) => (Fin.cons q.1.2.2.1 q.2 : Fin (d + 1) → ℝ)) := by
    fun_prop
  have hr : Continuous (fun q : (Environment × InverseTemperature × (ℝ × ℝ)) ×
      (Fin d → ℝ) => (Fin.snoc q.2 q.1.2.2.2 : Fin (d + 1) → ℝ)) := by
    fun_prop
  -- Evaluate the continuous paths, sum their increments, and exponentiate.
  unfold simplexWeight
  apply Real.continuous_exp.comp
  apply Continuous.mul
  · exact continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  · apply continuous_finsetSum
    intro i _
    have hB : Continuous (fun q : (Environment × InverseTemperature × (ℝ × ℝ)) ×
        (Fin d → ℝ) => q.1.1 (m + (i.val : ℤ))) :=
      (continuous_apply _).comp (continuous_fst.comp continuous_fst)
    exact (continuous_eval.comp (hB.prodMk ((continuous_apply i).comp hr))).sub
      (continuous_eval.comp (hB.prodMk ((continuous_apply i).comp hl)))

/-- The weight in H `OCYpart` is continuous in the free coordinates. -/
theorem continuous_simplexWeight_provider (B : Environment) (β : InverseTemperature)
    (m : ℤ) (d : ℕ) (x y : ℝ) : Continuous (simplexWeight B β m d x y) := by
  exact (continuous_simplexWeight_joint_real m d).comp
    (show Continuous (fun w : Fin d → ℝ => ((B, (β, (x, y))), w)) from
      continuous_const.prodMk continuous_id)

end PathLaws.Polymer.SemiDiscrete

end
