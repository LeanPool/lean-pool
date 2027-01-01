/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-! # Local openness of squaring in product coordinates -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau
noncomputable section
namespace Balanced
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]

open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem square (M : E × E → E) (c : ContDiffAt ℝ ∞ M 0)
    (l : ∀ᶠ x in 𝓝 (0 : E), M (x, 0) = x ∧ M (0, x) = x) :
    Filter.map (fun x => M (x,x)) (𝓝 (0:E)) = 𝓝 0 := by
  let L := fderiv ℝ M 0
  have d : HasFDerivAt M L 0 := (c.differentiableAt (by simp)).hasFDerivAt
  have i := hasFDerivAt_id (𝕜:=ℝ) (0:E)
  have z := hasFDerivAt_const (𝕜:=ℝ) (0:E) (0:E)
  have a := (d.comp (f:=fun x => (x,0)) (0:E) (i.prodMk z)).unique
    (i.congr_of_eventuallyEq (l.mono fun _ h => h.1))
  have b := (d.comp (f:=fun x => (0,x)) (0:E) (z.prodMk i)).unique
    (i.congr_of_eventuallyEq (l.mono fun _ h => h.2))
  have k : ContDiffAt ℝ ∞ (fun x => M (x,x)) 0 := c.comp (f:=fun x => (x,x)) _
    (contDiffAt_id.prodMk contDiffAt_id)
  have h := k.hasStrictFDerivAt (d.comp (f:=fun x => (x,x)) 0 (i.prodMk i)) (by simp)
  have y := l.self_of_nhds.1
  refine (h.map_nhds_eq_of_surj ?_).trans (congrArg 𝓝 y)
  apply LinearMap.range_eq_top.mpr
  intro v
  let w := (2:ℝ)⁻¹ • v
  refine ⟨w,?_⟩
  have e : L (w,0) = w := DFunLike.congr_fun a w
  have f : L (0,w) = w := DFunLike.congr_fun b w
  change L (w,w) = v
  rw [show (w,w) = (w,(0:E)) + (0,w) by simp, map_add,e,f,← two_smul ℝ]
  exact smul_inv_smul₀ (by norm_num) _

end Balanced
end
end LiYau
