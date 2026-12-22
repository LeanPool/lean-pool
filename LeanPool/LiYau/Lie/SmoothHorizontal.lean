/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.ChartDerivative
public import LeanPool.LiYau.Smooth.Parameter

/-! # Horizontal differentiation preserves joint smoothness in parameters -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable [I.Boundaryless]
namespace Horizontal

theorem smooth_family {J Y : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [TopologicalSpace Y] {P : ModelWithCorners ℝ J Y} {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace Y Z] [IsManifold P ∞ Z] {F : Z → X → ℝ} {z : Z}
    (v : GroupLieAlgebra I X)
    (c : ContMDiffAt (P.prod I) 𝓘(ℝ, ℝ) ∞ F.uncurry (z, x))
    (s : ∀ᶠ t in 𝓝 z, CMDiff ∞ (F t)) :
    ContMDiffAt (P.prod I) 𝓘(ℝ,ℝ) ∞ (fun q => horizontal v (F q.1) q.2) (z,x) := by
  let e := extChartAt I (1:X)
  have l : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm (e 1) :=
    (contMDiffOn_extChartAt_symm (1:X)).contMDiffAt (extChartAt_target_mem_nhds _)
  let G := fun (w : E) (q : Z × X) => F q.1 (q.2 * e.symm w)
  have g : ContMDiffAt (𝓘(ℝ,E).prod (P.prod I)) 𝓘(ℝ,ℝ) ∞ G.uncurry (e 1,z,x) := by
    have h : ContMDiffAt (P.prod I) 𝓘(ℝ,ℝ) ∞ F.uncurry (z,x*e.symm (e 1)) := by
      rwa [e.left_inv (mem_extChartAt_source _),mul_one]
    apply h.comp (f := fun q : E × Z × X => (q.2.1, q.2.2 * e.symm q.1)) (e 1, z, x)
    exact (contMDiffAt_fst.comp _ contMDiffAt_snd).prodMk
      ((contMDiffAt_snd.comp _ contMDiffAt_snd).mul
        (l.comp (f := Prod.fst) (e 1, z, x) contMDiffAt_fst))
  have t := ((smooth_partial g).comp (z,x)
    (contMDiffAt_const.prodMk contMDiffAt_id)).clm_apply (contMDiffAt_const
      (c:=mvfderiv I e 1 v))
  apply t.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually s] with q h
  exact chart v h q.2

theorem smooth (v : GroupLieAlgebra I X) (c : CMDiff ∞ f) : CMDiff ∞ (horizontal v f) :=
  fun x => (smooth_family (P:=I) (F:=fun _ : X => f) (z:=x) (x:=x) v
    ((c x).comp _ contMDiffAt_snd) (Eventually.of_forall fun _ => c)).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)

end Horizontal
end
end LiYau
