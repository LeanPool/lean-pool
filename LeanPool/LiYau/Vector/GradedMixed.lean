/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedModel

/-! # Commuting time and parameter derivatives in the flow -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
namespace Graded
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem mixed {G : ℝ × E → F} (c : ContDiff ℝ ∞ G) (x h : E) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (fun y => G (s,y)) x h)
      (fderiv ℝ (fun y => deriv (fun s => G (s,y)) t) x h) t := by
  have b := (c.fderiv_right (m:=1) (by simp)).differentiable one_ne_zero
  have a (s : ℝ) (y : E) := (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have d (s : ℝ) := (hasFDerivAt_const (𝕜:=ℝ) s x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
  have p := ((b (t,x)).hasFDerivAt.comp_hasDerivAt (f:=fun s => (s,x)) t (a t x)).clm_apply
    (hasDerivAt_const t ((0:ℝ),h))
  have q := ((b (t,x)).hasFDerivAt.comp (f:=fun y => (t,y)) x (d t)).clm_apply
    (hasFDerivAt_const (𝕜:=ℝ) ((1:ℝ),(0:E)) x)
  have g := c.differentiable (by simp)
  have e : (fun y => deriv (fun s => G (s,y)) t) = fun y => fderiv ℝ G (t,y) (1,0) :=
    funext fun y => ((g _).hasFDerivAt.comp_hasDerivAt t (a t y)).deriv
  rw [e]
  erw [q.fderiv]
  change HasDerivAt _ (fderiv ℝ G (t,x) 0 + fderiv ℝ (fderiv ℝ G) (t,x) (0,h) (1,0)) t
  rw [map_zero,zero_add,(c.contDiffAt (x:=(t,x))).isSymmSndFDerivAt (by simp) (0,h) (1,0)]
  simp only [map_zero,add_zero] at p
  apply p.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro s
  exact DFunLike.congr_fun (((g _).hasFDerivAt.comp (f:=fun y => (s,y)) x (d s)).fderiv) h

end Graded

end
end LiYau.VectorForm
