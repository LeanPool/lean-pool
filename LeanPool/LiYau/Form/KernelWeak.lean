/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.OrbitConverse
public import LeanPool.LiYau.Form.PositiveLY

/-! # Each kernel row is a positive weak solution on a strip -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ]
  [μ.IsOpenPosMeasure] {A Λ δ T : ℝ}

namespace Kernel
variable (K : h.Kernel p)
include K
section
omit [SecondCountableTopology X] [μ.IsOpenPosMeasure] [SigmaFinite μ] [μ.Regular]
  [LocallyCompactSpace X]

theorem row_cont (x : X) :
    ContinuousOn (fun q : ℝ × X => p q.1 x q.2) (Ioo 0 T ×ˢ univ) := by
  simpa using! (K.point_joint 0).comp
    (show ContinuousOn (fun q : ℝ × X => (q.1,x,q.2)) (Ioo 0 T ×ˢ univ) from
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn)
    (fun _ i => ⟨i.1.1,trivial⟩)

theorem row_orbit (x : X) :
    h.Orbit (Ioo 0 T) (fun t => p t x) (fun t => K.row t x) := by
  refine ⟨?_,Eventually.of_forall fun t i => K.row_ae i.1 x,?_⟩
  · intro t i
    simpa using (K.rowD_joint 0 (continuousAt_id (x:=t))
      (continuousAt_const (y:=x)) i.1).continuousWithinAt (s:=Ioo 0 T)
  intro s i t j l
  rcases l.eq_or_lt with rfl|q
  · simp [h.heat_zero]
  rw [K.heat_row i.1 (sub_pos.mpr q),add_sub_cancel]

end

omit [LocallyCompactSpace X] [μ.Regular] [SigmaFinite μ] [μ.IsOpenPosMeasure] in
theorem row_weak (x : X) (q : 0 < T) : D.PositiveWeak T (fun t => p t x) := by
  classical
  refine ⟨(K.row_orbit x).weak isOpen_Ioo (nonempty_Ioo.mpr q) ?_,
    Eventually.of_forall fun z hz => K.pos _ hz.1.1 x z.2⟩
  convert (K.row_cont (T:=T) x).measurable_piecewise (g:=fun _ => 0)
    continuousOn_const (measurableSet_Ioo.prod MeasurableSet.univ) using 1
  ext z
  simp [indicator,piecewise]

end Kernel
end
end LiYau.FormData.IsDirichlet
