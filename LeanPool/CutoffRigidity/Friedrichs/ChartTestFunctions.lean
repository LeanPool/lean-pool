/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool from DiffChart5.

module

public import LeanPool.CutoffRigidity.Friedrichs.DiffusionTestFunctions
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Smooth chart tests extended by zero to the manifold -/

@[expose] public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace CutoffRigidity.Riemann.Diff

variable (F : Type) [NormedAddCommGroup F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] (center : M)

open Classical in
/-- Pull a scalar function back through a chart, extending by zero off its source. -/
noncomputable def chartExtend (test : F → ℝ) : M → ℝ :=
  fun x ↦ if x ∈ (chartAt F center).source then test (chartAt F center x) else 0

theorem chartExtend_apply {test : F → ℝ} {x : M} (hx : x ∈ (chartAt F center).source) :
    chartExtend F center test x = test (chartAt F center x) := ite_eq_left hx

theorem chartExtend_eq_zero {test : F → ℝ} {x : M} (hx : x ∉ (chartAt F center).source) :
    chartExtend F center test x = 0 := ite_eq_right hx

theorem chartExtend_symm {test : F → ℝ} {z : F} (hz : z ∈ (chartAt F center).target) :
    chartExtend F center test ((chartAt F center).symm z) = test z := by
  rw [chartExtend_apply F center ((chartAt F center).map_target hz),
    (chartAt F center).right_inv hz]

variable [InnerProductSpace ℝ F]

theorem gradient_chartExtend [CompleteSpace F] {test : F → ℝ} {z : F}
    (hz : z ∈ (chartAt F center).target) :
    gradient (chartExtend F center test ∘ (chartAt F center).symm) z = gradient test z := by
  have heq : chartExtend F center test ∘ (chartAt F center).symm =ᶠ[𝓝 z] test := by
    filter_upwards [(chartAt F center).open_target.mem_nhds hz] with w hw
    exact chartExtend_symm F center hw
  unfold gradient
  rw [heq.fderiv_eq]

variable [IsManifold 𝓘(ℝ, F) ∞ M]

/-- A smooth test supported on a compact part of the chart target extends to a manifold test
whose support stays inside the chart source. -/
theorem chartExtend_mem {test : F → ℝ} (hsmooth : ContDiff ℝ ∞ test)
    (hcompact : HasCompactSupport test) (hsupport : tsupport test ⊆ (chartAt F center).target) :
    chartExtend F center test ∈ testSub F M ∧
      tsupport (chartExtend F center test) ⊆ (chartAt F center).source := by
  let chart := chartAt F center
  let carrier := chart.symm '' tsupport test
  have hcarrier : IsCompact carrier :=
    hcompact.image_of_continuousOn (chart.continuousOn_symm.mono hsupport)
  have hsubset : carrier ⊆ chart.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact chart.map_target (hsupport hz)
  have hzero : ∀ x, x ∉ carrier → chartExtend F center test x = 0 := by
    intro x hx
    by_cases hsource : x ∈ chart.source
    · rw [chartExtend_apply F center hsource]
      by_contra hne
      exact hx ⟨chart x, subset_tsupport test hne, chart.left_inv hsource⟩
    · exact chartExtend_eq_zero F center hsource
  refine ⟨⟨?_, HasCompactSupport.intro hcarrier hzero⟩, ?_⟩
  · intro x
    by_cases hsource : x ∈ chart.source
    · have hchart : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (extChartAt 𝓘(ℝ, F) center) x :=
        contMDiffAt_extChartAt' (by simpa using hsource)
      refine (hsmooth.contMDiff.contMDiffAt.comp x hchart).congr_of_eventuallyEq ?_
      filter_upwards [chart.open_source.mem_nhds hsource] with y hy
      rw [chartExtend_apply F center hy]
      rfl
    · have hconst : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (fun _ : M ↦ (0 : ℝ)) x :=
        contMDiffAt_const
      refine hconst.congr_of_eventuallyEq ?_
      filter_upwards [hcarrier.isClosed.isOpen_compl.mem_nhds (fun hx ↦ hsource (hsubset hx))]
        with y hy
      exact hzero y hy
  · refine (closure_minimal ?_ hcarrier.isClosed).trans hsubset
    intro x hx
    by_contra hout
    exact hx (hzero x hout)

/-- A smooth, compactly supported function on a chart target as an element of the test core. -/
noncomputable def chartTestFn {test : F → ℝ} (hsmooth : ContDiff ℝ ∞ test)
    (hcompact : HasCompactSupport test) (hsupport : tsupport test ⊆ (chartAt F center).target) :
    testSub F M :=
  ⟨chartExtend F center test, (chartExtend_mem F center hsmooth hcompact hsupport).1⟩

theorem coe_chartTestFn {test : F → ℝ} (hsmooth : ContDiff ℝ ∞ test)
    (hcompact : HasCompactSupport test) (hsupport : tsupport test ⊆ (chartAt F center).target) :
    (chartTestFn F center hsmooth hcompact hsupport : M → ℝ) = chartExtend F center test := rfl

end CutoffRigidity.Riemann.Diff
