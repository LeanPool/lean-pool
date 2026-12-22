/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.Intrinsic

/-! # Heat kernels are unchanged by switching to the compatible intrinsic metric -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)
variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] [SigmaFinite μ] (d : H.EnergyDominant)
open FormData.IsDirichlet

variable (i : H.Intrinsic d)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ν : Measure X} {E : FormData ν G} (J : E.IsDirichlet)


variable [CompleteSpace G]
theorem rebase_heat (t : ℝ) (v : Lp ℝ 2 ν) :
    let a := J.heat t v
    let j := w.rebase H d i J
    let : MetricSpace X := w.metric H d i
    j.heat t v = a := by
  intro a j M
  rfl

theorem rebase_kernel {p : ℝ → X → X → ℝ} (K : J.Kernel p) :
    let j := w.rebase H d i J
    let : MetricSpace X := w.metric H d i
    j.Kernel p := by
  obtain ⟨a,b,c,e,f⟩ := K
  intro j M
  exact ⟨a,b,c,e,f⟩

end Weight
end
end LiYau
