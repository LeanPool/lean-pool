/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.Metric

/-! # Invariance of energy measures under replacement of the compatible metric -/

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


include J in
theorem rebase :
    let : MetricSpace X := w.metric H d i
    E.IsDirichlet := by
  obtain ⟨a,b,c,e,f,g,h,k,l⟩ := J
  intro
  exact ⟨a,b,c,e,f,g,h,k,l⟩

variable [CompleteSpace G] [ν.Regular]

theorem rebase_measure (f : E.coreSpace) :
    let m := J.coreMeasure f
    let j := w.rebase H d i J
    let : MetricSpace X := w.metric H d i
    j.coreMeasure f = m := by
  have t := J.coreMeasure_test f
  have reg : (J.coreMeasure f).Regular := inferInstance
  intro m j M
  have : m.Regular := reg
  have : (j.coreMeasure f).Regular := j.coreMeasure_regular _
  apply j.core_ext
  intro g
  exact (j.coreMeasure_test f g).trans (t g).symm

theorem rebase_dominant (e : J.EnergyDominant) :
    let j := w.rebase H d i J
    let : MetricSpace X := w.metric H d i
    j.EnergyDominant := by
  have l := w.rebase_measure H d i J
  intro j M f
  exact (show j.coreMeasure f = _ from l f).symm ▸ e f

end Weight
end
end LiYau
