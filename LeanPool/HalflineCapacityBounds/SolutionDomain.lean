/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

import LeanPool.HalflineCapacityBounds.PhysicalResourceDomainConverse
import LeanPool.HalflineCapacityBounds.SourceH10Identification

/-! Solution Domain for the accepted finite-energy statements. -/

@[expose] public section
noncomputable section
namespace C112PhysicalDomain

open MeasureTheory Set FourierTransform
open scoped ContDiff ENNReal

/-- Lebesgue measure restricted to the open positive half-line. -/
def halfline : Measure ℝ := volume.restrict (Ioi 0)

/-- Complex L² for the restricted positive half-line measure. -/
abbrev HalfL2 := Lp ℂ 2 halfline
/-- The ambient L² triple for a function, its coordinate multiple, and its derivative. -/
abbrev GraphPoint := HalfL2 × HalfL2 × HalfL2

/-- The closure in three copies of L² of the compact interior C¹ triples (f, u f, f'). -/
def weightedGraph : Set GraphPoint :=
  closure {g | ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
    ∃ f : ℝ → ℂ, Differentiable ℝ f ∧ Continuous (deriv f) ∧
      (∀ x, x ∉ Ioo a b → f x = 0) ∧
      (∀ᵐ x ∂halfline, g.1 x = f x) ∧
      (∀ᵐ x ∂halfline, g.2.1 x = x • f x) ∧
      (∀ᵐ x ∂halfline, g.2.2 x = deriv f x)}

/-- H¹₀ represented by the L² closure of actual compactly supported smooth
state/derivative pairs with support inside the open positive half-line. -/
def sobolevGraph : Set (HalfL2 × HalfL2) :=
  closure {p | ∃ f : ℝ → ℂ,
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioi (0 : ℝ) ∧
    (∀ᵐ x ∂halfline, p.1 x = f x) ∧
    (∀ᵐ x ∂halfline, p.2 x = deriv f x)}

/-- The full-line L² element represented by zero extension of the momentum state. -/
def zeroExtendLp (F : HalfL2) : Lp ℂ 2 (volume : Measure ℝ) := by
  let z : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun x => F x)
  have hz : MemLp z 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr (Lp.memLp F)
  exact hz.toLp z

/-- Dimensionless position wavefunction, with the unitary normalization in q. -/
def positionWavefunction (F : HalfL2) (q : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    (𝓕⁻ (zeroExtendLp F) : Lp ℂ 2 (volume : Measure ℝ)) (q / (2 * Real.pi))

/-- The extended nonnegative second moment of a complex wavefunction for the given measure. -/
def secondMoment (μ : Measure ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (x ^ 2 * ‖f x‖ ^ 2) ∂μ

/-- C112 v0.6, §2.2, Eqs. (7)–(8). The closed weighted graph has exactly
the states with finite physical E and Q. Its derivative belongs to the
smooth H¹₀ graph, and the physical position moment equals its squared L² norm. -/
theorem physical_form_domain (F : HalfL2) :
    ((∃ g : GraphPoint, g ∈ weightedGraph ∧ g.1 = F) ↔
      secondMoment halfline F ≠ ⊤ ∧ secondMoment volume (positionWavefunction F) ≠ ⊤) ∧
    (∀ W D : HalfL2, (F, W, D) ∈ weightedGraph ↔
      (F, D) ∈ sobolevGraph ∧ (∀ᵐ u ∂halfline, W u = u • F u)) ∧
    (∀ W D : HalfL2, (F, W, D) ∈ weightedGraph →
      Integrable (fun q : ℝ => q ^ 2 * ‖positionWavefunction F q‖ ^ 2) volume ∧
      (∫ q : ℝ, q ^ 2 * ‖positionWavefunction F q‖ ^ 2) = ∫ u, ‖D u‖ ^ 2 ∂halfline) := by
  refine ⟨CXS6105f.DirichletCore.physical_resource_domain_iff F, ?_, ?_⟩
  · intro W D
    have graph := CXS6105f.DirichletCore.dirichletGraph_iff_H10Graph_weighted (F, W, D)
    rw [CXS6105f.DirichletCore.H10Graph_eq_literal_smooth_closure] at graph
    exact graph
  · intro W D hg
    exact CXS6105f.DirichletCore.graph_inverseFourier_position (g := (F, W, D)) hg

end C112PhysicalDomain
end
end
