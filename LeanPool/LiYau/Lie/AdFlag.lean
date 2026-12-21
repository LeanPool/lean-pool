/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Growth.Flag
public import LeanPool.LiYau.Lie.AdBound

/-! # Canonical bounded-quotient filtration for groups of polynomial growth -/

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
namespace Horizontal
variable [I.Boundaryless] [FiniteDimensional ℝ E]
open FormData.IsDirichlet
local notation "T" => tangentSpaceCastModel I (1:X)

open Growth

/-- The descending flag of the adjoint representation. -/
def adFlag (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X]
    [ChartedSpace H X] [Group X] [LieGroup I ∞ X] :=
  flag (adjointHom I X)

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem adFlag_bound {n : ℕ} {w : E} (h : w ∈ adFlag I X (n + 1)) :
    ∃ C : ℝ, ∀ x : X, ‖(adFlag I X n).mkQ (Ad I x w)‖ ≤ C :=
  flag_bound (adjointHom I X) n h

variable [MeasurableSpace X] [BorelSpace X]
  [IsTopologicalGroup X] [LocallyCompactSpace X] [SecondCountableTopology X]


theorem Hormander.polynomial_flag [PreconnectedSpace X] (h : Hormander V) (μ : Measure X)
    [μ.IsHaarMeasure] :
    let : MetricSpace X := h.generates.metric
    PolynomialGrowth μ 1 → adFlag I X (Module.finrank ℝ E) = ⊤ := by
  have a := h.generates.control
  have z := h.polynomial_ad μ
  intro _ p
  have b : ControlDistance V := a
  let : IsIsometricSMul X X := b.isometric
  obtain ⟨_,_,_,hd,k⟩ := z p
  exact flag_top (adjointHom I X) hd k

end Horizontal
end
end LiYau
