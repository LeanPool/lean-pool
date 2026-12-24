/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Frame

/-! # A mixed representation of the symbol by two smooth families on a chart -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
open VectorField
local notation "J" => 𝓘(ℝ,E)
local notation "ι" => Fin (Module.finrank ℝ E)

/-- No positivity away from the zero section is needed. The two families can differ. -/
theorem mixed (x : X) :
    ∃ V W : ι → Field I X, ∀ᶠ y in 𝓝 x, ∀ f g : X → ℝ,
      A.pair f g y = ∑ i, VectorForm.horizontal (V i) f y * VectorForm.horizontal (W i) g y := by
  let B := Module.finBasis ℝ E
  let e := extChartAt I x
  choose W w using fun i => chart_field I x (B i)
  choose q c d using fun i => chart_probe I x (B.coord i).toContinuousLinearMap
  refine ⟨fun i => A.grad (c i),W,?_⟩
  filter_upwards [eventually_all.mpr w,eventually_all.mpr d,
    (isOpen_extChartAt_source (I:=I) x).eventually_mem (mem_extChartAt_source x)]
    with y hw hd hy f g
  let v := A.map y (mvfderiv I f y)
  let L := mfderiv I J e y
  have t : ∑ i, B.coord i (L v) • (W i).val y = v := by
    apply (isInvertible_mfderiv_extChartAt hy).injective
    rw [map_sum]
    simp_rw [map_smul,hw]
    exact B.sum_repr _
  change mvfderiv I g y v = _
  rw [← t,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul]
  change _ = A.pair (q i) f y * _
  rw [A.pair_comm]
  exact congrArg (· * mvfderiv I g y ((W i).val y)) (hd i v).symm

end DiffusionSymbol
end
end LiYau
