/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Divergence

/-! # Linearity of the divergence operator -/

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

local notation "Y" => VectorForm.horizontal

theorem field_add (v : Field I X) (c : CMDiff ∞ f) (d : CMDiff ∞ g) :
    Y v (f+g) = Y v f + Y v g :=
  funext (component_add (fun _ : Unit => v) c d (some ()))

theorem field_scale (v : Field I X) (r : ℝ) (c : CMDiff ∞ f) :
    Y v (r • f) = r • Y v f :=
  funext (component_smul (fun _ : Unit => v) c r (some ()))

variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
variable (A)
include s
local notation "ι" => Fin (Module.finrank ℝ E)
theorem op_add (c : CMDiff ∞ f) (d : CMDiff ∞ g) :
    A.operator s (f+g) = A.operator s f + A.operator s g := by
  funext x
  obtain ⟨V,W,B,r⟩ := A.op_mixed s x
  rw [Pi.add_apply,r _ (c.add d),r _ c,r _ d,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [field_add _ c d,field_add _ (VectorForm.smooth _ c) (VectorForm.smooth _ d),
    Pi.add_apply,Pi.add_apply]
  ring

theorem op_scale (r : ℝ) (c : CMDiff ∞ f) :
    A.operator s (r • f) = r • A.operator s f := by
  funext x
  obtain ⟨V,W,B,t⟩ := A.op_mixed s x
  rw [Pi.smul_apply,t _ (show CMDiff ∞ (r • f) from contMDiff_const.mul c),t _ c,
    smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [field_scale _ r c,field_scale _ r (VectorForm.smooth _ c),
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

end DiffusionSymbol
end
end LiYau
