/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.UnitFlow
public import LeanPool.LiYau.Lie.Subunit
public import LeanPool.LiYau.Lie.Intrinsic

/-! # Duality between subunit travel time and smooth horizontal tests -/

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
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}
variable [I.Boundaryless] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [SecondCountableTopology X] [IsTopologicalGroup X]

theorem ControlDistance.metric (h : ControlDistance V) : HorizontalMetric V := by
  let : IsIsometricSMul X X := h.isometric
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  intro x y
  constructor
  · rintro _ ⟨f,c,b,rfl⟩
    have i := (h.lipschitz c b).dist_le_mul x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at i
    exact (le_abs_self _).trans i
  intro r j
  by_contra! m
  obtain ⟨s,p,q⟩ := exists_between m
  let f := fun w : X => dist w y
  have a : Continuous f := continuous_id.dist continuous_const
  have i : Continuous (fun z : X => f (z⁻¹*x) - f (z⁻¹*y)) :=
    (a.comp (continuous_inv.mul continuous_const)).sub
      (a.comp (continuous_inv.mul continuous_const))
  have k : {z : X | s < f (z⁻¹*x) - f (z⁻¹*y)} ∈ 𝓝 (1:X) :=
    i.continuousAt.preimage_mem_nhds (lt_mem_nhds (by simpa [f] using q))
  obtain ⟨ν,C,n,l,c,t,u⟩ := smooth_probability Measure.haar I k
  let g := fun w => ∫ z, f (z⁻¹*w) ∂ν
  have A (w : X) : Integrable (fun z => f (z⁻¹*w)) ν := by
    rw [← Measure.restrict_eq_self_of_ae_mem t]
    exact (a.comp (continuous_inv.mul continuous_const)).continuousOn.integrableOn_compact l
  have H : ContMDiff I 𝓘(ℝ,ℝ) ∞ g := u _ a
  have b : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [NNReal.coe_one,one_mul,dist_eq_norm]
    unfold g
    rw [← integral_sub (A z) (A w)]
    have e : ∀ᵐ v ∂ν, ‖f (v⁻¹*z) - f (v⁻¹*w)‖ ≤ dist z w :=
      Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs,← dist_mul_left v⁻¹ z w]
        exact abs_dist_sub_le _ _ _
    simpa using norm_integral_le_of_norm_le_const e
  have y' : g x - g y ≤ r := j ⟨g,H,h.unit H b,rfl⟩
  apply p.not_ge
  refine le_trans ?_ y'
  unfold g
  rw [← integral_sub (A x) (A y)]
  simpa using integral_mono_ae (integrable_const s) ((A x).sub (A y))
    (t.mono fun z hz => (show s < f (z⁻¹*x) - f (z⁻¹*y) from c hz).le)

end Horizontal
end
end LiYau
