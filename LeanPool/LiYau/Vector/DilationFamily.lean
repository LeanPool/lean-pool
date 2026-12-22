/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.DilationAdjoint
public import LeanPool.LiYau.Vector.DilationCylinder

/-! # Inverse dilations and automatic vanishing of the negative divergence -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {t s R : ℝ} {u w : ℝ → X → ℝ} {A : ι → X → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
variable {D T : Set (ℝ × X)} {m : ℝ}
variable {K : Set X} {r b C h θ : ℝ}
variable {φ ψ : X → X} {a δ M : ℝ}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {ρ : X → ℝ}

variable {o : X}

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
    [SecondCountableTopology X] [Fintype ι] in
theorem Scales.inverse {F : X ≃ₜ X} (d : Scales V F a) (p : 0 < a)
    (s : ContMDiff I I ∞ F.symm) : Scales V F.symm a⁻¹ := by
  refine ⟨s,?_⟩
  intro i x
  obtain ⟨z,rfl⟩ := F.surjective x
  have k := mfderiv_comp_apply z ((s (F z)).mdifferentiableAt (by simp))
    ((d.smooth z).mdifferentiableAt (by simp)) ((V i).val z)
  have e : mfderiv I I F.symm (F z) (a • (V i).val (F z)) = (V i).val (F.symm (F z)) := by
    rw [← d.push]
    refine k.symm.trans ?_
    rw [show F.symm ∘ F = id by ext; simp,mfderiv_id,F.symm_apply_apply]
    rfl
  rw [← e,map_smul,inv_smul_smul₀ p.ne']

/-- The family of smooth inverse dilations with fixed center and constant Jacobian. -/
def Dilations (μ : Measure X) (V : ι → Field I X) (o : X) :=
  ∀ a : ℝ, 0 < a → ∃ F : X ≃ₜ X, Scales V F a ∧ ContMDiff I I ∞ F.symm ∧
    F o = o ∧ ConstantJacobian μ F

omit [Fintype ι] [BorelSpace X] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [SecondCountableTopology X]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] in
theorem Dilations.expands (d : Dilations μ V o) : Expands V o := by
  intro a p
  obtain ⟨F,h,s,j,_⟩ := d a p
  exact ⟨F,F.symm,h,h.inverse p s,F.symm_apply_eq.mpr j.symm,F.apply_symm_apply⟩

theorem Dilations.vanish (d : Dilations μ V o) (e : SubunitDistance V)
    (i : ι) (c : CMDiff ∞ ρ) (h : Adjoint μ (V i) ρ) : ρ = 0 := by
  ext x
  choose! F l s j q using d
  have a : Tendsto (fun r => F r x) (𝓝[>] (0:ℝ)) (𝓝 o) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have b : Tendsto (fun r : ℝ => r * dist x o) (𝓝[>] 0) (𝓝 0) :=
      by simpa using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (dist x o)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
      (Eventually.of_forall fun _ => dist_nonneg)
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa only [j r hr] using (l r hr).dist_le hr e x o
  have u : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have b := u.mul ((c.continuous.tendsto _).comp a)
  rw [zero_mul] at b
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds b
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (l r hr).adjoint (q r hr) (s r hr) i c h x

end VectorForm
end
end LiYau
