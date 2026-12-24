/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.WeightedCoordinates
public import LeanPool.LiYau.Vector.BracketSpan

/-! # Global Hörmander rank from the condition at the origin -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ : Type*} [Fintype κ]
variable {H X ι : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (κ → ℝ) H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {ψ : X ≃ₜ (κ → ℝ)}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  {ν : Measure (κ → ℝ)} [ν.IsAddHaarMeasure] [LocallyCompactSpace X] [SecondCountableTopology X]



variable {σ : κ → ℕ}

omit [Fintype κ] [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [IsManifold I ∞ X] in
theorem coordinate_tendsto (j : ∀ i, 0 < σ i) (x : X) :
    Tendsto (fun a => coordinateDilation ψ σ a x) (𝓝[>] 0) (𝓝 (ψ.symm 0)) := by
  apply (ψ.symm.continuous.tendsto 0).comp
  apply tendsto_pi_nhds.mpr
  intro i
  have b : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [zero_pow (j i).ne',zero_mul,Pi.zero_apply] using (b.pow (σ i)).mul_const (ψ x i)

omit [Fintype ι] [LocallyCompactSpace X] [SecondCountableTopology X]
    [ν.IsAddHaarMeasure] [BorelSpace X] in
theorem DegreeOne.global_rank (d : DegreeOne V ψ (anisotropic σ))
    (c : VolumeCoordinates I μ ν ψ) (j : ∀ i, 0 < σ i)
    (r : BracketRank V (ψ.symm 0)) (x : X) : BracketRank V x := by
  have b := (coordinate_tendsto (ψ:=ψ) j x).eventually (r.open_at c.forward c.inverse)
  obtain ⟨a,k,p⟩ := (b.and self_mem_nhdsWithin).exists
  have u : 0 < a := p
  let L := anisotropic σ a u
  let F := linearChange ψ L
  have g : Scales V F a := c.scales (d a u)
  have f : ContMDiff I I ∞ F.symm := c.inverse.comp (L.symm.contDiff.contMDiff.comp c.forward)
  have m : BracketRank V (F x) := k
  have h := m.transfer (g.inverse u f) (inv_pos.mpr u) g.smooth
  rwa [F.symm_apply_apply] at h

omit [Fintype ι] [LocallyCompactSpace X] [SecondCountableTopology X]
    [ν.IsAddHaarMeasure] [BorelSpace X] in
theorem DegreeOne.global_span (d : DegreeOne V ψ (anisotropic σ))
    (c : VolumeCoordinates I μ ν ψ) (j : ∀ i, 0 < σ i)
    (r : Submodule.span ℝ (range (fun w : Word ι => (w.eval V).val (ψ.symm 0))) = ⊤)
    (x : X) : Submodule.span ℝ (range (fun w : Word ι => (w.eval V).val x)) = ⊤ :=
  bracketRank_iff.mp (d.global_rank c j (bracketRank_iff.mpr r) x)

end
end LiYau.VectorForm
