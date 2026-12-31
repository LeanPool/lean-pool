/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.LinearChart
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Recovering the dilation differential from the scalar field identity -/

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
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
variable [ν.IsAddHaarMeasure] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {ψ : X ≃ₜ E}

omit [BorelSpace X] [BorelSpace E] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [SecondCountableTopology X]
    [IsManifold I ∞ X] [ν.IsAddHaarMeasure] in
theorem VolumeCoordinates.separate (h : VolumeCoordinates I μ ν ψ)
    {v w : TangentSpace I x} (b : ∀ f : X → ℝ, CMDiff ∞ f →
      mvfderiv I f x v = mvfderiv I f x w) : v = w := by
  let L : TangentSpace I x →L[ℝ] E := mfderiv I 𝓘(ℝ,E) ψ x
  have E' : L v = L w := by
    by_contra r
    obtain ⟨l,_,j⟩ := exists_dual_vector ℝ (L v - L w) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr r))
    have c : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ l := l.contDiff.contMDiff
    have e := b _ (c.comp h.forward)
    have d := (h.forward x).mdifferentiableAt (by simp)
    have g := (c (ψ x)).mdifferentiableAt (by simp)
    rw [mvfderiv_comp_apply _ g d,mvfderiv_comp_apply _ g d,
      mvfderiv_eq_fderiv,l.hasFDerivAt.fderiv] at e
    rw [map_sub,show l (L v) = l (L w) from e,sub_self] at j
    exact (norm_ne_zero_iff.mpr (sub_ne_zero.mpr r)) j.symm
  have left (u : TangentSpace I x) : mfderiv 𝓘(ℝ,E) I ψ.symm (ψ x) (L u) = u := by
    have k := mfderiv_comp_apply x ((h.inverse _).mdifferentiableAt (by simp))
      ((h.forward _).mdifferentiableAt (by simp)) u
    refine k.symm.trans ?_
    rw [show ψ.symm ∘ ψ = id by ext; simp,mfderiv_id]
    rfl
  exact (left v).symm.trans ((congrArg _ E').trans (left w))

omit [BorelSpace X] [BorelSpace E] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [SecondCountableTopology X]
    [ν.IsAddHaarMeasure] [Fintype ι] in
theorem VolumeCoordinates.scales (h : VolumeCoordinates I μ ν ψ)
    {L : E ≃L[ℝ] E} {a : ℝ} (b : ∀ i, ∀ f : X → ℝ, CMDiff ∞ f → ∀ x,
      horizontal (V i) (f ∘ linearChange ψ L) x =
        a * horizontal (V i) f (linearChange ψ L x)) : Scales V (linearChange ψ L) a := by
  have c : ContMDiff I I ∞ (linearChange ψ L) :=
    h.inverse.comp (L.contDiff.contMDiff.comp h.forward)
  refine ⟨c,fun i x => h.separate ?_⟩
  intro f g
  have z := b i _ g x
  unfold horizontal at z
  rw [mvfderiv_comp_apply _ ((g _).mdifferentiableAt (by simp))
    ((c _).mdifferentiableAt (by simp))] at z
  rw [map_smul,smul_eq_mul]
  exact z

end VectorForm
end
end LiYau
