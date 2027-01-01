/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Probability
public import LeanPool.LiYau.Lie.Core

/-! # Uniform density by compactly supported smooth convolution -/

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
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Horizontal
variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [μ.IsHaarMeasure]
open scoped Pointwise

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] in
theorem shift_small (c : Continuous f) (k : HasCompactSupport f) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ z in 𝓝 (1:X), ∀ x, |f (z⁻¹*x) - f x| < ε := by
  let O : Set (X × X) := {a | |f (a.1 * a.2) - f a.2| < ε}
  have o : IsOpen O := isOpen_lt ((c.comp (continuous_fst.mul continuous_snd)).sub
    (c.comp continuous_snd)).abs continuous_const
  obtain ⟨U,W,u,_,j,t,s⟩ := generalized_tube_lemma (isCompact_singleton (x:=(1:X)))
    k.isCompact o (by rintro ⟨z,x⟩ ⟨rfl : z = 1,_⟩; simpa [O] using p)
  have h := u.mem_nhds (singleton_subset_iff.mp j)
  filter_upwards [h,(continuous_inv.continuousAt (x:=(1:X))).eventually
    (show ∀ᶠ z in 𝓝 (1:X)⁻¹, z ∈ U by simpa using h)] with z hz hy x
  by_cases a : x ∈ tsupport f
  · exact s (show (z⁻¹,x) ∈ U ×ˢ W from ⟨hy,t a⟩)
  by_cases b : z⁻¹*x ∈ tsupport f
  · have r := s (show (z,z⁻¹*x) ∈ U ×ˢ W from ⟨hz,t b⟩)
    simpa [O,abs_sub_comm] using r
  simpa [image_eq_zero_of_notMem_tsupport a,image_eq_zero_of_notMem_tsupport b] using p

theorem uniform (μ : Measure X) [μ.IsHaarMeasure]
    (V : ι → GroupLieAlgebra I X) (c : Continuous f) (k : HasCompactSupport f)
    {ε : ℝ} (p : 0 < ε) :
    ∃ a : Space μ V, ∃ g : X → ℝ, CMDiff ∞ g ∧ HasCompactSupport g ∧
      ⇑((form μ V).j a) =ᵐ[μ] g ∧ ∀ x, |g x - f x| < ε := by
  obtain ⟨ν,C,h,l,s,t,r⟩ := smooth_probability μ I
    (show {z : X | ∀ x, |f (z⁻¹*x) - f x| < ε/2} ∈ 𝓝 (1:X) from
      shift_small c k (half_pos p))
  let g := fun x => ∫ z, f (z⁻¹*x) ∂ν
  have b : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (l.mul k.isCompact)
    intro x hx
    by_contra j
    apply hx
    apply integral_eq_zero_of_ae
    filter_upwards [t] with z hz
    exact image_eq_zero_of_notMem_tsupport fun i => j ⟨z,hz,_,i,mul_inv_cancel_left z x⟩
  obtain ⟨a,e⟩ := smooth_mem μ V (r f c) b
  refine ⟨a,g,r f c,b,e none,fun x => ?_⟩
  have i : Integrable (fun z => f (z⁻¹*x)) ν := by
    rw [← Measure.restrict_eq_self_of_ae_mem t]
    exact (c.comp (continuous_inv.mul continuous_const)).continuousOn.integrableOn_compact l
  have y := norm_integral_le_of_norm_le_const (μ:=ν) (f:=fun z => f (z⁻¹*x) - f x)
    (C:=ε/2) (t.mono fun z hz => (s hz x).le)
  rw [integral_sub i (integrable_const _),integral_const,probReal_univ,one_smul,
    mul_one,Real.norm_eq_abs] at y
  exact y.trans_lt (half_lt_self p)

end Horizontal
end
end LiYau
