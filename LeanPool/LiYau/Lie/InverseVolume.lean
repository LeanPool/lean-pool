/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.WeightInverse
public import LeanPool.LiYau.Weight.Volume

/-! # Haar comparison for coordinates of the second kind -/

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


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "U" => adLayer V
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Weighted
variable {W : Weights (adLayer V)}
local notation "Op" => E →L[ℝ] E
variable {F G : ℝ → E → X} {J M K L : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}
variable {P : E → X} {Q : X → E}
local notation "φ" => extChartAt I (1:X)
variable {ρ : ℝ} {N : Set X}
open scoped Pointwise
open FormData.IsDirichlet
variable [LocallyCompactSpace X] [SecondCountableTopology X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsHaarMeasure]

omit [Fintype ι]
variable [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]

theorem InverseChart.compare (h : InverseChart I P Q) (μ : Measure X) [μ.IsHaarMeasure] :
    ∃ S ∈ 𝓝 (0:E), ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ K ⊆ S, IsCompact K → IsCompact (P '' K) ∧ a * ν.real K ≤ μ.real (P '' K)⁻¹ ∧
        μ.real (P '' K)⁻¹ ≤ b * ν.real K := by
  let f := φ ∘ P
  have c : ContDiffAt ℝ 1 f 0 := by
    have d : ContMDiffAt I 𝓘(ℝ,E) 1 φ (P 0) := by rw [h.center]; exact contMDiffAt_extChartAt
    exact (d.comp 0 h.regular).contDiffAt
  have v : ContinuousAt (fun z => |(fderiv ℝ f z).det|) 0 :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp (c.continuousAt_fderiv one_ne_zero)).abs
  have i : |(fderiv ℝ f 0).det| ∈ Ioo (1/2:ℝ) 2 := by
    have e : fderiv ℝ f 0 = ContinuousLinearMap.id ℝ E := (chart_deriv h.center h.body).fderiv
    rw [e]
    norm_num [ContinuousLinearMap.det]
  obtain ⟨N,n,a,b,p,q,l⟩ := HaarChart.bounds μ ν I
  have o : Tendsto f (𝓝 0) (𝓝 (φ 1)) := by simpa [f,h.center] using! c.continuousAt.tendsto
  have y := h.regular.continuousAt.tendsto
  rw [h.center] at y
  have g : ∀ᶠ z in 𝓝 (0:E), Q (P z) = z ∧ P z ∈ (φ).source ∧ f z ∈ N ∧
      DifferentiableAt ℝ f z ∧ |(fderiv ℝ f z).det| ∈ Ioo (1/2:ℝ) 2 := by
    filter_upwards [h.left,y (extChartAt_source_mem_nhds (I:=I) _),o n,c.eventually (by simp),
      v.eventually (isOpen_Ioo.mem_nhds i)] with z j k u m d
    exact ⟨j,k,u,m.differentiableAt one_ne_zero,d⟩
  refine ⟨_,g,a*(1/2),b*2,by positivity,by positivity,?_⟩
  intro K s k
  have t : IsCompact (f '' K) :=
    k.image_of_continuousOn (fun z j => (s j).2.2.2.1.continuousAt.continuousWithinAt)
  have e : (φ).symm '' (f '' K) = P '' K := by
    rw [image_image]
    exact image_congr (fun z j => (φ).left_inv (s j).2.1)
  have w : IsCompact (P '' K) := by
    rw [← e]
    apply t.image_of_continuousOn
    apply (contMDiffOn_extChartAt_symm (n:=∞) _).continuousOn.mono
    exact image_subset_iff.mpr (fun z j => (φ).map_source (s j).2.1)
  have u := l _ (image_subset_iff.mpr fun z j => (s j).2.2.1) t
  rw [e] at u
  have m : InjOn f K := by
    intro x hx y hy d
    have r := (φ).injOn (s hx).2.1 (s hy).2.1 d
    rw [← (s hx).1,← (s hy).1,r]
  obtain ⟨u₁,u₂⟩ := HaarChart.jac_bounds (ν:=ν) k m
    (fun z j => (s j).2.2.2.1) (fun z j => (s j).2.2.2.2)
  have t₁ := ENNReal.toReal_mono t.measure_lt_top.ne u₁
  have t₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top k.measure_lt_top.ne) u₂
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)] at t₁ t₂
  rw [mul_assoc,mul_assoc]
  exact ⟨w,(mul_le_mul_of_nonneg_left t₁ p.le).trans u.1,
    u.2.trans (mul_le_mul_of_nonneg_left t₂ q.le)⟩

end Weighted
end Horizontal
end
end LiYau
