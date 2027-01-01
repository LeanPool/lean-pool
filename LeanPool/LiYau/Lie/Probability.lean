/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import LeanPool.LiYau.Lie.Convolution

/-! # Probability measures of small support which smooth by convolution -/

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
variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [μ.Regular]

include μ
theorem smooth_probability (I : ModelWithCorners ℝ E H) [LieGroup I ∞ X] [I.Boundaryless]
    {W : Set X} (i : W ∈ 𝓝 (1 : X)) :
    ∃ (ν : Measure X) (C : Set X), IsProbabilityMeasure ν ∧ IsCompact C ∧ C ⊆ W ∧
      (∀ᵐ z ∂ν, z ∈ C) ∧ ∀ f : X → ℝ, Continuous f →
        ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => ∫ z, f (z⁻¹*x) ∂ν) := by
  obtain ⟨U,u,o,j⟩ := _root_.mem_nhds_iff.mp i
  obtain ⟨S,a,b,q,k⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=(1:X))) o (singleton_subset_iff.mpr j)
  obtain ⟨φ,c,r,s,_⟩ := exists_contMDiff_support_eq_eq_one_iff I a isClosed_singleton b
  have p (z) : 0 ≤ φ z := (r (mem_range_self z)).1
  have l : HasCompactSupport φ := by rw [HasCompactSupport,tsupport,s];exact k
  have t := c.continuous.integrable_of_hasCompactSupport (μ:=μ) l
  let A := ∫ z, φ z ∂μ
  have hA : 0 < A := (integral_pos_iff_support_of_nonneg p t).mpr
    (s.symm ▸ a.measure_pos μ ⟨1,b (mem_singleton _)⟩)
  let g := fun z => A⁻¹ * φ z
  have n (z) : 0 ≤ g z := mul_nonneg (inv_nonneg.mpr hA.le) (p z)
  have h : Integrable g μ := t.const_mul _
  have E : (∫ z, g z ∂μ) = 1 := by
    unfold g
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hA.ne'
  let ν := μ.withDensity (fun z => ENNReal.ofReal (g z))
  refine ⟨ν,closure S,⟨?_⟩,k,q.trans u,?_,?_⟩
  · unfold ν
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall n),E,ENNReal.ofReal_one]
  · rw [ae_iff]
    change ν (closure S)ᶜ = 0
    unfold ν
    rw [withDensity_apply _ isClosed_closure.measurableSet.compl]
    refine le_antisymm (le_trans (lintegral_mono_ae (g:=fun _ => (0:ENNReal)) ?_) (by simp)) bot_le
    filter_upwards [ae_restrict_mem isClosed_closure.measurableSet.compl] with z hz
    have e : φ z = 0 := not_ne_iff.mp (fun he => hz (subset_closure (s ▸ he)))
    simp [g,e]
  intro f d
  have e (x : X) : (∫ z, f (z⁻¹*x) ∂ν) = ∫ y, f y⁻¹ * g (x*y) ∂μ := by
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul₀ h.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← integral_mul_left_eq_self (μ:=μ) (fun z => (ENNReal.ofReal (g z)).toReal • f (z⁻¹*x)) x]
    apply integral_congr_ae
    filter_upwards with y
    simp [ENNReal.toReal_ofReal (n _),mul_comm]
  simp_rw [e]
  exact smooth_translate (f:=g) (contMDiff_const.mul c) l.mul_left (d.comp continuous_inv)

end
end LiYau
