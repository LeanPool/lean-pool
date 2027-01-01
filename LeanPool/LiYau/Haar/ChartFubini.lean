/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Comparing coordinate volumes with Haar measure by averaging translations -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Pointwise
namespace LiYau
noncomputable section
namespace HaarChart
variable {E X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure X} [μ.IsHaarMeasure] [SigmaFinite μ]
  {ν : Measure E} [ν.IsAddHaarMeasure]

theorem average {φ : E → X} {B : Set E} {A : Set X}
    (k : IsCompact B) (l : IsCompact A) (c : ContinuousOn φ B) :
    μ A⁻¹ * ν B = ∫⁻ x, ν (B ∩ φ ⁻¹' ((x * ·) '' A)) ∂μ := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let S := (fun p : E × X => (p.1,φ p.1 * p.2⁻¹)) '' (B ×ˢ A)
  have m : MeasurableSet S := ((k.prod l).image_of_continuousOn
    (continuous_fst.continuousOn.prodMk
      ((c.comp continuous_fst.continuousOn (show MapsTo Prod.fst (B ×ˢ A) B from fun _ i =>
        i.1)).mul
        continuous_snd.inv.continuousOn))).measurableSet
  have q : (ν.prod μ) S = μ A⁻¹ * ν B := by
    rw [Measure.prod_apply m,← setLIntegral_const,← lintegral_indicator k.measurableSet]
    apply lintegral_congr
    intro z
    by_cases i : z ∈ B
    · rw [indicator_of_mem i]
      have e : Prod.mk z ⁻¹' S = ((φ z)⁻¹ * ·) ⁻¹' A⁻¹ := by
        ext x
        constructor
        · rintro ⟨⟨y,w⟩,⟨_,hw⟩,j⟩
          change (y,φ y * w⁻¹) = (z,x) at j
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj j
          simpa using hw
        · intro hx
          exact ⟨(z,((φ z)⁻¹*x)⁻¹),⟨i,hx⟩,by simp⟩
      rw [e,measure_preimage_mul]
    · rw [indicator_of_notMem i]
      have e : Prod.mk z ⁻¹' S = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro x ⟨⟨y,w⟩,⟨hy,_⟩,j⟩
        have e : y = z := congrArg Prod.fst j
        exact i (e ▸ hy)
      rw [e,measure_empty]
  rw [← q,Measure.prod_apply_symm m]
  apply lintegral_congr
  intro x
  congr 1
  ext z
  constructor
  · rintro ⟨⟨y,w⟩,⟨hy,hw⟩,j⟩
    change (y,φ y * w⁻¹) = (z,x) at j
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj j
    exact ⟨hy,w,hw,by simp⟩
  rintro ⟨hz,w,hw,hx⟩
  exact ⟨(z,w),⟨hz,hw⟩,by change (z,φ z * w⁻¹) = (z,x); rw [← hx]; simp⟩

end HaarChart
end
end LiYau
