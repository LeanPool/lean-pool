/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import LeanPool.LiYau.Haar.Translation

/-! # Uniqueness for left invariant coordinate densities by averaging -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
namespace HaarChart
variable [FiniteDimensional ℝ E] {e : OpenPartialHomeomorph X E}
  {y x : X} {z : E} {ρ : E → ℝ}

variable [IsTopologicalGroup X] [MeasurableSpace E] [BorelSpace E] {ν : Measure E}
  [ν.IsAddHaarMeasure] {f g : X → ℝ}
variable (a : Frame I e) (k : y ∈ e.source)
include a k
variable [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {μ : Measure X} [μ.IsHaarMeasure]
open scoped Pointwise

theorem Frame.swap (μ : Measure X) [μ.IsHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure]
    (s : tsupport f ⊆ e.source) (l : HasCompactSupport f) (p : Continuous f)
    (q : Continuous g)
    (F : X → X → X) (c : Continuous F.uncurry)
    (D : Set X) (b : IsCompact D) (u : ∀ x w, f w ≠ 0 → g (F x w) ≠ 0 → x ∈ D) :
    (∫ x, ∫ z in e.target, density e y z * f (e.symm z) * g (F x (e.symm z)) ∂ν ∂μ) =
      ∫ z in e.target, density e y z * f (e.symm z) * (∫ x, g (F x (e.symm z)) ∂μ) ∂ν := by
  let T := e '' tsupport f
  have t : IsCompact T := l.isCompact.image_of_continuousOn (e.continuousOn.mono s)
  have i : T ⊆ e.target := image_subset_iff.mpr fun _ h => e.map_source (s h)
  let A := fun x z => density e y z * f (e.symm z) * g (F x (e.symm z))
  have j : IntegrableOn A.uncurry (D ×ˢ T) (μ.prod ν) := by
    have d : ContinuousOn (density e y) T :=
      fun z h => (a.regular k (i h)).continuousAt.continuousWithinAt
    have v : MapsTo Prod.snd (D ×ˢ T) T := fun _ h => h.2
    have r := (e.continuousOn_symm.mono i).comp continuous_snd.continuousOn v
    exact ((d.comp continuous_snd.continuousOn v).mul (p.comp_continuousOn r) |>.mul
      ((q.comp c).comp_continuousOn (continuous_fst.continuousOn.prodMk r))).integrableOn_compact
        (b.prod t)
  have o : Integrable A.uncurry (μ.prod (ν.restrict e.target)) := by
    rw [← Measure.restrict_univ (μ:=μ),Measure.prod_restrict]
    apply j.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod e.open_target.measurableSet)
    rintro ⟨x,z⟩ ⟨⟨_,hz⟩,h⟩
    by_contra n
    obtain ⟨r,w⟩ := mul_ne_zero_iff.mp n
    have v := (mul_ne_zero_iff.mp r).2
    exact h ⟨u x _ v w,_,subset_tsupport _ v,e.right_inv hz⟩
  rw [integral_integral_swap o]
  exact integral_congr_ae (Eventually.of_forall fun z => integral_const_mul _ _)


theorem Frame.average (μ : Measure X) [μ.IsHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure]
    (s : tsupport f ⊆ e.source) (l : HasCompactSupport f) (p : Continuous f)
    (t : tsupport g ⊆ e.source) (m : HasCompactSupport g) (q : Continuous g) :
    (∫ z in e.target, density e y z * f (e.symm z) ∂ν) * (∫ x, g x⁻¹ ∂μ) =
      (∫ z in e.target, density e y z * g (e.symm z) *
        ((Measure.map (· * e.symm z) μ).haarScalarFactor μ : ℝ) ∂ν) * (∫ x, f x ∂μ) := by
  let D := tsupport f * (tsupport g)⁻¹
  have b : IsCompact D := l.isCompact.mul m.isCompact.inv
  have i := a.swap k μ ν s l p q (fun x w => x⁻¹*w) (by unfold Function.uncurry;fun_prop) D b
    (fun x w r j => ⟨w,subset_tsupport _ r,(x⁻¹*w)⁻¹,by simpa using subset_tsupport g j,by group⟩)
  have j := a.swap k μ ν t m q p (fun x w => x*w) (by unfold Function.uncurry;fun_prop) D b
    (fun x w r j => ⟨x*w,subset_tsupport _ j,w⁻¹,by simpa using subset_tsupport g r,by group⟩)
  have h (w : X) : (∫ x, g (x⁻¹*w) ∂μ) = ∫ x, g x⁻¹ ∂μ := by
    rw [← integral_mul_left_eq_self (μ:=μ) (fun x => g (x⁻¹*w)) w]
    simp
  have d (w : X) : (∫ x, f (x*w) ∂μ) =
      ((Measure.map (· * w) μ).haarScalarFactor μ : ℝ) * (∫ x, f x ∂μ) := by
    have r : Measurable (· * w) := by fun_prop
    conv_lhs => rw [← integral_map r.aemeasurable p.aestronglyMeasurable,
      Measure.isMulLeftInvariant_eq_smul (Measure.map (· * w) μ) μ,integral_smul_nnreal_measure]
    rfl
  simp_rw [h,a.translate k ν s t m] at i
  simp_rw [d,← mul_assoc] at j
  rw [← integral_mul_const,← i,j,integral_mul_const]

end HaarChart
end
end LiYau
