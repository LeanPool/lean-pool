/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Cov.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Cov.Argmax
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Order.Lattice

/-! The derivative of the expected maximum of finitely many affine objectives. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem measurable_largestArgmax {Ω : Type*} [MeasurableSpace Ω]
    (s : Finset ℝ) (hs : s.Nonempty) (φ : Ω → ℝ → ℝ)
    (hm : ∀ y ∈ s, Measurable fun ω => φ ω y) :
    Measurable fun ω => largestArgmax s (φ ω) := by
  intro t ht
  classical
  have heq : (fun ω => largestArgmax s (φ ω)) ⁻¹' t =
      ⋃ y : s, {ω | (y : ℝ) ∈ t ∧ (∀ z : s, φ ω z ≤ φ ω y) ∧
        ∀ z : s, (y : ℝ) < z → φ ω z < φ ω y} := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq]
    obtain ⟨hy, hmax⟩ := largestArgmax_mem s hs (φ ω)
    have hsubset : {y | y ∈ s ∧ ∀ z ∈ s, φ ω z ≤ φ ω y} ⊆ ↑s := fun _ h => h.1
    have hb := (s.finite_toSet.subset hsubset).bddAbove
    constructor
    · intro h
      refine ⟨⟨_, hy⟩, h, fun z => hmax z z.property, ?_⟩
      intro z hz
      apply lt_of_le_of_ne (hmax z z.property)
      intro he
      exact hz.not_ge (le_csSup hb ⟨z.property, fun w hw => he ▸ hmax w hw⟩)
    · rintro ⟨y, hyt, hymax, hgt⟩
      have hle : (y : ℝ) ≤ largestArgmax s (φ ω) :=
        le_csSup hb ⟨y.property, fun z hz => hymax ⟨z, hz⟩⟩
      have he : largestArgmax s (φ ω) = y := by
        apply le_antisymm _ hle
        by_contra! h
        exact (hgt ⟨_, hy⟩ h).not_ge (hmax y y.property)
      rwa [he]
  rw [heq]
  refine MeasurableSet.iUnion fun y => ?_
  have hall : MeasurableSet (⋂ z : s, {ω | φ ω z ≤ φ ω y}) :=
    MeasurableSet.iInter fun z => measurableSet_le (hm z z.property) (hm y y.property)
  have hgt : MeasurableSet (⋂ z : s, {ω | (y : ℝ) < z → φ ω z < φ ω y}) := by
    apply MeasurableSet.iInter
    intro z
    by_cases h : (y : ℝ) < z
    · simpa only [h, true_implies] using measurableSet_lt (hm z z.property) (hm y y.property)
    · simp [h]
  convert (MeasurableSet.const ((y : ℝ) ∈ t)).inter (hall.inter hgt) using 1
  ext ω
  simp

private theorem hasDerivAt_sup'_affine (s : Finset ℝ) (hs : s.Nonempty) (φ : ℝ → ℝ)
    (x₀ : ℝ) (y : ℝ) (hy : y ∈ s)
    (hstrict : ∀ z ∈ s, z ≠ y → x₀ * z + φ z < x₀ * y + φ y) :
    HasDerivAt (fun x => s.sup' hs (fun z => x * z + φ z)) y x₀ := by
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ s, x * z + φ z ≤ x * y + φ y := by
    apply (eventually_all_finset s).mpr
    intro z hz
    by_cases h : z = y
    · exact Eventually.of_forall fun _ => by simp [h]
    · have h₁ : Continuous fun x => x * z + φ z := by fun_prop
      have h₂ : Continuous fun x => x * y + φ y := by fun_prop
      exact ((h₁.continuousAt.eventually_lt h₂.continuousAt (hstrict z hz h))).mono
        fun _ hh => hh.le
  have hd : HasDerivAt (fun x => x * y + φ y) y x₀ := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id x₀).mul_const y).add_const (φ y)
  apply hd.congr_of_eventuallyEq
  exact hev.mono fun x hx =>
    le_antisymm ((Finset.sup'_le_iff _ _).mpr hx) (Finset.le_sup' (fun z => x * z + φ z) hy)

private theorem lipschitz_sup'_affine (s : Finset ℝ) (hs : s.Nonempty) (φ : ℝ → ℝ) :
    LipschitzWith (Real.nnabs (s.sup' hs abs)) (fun x => s.sup' hs (fun y => x * y + φ y)) := by
  obtain ⟨y, hy⟩ := hs.exists_mem
  have hC := (abs_nonneg y).trans (Finset.le_sup' abs hy)
  apply LipschitzWith.of_dist_le_mul
  intro x x'
  simp only [Real.dist_eq, Real.coe_nnabs, abs_of_nonneg hC]
  have hdiff (a b : ℝ) :
      s.sup' hs (fun y => a * y + φ y) - s.sup' hs (fun y => b * y + φ y) ≤
        s.sup' hs abs * |a - b| := by
    apply sub_le_iff_le_add.mpr
    apply (Finset.sup'_le_iff _ _).mpr
    intro z hz
    have hz' := Finset.le_sup' (fun y => b * y + φ y) hz
    have hm : (a - b) * z ≤ s.sup' hs abs * |a - b| := by
      calc
        (a - b) * z ≤ |(a - b) * z| := le_abs_self _
        _ = |z| * |a - b| := by rw [abs_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.le_sup' abs hz) (abs_nonneg _)
    linarith only [hz', hm, mul_sub z a b, sub_mul a b z]
  exact abs_sub_le_iff.mpr ⟨hdiff x x', by simpa only [abs_sub_comm x' x] using hdiff x' x⟩

theorem hasDerivAt_integral_sup'_mul_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset ℝ) (hs : s.Nonempty) (φ : Ω → ℝ → ℝ)
    (hφm : ∀ y ∈ s, Measurable fun ω => φ ω y) (hφi : ∀ y ∈ s, Integrable (fun ω => φ ω y) μ)
    (x₀ : ℝ)
    (huniq : ∀ᵐ ω ∂μ, ∀ y ∈ s, ∀ y' ∈ s, (∀ z ∈ s, x₀ * z + φ ω z ≤ x₀ * y + φ ω y) →
      (∀ z ∈ s, x₀ * z + φ ω z ≤ x₀ * y' + φ ω y') → y = y') :
    HasDerivAt (fun x => ∫ ω, s.sup' hs (fun y => x * y + φ ω y) ∂μ)
      (∫ ω, largestArgmax s (fun y => x₀ * y + φ ω y) ∂μ) x₀ := by
  let F := fun x ω => s.sup' hs (fun y => x * y + φ ω y)
  have hm (x : ℝ) : Measurable (F x) := by
    have hh := Finset.measurable_sup' hs
      (f := fun y ω => x * y + φ ω y)
      (fun y hy => (measurable_const (a := x * y)).add (hφm y hy))
    convert hh using 1
    funext ω
    exact (Finset.sup'_apply (C := fun _ : Ω => ℝ) hs (fun y ω => x * y + φ ω y) ω).symm
  have hi : Integrable (F x₀) μ := by
    classical
    have hf (y : ℝ) (hy : y ∈ s) : Integrable (fun ω => x₀ * y + φ ω y) μ :=
      (integrable_const _).add (hφi y hy)
    refine (integrable_finsetSum s (fun y hy => (hf y hy).norm)).mono' (hm x₀).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_sup' hs (fun y => x₀ * y + φ ω y)
    change ‖F x₀ ω‖ ≤ ∑ y ∈ s, ‖x₀ * y + φ ω y‖
    rw [show F x₀ ω = x₀ * y + φ ω y from he]
    exact Finset.single_le_sum (fun y _ => norm_nonneg (x₀ * y + φ ω y)) hy
  have hm' : Measurable fun ω => largestArgmax s (fun y => x₀ * y + φ ω y) :=
    measurable_largestArgmax s hs _ (fun y hy => measurable_const.add (hφm y hy))
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (s := Set.univ) (F := F)
    (bound := fun _ => s.sup' hs abs) univ_mem (Eventually.of_forall fun x =>
      (hm x).aestronglyMeasurable)
    hi hm'.aestronglyMeasurable (Eventually.of_forall fun ω =>
      (lipschitz_sup'_affine s hs (φ ω)).lipschitzOnWith) (integrable_const _) ?_).2
  filter_upwards [huniq] with ω hω
  obtain ⟨hy, hmax⟩ := largestArgmax_mem s hs (fun y => x₀ * y + φ ω y)
  apply hasDerivAt_sup'_affine s hs (φ ω) x₀ _ hy
  intro z hz hne
  refine lt_of_le_of_ne (hmax z hz) fun he => hne (hω z hz _ hy ?_ hmax)
  intro w hw
  rw [he]
  exact hmax w hw

end FPPCurvature
