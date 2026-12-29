/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Density

/-!
# Regular measures are determined by smooth tests

Two regular measures `μ`, `ν` on the subtype of an open `Q ⊆ ℝⁿ` that give the same integral to
every smooth function with compact support in `Q` are equal
`PLaplace.Positive.measure_ext_of_smoothTests`; no finiteness of the total masses is assumed.

By `MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported` it suffices to compare the
integrals of every `f ∈ C_c(Q, ℝ)`. The zero extension of such an `f` to `ℝⁿ` is continuous and
vanishes outside the compact `K₀ = tsupport f ⊆ Q`; fix a compact `L ⊆ Q` whose interior contains
`K₀`. Mollification gives, for every `ε > 0`, a smooth `φ` with `tsupport φ ⊆ interior L` and
`|φ - f| ≤ ε` on `Q`; hence both integrals of `f` are within `ε · μ(L)`, resp. `ε · ν(L)`, of the
common integral of `φ`, and `ε → 0`.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Positive

section SR1Helpers

open Metric Set Function ContinuousLinearMap
open scoped Convolution Pointwise CompactlySupported

/-- Two continuous functions vanishing outside a compact set `S` and uniformly within `ε` of each
other have integrals within `ε · m(S)`, for a measure finite on compacts. -/
theorem SR1_norm_integral_sub_le {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (m : Measure X) [IsFiniteMeasureOnCompacts m]
    {S : Set X} (hS : IsCompact S) {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hu0 : ∀ x, x ∉ S → u x = 0) (hv0 : ∀ x, x ∉ S → v x = 0) {ε : ℝ}
    (huv : ∀ x, ‖u x - v x‖ ≤ ε) :
    ‖∫ x, u x ∂m - ∫ x, v x ∂m‖ ≤ ε * m.real S := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hu0,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hv0,
    ← integral_sub (hu.continuousOn.integrableOn_compact hS)
      (hv.continuousOn.integrableOn_compact hS)]
  exact norm_setIntegral_le_of_norm_le_const hS.measure_lt_top fun x _ => huv x

/-- Measures finite on compacts on the subtype of an open `Q ⊆ ℝⁿ` that agree on smooth tests
with compact support in `Q` agree on every `f ∈ C_c(Q, ℝ)`. -/
theorem SR1_integral_eq_of_smoothTests {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (μ ν : Measure Q) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (heq : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Q : Set (Fin n → ℝ)) → ∫ y : Q, φ y ∂μ = ∫ y : Q, φ y ∂ν)
    (f : C_c(Q, ℝ)) : ∫ x, f x ∂μ = ∫ x, f x ∂ν := by
  classical
  set K₀ : Set (Fin n → ℝ) := Subtype.val '' tsupport f with hK₀_def
  have hK₀ : IsCompact K₀ := f.hasCompactSupport.isCompact.image continuous_subtypeVal
  have hK₀Q : K₀ ⊆ (Q : Set (Fin n → ℝ)) := by
    rintro _ ⟨x, -, rfl⟩
    exact x.property
  obtain ⟨L, hL, hK₀L, hLQ⟩ := exists_compact_between hK₀ Q.isOpen hK₀Q
  -- the zero extension of `f`
  let g : (Fin n → ℝ) → ℝ := fun y =>
    if h : y ∈ (Q : Set (Fin n → ℝ)) then f ⟨y, h⟩ else 0
  have hgf : ∀ x : Q, g x = f x := fun x => dite_eq_left x.property
  have hgK : ∀ y, y ∉ K₀ → g y = 0 := by
    intro y hy
    simp only [g]
    split_ifs with h
    · exact image_eq_zero_of_notMem_tsupport fun h' => hy ⟨_, h', rfl⟩
    · rfl
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ (Q : Set (Fin n → ℝ))
    · have hon : ContinuousOn g (Q : Set (Fin n → ℝ)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : (Q : Set (Fin n → ℝ)).domRestrict g = fun x => f x := funext hgf
        rw [this]
        exact f.continuous
      exact hon.continuousAt (Q.isOpen.mem_nhds hy)
    · have hyK : y ∈ K₀ᶜ := fun h => hy (hK₀Q h)
      have : g =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hK₀.isClosed.isOpen_compl.mem_nhds hyK] with z hz using hgK z hz
      exact continuousAt_const.congr this.symm
  -- the compact `L` seen in `Q`
  set LQ : Set Q := Subtype.val ⁻¹' L with hLQ_def
  have hLQc : IsCompact LQ := by
    rw [Subtype.isCompact_iff]
    convert hL using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hLQ hx⟩, hx, rfl⟩
  have hf0 : ∀ x, x ∉ LQ → f x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport fun h =>
      hx (interior_subset (s := L) (hK₀L ⟨x, h, rfl⟩))
  set C : ℝ := μ.real LQ + ν.real LQ with hC_def
  have hC : 0 ≤ C := by positivity
  refine eq_of_forall_dist_le fun δ hδ => ?_
  set ε : ℝ := δ / (C + 1) with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨φ, hφ, hφcs, hφU, hφg⟩ :=
    PLaplace.M1_exists_smooth_approx isOpen_interior hK₀ hK₀L hg hgK hε
  have hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ)) := hφU.trans (interior_subset.trans hLQ)
  have hφ0 : ∀ x : Q, x ∉ LQ → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (interior_subset (s := L) (hφU h))
  have hfφ : ∀ x : Q, ‖f x - φ x‖ ≤ ε := by
    intro x
    rw [← hgf x, Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
    exact hφg x
  have hφc : Continuous fun x : Q => φ x := hφ.continuous.comp continuous_subtypeVal
  have hμb := SR1_norm_integral_sub_le μ hLQc f.continuous hφc hf0 hφ0 hfφ
  have hνb := SR1_norm_integral_sub_le ν hLQc f.continuous hφc hf0 hφ0 hfφ
  calc dist (∫ x, f x ∂μ) (∫ x, f x ∂ν)
      ≤ dist (∫ x, f x ∂μ) (∫ y : Q, φ y ∂μ) + dist (∫ y : Q, φ y ∂μ) (∫ x, f x ∂ν) :=
        dist_triangle _ _ _
    _ = ‖∫ x, f x ∂μ - ∫ y : Q, φ y ∂μ‖ + ‖∫ x, f x ∂ν - ∫ y : Q, φ y ∂ν‖ := by
        rw [heq φ hφ hφcs hφQ, dist_comm (∫ y : Q, φ y ∂ν), dist_eq_norm, dist_eq_norm]
    _ ≤ ε * μ.real LQ + ε * ν.real LQ := add_le_add hμb hνb
    _ = δ * C / (C + 1) := by rw [← mul_add, hε_def, hC_def, div_mul_eq_mul_div]
    _ ≤ δ := by
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (by linarith) hδ.le

end SR1Helpers

/-- Regular measures on the subtype of an open `Q ⊆ ℝⁿ` that agree on every smooth test with
compact support in `Q` are equal (total masses may be infinite). -/
theorem measure_ext_of_smoothTests {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (μ ν : Measure Q) (hμ : μ.Regular) (hν : ν.Regular)
    (heq : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Q : Set (Fin n → ℝ)) → ∫ y : Q, φ y ∂μ = ∫ y : Q, φ y ∂ν) :
    μ = ν := by
  have : LocallyCompactSpace Q := Q.isOpen.locallyCompactSpace
  have := hμ
  have := hν
  exact Measure.ext_of_integral_eq_on_compactlySupported
    (SR1_integral_eq_of_smoothTests Q μ ν heq)

end PLaplace.Positive

end
