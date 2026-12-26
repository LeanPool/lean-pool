/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Loads.SliceMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.MeasureTheory.VectorMeasure.Order
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A positive normalized slice measure (`lem:slices#unit-mass`)

Lemma `lem:slices` (sl3): the span of the
admissible slice measures `γ_{t,φ₀}` (`t ∈ 𝒯`, `φ₀ ∈ C_c^∞(Ω)`) contains a nonnegative slice
measure `γ₀` with `γ₀(Ω) = 1`, at an admissible height `t₀ ∈ 𝒯`.

The proof picks `x ∈ Ω` with a ball `B(x, ε) ⊆ Ω`, a height `t₀ ∈ 𝒯` with `|t₀ - x₁| < ε/2`
(density of `𝒯`), the point `z = x` with first coordinate replaced by `t₀`, and a `ContDiffBump`
`f` centred at `z` with outer radius `ε/4`. The bridge to Lebesgue measure on the hyperplane
(helpers `A20_…`): `y ↦ (t, y)` is an isometry of `ℝ^{n-1}` onto `{x₁ = t}` for the sup metrics,
so `μH[n-1]` of a set on `{x₁ = t}` is the Lebesgue measure of its preimage
`hausdorffMeasure_pi_real`. Hence `I = ∫ f dℋ^{n-1}⌞(Ω ∩ {x₁ = t₀})` is finite and positive,
and `φ₀ = f / I` gives `γ₀ = γ_{t₀,φ₀}`. The hypotheses `ϑ₀` and `hT` are not needed for this part.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Paper

section A20_helpers

/-- The map `y ↦ (t, y)` from `ℝ^m` onto the hyperplane `{x₁ = t}` of `ℝ^{m+1}` is an isometry for
the supremum metrics. -/
theorem A20_isometry_cons (m : ℕ) (t : ℝ) :
    Isometry (fun y : Fin m → ℝ => (Fin.cons t y : Fin (m + 1) → ℝ)) := by
  refine Isometry.of_dist_eq fun y y' => le_antisymm ?_ ?_
  · refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using dist_le_pi_dist y y' j
  · refine (dist_pi_le_iff dist_nonneg).2 fun j => ?_
    simpa using dist_le_pi_dist (Fin.cons t y : Fin (m + 1) → ℝ) (Fin.cons t y') j.succ

/-- The range of `y ↦ (t, y)` is the hyperplane `{x₁ = t}`. -/
theorem A20_range_cons (m : ℕ) (t : ℝ) :
    Set.range (fun y : Fin m → ℝ => (Fin.cons t y : Fin (m + 1) → ℝ)) = {x | x 0 = t} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    simp
  · intro hx
    refine ⟨Fin.tail x, ?_⟩
    simp only [Set.mem_ofPred_eq] at hx
    dsimp only
    rw [← hx]
    exact Fin.cons_self_tail x

/-- On the hyperplane `{x₁ = t}` of `ℝ^{m+1}`, the `m`-dimensional Hausdorff measure is the
Lebesgue measure of `ℝ^m`. -/
theorem A20_hausdorff_inter_hyperplane (m : ℕ) (t : ℝ) (A : Set (Fin (m + 1) → ℝ)) :
    (Measure.hausdorffMeasure (m : ℝ) : Measure (Fin (m + 1) → ℝ)) (A ∩ {x | x 0 = t}) =
      volume ((fun y : Fin m → ℝ => (Fin.cons t y : Fin (m + 1) → ℝ)) ⁻¹' A) := by
  rw [← A20_range_cons m t, ← Set.image_preimage_eq_inter_range,
    (A20_isometry_cons m t).hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m))]
  have h := hausdorffMeasure_pi_real (ι := Fin m)
  rw [Fintype.card_fin] at h
  rw [h]

/-- The `(n-1)`-dimensional Hausdorff measure of `{x₁ = t}` charges every ball centred on it. -/
theorem A20_hausdorff_ball_pos {n : ℕ} [NeZero n] {t : ℝ} {z : Fin n → ℝ} (hz : z 0 = t)
    {r : ℝ} (hr : 0 < r) :
    0 < (Measure.hausdorffMeasure ((n : ℝ) - 1) : Measure (Fin n → ℝ))
      (Metric.ball z r ∩ {x | x 0 = t}) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hd : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
  rw [hd, A20_hausdorff_inter_hyperplane]
  have hz' : z = (fun y : Fin m → ℝ => (Fin.cons t y : Fin (m + 1) → ℝ)) (Fin.tail z) := by
    dsimp only
    rw [← hz]
    exact (Fin.cons_self_tail z).symm
  rw [hz', (A20_isometry_cons m t).preimage_ball]
  exact Metric.measure_ball_pos _ _ hr

/-- The `(n-1)`-dimensional Hausdorff measure of `{x₁ = t}` is finite on closed balls centred on
it. -/
theorem A20_hausdorff_closedBall_lt_top {n : ℕ} [NeZero n] {t : ℝ} {z : Fin n → ℝ}
    (hz : z 0 = t) (r : ℝ) :
    (Measure.hausdorffMeasure ((n : ℝ) - 1) : Measure (Fin n → ℝ))
      (Metric.closedBall z r ∩ {x | x 0 = t}) < ⊤ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hd : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
  rw [hd, A20_hausdorff_inter_hyperplane]
  have hz' : z = (fun y : Fin m → ℝ => (Fin.cons t y : Fin (m + 1) → ℝ)) (Fin.tail z) := by
    dsimp only
    rw [← hz]
    exact (Fin.cons_self_tail z).symm
  rw [hz', (A20_isometry_cons m t).preimage_closedBall]
  exact measure_closedBall_lt_top

end A20_helpers

/-- `lem:slices#unit-mass`: the span of the admissible slice measures
contains a nonnegative slice measure of mass one on `Ω`, at an admissible height. -/
theorem lem_slices.unit_mass {n : ℕ} [NeZero n] (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩ : (Ω : Set (Fin n → ℝ)).Nonempty)
    (ϑ₀ : Measure ↥(P.carrier Ω)) [IsFiniteMeasure ϑ₀] (T : Set ℝ) (hTd : Dense T)
    (hT : ∀ t ∈ T, ϑ₀ {x | (x : Fin n → ℝ) 0 = t} = 0) :
    ∃ γ₀ ∈ Submodule.span ℝ {γ : SignedMeasure ↥(P.carrier Ω) | ∃ t ∈ T,
        ∃ (φ₀ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ₀) (hφc : HasCompactSupport φ₀)
          (hφΩ : tsupport φ₀ ⊆ (Ω : Set (Fin n → ℝ))), γ = sliceMeasure P Ω t φ₀ hφ hφc hφΩ},
      0 ≤ γ₀ ∧ γ₀ {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))} = 1 ∧
      ∃ t₀ ∈ T, ∃ (φ₀ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ₀) (hφc : HasCompactSupport φ₀)
        (hφΩ : tsupport φ₀ ⊆ (Ω : Set (Fin n → ℝ))), γ₀ = sliceMeasure P Ω t₀ φ₀ hφ hφc hφΩ := by
  -- Step 1: an admissible height `t₀` and a point `z ∈ Ω` on it, with a ball inside `Ω`.
  obtain ⟨x, hx⟩ := hΩ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  obtain ⟨t₀, ht₀T, ht₀⟩ := hTd.exists_mem_open Metric.isOpen_ball
    ⟨x 0, Metric.mem_ball_self (half_pos hε)⟩
  set z : Fin n → ℝ := Function.update x 0 t₀
  have hz0 : z 0 = t₀ := by simp [z]
  have hzx : dist z x < ε / 2 := by
    refine (dist_pi_lt_iff (half_pos hε)).2 fun i => ?_
    by_cases hi : i = 0
    · subst hi
      simpa [z] using ht₀
    · simp [z, hi, half_pos hε]
  have hzΩ : Metric.ball z (ε / 2) ⊆ Ω := fun y hy => hball (by
    rw [Metric.mem_ball] at hy ⊢
    calc dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hy hzx
      _ = ε := add_halves ε)
  -- Step 2: a bump `f ≥ 0` at `z` supported in `Ω`, with positive slice integral `I`.
  let f : ContDiffBump z := ⟨ε / 8, ε / 4, by positivity, by linarith⟩
  have hrOut : f.rOut = ε / 4 := rfl
  have hfball : Metric.ball z f.rOut ⊆ Ω :=
    (Metric.ball_subset_ball (by rw [hrOut]; linarith)).trans hzΩ
  have hfΩ : tsupport f ⊆ Ω := by
    rw [f.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by rw [hrOut]; linarith)).trans hzΩ
  set H : Set (Fin n → ℝ) := {x | x 0 = t₀}
  set μ : Measure (Fin n → ℝ) :=
    (Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict ((Ω : Set (Fin n → ℝ)) ∩ H) with hμ
  have hC : MeasurableSet (P.carrier Ω) := by
    cases P
    · exact Ω.isOpen.measurableSet
    · exact isClosed_closure.measurableSet
  have hΩC : (Ω : Set (Fin n → ℝ)) ⊆ P.carrier Ω := by
    cases P
    · exact subset_rfl
    · exact subset_closure
  have hμC : μ.restrict (P.carrier Ω) = μ := by
    rw [hμ, Measure.restrict_restrict hC, Set.inter_eq_right.2 (Set.inter_subset_left.trans hΩC)]
  have hint_eq : ∀ g : (Fin n → ℝ) → ℝ,
      ∫ x : P.carrier Ω, g x ∂(μ.comap Subtype.val) = ∫ x, g x ∂μ := by
    intro g
    rw [integral_subtype_comap hC, hμC]
  have hfin : μ (Metric.closedBall z f.rOut) ≠ ⊤ := by
    rw [hμ, Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
    refine ((measure_mono (Set.inter_subset_inter_right _ Set.inter_subset_right)).trans_lt
      (A20_hausdorff_closedBall_lt_top hz0 _)).ne
  have hf_int : Integrable (fun x => f x) μ := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall z f.rOut)]
    · refine Measure.integrableOn_of_bounded (M := 1) hfin f.continuous.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg f.nonneg]
        exact f.le_one
    · rw [f.support_eq]
      exact Metric.ball_subset_closedBall
  have hI : 0 < ∫ x, f x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun y => f.nonneg) hf_int, f.support_eq, hμ,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet, ← Set.inter_assoc,
      Set.inter_eq_left.2 hfball]
    exact A20_hausdorff_ball_pos hz0 f.rOut_pos
  -- Step 3: normalize, `φ₀ = f / I`.
  set I := ∫ x, f x ∂μ
  let φ₀ : (Fin n → ℝ) → ℝ := fun x => I⁻¹ * f x
  have hφ : ContDiff ℝ ∞ φ₀ := contDiff_const.mul f.contDiff
  have hφc : HasCompactSupport φ₀ := f.hasCompactSupport.mul_left
  have hφΩ : tsupport φ₀ ⊆ (Ω : Set (Fin n → ℝ)) := tsupport_mul_subset_right.trans hfΩ
  have hφint : Integrable (fun x : P.carrier Ω => φ₀ x) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hC).1 (hf_int.const_mul I⁻¹).integrableOn
  have hγ : sliceMeasure P Ω t₀ φ₀ hφ hφc hφΩ =
      (μ.comap Subtype.val).withDensityᵥ (fun x : P.carrier Ω => φ₀ x) := rfl
  refine ⟨sliceMeasure P Ω t₀ φ₀ hφ hφc hφΩ,
    Submodule.subset_span ⟨t₀, ht₀T, φ₀, hφ, hφc, hφΩ, rfl⟩, ?_, ?_,
    t₀, ht₀T, φ₀, hφ, hφc, hφΩ, rfl⟩
  · rw [VectorMeasure.le_iff]
    intro i hi
    rw [hγ, withDensityᵥ_apply hφint hi, zero_apply]
    exact setIntegral_nonneg hi fun y _ => mul_nonneg (inv_nonneg.2 hI.le) f.nonneg
  · have hS : MeasurableSet {x : P.carrier Ω | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))} :=
      measurable_subtype_coe Ω.isOpen.measurableSet
    have hcompl : ∀ y : P.carrier Ω,
        y ∉ {x : P.carrier Ω | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))} → φ₀ y = 0 :=
      fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hφΩ h)
    rw [hγ, withDensityᵥ_apply hφint hS, setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      hint_eq φ₀, integral_const_mul]
    exact inv_mul_cancel₀ hI.ne'

end PLaplace.Paper

end
