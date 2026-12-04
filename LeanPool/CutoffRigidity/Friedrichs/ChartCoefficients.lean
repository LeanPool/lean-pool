/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool from the weighted diffusion chart construction.

module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Elliptic principal coefficients of the weighted diffusion in a chart -/

@[expose] public section

open Bundle Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace CutoffRigidity.Riemann.Diff

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]

/-- The metric pairing in the coordinate frame of the preferred chart. -/
noncomputable def diffusionChartMetric (center : M) (z : F) : F →L[ℝ] F →L[ℝ] ℝ :=
  (ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, F) M).chartMetric center z

omit [FiniteDimensional ℝ F] in
private theorem chartMetric_pos (center : M) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) center).target) {v : F} (hv : v ≠ 0) :
    0 < diffusionChartMetric F center z v v := by
  rw [diffusionChartMetric,
    (ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, F) M).chartMetric_apply hz,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
  refine real_inner_self_pos.mpr ?_
  let x := (extChartAt 𝓘(ℝ, F) center).symm z
  have hsource : x ∈ (chartAt F center).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, F))]
    exact (extChartAt 𝓘(ℝ, F) center).map_target hz
  have hbase : x ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) center).baseSet := hsource
  rw [← Trivialization.symmL_apply (R := ℝ)
    (trivializationAt F (TangentSpace 𝓘(ℝ, F)) center) hbase]
  let coordinates :=
    (trivializationAt F (TangentSpace 𝓘(ℝ, F)) center).continuousLinearEquivAt ℝ x hbase
  rw [← Trivialization.symm_continuousLinearEquivAt_eq' _ hbase]
  exact fun h ↦ hv (coordinates.symm.map_eq_zero_iff.mp h)

private theorem chartMetric_isInvertible (center : M) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) center).target) :
    (diffusionChartMetric F center z).IsInvertible := by
  let metric := diffusionChartMetric F center z
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, F) M
  have hker : LinearMap.ker (g.chartMetric center z).toBilinForm = ⊥ :=
    LinearMap.separatingLeft_iff_ker_eq_bot.mp (g.nondegenerate_chartMetric hz).1
  have hinj : Function.Injective metric := by
    intro v w heq
    apply LinearMap.ker_eq_bot.mp hker
    ext u
    exact congrArg (fun form : F →L[ℝ] ℝ ↦ form u) heq
  have hdim : Module.finrank ℝ F = Module.finrank ℝ (StrongDual ℝ F) :=
    (InnerProductSpace.toDual ℝ F).toLinearEquiv.finrank_eq
  have hsurj :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  exact ⟨(LinearEquiv.ofBijective metric.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, rfl⟩

/-- The inverse metric `a = G⁻¹` of the chart, as an endomorphism of `F`
(`⟪a v, w⟫ = ⟪v, G⁻¹ w⟫`-form: `G (a v) = ⟪v, ·⟫`). -/
noncomputable def chartCoeff (x₀ : M) (z : F) : F →L[ℝ] F :=
  (diffusionChartMetric F x₀ z).inverse.comp (innerSL ℝ)

theorem chartMetric_chartCoeff (x₀ : M) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target)
    (v w : F) : diffusionChartMetric F x₀ z (chartCoeff F x₀ z v) w = inner ℝ v w := by
  have hinv := chartMetric_isInvertible F x₀ hz
  have h := (hinv.inverse_apply_eq (y := innerSL ℝ v)
    (x := chartCoeff F x₀ z v)).1 rfl
  have := congrArg (fun L : StrongDual ℝ F => L w) h
  simpa using this.symm

theorem chartCoeff_symm (x₀ : M) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) (v w : F) :
    inner ℝ (chartCoeff F x₀ z v) w = inner ℝ v (chartCoeff F x₀ z w) := by
  have h1 := chartMetric_chartCoeff F x₀ hz v (chartCoeff F x₀ z w)
  have h2 := chartMetric_chartCoeff F x₀ hz w (chartCoeff F x₀ z v)
  rw [real_inner_comm] at h2
  rw [← h1, ← h2]
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, F) M
  exact (g.isSymm_chartMetric hz).eq (chartCoeff F x₀ z w) (chartCoeff F x₀ z v)

theorem inner_chartCoeff_self (x₀ : M) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) (v : F) :
    inner ℝ (chartCoeff F x₀ z v) v = diffusionChartMetric F x₀ z (chartCoeff F x₀ z v)
      (chartCoeff F x₀ z v) := by
  have := chartMetric_chartCoeff F x₀ hz v (chartCoeff F x₀ z v)
  rw [real_inner_comm] at this
  exact this.symm

theorem inner_chartCoeff_self_nonneg (x₀ : M) {z : F}
    (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) (v : F) : 0 ≤ inner ℝ (chartCoeff F x₀ z v) v := by
  rw [inner_chartCoeff_self F x₀ hz]
  by_cases h : chartCoeff F x₀ z v = 0
  · simp [h]
  · exact (chartMetric_pos F x₀ hz h).le

theorem chartCoeff_eq_zero (x₀ : M) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) {v : F}
    (h : chartCoeff F x₀ z v = 0) : v = 0 := by
  have := chartMetric_chartCoeff F x₀ hz v
  have h2 : ∀ w, inner ℝ v w = 0 := fun w => by rw [← this w, h]; simp
  exact inner_self_eq_zero.1 (h2 v)

theorem inner_chartCoeff_self_pos (x₀ : M) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target)
    {v : F} (hv : v ≠ 0) : 0 < inner ℝ (chartCoeff F x₀ z v) v := by
  rw [inner_chartCoeff_self F x₀ hz]
  exact chartMetric_pos F x₀ hz fun h => hv (chartCoeff_eq_zero F x₀ hz h)

/-- Quantitative form of ellipticity in terms of the operator norm of the metric:
`‖v‖² ≤ ‖G‖ ⟪a v, v⟫`. -/
theorem norm_sq_le_chartCoeff (x₀ : M) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) (v : F) :
    ‖v‖ ^ 2 ≤ ‖diffusionChartMetric F x₀ z‖ * inner ℝ (chartCoeff F x₀ z v) v := by
  set G := diffusionChartMetric F x₀ z with hG
  set x := chartCoeff F x₀ z v with hx
  have hxv : G x v = ‖v‖ ^ 2 := by
    rw [chartMetric_chartCoeff F x₀ hz, real_inner_self_eq_norm_sq]
  have hcs : (G x v) ^ 2 ≤ G x x * G v v := by
    let inverseFrame := (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x₀).symm
      ((extChartAt 𝓘(ℝ, F) x₀).symm z)
    simp only [hG, diffusionChartMetric,
      (ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, F) M).chartMetric_apply hz,
      TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
    simpa only [pow_two] using real_inner_mul_inner_self_le (inverseFrame x) (inverseFrame v)
  have hGv : G v v ≤ ‖G‖ * ‖v‖ ^ 2 := by
    have := G.le_opNorm₂ v v
    calc G v v ≤ |G v v| := le_abs_self _
      _ ≤ ‖G‖ * ‖v‖ * ‖v‖ := by simpa [Real.norm_eq_abs] using this
      _ = ‖G‖ * ‖v‖ ^ 2 := by ring
  have hGx : 0 ≤ G x x := by
    by_cases h : x = 0
    · simp [h]
    · exact (chartMetric_pos F x₀ hz h).le
  rw [inner_chartCoeff_self F x₀ hz]
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hvpos : 0 < ‖v‖ ^ 2 := by positivity
    rw [hxv] at hcs
    have h3 : (‖v‖ ^ 2) ^ 2 ≤ G x x * (‖G‖ * ‖v‖ ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left hGv hGx)
    have h4 : ‖v‖ ^ 2 * ‖v‖ ^ 2 ≤ (‖G‖ * G x x) * ‖v‖ ^ 2 := by
      simpa only [pow_two, ← mul_assoc, mul_comm (G x x) ‖G‖] using h3
    exact le_of_mul_le_mul_right h4 hvpos

theorem exists_chartCoeff_elliptic (x₀ : M) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) :
    ∃ c > 0, ∀ v : F, c * ‖v‖ ^ 2 ≤ inner ℝ (chartCoeff F x₀ z v) v := by
  refine ⟨1 / (‖diffusionChartMetric F x₀ z‖ + 1), by positivity, fun v => ?_⟩
  have h1 := norm_sq_le_chartCoeff F x₀ hz v
  have h2 := inner_chartCoeff_self_nonneg F x₀ hz v
  rw [one_div, inv_mul_le_iff₀ (by positivity), add_mul, one_mul]
  exact h1.trans (le_add_of_nonneg_right h2)

theorem contDiffAt_chartCoeff (x₀ : M) {z : F} (hz : z ∈ (extChartAt 𝓘(ℝ, F) x₀).target) :
    ContDiffAt ℝ ∞ (chartCoeff F x₀) z := by
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, F) M
  have hmetric := (g.contDiffOn_chartMetric x₀).contDiffAt (extChartAt_target_mem_nhds' hz)
  have h1 : ContDiffAt ℝ ∞ (fun w ↦ (diffusionChartMetric F x₀ w).inverse) z :=
    (chartMetric_isInvertible F x₀ hz).contDiffAt_map_inverse.comp z hmetric
  exact h1.clm_comp contDiffAt_const

theorem contDiffOn_chartCoeff (x₀ : M) : ContDiffOn ℝ ∞ (chartCoeff F x₀) (chartAt F x₀).target :=
  fun z hz ↦ (contDiffAt_chartCoeff F x₀
    (by simpa [extChartAt, OpenPartialHomeomorph.extend] using hz)).contDiffWithinAt

end CutoffRigidity.Riemann.Diff
