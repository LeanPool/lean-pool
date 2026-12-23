/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Tight signed vague limits are narrow (`lem:strict#signed-tightness-limit`)

If finite signed measures `μ_j` on `Ω` converge vaguely to `μ` (against `C_c(Ω)`) and their
variations are uniformly tight, then they converge narrowly (against bounded continuous tests).

For a bounded continuous `φ` and `ε > 0`, pick a compact `K` carrying all but `δ` of every
`|μ_j|` (tightness) and of `|μ|` (a compact exhaustion of the σ-compact `Ω`), a Urysohn cutoff
`ψ ∈ C_c(Ω)` with `0 ≤ ψ ≤ 1` and `ψ = 1` on `K`, and split
`∫ φ dμ_j - ∫ φ dμ` into the vague term for `φψ` and two tails bounded by `‖φ‖ |·|(Kᶜ)`.
-/

public section

section A9helpers

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- The tail bound for the signed integral: if `‖f - g‖ ≤ C 1_A` pointwise, then the two
`∫ᵛ … ∂<•s` integrals differ by at most `C |s|(A)`. -/
theorem A9_norm_integral_sub_le {X : Type*} [MeasurableSpace X] (s : SignedMeasure X)
    {f g : X → ℝ} (hf : Integrable f s.variation) (hg : Integrable g s.variation)
    {A : Set X} (hA : MeasurableSet A) {C : ℝ}
    (hfg : ∀ x, ‖f x - g x‖ ≤ A.indicator (fun _ => C) x) :
    ‖(∫ᵛ x, f x ∂<•s) - ∫ᵛ x, g x ∂<•s‖ ≤ C * s.variation.real A := by
  have : IsFiniteMeasure s.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
  rw [← VectorMeasure.integral_fun_sub hf hg]
  have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]
    exact ContinuousLinearMap.opNorm_lsmul_le
  have hint : ∫ x, ‖f x - g x‖ ∂s.variation ≤ ∫ x, A.indicator (fun _ => C) x ∂s.variation :=
    integral_mono (hf.sub hg).norm ((integrable_const C).indicator hA) hfg
  calc ‖∫ᵛ x, f x - g x ∂<•s‖
      ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ *
          ∫ x, ‖f x - g x‖ ∂s.variation :=
        VectorMeasure.norm_integral_le_integral_norm
    _ ≤ 1 * ∫ x, A.indicator (fun _ => C) x ∂s.variation :=
        mul_le_mul hB hint (integral_nonneg fun _ => norm_nonneg _) zero_le_one
    _ = C * s.variation.real A := by
        rw [one_mul, integral_indicator_const _ hA, smul_eq_mul, mul_comm]

/-- A finite measure on a σ-compact Hausdorff space gives mass at most `δ` to the complement of
some compact set. -/
theorem A9_exists_isCompact_measureReal_compl_le {X : Type*} [TopologicalSpace X]
    [SigmaCompactSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set X, IsCompact K ∧ ν.real Kᶜ ≤ δ := by
  have hlim : Tendsto (ν ∘ fun n => (compactCovering X n)ᶜ) atTop
      (𝓝 (ν (⋂ n, (compactCovering X n)ᶜ))) :=
    tendsto_measure_iInter_atTop
      (fun n => (isCompact_compactCovering X n).isClosed.measurableSet.compl.nullMeasurableSet)
      (fun m n hmn => Set.compl_subset_compl.2 (compactCovering_subset X hmn))
      ⟨0, measure_ne_top ν _⟩
  rw [← Set.compl_iUnion, iUnion_compactCovering, Set.compl_univ, measure_empty] at hlim
  obtain ⟨n, hn⟩ :=
    ((tendsto_order.1 hlim).2 (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)).exists
  exact ⟨compactCovering X n, isCompact_compactCovering X n,
    ENNReal.toReal_le_of_le_ofReal hδ.le hn.le⟩

end PLaplace.Paper

end A9helpers

open MeasureTheory Filter Topology
open scoped CompactlySupported BoundedContinuousFunction

namespace PLaplace.Paper

/-- `lem:strict#signed-tightness-limit`: signed vague convergence on `Ω`
with uniformly tight variations is narrow convergence on `Ω`. -/
theorem lem_strict.signed_tightness_limit {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (μs : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hconv : ∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ)))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set ↥(Problem.dirichlet.carrier Ω), IsCompact K ∧
      ∀ j, (μs j).totalVariation Kᶜ ≤ ENNReal.ofReal ε) :
    ∀ φ : ↥(Problem.dirichlet.carrier Ω) →ᵇ ℝ,
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ)) := by
  intro φ
  have : LocallyCompactSpace ↥(Problem.dirichlet.carrier Ω) := Ω.isOpen.locallyCompactSpace
  have hfin : ∀ s : SignedMeasure ↥(Problem.dirichlet.carrier Ω), IsFiniteMeasure s.variation :=
    fun s => by rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (4 * (‖φ‖ + 1)) with hδ_def
  have hφ0 : 0 ≤ ‖φ‖ := norm_nonneg _
  have hδ : 0 < δ := by positivity
  have hδε : δ * (4 * (‖φ‖ + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  have hφδ : ‖φ‖ * δ ≤ ε / 4 := by nlinarith
  obtain ⟨K₁, hK₁, hK₁j⟩ := htight δ hδ
  have := hfin μ
  obtain ⟨K₂, hK₂, hK₂μ⟩ := A9_exists_isCompact_measureReal_compl_le μ.variation hδ
  have hK : IsCompact (K₁ ∪ K₂) := hK₁.union hK₂
  obtain ⟨ψ, hψK, hψc, -, hψ01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (Set.subset_univ _)
  let g : C_c(↥(Problem.dirichlet.carrier Ω), ℝ) :=
    ⟨⟨fun x => φ x * ψ x, by fun_prop⟩, HasCompactSupport.mul_left (f := ⇑φ) hψc⟩
  have hKm : MeasurableSet (K₁ ∪ K₂)ᶜ := hK.isClosed.measurableSet.compl
  -- the pointwise tail bound `|φ - φψ| ≤ ‖φ‖ 1_{Kᶜ}`
  have hpt : ∀ x, ‖φ x - g x‖ ≤ (K₁ ∪ K₂)ᶜ.indicator (fun _ => ‖φ‖) x := by
    intro x
    change ‖φ x - φ x * ψ x‖ ≤ _
    by_cases hx : x ∈ K₁ ∪ K₂
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx), hψK hx]
      simp
    · rw [Set.indicator_of_mem (Set.mem_compl hx)]
      have h1 := hψ01 x
      have h2 : |1 - ψ x| ≤ 1 := abs_le.2 ⟨by linarith [h1.2], by linarith [h1.1]⟩
      calc ‖φ x - φ x * ψ x‖ = ‖φ x‖ * |1 - ψ x| := by
            rw [← mul_one_sub, norm_mul, Real.norm_eq_abs (1 - ψ x)]
        _ ≤ ‖φ‖ * 1 := mul_le_mul (φ.norm_coe_le_norm x) h2 (abs_nonneg _) hφ0
        _ = ‖φ‖ := mul_one _
  -- the tail estimate for any signed measure
  have htail : ∀ s : SignedMeasure ↥(Problem.dirichlet.carrier Ω),
      ‖(∫ᵛ x, φ x ∂<•s) - ∫ᵛ x, g x ∂<•s‖ ≤ ‖φ‖ * s.variation.real (K₁ ∪ K₂)ᶜ := by
    intro s
    have := hfin s
    refine A9_norm_integral_sub_le s ?_ ?_ hKm hpt
    · exact Integrable.of_bound φ.continuous.aestronglyMeasurable ‖φ‖
        (Eventually.of_forall φ.norm_coe_le_norm)
    · exact g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hjtail : ∀ j, (μs j).variation.real (K₁ ∪ K₂)ᶜ ≤ δ := by
    intro j
    have := hfin (μs j)
    refine ENNReal.toReal_le_of_le_ofReal hδ.le ?_
    rw [← SignedMeasure.totalVariation_eq_variation]
    exact (measure_mono (Set.compl_subset_compl.2 Set.subset_union_left)).trans (hK₁j j)
  have hμtail : μ.variation.real (K₁ ∪ K₂)ᶜ ≤ δ :=
    (measureReal_mono (Set.compl_subset_compl.2 Set.subset_union_right)).trans hK₂μ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hconv g) (ε / 2) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  have h1 := htail (μs j)
  have h2 := htail μ
  have h3 := hN j hj
  have h4 : ‖φ‖ * (μs j).variation.real (K₁ ∪ K₂)ᶜ ≤ ‖φ‖ * δ :=
    mul_le_mul_of_nonneg_left (hjtail j) hφ0
  have h5 : ‖φ‖ * μ.variation.real (K₁ ∪ K₂)ᶜ ≤ ‖φ‖ * δ :=
    mul_le_mul_of_nonneg_left hμtail hφ0
  calc dist (∫ᵛ x, φ x ∂<•(μs j)) (∫ᵛ x, φ x ∂<•μ)
      ≤ dist (∫ᵛ x, φ x ∂<•(μs j)) (∫ᵛ x, g x ∂<•(μs j)) +
          dist (∫ᵛ x, g x ∂<•(μs j)) (∫ᵛ x, g x ∂<•μ) +
          dist (∫ᵛ x, g x ∂<•μ) (∫ᵛ x, φ x ∂<•μ) := dist_triangle4 _ _ _ _
    _ < ε := by
        rw [dist_comm (∫ᵛ x, g x ∂<•μ)]
        simp only [dist_eq_norm] at h3 ⊢
        linarith

end PLaplace.Paper

end
