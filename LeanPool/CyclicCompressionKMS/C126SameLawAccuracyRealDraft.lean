/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126CompactOrbitAccuracyDraft
public import LeanPool.CyclicCompressionKMS.C126WeightedCommonLawDraft

/-!
# Accuracy for real integrals under the common law

The real loss integrals use real_integrable_of_compact_continuous.
The proof splits the finite outcomes and changes density within the same
measure. C126ActualSameHaarLawAccuracyDraft discharges the informational
completeness, risk, and compact-fiber hypotheses.
-/

@[expose] public section

noncomputable section
namespace C126SameLawAccuracyRealDraft
open MeasureTheory Filter
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126ContinuousExpectationBridge C126ContinuousLawPhysicalStates
open C126HaarChoiCoreDraft C126HaarOrbitDataDraft C126WeightedCommonLawDraft
open C126ContinuousCyclicCorrelation C126CompactOrbitAccuracyDraft
open scoped BigOperators Matrix Topology ComplexOrder
attribute [local instance] Classical.propDecidable

/-- Actual REAL compact-continuous integrability; no complex-only helper. -/
theorem real_integrable_of_compact_continuous {Q : Type}
    [MeasurableSpace Q] [TopologicalSpace Q] [CompactSpace Q]
    [OpensMeasurableSpace Q] (mu : Measure Q) [IsFiniteMeasure mu]
    (f : Q → ℝ) (hf : Continuous f) : Integrable f mu :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The two-part finite Markov split, written as a pointwise majorant.
Bad outcomes have a≥δ and loss≤1; good outcomes have loss<η. -/
theorem pointwise_split {a b η δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hη : 0 ≤ η) (hδ : 0 < δ) (hgood : a < δ → b < η) :
    b ≤ η + a / δ := by
  by_cases h : a < δ
  · exact (hgood h).le.trans (le_add_of_nonneg_right (div_nonneg ha hδ.le))
  · have hbad : δ ≤ a := le_of_not_gt h
    have hdiv : 1 ≤ a / δ := (le_div_iff₀ hδ).mpr (by simpa using hbad)
    linarith

theorem finite_split {Y : Type} [Fintype Y] (w a b : Y → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hs : ∑ z, w z = 1)
    (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, b z ≤ 1)
    {η δ B : ℝ} (hη : 0 ≤ η) (hδ : 0 < δ)
    (hgood : ∀ z, a z < δ → b z < η) (hRisk : ∑ z, w z * a z ≤ B) :
    (∑ z, w z * b z) ≤ η + B / δ := by
  calc
    (∑ z, w z * b z) ≤ ∑ z, w z * (η + a z / δ) :=
      Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
        (pointwise_split (ha z) (hb z) hη hδ (hgood z)) (hw z))
    _ = η + (∑ z, w z * a z) / δ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
      congr 1
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ ≤ η + B / δ := add_le_add (le_refl η) (div_le_div_of_nonneg_right hRisk hδ.le)

section WeightedRealIntegral
variable {G Y : Type} [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [Fintype Y] [TopologicalSpace Y] [DiscreteTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]
  (ν : Measure G) [IsProbabilityMeasure ν]
  (w : Y → G → NNReal) (hwc : ∀ z, Continuous (w z))
  (hws : ∀ g, ∑ z, w z g = 1)

include hwc hws in
/-- Real companion on precisely the existing weighted measure. -/
theorem law_real_integral (f : G × Y → ℝ) (hf : Continuous f) :
    (∫ q, f q ∂law ν w) = ∫ g, ∑ z, (w z g : ℝ) * f (g,z) ∂ν := by
  have hi (z : Y) : Integrable f (weightedSlice ν w z) := by
    let := weightedSlice_finite ν w hwc hws z
    exact real_integrable_of_compact_continuous _ _ hf
  have hwi (z : Y) : Integrable (fun g => (w z g : ℝ) * f (g,z)) ν := by
    exact real_integrable_of_compact_continuous ν _
      ((continuous_subtype_val.comp (hwc z)).mul
        (hf.comp (continuous_id.prodMk continuous_const)))
  rw [law, integral_finsetSum_measure (fun z _ => hi z)]
  calc
    (∑ z, ∫ q, f q ∂weightedSlice ν w z) =
        ∑ z, ∫ g, (w z g : ℝ) * f (g,z) ∂ν := by
      apply Finset.sum_congr rfl
      intro z _
      unfold weightedSlice
      rw [integral_map_of_stronglyMeasurable
        (show Measurable (fun g : G => (g,z)) from
          measurable_id.prodMk measurable_const) hf.stronglyMeasurable,
        integral_withDensity_eq_integral_smul (hwc z).measurable]
      simp only [NNReal.smul_def, smul_eq_mul]
    _ = _ := (integral_finsetSum Finset.univ (fun z _ => hwi z)).symm

end WeightedRealIntegral

section SameConstructedLaw
variable {G A T Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype A] [Fintype T] [Fintype Y] [DecidableEq A] [DecidableEq T]
  [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  (U : Rep G A) (V : Rep G T) (E : Y → Rect A A)
  (ρ : Mat A) (σ : Mat T) (h : Y → G)
  (hE : ∀ z, (E z).PosSemidef) (hSum : ∑ z, E z = 1)
  (hρ : Density (Matrix.of ρ)) (hσ : Density (Matrix.of σ))

omit [T2Space G] in
include hSum hσ in
/-- The source-risk premise is an explicit finite-sum intermediate interface,
not e_N→0, output accuracy, or a desired existence theorem. The accompanying
hand construction derives it for the actual IC/product measurement. -/
theorem common_error_bound_from_source_risk (a : G → Y → ℝ)
    (ha : ∀ g z, 0 ≤ a g z) {η δ B : ℝ} (hη : 0 ≤ η) (hδ : 0 < δ)
    (hgood : ∀ g z, a g z < δ → distance (theta V σ h g z) σ < η)
    (hRisk : ∀ g, ∑ z, (bornWeight U E ρ hE hρ z g : ℝ) * a g z ≤ B) :
    error (commonLaw U E ρ hE hρ) (commonTheta V σ h) σ ≤ η + B / δ := by
  have hθ : Continuous (commonTheta V σ h) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact commonTheta_continuous V σ h i j
  have hf : Continuous (fun q : G × Y => distance (commonTheta V σ h q) σ) := by
    change Continuous (fun q : G × Y => C126TraceNormCore.traceNorm
      (commonTheta V σ h q - σ) / 2)
    exact (C126TraceNormContinuity.continuous_traceNorm.comp
      (hθ.sub continuous_const)).div_const 2
  rw [error_eq_integral_distance]
  change (∫ q, distance (commonTheta V σ h q) σ
    ∂law normalizedHaar (bornWeight U E ρ hE hρ)) ≤ _
  rw [law_real_integral normalizedHaar _
    (bornWeight_continuous U E ρ hE hρ) (bornWeight_sum U E ρ hE hρ hSum) _ hf]
  have hcont : Continuous (fun g : G => ∑ z,
      (bornWeight U E ρ hE hρ z g : ℝ) * distance (theta V σ h g z) σ) := by
    apply continuous_finsetSum
    intro z _
    have htc : Continuous (fun g : G => theta V σ h g z) := theta_continuous V σ h z
    have hloss : Continuous (fun g : G => distance (theta V σ h g z) σ) := by
      change Continuous (fun g : G => C126TraceNormCore.traceNorm (theta V σ h g z - σ) / 2)
      exact (C126TraceNormContinuity.continuous_traceNorm.comp
        (htc.sub continuous_const)).div_const 2
    exact (continuous_subtype_val.comp (bornWeight_continuous U E ρ hE hρ z)).mul hloss
  have hb : ∀ g : G, (∑ z, (bornWeight U E ρ hE hρ z g : ℝ) *
      distance (theta V σ h g z) σ) ≤ η + B / δ := by
    intro g
    apply finite_split (fun z => (bornWeight U E ρ hE hρ z g : ℝ))
      (a g) (fun z => distance (theta V σ h g z) σ)
      (fun z => (bornWeight U E ρ hE hρ z g).coe_nonneg)
    · exact_mod_cast bornWeight_sum U E ρ hE hρ hSum g
    · exact ha g
    · intro z
      exact distance_density_le_one _ _ (theta_density V σ h hσ g z) hσ
    · exact hη
    · exact hδ
    · exact hgood g
    · exact hRisk g
  have hi := integral_mono (real_integrable_of_compact_continuous normalizedHaar _ hcont)
    (integrable_const (η + B / δ)) hb
  simpa [commonTheta] using hi

end SameConstructedLaw

/-- The actual quantitative family criterion proves convergence. Its premise
is the finite split bound for EVERY η, not a convergence premise. -/
theorem tendsto_zero_of_uniform_sqrt_bound (e : ℕ → ℝ) (A : ℝ)
    (he : ∀ N, 0 ≤ e N)
    (hBound : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, 0 < N → e N ≤ η + A / (δ * Real.sqrt N)) :
    Tendsto e atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun N => ha.trans_le (he N))
  · intro ε hε
    obtain ⟨δ,hδ,hb⟩ := hBound (ε/2) (half_pos hε)
    have hroot : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun N : ℕ => A / (δ * Real.sqrt (N : ℝ))) atTop (𝓝 0) := by
      have hl := hroot.const_div_atTop (A / δ)
      simpa only [div_div] using hl
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      hlim.eventually (gt_mem_nhds (half_pos hε))] with N hN htail
    have hN0 : 0 < N := lt_of_lt_of_le Nat.zero_lt_one hN
    have hn := hb N hN0
    linarith

end C126SameLawAccuracyRealDraft

-- Ordinary exact-owner axiom audits.
