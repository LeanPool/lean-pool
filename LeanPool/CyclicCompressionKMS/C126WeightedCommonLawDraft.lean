/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126HaarOrbitDataDraft

/-!
# Weighted common law

The probability law is a weighted measure on G × Y defined independently
of M. Its normalization and its relation to the channel follow from the
stated inputs. The finite Kraus-index law belongs to the channel construction.
-/

@[expose] public section

noncomputable section
namespace C126WeightedCommonLawDraft
open MeasureTheory C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126ContinuousExpectationBridge C126ContinuousLawPhysicalStates
open C126HaarChoiCoreDraft C126HaarOrbitDataDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable

section WeightedMeasure
variable {G Y : Type} [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [Fintype Y] [TopologicalSpace Y] [DiscreteTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]
  (ν : Measure G) [IsProbabilityMeasure ν]
  (w : Y → G → NNReal) (hwc : ∀ z, Continuous (w z))
  (hws : ∀ g, ∑ z, w z g = 1)

/-- The contribution of one sample outcome, obtained by weighting the group measure and attaching
the outcome label. -/
def weightedSlice (z : Y) : Measure (G × Y) :=
  Measure.map (fun g => (g,z)) (ν.withDensity (fun g => (w z g : ENNReal)))

/-- The sum of the weighted outcome measures on group and sample pairs. -/
def law : Measure (G × Y) := ∑ z, weightedSlice ν w z

include hwc hws in
omit [CompactSpace G] [TopologicalSpace Y] [DiscreteTopology Y] [BorelSpace Y] in
theorem law_mass : law ν w Set.univ = 1 := by
  rw [law, _root_.sum_apply]
  have hm (z : Y) : Measurable (fun g : G => (g,z)) :=
    measurable_id.prodMk measurable_const
  simp only [weightedSlice, Measure.map_apply (hm _) MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← lintegral_finsetSum Finset.univ
    (fun z _ => (hwc z).measurable.coe_nnreal_ennreal)]
  have hs (g : G) : (∑ z, (w z g : ENNReal)) = 1 := by
    exact_mod_cast hws g
  simp only [hs]
  simp

include hwc hws in
omit [CompactSpace G] [TopologicalSpace Y] [DiscreteTopology Y] [BorelSpace Y] in
theorem law_probability : IsProbabilityMeasure (law ν w) := ⟨law_mass ν w hwc hws⟩

include hwc hws in
omit [CompactSpace G] [TopologicalSpace Y] [DiscreteTopology Y] [BorelSpace Y] in
theorem weightedSlice_finite (z : Y) : IsFiniteMeasure (weightedSlice ν w z) := by
  let : IsProbabilityMeasure (law ν w) := law_probability ν w hwc hws
  apply isFiniteMeasure_of_le (law ν w)
  exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ z)

include hwc hws in
/-- Genuine continuous integrals on Q use precisely the finite weighted slices. -/
theorem law_integral (f : G × Y → ℂ) (hf : Continuous f) :
    (∫ q, f q ∂law ν w) = ∫ g, ∑ z, ((w z g : ℝ) : ℂ) * f (g,z) ∂ν := by
  have hi (z : Y) : Integrable f (weightedSlice ν w z) := by
    let := weightedSlice_finite ν w hwc hws z
    exact integrable_of_compact_continuous _ _ hf
  have hwi (z : Y) : Integrable
      (fun g => ((w z g : ℝ) : ℂ) * f (g,z)) ν := by
    apply integrable_of_compact_continuous ν
    exact (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp (hwc z))).mul
      (hf.comp (continuous_id.prodMk continuous_const))
  rw [law, integral_finsetSum_measure (fun z _ => hi z)]
  calc
    (∑ z, ∫ q, f q ∂weightedSlice ν w z) =
        ∑ z, ∫ g, ((w z g : ℝ) : ℂ) * f (g,z) ∂ν := by
      apply Finset.sum_congr rfl
      intro z _
      unfold weightedSlice
      rw [integral_map_of_stronglyMeasurable
        (show Measurable (fun g : G => (g,z)) from
          measurable_id.prodMk measurable_const) hf.stronglyMeasurable,
        integral_withDensity_eq_integral_smul (hwc z).measurable]
      simp only [NNReal.smul_def, Complex.real_smul]
    _ = _ := (integral_finsetSum Finset.univ (fun z _ => hwi z)).symm

end WeightedMeasure

section BornWeights
variable {G : Type} [Group G] [TopologicalSpace G]
variable {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y]
  (U : Rep G A) (E₀ : Y → Rect A A) (ρ : Mat A)
  (hE : ∀ z, (E₀ z).PosSemidef) (hρ : Density (Matrix.of ρ))

/-- The nonnegative Born weight of the covariant measurement effect in the source state. -/
def bornWeight (z : Y) (g : G) : NNReal :=
  ⟨(pair (effect U E₀ g z) (Matrix.of ρ)).re,
    (Complex.nonneg_iff.mp (pair_nonneg _ _ (effect_posSemidef U E₀ hE g z) hρ.1)).1⟩

omit [Fintype Y] in
theorem bornWeight_complex (z : Y) (g : G) :
    (((bornWeight U E₀ ρ hE hρ z g : ℝ)) : ℂ) = pair (effect U E₀ g z) (Matrix.of ρ) := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp (pair_nonneg _ _
      (effect_posSemidef U E₀ hE g z) hρ.1)).2

omit [Fintype Y] in
theorem bornWeight_continuous (z : Y) : Continuous (bornWeight U E₀ ρ hE hρ z) := by
  unfold bornWeight
  apply Continuous.nnRealMk
  apply Complex.continuous_re.comp
  unfold pair
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _
    (fun j _ => ((effect_continuous U E₀ z).matrix_elem j i).mul continuous_const))

theorem bornWeight_sum (hSum : ∑ z, E₀ z = 1) (g : G) :
    ∑ z, bornWeight U E₀ ρ hE hρ z g = 1 := by
  have hs : (∑ z, pair (effect U E₀ g z) (Matrix.of ρ)) = 1 := by
    rw [← pair_sum, effect_complete U E₀ hSum, pair_one]
    exact hρ.2
  apply NNReal.coe_injective
  push_cast
  change (∑ z, (pair (effect U E₀ g z) (Matrix.of ρ)).re) = 1
  have hr := congrArg Complex.reCLM hs
  simpa only [map_sum, Complex.reCLM_apply, Complex.one_re] using hr

end BornWeights

section ActualCommonLaw
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable {A T Y : Type} [Fintype A] [Fintype T] [Fintype Y]
  [DecidableEq A] [DecidableEq T]
  [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  (U : Rep G A) (V : Rep G T) (E₀ : Y → Rect A A)
  (ρ : Mat A) (σ : Mat T) (h : Y → G)
  (hE : ∀ z, (E₀ z).PosSemidef) (hSum : ∑ z, E₀ z = 1)
  (hρ : Density (Matrix.of ρ)) (hσ : Density (Matrix.of σ))

/-- One Q, theta and probability, with no M anywhere in their definitions. -/
def commonTheta (q : G × Y) : Mat T := theta V σ h q.1 q.2

/-- The common law on group and sample pairs obtained by weighting normalized Haar measure by the
Born weights. -/
def commonLaw : Measure (G × Y) :=
  law normalizedHaar (bornWeight U E₀ ρ hE hρ)

include hSum in
omit [T2Space G] [TopologicalSpace Y] [DiscreteTopology Y] [BorelSpace Y] in
theorem commonLaw_probability : IsProbabilityMeasure (commonLaw U E₀ ρ hE hρ) :=
  law_probability normalizedHaar _ (bornWeight_continuous U E₀ ρ hE hρ)
    (bornWeight_sum U E₀ ρ hE hρ hSum)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem commonTheta_continuous (a b : T) :
    Continuous (fun q => commonTheta V σ h q a b) := by
  apply continuous_prod_of_discrete_right.mpr
  intro z
  exact (theta_continuous V σ h z).matrix_elem a b

include hσ in
omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype Y] [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem commonTheta_density (q : G × Y) :
    Density (Matrix.of (commonTheta V σ h q)) := theta_density V σ h hσ q.1 q.2

include hSum hσ in
omit [T2Space G] in
/-- Literal SAME-law identity for EVERY M (including the tensor unit M=0).
The finite Kraus channel and common measure were constructed earlier. -/
theorem same_common_law (M : ℕ) :
    haarChannel U V E₀ σ h M ρ =
      entrywiseIntegral (commonLaw U E₀ ρ hE hρ)
        (fun q => power (commonTheta V σ h q) M) := by
  funext b c
  rw [haarChannel_all_input U V E₀ σ h hE hσ M ρ b c]
  symm
  change (∫ q, power (commonTheta V σ h q) M b c
    ∂law normalizedHaar (bornWeight U E₀ ρ hE hρ)) = _
  rw [law_integral normalizedHaar _
    (bornWeight_continuous U E₀ ρ hE hρ)
    (bornWeight_sum U E₀ ρ hE hρ hSum)
    _ (continuous_power_entry (commonTheta V σ h) (commonTheta_continuous V σ h) M b c)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  apply Finset.sum_congr rfl
  intro z _
  rw [bornWeight_complex]
  rfl

end ActualCommonLaw
end C126WeightedCommonLawDraft

-- Ordinary audits of every explicit owned declaration and representation field.
