/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualICProductBornRiskDraft
public import LeanPool.CyclicCompressionKMS.C126SameLawAccuracyRealDraft
public import LeanPool.CyclicCompressionKMS.C126HaarCommonLawConstructionDraft

/-!
# Accuracy for the common Haar law

The results use density states, continuous ordinary unitary representations,
and full stabilizer inclusion on the same compact group. The estimators,
risk and compact-fiber bounds, common law, and convergence follow from
these inputs.
-/

@[expose] public section

noncomputable section
namespace C126ActualSameHaarLawAccuracyDraft
open MeasureTheory Filter
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126TypedCyclicActualCovariance C126ContinuousLawPhysicalStates
open C126ContinuousExpectationBridge C126ContinuousCyclicCorrelation
open C126HaarChoiCoreDraft C126HaarOrbitDataDraft C126HaarCovarianceDraft
open C126WeightedCommonLawDraft C126CompactOrbitAccuracyDraft
open C126SameLawAccuracyRealDraft
open C126FiniteICMeasurementDraft C126FiniteProductRiskDraft
open C126FiniteICReconstructionDraft C126FiniteICGlobalDraft
open C126ActualICProductBornRiskDraft
open scoped BigOperators Matrix ComplexOrder Topology
attribute [local instance] Classical.propDecidable

/-- Literal recursive finite outcomes, with the finite discrete Borel law.
No change to the quantum product basis or to any measurement effect. -/
abbrev Sample (d N : ℕ) := Basis (Outcome d) N

/-- The discrete topology on the sample space of the length-`N` experiment. -/
local instance sampleTopology (d N : ℕ) : TopologicalSpace (Sample d N) := ⊥
local instance sampleDiscrete (d N : ℕ) : DiscreteTopology (Sample d N) :=
  discreteTopology_bot _
/-- The measurable structure containing every subset of the finite sample space. -/
local instance sampleMeasurable (d N : ℕ) : MeasurableSpace (Sample d N) := ⊤
local instance sampleBorel (d N : ℕ) : BorelSpace (Sample d N) :=
  ⟨borel_eq_top_of_discrete.symm⟩

/-- This Hermitian empirical matrix need not be positive and is NEVER prepared. -/
def empirical (d N : ℕ) (z : Sample d N) : Mat (Fin d) :=
  Matrix.of.symm (reconstruct (fun a => frequency a N z))

/-- The dimension-dependent prefactor of the coordinate-risk bound. -/
def riskConstant (d : ℕ) : ℝ := (d : ℝ) * (2*(d : ℝ)-1)^2 / 2

section Family
variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype T] [DecidableEq T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (σ : Mat T)

/-- Only the FINITE family at each N is used; no measurable continuum section. -/
def estimate (N : ℕ) (z : Sample d N) : G := nearest U ρ (empirical d N z)

/-- The coordinate discrepancy between the estimated source orbit point and the true inverse-group
orbit point. -/
def sourceError (N : ℕ) (g : G) (z : Sample d N) : ℝ :=
  coord (orbit U ρ (estimate U ρ N z)) (orbit U ρ g⁻¹)

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem estimate_min (N : ℕ) (z : Sample d N) (k : G) :
    coord (empirical d N z) (orbit U ρ (estimate U ρ N z)) ≤
      coord (empirical d N z) (orbit U ρ k) :=
  nearest_min U ρ (empirical d N z) k

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem estimate_source_error (N : ℕ) (g : G) (z : Sample d N) :
    sourceError U ρ N g z ≤ 2 * coord (empirical d N z) (orbit U ρ g⁻¹) :=
  nearest_error U ρ (empirical d N z) g⁻¹

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- Accepted literal tensor conjugation, including the tensor unit N=0. -/
theorem tensor_orbit (N : ℕ) (g : G) :
    orbit (U.tensorPower N) (power ρ N) g = power (orbit U ρ g) N := by
  change ad (power (Matrix.of.symm (U.matrix g)) N) (power ρ N) =
    power (ad (Matrix.of.symm (U.matrix g)) ρ) N
  exact (power_ad _ _ N).symm

variable (hd : 0 < d) (hρ : Density (Matrix.of ρ))

/-- The accepted NNReal quantum-Haar coefficient, with the actual product POVM. -/
def haarWeight (N : ℕ) (z : Sample d N) (g : G) : NNReal :=
  C126WeightedCommonLawDraft.bornWeight (U.tensorPower N) (productPOVM d N)
    (power ρ N) (productPOVM_posSemidef hd N) (power_density ρ hρ N) z g

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- Trace cyclicity and the representation inverse identify the SAME weight
with the actual product experiment at rho_(g^-1), rather than fitting a law. -/
theorem haarWeight_eq_actualBorn (N : ℕ) (z : Sample d N) (g : G) :
    (haarWeight U ρ hd hρ N z g : ℝ) =
      C126ActualICProductBornRiskDraft.bornWeight (Matrix.of (orbit U ρ g⁻¹)) N z := by
  change (pair (C126HaarOrbitDataDraft.effect (U.tensorPower N) (productPOVM d N) g z)
    (Matrix.of (power ρ N))).re = _
  rw [C126HaarOrbitDataDraft.effect, conjugate_pair, ← (U.tensorPower N).inverse g]
  change (pair (productPOVM d N z)
    (Matrix.of (orbit (U.tensorPower N) (power ρ N) g⁻¹))).re = _
  rw [tensor_orbit, pair_eq_trace]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem haarWeight_complex_eq_actualTrace (N : ℕ) (z : Sample d N) (g : G) :
    ((haarWeight U ρ hd hρ N z g : ℝ) : ℂ) =
      Matrix.trace (productPOVM d N z * Matrix.of (power (orbit U ρ g⁻¹) N)) := by
  change ((C126WeightedCommonLawDraft.bornWeight (U.tensorPower N) (productPOVM d N)
    (power ρ N) (productPOVM_posSemidef hd N) (power_density ρ hρ N) z g : ℝ) : ℂ) = _
  rw [C126WeightedCommonLawDraft.bornWeight_complex,
    C126HaarOrbitDataDraft.effect, conjugate_pair, ← (U.tensorPower N).inverse g]
  change pair (productPOVM d N z)
    (Matrix.of (orbit (U.tensorPower N) (power ρ N) g⁻¹)) = _
  rw [tensor_orbit, pair_eq_trace]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem haarWeight_eq_iid (N : ℕ) (z : Sample d N) (g : G) :
    (haarWeight U ρ hd hρ N z g : ℝ) =
      iid (probability (Matrix.of (orbit U ρ g⁻¹))) N z := by
  rw [haarWeight_eq_actualBorn]
  exact C126ActualICProductBornRiskDraft.bornWeight_eq_iid hd _
    (orbit_density U ρ hρ g⁻¹).1 N z

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem haarWeight_sum (N : ℕ) (g : G) :
    (∑ z : Sample d N, haarWeight U ρ hd hρ N z g) = 1 :=
  C126WeightedCommonLawDraft.bornWeight_sum (U.tensorPower N) (productPOVM d N)
    (power ρ N) (productPOVM_posSemidef hd N) (power_density ρ hρ N)
    (productPOVM_complete hd N) g

theorem familyPowerDensity (d : ℕ) (ρ : Mat (Fin d))
    (hρ : Density (Matrix.of ρ)) (N : ℕ) :
    Density (Matrix.of (power ρ N)) := power_density ρ hρ N

/-- ONE probability for each N, defined outside every output-copy M. -/
def familyLaw (N : ℕ) : Measure (G × Sample d N) :=
  commonLaw (U.tensorPower N) (productPOVM d N) (power ρ N)
    (productPOVM_posSemidef hd N) (familyPowerDensity d ρ hρ N)

/-- The target orbit estimate induced by the source estimator on each group and sample pair. -/
def familyTheta (N : ℕ) : G × Sample d N → Mat T :=
  commonTheta V σ (estimate U ρ N)

/-- The mean trace distance between the estimated target orbit point and the desired target. -/
def familyError (N : ℕ) : ℝ :=
  error (familyLaw U ρ hd hρ N) (familyTheta U V ρ σ N) σ

omit [T2Space G] in
theorem familyLaw_probability (N : ℕ) :
    IsProbabilityMeasure (familyLaw U ρ hd hρ N) :=
  commonLaw_probability (U.tensorPower N) (productPOVM d N) (power ρ N)
    (productPOVM_posSemidef hd N) (productPOVM_complete hd N) (power_density ρ hρ N)

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- The group order and the inverse in the source experiment are literal. -/
theorem familyTheta_orbit (N : ℕ) (g : G) (z : Sample d N) :
    familyTheta U V ρ σ N (g,z) = orbit V σ (g * estimate U ρ N z) := by
  apply Matrix.of.injective
  exact theta_orbit V σ (estimate U ρ N) g z

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem familyTheta_continuous (N : ℕ) : Continuous (familyTheta U V ρ σ N) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact commonTheta_continuous V σ (estimate U ρ N) i j

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem familyTheta_density (hσ : Density (Matrix.of σ)) (N : ℕ)
    (q : G × Sample d N) : Density (Matrix.of (familyTheta U V ρ σ N q)) :=
  commonTheta_density V σ (estimate U ρ N) hσ q

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem familyLoss_continuous (N : ℕ) :
    Continuous (fun q : G × Sample d N => distance (familyTheta U V ρ σ N q) σ) := by
  have hc := familyTheta_continuous U V ρ σ N
  change Continuous (fun q : G × Sample d N => C126TraceNormCore.traceNorm
    (familyTheta U V ρ σ N q - σ) / 2)
  exact (C126TraceNormContinuity.continuous_traceNorm.comp
    (hc.sub continuous_const)).div_const 2

omit [T2Space G] in
theorem familyLoss_integrable (N : ℕ) :
    Integrable (fun q => distance (familyTheta U V ρ σ N q) σ)
      (familyLaw U ρ hd hρ N) := by
  let := familyLaw_probability U ρ hd hρ N
  exact real_integrable_of_compact_continuous _ _
    (familyLoss_continuous U V ρ σ N)

omit [T2Space G] in
theorem familyError_nonneg (N : ℕ) : 0 ≤ familyError U V ρ σ hd hρ N := by
  unfold familyError
  rw [error_eq_integral_distance]
  exact integral_nonneg (fun q => distance_nonneg _ _)

omit [T2Space G] in
theorem familyError_le_one (hσ : Density (Matrix.of σ)) (N : ℕ) :
    familyError U V ρ σ hd hρ N ≤ 1 := by
  let := familyLaw_probability U ρ hd hρ N
  unfold familyError
  rw [error_eq_integral_distance]
  have hb := integral_mono (familyLoss_integrable U V ρ σ hd hρ N)
    (integrable_const (1 : ℝ)) (fun q => distance_density_le_one _ _
      (familyTheta_density U V ρ σ hσ N q) hσ)
  simpa using hb

omit [T2Space G] in
/-- Real integration uses the very same accepted finite weighted slices. -/
theorem familyError_integral (N : ℕ) :
    familyError U V ρ σ hd hρ N = ∫ g, ∑ z : Sample d N,
      (haarWeight U ρ hd hρ N z g : ℝ) *
        distance (familyTheta U V ρ σ N (g,z)) σ ∂normalizedHaar := by
  unfold familyError
  rw [error_eq_integral_distance]
  exact law_real_integral normalizedHaar _
    (bornWeight_continuous (U.tensorPower N) (productPOVM d N) (power ρ N)
      (productPOVM_posSemidef hd N) (power_density ρ hρ N))
    (C126WeightedCommonLawDraft.bornWeight_sum (U.tensorPower N) (productPOVM d N)
      (power ρ N) (productPOVM_posSemidef hd N) (power_density ρ hρ N)
      (productPOVM_complete hd N)) _
    (familyLoss_continuous U V ρ σ N)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- True quantum reconstruction risk, specialized to rho_(g^-1).
The bound follows from the product Born-risk theorem. -/
theorem actual_reconstruction_risk_at_inverse {N : ℕ} (hN : 0 < N) (g : G) :
    (∑ z : Sample d N, (haarWeight U ρ hd hρ N z g : ℝ) *
      coord (empirical d N z) (orbit U ρ g⁻¹)) ≤ riskConstant d / Real.sqrt (N : ℝ) := by
  simp_rw [haarWeight_eq_actualBorn]
  have hX := orbit_density U ρ hρ g⁻¹
  have hr := actual_reconstruction_risk hd (Matrix.of (orbit U ρ g⁻¹)) hX.1 hX.2 hN
  change (∑ z : Sample d N,
    C126ActualICProductBornRiskDraft.bornWeight (Matrix.of (orbit U ρ g⁻¹)) N z *
      (∑ i : Fin d, ∑ j : Fin d,
        ‖reconstruct (fun a => frequency a N z) i j - orbit U ρ g⁻¹ i j‖)) ≤ _
  simpa only [riskConstant, div_div,
    C126ActualICProductBornRiskDraft.bornWeight, Matrix.of_apply] using hr

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem actual_orbit_risk {N : ℕ} (hN : 0 < N) (g : G) :
    (∑ z : Sample d N, (haarWeight U ρ hd hρ N z g : ℝ) *
      sourceError U ρ N g z) ≤ 2 * riskConstant d / Real.sqrt (N : ℝ) := by
  calc
    (∑ z : Sample d N, (haarWeight U ρ hd hρ N z g : ℝ) * sourceError U ρ N g z) ≤
        ∑ z : Sample d N, (haarWeight U ρ hd hρ N z g : ℝ) *
          (2 * coord (empirical d N z) (orbit U ρ g⁻¹)) :=
      Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
        (estimate_source_error U ρ N g z) (haarWeight U ρ hd hρ N z g).coe_nonneg)
    _ = 2 * ∑ z : Sample d N, (haarWeight U ρ hd hρ N z g : ℝ) *
        coord (empirical d N z) (orbit U ρ g⁻¹) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ ≤ 2 * (riskConstant d / Real.sqrt (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (actual_reconstruction_risk_at_inverse U ρ hd hρ hN g)
        (by norm_num)
    _ = 2 * riskConstant d / Real.sqrt (N : ℝ) := by ring

omit [T2Space G] in
/-- Specialization of the common law for every M, including M = 0. -/
theorem same_familyLaw_every_output (hσ : Density (Matrix.of σ)) (N M : ℕ) :
    haarChannel (U.tensorPower N) V (productPOVM d N) σ (estimate U ρ N) M (power ρ N) =
      entrywiseIntegral (familyLaw U ρ hd hρ N)
        (fun q => power (familyTheta U V ρ σ N q) M) :=
  same_common_law (U.tensorPower N) V (productPOVM d N) (power ρ N) σ
    (estimate U ρ N) (productPOVM_posSemidef hd N) (productPOVM_complete hd N)
    (power_density ρ hρ N) hσ M

omit [T2Space G] in
/-- Full stabilizer compact fibers, finite nearest choices and TRUE quantum
risk jointly remove the finite good-outcome/risk premises from this bound. -/
theorem same_familyError_sqrt_bound (hσ : Density (Matrix.of σ))
    (hH : FullStabilizerInclusion U V ρ σ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, 0 < N →
      familyError U V ρ σ hd hρ N ≤
        η + 2 * riskConstant d / (δ * Real.sqrt (N : ℝ)) := by
  obtain ⟨δ,hδ,hm⟩ := full_stabilizer_uniform_accuracy U V ρ σ hH hη
  refine ⟨δ,hδ,?_⟩
  intro N hN
  have hgood : ∀ g z, sourceError U ρ N g z < δ →
      distance (theta V σ (estimate U ρ N) g z) σ < η := by
    intro g z hz
    have h := hm g (estimate U ρ N z) hz
    have he : theta V σ (estimate U ρ N) g z = orbit V σ (g * estimate U ρ N z) := by
      apply Matrix.of.injective
      exact theta_orbit V σ (estimate U ρ N) g z
    simpa only [he] using h
  have hb := common_error_bound_from_source_risk (U.tensorPower N) V (productPOVM d N)
    (power ρ N) σ (estimate U ρ N) (productPOVM_posSemidef hd N)
    (productPOVM_complete hd N) (power_density ρ hρ N) hσ
    (sourceError U ρ N) (fun g z => coord_nonneg _ _) hη.le hδ hgood
    (actual_orbit_risk U ρ hd hρ hN)
  change error (commonLaw (U.tensorPower N) (productPOVM d N) (power ρ N)
    (productPOVM_posSemidef hd N) (power_density ρ hρ N))
    (commonTheta V σ (estimate U ρ N)) σ ≤ _
  simpa only [div_div, mul_comm (Real.sqrt (N : ℝ)) δ] using hb

omit [T2Space G] in
/-- Genuine NATURAL-family convergence for the SAME constructed law and
SAME h_(N,z), with no risk or accuracy claim at N=0. -/
theorem same_familyError_tendsto_zero (hσ : Density (Matrix.of σ))
    (hH : FullStabilizerInclusion U V ρ σ) :
    Tendsto (familyError U V ρ σ hd hρ) atTop (𝓝 0) := by
  apply tendsto_zero_of_uniform_sqrt_bound (familyError U V ρ σ hd hρ) (2 * riskConstant d)
    (familyError_nonneg U V ρ σ hd hρ)
  intro η hη
  exact same_familyError_sqrt_bound U V ρ σ hd hρ hσ hH hη

end Family
end C126ActualSameHaarLawAccuracyDraft

-- Ordinary exact-owner axiom audits.
