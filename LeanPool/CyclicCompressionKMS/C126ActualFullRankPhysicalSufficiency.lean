/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualFiniteSampleExactSeed
public import LeanPool.CyclicCompressionKMS.C126ActualMeanPointwiseConvergence
public import LeanPool.CyclicCompressionKMS.C126ActualCorrectedRisk
public import LeanPool.CyclicCompressionKMS.C126ActualFullStabilizerCyclicFamilyDraft

/-!
Qualitative full-rank exact achievability for the literal accepted cyclic
model, on an arbitrary compact group. The source density need not be faithful.
The sufficient symmetry assumption is inclusion of the FULL source stabilizer.

The source-only Haar/IC law is unchanged by the preparation correction. Actual
pointwise convergence gives a near-identity restricted mean; the DRE2 inverse
then constructs a physical fixed seed whose actual mean is exactly sigma.
Corrected orbit risk, rather than mean bias alone, controls the actual output's
distance from sigma tensor the ENTIRE returned catalyst. The exposed channel,
finite Kraus family, representations, catalyst and joint are the same accepted
typed objects. No rate, resource polynomial, necessity or boundary-target
classification is claimed.
-/

@[expose] public section

noncomputable section
namespace C126ActualFullRankPhysicalSufficiency

open MeasureTheory Filter Matrix
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126CompactOrbitAccuracyDraft
open C126ContinuousCyclicCorrelation C126ContinuousWholeCatalystSeparability
open C126ActualSameHaarLawAccuracyDraft C126ActualSeedMeanInvariantSpace
open C126ActualFiniteSampleExactSeed C126ActualMeanPointwiseConvergence
open C126ActualCorrectedRisk C126ActualFullStabilizerCyclicFamilyDraft
open C126TraceNormCore C126RestrictedTraceNormInverse
open scoped Matrix ComplexOrder MatrixOrder Topology Kronecker

attribute [local instance] Classical.propDecidable

/-- The discrete topology on the sample space for the full-rank protocol. -/
local instance sampleTopology (d N : ℕ) : TopologicalSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleTopology d N
local instance sampleDiscrete (d N : ℕ) : DiscreteTopology (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleDiscrete d N
/-- The measurable structure on the sample space for the full-rank protocol. -/
local instance sampleMeasurable (d N : ℕ) : MeasurableSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleMeasurable d N
local instance sampleBorel (d N : ℕ) : BorelSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleBorel d N

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype T]
-- Use the same classical equality instance as the accepted finite-sample seed.
-- No decidable-equality choice is a mathematical hypothesis.
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (hd : 0 < d) (hρ : Density (Matrix.of ρ))

omit [T2Space G] in
/-- The generic physical bound uses the corrected preparation and the original
reference separately. It is the FIRST bound, with no extra factor of two. -/
theorem corrected_joint_reference_bound (ν σ : Mat T)
    (hν : Density (Matrix.of ν)) (hσ : Density (Matrix.of σ)) (m : ℕ) :
    distance (jointOutput U V ρ ν hd hρ m)
        (tensor σ (catalystState U V ρ ν hd hρ m)) ≤
      error (familyLaw U ρ hd hρ (m + 1))
        (familyTheta U V ρ ν (m + 1)) σ := by
  let := familyLaw_probability U ρ hd hρ (m + 1)
  have h := actual_cyclic_physical_bounds (familyLaw U ρ hd hρ (m + 1)) ρ
    (familyTheta U V ρ ν (m + 1)) σ (theta_entries_continuous U V ρ ν (m + 1))
    hρ (familyTheta_density U V ρ ν hν (m + 1)) hσ m
    (upstreamKraus U V ρ ν m) (upstream U V ρ ν m)
    (upstream_represents U V ρ ν m) (upstream_complete U V ρ ν hd hν m)
    (upstream_same_law U V ρ ν hd hρ hν m)
  exact h.2.2.2.2.2.1

omit [T2Space G] in
/-- At some actual sample size N=m+1, the exact corrected seed is physical,
fixed by the full source stabilizer, and has arbitrarily small genuine risk
relative to sigma. No desired physicalness, exactness or small-risk premise
is supplied. The fixed choice kappa=1/2 suffices. -/
theorem exists_exact_seed_small_risk (σ : Mat T)
    (hσ : Density (Matrix.of σ)) (hσfull : (Matrix.of σ).PosDef)
    (hfixed : FullStabilizerInclusion U V ρ σ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (ν : Mat T),
      Density (Matrix.of ν) ∧ (Matrix.of ν).PosDef ∧ IsUnit (Matrix.of ν) ∧
      FullStabilizerInclusion U V ρ ν ∧
      familyMean U V ρ hd hρ (m + 1) ν = σ ∧
      error (familyLaw U ρ hd hρ (m + 1))
        (familyTheta U V ρ ν (m + 1)) σ < δ := by
  obtain ⟨lam, hlam, hmargin⟩ :=
    positiveDefinite_density_has_spectral_margin (Matrix.of σ) hσ hσfull
  have hshift : Tendsto (fun m : ℕ => m + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with m hm
    omega
  have hnear := hshift.eventually
    (eventually_familyMean_nearIdentity U V ρ hd hρ (1 / 2) (by norm_num))
  have he := familyError_succ_tendsto_zero U V ρ σ hd hρ hσ hfixed
  have hε : 0 < min (lam / 2) (δ / 3) := by positivity
  have hsmall := he.eventually (gt_mem_nhds hε)
  obtain ⟨m, hmnear, hmerror⟩ := (hnear.and hsmall).exists
  let e := familyError U V ρ σ hd hρ (m + 1)
  let b := traceNorm (familyMean U V ρ hd hρ (m + 1) σ - σ) / 2
  have hb : b ≤ e := by
    have h := familyMean_residual_le U V ρ hd hρ (m + 1) σ
    dsimp only [b, e]
    linarith only [h]
  have helm : e < lam / 2 := hmerror.trans_le (min_le_left _ _)
  have heδ : e < δ / 3 := hmerror.trans_le (min_le_right _ _)
  have hdiv (x : ℝ) : x / (1 - (1 / 2 : ℝ)) = 2 * x := by ring
  have hcorrection : b / (1 - (1 / 2 : ℝ)) < lam := by
    rw [hdiv]
    linarith only [hb, helm]
  obtain ⟨ν, hν, hνfull, hνunit, hνfixed, hνmean, hνbound⟩ :=
    exists_fullRank_exact_seed U V ρ hd hρ (m + 1) σ hσ hfixed
      (1 / 2) lam (by norm_num) (by norm_num) hmnear hmargin hcorrection
  have hc : traceNorm (ν - σ) / 2 ≤ 2 * e := by
    change traceNorm (ν - σ) / 2 ≤ b / (1 - (1 / 2 : ℝ)) at hνbound
    rw [hdiv] at hνbound
    linarith only [hνbound, hb]
  refine ⟨m, ν, hν, hνfull, hνunit, hνfixed, hνmean, ?_⟩
  have hrisk := family_corrected_risk_le_of_distance_bound U V ρ hd hρ
    (m + 1) ν σ (2 * e) hc
  change error _ _ _ ≤ e + 2 * e at hrisk
  linarith only [hrisk, heδ]

omit [T2Space G] in
/-- The actual finite Kraus map is completely positive on every finite
reference, for arbitrary positive inputs; no selected-input substitute is used. -/
theorem cyclicChannel_completely_positive (ν : Mat T) (m : ℕ)
    (W : Type) [Finite W]
    (Z : Rect (W × (Fin d × Catalyst d T m)) (W × (Fin d × Catalyst d T m)))
    (hZ : Z.PosSemidef) :
    (amplify (cyclicChannel U V ρ ν m) Z).PosSemidef :=
  amplify_applyKraus_posSemidef (cyclicKraus U V ρ ν m) Z hZ

omit [T2Space G] in
include hd in
/-- Trace preservation holds on every complex input of the SAME typed map. -/
theorem cyclicChannel_trace (ν : Mat T) (hν : Density (Matrix.of ν)) (m : ℕ)
    (X : Rect (Fin d × Catalyst d T m) (Fin d × Catalyst d T m)) :
    Matrix.trace (cyclicChannel U V ρ ν m X) = Matrix.trace X :=
  applyKraus_trace (cyclicKraus U V ρ ν m)
    (cyclicKraus_complete U V ρ ν hd hν m) X

omit [T2Space G] in
/-- FULL-RANK qualitative sufficient achievability for arbitrary compact G.
The ordinary source state may be nonfaithful. For every delta>0, one actual
finite catalyst and one corrected physical seed give an all-input CPTP,
G-covariant literal cyclic channel. Its actual output is a finite separable
state, emits sigma EXACTLY, returns the ENTIRE catalyst EXACTLY, and is within
delta of sigma tensor that SAME catalyst. This is a sufficiency theorem only. -/
theorem fullRank_exact_physical_achievability (σ : Mat T)
    (hσ : Density (Matrix.of σ)) (hσfull : (Matrix.of σ).PosDef)
    (hfixed : FullStabilizerInclusion U V ρ σ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (ν : Mat T),
      Density (Matrix.of ν) ∧ (Matrix.of ν).PosDef ∧ IsUnit (Matrix.of ν) ∧
      FullStabilizerInclusion U V ρ ν ∧
      familyMean U V ρ hd hρ (m + 1) ν = σ ∧
      Density (Matrix.of (catalystState U V ρ ν hd hρ m)) ∧
      Complete (cyclicKraus U V ρ ν m) ∧
      (∀ (W : Type) [Fintype W],
        ∀ (Z : Rect (W × (Fin d × Catalyst d T m)) (W × (Fin d × Catalyst d T m))),
          Z.PosSemidef → (amplify (cyclicChannel U V ρ ν m) Z).PosSemidef) ∧
      (∀ X : Rect (Fin d × Catalyst d T m) (Fin d × Catalyst d T m),
        Matrix.trace (cyclicChannel U V ρ ν m X) = Matrix.trace X) ∧
      (∀ (g : G) (X : Rect (Fin d × Catalyst d T m) (Fin d × Catalyst d T m)),
        cyclicChannel U V ρ ν m
            ((U.matrix g ⊗ₖ (catalystRep U V m).matrix g) * X *
              (U.matrix g ⊗ₖ (catalystRep U V m).matrix g)ᴴ) =
          (V.matrix g ⊗ₖ (catalystRep U V m).matrix g) * cyclicChannel U V ρ ν m X *
            (V.matrix g ⊗ₖ (catalystRep U V m).matrix g)ᴴ) ∧
      (∀ X : Rect (Fin d × Catalyst d T m) (Fin d × Catalyst d T m),
        cyclicChannel U V ρ ν m X = Matrix.of (cyclicMap U V ρ ν m (Matrix.of.symm X))) ∧
      cyclicChannel U V ρ ν m
          (Matrix.of ρ ⊗ₖ Matrix.of (catalystState U V ρ ν hd hρ m)) =
        Matrix.of (jointOutput U V ρ ν hd hρ m) ∧
      Density (Matrix.of (jointOutput U V ρ ν hd hρ m)) ∧
      leftTrace (jointOutput U V ρ ν hd hρ m) = catalystState U V ρ ν hd hρ m ∧
      rightTrace (jointOutput U V ρ ν hd hρ m) = σ ∧
      Separable (jointOutput U V ρ ν hd hρ m) ∧
      distance (jointOutput U V ρ ν hd hρ m)
        (tensor σ (catalystState U V ρ ν hd hρ m)) < δ := by
  obtain ⟨m, ν, hν, hνfull, hνunit, hνfixed, hνmean, hrisk⟩ :=
    exists_exact_seed_small_risk U V ρ hd hρ σ hσ hσfull hfixed δ hδ
  have hphys := actual_physical_bounds U V ρ ν hd hρ hν m
  have hemit : rightTrace (jointOutput U V ρ ν hd hρ m) = σ := by
    rw [emitted_mean U V ρ ν hd hρ hν m]
    exact hνmean
  refine ⟨m, ν, hν, hνfull, hνunit, hνfixed, hνmean,
    catalystState_density U V ρ ν hd hρ hν m,
    cyclicKraus_complete U V ρ ν hd hν m,
    (fun W _ Z hZ => cyclicChannel_completely_positive U V ρ ν m W Z hZ),
    cyclicChannel_trace U V ρ hd ν hν m,
    cyclicChannel_covariant U V ρ ν hd hν m,
    cyclicChannel_eq_actual U V ρ ν m,
    cyclicChannel_on_product U V ρ ν hd hρ m,
    hphys.2.2.1, whole_catalyst_return U V ρ ν hd hρ hν m, hemit,
    actual_output_separable U V ρ ν hd hρ hν m, ?_⟩
  exact (corrected_joint_reference_bound U V ρ hd hρ ν σ hν hσ m).trans_lt hrisk

end C126ActualFullRankPhysicalSufficiency
