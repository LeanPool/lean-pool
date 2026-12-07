/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualSameHaarLawAccuracyDraft
public import LeanPool.CyclicCompressionKMS.C126ContinuousWholeCatalystSeparability

/-!
# Cyclic family under full stabilizer inclusion

The source is the original single-copy state rho on Fin d. Only the upstream
map consumes its (m + 1)-fold tensor power. The channel, return, covariance,
estimator accuracy, and convergence are derived from the stated inputs.
-/

@[expose] public section

noncomputable section
namespace C126ActualFullStabilizerCyclicFamilyDraft

open MeasureTheory Filter
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126TypedCyclicActualCovariance C126ContinuousExpectationBridge
open C126ContinuousLawPhysicalStates C126ContinuousCyclicCorrelation
open C126ContinuousWholeCatalystSeparability C126ChoiKrausRealization
open C126HaarChoiCoreDraft C126HaarOrbitDataDraft C126HaarCovarianceDraft
open C126FiniteICMeasurementDraft C126ActualICProductBornRiskDraft
open C126CompactOrbitAccuracyDraft C126ActualSameHaarLawAccuracyDraft
open scoped BigOperators Matrix ComplexOrder Topology Kronecker
attribute [local instance] Classical.propDecidable

-- Reinstall the EXACT finite-discrete instances used to define familyLaw.
/-- The discrete topology on samples of the full-stabilizer cyclic experiment. -/
local instance sampleTopology (d N : ℕ) : TopologicalSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleTopology d N
local instance sampleDiscrete (d N : ℕ) : DiscreteTopology (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleDiscrete d N
/-- The measurable structure on samples of the full-stabilizer cyclic experiment. -/
local instance sampleMeasurable (d N : ℕ) : MeasurableSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleMeasurable d N
local instance sampleBorel (d N : ℕ) : BorelSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleBorel d N

section Representation
variable {G A : Type} [Group G] [TopologicalSpace G]
  [Fintype A] [DecidableEq A]

/-- Ordinary unitary-valued homomorphism from the actual representation data.
Membership is the same pair of matrix identities as the accepted finite-index
pilot; no projective law or extra representation premise is introduced. -/
def unitaryHom (U : Rep G A) : G →* Matrix.unitaryGroup A ℂ where
  toFun g := ⟨U.matrix g, U.unitary g⟩
  map_one' := by
    apply Subtype.ext
    exact U.one
  map_mul' g h := by
    apply Subtype.ext
    exact U.mul g h

theorem unitaryHom_continuous (U : Rep G A) : Continuous (unitaryHom U) :=
  U.continuous.subtype_mk (fun g => U.unitary g)

end Representation

section Family
variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype T] [DecidableEq T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (σ : Mat T)

/-- The catalyst index of the cyclic protocol for a source of size `d` and target index type `T`. -/
abbrev Catalyst (d : ℕ) (T : Type) (m : ℕ) := Cat (Fin d) T m
/-- The target and source tensor-power basis pair indexing the Haar branch. -/
abbrev HaarIndex (d : ℕ) (T : Type) (m : ℕ) :=
  Basis T (m + 1) × Basis (Fin d) (m + 1)
/-- The Kraus label that selects either a shift slot or a Haar branch basis pair. -/
abbrev CyclicIndex (d : ℕ) (T : Type) (m : ℕ) :=
  Sum (Fin m) (HaarIndex d T m)

/-- Literal N=M=m+1 upstream map, with original source tensor representation. -/
def upstream (m : ℕ) :
    Mat (Basis (Fin d) (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)) :=
  haarChannel (U.tensorPower (m + 1)) V (productPOVM d (m + 1)) σ
    (estimate U ρ (m + 1)) (m + 1)

/-- The actual finite Kraus factorization of that integrated Choi matrix. -/
def upstreamKraus (m : ℕ) :
    HaarIndex d T m → Rect (Basis T (m + 1)) (Basis (Fin d) (m + 1)) :=
  choiKraus (integratedChoi normalizedHaar
    (C126HaarOrbitDataDraft.effect (U.tensorPower (m + 1)) (productPOVM d (m + 1)))
    (targets V σ (estimate U ρ (m + 1)) (m + 1)))

omit [T2Space G] in
theorem upstream_represents (m : ℕ) :
    Represents (upstreamKraus U V ρ σ m) (upstream U V ρ σ m) :=
  haarChannel_represents (U.tensorPower (m + 1)) V (productPOVM d (m + 1))
    σ (estimate U ρ (m + 1)) (m + 1)

omit [T2Space G] in
theorem upstream_complete (hd : 0 < d) (hσ : Density (Matrix.of σ)) (m : ℕ) :
    Complete (upstreamKraus U V ρ σ m) :=
  haarChannel_complete (U.tensorPower (m + 1)) V (productPOVM d (m + 1))
    σ (estimate U ρ (m + 1)) (productPOVM_posSemidef hd (m + 1))
    (productPOVM_complete hd (m + 1)) hσ (m + 1)

/-- The Kraus operators of the cyclic map, indexed by shift slots and Haar branch labels. -/
def cyclicKraus (m : ℕ) :
    CyclicIndex d T m → Rect (T × Catalyst d T m) (Fin d × Catalyst d T m) :=
  physicalKraus m (upstreamKraus U V ρ σ m)

/-- The actual typed direct-sum cyclic map on every complex input. -/
def cyclicMap (m : ℕ) (X : Mat (Fin d × Catalyst d T m)) :
    Mat (T × Catalyst d T m) := actualCyclicMap m (upstream U V ρ σ m) X

/-- The same map in the matrix-linear/Kraus type required by the later lift. -/
def cyclicChannel (m : ℕ) :
    Rect (Fin d × Catalyst d T m) (Fin d × Catalyst d T m) →ₗ[ℂ]
      Rect (T × Catalyst d T m) (T × Catalyst d T m) :=
  krausLinear (cyclicKraus U V ρ σ m)

omit [T2Space G] in
theorem cyclicChannel_eq_actual (m : ℕ)
    (X : Rect (Fin d × Catalyst d T m) (Fin d × Catalyst d T m)) :
    cyclicChannel U V ρ σ m X =
      Matrix.of (cyclicMap U V ρ σ m (Matrix.of.symm X)) :=
  (actualCyclicMap_eq_linear m (upstreamKraus U V ρ σ m)
    (upstream U V ρ σ m) (upstream_represents U V ρ σ m) X).symm

omit [T2Space G] in
theorem cyclicKraus_complete (hd : 0 < d) (hσ : Density (Matrix.of σ)) (m : ℕ) :
    Complete (cyclicKraus U V ρ σ m) := by
  convert physicalKraus_complete m (upstreamKraus U V ρ σ m)
    (upstream_complete U V ρ σ hd hσ m) using 1
  rfl

/-- The catalyst representation is built from actual U,V tensor/direct sums. -/
def catalystRep (m : ℕ) : Rep G (Catalyst d T m) where
  matrix g := Matrix.of (catalystAction (Matrix.of.symm (U.matrix g))
    (Matrix.of.symm (V.matrix g)) m)
  one := by
    rw [U.one, V.one]
    change Matrix.of (catalystAction (rawOne (Fin d)) (rawOne T) m) = 1
    rw [(actual_actions_rawOne (S := Fin d) (T := T) m).1, matrix_rawOne]
  mul g h := by
    rw [U.mul, V.mul]
    change Matrix.of (catalystAction
      (rawMul (Matrix.of.symm (U.matrix g)) (Matrix.of.symm (U.matrix h)))
      (rawMul (Matrix.of.symm (V.matrix g)) (Matrix.of.symm (V.matrix h))) m) = _
    rw [catalystAction_rawMul, matrix_rawMul]
  unitary g :=
    (actual_actions_unitary (Matrix.of.symm (U.matrix g))
      (Matrix.of.symm (V.matrix g)) (U.unitary g) (V.unitary g) m).2.1
  continuous := by
    have hc : Continuous (fun g => catalystAction (Matrix.of.symm (U.matrix g))
        (Matrix.of.symm (V.matrix g)) m) :=
      (actual_actions_continuous _ _ U.continuous V.continuous m).1
    exact continuous_matrix (fun a b =>
      (continuous_apply b).comp ((continuous_apply a).comp hc))

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem catalystRep_matrix (m : ℕ) (g : G) :
    (catalystRep U V m).matrix g =
      Matrix.of (catalystAction (Matrix.of.symm (U.matrix g))
        (Matrix.of.symm (V.matrix g)) m) := rfl

omit [T2Space G] in
theorem upstream_covariant (hd : 0 < d) (hσ : Density (Matrix.of σ))
    (m : ℕ) (g : G) (X : Mat (Basis (Fin d) (m + 1))) :
    upstream U V ρ σ m (ad (power (Matrix.of.symm (U.matrix g)) (m + 1)) X) =
      ad (power (Matrix.of.symm (V.matrix g)) (m + 1)) (upstream U V ρ σ m X) :=
  haarChannel_covariant (U.tensorPower (m + 1)) V (productPOVM d (m + 1))
    σ (estimate U ρ (m + 1)) (productPOVM_posSemidef hd (m + 1)) hσ (m + 1) g X

omit [T2Space G] in
/-- All complex inputs; source invariance and individual Kraus intertwiners
are unnecessary. This is covariance of the SAME actual cyclic map. -/
theorem cyclicMap_covariant (hd : 0 < d) (hσ : Density (Matrix.of σ))
    (m : ℕ) (g : G) (X : Mat (Fin d × Catalyst d T m)) :
    cyclicMap U V ρ σ m
        (ad (sourceAction (Matrix.of.symm (U.matrix g)) (Matrix.of.symm (V.matrix g)) m) X) =
      ad (targetAction (Matrix.of.symm (U.matrix g)) (Matrix.of.symm (V.matrix g)) m)
        (cyclicMap U V ρ σ m X) :=
  actualCyclicMap_covariance (Matrix.of.symm (U.matrix g)) (Matrix.of.symm (V.matrix g))
    m (upstream U V ρ σ m) (upstream_covariant U V ρ σ hd hσ m g) X

omit [T2Space G] in
/-- Exact matrix covariance type consumed by SubgroupCovariant in the lift. -/
theorem cyclicChannel_covariant (hd : 0 < d) (hσ : Density (Matrix.of σ))
    (m : ℕ) (g : G)
    (X : Rect (Fin d × Catalyst d T m) (Fin d × Catalyst d T m)) :
    cyclicChannel U V ρ σ m
        ((U.matrix g ⊗ₖ (catalystRep U V m).matrix g) * X *
          (U.matrix g ⊗ₖ (catalystRep U V m).matrix g)ᴴ) =
      (V.matrix g ⊗ₖ (catalystRep U V m).matrix g) * cyclicChannel U V ρ σ m X *
        (V.matrix g ⊗ₖ (catalystRep U V m).matrix g)ᴴ := by
  rw [cyclicChannel_eq_actual, cyclicChannel_eq_actual]
  change Matrix.of (cyclicMap U V ρ σ m
    (ad (sourceAction (Matrix.of.symm (U.matrix g)) (Matrix.of.symm (V.matrix g)) m)
      (Matrix.of.symm X))) =
    Matrix.of (ad
      (targetAction (Matrix.of.symm (U.matrix g)) (Matrix.of.symm (V.matrix g)) m)
      (cyclicMap U V ρ σ m (Matrix.of.symm X)))
  exact congrArg Matrix.of (cyclicMap_covariant U V ρ σ hd hσ m g (Matrix.of.symm X))

variable (hd : 0 < d) (hρ : Density (Matrix.of ρ))

local instance constructedLawProbability (N : ℕ) :
    IsProbabilityMeasure (familyLaw U ρ hd hρ N) :=
  familyLaw_probability U ρ hd hρ N

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem theta_entries_continuous (N : ℕ) (a b : T) :
    Continuous (fun q => familyTheta U V ρ σ N q a b) :=
  (continuous_apply b).comp
    ((continuous_apply a).comp (familyTheta_continuous U V ρ σ N))

omit [T2Space G] in
/-- Exactly the all-M theorem at N=M=m+1, never a new output-law premise. -/
theorem upstream_same_law (hσ : Density (Matrix.of σ)) (m : ℕ) :
    upstream U V ρ σ m (power ρ (m + 1)) =
      entrywiseIntegral (familyLaw U ρ hd hρ (m + 1))
        (fun q => power (familyTheta U V ρ σ (m + 1) q) (m + 1)) :=
  same_familyLaw_every_output U V ρ σ hd hρ hσ (m + 1) (m + 1)

/-- The catalyst formed from the source and target powers under the common Haar sampling law. -/
def catalystState (m : ℕ) : Mat (Catalyst d T m) :=
  lawTau (familyLaw U ρ hd hρ (m + 1)) ρ (familyTheta U V ρ σ (m + 1)) m

/-- The entrywise mean of the target estimator under the common Haar sampling law. -/
def emittedMean (m : ℕ) : Mat T :=
  entrywiseIntegral (familyLaw U ρ hd hρ (m + 1)) (familyTheta U V ρ σ (m + 1))

/-- Actual output on ORIGINAL rho tensor the finite catalyst state. -/
def jointOutput (m : ℕ) : Mat (T × Catalyst d T m) :=
  cyclicMap U V ρ σ m (tensor ρ (catalystState U V ρ σ hd hρ m))

/-- The trace distance from the true joint output to the target tensored with the catalyst. -/
def targetError (m : ℕ) : ℝ :=
  distance (jointOutput U V ρ σ hd hρ m) (tensor σ (catalystState U V ρ σ hd hρ m))

/-- The trace distance from the true joint output to its emitted marginal tensored with the
catalyst. -/
def correlationError (m : ℕ) : ℝ :=
  distance (jointOutput U V ρ σ hd hρ m)
    (tensor (rightTrace (jointOutput U V ρ σ hd hρ m)) (catalystState U V ρ σ hd hρ m))

/-- The trace distance from the emitted marginal to the desired target. -/
def emittedError (m : ℕ) : ℝ :=
  distance (rightTrace (jointOutput U V ρ σ hd hρ m)) σ

omit [T2Space G] in
theorem catalystState_density (hσ : Density (Matrix.of σ)) (m : ℕ) :
    Density (Matrix.of (catalystState U V ρ σ hd hρ m)) :=
  (compact_law_states (familyLaw U ρ hd hρ (m + 1)) ρ
    (familyTheta U V ρ σ (m + 1)) (theta_entries_continuous U V ρ σ (m + 1))
    hρ (familyTheta_density U V ρ σ hσ (m + 1)) m).1

omit [T2Space G] in
/-- The public physical endpoint instantiated with literal original-source
types, the actual Choi Kraus, the actual probability and the SAME law. -/
theorem actual_physical_bounds (hσ : Density (Matrix.of σ)) (m : ℕ) :
    Complete (cyclicKraus U V ρ σ m) ∧
      (∀ (W : Type) [Fintype W],
        ∀ (Z : Rect (W × (Fin d × Catalyst d T m)) (W × (Fin d × Catalyst d T m))),
          Density Z → Density (amplify
            (fun X => Matrix.of (cyclicMap U V ρ σ m (Matrix.of.symm X))) Z)) ∧
      Density (Matrix.of (jointOutput U V ρ σ hd hρ m)) ∧
      leftTrace (jointOutput U V ρ σ hd hρ m) = catalystState U V ρ σ hd hρ m ∧
      rightTrace (jointOutput U V ρ σ hd hρ m) = emittedMean U V ρ σ hd hρ m ∧
      targetError U V ρ σ hd hρ m ≤ familyError U V ρ σ hd hρ (m + 1) ∧
      correlationError U V ρ σ hd hρ m ≤ 2 * familyError U V ρ σ hd hρ (m + 1) :=
  by
  have h := actual_cyclic_physical_bounds (familyLaw U ρ hd hρ (m + 1)) ρ
    (familyTheta U V ρ σ (m + 1)) σ (theta_entries_continuous U V ρ σ (m + 1))
    hρ (familyTheta_density U V ρ σ hσ (m + 1)) hσ m
    (upstreamKraus U V ρ σ m) (upstream U V ρ σ m)
    (upstream_represents U V ρ σ m) (upstream_complete U V ρ σ hd hσ m)
    (upstream_same_law U V ρ σ hd hρ hσ m)
  refine ⟨cyclicKraus_complete U V ρ σ hd hσ m, ?_⟩
  convert h.2 using 1 <;> rfl

omit [T2Space G] in
theorem whole_catalyst_return (hσ : Density (Matrix.of σ)) (m : ℕ) :
    leftTrace (jointOutput U V ρ σ hd hρ m) = catalystState U V ρ σ hd hρ m :=
  (actual_physical_bounds U V ρ σ hd hρ hσ m).2.2.2.1

omit [T2Space G] in
theorem emitted_mean (hσ : Density (Matrix.of σ)) (m : ℕ) :
    rightTrace (jointOutput U V ρ σ hd hρ m) = emittedMean U V ρ σ hd hρ m :=
  (actual_physical_bounds U V ρ σ hd hρ hσ m).2.2.2.2.1

omit [T2Space G] in
theorem emittedError_le (hσ : Density (Matrix.of σ)) (m : ℕ) :
    emittedError U V ρ σ hd hρ m ≤ familyError U V ρ σ hd hρ (m + 1) := by
  unfold emittedError
  rw [emitted_mean U V ρ σ hd hρ hσ m]
  exact div_le_div_of_nonneg_right
    (mean_reference_bound (familyLaw U ρ hd hρ (m + 1))
      actual_normContinuous actual_dualMax actual_dualBound
      (familyTheta U V ρ σ (m + 1)) (theta_entries_continuous U V ρ σ (m + 1)) σ)
    (by norm_num : (0 : ℝ) ≤ 2)

omit [T2Space G] in
theorem targetError_le (hσ : Density (Matrix.of σ)) (m : ℕ) :
    targetError U V ρ σ hd hρ m ≤ familyError U V ρ σ hd hρ (m + 1) :=
  (actual_physical_bounds U V ρ σ hd hρ hσ m).2.2.2.2.2.1

omit [T2Space G] in
theorem correlationError_le (hσ : Density (Matrix.of σ)) (m : ℕ) :
    correlationError U V ρ σ hd hρ m ≤ 2 * familyError U V ρ σ hd hρ (m + 1) :=
  (actual_physical_bounds U V ρ σ hd hρ hσ m).2.2.2.2.2.2

omit [T2Space G] in
/-- Same Kraus/channel on the actual input, in the later lift's matrix type. -/
theorem cyclicChannel_on_product (m : ℕ) :
    cyclicChannel U V ρ σ m
      (Matrix.of ρ ⊗ₖ Matrix.of (catalystState U V ρ σ hd hρ m)) =
        Matrix.of (jointOutput U V ρ σ hd hρ m) := by
  rw [cyclicChannel_eq_actual]
  rfl

omit [T2Space G] in
/-- The supplied whole-catalyst theorem is invoked with the SAME finite
Kraus, linear map, law and hLaw. Separability is finite convex hull, not an
assumed closure property and not a claim of classicality or zero discord. -/
theorem actual_output_separable (hσ : Density (Matrix.of σ)) (m : ℕ) :
    Separable (jointOutput U V ρ σ hd hρ m) := by
  have hs := (actual_cyclic_physical_separable
    (familyLaw U ρ hd hρ (m + 1)) ρ (familyTheta U V ρ σ (m + 1))
    (theta_entries_continuous U V ρ σ (m + 1)) hρ
    (familyTheta_density U V ρ σ hσ (m + 1)) m
    (upstreamKraus U V ρ σ m) (upstream U V ρ σ m)
    (upstream_represents U V ρ σ m) (upstream_complete U V ρ σ hd hσ m)
    (upstream_same_law U V ρ σ hd hρ hσ m)).2
  rw [physicalCyclicMap_eq_actualCyclicMap m (upstreamKraus U V ρ σ m)
    (upstream U V ρ σ m) (upstream_represents U V ρ σ m)] at hs
  simp only [Equiv.symm_apply_apply] at hs
  dsimp only [jointOutput, cyclicMap, catalystState]
  convert hs using 1

omit [T2Space G] in
theorem familyError_succ_tendsto_zero (hσ : Density (Matrix.of σ))
    (hH : FullStabilizerInclusion U V ρ σ) :
    Tendsto (fun m : ℕ => familyError U V ρ σ hd hρ (m + 1)) atTop (𝓝 0) := by
  have hshift : Tendsto (fun m : ℕ => m + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with m hm
    omega
  exact (same_familyError_tendsto_zero U V ρ σ hd hρ hσ hH).comp hshift

omit [T2Space G] in
/-- Actual, dimension-varying output error converges as a REAL scalar family.
The accuracy theorem supplies the upper sequence. -/
theorem targetError_tendsto_zero (hσ : Density (Matrix.of σ))
    (hH : FullStabilizerInclusion U V ρ σ) :
    Tendsto (targetError U V ρ σ hd hρ) atTop (𝓝 0) := by
  have he := familyError_succ_tendsto_zero U V ρ σ hd hρ hσ hH
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun m =>
      ha.trans_le (distance_nonneg _ _))
  · intro b hb
    filter_upwards [he.eventually (gt_mem_nhds hb)] with m hm
    exact (targetError_le U V ρ σ hd hρ hσ m).trans_lt hm

omit [T2Space G] in
theorem correlationError_tendsto_zero (hσ : Density (Matrix.of σ))
    (hH : FullStabilizerInclusion U V ρ σ) :
    Tendsto (correlationError U V ρ σ hd hρ) atTop (𝓝 0) := by
  have he := familyError_succ_tendsto_zero U V ρ σ hd hρ hσ hH
  have htwo : Tendsto (fun m : ℕ => 2 * familyError U V ρ σ hd hρ (m + 1))
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using he.const_mul 2
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun m =>
      ha.trans_le (distance_nonneg _ _))
  · intro b hb
    filter_upwards [htwo.eventually (gt_mem_nhds hb)] with m hm
    exact (correlationError_le U V ρ σ hd hρ hσ m).trans_lt hm

omit [T2Space G] in
theorem emittedError_tendsto_zero (hσ : Density (Matrix.of σ))
    (hH : FullStabilizerInclusion U V ρ σ) :
    Tendsto (emittedError U V ρ σ hd hρ) atTop (𝓝 0) := by
  have he := familyError_succ_tendsto_zero U V ρ σ hd hρ hσ hH
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun m =>
      ha.trans_le (distance_nonneg _ _))
  · intro b hb
    filter_upwards [he.eventually (gt_mem_nhds hb)] with m hm
    exact (emittedError_le U V ρ σ hd hρ hσ m).trans_lt hm

end Family
end C126ActualFullStabilizerCyclicFamilyDraft

-- Ordinary exact-owner axiom audits.
