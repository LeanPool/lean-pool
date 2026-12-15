/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualFullStabilizerCyclicFamilyDraft

/-!
Actual seed-variable mean for the source-only IC/Haar family.
The probability and estimator are the accepted familyLaw and estimate, both
independent of the preparation seed, target representation and output count.
No mean-preservation, invariant-output, convergence or desired-channel premise
is used. The full-source-stabilizer result uses the same density-free
integrand shift/left-Haar substitution as accepted physical covariance.
-/

@[expose] public section

noncomputable section
namespace C126ActualSeedMeanInvariantSpace

open MeasureTheory Filter
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126TypedCyclicActualCovariance C126ContinuousExpectationBridge
open C126ContinuousLawPhysicalStates C126ContinuousCyclicCorrelation
open C126HaarChoiCoreDraft C126HaarOrbitDataDraft C126HaarCovarianceDraft
open C126WeightedCommonLawDraft C126CompactOrbitAccuracyDraft
open C126FiniteICMeasurementDraft C126ActualICProductBornRiskDraft
open C126ActualSameHaarLawAccuracyDraft C126ChoiKrausRealization
open scoped BigOperators Matrix ComplexOrder Topology
attribute [local instance] Classical.propDecidable

/-- The discrete sample topology used to construct the target-seed mean. -/
local instance sampleTopology (d N : ℕ) : TopologicalSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleTopology d N
local instance sampleDiscrete (d N : ℕ) : DiscreteTopology (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleDiscrete d N
/-- The measurable structure on samples used to construct the target-seed mean. -/
local instance sampleMeasurable (d N : ℕ) : MeasurableSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleMeasurable d N
local instance sampleBorel (d N : ℕ) : BorelSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleBorel d N

section Conjugation
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Fintype A] [DecidableEq A]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem orbit_add (V : Rep G A) (X Y : Mat A) (g : G) :
    orbit V (X + Y) g = orbit V X g + orbit V Y g := by
  apply Matrix.of.injective
  change V.matrix g * (Matrix.of X + Matrix.of Y) * (V.matrix g)ᴴ =
    V.matrix g * Matrix.of X * (V.matrix g)ᴴ + V.matrix g * Matrix.of Y * (V.matrix g)ᴴ
  simp only [Matrix.mul_add, Matrix.add_mul]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem orbit_smul (V : Rep G A) (c : ℂ) (X : Mat A) (g : G) :
    orbit V (c • X) g = c • orbit V X g := by
  apply Matrix.of.injective
  change V.matrix g * (c • Matrix.of X) * (V.matrix g)ᴴ =
    c • (V.matrix g * Matrix.of X * (V.matrix g)ᴴ)
  simp only [Matrix.mul_smul, Matrix.smul_mul]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem orbit_real_smul (V : Rep G A) (c : ℝ) (X : Mat A) (g : G) :
    orbit V (c • X) g = c • orbit V X g := by
  have he (Z : Mat A) : (c : ℂ) • Z = c • Z := by
    funext i j
    change (c : ℂ) * Z i j = c • Z i j
    rw [Complex.real_smul]
  simpa only [he] using orbit_smul V (c : ℂ) X g

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem orbit_trace (V : Rep G A) (X : Mat A) (g : G) :
    tr (orbit V X g) = tr X := by
  change Matrix.trace (V.matrix g * Matrix.of X * (V.matrix g)ᴴ) = Matrix.trace (Matrix.of X)
  rw [Matrix.trace_mul_cycle, (V.unitary g).1, Matrix.one_mul]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem orbit_hermitian (V : Rep G A) (X : Mat A)
    (hX : (Matrix.of X).IsHermitian) (g : G) :
    (Matrix.of (orbit V X g)).IsHermitian := by
  change (V.matrix g * Matrix.of X * (V.matrix g)ᴴ).IsHermitian
  unfold Matrix.IsHermitian at hX ⊢
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX, Matrix.mul_assoc]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem orbit_rawOne (V : Rep G A) (g : G) : orbit V (rawOne A) g = rawOne A := by
  apply Matrix.of.injective
  change V.matrix g * 1 * (V.matrix g)ᴴ = 1
  rw [Matrix.mul_one, (V.unitary g).2]

end Conjugation

section Mean
variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype T] [DecidableEq T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (hd : 0 < d) (hρ : Density (Matrix.of ρ))

local instance familyProbability (N : ℕ) : IsProbabilityMeasure (familyLaw U ρ hd hρ N) :=
  familyLaw_probability U ρ hd hρ N

/-- Literal accepted source-only probability integral, now variable in every
complex seed matrix. In particular no physicalness premise is needed here. -/
def familyMean (N : ℕ) (X : Mat T) : Mat T :=
  entrywiseIntegral (familyLaw U ρ hd hρ N) (familyTheta U V ρ X N)

omit [T2Space G] in
theorem familyTheta_entry_integrable (N : ℕ) (X : Mat T) (a b : T) :
    Integrable (fun q => familyTheta U V ρ X N q a b) (familyLaw U ρ hd hρ N) :=
  integrable_of_compact_continuous _ _
    ((continuous_apply b).comp ((continuous_apply a).comp
      (familyTheta_continuous U V ρ X N)))

omit [T2Space G] in
theorem familyMean_add (N : ℕ) (X Y : Mat T) :
    familyMean U V ρ hd hρ N (X + Y) =
      familyMean U V ρ hd hρ N X + familyMean U V ρ hd hρ N Y := by
  funext a b
  change (∫ q, familyTheta U V ρ (X + Y) N q a b ∂familyLaw U ρ hd hρ N) = _
  have htheta : familyTheta U V ρ (X + Y) N =
      fun q => familyTheta U V ρ X N q + familyTheta U V ρ Y N q := by
    funext ⟨g,z⟩
    simp only [familyTheta_orbit, orbit_add]
  rw [htheta]
  exact integral_add (familyTheta_entry_integrable U V ρ hd hρ N X a b)
    (familyTheta_entry_integrable U V ρ hd hρ N Y a b)

omit [T2Space G] in
theorem familyMean_smul (N : ℕ) (c : ℂ) (X : Mat T) :
    familyMean U V ρ hd hρ N (c • X) = c • familyMean U V ρ hd hρ N X := by
  funext a b
  change (∫ q, familyTheta U V ρ (c • X) N q a b ∂familyLaw U ρ hd hρ N) = _
  have htheta : familyTheta U V ρ (c • X) N =
      fun q => c • familyTheta U V ρ X N q := by
    funext ⟨g,z⟩
    simp only [familyTheta_orbit, orbit_smul]
  rw [htheta]
  exact integral_smul c _

/-- Genuine complex linearity of the actual mean, not an algebraic extension
of an integral on possibly nonintegrable functions. -/
def familyMeanLinear (N : ℕ) : Mat T →ₗ[ℂ] Mat T where
  toFun := familyMean U V ρ hd hρ N
  map_add' := familyMean_add U V ρ hd hρ N
  map_smul' := familyMean_smul U V ρ hd hρ N

/-- The target-seed mean acting linearly over real scalars. -/
def familyMeanReal (N : ℕ) : Mat T →ₗ[ℝ] Mat T :=
  (familyMeanLinear U V ρ hd hρ N).restrictScalars ℝ

omit [T2Space G] in
theorem familyMean_trace (N : ℕ) (X : Mat T) :
    tr (familyMean U V ρ hd hρ N X) = tr X := by
  rw [familyMean, tr_entrywiseIntegral _ _
    (familyTheta_entry_integrable U V ρ hd hρ N X)]
  have htr : (fun q => tr (familyTheta U V ρ X N q)) = fun _ => tr X := by
    funext ⟨g,z⟩
    rw [familyTheta_orbit, orbit_trace]
  rw [htr]
  simp

omit [T2Space G] in
theorem familyMean_hermitian (N : ℕ) (X : Mat T)
    (hX : (Matrix.of X).IsHermitian) :
    (Matrix.of (familyMean U V ρ hd hρ N X)).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  change star (∫ q, familyTheta U V ρ X N q b a ∂familyLaw U ρ hd hρ N) =
    ∫ q, familyTheta U V ρ X N q a b ∂familyLaw U ρ hd hρ N
  change (starRingEnd ℂ) (∫ q, familyTheta U V ρ X N q b a ∂familyLaw U ρ hd hρ N) = _
  rw [← integral_conj]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro ⟨g,z⟩
  change star (familyTheta U V ρ X N (g,z) b a) = familyTheta U V ρ X N (g,z) a b
  rw [familyTheta_orbit]
  exact (orbit_hermitian V X hX _).apply a b

omit [T2Space G] in
theorem familyMean_unital (N : ℕ) :
    familyMean U V ρ hd hρ N (rawOne T) = rawOne T := by
  have htheta : familyTheta U V ρ (rawOne T) N = fun _ => rawOne T := by
    funext ⟨g,z⟩
    rw [familyTheta_orbit, orbit_rawOne]
  funext a b
  change (∫ q, familyTheta U V ρ (rawOne T) N q a b ∂familyLaw U ρ hd hρ N) = _
  rw [htheta]
  simp

omit [T2Space G] in
theorem familyMean_density (N : ℕ) (X : Mat T) (hX : Density (Matrix.of X)) :
    Density (Matrix.of (familyMean U V ρ hd hρ N X)) :=
  entrywiseIntegral_density _ _ (familyTheta_entry_integrable U V ρ hd hρ N X)
    (familyTheta_density U V ρ X hX N)

omit [T2Space G] in
/-- Equality to the accepted Haar branch integral for arbitrary complex seeds.
This is the same formula that proves the physical common-law identity, but
its mean (one-copy) version requires no PSD or density premise on X. -/
theorem familyMean_weighted (N : ℕ) (X : Mat T) (a b : T) :
    familyMean U V ρ hd hρ N X a b =
      ∫ g, ∑ z : Sample d N,
        pair (effect (U.tensorPower N) (productPOVM d N) g z) (Matrix.of (power ρ N)) *
          theta V X (estimate U ρ N) g z a b ∂normalizedHaar := by
  change (∫ q, commonTheta V X (estimate U ρ N) q a b
    ∂law normalizedHaar (C126WeightedCommonLawDraft.bornWeight
      (U.tensorPower N) (productPOVM d N) (power ρ N)
      (productPOVM_posSemidef hd N) (power_density ρ hρ N))) = _
  rw [law_integral normalizedHaar _
    (bornWeight_continuous (U.tensorPower N) (productPOVM d N) (power ρ N)
      (productPOVM_posSemidef hd N) (power_density ρ hρ N))
    (C126WeightedCommonLawDraft.bornWeight_sum (U.tensorPower N) (productPOVM d N)
      (power ρ N) (productPOVM_posSemidef hd N) (power_density ρ hρ N)
      (productPOVM_complete hd N)) _
    (commonTheta_continuous V X (estimate U ρ N) a b)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  apply Finset.sum_congr rfl
  intro z _
  rw [C126WeightedCommonLawDraft.bornWeight_complex]
  rfl

/-- The accepted physical all-input covariance integrand at output count one,
with the inessential tensor unit removed. It is valid at every complex seed. -/
def meanIntegrand (N : ℕ) (X : Mat T) (g : G) : Mat T :=
  Matrix.of.symm (∑ z : Sample d N,
    pair (effect (U.tensorPower N) (productPOVM d N) g z) (Matrix.of (power ρ N)) •
      Matrix.of (theta V X (estimate U ρ N) g z))

omit [T2Space G] in
theorem familyMean_integrand (N : ℕ) (X : Mat T) :
    familyMean U V ρ hd hρ N X =
      entrywiseIntegral normalizedHaar (meanIntegrand U V ρ N X) := by
  funext a b
  rw [familyMean_weighted]
  change _ = ∫ g, meanIntegrand U V ρ N X g a b ∂normalizedHaar
  simp only [meanIntegrand, Matrix.of_symm_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

omit [T2Space G] in
theorem meanIntegrand_entry_integrable (N : ℕ) (X : Mat T) (a b : T) :
    Integrable (fun g => meanIntegrand U V ρ N X g a b) normalizedHaar := by
  apply integrable_of_compact_continuous
  simp only [meanIntegrand, Matrix.of_symm_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  apply continuous_finsetSum
  intro z _
  apply Continuous.mul
  · unfold pair
    exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _
      (fun j _ => ((effect_continuous (U.tensorPower N) (productPOVM d N) z).matrix_elem j i).mul
        continuous_const))
  · exact (theta_continuous V X (estimate U ρ N) z).matrix_elem a b

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- The same accepted effect_shift/theta_shift/pair-cyclicity identity used in
all-input physical covariance; source invariance fixes its source argument. -/
theorem meanIntegrand_shift (N : ℕ) (X : Mat T) (h g : G)
    (hh : orbit U ρ h = ρ) :
    meanIntegrand U V ρ N X (h * g) = orbit V (meanIntegrand U V ρ N X g) h := by
  have hp : conjugate ((U.tensorPower N).matrix h) (Matrix.of (power ρ N)) =
      Matrix.of (power ρ N) := by
    have ht := tensor_orbit U ρ N h
    rw [hh] at ht
    exact congrArg Matrix.of ht
  have hw (z : Sample d N) :
      pair (effect (U.tensorPower N) (productPOVM d N) (h*g) z)
        (Matrix.of (power ρ N)) =
      pair (effect (U.tensorPower N) (productPOVM d N) g z)
        (Matrix.of (power ρ N)) := by
    rw [effect_shift]
    calc
      pair (conjugate ((U.tensorPower N).matrix h)
          (effect (U.tensorPower N) (productPOVM d N) g z))
          (Matrix.of (power ρ N)) =
        pair (conjugate ((U.tensorPower N).matrix h)
          (effect (U.tensorPower N) (productPOVM d N) g z))
          (conjugate ((U.tensorPower N).matrix h) (Matrix.of (power ρ N))) := by rw [hp]
      _ = _ := pair_conjugate_simultaneous _ _ _ ((U.tensorPower N).unitary h).1
  apply Matrix.of.injective
  change (∑ z : Sample d N,
    pair (effect (U.tensorPower N) (productPOVM d N) (h*g) z) (Matrix.of (power ρ N)) •
      Matrix.of (theta V X (estimate U ρ N) (h*g) z)) = _
  simp only [hw, theta_shift, matrix_ad]
  change (∑ z : Sample d N,
    pair (effect (U.tensorPower N) (productPOVM d N) g z) (Matrix.of (power ρ N)) •
      (V.matrix h * Matrix.of (theta V X (estimate U ρ N) g z) * (V.matrix h)ᴴ)) =
    V.matrix h * (∑ z : Sample d N,
      pair (effect (U.tensorPower N) (productPOVM d N) g z) (Matrix.of (power ρ N)) •
        Matrix.of (theta V X (estimate U ρ N) g z)) * (V.matrix h)ᴴ
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

omit [T2Space G] in
/-- Every seed mean is fixed by the full source stabilizer. This is derived
from actual Haar covariance, not assumed as a field of an abstract mean map. -/
theorem familyMean_source_stabilizer_fixed (N : ℕ) (X : Mat T) (h : G)
    (hh : orbit U ρ h = ρ) :
    orbit V (familyMean U V ρ hd hρ N X) h = familyMean U V ρ hd hρ N X := by
  simp only [familyMean_integrand]
  apply Matrix.of.injective
  symm
  calc
    Matrix.of (entrywiseIntegral normalizedHaar (meanIntegrand U V ρ N X)) =
      Matrix.of (entrywiseIntegral normalizedHaar
        (fun g => orbit V (meanIntegrand U V ρ N X g) h)) := by
      ext a b
      change (∫ g, meanIntegrand U V ρ N X g a b ∂normalizedHaar) = _
      rw [← integral_mul_left_eq_self _ h]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun g => congrFun
        (congrFun (meanIntegrand_shift U V ρ N X h g hh) a) b)
    _ = Matrix.of (orbit V
        (entrywiseIntegral normalizedHaar (meanIntegrand U V ρ N X)) h) :=
      entrywiseIntegral_conjugate normalizedHaar (V.matrix h) _
        (meanIntegrand_entry_integrable U V ρ N X)

/-- Full source stabilizer, as used by DRE1 and DRE2, including all components.
This real subspace uses the actual matrix Hermiticity and trace, with no
abstract Hermitian-space or assumed-invariant-output interface. -/
def fixedTracelessHermitian : Submodule ℝ (Mat T) where
  carrier := {X | (Matrix.of X).IsHermitian ∧ tr X = 0 ∧
    ∀ g : G, orbit U ρ g = ρ → orbit V X g = X}
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · exact Matrix.isHermitian_zero
    · simp [tr]
    · intro g _
      apply Matrix.of.injective
      simp [orbit, conjugate]
  add_mem' := by
    intro X Y hX hY
    refine ⟨hX.1.add hY.1, ?_, ?_⟩
    · change (∑ a, (X a a + Y a a)) = 0
      rw [Finset.sum_add_distrib]
      change tr X + tr Y = 0
      rw [hX.2.1, hY.2.1, add_zero]
    · intro g hg
      rw [orbit_add, hX.2.2 g hg, hY.2.2 g hg]
  smul_mem' := by
    intro c X hX
    refine ⟨hX.1.smul (IsSelfAdjoint.all c), ?_, ?_⟩
    · change (∑ a, c • X a a) = 0
      rw [← Finset.smul_sum]
      change c • tr X = 0
      rw [hX.2.1, smul_zero]
    · intro g hg
      rw [orbit_real_smul, hX.2.2 g hg]

/-- Actual restriction T_N : V_H -> V_H. Hermiticity, tracelessness and
H-fixity are all proved consequences of the same literal integral mean. -/
def familyMeanOnFixed (N : ℕ) :
    fixedTracelessHermitian U V ρ →ₗ[ℝ] fixedTracelessHermitian U V ρ where
  toFun X := ⟨familyMean U V ρ hd hρ N X, by
    refine ⟨familyMean_hermitian U V ρ hd hρ N X X.property.1, ?_, ?_⟩
    · rw [familyMean_trace, X.property.2.1]
    · exact familyMean_source_stabilizer_fixed U V ρ hd hρ N X⟩
  map_add' X Y := by
    apply Subtype.ext
    exact familyMean_add U V ρ hd hρ N X Y
  map_smul' c X := by
    apply Subtype.ext
    exact (familyMeanReal U V ρ hd hρ N).map_smul c X

omit [T2Space G] in
/-- At every physical preparation seed this same actual family supplies the
accepted finite Kraus channel, completeness, all-input covariance and all-M
common-law formula. No seed-dependent law is introduced by the quantifier. -/
theorem physical_family_every_seed (X : Mat T) (hX : Density (Matrix.of X)) (N M : ℕ) :
    Represents
      (choiKraus (integratedChoi normalizedHaar
        (effect (U.tensorPower N) (productPOVM d N))
        (targets V X (estimate U ρ N) M)))
      (haarChannel (U.tensorPower N) V (productPOVM d N) X (estimate U ρ N) M) ∧
    Complete (choiKraus (integratedChoi normalizedHaar
      (effect (U.tensorPower N) (productPOVM d N))
      (targets V X (estimate U ρ N) M))) ∧
    (∀ g Z, haarChannel (U.tensorPower N) V (productPOVM d N) X (estimate U ρ N) M
      (ad (power (Matrix.of.symm (U.matrix g)) N) Z) =
      ad (power (Matrix.of.symm (V.matrix g)) M)
        (haarChannel (U.tensorPower N) V (productPOVM d N) X (estimate U ρ N) M Z)) ∧
    haarChannel (U.tensorPower N) V (productPOVM d N) X (estimate U ρ N) M (power ρ N) =
      entrywiseIntegral (familyLaw U ρ hd hρ N)
        (fun q => power (familyTheta U V ρ X N q) M) := by
  refine ⟨haarChannel_represents _ _ _ _ _ _,
    haarChannel_complete _ _ _ _ _ (productPOVM_posSemidef hd N)
      (productPOVM_complete hd N) hX M, ?_,
    same_familyLaw_every_output U V ρ X hd hρ hX N M⟩
  intro g Z
  exact haarChannel_covariant (U.tensorPower N) V (productPOVM d N) X (estimate U ρ N)
    (productPOVM_posSemidef hd N) hX M g Z

omit [T2Space G] in
/-- The canonical emitted marginal is literally this variable-seed mean,
so an eventual exactification equation is bound to the physical protocol. -/
theorem familyMean_eq_emittedMean (X : Mat T) (m : ℕ) :
    familyMean U V ρ hd hρ (m + 1) X =
      C126ActualFullStabilizerCyclicFamilyDraft.emittedMean U V ρ X hd hρ m := rfl

end Mean
end C126ActualSeedMeanInvariantSpace


-- Ordinary exact-owner axiom audits of all explicit declarations.
