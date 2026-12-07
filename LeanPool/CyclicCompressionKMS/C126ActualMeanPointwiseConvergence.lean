/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualSeedMeanInvariantSpace
public import LeanPool.CyclicCompressionKMS.C126SharpDensityPerturbationDraft
public import LeanPool.CyclicCompressionKMS.C126RestrictedTraceNormConvergence

/-!
Actual pointwise convergence of the literal source-only Haar/IC mean, followed
by derived finite-dimensional near-identity on the full source-stabilizer-fixed
traceless Hermitian real subspace. No pointwise or seed-uniform convergence of
this mean is assumed.

For one fixed Hermitian direction X, a small perturbation of the maximally
mixed density is a fixed physical seed. The already proved physical-seed error
convergence and actual integral trace-norm bound give convergence at that seed.
Actual linearity and unitality then recover convergence on X. Only afterward
the finite-basis theorem makes the estimate uniform on the restricted space.
The empty target index is handled explicitly by its zero matrix space.
-/

@[expose] public section

noncomputable section
namespace C126ActualMeanPointwiseConvergence

open MeasureTheory Filter Matrix
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126ContinuousCyclicCorrelation C126HaarOrbitDataDraft C126TypedCyclicActualCovariance
open C126ActualSameHaarLawAccuracyDraft C126CompactOrbitAccuracyDraft
open C126ActualSeedMeanInvariantSpace C126TraceNormCore
open C126RestrictedTraceNormInverse C126RestrictedTraceNormConvergence
open C126SharpDensityPerturbation
open scoped BigOperators Matrix ComplexOrder MatrixOrder Topology

attribute [local instance] Classical.propDecidable

-- The precise finite-sample instances used in familyLaw and the actual mean.
/-- The discrete topology on the sample space for the mean convergence argument. -/
local instance sampleTopology (d N : ℕ) : TopologicalSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleTopology d N
local instance sampleDiscrete (d N : ℕ) : DiscreteTopology (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleDiscrete d N
/-- The measurable structure on the sample space for the mean convergence argument. -/
local instance sampleMeasurable (d N : ℕ) : MeasurableSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleMeasurable d N
local instance sampleBorel (d N : ℕ) : BorelSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleBorel d N

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype T] [DecidableEq T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (hd : 0 < d) (hρ : Density (Matrix.of ρ))

omit [T2Space G] in
/-- The genuine integral triangle bound, in the accepted unhalved trace norm.
This is valid for arbitrary seeds; its later application uses a physical seed. -/
theorem familyMean_residual_le (N : ℕ) (σ : Mat T) :
    traceNorm (familyMean U V ρ hd hρ N σ - σ) ≤
      2 * familyError U V ρ σ hd hρ N := by
  let := familyLaw_probability U ρ hd hρ N
  have hb := mean_reference_bound (familyLaw U ρ hd hρ N)
    C126ContinuousCyclicCorrelation.actual_normContinuous
    C126ContinuousCyclicCorrelation.actual_dualMax
    C126ContinuousCyclicCorrelation.actual_dualBound
    (familyTheta U V ρ σ N)
    (fun a b => (continuous_apply b).comp ((continuous_apply a).comp
      (familyTheta_continuous U V ρ σ N))) σ
  change traceNorm (familyMean U V ρ hd hρ N σ - σ) ≤
    2 * (rawError (familyLaw U ρ hd hρ N) (familyTheta U V ρ σ N) σ / 2)
  change traceNorm (familyMean U V ρ hd hρ N σ - σ) ≤ _ at hb
  linarith

omit [T2Space G] in
/-- Pointwise physical-seed mean convergence is a consequence of the accepted
same-family risk theorem and the actual integral trace-norm inequality. -/
theorem familyMean_density_tendsto (σ : Mat T)
    (hσ : Density (Matrix.of σ))
    (hfixed : FullStabilizerInclusion U V ρ σ) :
    Tendsto (fun N => traceNorm (familyMean U V ρ hd hρ N σ - σ)) atTop (𝓝 0) := by
  have he := same_familyError_tendsto_zero U V ρ σ hd hρ hσ hfixed
  have htwo : Tendsto (fun N => 2 * familyError U V ρ σ hd hρ N)
      atTop (𝓝 0) := by simpa using he.const_mul 2
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun N =>
      ha.trans_le (traceNorm_nonneg _))
  · intro b hb
    filter_upwards [(tendsto_order.1 htwo).2 b hb] with N hN
    exact (familyMean_residual_le U V ρ hd hρ N σ).trans_lt hN

/-- The maximally mixed seed. Its construction is independent of N and X. -/
def maximallyMixed : Mat T := (Fintype.card T : ℝ)⁻¹ • rawOne T

theorem maximallyMixed_density [Nonempty T] : Density (Matrix.of (maximallyMixed (T := T))) := by
  constructor
  · change (((Fintype.card T : ℝ)⁻¹) • (1 : Matrix T T ℂ)).PosSemidef
    exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg _))
  · change Matrix.trace (((Fintype.card T : ℝ)⁻¹) • (1 : Matrix T T ℂ)) = 1
    rw [Matrix.trace_smul, Matrix.trace_one]
    rw [Complex.real_smul, Complex.ofReal_inv]
    simp [Fintype.card_ne_zero]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem maximallyMixed_fixed (g : G) :
    orbit V (maximallyMixed (T := T)) g = maximallyMixed (T := T) := by
  rw [maximallyMixed, orbit_real_smul, orbit_rawOne]

omit [T2Space G] in
/-- Real scalar compatibility of the literal integral mean. -/
theorem familyMean_real_smul (N : ℕ) (r : ℝ) (X : Mat T) :
    familyMean U V ρ hd hρ N (r • X) = r • familyMean U V ρ hd hρ N X :=
  (familyMeanReal U V ρ hd hρ N).map_smul r X

omit [T2Space G] in
theorem familyMean_maximallyMixed (N : ℕ) :
    familyMean U V ρ hd hρ N (maximallyMixed (T := T)) = maximallyMixed (T := T) := by
  rw [maximallyMixed, familyMean_real_smul, familyMean_unital]

omit [T2Space G] in
/-- Every genuine fixed traceless Hermitian direction inherits actual mean
convergence from one fixed physical density perturbation. All finite target
dimensions are covered; no convergence premise on the mean is supplied. -/
theorem familyMean_pointwise_on_fixed
    (X : fixedTracelessHermitian U V ρ) :
    Tendsto (fun N => traceNorm (familyMean U V ρ hd hρ N X.val - X.val))
      atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · let := hT
    have hz (N : ℕ) : familyMean U V ρ hd hρ N X.val - X.val = 0 :=
      Subsingleton.elim _ _
    simp only [hz, traceNorm_zero]
    exact tendsto_const_nhds
  · let := hT
    let lam : ℝ := (Fintype.card T : ℝ)⁻¹
    have hlam : 0 < lam := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    let r : ℝ := lam / (traceNorm X.val + 1)
    have hden : 0 < traceNorm X.val + 1 := by
      have := traceNorm_nonneg X.val
      linarith
    have hr : 0 < r := div_pos hlam hden
    have hrmul : r * (traceNorm X.val + 1) = lam :=
      div_mul_cancel₀ lam (ne_of_gt hden)
    let Y : Mat T := r • X.val
    have hY : Y ∈ fixedTracelessHermitian U V ρ :=
      (fixedTracelessHermitian U V ρ).smul_mem r X.property
    have hsmall : traceNorm Y / 2 ≤ lam := by
      change traceNorm (r • X.val) / 2 ≤ lam
      rw [traceNorm_real_smul_abs, abs_of_pos hr]
      nlinarith [traceNorm_nonneg X.val]
    have hmargin : (Matrix.of (maximallyMixed (T := T)) -
        lam • (1 : Matrix T T ℂ)).PosSemidef := by
      change (lam • (1 : Matrix T T ℂ) - lam • (1 : Matrix T T ℂ)).PosSemidef
      rw [sub_self]
      exact Matrix.PosSemidef.zero
    let σ : Mat T := maximallyMixed (T := T) + Y
    have hσ : Density (Matrix.of σ) :=
      density_add_of_half_traceNorm_le (Matrix.of (maximallyMixed (T := T)))
        (Matrix.of Y) lam maximallyMixed_density hY.1 hY.2.1 (by
          convert hmargin using 1
          ext i j
          by_cases hij : i = j <;> simp only [Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply, hij, ite_eq_left]) hsmall
    have hfixed : FullStabilizerInclusion U V ρ σ := by
      intro g hg
      change orbit V (maximallyMixed (T := T) + Y) g = maximallyMixed (T := T) + Y
      rw [orbit_add, maximallyMixed_fixed, hY.2.2 g hg]
    have hconv := familyMean_density_tendsto U V ρ hd hρ σ hσ hfixed
    have hres (N : ℕ) : familyMean U V ρ hd hρ N σ - σ =
        r • (familyMean U V ρ hd hρ N X.val - X.val) := by
      change familyMean U V ρ hd hρ N (maximallyMixed (T := T) + r • X.val) -
        (maximallyMixed (T := T) + r • X.val) = _
      rw [familyMean_add, familyMean_maximallyMixed, familyMean_real_smul, smul_sub]
      abel
    convert hconv.const_mul r⁻¹ using 1
    · funext N
      rw [hres, traceNorm_real_smul_abs, abs_of_pos hr, ← mul_assoc,
        inv_mul_cancel₀ (ne_of_gt hr), one_mul]
    · simp

omit [T2Space G] in
/-- Actual induced near-identity is derived for every positive κ. The uniform
bound is an output of finite-dimensionality after genuine pointwise convergence. -/
theorem eventually_familyMean_nearIdentity (κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ N in atTop, NearIdentity (fixedTracelessHermitian U V ρ)
      (familyMeanOnFixed U V ρ hd hρ N) κ := by
  apply eventually_nearIdentity_of_pointwise (fixedTracelessHermitian U V ρ)
    (fun X => X.property.1) (familyMeanOnFixed U V ρ hd hρ)
  · intro X
    exact familyMean_pointwise_on_fixed U V ρ hd hρ X
  · exact hκ

end C126ActualMeanPointwiseConvergence
